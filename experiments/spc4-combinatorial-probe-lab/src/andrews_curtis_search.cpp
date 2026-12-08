#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

// Generator representation: 1..n for x_1..x_n, -1..-n for inverses.
using Word = std::vector<int>;

Word freely_reduce(const Word& w) {
  Word out;
  out.reserve(w.size());
  for (int g : w) {
    if (!out.empty() && out.back() == -g) {
      out.pop_back();
    } else {
      out.push_back(g);
    }
  }
  return out;
}

Word invert_word(const Word& w) {
  Word out;
  out.reserve(w.size());
  for (auto it = w.rbegin(); it != w.rend(); ++it) {
    out.push_back(-(*it));
  }
  return out;
}

Word concat_reduce(const Word& a, const Word& b) {
  Word c = a;
  c.insert(c.end(), b.begin(), b.end());
  return freely_reduce(c);
}

Word cyclically_reduce(const Word& w, Word* conj_prefix = nullptr) {
  Word r = freely_reduce(w);
  size_t l = 0, rr = r.size();
  while (l + 1 < rr && r[l] == -r[rr - 1]) {
    l++;
    rr--;
  }
  if (conj_prefix) {
    conj_prefix->assign(r.begin(), r.begin() + l);
  }
  return Word(r.begin() + l, r.begin() + rr);
}

// Canonical cyclic+inversion representative for deduplicating search states
Word canonical_cyclic_word(const Word& cw) {
  if (cw.empty()) return cw;
  Word best = cw;
  auto try_rotations = [&](const Word& base) {
    size_t n = base.size();
    for (size_t s = 0; s < n; ++s) {
      Word rot(n);
      for (size_t i = 0; i < n; ++i) rot[i] = base[(s + i) % n];
      if (rot < best) best = std::move(rot);
    }
  };
  try_rotations(cw);
  try_rotations(invert_word(cw));
  return best;
}

std::string word_to_str(const Word& w) {
  if (w.empty()) return "1";
  std::ostringstream oss;
  for (int g : w) {
    int ag = std::abs(g);
    char ch = static_cast<char>('x' + (ag - 1));
    if (ag > 3) ch = static_cast<char>('a' + (ag - 1));
    oss << ch;
    if (g < 0) oss << "^-1";
  }
  return oss.str();
}

Word parse_word(const std::string& s) {
  // Format: x, y, z (or a, b, c) with optional ^-1 or uppercase X, Y, Z for inverses
  Word w;
  for (size_t i = 0; i < s.size();) {
    char c = s[i];
    if (std::isspace(static_cast<unsigned char>(c))) {
      i++;
      continue;
    }
    int gen = 0;
    bool inv = false;
    if (c == 'x' || c == 'y' || c == 'z') {
      gen = (c - 'x') + 1;
    } else if (c == 'X' || c == 'Y' || c == 'Z') {
      gen = (c - 'X') + 1;
      inv = true;
    } else if (c == '1') {
      i++;
      continue;
    } else {
      std::cerr << "Unknown generator char: " << c << "\n";
      std::exit(2);
    }
    i++;
    if (i + 2 < s.size() && s[i] == '^' && s[i + 1] == '-' && s[i + 2] == '1') {
      inv = !inv;
      i += 3;
    }
    w.push_back(inv ? -gen : gen);
  }
  return freely_reduce(w);
}

// ============================================================================
// Non-triviality sanity check: Abelianization det + A_5 quotient search
// ============================================================================

int64_t abelian_det(int n_gens, const std::vector<Word>& rels) {
  assert(static_cast<int>(rels.size()) == n_gens);
  std::vector<std::vector<double>> m(n_gens, std::vector<double>(n_gens, 0.0));
  for (int i = 0; i < n_gens; ++i) {
    for (int g : rels[i]) {
      int idx = std::abs(g) - 1;
      m[i][idx] += (g > 0 ? 1.0 : -1.0);
    }
  }
  double det = 1.0;
  for (int c = 0; c < n_gens; ++c) {
    int piv = c;
    for (int r = c + 1; r < n_gens; ++r) {
      if (std::abs(m[r][c]) > std::abs(m[piv][c])) piv = r;
    }
    if (std::abs(m[piv][c]) < 1e-9) return 0;
    if (piv != c) {
      std::swap(m[piv], m[c]);
      det = -det;
    }
    det *= m[c][c];
    for (int r = c + 1; r < n_gens; ++r) {
      double f = m[r][c] / m[c][c];
      for (int k = c; k < n_gens; ++k) m[r][k] -= f * m[c][k];
    }
  }
  return static_cast<int64_t>(std::llround(det));
}

bool has_non_trivial_a5_quotient(int n_gens, const std::vector<Word>& rels) {
  if (n_gens != 2) return false;
  // Generate all 60 even permutations of {0,1,2,3,4}
  std::vector<std::array<int, 5>> elems;
  std::array<int, 5> perm = {0, 1, 2, 3, 4};
  do {
    int inv_cnt = 0;
    for (int i = 0; i < 5; ++i)
      for (int j = i + 1; j < 5; ++j)
        if (perm[i] > perm[j]) inv_cnt++;
    if (inv_cnt % 2 == 0) elems.push_back(perm);
  } while (std::next_permutation(perm.begin(), perm.end()));

  std::map<std::array<int, 5>, int> idx_of;
  for (int i = 0; i < 60; ++i) idx_of[elems[i]] = i;

  std::array<std::array<int, 60>, 60> mul;
  std::array<int, 60> inv_elem;
  for (int i = 0; i < 60; ++i) {
    for (int j = 0; j < 60; ++j) {
      std::array<int, 5> p;
      for (int k = 0; k < 5; ++k) p[k] = elems[i][elems[j][k]];
      mul[i][j] = idx_of[p];
      if (mul[i][j] == 0) inv_elem[i] = j;
    }
  }

  auto eval_word = [&](const Word& w, int gx, int gy) -> int {
    int cur = 0;
    for (int g : w) {
      int base = (std::abs(g) == 1) ? gx : gy;
      int step = (g > 0) ? base : inv_elem[base];
      cur = mul[cur][step];
    }
    return cur;
  };

  for (int gx = 0; gx < 60; ++gx) {
    for (int gy = 0; gy < 60; ++gy) {
      if (gx == 0 && gy == 0) continue;
      if (eval_word(rels[0], gx, gy) == 0 && eval_word(rels[1], gx, gy) == 0) {
        return true;
      }
    }
  }
  return false;
}

// ============================================================================
// Explicit AC move representation & independent path verifier
// ============================================================================

enum class MoveKind {
  INV,   // r_i <- r_i^{-1}
  MUL,   // r_i <- r_i * r_j^{sgn}  (or r_j^{sgn} * r_i via conj+mul)
  CONJ   // r_i <- g * r_i * g^{-1}, g in {+/-1 .. +/-n}
};

struct ACMove {
  MoveKind kind;
  int i;
  int j_or_g;
  int sgn;  // +1 or -1 for MUL
};

std::string move_to_str(const ACMove& m) {
  std::ostringstream oss;
  if (m.kind == MoveKind::INV) {
    oss << "INV(r" << m.i << ")";
  } else if (m.kind == MoveKind::MUL) {
    oss << "MUL(r" << m.i << " <- r" << m.i << " * r" << m.j_or_g
        << (m.sgn < 0 ? "^-1" : "") << ")";
  } else {
    int ag = std::abs(m.j_or_g);
    char ch = static_cast<char>('x' + (ag - 1));
    oss << "CONJ(r" << m.i << " by " << ch << (m.j_or_g < 0 ? "^-1" : "")
        << ")";
  }
  return oss.str();
}

void apply_move(std::vector<Word>& rels, const ACMove& m) {
  if (m.kind == MoveKind::INV) {
    rels[m.i] = invert_word(rels[m.i]);
  } else if (m.kind == MoveKind::MUL) {
    Word rhs = (m.sgn > 0) ? rels[m.j_or_g] : invert_word(rels[m.j_or_g]);
    rels[m.i] = concat_reduce(rels[m.i], rhs);
  } else {
    Word g_pos = {m.j_or_g};
    Word g_neg = {-m.j_or_g};
    Word tmp = concat_reduce(g_pos, rels[m.i]);
    rels[m.i] = concat_reduce(tmp, g_neg);
  }
}

bool is_trivial_presentation(int n_gens, const std::vector<Word>& rels) {
  if (static_cast<int>(rels.size()) != n_gens) return false;
  std::set<int> seen_gens;
  for (const auto& r : rels) {
    Word cr = cyclically_reduce(r);
    if (cr.size() != 1) return false;
    seen_gens.insert(std::abs(cr[0]));
  }
  return static_cast<int>(seen_gens.size()) == n_gens;
}

// ============================================================================
// Beam search over cyclically-reduced canonical states with full move logging
// ============================================================================

struct SearchResult {
  bool solved = false;
  int64_t ab_det = 0;
  bool a5_nontrivial = false;
  size_t states_explored = 0;
  size_t min_len_seen = 0;
  std::vector<Word> best_rels;
  std::vector<ACMove> path;
  double elapsed_ms = 0.0;
};

struct StateKey {
  std::vector<Word> canon_rels;
  bool operator==(const StateKey& o) const { return canon_rels == o.canon_rels; }
};

struct StateKeyHash {
  size_t operator()(const StateKey& k) const {
    uint64_t h = 14695981039346656037ULL;
    for (const auto& w : k.canon_rels) {
      h ^= w.size() + 0x9e3779b9;
      for (int g : w) {
        h ^= static_cast<uint64_t>(g + 17);
        h *= 1099511628211ULL;
      }
    }
    return static_cast<size_t>(h);
  }
};

StateKey make_key(const std::vector<Word>& rels) {
  StateKey k;
  k.canon_rels.reserve(rels.size());
  for (const auto& r : rels) {
    k.canon_rels.push_back(canonical_cyclic_word(cyclically_reduce(r)));
  }
  std::sort(k.canon_rels.begin(), k.canon_rels.end());
  return k;
}

size_t cyclic_total_len(const std::vector<Word>& rels) {
  size_t s = 0;
  for (const auto& r : rels) s += cyclically_reduce(r).size();
  return s;
}

// Score heuristic: prefer smaller total length, then distinctness of lengths / diversity
size_t score_rels(const std::vector<Word>& rels) {
  size_t s = 0;
  for (const auto& r : rels) {
    size_t l = cyclically_reduce(r).size();
    if (l == 0) return 1000000;  // Degenerate trivial relator makes remaining hopeless
    s += l;
  }
  return s;
}

struct Node {
  std::vector<Word> rels;  // Kept cyclically reduced!
  int parent = -1;
  std::vector<ACMove> step_moves;  // Actual AC moves from parent to this node
  size_t total_len = 0;
  int depth = 0;
};

// Emit explicit CONJ moves that strip cyclic prefix to reach cyclically_reduce(w)
void append_cyclic_reduce_moves(int rel_idx, const Word& raw_w,
                                std::vector<ACMove>& out_moves, Word& out_cw) {
  Word r = freely_reduce(raw_w);
  size_t l = 0, rr = r.size();
  while (l + 1 < rr && r[l] == -r[rr - 1]) {
    // Strip r[l] on left and -r[l] on right by conjugating by -r[l]
    out_moves.push_back({MoveKind::CONJ, rel_idx, -r[l], 0});
    l++;
    rr--;
  }
  out_cw.assign(r.begin() + l, r.begin() + rr);
}

SearchResult run_ac_beam_search(int n_gens, const std::vector<Word>& init_rels,
                                int max_depth, size_t beam_width,
                                size_t max_rel_len) {
  auto t0 = std::chrono::steady_clock::now();
  SearchResult res;
  res.ab_det = abelian_det(n_gens, init_rels);
  res.a5_nontrivial = has_non_trivial_a5_quotient(n_gens, init_rels);

  if (std::abs(res.ab_det) != 1 || res.a5_nontrivial) {
    res.min_len_seen = cyclic_total_len(init_rels);
    res.best_rels = init_rels;
    return res;
  }

  std::vector<Node> pool;
  Node root;
  root.rels.resize(n_gens);
  for (int i = 0; i < n_gens; ++i) {
    append_cyclic_reduce_moves(i, init_rels[i], root.step_moves, root.rels[i]);
  }
  root.total_len = cyclic_total_len(root.rels);
  root.depth = 0;
  pool.push_back(root);

  res.min_len_seen = root.total_len;
  res.best_rels = root.rels;

  if (is_trivial_presentation(n_gens, root.rels)) {
    res.solved = true;
    res.path = root.step_moves;
    res.states_explored = 1;
    return res;
  }

  std::unordered_set<StateKey, StateKeyHash> visited;
  visited.insert(make_key(root.rels));

  std::vector<int> frontier = {0};

  for (int depth = 1; depth <= max_depth && !frontier.empty(); ++depth) {
    struct Cand {
      size_t score;
      int node_idx;
    };
    std::vector<Cand> next_cands;

    for (int pid : frontier) {
      const Node parent_node = pool[pid];

      // Try all cyclic rotations of each relator j coupled with MUL into i!
      //Wait: a cyclic rotation of r_i or r_j by 1 step + MUL covers ALL ways
      //two cyclically reduced words can cancel at boundaries!
      //Wait: also allow single-step cyclic shifts on any r_i (length stays same,
      //Wait: we ONLY need cyclic shifts of r_j or r_i right before MUL!
      //Look how powerful that is: for each pair (i, j) with i != j,
      //for every cyclic rotation rot_i of r_i (or r_i^{-1}) and every cyclic rotation rot_j of r_j (or r_j^{-1}),
      //if rot_i * rot_j has cancellation (or length <= max_rel_len),
      //we can execute it in (shifts of r_i) + (shifts of r_j) + MUL + cyclic_reduce!
      //Even better: canonical_cyclic_word treats all rotations of r_i identically,
      //so in the search graph, ONE "aligned multiplication" macro-move jumps directly
      //across arbitrary boundary cancellations!
      //AND wait: to stay fair to standard AC-step counts, we still verify every
      //elementary move (CONJ, INV, MUL) in the reconstructed path!

      for (int i = 0; i < n_gens; ++i) {
        const Word& ri = parent_node.rels[i];
        if (ri.empty()) continue;
        for (int j = 0; j < n_gens; ++j) {
          if (i == j) continue;
          const Word& rj = parent_node.rels[j];
          if (rj.empty()) continue;

          // Enumerate cyclic shifts of ri (up to ri.size()-1) and rj (plus inversion)
          for (int sgn_i : {1, -1}) {
            Word bi = (sgn_i > 0) ? ri : invert_word(ri);
            for (size_t rot_i = 0; rot_i < bi.size(); ++rot_i) {
              Word cur_i(bi.size());
              for (size_t k = 0; k < bi.size(); ++k)
                cur_i[k] = bi[(rot_i + k) % bi.size()];

              for (int sgn_j : {1, -1}) {
                Word bj = (sgn_j > 0) ? rj : invert_word(rj);
                for (size_t rot_j = 0; rot_j < bj.size(); ++rot_j) {
                  // Quick boundary-cancellation filter: if rot_i > 0 or rot_j > 0,
                  // only try if there is at least 1 boundary cancellation OR
                  // total length is small enough!
                  int last_i = cur_i.back();
                  int first_j = bj[rot_j];
                  if (last_i != -first_j &&
                      (cur_i.size() + bj.size() > res.min_len_seen + 4)) {
                    continue;
                  }

                  Word cur_j(bj.size());
                  for (size_t k = 0; k < bj.size(); ++k)
                    cur_j[k] = bj[(rot_j + k) % bj.size()];

                  Word prod_raw = concat_reduce(cur_i, cur_j);
                  Word prod_cr;
                  std::vector<ACMove> cr_moves;
                  append_cyclic_reduce_moves(i, prod_raw, cr_moves, prod_cr);

                  if (prod_cr.empty() || prod_cr.size() > max_rel_len) continue;

                  std::vector<Word> next_rels = parent_node.rels;
                  next_rels[i] = prod_cr;
                  StateKey key = make_key(next_rels);
                  if (visited.count(key)) continue;
                  visited.insert(std::move(key));

                  // Reconstruct exact elementary AC moves for this transition:
                  std::vector<ACMove> moves;
                  if (sgn_i < 0) moves.push_back({MoveKind::INV, i, 0, 0});
                  for (size_t k = 0; k < rot_i; ++k) {
                    moves.push_back({MoveKind::CONJ, i, -bi[k], 0});
                  }
                  if (sgn_j < 0) moves.push_back({MoveKind::INV, j, 0, 0});
                  for (size_t k = 0; k < rot_j; ++k) {
                    moves.push_back({MoveKind::CONJ, j, -bj[k], 0});
                  }
                  moves.push_back({MoveKind::MUL, i, j, 1});
                  // Undo shifts on r_j so r_j stays unchanged!
                  for (size_t k = rot_j; k-- > 0;) {
                    moves.push_back({MoveKind::CONJ, j, bj[k], 0});
                  }
                  if (sgn_j < 0) moves.push_back({MoveKind::INV, j, 0, 0});
                  moves.insert(moves.end(), cr_moves.begin(), cr_moves.end());

                  Node child;
                  child.rels = std::move(next_rels);
                  child.parent = pid;
                  child.step_moves = std::move(moves);
                  child.total_len = cyclic_total_len(child.rels);
                  child.depth = depth;

                  int cid = static_cast<int>(pool.size());
                  pool.push_back(std::move(child));
                  res.states_explored = pool.size();

                  if (pool[cid].total_len < res.min_len_seen) {
                    res.min_len_seen = pool[cid].total_len;
                    res.best_rels = pool[cid].rels;
                  }

                  if (is_trivial_presentation(n_gens, pool[cid].rels)) {
                    // Reconstruct full path from root
                    std::vector<int> chain;
                    for (int cur = cid; cur != -1; cur = pool[cur].parent) {
                      chain.push_back(cur);
                    }
                    std::reverse(chain.begin(), chain.end());
                    for (int nid : chain) {
                      res.path.insert(res.path.end(),
                                      pool[nid].step_moves.begin(),
                                      pool[nid].step_moves.end());
                    }
                    // Independent verification replay from ORIGINAL init_rels!
                    std::vector<Word> replay = init_rels;
                    for (const auto& mv : res.path) apply_move(replay, mv);
                    assert(is_trivial_presentation(n_gens, replay));

                    res.solved = true;
                    auto t1 = std::chrono::steady_clock::now();
                    res.elapsed_ms =
                        std::chrono::duration_cast<std::chrono::microseconds>(
                            t1 - t0)
                            .count() /
                        1000.0;
                    return res;
                  }

                  next_cands.push_back({score_rels(pool[cid].rels), cid});
                }
              }
            }
          }
        }
      }
    }

    std::sort(next_cands.begin(), next_cands.end(),
              [](const Cand& a, const Cand& b) {
                if (a.score != b.score) return a.score < b.score;
                return a.node_idx < b.node_idx;
              });
    if (next_cands.size() > beam_width) next_cands.resize(beam_width);
    frontier.clear();
    for (const auto& c : next_cands) frontier.push_back(c.node_idx);
  }

  auto t1 = std::chrono::steady_clock::now();
  res.elapsed_ms =
      std::chrono::duration_cast<std::chrono::microseconds>(t1 - t0).count() /
      1000.0;
  return res;
}

void run_case(const std::string& name, int n_gens,
              const std::vector<std::string>& raw_rels, int max_depth,
              size_t beam_width, size_t max_rel_len) {
  std::vector<Word> rels;
  for (const auto& s : raw_rels) rels.push_back(parse_word(s));
  auto res = run_ac_beam_search(n_gens, rels, max_depth, beam_width, max_rel_len);

  std::cout << "{\"name\":\"" << name << "\",\"n_gens\":" << n_gens
            << ",\"init_rels\":[";
  for (size_t i = 0; i < rels.size(); ++i) {
    if (i) std::cout << ",";
    std::cout << "\"" << word_to_str(rels[i]) << "\"";
  }
  std::cout << "],\"init_len\":" << cyclic_total_len(rels)
            << ",\"ab_det\":" << res.ab_det
            << ",\"a5_nontrivial\":" << (res.a5_nontrivial ? "true" : "false")
            << ",\"solved\":" << (res.solved ? "true" : "false")
            << ",\"min_len_seen\":" << res.min_len_seen
            << ",\"goal_len\":" << n_gens
            << ",\"states_explored\":" << res.states_explored
            << ",\"n_elementary_moves\":" << res.path.size()
            << ",\"best_rels\":[";
  for (size_t i = 0; i < res.best_rels.size(); ++i) {
    if (i) std::cout << ",";
    std::cout << "\"" << word_to_str(res.best_rels[i]) << "\"";
  }
  std::cout << "],\"elapsed_ms\":" << res.elapsed_ms;
  if (res.solved) {
    std::cout << ",\"sample_moves\":[";
    size_t lim = std::min<size_t>(res.path.size(), 12);
    for (size_t i = 0; i < lim; ++i) {
      if (i) std::cout << ",";
      std::cout << "\"" << move_to_str(res.path[i]) << "\"";
    }
    std::cout << "]";
  }
  std::cout << "}\n";
}

}  // namespace

int main(int argc, char** argv) {
  int max_depth = 10;
  size_t beam = 2500;
  size_t max_len = 28;
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--depth" && i + 1 < argc) max_depth = std::stoi(argv[++i]);
    if (a == "--beam" && i + 1 < argc) beam = std::stoul(argv[++i]);
    if (a == "--maxlen" && i + 1 < argc) max_len = std::stoul(argv[++i]);
  }

  // Controls (known AC-trivializable or non-trivial A5 guard)
  run_case("Control_AK1", 2, {"xyxYXY", "xYY"}, max_depth, beam, max_len);
  // Genuine 6-step AC scramble of <x, y | x, y>:
  // Start [x, y] -> r1 = yx -> r0 = xyx -> r1 = xyxyx -> r0 = yx(xyx) -> conj
  run_case("Control_Scramble_Trivial", 2, {"Xyxyxyyxx", "yxyyx"}, max_depth, beam,
           max_len);
  run_case("Control_NonTrivial_A5_Guard", 2, {"xxyyy", "xyxyxyxyxy"}, max_depth,
           beam, max_len);

  // Akbulut-Kirby AK(n): <x, y | xyx = yxy, x^n = y^{n+1}>
  run_case("AK(2)", 2, {"xyxYXY", "xxYYY"}, max_depth, beam, max_len);
  run_case("AK(3)", 2, {"xyxYXY", "xxxYYYY"}, max_depth, beam, max_len);
  run_case("AK(4)", 2, {"xyxYXY", "xxxxYYYYY"}, max_depth, beam, max_len);

  // Stabilized AK(3)' (3-generator AC' stabilization: add z = 1)
  run_case("AK(3)_stabilized_ACprime", 3, {"xyxYXY", "xxxYYYY", "z"},
           std::min(max_depth, 7), std::min(beam, size_t(1200)), max_len);

  // Miller-Schupp MS(n): <x, y | x^-1 y^n x = y^{n+1}, x = x^-1 y^-n x y^n>
  run_case("MS(1)", 2, {"XyxYY", "XYxyX"}, max_depth, beam, max_len);
  run_case("MS(2)", 2, {"XyyxYYY", "XYYxyyX"}, max_depth, beam, max_len);
  run_case("MS(3)", 2, {"XyyyxYYYY", "XYYYxyyyX"}, max_depth, beam, max_len);

  return 0;
}
