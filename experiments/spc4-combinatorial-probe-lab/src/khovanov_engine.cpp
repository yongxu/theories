#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

// ============================================================================
// Modular arithmetic helpers (supports F_2, F_3, and F_32003 / F_998244353)
// ============================================================================

inline int64_t mod_norm(int64_t a, int64_t p) {
  int64_t r = a % p;
  return r < 0 ? r + p : r;
}

inline int64_t mod_pow(int64_t base, int64_t exp, int64_t p) {
  int64_t res = 1;
  base = mod_norm(base, p);
  while (exp > 0) {
    if (exp & 1) res = (static_cast<__int128>(res) * base) % p;
    base = (static_cast<__int128>(base) * base) % p;
    exp >>= 1;
  }
  return res;
}

inline int64_t mod_inv(int64_t a, int64_t p) {
  a = mod_norm(a, p);
  assert(a != 0);
  return mod_pow(a, p - 2, p);
}

// ============================================================================
// Planar Diagram (PD) representation & validation
// ============================================================================

struct Crossing {
  int a, b, c, d;  // KnotTheory CCW convention: a = under_in, c = under_out
  int sign = 0;    // +1 or -1
};

struct PDData {
  std::vector<Crossing> crossings;
  int n_cross = 0;
  int n_pos = 0;
  int n_neg = 0;
  int n_components = 0;
  int max_edge = 0;
  // Map edge label -> (outgoing crossing idx, incoming crossing idx)
  std::vector<int> arc_of_edge;
  int n_arcs = 0;
};

PDData parse_and_validate_pd(const std::vector<std::array<int, 4>>& raw) {
  PDData pd;
  pd.n_cross = static_cast<int>(raw.size());
  if (pd.n_cross == 0) {
    pd.n_components = 1;
    return pd;
  }

  int max_lbl = 0;
  for (const auto& x : raw) {
    for (int v : x) {
      if (v <= 0) {
        std::cerr << "PD edge labels must be positive integers.\n";
        std::exit(2);
      }
      max_lbl = std::max(max_lbl, v);
    }
  }
  pd.max_edge = max_lbl;

  std::vector<int> counts(max_lbl + 1, 0);
  struct EdgeOcc {
    int cross_idx;
    int slot;  // 0=a, 1=b, 2=c, 3=d
  };
  std::vector<std::vector<EdgeOcc>> occs(max_lbl + 1);

  for (int i = 0; i < pd.n_cross; ++i) {
    Crossing cr{raw[i][0], raw[i][1], raw[i][2], raw[i][3], 0};
    pd.crossings.push_back(cr);
    for (int s = 0; s < 4; ++s) {
      int e = raw[i][s];
      counts[e]++;
      occs[e].push_back({i, s});
    }
  }

  for (int e = 1; e <= max_lbl; ++e) {
    if (counts[e] != 0 && counts[e] != 2) {
      std::cerr << "Invalid PD: edge " << e << " appears " << counts[e]
                << " times (must be 2).\n";
      std::exit(2);
    }
  }

  // Build adjacency for oriented component tracing.
  // At crossing i: under-strand enters at a (slot 0) and leaves at c (slot 2).
  // Over-strand connects slot 1 (b) and slot 3 (d).
  // We propagate orientation along the knot!
  // Start from any unvisited edge with known direction: every crossing's slot 0
  // is incoming under, slot 2 is outgoing under.
  // Wait: if an edge e appears at (i1, s1) and (i2, s2), we know at least one
  // of its endpoints is slot 0 or slot 2? Not necessarily if an over-strand
  // goes through multiple crossings!
  // So we first build undirected connectivity of (b <-> d) and directed (a -> c),
  // wait: along an over-arc, we propagate direction from the start of the arc
  // (where it leaves slot 2 of some crossing) to the end (where it enters slot 0)!
  // Let's trace oriented components cleanly:
  std::vector<bool> edge_visited(max_lbl + 1, false);
  std::vector<int> edge_from_cross(max_lbl + 1, -1);
  std::vector<int> edge_to_cross(max_lbl + 1, -1);

  auto next_across_crossing = [&](int e, int in_cross, int in_slot,
                                  int& out_e, int& out_slot) {
    const auto& cr = pd.crossings[in_cross];
    if (in_slot == 0) {
      out_e = cr.c;
      out_slot = 2;
    } else if (in_slot == 2) {
      // Cannot enter at c in valid orientation!
      std::cerr << "Orientation conflict at crossing " << in_cross
                << " edge " << e << "\n";
      std::exit(2);
    } else if (in_slot == 1) {
      out_e = cr.d;
      out_slot = 3;
    } else {
      out_e = cr.b;
      out_slot = 1;
    }
  };

  // Trace every component starting from unvisited slot 2 (outgoing under-strand)
  // or if a pure over-loop (unlink with no under-crossings), handle gracefully.
  auto trace_from = [&](int start_e, int cur_cross, int exit_slot) {
    int e = start_e;
    int prev_cross = cur_cross;
    int prev_exit_slot = exit_slot;
    while (!edge_visited[e]) {
      edge_visited[e] = true;
      edge_from_cross[e] = prev_cross;
      // Find the OTHER occurrence of e
      const auto& o0 = occs[e][0];
      const auto& o1 = occs[e][1];
      EdgeOcc enter_occ =
          (o0.cross_idx == prev_cross && o0.slot == prev_exit_slot) ? o1 : o0;
      edge_to_cross[e] = enter_occ.cross_idx;

      // Record crossing sign if entering on over-strand (slot 1 or 3)
      if (enter_occ.slot == 3) {
        // d -> b is +1
        if (pd.crossings[enter_occ.cross_idx].sign != 0 &&
            pd.crossings[enter_occ.cross_idx].sign != 1) {
          std::cerr << "Sign conflict at crossing " << enter_occ.cross_idx << "\n";
          std::exit(2);
        }
        pd.crossings[enter_occ.cross_idx].sign = 1;
      } else if (enter_occ.slot == 1) {
        // b -> d is -1
        if (pd.crossings[enter_occ.cross_idx].sign != 0 &&
            pd.crossings[enter_occ.cross_idx].sign != -1) {
          std::cerr << "Sign conflict at crossing " << enter_occ.cross_idx << "\n";
          std::exit(2);
        }
        pd.crossings[enter_occ.cross_idx].sign = -1;
      }

      int next_e = -1, next_exit_slot = -1;
      next_across_crossing(e, enter_occ.cross_idx, enter_occ.slot, next_e,
                           next_exit_slot);
      e = next_e;
      prev_cross = enter_occ.cross_idx;
      prev_exit_slot = next_exit_slot;
    }
  };

  for (int i = 0; i < pd.n_cross; ++i) {
    int e = pd.crossings[i].c;
    if (!edge_visited[e]) {
      pd.n_components++;
      trace_from(e, i, 2);
    }
  }
  for (int e = 1; e <= max_lbl; ++e) {
    if (counts[e] == 2 && !edge_visited[e]) {
      // Pure over-strand unknot loop (no under crossings)
      pd.n_components++;
      const auto& o0 = occs[e][0];
      trace_from(e, o0.cross_idx, o0.slot);
    }
  }

  for (int i = 0; i < pd.n_cross; ++i) {
    if (pd.crossings[i].sign == 1) {
      pd.n_pos++;
    } else if (pd.crossings[i].sign == -1) {
      pd.n_neg++;
    } else {
      std::cerr << "Unassigned crossing sign at " << i << "\n";
      std::exit(2);
    }
  }

  // Compute over-arcs (union-find on b and d at each crossing)
  std::vector<int> parent(max_lbl + 1);
  std::iota(parent.begin(), parent.end(), 0);
  auto find_p = [&](auto& self, int x) -> int {
    return parent[x] == x ? x : (parent[x] = self(self, parent[x]));
  };
  auto unite_p = [&](int x, int y) {
    x = find_p(find_p, x);
    y = find_p(find_p, y);
    if (x != y) parent[y] = x;
  };
  for (const auto& cr : pd.crossings) {
    unite_p(cr.b, cr.d);
  }
  pd.arc_of_edge.assign(max_lbl + 1, -1);
  std::unordered_map<int, int> root_to_arc;
  for (int e = 1; e <= max_lbl; ++e) {
    if (counts[e] == 2) {
      int r = find_p(find_p, e);
      auto it = root_to_arc.find(r);
      if (it == root_to_arc.end()) {
        int id = pd.n_arcs++;
        root_to_arc[r] = id;
        pd.arc_of_edge[e] = id;
      } else {
        pd.arc_of_edge[e] = it->second;
      }
    }
  }

  return pd;
}

// ============================================================================
// Exact Alexander Polynomial & Arf invariant (multi-prime CRT interpolation)
// ============================================================================

int64_t det_mod_p(std::vector<std::vector<int64_t>> mat, int64_t p) {
  int n = static_cast<int>(mat.size());
  if (n == 0) return 1;
  int64_t det = 1;
  for (int col = 0; col < n; ++col) {
    int piv = -1;
    for (int row = col; row < n; ++row) {
      if (mat[row][col] != 0) {
        piv = row;
        break;
      }
    }
    if (piv == -1) return 0;
    if (piv != col) {
      std::swap(mat[piv], mat[col]);
      det = (p - det) % p;
    }
    int64_t piv_val = mat[col][col];
    det = (static_cast<__int128>(det) * piv_val) % p;
    int64_t inv = mod_inv(piv_val, p);
    for (int row = col + 1; row < n; ++row) {
      if (mat[row][col] != 0) {
        int64_t factor = (static_cast<__int128>(mat[row][col]) * inv) % p;
        for (int k = col; k < n; ++k) {
          mat[row][k] = mod_norm(
              mat[row][k] - static_cast<__int128>(factor) * mat[col][k], p);
        }
      }
    }
  }
  return det;
}

std::vector<int64_t> interpolate_mod_p(const std::vector<int64_t>& xs,
                                       const std::vector<int64_t>& ys,
                                       int64_t p) {
  int n = static_cast<int>(xs.size());
  std::vector<int64_t> poly(n, 0);
  // Lagrange interpolation in O(n^2)
  std::vector<int64_t> all_poly(n + 1, 0);
  all_poly[0] = 1;
  for (int i = 0; i < n; ++i) {
    for (int j = i + 1; j >= 1; --j) {
      all_poly[j] = mod_norm(
          all_poly[j - 1] - static_cast<__int128>(xs[i]) * all_poly[j], p);
    }
    all_poly[0] = mod_norm(-static_cast<__int128>(xs[i]) * all_poly[0], p);
  }
  for (int i = 0; i < n; ++i) {
    int64_t denom = 1;
    for (int j = 0; j < n; ++j) {
      if (i != j) denom = (static_cast<__int128>(denom) * mod_norm(xs[i] - xs[j], p)) % p;
    }
    int64_t weight = (static_cast<__int128>(ys[i]) * mod_inv(denom, p)) % p;
    // Divide all_poly by (t - xs[i]) synthetically
    std::vector<int64_t> q(n, 0);
    int64_t rem = all_poly[n];
    for (int k = n - 1; k >= 0; --k) {
      q[k] = rem;
      rem = mod_norm(all_poly[k] + static_cast<__int128>(xs[i]) * rem, p);
    }
    for (int k = 0; k < n; ++k) {
      poly[k] = mod_norm(poly[k] + static_cast<__int128>(weight) * q[k], p);
    }
  }
  return poly;
}

struct AlexanderResult {
  // Normalized symmetric Laurent polynomial coefficients for powers t^0 .. t^half_deg
  // i.e., Delta(t) = c[0] + sum_{k=1}^{half_deg} c[k] * (t^k + t^{-k})
  std::vector<int64_t> sym_coeffs;
  int arf = 0;
  int64_t det_k = 1;
};

AlexanderResult compute_alexander(const PDData& pd) {
  AlexanderResult res;
  if (pd.n_cross == 0 || pd.n_arcs <= 1) {
    res.sym_coeffs = {1};
    res.arf = 0;
    res.det_k = 1;
    return res;
  }
  assert(pd.n_components == 1);
  assert(pd.n_arcs == pd.n_cross);

  int m = pd.n_cross - 1;
  const int64_t P1 = 998244353LL;
  const int64_t P2 = 1004535809LL;

  auto eval_det_poly = [&](int64_t p) {
    int deg_bound = m + 1;
    std::vector<int64_t> xs(deg_bound), ys(deg_bound);
    for (int idx = 0; idx < deg_bound; ++idx) {
      int64_t t = idx + 1;
      xs[idx] = t;
      std::vector<std::vector<int64_t>> mat(m, std::vector<int64_t>(m, 0));
      for (int r = 0; r < m; ++r) {
        const auto& cr = pd.crossings[r];
        int o_arc = pd.arc_of_edge[cr.b];
        int in_arc = pd.arc_of_edge[cr.a];
        int out_arc = pd.arc_of_edge[cr.c];
        auto add_entry = [&](int col, int64_t v) {
          if (col < m) mat[r][col] = mod_norm(mat[r][col] + v, p);
        };
        if (cr.sign == 1) {
          // (1 - t) on o_arc, +t on in_arc, -1 on out_arc
          add_entry(o_arc, 1 - t);
          add_entry(in_arc, t);
          add_entry(out_arc, -1);
        } else {
          // Multiplied by t: (t - 1) on o_arc, +1 on in_arc, -t on out_arc
          add_entry(o_arc, t - 1);
          add_entry(in_arc, 1);
          add_entry(out_arc, -t);
        }
      }
      ys[idx] = det_mod_p(std::move(mat), p);
    }
    return interpolate_mod_p(xs, ys, p);
  };

  auto c1 = eval_det_poly(P1);
  auto c2 = eval_det_poly(P2);

  // CRT to signed integer (only supports coeffs within +/- (P1*P2)/2 ~ 5e17)
  int64_t inv_p1_mod_p2 = mod_inv(P1 % P2, P2);
  std::vector<int64_t> raw_coeffs(c1.size(), 0);
  for (size_t i = 0; i < c1.size(); ++i) {
    int64_t k = (static_cast<__int128>(mod_norm(c2[i] - c1[i], P2)) *
                 inv_p1_mod_p2) %
                P2;
    __int128 val = c1[i] + static_cast<__int128>(k) * P1;
    __int128 mod_prod = static_cast<__int128>(P1) * P2;
    if (val > mod_prod / 2) val -= mod_prod;
    raw_coeffs[i] = static_cast<int64_t>(val);
  }

  // Strip leading/trailing zeros
  int first = 0;
  while (first < static_cast<int>(raw_coeffs.size()) && raw_coeffs[first] == 0) {
    first++;
  }
  int last = static_cast<int>(raw_coeffs.size()) - 1;
  while (last >= first && raw_coeffs[last] == 0) {
    last--;
  }
  if (first > last) {
    res.sym_coeffs = {0};
    res.det_k = 0;
    return res;
  }

  std::vector<int64_t> trimmed(raw_coeffs.begin() + first,
                               raw_coeffs.begin() + last + 1);
  int64_t sum = 0;
  for (int64_t v : trimmed) sum += v;
  assert(sum == 1 || sum == -1);
  if (sum == -1) {
    for (int64_t& v : trimmed) v = -v;
  }
  // Check palindromic symmetry
  int len = static_cast<int>(trimmed.size());
  assert(len % 2 == 1);
  for (int i = 0; i < len / 2; ++i) {
    assert(trimmed[i] == trimmed[len - 1 - i]);
  }
  int mid = len / 2;
  res.sym_coeffs.resize(mid + 1);
  for (int k = 0; k <= mid; ++k) {
    res.sym_coeffs[k] = trimmed[mid + k];
  }

  // Evaluate at t = -1
  int64_t val_m1 = res.sym_coeffs[0];
  for (int k = 1; k <= mid; ++k) {
    int64_t sign_k = (k % 2 == 0) ? 1 : -1;
    val_m1 += 2 * sign_k * res.sym_coeffs[k];
  }
  res.det_k = std::abs(val_m1);
  int64_t r8 = mod_norm(res.det_k, 8);
  assert(r8 == 1 || r8 == 3 || r8 == 5 || r8 == 7);
  res.arf = (r8 == 1 || r8 == 7) ? 0 : 1;
  return res;
}

// ============================================================================
// Cube of resolutions & differential builders (Khovanov, Lee, Bar-Natan F_2[H])
// ============================================================================

struct Smoothing {
  int n_circles = 0;
  // For each of the 2*n_cross endpoints (cross_idx*4 + slot), which circle id [0..n_circles-1]
  // Wait: simpler, for each crossing e, we just need the circle id of its two pairs!
  // Let c0[e] = circle id of (a,b) in 0-smoothing or (a,d) in 1-smoothing;
  // c1[e] = circle id of (c,d) in 0-smoothing or (b,c) in 1-smoothing.
  std::vector<int> c_first;
  std::vector<int> c_second;
  // Wait: to map circles from state u to u' = u ^ (1 << e), we just trace edge-to-circle!
  std::vector<int> edge_to_circle;  // indexed by edge label [1..max_edge]
};

Smoothing compute_smoothing(const PDData& pd, uint32_t state) {
  Smoothing sm;
  int max_e = pd.max_edge;
  std::vector<int> p(max_e + 1);
  std::iota(p.begin(), p.end(), 0);
  auto find_p = [&](auto& self, int x) -> int {
    return p[x] == x ? x : (p[x] = self(self, p[x]));
  };
  auto unite_p = [&](int x, int y) {
    x = find_p(find_p, x);
    y = find_p(find_p, y);
    if (x != y) p[y] = x;
  };
  std::vector<bool> active(max_e + 1, false);
  for (int e = 0; e < pd.n_cross; ++e) {
    const auto& cr = pd.crossings[e];
    active[cr.a] = active[cr.b] = active[cr.c] = active[cr.d] = true;
    if (((state >> e) & 1U) == 0) {
      unite_p(cr.a, cr.b);
      unite_p(cr.c, cr.d);
    } else {
      unite_p(cr.a, cr.d);
      unite_p(cr.b, cr.c);
    }
  }
  sm.edge_to_circle.assign(max_e + 1, -1);
  std::unordered_map<int, int> root_to_cid;
  for (int e = 1; e <= max_e; ++e) {
    if (active[e]) {
      int r = find_p(find_p, e);
      auto it = root_to_cid.find(r);
      if (it == root_to_cid.end()) {
        int id = sm.n_circles++;
        root_to_cid[r] = id;
        sm.edge_to_circle[e] = id;
      } else {
        sm.edge_to_circle[e] = it->second;
      }
    }
  }
  return sm;
}

struct Generator {
  uint32_t state;
  uint32_t mask;  // bit k == 1 means circle k carries v_-, 0 means v_+
  int q_deg;
};

enum class DiffKind {
  Khovanov,
  Lee,
  BarNatanF2
};

// Build sparse differential matrix from weight r to weight r+1.
// Returns columns: col j is vector of (row_idx, coeff_mod_p).
struct SparseEdge {
  uint32_t row;
  int64_t coeff;
};

// Encode states at weight r and r+1, and build exact differential cols.
struct LevelData {
  std::vector<uint32_t> states;
  std::vector<Smoothing> smoothings;
  std::vector<uint32_t> state_gen_offset;
  std::vector<Generator> gens;
};

LevelData build_level(const PDData& pd, int r) {
  LevelData lvl;
  if (r < 0 || r > pd.n_cross) return lvl;
  uint32_t limit = 1U << pd.n_cross;
  uint32_t offset = 0;
  for (uint32_t s = 0; s < limit; ++s) {
    if (__builtin_popcount(s) == r) {
      Smoothing sm = compute_smoothing(pd, s);
      lvl.states.push_back(s);
      lvl.state_gen_offset.push_back(offset);
      int nc = sm.n_circles;
      uint32_t nmask = 1U << nc;
      for (uint32_t mask = 0; mask < nmask; ++mask) {
        int n_minus = __builtin_popcount(mask);
        int deg_v = nc - 2 * n_minus;
        int q = deg_v + r + pd.n_pos - 2 * pd.n_neg;
        lvl.gens.push_back({s, mask, q});
      }
      offset += nmask;
      lvl.smoothings.push_back(std::move(sm));
    }
  }
  return lvl;
}

std::vector<std::vector<SparseEdge>> build_differential(
    const PDData& pd, const LevelData& src, const LevelData& dst,
    DiffKind kind, int64_t p) {
  std::vector<std::vector<SparseEdge>> cols(src.gens.size());
  if (src.gens.empty() || dst.gens.empty()) return cols;

  std::unordered_map<uint32_t, uint32_t> dst_state_idx;
  dst_state_idx.reserve(dst.states.size() * 2 + 1);
  for (uint32_t i = 0; i < dst.states.size(); ++i) {
    dst_state_idx[dst.states[i]] = i;
  }

  for (uint32_t si = 0; si < src.states.size(); ++si) {
    uint32_t s = src.states[si];
    const Smoothing& sm_s = src.smoothings[si];
    uint32_t src_base = src.state_gen_offset[si];
    int nc_s = sm_s.n_circles;
    uint32_t nmask_s = 1U << nc_s;

    for (int e = 0; e < pd.n_cross; ++e) {
      if ((s >> e) & 1U) continue;
      uint32_t ns = s | (1U << e);
      uint32_t di = dst_state_idx[ns];
      const Smoothing& sm_d = dst.smoothings[di];
      uint32_t dst_base = dst.state_gen_offset[di];
      int nc_d = sm_d.n_circles;

      // Edge sign: (-1)^{# of 1-bits below e in s}
      int bits_below = __builtin_popcount(s & ((1U << e) - 1U));
      int64_t edge_sign = (bits_below % 2 == 0) ? 1 : (p - 1);

      const auto& cr = pd.crossings[e];
      // Identify active circles in src (at a, b, c, d) and dst
      int sa = sm_s.edge_to_circle[cr.a];
      int sc = sm_s.edge_to_circle[cr.c];
      int da = sm_d.edge_to_circle[cr.a];
      int dc = sm_d.edge_to_circle[cr.c];
      // Note: in 0-smoothing, (a,b) and (c,d) are paired, so sa == sb and sc == sd.
      // In 1-smoothing, (a,d) and (b,c) are paired, so da == dd and db == dc.

      // Map passive circles: src circle k -> dst circle map_s_to_d[k]
      //Wait: find mapping for all circles via edges!
      std::vector<int> s_to_d(nc_s, -1);
      for (int edge = 1; edge <= pd.max_edge; ++edge) {
        int cs = sm_s.edge_to_circle[edge];
        if (cs >= 0 && s_to_d[cs] == -1) {
          s_to_d[cs] = sm_d.edge_to_circle[edge];
        }
      }

      if (nc_s == nc_d + 1) {
        // MERGE: sa != sc merge into da (= dc)
        assert(sa != sc && da == dc);
        int target_d = da;
        // Precompute passive mask mapping: for src mask, clear sa and sc, map rest
        std::vector<int> passive_s;
        for (int k = 0; k < nc_s; ++k) {
          if (k != sa && k != sc) passive_s.push_back(k);
        }
        for (uint32_t m = 0; m < nmask_s; ++m) {
          uint32_t base_dm = 0;
          for (int k : passive_s) {
            if ((m >> k) & 1U) base_dm |= (1U << s_to_d[k]);
          }
          int ba = (m >> sa) & 1U;
          int bc = (m >> sc) & 1U;
          uint32_t col_idx = src_base + m;
          if (ba == 0 && bc == 0) {
            // v_+ * v_+ -> v_+
            cols[col_idx].push_back({dst_base + base_dm, edge_sign});
          } else if (ba != bc) {
            // v_+ * v_- or v_- * v_+ -> v_-
            cols[col_idx].push_back(
                {dst_base + (base_dm | (1U << target_d)), edge_sign});
          } else {
            // v_- * v_-
            if (kind == DiffKind::Lee) {
              // v_- * v_- -> v_+
              cols[col_idx].push_back({dst_base + base_dm, edge_sign});
            } else if (kind == DiffKind::BarNatanF2) {
              // v_- * v_- -> v_- (H=1)
              cols[col_idx].push_back(
                  {dst_base + (base_dm | (1U << target_d)), edge_sign});
            }
            // Khovanov: 0
          }
        }
      } else {
        // SPLIT: sa == sc splits into da != dc
        assert(nc_d == nc_s + 1 && sa == sc && da != dc);
        std::vector<int> passive_s;
        for (int k = 0; k < nc_s; ++k) {
          if (k != sa) passive_s.push_back(k);
        }
        for (uint32_t m = 0; m < nmask_s; ++m) {
          uint32_t base_dm = 0;
          for (int k : passive_s) {
            if ((m >> k) & 1U) base_dm |= (1U << s_to_d[k]);
          }
          int ba = (m >> sa) & 1U;
          uint32_t col_idx = src_base + m;
          if (ba == 0) {
            // v_+ -> v_+ x v_- + v_- x v_+ (+ H v_+ x v_+ in BN)
            cols[col_idx].push_back(
                {dst_base + (base_dm | (1U << dc)), edge_sign});
            cols[col_idx].push_back(
                {dst_base + (base_dm | (1U << da)), edge_sign});
            if (kind == DiffKind::BarNatanF2) {
              cols[col_idx].push_back({dst_base + base_dm, edge_sign});
            }
          } else {
            // v_- -> v_- x v_- (+ v_+ x v_+ in Lee)
            cols[col_idx].push_back(
                {dst_base + (base_dm | (1U << da) | (1U << dc)), edge_sign});
            if (kind == DiffKind::Lee) {
              cols[col_idx].push_back({dst_base + base_dm, edge_sign});
            }
          }
        }
      }
    }
  }
  return cols;
}

// ============================================================================
// Exact sparse linear algebra over F_p for Khovanov Betti numbers
// ============================================================================

uint32_t rank_sparse_mod_p(const std::vector<std::vector<SparseEdge>>& cols,
                           int64_t p) {
  std::unordered_map<uint32_t, std::vector<SparseEdge>> pivots;
  uint32_t rnk = 0;
  for (const auto& orig_col : cols) {
    if (orig_col.empty()) continue;
    // Copy and combine duplicates
    std::map<uint32_t, int64_t> cur;
    for (const auto& e : orig_col) {
      cur[e.row] = mod_norm(cur[e.row] + e.coeff, p);
      if (cur[e.row] == 0) cur.erase(e.row);
    }
    while (!cur.empty()) {
      auto it_piv = cur.begin();
      uint32_t r = it_piv->first;
      int64_t c = it_piv->second;
      auto p_it = pivots.find(r);
      if (p_it == pivots.end()) {
        // Normalize pivot row to leading 1
        int64_t inv = mod_inv(c, p);
        std::vector<SparseEdge> norm_col;
        norm_col.reserve(cur.size());
        for (const auto& kv : cur) {
          norm_col.push_back(
              {kv.first,
               static_cast<int64_t>((static_cast<__int128>(kv.second) * inv) %
                                    p)});
        }
        pivots[r] = std::move(norm_col);
        rnk++;
        break;
      } else {
        for (const auto& pe : p_it->second) {
          int64_t nv =
              mod_norm(cur[pe.row] - static_cast<__int128>(c) * pe.coeff, p);
          if (nv == 0)
            cur.erase(pe.row);
          else
            cur[pe.row] = nv;
        }
      }
    }
  }
  return rnk;
}

// Compute Khovanov Betti numbers (i, j) -> dim over F_p
std::map<std::pair<int, int>, int> compute_khovanov_betti(const PDData& pd,
                                                         int64_t p) {
  std::map<std::pair<int, int>, int> betti;
  if (pd.n_cross == 0) {
    betti[{0, 1}] = 1;
    betti[{0, -1}] = 1;
    return betti;
  }

  // Group generators by (r, q) since Khovanov differential preserves q!
  // Build level-by-level to keep memory low!
  std::vector<LevelData> levels(pd.n_cross + 1);
  for (int r = 0; r <= pd.n_cross; ++r) {
    levels[r] = build_level(pd, r);
  }

  // Map (r, q) -> rank of d^{r, q}: C^{r, q} -> C^{r+1, q}
  // and dim C^{r, q}
  std::map<std::pair<int, int>, int> dims;
  std::map<std::pair<int, int>, int> ranks;

  for (int r = 0; r <= pd.n_cross; ++r) {
    for (const auto& g : levels[r].gens) {
      dims[{r, g.q_deg}]++;
    }
  }

  for (int r = 0; r < pd.n_cross; ++r) {
    auto cols =
        build_differential(pd, levels[r], levels[r + 1], DiffKind::Khovanov, p);
    // Partition cols by src q_deg
    std::map<int, std::vector<std::vector<SparseEdge>>> by_q;
    for (size_t cidx = 0; cidx < cols.size(); ++cidx) {
      if (!cols[cidx].empty()) {
        int q = levels[r].gens[cidx].q_deg;
        by_q[q].push_back(std::move(cols[cidx]));
      }
    }
    for (auto& kv : by_q) {
      ranks[{r, kv.first}] = static_cast<int>(rank_sparse_mod_p(kv.second, p));
    }
  }

  for (const auto& kv : dims) {
    int r = kv.first.first;
    int q = kv.first.second;
    int d_rq = kv.second;
    int rk_out = ranks[{r, q}];
    int rk_in = (r > 0) ? ranks[{r - 1, q}] : 0;
    int h = d_rq - rk_out - rk_in;
    assert(h >= 0);
    if (h > 0) {
      betti[{r - pd.n_neg, q}] = h;
    }
  }
  return betti;
}

// ============================================================================
// Exact s-invariant computation over F_p (Lee for p != 2, BarNatan for p == 2)
// ============================================================================

// Compute kernel basis of a matrix (cols: src_dim columns, rows in [0, dst_dim))
// using sparse column operations (tracking column combinations).
struct EchelonVec {
  std::map<uint32_t, int64_t> entries;
};

int compute_s_invariant(const PDData& pd, DiffKind kind, int64_t p) {
  assert(pd.n_components == 1);
  if (pd.n_cross == 0) return 0;

  int r0 = pd.n_neg;
  LevelData lvl_m1 = (r0 > 0) ? build_level(pd, r0 - 1) : LevelData{};
  LevelData lvl_0 = build_level(pd, r0);
  LevelData lvl_p1 = (r0 < pd.n_cross) ? build_level(pd, r0 + 1) : LevelData{};

  size_t n0 = lvl_0.gens.size();
  assert(n0 > 0);

  // Build d^{-1} (B^0 generators) and d^0 (to find Z^0 = ker d^0)
  std::vector<std::vector<SparseEdge>> cols_m1 =
      (r0 > 0) ? build_differential(pd, lvl_m1, lvl_0, kind, p)
               : std::vector<std::vector<SparseEdge>>{};
  std::vector<std::vector<SparseEdge>> cols_0 =
      (r0 < pd.n_cross) ? build_differential(pd, lvl_0, lvl_p1, kind, p)
                        : std::vector<std::vector<SparseEdge>>{};

  // Order generators of C^0 by ASCENDING q_deg so that row-reduction of Z^0
  // produces a canonical basis whose leading coordinates directly filter F^q!
  std::vector<uint32_t> asc_order(n0);
  std::iota(asc_order.begin(), asc_order.end(), 0);
  std::sort(asc_order.begin(), asc_order.end(), [&](uint32_t a, uint32_t b) {
    if (lvl_0.gens[a].q_deg != lvl_0.gens[b].q_deg)
      return lvl_0.gens[a].q_deg < lvl_0.gens[b].q_deg;
    return a < b;
  });
  std::vector<uint32_t> pos_of_gen(n0);
  for (size_t pos = 0; pos < n0; ++pos) pos_of_gen[asc_order[pos]] = pos;

  // Step 1: Compute exact basis of Z^0 = ker(d^0) via column reduction on d^0,
  // tracking the companion vector in C^0 (in asc_order coordinates!).
  std::unordered_map<uint32_t, std::pair<std::map<uint32_t, int64_t>,
                                         std::map<uint32_t, int64_t>>>
      pivots_d0;  // pivot_row_in_Cp1 -> (reduced_image, preimage_combo)
  std::vector<std::map<uint32_t, int64_t>> z0_basis;

  for (size_t idx = 0; idx < n0; ++idx) {
    uint32_t g_idx = asc_order[idx];
    std::map<uint32_t, int64_t> img;
    if (!cols_0.empty()) {
      for (const auto& e : cols_0[g_idx]) {
        img[e.row] = mod_norm(img[e.row] + e.coeff, p);
        if (img[e.row] == 0) img.erase(e.row);
      }
    }
    std::map<uint32_t, int64_t> pre;
    pre[static_cast<uint32_t>(idx)] = 1;

    while (!img.empty()) {
      uint32_t r = img.begin()->first;
      int64_t c = img.begin()->second;
      auto it = pivots_d0.find(r);
      if (it == pivots_d0.end()) {
        int64_t inv = mod_inv(c, p);
        for (auto& kv : img)
          kv.second = (static_cast<__int128>(kv.second) * inv) % p;
        for (auto& kv : pre)
          kv.second = (static_cast<__int128>(kv.second) * inv) % p;
        pivots_d0[r] = {std::move(img), std::move(pre)};
        goto next_col;
      } else {
        for (const auto& kv : it->second.first) {
          int64_t nv =
              mod_norm(img[kv.first] - static_cast<__int128>(c) * kv.second, p);
          if (nv == 0)
            img.erase(kv.first);
          else
            img[kv.first] = nv;
        }
        for (const auto& kv : it->second.second) {
          int64_t nv =
              mod_norm(pre[kv.first] - static_cast<__int128>(c) * kv.second, p);
          if (nv == 0)
            pre.erase(kv.first);
          else
            pre[kv.first] = nv;
        }
      }
    }
    // img == 0 => pre is in ker(d^0) = Z^0!
    z0_basis.push_back(std::move(pre));
  next_col:;
  }

  // Step 2: Echelon-reduce z0_basis using smallest asc_order coordinate as pivot!
  // After this, any vector in z0_echelon with min_pos >= pos0 spans Z^0 \cap F^{q(pos0)}!
  std::map<uint32_t, std::map<uint32_t, int64_t>> z0_echelon;
  for (auto vec : z0_basis) {
    while (!vec.empty()) {
      uint32_t lead = vec.begin()->first;
      int64_t c = vec.begin()->second;
      auto it = z0_echelon.find(lead);
      if (it == z0_echelon.end()) {
        int64_t inv = mod_inv(c, p);
        for (auto& kv : vec)
          kv.second = (static_cast<__int128>(kv.second) * inv) % p;
        z0_echelon[lead] = std::move(vec);
        break;
      } else {
        for (const auto& kv : it->second) {
          int64_t nv =
              mod_norm(vec[kv.first] - static_cast<__int128>(c) * kv.second, p);
          if (nv == 0)
            vec.erase(kv.first);
          else
            vec[kv.first] = nv;
        }
      }
    }
  }

  // Step 3: Build row-reduced basis of B^0 = im(d^{-1}) in asc_order coordinates!
  std::unordered_map<uint32_t, std::map<uint32_t, int64_t>> b0_pivots;
  auto insert_into_b0 = [&](std::map<uint32_t, int64_t> vec) -> bool {
    while (!vec.empty()) {
      uint32_t lead = vec.begin()->first;
      int64_t c = vec.begin()->second;
      auto it = b0_pivots.find(lead);
      if (it == b0_pivots.end()) {
        int64_t inv = mod_inv(c, p);
        for (auto& kv : vec)
          kv.second = (static_cast<__int128>(kv.second) * inv) % p;
        b0_pivots[lead] = std::move(vec);
        return true;
      } else {
        for (const auto& kv : it->second) {
          int64_t nv =
              mod_norm(vec[kv.first] - static_cast<__int128>(c) * kv.second, p);
          if (nv == 0)
            vec.erase(kv.first);
          else
            vec[kv.first] = nv;
        }
      }
    }
    return false;
  };

  for (const auto& col : cols_m1) {
    if (col.empty()) continue;
    std::map<uint32_t, int64_t> vec;
    for (const auto& e : col) {
      uint32_t pos = pos_of_gen[e.row];
      vec[pos] = mod_norm(vec[pos] + e.coeff, p);
      if (vec[pos] == 0) vec.erase(pos);
    }
    insert_into_b0(std::move(vec));
  }

  // Verify dim(Z^0) - dim(B^0) == 2
  size_t dim_z0 = z0_echelon.size();
  size_t dim_b0 = b0_pivots.size();
  assert(dim_z0 >= dim_b0 && dim_z0 - dim_b0 == 2);

  // Step 4: Sweep from HIGHEST q downward (iterating z0_echelon in reverse!),
  // adding Z^0 basis vectors into b0_pivots (a copy) to track dim((Z^0 \cap F^q + B^0) / B^0)!
  int s_max = -1000000;
  int s_min = -1000000;
  int found_jumps = 0;

  // Group z0_echelon vectors by their leading q_deg
  std::map<int, std::vector<std::map<uint32_t, int64_t>>, std::greater<int>>
      z0_by_q;
  for (const auto& kv : z0_echelon) {
    int q = lvl_0.gens[asc_order[kv.first]].q_deg;
    z0_by_q[q].push_back(kv.second);
  }

  for (const auto& q_group : z0_by_q) {
    int q = q_group.first;
    for (const auto& v : q_group.second) {
      if (insert_into_b0(v)) {
        found_jumps++;
        if (found_jumps == 1)
          s_max = q;
        else if (found_jumps == 2)
          s_min = q;
      }
    }
  }
  assert(found_jumps == 2);
  assert(s_max - s_min == 2);
  return (s_max + s_min) / 2;
}

// ============================================================================
// Exact Bar-Natan F_2[H] persistent homology & H-torsion spectrum
// ============================================================================

struct HTorsionTerm {
  int i;       // homological degree of generator (the killed class in H^i)
  int j;       // quantum degree of generator
  int k;       // torsion order: F_2[H]/(H^k)
  int count;
};

struct BarNatanF2Report {
  int s_f2 = 0;
  std::vector<HTorsionTerm> torsion;  // sorted by (k, i, j)
  int total_torsion_summands = 0;
  int max_k = 0;
};

BarNatanF2Report compute_barnatan_f2_persistence(const PDData& pd) {
  BarNatanF2Report rep;
  if (pd.n_cross == 0) {
    rep.s_f2 = 0;
    return rep;
  }

  std::vector<LevelData> levels(pd.n_cross + 1);
  for (int r = 0; r <= pd.n_cross; ++r) {
    levels[r] = build_level(pd, r);
  }

  // Build descending-q order for each level r
  std::vector<std::vector<uint32_t>> desc_order(pd.n_cross + 1);
  std::vector<std::vector<uint32_t>> pos_of_gen(pd.n_cross + 1);
  for (int r = 0; r <= pd.n_cross; ++r) {
    size_t n = levels[r].gens.size();
    desc_order[r].resize(n);
    std::iota(desc_order[r].begin(), desc_order[r].end(), 0);
    std::sort(desc_order[r].begin(), desc_order[r].end(),
              [&](uint32_t a, uint32_t b) {
                if (levels[r].gens[a].q_deg != levels[r].gens[b].q_deg)
                  return levels[r].gens[a].q_deg > levels[r].gens[b].q_deg;
                return a < b;
              });
    pos_of_gen[r].resize(n);
    for (size_t pos = 0; pos < n; ++pos) {
      pos_of_gen[r][desc_order[r][pos]] = static_cast<uint32_t>(pos);
    }
  }

  // Track which generators at each level are paired (either killer or killed)
  std::vector<std::vector<bool>> is_killer(pd.n_cross + 1);
  std::vector<std::vector<bool>> is_killed(pd.n_cross + 1);
  for (int r = 0; r <= pd.n_cross; ++r) {
    is_killer[r].assign(levels[r].gens.size(), false);
    is_killed[r].assign(levels[r].gens.size(), false);
  }

  std::map<std::tuple<int, int, int>, int> torsion_counts;

  for (int r = 0; r < pd.n_cross; ++r) {
    auto raw_cols = build_differential(pd, levels[r], levels[r + 1],
                                       DiffKind::BarNatanF2, 2);
    size_t n_src = levels[r].gens.size();
    size_t n_dst = levels[r + 1].gens.size();
    size_t n_words = (n_dst + 63) / 64;
    std::vector<uint64_t> work(n_words, 0ULL);
    // Map row_pos -> reduced column vector in pos_of_gen[r+1] coordinates
    std::unordered_map<uint32_t, std::vector<uint32_t>> pivots;
    pivots.reserve(std::min(n_src, n_dst) * 2 + 16);

    for (size_t src_pos = 0; src_pos < n_src; ++src_pos) {
      uint32_t g_src = desc_order[r][src_pos];
      int max_w = -1;
      for (const auto& e : raw_cols[g_src]) {
        uint32_t p_idx = pos_of_gen[r + 1][e.row];
        int w_idx = static_cast<int>(p_idx >> 6);
        work[w_idx] ^= (1ULL << (p_idx & 63));
        if (w_idx > max_w) max_w = w_idx;
      }

      while (max_w >= 0) {
        while (max_w >= 0 && work[max_w] == 0ULL) max_w--;
        if (max_w < 0) break;
        int bit = 63 - __builtin_clzll(work[max_w]);
        uint32_t low_pos = static_cast<uint32_t>((max_w << 6) + bit);
        auto it = pivots.find(low_pos);
        if (it == pivots.end()) {
          // Extract sparse pivot vector from work[0..max_w] and clear work!
          std::vector<uint32_t> piv_vec;
          for (int wi = 0; wi <= max_w; ++wi) {
            uint64_t val = work[wi];
            if (val == 0ULL) continue;
            work[wi] = 0ULL;
            uint32_t base = static_cast<uint32_t>(wi) << 6;
            while (val) {
              int b = __builtin_ctzll(val);
              piv_vec.push_back(base + static_cast<uint32_t>(b));
              val &= (val - 1ULL);
            }
          }
          pivots[low_pos] = std::move(piv_vec);
          is_killer[r][src_pos] = true;
          // Assert not already a killer in r+1 (d^2 = 0 invariant!)
          assert(!is_killer[r + 1][low_pos]);
          is_killed[r + 1][low_pos] = true;

          int q_src = levels[r].gens[g_src].q_deg;
          int q_dst = levels[r + 1].gens[desc_order[r + 1][low_pos]].q_deg;
          assert(q_dst >= q_src && (q_dst - q_src) % 2 == 0);
          int k_order = (q_dst - q_src) / 2;
          if (k_order >= 1) {
            int i_hom = (r + 1) - pd.n_neg;
            torsion_counts[{i_hom, q_dst, k_order}]++;
            rep.total_torsion_summands++;
            rep.max_k = std::max(rep.max_k, k_order);
          }
          break;
        } else {
          for (uint32_t r_idx : it->second) {
            work[r_idx >> 6] ^= (1ULL << (r_idx & 63));
          }
        }
      }
    }
  }

  // Verify unpaired bars: must be exactly 2, both at r == pd.n_neg (i == 0), with q diff 2!
  std::vector<std::pair<int, int>> unpaired;
  for (int r = 0; r <= pd.n_cross; ++r) {
    for (size_t pos = 0; pos < levels[r].gens.size(); ++pos) {
      if (!is_killer[r][pos] && !is_killed[r][pos]) {
        int i_hom = r - pd.n_neg;
        int q = levels[r].gens[desc_order[r][pos]].q_deg;
        unpaired.push_back({i_hom, q});
      }
    }
  }
  assert(unpaired.size() == 2);
  assert(unpaired[0].first == 0 && unpaired[1].first == 0);
  int q_hi = std::max(unpaired[0].second, unpaired[1].second);
  int q_lo = std::min(unpaired[0].second, unpaired[1].second);
  assert(q_hi - q_lo == 2);
  rep.s_f2 = (q_hi + q_lo) / 2;

  for (const auto& kv : torsion_counts) {
    rep.torsion.push_back({std::get<0>(kv.first), std::get<1>(kv.first),
                           std::get<2>(kv.first), kv.second});
  }
  return rep;
}

// ============================================================================
// JSON parser for input & printer for output
// ============================================================================

std::vector<std::array<int, 4>> parse_pd_string(const std::string& s) {
  std::vector<std::array<int, 4>> out;
  std::vector<int> nums;
  for (size_t i = 0; i < s.size();) {
    if (std::isdigit(static_cast<unsigned char>(s[i])) || s[i] == '-') {
      size_t j = i;
      if (s[j] == '-') j++;
      while (j < s.size() && std::isdigit(static_cast<unsigned char>(s[j])))
        j++;
      nums.push_back(std::stoi(s.substr(i, j - i)));
      i = j;
    } else {
      i++;
    }
  }
  if (nums.size() % 4 != 0) {
    std::cerr << "PD input integer count must be multiple of 4.\n";
    std::exit(2);
  }
  for (size_t i = 0; i < nums.size(); i += 4) {
    out.push_back({nums[i], nums[i + 1], nums[i + 2], nums[i + 3]});
  }
  return out;
}

void print_betti_json(const std::map<std::pair<int, int>, int>& betti) {
  std::cout << "{";
  bool first = true;
  for (const auto& kv : betti) {
    if (!first) std::cout << ",";
    first = false;
    std::cout << "\"" << kv.first.first << "," << kv.first.second
              << "\":" << kv.second;
  }
  std::cout << "}";
}

// Compute Jones polynomial V_K(q) from Khovanov Betti numbers:
// chi_q = sum (-1)^i dim(Kh^{i,j}) q^j = (q + q^{-1}) * V_K(q)
std::map<int, int64_t> compute_jones_from_betti(
    const std::map<std::pair<int, int>, int>& betti) {
  std::map<int, int64_t> chi;
  for (const auto& kv : betti) {
    int i = kv.first.first;
    int j = kv.first.second;
    int64_t sgn = (i % 2 == 0) ? 1 : -1;
    chi[j] += sgn * kv.second;
    if (chi[j] == 0) chi.erase(j);
  }
  // Divide chi(q) by (q + q^{-1}), i.e. q * chi(q) / (q^2 + 1)
  std::map<int, int64_t> v;
  while (!chi.empty()) {
    int max_j = chi.rbegin()->first;
    int64_t c = chi.rbegin()->second;
    int deg = max_j - 1;  // c * q^{max_j} comes from c * q^{deg} * q
    v[deg] += c;
    if (v[deg] == 0) v.erase(deg);
    chi[max_j] -= c;
    if (chi[max_j] == 0) chi.erase(max_j);
    chi[max_j - 2] -= c;
    if (chi[max_j - 2] == 0) chi.erase(max_j - 2);
  }
  return v;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc < 2) {
    std::cerr << "Usage: khovanov_engine \"[[1,5,2,4],...]\" [--no-kh-f3]\n";
    return 1;
  }
  bool compute_f3_kh = true;
  bool compute_f32003_kh = true;
  bool compute_lee_s = true;
  for (int i = 2; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg == "--no-kh-f3") compute_f3_kh = false;
    if (arg == "--only-f2") {
      compute_f3_kh = false;
      compute_f32003_kh = false;
    }
    if (arg == "--fast-f2") {
      compute_f3_kh = false;
      compute_f32003_kh = false;
      compute_lee_s = false;
    }
  }

  auto t0 = std::chrono::steady_clock::now();
  auto raw = parse_pd_string(argv[1]);
  PDData pd = parse_and_validate_pd(raw);
  if (pd.n_components != 1) {
    std::cerr << "Expected 1-component knot, got " << pd.n_components << "\n";
    return 2;
  }

  AlexanderResult alex = compute_alexander(pd);
  BarNatanF2Report bn = compute_barnatan_f2_persistence(pd);
  int s_q = 0, s_f3 = 0;
  if (compute_lee_s) {
    s_q = compute_s_invariant(pd, DiffKind::Lee, 32003);
    s_f3 = compute_s_invariant(pd, DiffKind::Lee, 3);
  }
  auto kh_f2 = compute_khovanov_betti(pd, 2);
  auto jones = compute_jones_from_betti(kh_f2);

  std::map<std::pair<int, int>, int> kh_f3, kh_q;
  if (compute_f3_kh) kh_f3 = compute_khovanov_betti(pd, 3);
  if (compute_f32003_kh) kh_q = compute_khovanov_betti(pd, 32003);

  auto t1 = std::chrono::steady_clock::now();
  double ms =
      std::chrono::duration_cast<std::chrono::microseconds>(t1 - t0).count() /
      1000.0;

  std::cout << "{";
  std::cout << "\"n_cross\":" << pd.n_cross << ",";
  std::cout << "\"n_pos\":" << pd.n_pos << ",";
  std::cout << "\"n_neg\":" << pd.n_neg << ",";
  std::cout << "\"det_k\":" << alex.det_k << ",";
  std::cout << "\"arf\":" << alex.arf << ",";
  std::cout << "\"alexander_sym\":[";
  for (size_t i = 0; i < alex.sym_coeffs.size(); ++i) {
    if (i) std::cout << ",";
    std::cout << alex.sym_coeffs[i];
  }
  std::cout << "],";
  std::cout << "\"jones\":{";
  {
    bool first = true;
    for (const auto& kv : jones) {
      if (!first) std::cout << ",";
      first = false;
      std::cout << "\"" << kv.first << "\":" << kv.second;
    }
  }
  std::cout << "},";
  if (compute_lee_s) {
    std::cout << "\"s_Q\":" << s_q << ",";
    std::cout << "\"s_F3\":" << s_f3 << ",";
  } else {
    std::cout << "\"s_Q\":null,\"s_F3\":null,";
  }
  std::cout << "\"s_F2\":" << bn.s_f2 << ",";
  std::cout << "\"bn_f2_max_k\":" << bn.max_k << ",";
  std::cout << "\"bn_f2_torsion_count\":" << bn.total_torsion_summands << ",";
  std::cout << "\"bn_f2_torsion\":[";
  for (size_t i = 0; i < bn.torsion.size(); ++i) {
    if (i) std::cout << ",";
    std::cout << "{\"i\":" << bn.torsion[i].i << ",\"j\":" << bn.torsion[i].j
              << ",\"k\":" << bn.torsion[i].k
              << ",\"count\":" << bn.torsion[i].count << "}";
  }
  std::cout << "],";
  std::cout << "\"kh_F2\":";
  print_betti_json(kh_f2);
  if (compute_f3_kh) {
    std::cout << ",\"kh_F3\":";
    print_betti_json(kh_f3);
  }
  if (compute_f32003_kh) {
    std::cout << ",\"kh_Q\":";
    print_betti_json(kh_q);
  }
  std::cout << ",\"elapsed_ms\":" << ms;
  std::cout << "}\n";
  return 0;
}
