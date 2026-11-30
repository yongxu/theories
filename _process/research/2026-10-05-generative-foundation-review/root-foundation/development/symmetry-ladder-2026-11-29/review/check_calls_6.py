#!/usr/bin/env python3
"""Sixth part (joined-6): check_calls_5.py run against joined-6, its 39 + 74 claims kept as they were
and extended with every call claimed in lanes/{Q3,M3,C3,P3}/REPORT.md ("is a call of", "is its case",
"derived", "through", "by", "via", "calls"), and with the docstrings those claims point at where the
report names the callee only there. For each claim, check that the callee's name occurs in the
caller's proof text in the joined-6 Lean. One claim of lane C3 is a negative one ("this one does
not" go through a theorem); it is listed apart, and its expected verdict is no.

Read-only. Run: python3 -I check_calls_6.py > calls-table-6.md  (paths are absolute).

A caller is found by the suffix of its full name (namespaces tracked) in the named file.
Proof text: the declaration block from its first ':=' (or first line starting with '|' when the
proof is by equations), up to the next declaration, doc comment or 'end'.
Match: the callee's dotted name, or a suffix of it with at least two components (one when the
callee has one), occurs as an identifier token (possibly inside a longer qualified name); else
the last component as a bare token (an opened namespace); else as dot notation ('.cancel').
The last two are reported as such and were checked by hand.
One level of indirection is also reported: a helper named in the proof, defined in the joined
files, whose own proof names the callee.
"""
import re, sys, pathlib

ROOT = pathlib.Path('/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-6')
FILES = sorted(list((ROOT / 'overlay/Becoming').glob('*.lean')) + list((ROOT / 'symmetry-ladder').glob('*.lean')))

DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)')
NS = re.compile(r'^\s*namespace\s+(\S+)')
SEC = re.compile(r'^\s*section\b\s*(\S*)')
END = re.compile(r'^\s*end\b\s*(\S*)')

def parse(path):
    lines = path.read_text().splitlines()
    stack = []          # list of (kind, name)
    decls = []          # (fullname, start, kind)
    starts = []
    for i, ln in enumerate(lines):
        m = NS.match(ln)
        if m:
            stack.append(('ns', m.group(1))); starts.append(i); continue
        m = SEC.match(ln)
        if m and not ln.strip().startswith('section_'):
            stack.append(('sec', m.group(1))); starts.append(i); continue
        m = END.match(ln)
        if m and stack:
            stack.pop(); starts.append(i); continue
        m = DECL.match(ln)
        if m:
            prefix = '.'.join(n for k, n in stack if k == 'ns')
            full = (prefix + '.' if prefix else '') + m.group(2)
            decls.append((full, i, m.group(1)))
            starts.append(i)
        elif ln.lstrip().startswith('/--') or ln.lstrip().startswith('/-!'):
            starts.append(i)
    starts = sorted(set(starts))
    out = {}
    for full, i, kind in decls:
        nxt = next((s for s in starts if s > i), len(lines))
        block = '\n'.join(lines[i:nxt])
        k = block.find(':=')
        if k < 0:
            mm = re.search(r'^\s*\|', block, re.M)
            k = mm.start() if mm else 0
        out.setdefault(full, []).append((path, i + 1, block[k:]))
    return out

INDEX = {}
for f in FILES:
    for full, entries in parse(f).items():
        INDEX.setdefault(full, []).extend(entries)

def find(caller, filehint):
    hits = []
    for full, entries in INDEX.items():
        if full == caller or full.endswith('.' + caller):
            for e in entries:
                if filehint in e[0].name:
                    hits.append((full,) + e)
    return hits

def tok(name):
    # a qualified longer name ending in `name` also counts (preceding '.' allowed)
    return re.compile(r'(?<![A-Za-z0-9_\'])' + re.escape(name) + r'(?![A-Za-z0-9_\'])')

def bare(name):
    # the last component alone, not after a '.', as under an `open` of its namespace
    return re.compile(r'(?<![A-Za-z0-9_\'.])' + re.escape(name) + r'(?![A-Za-z0-9_\'])')

def match(callee, text):
    parts = callee.split('.')
    need = min(2, len(parts))
    for n in range(len(parts), need - 1, -1):
        suf = '.'.join(parts[-n:])
        if tok(suf).search(text):
            return 'yes', suf
    last = parts[-1]
    if len(parts) > 1 and bare(last).search(text):
        return 'yes (bare name, namespace opened)', last
    if re.search(r'\.' + re.escape(last) + r'(?![A-Za-z0-9_\'])', text):
        return 'yes (dot notation .%s)' % last, last
    return 'no', None

def indirect(callee, text):
    names = set(re.findall(r'[A-Za-z_][A-Za-z0-9_\'.]*', text))
    found = []
    for full, entries in INDEX.items():
        short = full.split('.')
        if any(n == full or full.endswith('.' + n) for n in names if '.' in n or len(n) > 3):
            for (_, _, body) in entries:
                if match(callee, body)[0].startswith('yes'):
                    found.append(full)
    return sorted(set(found))

# (caller, file hint, callee, where the claim is made)
CLAIMS = [
    ('kept_unseen_kept', 'SymmetryLadder', 'triconj_le_both', 'LADDER 29, 54; RESULT 20'),
    ('triconj_le_both', 'ConjugatePairing', 'triconj', 'RESULT 20 ("which is triconj plus conj_unique")'),
    ('triconj_le_both', 'ConjugatePairing', 'conj_unique', 'RESULT 20'),
    ('SymmetryLadder.Storage.course', 'SymmetryLadder', 'WeightedCourses.Storage.course', 'LADDER 31, 76, 176; RESULT 22, 31'),
    ('SymmetryLadder.Storage.cycle', 'SymmetryLadder', 'WeightedCourses.Storage.cycle', 'same'),
    ('SymmetryLadder.no_storage_of_gaining_cycle', 'SymmetryLadder', 'WeightedCourses.no_storage_of_gaining_cycle', 'same'),
    ('SymmetryLadder.conserving_of_two_way', 'SymmetryLadder', 'WeightedCourses.conserving_of_two_way', 'same'),
    ('SymmetryLadder.Conserving.course', 'SymmetryLadder', 'WeightedCourses.Conserving.course', 'same'),
    ('SymmetryLadder.Conserving.same_net', 'SymmetryLadder', 'WeightedCourses.Conserving.same_net', 'same'),
    ('SymmetryLadder.dissipative_is_storage', 'SymmetryLadder', 'WeightedCourses.dissipative_is_storage', 'same'),
    ('SymmetryLadder.Storage.pullback', 'SymmetryLadder', 'WeightedCourses.Storage.pullback', 'same'),
    ('course_by_weighted', 'RealStorage', 'WeightedCourses.Storage.course', 'LADDER 76; RESULT 56'),
    ('cycle_nonneg_by_weighted', 'RealStorage', 'WeightedCourses.Storage.cycle', 'LADDER 76; RESULT 56'),
    ('Specker3.noGlobal', 'WeightedCourses', 'Potential.cycle', 'LADDER 35 ("follow from the potential law")'),
    ('CHSH4.noGlobal', 'WeightedCourses', 'Potential.cycle', 'LADDER 35'),
    ('CycleEdges.even_of_potential', 'WeightedCourses', 'Gluing.Cycle.met_iff_even', 'LADDER 35'),
    ('logMoment_conj', 'ConjugateDV', 'dvObjective_le_riskSensitiveValue', 'LADDER 54'),
    ('logMoment_conj', 'ConjugateDV', 'dvObjective_tiltedLaw', 'LADDER 54'),
    ('logMoment_conj', 'ConjugateDV', 'donsker_varadhan_isLUB', 'LADDER 21, 144 ("is the landed donsker_varadhan_isLUB in conjugate form")'),
    ('conj_eq_logMoment', 'ConjugateDV', 'conj_unique', 'LADDER 21 ("By uniqueness")'),
    ("conj'_eq_klCost", 'ConjugateDV', "conj'_unique", 'LADDER 21 ("By uniqueness")'),
    ('entails_iff_within_kernel', 'SymmetryLadder', 'postFixed_guardBoxOp_iff', 'LADDER 60'),
    ('not_entails_of_kernel', 'SymmetryLadder', 'entails_iff_within_kernel', 'LADDER 60 ("re-derives Closed.not_entails from it")'),
    ('gap_zero_by_markov', 'OpennessStorage', 'spread_eq_zero', 'LADDER 98; RESULT 94'),
    ('square_fixed_iff_gap_zero', 'OpennessStorage', 'avg_sq_of_conserved', 'LADDER 98; RESULT 94'),
    ('conserved_and_square_iff_by_gap', 'OpennessStorage', 'square_fixed_iff_gap_zero', 'LADDER 98; RESULT 94 ("from the two")'),
    ('conserved_and_square_iff_by_gap', 'OpennessStorage', 'gap_zero_iff_const_along', 'same'),
    ('conserved_and_square_iff_by_kraus', 'KrausConserved', 'fixed_and_square_iff_commute', 'LADDER 100 ("a proof term that calls the quantum law")'),
    ('core_erased_eq', 'RecurrentCore', 'Law.Lossless.cancel', 'LADDER 104 ("by calls of Recurrence\'s laws")'),
    ('coreLaw_lossless', 'RecurrentCore', 'Law.lossless_of_returns', 'LADDER 104 (same sentence)'),
    ('classical_gap_of_conserved', 'SchwarzGap', 'avg_sq_of_conserved', 'LADDER 118'),
    ('commutator_sum_sq_by_intertwine', 'SchwarzGap', 'intertwine_sum_sq', 'LADDER 118 ("the same sum at B = A")'),
    ('family_blind_on_open_course', 'ReturnInReadings', 'blind_on_open_course', 'LADDER 122; RESULT 129'),
    ('never_returns_of_unfolds', 'ReturnInReadings', 'Unfolds.never_returns', 'LADDER 122'),
    ('blind_on_open_course', 'ReturnInReadings', 'revisits_within', 'LADDER 162 ("is Recurrence\'s revisits_within")'),
    ('eventually_returning', 'ReturnInReadings', 'reads_orbit', 'LADDER 162 ("carried back by reads_orbit")'),
    ('eventually_returning', 'ReturnInReadings', 'idempotent_scale_of_list', 'LADDER 162 ("the third part\'s core theorem at the reduced law"; callee read as the list theorem)'),
    ('reflectionPairing', 'ReflectionPairing', 'reflections_keep_mutually', 'RESULT 51'),
    ('eq_zero_of_absorbing_as_case', 'LocksAndSpread', 'eq_zero_of_reach_set', 'RESULT 123 ("the lock law and its case")'),
]

# The fifth part's claims, from the four push lanes' reports.
CLAIMS_5 = [
    # lane Q
    ('faithful_of_unital', 'SchwarzGap', 'dualFaithful_iff_posDef', 'Q G4 ("this call at Φ(1) = 1")'),
    ('fixed_iff_commute_of_unital', 'SchwarzGap', 'fixed_iff_commute_of_faithful_state', 'Q G5 ("its case")'),
    ('fixed_square_of_faithful_state', 'SchwarzGap', 'fixed_iff_commute_of_faithful_state', 'Q G5 ("corollaries")'),
    ('covariant_of_fixed_of_faithful_state', 'SchwarzGap', 'fixed_iff_commute_of_faithful_state', 'Q G5 ("corollaries")'),
    ('wallChannel_no_faithful_state', 'SchwarzGap', 'fixed_iff_commute_of_faithful_state', 'Q G5 walls ("from (a)")'),
    ('iterZeroGap_stable_from_sq', 'SchwarzGap', 'Becoming.Kernel.Enriched.antitone_chain_stabilizes', 'Q G58 ("by calling")'),
    ('iterZeroGap_stabilizes', 'SchwarzGap', 'iterZeroGap_stable_from_sq', 'Q G58 ("now calls")'),
    ('zeroGap_iterates_stabilize', 'SchwarzGap', 'zeroGap_iterates_stabilize_by_sq', 'Q G58 ("now calls")'),
    ('zeroGap_iterates_stabilize_by_sq', 'SchwarzGap', 'iterZeroGap_stable_from_sq', 'Q G58 ("the explicit bound")'),
    ('covariant_of_phase', 'KrausConserved', 'covariant_of_mixing', 'Q G27 ("its diagonal case")'),
    ('ampDamp_symmetry_without_conserved', 'GeneratorExchange', 'ampDampFam_symmetry_without_conserved', 'Q G28 ("the case a = 4/5, b = 3/5")'),
    ('SymmetryLadderF.commutator_sum_sq', 'KrausConserved', 'intertwine_sum_sq', 'Q G57 ("the B = A case")'),
    ('SymmetryLadderF.adjoint_one', 'KrausConserved', 'adjoint_one', 'Q G57 ("now calls"; the operator layer\'s lemma by dot notation)'),
    ('commutator_sum_sq_by_intertwine', 'SchwarzGap', 'SymmetryLadderF.commutator_sum_sq', 'Q G57 ("now calls")'),
    ('ampDamp_Z_covariant', 'GeneratorExchange', 'covariant_of_mixing', 'Q G57 ("via the mixing law")'),
    ('SymmetryLadderF.Zm_conjTranspose', 'KrausConserved', 'SymmetryLadderD.Zm_conjTranspose', 'Q public names ("aliases")'),
    ('SymmetryLadderF.ampDamp_kraus_phase', 'KrausConserved', 'SymmetryLadderD.ampDamp_Z_phase', 'Q public names ("aliases")'),
    # lane M
    ('SymmetryLadderD.spread_eq_zero', 'MarkovConserved', 'gap_eq_zero', 'M G45 ("a call of gap_eq_zero")'),
    ('succ_eq_of_max', 'OpennessStorage', 'succ_eq_of_local_max', 'M G44 ("one-line calls at A = Absorbing P")'),
    ('le_zero_of_absorbing', 'OpennessStorage', 'le_zero_of_reach_set', 'M G44'),
    ('SymmetryLadderG.eq_zero_of_absorbing', 'OpennessStorage', 'eq_zero_of_reach_set', 'M G44'),
    ('eq_of_agree_absorbing', 'OpennessStorage', 'eq_of_agree_reach_set', 'M G44'),
    ('gap_absorbing', 'OpennessStorage', 'absorbing_off', 'M G44 ("from absorbing_off")'),
    ('eq_zero_of_absorbing_as_case', 'LocksAndSpread', 'SymmetryLadderG.eq_zero_of_absorbing', 'M G44 ("is a call")'),
    ('SymmetryLadderD.conserved_and_square_iff', 'MarkovConserved', 'conserved_and_square_iff_at', 'M G43 ("one proof, through the gap")'),
    ('conserved_and_square_iff_at', 'MarkovConserved', 'gap_eq_zero', 'M G43 ("from gap_eq_zero and gap_eq_zero_iff_at")'),
    ('conserved_and_square_iff_at', 'MarkovConserved', 'gap_eq_zero_iff_at', 'M G43 (same)'),
    ('conserved_and_square_iff_by_gap', 'OpennessStorage', 'SymmetryLadderD.conserved_and_square_iff', 'M G43 ("are calls")'),
    ('gap_zero_iff_const_along', 'OpennessStorage', 'gap_eq_zero_iff_at', 'M G43 ("are calls")'),
    ('gap_zero_by_markov', 'OpennessStorage', 'SymmetryLadderD.gap_eq_zero', 'M G45 (gap_zero_by_markov now calls gap_eq_zero, the lemma spread_eq_zero calls)'),
    ('square_le_iff_const_along', 'MarkovConserved', 'square_le_iff_const_along_at', 'M G10 ("square_le_iff_const_along(_at)")'),
    ('gaps_sum_tendsto_absorbed', 'LocksAndSpread', 'gaps_sum_tendsto_classes', 'M G6 ("a case of the general")'),
    ('SymmetryLadderJ.conserved_eq_sum', 'LocksAndSpread', 'conserved_eq_sum_classes', 'M G7 ("a call through classReps_absorbing, classLimit_absorbing")'),
    ('SymmetryLadderJ.conserved_eq_sum', 'LocksAndSpread', 'classReps_absorbing', 'M G7 (same)'),
    ('SymmetryLadderJ.conserved_eq_sum', 'LocksAndSpread', 'classLimit_absorbing', 'M G7 (same)'),
    ('TwoState.coarsen_fixed_iff', 'TwoStateFlow', 'coarsen_fixed_iff_gen', 'M G16 ("calls through P_eq_gen")'),
    ('TwoState.coarsen_fixed_iff', 'TwoStateFlow', 'P_eq_gen', 'M G16'),
    ('TwoState.tv_coarsen_iter', 'TwoStateFlow', 'tv_coarsen_iter_gen', 'M G16'),
    ('TwoState.tv_tendsto_zero_iff', 'TwoStateFlow', 'tv_tendsto_zero_iff_gen', 'M G16'),
    ('spread_absorbing', 'OpennessStorage', 'spread_eq_zero_of_end', 'M G71 ("kept as a call")'),
    ('position_conserved', 'OpennessStorage', 'harmonic_not_constant_along_steps', 'M G46 ("kept ... as an alias")'),
    # lane C2
    ('idempotent_scale_of_image_list', 'CoarserSteps', 'period_of_image_list', 'C2 G18 ("through period_of_image_list")'),
    ('idempotent_scale_of_list', 'CoarserSteps', 'idempotent_scale_of_image_list', 'C2 G18 ("the cases N = 0")'),
    ('period_of_list', 'CoarserSteps', 'period_of_image_list', 'C2 G18 ("the cases N = 0")'),
    ('coreFamily_residue', 'RecurrentCore', 'coreLaw_orbit_mod', 'C2 G14 ("through coreLaw_orbit_mod")'),
    ('coreFamily_invertible', 'RecurrentCore', 'coreFamily_two_sided', 'C2 G14 ("its left half")'),
    ('blind_on_open_course', 'ReturnInReadings', 'blind_from_every_step', 'C2 G17 ("the case N = 0")'),
    ('present_forgets_as_case', 'ReturnInReadings', 'blind_from_every_step', 'C2 G17 ("proved by the call")'),
    ('survives_iff_told_apart', 'CoarserSteps', 'OperationRoles.merged_iff_all_invariant_readings', 'C2 G22 and page edit line 11 ("is ... at coarser T k"; module off the build, lane: "not a new join")'),
    ('unfolding_new', 'ReturnInReadings', 'stages_new_of_unfolds', 'C2 G34'),
    ('unfoldLaw_never_returns', 'ReturnInReadings', 'unfolding_new', 'C2 G34 ("reproved through Prod.snd and unfolding_new")'),
    ('reaches_returning_of_list', 'RecurrentCore', 'returns_from_list_length', 'C2 G47'),
    ('returns_from_list_length', 'RecurrentCore', 'Law.returns_of_reachable', 'C2 G47 ("a call of")'),
    ('unlisted_of_never_returns', 'RecurrentCore', 'orbit_unlisted_of_never_returns', 'C2 G48 ("a call of")'),
    ('periodic_mul', 'CoarserSteps', 'Identification.periodic_whole', 'C2 G53 ("a call of")'),
    ('orbit_succ', 'ReturnInReadings', 'Law.succ_orbit', 'C2 G55'),
    ('succ_never_returns', 'ReturnInReadings', 'Law.succ_open', 'C2 G55'),
    # lane P
    ('biconj_le_both', 'ConjugatePairing', "triconj'", "P G9 (\"by triconj' and conj'_unique\")"),
    ('biconj_le_both', 'ConjugatePairing', "conj'_unique", 'P G9 (same)'),
    ('unseen_kept_unseen', 'SymmetryLadder', 'biconj_le_both', 'P G9 ("calls biconj_le_both")'),
    ('klCost_biconj', 'ConjugateDV', 'biconj_le_both', 'P G9 ("calls biconj_le_both")'),
    ('logMoment_biconj', 'ConjugateDV', 'triconj_le_both', 'P G9 ("calls triconj_le_both")'),
    ('unseen_thrice', 'SymmetryLadder', 'kept_unseen_kept', 'P G50 ("kept_unseen_kept read through ...")'),
    ('unseen_thrice', 'SymmetryLadder', 'kept_iff_unseen_of_symm', 'P G50 (same)'),
    ('unseen_thrice', 'SymmetryLadder', 'kept_congr', 'P G50 (same)'),
    ('unseen_thrice', 'SymmetryLadder', 'unseen_congr', 'P G50 (same)'),
    ('MerminPeres.line_not_edges', 'WeightedCourses', 'oddCount_not_readings', 'P G1 ("case of the general")'),
    ('oddCount_not_readings', 'WeightedCourses', 'readings_flip', 'P G1 ("on readings_flip, parity_value_flip")'),
    ('oddCount_not_readings', 'WeightedCourses', 'parity_value_flip', 'P G1 (same)'),
    ('MerminPeres.row_not_edges', 'WeightedCourses', 'line_not_edges', 'P G1 ("is a call")'),
    ('CycleEdges.exists_potential_iff', 'WeightedCourses', 'Gluing.Cycle.met_iff_even', 'P G23 ("by met_iff_even")'),
    ('MapFamily.reaches_symm', 'SymmetryLadder', 'MapFamily.reaches_symm_iff', 'P G12 ("is a call")'),
    ('closed_iff_storage_cost', 'SymmetryLadder', 'closed_iff_storage_levels', 'P G24 ("its case")'),
    ('not_entails_of_kernel', 'SymmetryLadder', 'Closed.not_entails', 'P G49 ("not_entails_of_kernel := Closed.not_entails ...")'),
]

# The sixth part's claims, from the four fix-and-push lanes' reports (BRIEF-8).
CLAIMS_6 = [
    # lane Q3
    ('heisenberg_fixed_iff_commute_of_isometry', 'GeneratorExchange', 'heisenberg_fixed_iff_commute', 'Q3 2 ("calls heisenberg_fixed_iff_commute")'),
    ('heisenberg_fixed_iff_commute_of_isometry', 'GeneratorExchange', 'mul_eq_one_comm', 'Q3 2 ("with U * Uᴴ = 1 from mul_eq_one_comm")'),
    ('trace_conj_eq_iff_commute', 'GeneratorExchange', 'Matrix.ext_iff_trace_mul_left', 'Q3 not counted (docstring names it)'),
    ('conj_fixed_iff_commute', 'SchwarzGap', 'SymmetryLadderD.heisenberg_fixed_iff_commute_of_isometry', 'Q3 not counted (head item 5 rests on conj_fixed_iff_commute; its docstring cites this)'),
    ('fixed_iff_commute_of_isometry', 'KrausConserved', 'fixed_and_square_iff_commute', 'Q3 1 (docstring: "so this is fixed_and_square_iff_commute")'),
    ('fixed_iff_commute_of_isometry', 'KrausConserved', 'adjoint_one', 'Q3 1 (docstring: "fixed by adjoint_one")'),
    ('covariant_of_fixed_isometry', 'KrausConserved', 'fixed_iff_commute_of_isometry', 'Q3 1 (docstring: "by fixed_iff_commute_of_isometry")'),
    ('covariant_of_fixed_isometry', 'KrausConserved', 'covariant_of_commute', 'Q3 1 (docstring: "and covariant_of_commute")'),
    ('apply_adjoint_of_gap_zero', 'SchwarzGap', 'gap_eq_zero_iff', 'Q3 3 (docstring: "(gap_eq_zero_iff)")'),
    ('stableAut_symm_apply', 'SchwarzGap', 'apply_adjoint_of_gap_zero', 'Q3 3 (docstring: "(apply_adjoint_of_gap_zero)")'),
    ('stableAut_symm_apply', 'SchwarzGap', 'dualFaithful_iff_posDef', 'Q3 3 (docstring)'),
    ('stable_star_inverse_of_unital', 'SchwarzGap', 'gap_conjTranspose_eq_zero_of_unital', 'Q3 3 ("on the way")'),
    ('stable_star_inverse_of_unital', 'SchwarzGap', 'iterate_adjoint_conjTranspose', 'Q3 3 ("on the way")'),
    ('stable_star_inverse_of_unital', 'SchwarzGap', 'apply_adjoint_of_gap_zero', 'Q3 3'),
    ('gap_conjTranspose_eq_zero_of_unital', 'SchwarzGap', 'trace_adjoint_of_unital', 'Q3 3 ("on the way")'),
    ('mem_multDomain_iff_gap_zero_of_unital', 'SchwarzGap', 'gap_conjTranspose_eq_zero_of_unital', 'Q3 3 ("on the way"; docstring)'),
    ('dualFaithful_of_faithful_state', 'SchwarzGap', 'psd_eq_zero_of_trace_mul_posDef', 'Q3 4 (docstring)'),
    ('fixed_mem_multDomain_of_faithful_state', 'SchwarzGap', 'fixed_iff_commute_of_faithful_state', 'Q3 4 (docstring)'),
    ('faithful_state_not_unital', 'SchwarzGap', 'fixed_iff_commute_of_faithful_state', 'Q3 7 ("fixed_iff_commute_of_faithful_state applies")'),
    ('faithful_state_not_unital', 'SchwarzGap', 'classical_apply_eq', 'Q3 7 ("helper classical_apply_eq")'),
    # lane M3
    ('gaps_sum_tendsto_spread', 'LocksAndSpread', 'gaps_sum_tendsto_absorbed', 'M3 2 ("a call of gaps_sum_tendsto_absorbed")'),
    ('gaps_sum_tendsto_spread', 'LocksAndSpread', 'conserved_eq_sum', 'M3 2 (same)'),
    ('gaps_sum_tendsto_spread', 'LocksAndSpread', 'sum_absorbLimit_eq_one', 'M3 2 (same)'),
    ('gaps_sum_tendsto_spread', 'LocksAndSpread', 'two_valued_variance', 'M3 2 ("through the new two_valued_variance")'),
    ('telescope_sq', 'LocksAndSpread', 'SymmetryLadderG.telescope', 'M3 6 ("a call of SymmetryLadderG.telescope at m = M = 0")'),
    ('telescope_sq', 'LocksAndSpread', 'avgPow_sub', 'M3 6 ("through avgPow_sub, avgPow_const")'),
    ('telescope_sq', 'LocksAndSpread', 'avgPow_const', 'M3 6 (same)'),
    ('const_along_iff_commute', 'MarkovConserved', 'SymmetryLadderD.const_along_nonzero_iff_commute', 'M3 7 ("const_along_iff_commute is a call")'),
    ('P_eigen_iff', 'TwoStateFlow', 'gen_eigen_iff', 'M3 8 (docstring: "the case a = b = (1 - l) / 2 of gen_eigen_iff")'),
    # lane C3
    ('period_of_image_list', 'CoarserSteps', 'Learning.lasso_of_held', 'C3 2 ("a call of Learning.lasso_of_held")'),
    ('period_of_image_list', 'CoarserSteps', 'periodic_beyond', 'C3 2 ("through periodic_beyond")'),
    ('orbit_lasso_of_list', 'CoarserSteps', 'Learning.lasso_of_held', 'C3 2 ("is lasso_of_held with the start raised")'),
    ('blockRead_not_eventually_periodic', 'ReturnInReadings', 'blockRead_not_periodic', 'C3 7 ("from blockRead_not_periodic")'),
    ('blockRead_not_eventually_periodic', 'ReturnInReadings', 'Identification.periodic_whole', 'C3 7 ("through Identification.periodic_whole")'),
    ('core_reach_returns', 'RecurrentCore', 'MapFamily.reaches_symm', 'C3 8 ("keeps its MapFamily.reaches_symm proof")'),
    ('core_reach_returns', 'RecurrentCore', 'inCore_orbit', 'C3 8 ("derived inside by inCore_orbit")'),
    ('revisits_from_within', 'ReturnInReadings', 'revisits_within', 'C3 9 (docstring: "the core\'s pigeonhole lemma revisits_within read from step N")'),
    ('blind_from_every_step', 'ReturnInReadings', 'revisits_from_within', 'C3 9 ("blind_from_every_step is its call")'),
    ('blind_of_unfolds', 'ReturnInReadings', 'never_returns_of_unfolds', 'C3 10 ("still called by blind_of_unfolds")'),
    ('unfoldLaw_never_returns', 'ReturnInReadings', 'unfolding_new', 'C3 10 (docstring)'),
    ('returns_iff_reachable_of_period', 'RecurrentCore', 'idempotent_scale_iff', 'C3 X5 ("through idempotent_scale_iff")'),
    ('returns_iff_reachable_of_period', 'RecurrentCore', 'inCore_iff_returns', 'C3 X5 (docstring)'),
    ('returns_iff_reachable_of_period', 'RecurrentCore', 'inCore_iff_reachable', 'C3 X5 (docstring)'),
    ('pred_no_uniform_period', 'RecurrentCore', 'Law.pred_drawn_keeps', 'C3 X5 ("by Law.pred_drawn_keeps")'),
    ('pred_no_uniform_period', 'RecurrentCore', 'returns_iff_reachable_of_period', 'C3 X5 (wall for its premise)'),
    ('present_forgets_as_case', 'ReturnInReadings', 'blind_from_every_step', 'C3 X6 ("proved by one call of blind_from_every_step")'),
    # lane P3
    ('readings_iff_counted', 'WeightedCourses', 'readings_of_counted', 'P3 2 ("the if half readings_of_counted")'),
    ('readings_iff_counted', 'WeightedCourses', 'threeCounted_not_readings', 'P3 2 ("the new step is threeCounted_not_readings")'),
    ('readings_iff_counted', 'WeightedCourses', 'oddCount_not_readings', 'P3 2 (docstring: "a count of one is odd")'),
    ('threeCounted_not_readings', 'WeightedCourses', 'Potential.and_differences', 'P3 2 ("via Potential.and_differences")'),
    ('potential_set_iff_counted', 'WeightedCourses', 'readings_iff_counted', 'P3 2 ("the same iff with the claims themselves")'),
    ('cycle_needs_commuting', 'WeightedCourses', 'append_right_cancel', 'P3 1 ("right-cancelling by the new append_right_cancel")'),
    ('potential_set_iff_form', 'WeightedCourses', 'potential_set_of_form', 'P3 3 (docstring)'),
    ('potential_set_iff_form', 'WeightedCourses', 'form_of_potential_set', 'P3 3 (docstring)'),
    ('closure_symm_iff_dne', 'SymmetryLadder', 'closure_symm_gives_dne', 'P3 4 (docstring: "the forward direction")'),
    ('closure_symm_iff_dne', 'SymmetryLadder', 'closure_symm_unrefuted', 'P3 4 (docstring: "the other")'),
]

# Negative claims: the caller's proof should NOT name the callee.
NOT_CLAIMS_6 = [
    ('unfoldLaw_never_returns', 'ReturnInReadings', 'never_returns_of_unfolds', 'C3 10 ("this one does not" go through it)'),
    ('unfoldLaw_never_returns', 'ReturnInReadings', 'unfolds_congr_stages', 'C3 10 (same)'),
]

CLAIMS = [c + ('4',) for c in CLAIMS] + [c + ('5',) for c in CLAIMS_5] + [c + ('6',) for c in CLAIMS_6]

def check(caller, hint, callee):
    hits = find(caller, hint)
    if not hits:
        return None, 'caller not found', ''
    if len(hits) > 1:
        locs = ', '.join('%s:%d' % (h[1].name, h[2]) for h in hits)
        return None, 'caller ambiguous (%s)' % locs, ''
    full, path, line, text = hits[0]
    verdict, suf = match(callee, text)
    extra = ''
    if verdict == 'no':
        ind = indirect(callee, text)
        if ind:
            extra = 'indirect through ' + ', '.join(ind)
    return '%s (%s:%d)' % (full, path.name, line), verdict, extra or (suf or '')

def main():
    rows = []
    for caller, hint, callee, where, part in CLAIMS:
        loc, verdict, note = check(caller, hint, callee)
        rows.append((part, loc or caller, callee, verdict, note, where))
    w = sys.stdout.write
    w('Call check of the sixth part, against joined-6 (review/scratch/check_calls_6.py). Part 4: the\n'
      '39 claims of calls-table.md; part 5: the 74 claims of lanes/{Q,M,C2,P}/REPORT.md, both re-run\n'
      'unchanged; part 6: the claims of lanes/{Q3,M3,C3,P3}/REPORT.md.\n\n')
    w('| part | caller (file:line) | claimed callee | in proof text | matched as / note | claim made at |\n|---|---|---|---|---|---|\n')
    for r in rows:
        w('| %s | `%s` | `%s` | %s | %s | %s |\n' % r)
    w('\nNegative claims of part 6 (expected: no)\n\n| caller (file:line) | callee it should not name | in proof text | note | claim made at |\n|---|---|---|---|---|\n')
    neg = []
    for caller, hint, callee, where in NOT_CLAIMS_6:
        loc, verdict, note = check(caller, hint, callee)
        neg.append(verdict)
        w('| `%s` | `%s` | %s | %s | %s |\n' % (loc or caller, callee, verdict, note, where))
    for part in ('4', '5', '6'):
        sel = [r for r in rows if r[0] == part]
        n_yes = sum(1 for r in sel if r[3].startswith('yes'))
        w('\nPart %s: %d claims, %d yes, %d other\n' % (part, len(sel), n_yes, len(sel) - n_yes))
    n_yes = sum(1 for r in rows if r[3].startswith('yes'))
    w('\nAll: %d claims, %d yes, %d other\n' % (len(rows), n_yes, len(rows) - n_yes))
    w('Negative claims: %d, %d no as expected\n' % (len(neg), sum(1 for v in neg if v == 'no')))

if __name__ == '__main__':
    main()
