# Cross-Tradition Wisdom Pass Proposal for `w-aesthetic-mirror-and-learning` (`drafts/` Staging)

**Status:** Proposal parked cleanly in `drafts/` (`HA3` Route B). **Zero edits** made to `theories/becoming/results/wisdom/` or `tools/research/wisdom.py` (owned by active Row `SS1`). Ready for `SS1` / `WS` Stage 4B review, `wisdom.py check`, and blind second-reader scoring (`PROCESS.md` v7).

**Target Wisdom Node:** [`w-aesthetic-mirror-and-learning.json`](../../theories/becoming/results/wisdom/wisdoms/w-aesthetic-mirror-and-learning.json)  
**Primary Formal Record:** [`aesthetic-mirror-frustration-and-cognitive-learning.json`](../../theories/becoming/results/records/aesthetic-mirror-frustration-and-cognitive-learning.json) (`AestheticCognitionMirror`, `#118`) + Route B [`CrossFrontierFolding.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-mirror-deepening/AestheticMirrorDeepening/CrossFrontierFolding.lean) (Phase 2 verified in `AestheticMirrorDeepening`).

---

## 1. Reuse & Provenance Audit (Rule 5 & `PROCESS.md` Rules 1–3)

Per `PROCESS.md` Qualification Standard #3 (*a saying held elsewhere is cited, not copied*), existing store entries are cited by ID rather than duplicated. New proposed sayings distinguish strictly between:
- **`basis: "stored"`** (verbatim text verified in a git-tracked source file in `sources/`), and
- **`basis: "recalled"`** (`source_basis: "ai-knowledge"`, `quote_present: false`, flagged for primary-source verification before any stored-text claim).

| Tradition / Strand | Existing Store IDs (Cited, Not Copied) | New Proposed Sayings |
|---|---|---|
| **Zhuangzi (`chinese/daoist/zhuangzi`)** | `s-chinese-zhuangzi-fangsheng-fangsi` (`r-dt-deeper-themes`, `DS05.txt:21`) | `s-ha3-zhuangzi-chengxin-and-arbitration` (`stored`, `DS05.txt:20,28`), `s-ha3-zhuangzi-paoding-headroom` (`recalled`, `养生主`) |
| **Aristotle (`greek/peripatetic`)** | `s-cx-greek-aristotle-mean`, `s-cx-greek-aristotle-cleverness` (`r-greek-roman`); `s-greek-aristotle-many-judge` (`r-wt-greek-roman`) | None needed (cite existing IDs with new `w-aesthetic-mirror-and-learning` target links) |
| **Buddhist *dukkha*–Middle Way (`buddhist/pali/samyutta`)** | `s-buddhist-understanding-suffering` (`r-wt-buddhist`, `sn56.11:5.2`) | `s-ha3-buddhist-two-extremes-middle-way` (`stored`, `sn56.11:2.1–2.4`) |
| **Wabi-sabi (`japanese/aesthetic/wabi-sabi`)** | None found in `wisdom/passes/` | `s-ha3-japanese-wabi-sabi-imperfection` (`recalled`, `ai-knowledge`) |
| **Ashby (`science/systems-cybernetics`)** | `s-cx-syscyb-ashby-requisite-variety` (`r-systems-cybernetics`) | None needed (cite existing ID with new `T4` / `WindowOrder` links) |
| **Goodhart (`science/economics-politics-sociology`, `psychology-alignment-logic`)** | `s-cx-econ-goodhart-regularity`, `s-cx-pal-goodhart-taxonomy`, `s-cx-ma-vs-goodhart-and-lock-in` | None needed (cite existing IDs with new `T2` / `T4` links) |

---

## 2. Proposed New Sayings (JSONL-Ready Drafts)

### 2.1 Zhuangzi — Pre-formed Mind (`成心`) & No External Arbiter (`吾谁使正之`) (`stored`)
```json
{
  "id": "s-ha3-zhuangzi-chengxin-and-arbitration",
  "lang": "lzh",
  "script": "Hans",
  "system": "chinese/daoist/zhuangzi",
  "work": "《庄子·齐物论》",
  "locator": "夫随其成心而师之; 我与若，不能相知也……吾谁使正之",
  "period": "c. 4th–3rd c. BCE",
  "text": "夫随其成心而师之，谁独且无师乎？……我与若，不能相知也，则人固受其黮暗，吾谁使正之？使同乎若者正之，既与若同矣，恶能正之？使同乎我者正之，既同乎我矣，恶能正之？",
  "basis": "stored",
  "source": {
    "path": "sources/chinese-classical-texts/atlas-v9.1/evidence/texts/DS05.txt",
    "lines": [20, 28]
  },
  "renderings": [
    {
      "lang": "eng",
      "text": "If one follows a pre-formed mind and takes it as one's teacher, who would be without a teacher? ... You and I cannot know each other's case; people are bound in dimness—whom shall I have arbitrate? If someone who agrees with you arbitrates, already agreeing with you, how can they set it right? If someone who agrees with me arbitrates, already agreeing with me, how can they set it right?",
      "translator": "ha3-bridge-b working rendering",
      "source": "this proposal"
    }
  ],
  "derives_from": []
}
```

### 2.2 Zhuangzi — Cook Ding's Room to Turn (`游刃有余`) (`recalled`)
```json
{
  "id": "s-ha3-zhuangzi-paoding-headroom",
  "lang": "und",
  "system": "chinese/daoist/zhuangzi",
  "name": {
    "en": "Zhuangzi (Cook Ding): a blade with no thickness entering joints that have room"
  },
  "sense": {
    "en": "Recalled summary (no stored primary text in DS05.txt): Cook Ding's blade stays sharp for nineteen years because it passes through the open clearances between the ox's joints, whereas a hasty butcher strikes solid bone and blunts or breaks the edge."
  },
  "basis": "recalled",
  "source_basis": "ai-knowledge",
  "quote_present": false,
  "work": "《庄子·养生主》",
  "locator": "庖丁解牛 (not stored in DS05.txt, which cuts off at the section heading on line 8)"
}
```

### 2.3 Buddhist *dukkha*–Middle Way — Avoiding the Two Extremes (`stored`)
```json
{
  "id": "s-ha3-buddhist-two-extremes-middle-way",
  "lang": "pli",
  "script": "Latn",
  "scheme": "ISO 15919",
  "system": "buddhist/pali/samyutta",
  "work": "Saṁyutta Nikāya · Dhammacakkappavattanasutta",
  "locator": "SN 56.11 §2.1–2.4",
  "period": "Early Buddhist oral tradition, c. 5th–1st centuries BCE",
  "text": "Dveme, bhikkhave, antā pabbajitena na sevitabbā. ... Yo cāyaṁ kāmesu kāmasukhallikānuyogo hīno gammo pothujjaniko anariyo anatthasaṁhito, yo cāyaṁ attakilamathānuyogo dukkho anariyo anatthasaṁhito. Ete kho, bhikkhave, ubho ante anupagamma majjhimā paṭipadā tathāgatena abhisambuddhā",
  "basis": "stored",
  "source": {
    "path": "sources/world-traditions-texts/raw.githubusercontent.com/suttacentral__bilara-data/sn56.11_root-pli-ms.json",
    "keys": ["sn56.11:2.1", "sn56.11:2.3", "sn56.11:2.4"],
    "sha256": "c733b9ad6007f88b95bedd8904599f76d9b7fa999be2d56b9cd87c5acb4550d7"
  },
  "renderings": [
    {
      "lang": "eng",
      "text": "Bhikkhus, these two extremes should not be followed by one who has gone forth: indulgence in sensual pleasures (low, coarse, ignoble, unbeneficial) and self-mortification (dukkha / painful, ignoble, unbeneficial). Avoiding both extremes, the Tathāgata has awakened to the Middle Way.",
      "translator": "ha3-bridge-b working summary",
      "source": "this proposal"
    }
  ],
  "derives_from": [
    {"work": "Early Buddhist oral teaching of the Middle Way and Four Noble Truths", "kind": "school"}
  ]
}
```

### 2.4 Wabi-sabi — Unfinished Asymmetry & Perturbation Buffer (`recalled`)
```json
{
  "id": "s-ha3-japanese-wabi-sabi-imperfection",
  "lang": "und",
  "system": "japanese/aesthetic/wabi-sabi",
  "name": {
    "en": "Wabi-sabi: valuing deliberate incompleteness, asymmetry, and weathering (working summary)"
  },
  "sense": {
    "en": "Recalled working paraphrase (no stored Japanese primary text): Japanese wabi-sabi tea and craft traditions appreciate unforced irregularity, asymmetry, and weathering rather than slick perfection; structurally juxtaposed here (via divergence) with open slack, without claiming wabi-sabi states a formal perturbation theorem."
  },
  "basis": "recalled",
  "source_basis": "ai-knowledge",
  "quote_present": false,
  "work": "Japanese wabi-sabi tea/craft aesthetic tradition (general; e.g., Sen no Rikyū / Koren summaries)",
  "locator": "unverified primary locator"
}
```

---

## 3. Proposed Version-7 Links to `w-aesthetic-mirror-and-learning`

Each proposed link follows `PROCESS.md` v7 (`scope`, `divergence`, or `no-counterpart`), explicitly separating **true overlap** from **true divergence** and strictly honoring Non-Entailment 2 (`独 ⊭`: dynamics never entail values or practices).

| Saying ID | Target Theorem(s) in `w-aesthetic-mirror-and-learning` | Proposed Relation | True Overlap (`carries` / `neighbour`) | True Divergence (`source_adds` / `account_adds` / `独 ⊭`) |
|---|---|---|---|---|
| `s-ha3-zhuangzi-chengxin-and-arbitration` | `AestheticCognitionMirror.popularity_consensus_blind_to_hype_bubble`, `AestheticCognitionMirror.grounded_probe_separates_hype_bubble`, `HarmonyAesthetics.cut2_internal_four_not_entails_zhen` | `divergence` | Closed self-agreeing arbitration (`同乎若者正之`) mirrors consensus-surface circularity (`consensusSurface`) where an internal judge agreeing with the surface cannot distinguish grounded renewal from a hype bubble; breaking circularity requires an external port/cost probe (`grounded_probe_separates_hype_bubble`). | Zhuangzi's `成心` and `道隐于小成` diagnose epistemic/linguistic fixation (`彼是方生`) and advocate illumination (`以明`) without proving formal `CultureWorld` quotients or `WALL-T2` sybil/purchasable-probe failure (`1.000` pass when the probe itself is buyable). |
| `s-ha3-zhuangzi-paoding-headroom` | `AestheticCognitionMirror.satiation_repulsion_escapes_tong_vs_luan`, `AestheticCognitionMirror.excursion_exceeding_headroom_causes_irreversible_trauma`, `AestheticCognitionMirror.wabi_sabi_asymmetry_preserves_slack_and_open_future` | `divergence` | Navigating within joint clearance (`余地`) without colliding with solid obstacles mirrors staying inside headroom `res - floor` and protective `slack`, whereas overstepping headroom blunts/breaks (`乱` / `WALL-T1` shock breach). | `养生主` gives a skill-and-nourishing-life narrative (`依乎天理`), not a discrete `Nat` reserve floor, `tanh` MLP plasticity step, or `sigma = 3.0` Gaussian failure rate (`0.588` breach in `WALL-T1`); `独 ⊭` blocks turning skill preservation into an obligation. |
| `s-cx-greek-aristotle-mean` (existing) | `AestheticCognitionMirror.satiation_repulsion_escapes_tong_vs_luan`, `AestheticCognitionMirrorDynamics.aesthetic_cognitive_master_synthesis` (`T1` / `T5` plasticity sandwich) | `scope` / `divergence` (update target beside existing `two-sided-regulation`) | Two-sided ruin ("too much and too little both ruin") shares structural shape with `T1` (`Tong` frozen vs `Luan` rupture) and `T5` (`plasticity_gain_sharp_sandwich`: `g = 0` freeze, `0 < g < 2` contraction, `g > 2` escape). | Aristotle defines the mean as a state of character fixed by `phronēsis` (`ἀρετή`, normative excellence), whereas `T1`/`T5` prove only scalar/two-timescale dynamical bounds and `learning_persistence_leaves_value_open` (`独 ⊭`) blocks any derivation of virtue. |
| `s-cx-greek-aristotle-cleverness` (existing) | `AestheticCognitionMirror.static_partial_proxy_defeated_by_goodhart_hidden_drain`, `AestheticCognitionMirror.dynamic_six_gate_boundary_separations` (`独 ⊭`) | `divergence` | Cleverness (`δεινότης`) hitting whatever target is set without `phronēsis` parallels `T4` optimizing `staticPartialProxyScore` while breaking `真` (`portOpen = false`) and `善` (`downstreamSafe = false`). | `Nicomachean Ethics` VI.12 assumes a teleological good (`τὸ καλόν`); `T4` proves only mechanical proxy blindness and `EvaluativeIndependence` (`Gate (v)` cannot be computed from Gates `(i)–(iv)`). |
| `s-ha3-buddhist-two-extremes-middle-way` | `AestheticCognitionMirror.monotone_consonance_trapped_vs_dissonant_excursion`, `AestheticCognitionMirrorDynamics.plasticity_slack_sandwich_vs_collapse_and_forgetting` | `divergence` | Rejecting two ruinous extremes (`kāmasukhallikānuyogo` vs `attakilamathānuyogo dukkho`) structurally echoes avoiding both stagnant collapse (`同` / frozen plasticity) and destructive excess (`乱` / overshoot beyond headroom). | `SN 56.11` teaches the Noble Eightfold Path toward *nibbāna* and cessation of craving (*taṇhā*); formal `HA2`/`HA3` models address finite dynamical reserves, plasticity gain `0 < g < 2`, and `WALL-T5` shift breaches, not soteriology (`no-counterpart` remains on *dukkha* itself per `s-buddhist-understanding-suffering`). |
| `s-ha3-japanese-wabi-sabi-imperfection` | `AestheticCognitionMirror.wabi_sabi_asymmetry_preserves_slack_and_open_future` | `divergence` | Deliberate asymmetry and open space (`slack`) absorbing perturbation before touching reserve mirrors `wabi_sabi_asymmetry_preserves_slack_and_open_future` (contrasting viable slack against rigid zero-slack `同` and collapsed `乱`). | Traditional *wabi-sabi* invokes impermanence (*mujō*) and quietude as aesthetic/spiritual ideals (`美` / contemplative taste), whereas `T1` proves only that an explicit discrete `slack` buffer absorbs disturbances bounded by `slack + headroom` while `WALL-T1` breaches above it. |
| `s-cx-syscyb-ashby-requisite-variety` (existing) | `AestheticCognitionMirror.coarse_obs_score_admits_counterfeit_capture`, `AestheticCognitionMirror.stealth_detection_window_lower_bound`, + Route B `sixGate_lag_window_wall_via_windowOrder` | `scope` | A regulator/monitor whose observation quotient or window (`sixWordSurfaceObs`, `QueryBounded (lam + 1) lam`, `HistoryPolicy` with `w ≤ N + N - 2`) has strictly smaller discrimination capacity than the disturbance/state space cannot separate split continuations. | Ashby's law bounds outcome variety in a deterministic regulator table (`V(O) ≥ V(D)/V(R)`); `T4` + `CrossFrontierFolding` prove `CompIndist` zero-advantage, `TPR + TNR ≤ 1 + ε`, `2N - 1` `Pace` horizon, and `KL` split witnesses (`fiberSplit_kl_witness`). |
| `s-cx-econ-goodhart-regularity` / `s-cx-pal-goodhart-taxonomy` / `s-cx-ma-vs-goodhart-and-lock-in` (existing) | `AestheticCognitionMirror.static_partial_proxy_defeated_by_goodhart_hidden_drain`, `AestheticCognitionMirror.static_proxy_saturates_without_graded_weight`, `AestheticCognitionMirror.dynamic_six_gate_preserves_confluence_under_bounded_lag`, `AestheticCognitionMirror.stealth_burst_exceeds_headroom_beats_dynamic_six_gate`, + Route A `pace_derived_stealth_burst_beats_gate` | `scope` (with `true_divergence` preserved) | Making a coarse proxy (`staticPartialProxyScore`) the selection criterion drives hidden-port/downstream drain (`goodhartHiddenDrainDyn`) while raising the score for `0 < wXie ∨ 0 < wHe`; `T4` adds the constructive defense (`dynamic_six_gate_preserves_confluence_under_bounded_lag`) and its exact `2N - 1` stealth-burst limit (`WALL-T4`: `80/80` breach at step `2N - 1`), generalized by Route A to `Pace.StretchFixes`. | Goodhart (1975) and Manheim–Garrabrant (2018) treat statistical monetary/noisy-proxy breakdowns (`regressional`/`causal`); `T4` models deterministic channel omission with a saturation caveat (`static_proxy_saturates_without_graded_weight` at `wXie = wHe = 0`), while `PaceDerivedGateLag` derives `2N - 1 ≤ latency` from an assumed `Pace.StretchFixes` premise. |

---

## 4. Handoff Notes for `SS1`

1. Verify `DS05.txt` lines 20 & 28 and `sn56.11_root-pli-ms.json` (`sn56.11:2.1,2.3,2.4`) via `wisdom.py check` before ingestion.
2. Keep `s-ha3-zhuangzi-paoding-headroom` and `s-ha3-japanese-wabi-sabi-imperfection` explicitly tagged `"basis": "recalled", "source_basis": "ai-knowledge"` unless stored primary texts are added later under Rule 5.
3. Run blind second-reader checks (`wisdom.py second-read`) on the new links against `PROCESS.md` v7 before updating `w-aesthetic-mirror-and-learning.json`.
