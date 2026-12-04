# Paper 10 · Cognitive and Psychological Attractors (EA2)

How can two people close a skill gap while leaving both better off? When does an accurate model of a partner enable exploitation? The Chinese paper follows these questions from the Lean models through the synthetic lab to four proposed human experiments. [Paper 10](paper-zh.md) · [Nine-family map (English)](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.md) · [九族地图](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md)

- **Formal results.** The audit identifies 31 core declarations among 38 authored theorems. The remaining seven prove orbit identities or bounds. [§8 audit table](paper-zh.md#audit-ea2) · [L1 source](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean) · [L2 source](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean)
- **Synthetic evidence.** The frozen v1.0.0 run matched 10/10 criteria over 1,360 episodes. The follow-up separates first breach from terminal suspicion and varies rank weight and ToM depth. [Protocol](../../experiments/cognitive-attractors-lab/PROTOCOL.md) · [Held-out results](../../experiments/cognitive-attractors-lab/RESULTS.md) · [Post-hoc diagnostics](../../experiments/cognitive-attractors-lab/POSTHOC-DIAGNOSTICS.md)

## Local verification

Run from the repository root. The first three commands require the companion Lean receipt, `citations.json` and the Paper 10 verification scripts. The lab commands run independently against the frozen package.

```bash
lean_dir=experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors
paper_dir=papers/cognitive-attractors-and-theory-of-mind
lab_dir=experiments/cognitive-attractors-lab

python3 -B -O "$lean_dir/check_cognitive_attractors.py" --check-only
python3 -B -O "$paper_dir/verify_citations.py" --strict-lines
python3 -B -O -m unittest "$paper_dir/test_verify_citations.py" -v
python3 -B -O "$lab_dir/verify_freeze_manifest.py"
python3 -B -O -m unittest "$lab_dir/test_verify_freeze_manifest.py" -v
```

To rerun the eight lab tests, held-out simulation and post-hoc sweeps while preserving dated outputs, use a local scratch copy. The scripts resolve the repository's trajectory auditor through the `tools` link. Results are written under the printed scratch path.

```bash
lab_scratch=$(mktemp -d)
mkdir -p "$lab_scratch/experiments"
cp -R experiments/cognitive-attractors-lab "$lab_scratch/experiments/"
ln -s "$PWD/tools" "$lab_scratch/tools"
lab_copy="$lab_scratch/experiments/cognitive-attractors-lab"
python3 -B -O "$lab_copy/test_cognitive_attractors_lab.py" -v
python3 -B -O "$lab_copy/run_lab.py"
python3 -B -O "$lab_copy/posthoc_diagnostics.py"
printf '%s\n' "$lab_copy"
```
