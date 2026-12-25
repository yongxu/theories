//! Gradable scale drift tracker (`度`/`阈`/`移`/`顺`) and pure-`理` `.gwen`
//! witness emitter over exact rationals (zero floats).

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::rat::{DecInt, DecUint, ExactRat, GradableVerdict};
use super::{json_bool, json_escape, json_key};

// ============================================================================
// 5. GradableDriftTracker (`度`/`阈`/`移`/`顺`) + Pure-`理` `.gwen` Emitter
// ============================================================================

/// Threshold band `[low, high]` over [`ExactRat`].
/// Valid iff `low <= high`; `low > high` is reported as `BandInversion`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThresholdBand {
    pub low: ExactRat,
    pub high: ExactRat,
}

impl ThresholdBand {
    pub fn new(low: ExactRat, high: ExactRat) -> Self {
        Self { low, high }
    }

    pub fn is_valid(&self) -> bool {
        self.low <= self.high
    }

    /// Order-preserving 3-state evaluation (`< low => Bei`, `[low, high] => Que`,
    /// `> high => Ding`). Inverted bands return `Bei`.
    pub fn eval(&self, x: &ExactRat) -> GradableVerdict {
        if !self.is_valid() {
            return GradableVerdict::Bei;
        }
        if x < &self.low {
            GradableVerdict::Bei
        } else if x > &self.high {
            GradableVerdict::Ding
        } else {
            GradableVerdict::Que
        }
    }
}

/// One observation `(state, verdict)` at a step on the gradable scale.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScaleObservation {
    pub state: ExactRat,
    pub verdict: GradableVerdict,
}

/// One step in a threshold-drift trajectory (`移`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DriftStep {
    pub step_index: usize,
    pub band: ThresholdBand,
    pub observations: Vec<ScaleObservation>,
}

/// Diagnostic finding emitted by [`GradableDriftTracker::analyze`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DriftFinding {
    CoherentCovariant {
        checked_steps: usize,
        checked_observations: usize,
    },
    BandInversion {
        step_index: usize,
        low: ExactRat,
        high: ExactRat,
    },
    ObservationMismatch {
        step_index: usize,
        state: ExactRat,
        claimed_verdict: GradableVerdict,
        actual_verdict: GradableVerdict,
        band: ThresholdBand,
    },
    MonotoneContradiction {
        step_index: usize,
        x: ExactRat,
        x_verdict: GradableVerdict,
        y: ExactRat,
        y_verdict: GradableVerdict,
    },
    DriftInvalidation {
        state: ExactRat,
        from_step: usize,
        from_verdict: GradableVerdict,
        from_band: ThresholdBand,
        to_step: usize,
        to_verdict: GradableVerdict,
        to_band: ThresholdBand,
    },
    UncalibratedDrift {
        from_step: usize,
        to_step: usize,
        from_band: ThresholdBand,
        to_band: ThresholdBand,
    },
}

/// Primary classification of a [`DriftReport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriftStatus {
    CoherentCovariant,
    BandInversion,
    ObservationMismatch,
    MonotoneContradiction,
    DriftInvalidation,
    UncalibratedDrift,
}

impl DriftStatus {
    pub const fn as_en(self) -> &'static str {
        match self {
            Self::CoherentCovariant => "CoherentCovariant",
            Self::BandInversion => "BandInversion",
            Self::ObservationMismatch => "ObservationMismatch",
            Self::MonotoneContradiction => "MonotoneContradiction",
            Self::DriftInvalidation => "DriftInvalidation",
            Self::UncalibratedDrift => "UncalibratedDrift",
        }
    }

    pub const fn as_zh(self) -> &'static str {
        match self {
            Self::CoherentCovariant => "移顺相协",
            Self::BandInversion => "阈带倒置",
            Self::ObservationMismatch => "观判相悖",
            Self::MonotoneContradiction => "逆顺自悖",
            Self::DriftInvalidation => "阈移失判",
            Self::UncalibratedDrift => "未校阈移",
        }
    }
}

/// Result of analyzing a [`GradableDriftTracker`] trajectory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DriftReport {
    pub verdict: GradableVerdict,
    pub status: DriftStatus,
    pub findings: Vec<DriftFinding>,
    /// Self-contained pure-`理`, dual-edition verified `.gwen` witness when a
    /// contradiction, inversion, or drift invalidation was detected.
    pub witness_gwen: Option<String>,
}

impl DriftReport {
    /// Deterministic zero-float JSON (`"wen-drift-report/v1"`).
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        let mut first = true;
        out.push('{');
        json_key(&mut out, &mut first, "schema");
        json_escape(&mut out, "wen-drift-report/v1");
        json_key(&mut out, &mut first, "status");
        json_escape(&mut out, self.status.as_en());
        json_key(&mut out, &mut first, "status_zh");
        json_escape(&mut out, self.status.as_zh());
        json_key(&mut out, &mut first, "verdict");
        json_escape(&mut out, self.verdict.as_en());
        json_key(&mut out, &mut first, "verdict_zh");
        json_escape(&mut out, self.verdict.as_zh());
        json_key(&mut out, &mut first, "has_witness_gwen");
        json_bool(&mut out, self.witness_gwen.is_some());
        json_key(&mut out, &mut first, "findings");
        out.push('[');
        for (i, f) in self.findings.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_drift_finding_json(&mut out, f);
        }
        out.push(']');
        if let Some(gwen) = &self.witness_gwen {
            json_key(&mut out, &mut first, "witness_gwen");
            json_escape(&mut out, gwen);
        }
        out.push('}');
        out
    }
}

fn push_drift_finding_json(out: &mut String, f: &DriftFinding) {
    let mut first = true;
    out.push('{');
    match f {
        DriftFinding::CoherentCovariant {
            checked_steps,
            checked_observations,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "CoherentCovariant");
            json_key(out, &mut first, "checked_steps");
            out.push_str(&format!("{checked_steps}"));
            json_key(out, &mut first, "checked_observations");
            out.push_str(&format!("{checked_observations}"));
        }
        DriftFinding::BandInversion {
            step_index,
            low,
            high,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "BandInversion");
            json_key(out, &mut first, "step_index");
            out.push_str(&format!("{step_index}"));
            json_key(out, &mut first, "low");
            json_escape(out, &low.to_compact_string());
            json_key(out, &mut first, "high");
            json_escape(out, &high.to_compact_string());
        }
        DriftFinding::ObservationMismatch {
            step_index,
            state,
            claimed_verdict,
            actual_verdict,
            band,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "ObservationMismatch");
            json_key(out, &mut first, "step_index");
            out.push_str(&format!("{step_index}"));
            json_key(out, &mut first, "state");
            json_escape(out, &state.to_compact_string());
            json_key(out, &mut first, "claimed_verdict");
            json_escape(out, claimed_verdict.as_en());
            json_key(out, &mut first, "actual_verdict");
            json_escape(out, actual_verdict.as_en());
            json_key(out, &mut first, "low");
            json_escape(out, &band.low.to_compact_string());
            json_key(out, &mut first, "high");
            json_escape(out, &band.high.to_compact_string());
        }
        DriftFinding::MonotoneContradiction {
            step_index,
            x,
            x_verdict,
            y,
            y_verdict,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "MonotoneContradiction");
            json_key(out, &mut first, "step_index");
            out.push_str(&format!("{step_index}"));
            json_key(out, &mut first, "x");
            json_escape(out, &x.to_compact_string());
            json_key(out, &mut first, "x_verdict");
            json_escape(out, x_verdict.as_en());
            json_key(out, &mut first, "y");
            json_escape(out, &y.to_compact_string());
            json_key(out, &mut first, "y_verdict");
            json_escape(out, y_verdict.as_en());
        }
        DriftFinding::DriftInvalidation {
            state,
            from_step,
            from_verdict,
            from_band,
            to_step,
            to_verdict,
            to_band,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "DriftInvalidation");
            json_key(out, &mut first, "state");
            json_escape(out, &state.to_compact_string());
            json_key(out, &mut first, "from_step");
            out.push_str(&format!("{from_step}"));
            json_key(out, &mut first, "from_verdict");
            json_escape(out, from_verdict.as_en());
            json_key(out, &mut first, "from_low");
            json_escape(out, &from_band.low.to_compact_string());
            json_key(out, &mut first, "from_high");
            json_escape(out, &from_band.high.to_compact_string());
            json_key(out, &mut first, "to_step");
            out.push_str(&format!("{to_step}"));
            json_key(out, &mut first, "to_verdict");
            json_escape(out, to_verdict.as_en());
            json_key(out, &mut first, "to_low");
            json_escape(out, &to_band.low.to_compact_string());
            json_key(out, &mut first, "to_high");
            json_escape(out, &to_band.high.to_compact_string());
        }
        DriftFinding::UncalibratedDrift {
            from_step,
            to_step,
            from_band,
            to_band,
        } => {
            json_key(out, &mut first, "kind");
            json_escape(out, "UncalibratedDrift");
            json_key(out, &mut first, "from_step");
            out.push_str(&format!("{from_step}"));
            json_key(out, &mut first, "to_step");
            out.push_str(&format!("{to_step}"));
            json_key(out, &mut first, "from_low");
            json_escape(out, &from_band.low.to_compact_string());
            json_key(out, &mut first, "from_high");
            json_escape(out, &from_band.high.to_compact_string());
            json_key(out, &mut first, "to_low");
            json_escape(out, &to_band.low.to_compact_string());
            json_key(out, &mut first, "to_high");
            json_escape(out, &to_band.high.to_compact_string());
        }
    }
    out.push('}');
}

/// Lossless gradable/threshold-drift tracker (`度`/`阈`/`移`/`顺`) over
/// [`ExactRat`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GradableDriftTracker {
    steps: Vec<DriftStep>,
}

impl GradableDriftTracker {
    pub fn new() -> Self {
        Self { steps: Vec::new() }
    }

    pub fn push_step(&mut self, band: ThresholdBand, observations: Vec<ScaleObservation>) {
        let step_index = self.steps.len();
        self.steps.push(DriftStep {
            step_index,
            band,
            observations,
        });
    }

    pub fn steps(&self) -> &[DriftStep] {
        &self.steps
    }

    /// Analyze all steps for:
    /// 1. `BandInversion` (`low > high`);
    /// 2. `ObservationMismatch` (explicit non-`Wei` observation disagrees with
    ///    the step's `ThresholdBand::eval`);
    /// 3. `MonotoneContradiction` (`x <= y` yet `rank(v_x) > rank(v_y)`);
    /// 4. `DriftInvalidation` (unchanged state whose earlier `Ding` becomes
    ///    `Que` or `Bei` at a later step — later `Wei` observations never mask
    ///    an evaluated contradiction);
    /// 5. `UncalibratedDrift` (consecutive valid bands violate Lean
    ///    `ScaleDriftStep` covariance: `prev.low <= next.low && next.high <= prev.high`).
    ///
    /// Returns `CoherentCovariant` / `DING` **only** when every check passes.
    pub fn analyze(&self, track_state: Option<&ExactRat>) -> DriftReport {
        let mut findings = Vec::new();
        let mut total_obs = 0usize;

        for step in &self.steps {
            total_obs += step.observations.len();
            if !step.band.is_valid() {
                findings.push(DriftFinding::BandInversion {
                    step_index: step.step_index,
                    low: step.band.low,
                    high: step.band.high,
                });
            } else {
                // Verify every explicit non-`Wei` observation matches the step's band.
                for obs in &step.observations {
                    if obs.verdict == GradableVerdict::Wei {
                        continue;
                    }
                    let actual = step.band.eval(&obs.state);
                    if obs.verdict != actual {
                        findings.push(DriftFinding::ObservationMismatch {
                            step_index: step.step_index,
                            state: obs.state,
                            claimed_verdict: obs.verdict,
                            actual_verdict: actual,
                            band: step.band.clone(),
                        });
                    }
                }
            }
            // Pairwise monotonicity check over all non-`Wei` observations in this step.
            for (i, o1) in step.observations.iter().enumerate() {
                let Some(r1) = o1.verdict.monotone_rank() else {
                    continue;
                };
                for o2 in step.observations.iter().skip(i + 1) {
                    let Some(r2) = o2.verdict.monotone_rank() else {
                        continue;
                    };
                    if o1.state <= o2.state && r1 > r2 {
                        findings.push(DriftFinding::MonotoneContradiction {
                            step_index: step.step_index,
                            x: o1.state,
                            x_verdict: o1.verdict,
                            y: o2.state,
                            y_verdict: o2.verdict,
                        });
                    } else if o2.state <= o1.state && r2 > r1 {
                        findings.push(DriftFinding::MonotoneContradiction {
                            step_index: step.step_index,
                            x: o2.state,
                            x_verdict: o2.verdict,
                            y: o1.state,
                            y_verdict: o1.verdict,
                        });
                    }
                }
            }
        }

        // Cross-step covariance check matching `GradableScaleDrift.ScaleDriftStep`:
        // calibrated drift requires `prev.low <= next.low && next.high <= prev.high`.
        let mut uncalibrated = Vec::new();
        for pair in self.steps.windows(2) {
            let prev = &pair[0];
            let next = &pair[1];
            if prev.band.is_valid()
                && next.band.is_valid()
                && (next.band.low < prev.band.low || next.band.high > prev.band.high)
            {
                uncalibrated.push(DriftFinding::UncalibratedDrift {
                    from_step: prev.step_index,
                    to_step: next.step_index,
                    from_band: prev.band.clone(),
                    to_band: next.band.clone(),
                });
            }
        }

        // Cross-step drift invalidation check:
        // Collect all explicitly observed states across steps, plus optional `track_state`.
        let mut candidate_states: Vec<ExactRat> = Vec::new();
        if let Some(ts) = track_state {
            candidate_states.push(*ts);
        }
        for step in &self.steps {
            for obs in &step.observations {
                if !candidate_states.contains(&obs.state) {
                    candidate_states.push(obs.state);
                }
            }
        }

        for state in &candidate_states {
            let mut first_ding: Option<(usize, &ThresholdBand)> = None;
            let is_tracked = track_state == Some(state);
            'step_loop: for step in &self.steps {
                // Inspect ALL non-`Wei` explicit observations for this state at this step
                // so a trailing `Wei` can never mask an evaluated `Ding`/`Que`/`Bei`.
                let mut explicit_non_wei: Vec<GradableVerdict> = step
                    .observations
                    .iter()
                    .filter(|o| &o.state == state && o.verdict != GradableVerdict::Wei)
                    .map(|o| o.verdict)
                    .collect();
                if explicit_non_wei.is_empty() && is_tracked && step.band.is_valid() {
                    explicit_non_wei.push(step.band.eval(state));
                }
                for v in explicit_non_wei {
                    match first_ding {
                        None if v == GradableVerdict::Ding => {
                            first_ding = Some((step.step_index, &step.band));
                        }
                        Some((from_step, from_band))
                            if matches!(v, GradableVerdict::Bei | GradableVerdict::Que) =>
                        {
                            findings.push(DriftFinding::DriftInvalidation {
                                state: *state,
                                from_step,
                                from_verdict: GradableVerdict::Ding,
                                from_band: from_band.clone(),
                                to_step: step.step_index,
                                to_verdict: v,
                                to_band: step.band.clone(),
                            });
                            break 'step_loop;
                        }
                        _ => {}
                    }
                }
            }
        }

        // Append uncalibrated-drift findings after concrete contradictions so concrete
        // invalidations/mismatches remain primary while uncalibrated traces never pass.
        findings.extend(uncalibrated);

        if findings.is_empty() {
            return DriftReport {
                verdict: GradableVerdict::Ding,
                status: DriftStatus::CoherentCovariant,
                findings: vec![DriftFinding::CoherentCovariant {
                    checked_steps: self.steps.len(),
                    checked_observations: total_obs,
                }],
                witness_gwen: None,
            };
        }

        let primary = &findings[0];
        let (status, verdict) = match primary {
            DriftFinding::BandInversion { .. } => {
                (DriftStatus::BandInversion, GradableVerdict::Bei)
            }
            DriftFinding::ObservationMismatch { .. } => {
                (DriftStatus::ObservationMismatch, GradableVerdict::Bei)
            }
            DriftFinding::MonotoneContradiction { .. } => {
                (DriftStatus::MonotoneContradiction, GradableVerdict::Bei)
            }
            DriftFinding::DriftInvalidation { to_verdict, .. } => {
                (DriftStatus::DriftInvalidation, *to_verdict)
            }
            DriftFinding::UncalibratedDrift { .. } => {
                (DriftStatus::UncalibratedDrift, GradableVerdict::Que)
            }
            DriftFinding::CoherentCovariant { .. } => {
                (DriftStatus::CoherentCovariant, GradableVerdict::Ding)
            }
        };
        let witness_gwen = emit_drift_witness_gwen(primary);

        DriftReport {
            verdict,
            status,
            findings,
            witness_gwen,
        }
    }
}


/// Scale any finite slice of `ExactRat` values to equal-width big-endian base-10
/// digit lists using exact common positive denominator + non-negative shift.
/// Preserves every strict/equal ordering relation 1:1 with zero overflow.
fn scale_rats_to_be_digits(rats: &[ExactRat]) -> (String, String, Vec<Vec<u8>>) {
    let dens: Vec<u128> = rats.iter().map(|r| r.den as u128).collect();
    // Exact common denominator = product of all denominators (no division needed,
    // exact integer scaling for every coordinate, deduplicated by exact factor).
    let mut unique_dens: Vec<u128> = Vec::new();
    for &d in &dens {
        if !unique_dens.contains(&d) {
            unique_dens.push(d);
        }
    }
    let mut common_den = DecUint::from_u128(1);
    for &d in &unique_dens {
        common_den = common_den.mul_u128(d);
    }
    let scaled: Vec<DecInt> = rats
        .iter()
        .map(|r| {
            let mut val = DecInt::from_i128(r.num);
            let mut skipped = false;
            for &d in &unique_dens {
                if !skipped && d == r.den as u128 {
                    skipped = true;
                    continue;
                }
                val = val.mul_u128(d);
            }
            val
        })
        .collect();
    let min_val = scaled
        .iter()
        .min_by(|a, b| a.cmp_val(b))
        .expect("non-empty rational slice");
    let shifted: Vec<DecUint> = scaled.iter().map(|v| v.sub_nonneg(min_val)).collect();
    let width = shifted
        .iter()
        .map(|v| v.digits_le.len())
        .max()
        .unwrap_or(1)
        .max(1);
    let digit_lists = shifted.iter().map(|v| v.to_padded_be_digits(width)).collect();
    (
        common_den.to_be_string(),
        min_val.to_signed_string(),
        digit_lists,
    )
}

fn digits_to_gwen_expr(digits: &[u8]) -> String {
    let mut expr = String::from("位终");
    for &d in digits.iter().rev() {
        expr = format!("(位接 {d} {expr})");
    }
    expr
}

fn verdict_to_gwen_ctor(v: GradableVerdict) -> &'static str {
    match v {
        GradableVerdict::Ding => "定",
        GradableVerdict::Bei => "悖",
        GradableVerdict::Que => "缺",
        GradableVerdict::Wei => "未",
    }
}

/// Emit a self-contained pure-`理`, dual-edition verified `.gwen` witness
/// document (zero `立据`) for any non-coherent [`DriftFinding`].
///
/// Every witness scales the actual `ExactRat` coordinates to equal-width
/// big-endian base-10 digit lists (`数位`) via exact common denominator and
/// proves the failure directly inside the kernel using 4-state `度判`
/// (`定`/`悖`/`缺`/`未`, strictly distinguishing `缺` from `悖`) with ZERO
/// dummy `true ≠ false` placeholders.
pub fn emit_drift_witness_gwen(finding: &DriftFinding) -> Option<String> {
    let header = "\
// 由 daoli_wen_probe::grammar_runtime 自动生成（纯「理」壁，零公设，双语同核）。
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。
记法 中缀 〔P〕 ∨ 〔Q〕 := 分命 〔P〕 〔Q〕。
定读 = 先于 ∧。
定读 ∧ 先于 ∨。
定读 ∧ 右结合。
定读 ∨ 右结合。
定读 = 不结合。

立型 序判|DwOrd 归 序判归|DwOrd.rec : Type 0
  | 构 序小|DwOrd.lt : 序判
  | 构 序等|DwOrd.eq : 序判
  | 构 序大|DwOrd.gt : 序判。

立型 度判|DwVerdict 归 度判归|DwVerdict.rec : Type 0
  | 构 定|DwVerdict.ding : 度判
  | 构 悖|DwVerdict.bei : 度判
  | 构 缺|DwVerdict.que : 度判
  | 构 未|DwVerdict.wei : 度判。

立型 数位|DwDigits 归 数位归|DwDigits.rec : Type 0
  | 构 位终|DwDigits.nil : 数位
  | 构 位接|DwDigits.cons (d : 数) (rest : 数位) : 数位。

定义 数比|dw_cmp_nat (a : 数) (b : 数) : 序判 :=
  析 (数逾然 a b) 归 (λ (_ : 然否) => 序判) {
    | 真然 () =>
      析 (数逾然 b a) 归 (λ (_ : 然否) => 序判) {
        | 真然 () => 序等
        | 假然 () => 序小
      }
    | 假然 () => 序大
  }。

定义 位比|dw_cmp_digits (a : 数位) : 数位 → 序判 :=
  析 a 归 (λ (_ : 数位) => 数位 → 序判) {
    | 位终 () => λ (_b : 数位) => 序等
    | 位接 (da _ra ih) => λ (b : 数位) =>
      析 b 归 (λ (_ : 数位) => 序判) {
        | 位终 () => 序大
        | 位接 (db rb _ihb) =>
          析 (数比 da db) 归 (λ (_ : 序判) => 序判) {
            | 序小 () => 序小
            | 序大 () => 序大
            | 序等 () => ih rb
          }
      }
  }。

定义 判度|dw_eval_band (lo : 数位) (hi : 数位) (x : 数位) : 度判 :=
  析 (位比 hi x) 归 (λ (_ : 序判) => 度判) {
    | 序小 () => 定
    | 序等 () =>
      析 (位比 x lo) 归 (λ (_ : 序判) => 度判) {
        | 序小 () => 悖
        | 序等 () => 缺
        | 序大 () => 缺
      }
    | 序大 () =>
      析 (位比 x lo) 归 (λ (_ : 序判) => 度判) {
        | 序小 () => 悖
        | 序等 () => 缺
        | 序大 () => 缺
      }
  }。

定义 判秩|dw_rank (v : 度判) : 数 :=
  析 v 归 (λ (_ : 度判) => 数) {
    | 悖 () => 0
    | 缺 () => 1
    | 定 () => 2
    | 未 () => 0
  }。

定义 判等然|dw_verdict_eq (a : 度判) (b : 度判) : 然否 :=
  析 a 归 (λ (_ : 度判) => 然否) {
    | 定 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 真然 | 悖 () => 假然 | 缺 () => 假然 | 未 () => 假然 }
    | 悖 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 真然 | 缺 () => 假然 | 未 () => 假然 }
    | 缺 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 假然 | 缺 () => 真然 | 未 () => 假然 }
    | 未 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 假然 | 缺 () => 假然 | 未 () => 真然 }
  }。

律曰 判等自真|dw_verdict_eq_self (a : 度判) : 判等然 a a = 真然
  证 :=
    析 a 归 (λ (x : 度判) => 判等然 x x = 真然) {
      | 定 () => 同反 真然
      | 悖 () => 同反 真然
      | 缺 () => 同反 真然
      | 未 () => 同反 真然
    }。

律曰 判态异|dw_verdict_ne (a : 度判) (b : 度判) (h : 判等然 a b = 假然) : ¬ (a = b)
  证 :=
    λ (heq : a = b) =>
      真异假
        ((@ 同传 1) 然否 真然 (判等然 a b) 假然
          ((@ 同对 1) 然否 (判等然 a b) 真然
            (同延(λ (y : 度判) => 判等然 a y = 真然, heq, 判等自真 a)))
          h)。

";
    match finding {
        DriftFinding::CoherentCovariant { .. } => None,
        DriftFinding::BandInversion {
            step_index,
            low,
            high,
        } => {
            let (den, offset, d) = scale_rats_to_be_digits(&[*low, *high]);
            let lo_e = digits_to_gwen_expr(&d[0]);
            let hi_e = digits_to_gwen_expr(&d[1]);
            Some(format!(
                "篇 DRIFT-BAND-INV 「阈带倒置见证」 「BandInversionWitness」。\n\n\
                 {header}\
                 // 步 {step_index}: low = {low}, high = {high}；公母 = {den}, 平移偏置 = {offset}。\n\
                 定义 倒置下阈|inv_low : 数位 := {lo_e}。\n\
                 定义 倒置上阈|inv_high : 数位 := {hi_e}。\n\n\
                 律曰 阈带倒置见证|band_inversion_witness : 位比 倒置上阈 倒置下阈 = 序小\n  \
                   证 := 同反 序小。\n"
            ))
        }
        DriftFinding::ObservationMismatch {
            step_index,
            state,
            claimed_verdict,
            actual_verdict,
            band,
        } => {
            let (den, offset, d) = scale_rats_to_be_digits(&[band.low, band.high, *state]);
            let lo_e = digits_to_gwen_expr(&d[0]);
            let hi_e = digits_to_gwen_expr(&d[1]);
            let x_e = digits_to_gwen_expr(&d[2]);
            let claimed = verdict_to_gwen_ctor(*claimed_verdict);
            let actual = verdict_to_gwen_ctor(*actual_verdict);
            Some(format!(
                "篇 DRIFT-OBS-MISMATCH 「观判相悖见证」 「ObservationMismatchWitness」。\n\n\
                 {header}\
                 // 步 {step_index}: state = {state}, band = [{}, {}], 声称 = {claimed}, 实判 = {actual}；公母 = {den}, 平移偏置 = {offset}。\n\
                 定义 阈低|obs_low : 数位 := {lo_e}。\n\
                 定义 阈高|obs_high : 数位 := {hi_e}。\n\
                 定义 态值|obs_state : 数位 := {x_e}。\n\
                 定义 声判|obs_claimed : 度判 := {claimed}。\n\
                 定义 实判|obs_actual : 度判 := {actual}。\n\n\
                 律曰 观判相悖见证|observation_mismatch_witness :\n  \
                   (判度 阈低 阈高 态值 = 实判) ∧ (¬ (实判 = 声判))\n  \
                   证 := 合立 (判度 阈低 阈高 态值 = 实判) (¬ (实判 = 声判))\n    \
                     (同反 实判)\n    \
                     (判态异 实判 声判 (同反 假然))。\n",
                band.low, band.high
            ))
        }
        DriftFinding::MonotoneContradiction {
            step_index,
            x,
            x_verdict,
            y,
            y_verdict,
        } => {
            let (den, offset, d) = scale_rats_to_be_digits(&[*x, *y]);
            let x_e = digits_to_gwen_expr(&d[0]);
            let y_e = digits_to_gwen_expr(&d[1]);
            let xv = verdict_to_gwen_ctor(*x_verdict);
            let yv = verdict_to_gwen_ctor(*y_verdict);
            let cmp_xy = if x == y { "序等" } else { "序小" };
            let xr = x_verdict.monotone_rank().unwrap_or(0);
            let yr = y_verdict.monotone_rank().unwrap_or(0);
            let lt_proof = match (yr, xr) {
                (0, 1) => "继保逾 0 0 (零不逾 0)",
                (0, 2) => "继保逾 0 1 (零不逾 1)",
                (1, 2) => "继保逾 1 1 (继保逾 0 0 (零不逾 0))",
                _ => "继保逾 0 0 (逾反 0)",
            };
            Some(format!(
                "篇 DRIFT-MONOTONE-CONTRA 「逆顺自悖见证」 「MonotoneContradictionWitness」。\n\n\
                 {header}\
                 // 步 {step_index}: x = {x} ({xv}) <= y = {y} ({yv})；公母 = {den}, 平移偏置 = {offset}。\n\
                 定义 态甲|mc_x : 数位 := {x_e}。\n\
                 定义 态乙|mc_y : 数位 := {y_e}。\n\
                 定义 判甲|mc_vx : 度判 := {xv}。\n\
                 定义 判乙|mc_vy : 度判 := {yv}。\n\n\
                 律曰 逆顺自悖见证|monotone_contradiction_witness :\n  \
                   (位比 态甲 态乙 = {cmp_xy}) ∧ ((严小 (判秩 判乙) (判秩 判甲)) ∧ (¬ (判甲 = 判乙)))\n  \
                   证 := 合立 (位比 态甲 态乙 = {cmp_xy}) ((严小 (判秩 判乙) (判秩 判甲)) ∧ (¬ (判甲 = 判乙)))\n    \
                     (同反 {cmp_xy})\n    \
                     (合立 (严小 (判秩 判乙) (判秩 判甲)) (¬ (判甲 = 判乙))\n      \
                       ({lt_proof})\n      \
                       (判态异 判甲 判乙 (同反 假然)))。\n"
            ))
        }
        DriftFinding::DriftInvalidation {
            state,
            from_step,
            from_verdict,
            from_band,
            to_step,
            to_verdict,
            to_band,
        } => {
            let (den, offset, d) = scale_rats_to_be_digits(&[
                *state,
                from_band.low,
                from_band.high,
                to_band.low,
                to_band.high,
            ]);
            let x_e = digits_to_gwen_expr(&d[0]);
            let fl_e = digits_to_gwen_expr(&d[1]);
            let fh_e = digits_to_gwen_expr(&d[2]);
            let tl_e = digits_to_gwen_expr(&d[3]);
            let th_e = digits_to_gwen_expr(&d[4]);
            let from_c = verdict_to_gwen_ctor(*from_verdict);
            let to_c = verdict_to_gwen_ctor(*to_verdict);
            Some(format!(
                "篇 DRIFT-INVALIDATION 「阈移失判见证」 「DriftInvalidationWitness」。\n\n\
                 {header}\
                 // 同态 state = {state}: 步 {from_step} [{}, {}] 判为 {from_c}，步 {to_step} [{}, {}] 判为 {to_c}；公母 = {den}, 平移偏置 = {offset}。\n\
                 定义 态值|di_state : 数位 := {x_e}。\n\
                 定义 昔低|di_from_low : 数位 := {fl_e}。\n\
                 定义 昔高|di_from_high : 数位 := {fh_e}。\n\
                 定义 今低|di_to_low : 数位 := {tl_e}。\n\
                 定义 今高|di_to_high : 数位 := {th_e}。\n\
                 定义 昔判|di_from_verdict : 度判 := {from_c}。\n\
                 定义 今判|di_to_verdict : 度判 := {to_c}。\n\n\
                 律曰 阈移失判见证|drift_invalidation_witness :\n  \
                   (判度 昔低 昔高 态值 = 昔判) ∧ ((判度 今低 今高 态值 = 今判) ∧ (¬ (昔判 = 今判)))\n  \
                   证 := 合立 (判度 昔低 昔高 态值 = 昔判) ((判度 今低 今高 态值 = 今判) ∧ (¬ (昔判 = 今判)))\n    \
                     (同反 昔判)\n    \
                     (合立 (判度 今低 今高 态值 = 今判) (¬ (昔判 = 今判))\n      \
                       (同反 今判)\n      \
                       (判态异 昔判 今判 (同反 假然)))。\n",
                from_band.low, from_band.high, to_band.low, to_band.high
            ))
        }
        DriftFinding::UncalibratedDrift {
            from_step,
            to_step,
            from_band,
            to_band,
        } => {
            let (den, offset, d) = scale_rats_to_be_digits(&[
                from_band.low,
                from_band.high,
                to_band.low,
                to_band.high,
            ]);
            let fl_e = digits_to_gwen_expr(&d[0]);
            let fh_e = digits_to_gwen_expr(&d[1]);
            let tl_e = digits_to_gwen_expr(&d[2]);
            let th_e = digits_to_gwen_expr(&d[3]);
            let proof = if to_band.low < from_band.low {
                "分命左 (位比 今低 昔低 = 序小) (位比 昔高 今高 = 序小) (同反 序小)"
            } else {
                "分命右 (位比 今低 昔低 = 序小) (位比 昔高 今高 = 序小) (同反 序小)"
            };
            Some(format!(
                "篇 DRIFT-UNCALIBRATED 「未校阈移见证」 「UncalibratedDriftWitness」。\n\n\
                 {header}\
                 // 步 {from_step} [{}, {}] → 步 {to_step} [{}, {}] 违反协变收紧 (prev.low <= next.low ∧ next.high <= prev.high)；公母 = {den}, 平移偏置 = {offset}。\n\
                 定义 昔低|ud_from_low : 数位 := {fl_e}。\n\
                 定义 昔高|ud_from_high : 数位 := {fh_e}。\n\
                 定义 今低|ud_to_low : 数位 := {tl_e}。\n\
                 定义 今高|ud_to_high : 数位 := {th_e}。\n\n\
                 律曰 未校阈移见证|uncalibrated_drift_witness :\n  \
                   (位比 今低 昔低 = 序小) ∨ (位比 昔高 今高 = 序小)\n  \
                   证 := {proof}。\n",
                from_band.low, from_band.high, to_band.low, to_band.high
            ))
        }
    }
}

