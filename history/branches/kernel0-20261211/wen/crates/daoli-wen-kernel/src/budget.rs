//! The budget (fuel) of one admission, and this implementation's limits on the
//! checking it does (SPEC-0 rules 2.3, 8.20). These are implementation limits,
//! not format bounds: reaching one is `unsupported.limit`, running out of fuel
//! is `exhausted.fuel`. Neither says anything about the input's correctness.

use crate::reason::Reason;

/// Fuel for one admission (or one batch): `given` steps, `used` so far.
/// `used` never exceeds `given` (the fields are private so that no caller can
/// break this); when a step would exceed it, the admission stops as
/// `exhausted` with `used == given`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fuel {
    given: u64,
    used: u64,
}

impl Fuel {
    pub fn new(given: u64) -> Fuel {
        Fuel { given, used: 0 }
    }

    pub fn given(&self) -> u64 {
        self.given
    }

    pub fn used(&self) -> u64 {
        self.used
    }

    pub fn left(&self) -> u64 {
        self.given - self.used
    }

    /// Charge `n` steps.
    pub fn charge(&mut self, n: u64) -> Result<(), Reason> {
        if n > self.left() {
            self.used = self.given;
            Err(Reason::Fuel)
        } else {
            self.used += n;
            Ok(())
        }
    }
}

/// Nested evaluation, conversion and typing steps (native recursion). Chosen
/// as `daoli-wen-li`'s `MAX_DEPTH`, which is known to stay below the native
/// stacks the checker runs on (debug test threads, `wasm32`).
pub const MAX_NESTING: u32 = 192;

/// Depth of a level the checker computes (instantiation, `succ` of an
/// inferred sort, the sort of a Π). The format bound (256) does not apply to
/// computed levels (rule 8.20 item 1); this limit keeps level recursion
/// bounded. Every computed level is checked against it when it is built, so
/// no level deeper than this plus the written depth (256) is ever held, and
/// the recursive walks that remain (instantiation of a written level,
/// dropping a level) are bounded by that.
pub const MAX_COMPUTED_LEVEL_DEPTH: u32 = 1024;

/// Distinct parameters on the right of `imax` in one level comparison (the
/// comparison branches over each of them): `daoli-wen-li`'s 32.
pub const MAX_IMAX_PARAMS: usize = 32;

/// Nodes the syntactic shortcut of a level comparison looks at before it
/// gives up and lets the (fuelled) decision procedure answer.
pub const LEVEL_SHORTCUT_NODES: usize = 4096;

/// Was this implementation's limit on a family's level parameters under
/// revision 2, whose format allowed `2³² − 2`. Revision 3's format bound is
/// 255 for every item ([`crate::law::MAX_UNIVERSES`], `malformed.bound`), so
/// no implementation limit is needed and none is applied.
#[deprecated(note = "revision 3 bounds every item's universe parameters by law::MAX_UNIVERSES (255)")]
pub const MAX_FAMILY_UNIVERSES: u32 = 4096;

/// Derived arithmetic (scope depths, the recursor's arity and level count) is
/// done in `u64`; values above this are `unsupported.limit` (rule 8.20 item 2:
/// never wrap).
pub const MAX_DERIVED: u64 = u32::MAX as u64 * 4;
