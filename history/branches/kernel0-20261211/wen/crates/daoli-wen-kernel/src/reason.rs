//! Outcomes and reason codes (SPEC-0 rule 2.5; `wen/spec/kernel_vectors/README.md` §2.6).
//!
//! The byte-level step (decoding) yields `malformed.*` and `unsupported.size`;
//! admission against an environment yields `refused.*`, `unsupported.limit`,
//! `unsupported.cone` and `exhausted.fuel`. Each reason belongs to exactly one
//! outcome, so the four outcomes are never mixed. These are the codes of an
//! item, a probe record, a receipt or a Lean evidence; the frame-level codes
//! of rule 8.24 (`malformed.frame-*`, `unsupported.law`, `refused.selection`,
//! and `unsupported.size` of a whole frame) belong to an operation's status
//! and are [`crate::frame::FrameReason`].

use std::fmt;

/// The four ways a checker does not accept (rule 2.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Malformed,
    Refused,
    Unsupported,
    Exhausted,
}

/// A reason code of the vectors README §2.6.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reason {
    // ---- malformed (bytes alone)
    /// The bytes end before a field is complete.
    Truncated,
    /// Bytes remain after a part is read.
    Trailing,
    /// A tag byte (kind, node, level, selector, field, label) outside its list.
    Tag,
    /// A flag byte (visibility, discriminator flag) outside its list.
    Flag,
    /// A node is out of the scope of a slot that reaches it.
    Scope,
    /// `param i` with `i` not below the item's number of universe parameters.
    LevelParam,
    /// A level tree deeper than [`crate::law::MAX_LEVEL_DEPTH`].
    LevelDepth,
    /// A format bound of rule 8.20: universe parameters above
    /// [`crate::law::MAX_UNIVERSES`], level arguments of a `Ref` above
    /// [`crate::law::MAX_REF_LEVELS`]; in receipts and Lean evidence, a cone
    /// count above [`crate::law::MAX_CONE`] or a misplaced marker, a string
    /// above [`crate::law::MAX_STRING`] bytes.
    Bound,
    /// The node table is not the result of the canonical walk (§8.3.4).
    Noncanonical,
    /// The posit set is not strictly ascending.
    PositOrder,
    /// A discriminator present where the kind and visibility forbid it, or absent
    /// where they require it (rule 8.15, the cases decided by bytes alone).
    Discriminator,
    /// A string that is not valid UTF-8, or a reason code that is not ASCII
    /// (§8.3.1, §12.2).
    Utf8,
    /// Two items of one frame whose public and hidden parts are both byte for
    /// byte the same (rule 8.23 item 3), reported on the later one.
    ManifestDuplicate,
    /// A probe record whose slot count is not the operation's (§12.3).
    ProbeArity,

    // ---- refused (needs the environment or typing)
    /// A referenced face is neither admitted nor earlier in the batch (rule 3.13).
    Unresolved,
    /// The new root's dependency edges close a cycle among faces (rule 8.22).
    Cycle,
    /// Equal digests, different bytes (rule 8.6).
    Collision,
    /// A reference carries the wrong number of level arguments (rules 1.6, 3.7).
    LevelCount,
    /// A constructor or recursor selector on something that is not a shown
    /// family, or a constructor number out of range (rules 1.8, 4.4).
    Selector,
    /// A typing rule fails (rule 1.8), including a family's indices and the
    /// synthesised recursor type (§3.4).
    Type,
    /// The written posit set is not the computed one (rule 6.4).
    PositSet,
    /// A hidden definition's discriminator does not agree with whether its
    /// signature is always a proposition (rule 8.15, the case typing decides).
    RefusedDiscriminator,
    /// The item stands on a 闻 posit (rule 6.6).
    Wen,
    /// A constructor field's universe exceeds the family's result level (rule 3.6).
    Universe,

    // ---- unsupported (this implementation's limits, rule 8.20)
    /// A part is longer than this implementation's limit; it was not decoded.
    Size,
    /// Another implementation limit: nesting depth, parameters on the right of
    /// `imax`, depth of a computed level, derived arithmetic.
    Limit,
    /// The dependency cone has more than [`crate::law::MAX_CONE`] faces: the
    /// law has no receipt that lists it (rule 8.20 item 4). The same for
    /// every reader.
    Cone,

    // ---- exhausted
    /// The budget ran out (rule 2.3).
    Fuel,
}

impl Reason {
    pub fn outcome(self) -> Outcome {
        use Reason::*;
        match self {
            Truncated | Trailing | Tag | Flag | Scope | LevelParam | LevelDepth | Bound
            | Noncanonical | PositOrder | Discriminator | Utf8 | ManifestDuplicate
            | ProbeArity => Outcome::Malformed,
            Unresolved | Cycle | Collision | LevelCount | Selector | Type | PositSet
            | RefusedDiscriminator | Wen | Universe => Outcome::Refused,
            Size | Limit | Cone => Outcome::Unsupported,
            Fuel => Outcome::Exhausted,
        }
    }

    /// Every reason, in the order of the vectors README §2.6.
    pub const ALL: [Reason; 28] = [
        Reason::Truncated,
        Reason::Trailing,
        Reason::Tag,
        Reason::Flag,
        Reason::Scope,
        Reason::LevelParam,
        Reason::LevelDepth,
        Reason::Bound,
        Reason::Noncanonical,
        Reason::PositOrder,
        Reason::Discriminator,
        Reason::Utf8,
        Reason::ManifestDuplicate,
        Reason::ProbeArity,
        Reason::Unresolved,
        Reason::Cycle,
        Reason::Collision,
        Reason::LevelCount,
        Reason::Selector,
        Reason::Type,
        Reason::PositSet,
        Reason::RefusedDiscriminator,
        Reason::Wen,
        Reason::Universe,
        Reason::Size,
        Reason::Limit,
        Reason::Cone,
        Reason::Fuel,
    ];

    /// The reason whose code is `code`.
    pub fn from_code(code: &str) -> Option<Reason> {
        Reason::ALL.into_iter().find(|r| r.code() == code)
    }

    /// The code as the vectors write it.
    pub fn code(self) -> &'static str {
        match self {
            Reason::Truncated => "malformed.truncated",
            Reason::Trailing => "malformed.trailing",
            Reason::Tag => "malformed.tag",
            Reason::Flag => "malformed.flag",
            Reason::Scope => "malformed.scope",
            Reason::LevelParam => "malformed.level-param",
            Reason::LevelDepth => "malformed.level-depth",
            Reason::Bound => "malformed.bound",
            Reason::Noncanonical => "malformed.noncanonical",
            Reason::PositOrder => "malformed.posit-order",
            Reason::Discriminator => "malformed.discriminator",
            Reason::Utf8 => "malformed.utf8",
            Reason::ManifestDuplicate => "malformed.manifest-duplicate",
            Reason::ProbeArity => "malformed.probe-arity",
            Reason::Unresolved => "refused.unresolved",
            Reason::Cycle => "refused.cycle",
            Reason::Collision => "refused.collision",
            Reason::LevelCount => "refused.level-count",
            Reason::Selector => "refused.selector",
            Reason::Type => "refused.type",
            Reason::PositSet => "refused.posit-set",
            Reason::RefusedDiscriminator => "refused.discriminator",
            Reason::Wen => "refused.wen",
            Reason::Universe => "refused.universe",
            Reason::Size => "unsupported.size",
            Reason::Limit => "unsupported.limit",
            Reason::Cone => "unsupported.cone",
            Reason::Fuel => "exhausted.fuel",
        }
    }
}

impl Outcome {
    /// The outcome as the vectors write it (`refused` is written `rejected`).
    pub fn word(self) -> &'static str {
        match self {
            Outcome::Malformed => "malformed",
            Outcome::Refused => "rejected",
            Outcome::Unsupported => "unsupported",
            Outcome::Exhausted => "exhausted",
        }
    }
}

impl fmt::Display for Reason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}
