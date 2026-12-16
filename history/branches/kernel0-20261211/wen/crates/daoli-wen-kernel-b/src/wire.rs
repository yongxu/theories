use crate::sha256::Digest;

macro_rules! reasons {
    ($($variant:ident => $code:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Reason { $($variant),+ }
        impl Reason {
            pub fn from_code(code: &str) -> Option<Self> {
                match code { $( $code => Some(Self::$variant), )+ _ => None }
            }
            pub fn code(self) -> &'static str {
                match self { $( Self::$variant => $code ),+ }
            }
        }
    };
}

reasons! {
    Truncated => "malformed.truncated",
    Trailing => "malformed.trailing",
    Tag => "malformed.tag",
    Utf8 => "malformed.utf8",
    Flag => "malformed.flag",
    Scope => "malformed.scope",
    LevelParam => "malformed.level-param",
    LevelDepth => "malformed.level-depth",
    Bound => "malformed.bound",
    Noncanonical => "malformed.noncanonical",
    PositOrder => "malformed.posit-order",
    Discriminator => "malformed.discriminator",
    ManifestDuplicate => "malformed.manifest-duplicate",
    ProbeArity => "malformed.probe-arity",
    FrameTruncated => "malformed.frame-truncated",
    FrameOp => "malformed.frame-op",
    FrameEmpty => "malformed.frame-empty",
    FrameSelection => "malformed.frame-selection",
    FrameTrailing => "malformed.frame-trailing",
    Size => "unsupported.size",
    Type => "refused.type",
    Universe => "refused.universe",
    LevelCount => "refused.level-count",
    Selector => "refused.selector",
    Unresolved => "refused.unresolved",
    Cycle => "refused.cycle",
    Collision => "refused.collision",
    PositSet => "refused.posit-set",
    Wen => "refused.wen",
    TypedDiscriminator => "refused.discriminator",
    Limit => "unsupported.limit",
    Cone => "unsupported.cone",
    Fuel => "exhausted.fuel",
    Selection => "refused.selection",
    Law => "unsupported.law",
}

pub type Result<T> = std::result::Result<T, Reason>;

/// All reads consume actual bytes before allocating space for the decoded value.
pub(crate) struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (value, rest) = self.0.split_at_checked(n).ok_or(Reason::Truncated)?;
        self.0 = rest;
        Ok(value)
    }

    pub fn byte(&mut self) -> Result<u8> { Ok(self.take(1)?[0]) }
    pub fn word(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    pub fn wide(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub fn flag(&mut self) -> Result<bool> {
        match self.byte()? { 0 => Ok(false), 1 => Ok(true), _ => Err(Reason::Flag) }
    }
    pub fn string(&mut self) -> Result<String> {
        let size = self.word()? as usize;
        if size > 4096 { return Err(Reason::Bound); }
        std::str::from_utf8(self.take(size)?).map(str::to_owned).map_err(|_| Reason::Utf8)
    }
    pub fn digest(&mut self) -> Result<Digest> { Ok(self.take(32)?.try_into().unwrap()) }

    pub fn finish(self) -> Result<()> {
        if self.0.is_empty() { Ok(()) } else { Err(Reason::Trailing) }
    }
}

/// Implementation byte limits (§8.20). Callers can select a profile per operation.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub(crate) public: u32,
    pub(crate) hidden: u32,
    pub(crate) probe: u32,
    pub(crate) frame: u32,
}

impl Limits {
    /// Rule 8.20.5 sets lower bounds for implementation profiles.
    pub fn new(public: u32, hidden: u32, probe: u32, frame: u32) -> Option<Self> {
        if public.min(hidden).min(probe) < 65_536 || frame < 1_048_576 { return None; }
        Some(Self { public, hidden, probe, frame })
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self { public: 16<<20, hidden: 16<<20, probe: 16<<20, frame: 64<<20 }
    }
}

pub(crate) fn count(n: usize) -> Result<u32> {
    u32::try_from(n).map_err(|_| Reason::Bound)
}
