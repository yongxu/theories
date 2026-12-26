//! Static `daoli-spec` + Canonical Lexicon, Dynamic `lexicon_overlay`,
//! Explicit-Sign `ExactRat`, and Multi-Path Lattice Tokenizer (`Op 15`).
//!
//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats,
//! zero `HashMap`/`HashSet`, zero `regex`, zero non-test `.unwrap()`/`.expect()`.

#![forbid(unsafe_code)]

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_spec::{
    is_guard1_neutral, is_restrictor_glyph, is_unmapped_glyph, is_view_glyph, lookup_compact_glyph,
    lookup_english_anchor, lookup_math_operator, lookup_unambiguous_head, lookup_wen_atom,
    AtomRole, CombinatorId, CompactGlyphKind, EnglishAnchorKind, Stratum as SpecStratum,
    WEN_GUARD1_NEUTRAL_NOUNS,
};

use crate::ir::{CombinatorSymbol, Diagnostic, Stratum};
use crate::json::Value;

/// Explicit sign for `.wen`-safe `ExactRat`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Sign {
    Pos,
    Neg,
}

/// Explicit-sign checked exact rational (`0` floats; safe against `i64::MIN` negation).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExactRat {
    pub sign: Sign,
    pub num: u64,
    pub den: u64,
}

impl ExactRat {
    pub const fn zero() -> Self {
        Self {
            sign: Sign::Pos,
            num: 0,
            den: 1,
        }
    }

    pub const fn one() -> Self {
        Self {
            sign: Sign::Pos,
            num: 1,
            den: 1,
        }
    }

    pub fn new(sign: Sign, num: u64, den: u64) -> Result<Self, Diagnostic> {
        if den == 0 {
            return Err(Diagnostic::err("E-CGG-SYNTAX", "ExactRat zero denominator"));
        }
        if num == 0 {
            return Ok(Self::zero());
        }
        let g = gcd_u128(u128::from(num), u128::from(den));
        let n = u64::try_from(u128::from(num) / g)
            .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat numerator overflow"))?;
        let d = u64::try_from(u128::from(den) / g)
            .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat denominator overflow"))?;
        Ok(Self { sign, num: n, den: d })
    }

    pub const fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let sign = if v < 0 { Sign::Neg } else { Sign::Pos };
        Self {
            sign,
            num: v.unsigned_abs(),
            den: 1,
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, Diagnostic> {
        let trimmed = s.trim();
        if trimmed.is_empty() {
            return Err(Diagnostic::err("E-CGG-SYNTAX", "empty ExactRat string"));
        }
        if let Some((num_s, den_s)) = trimmed.split_once('/') {
            let (sign, n_digits) = if let Some(rest) = num_s.strip_prefix('-') {
                (Sign::Neg, rest)
            } else if let Some(rest) = num_s.strip_prefix('+') {
                (Sign::Pos, rest)
            } else {
                (Sign::Pos, num_s)
            };
            if n_digits.is_empty()
                || den_s.is_empty()
                || !n_digits.bytes().all(|b| b.is_ascii_digit())
                || !den_s.bytes().all(|b| b.is_ascii_digit())
            {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("invalid ExactRat `{trimmed}`"),
                ));
            }
            let n = n_digits
                .parse::<u64>()
                .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat numerator u64 overflow"))?;
            let d = den_s
                .parse::<u64>()
                .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat denominator u64 overflow"))?;
            Self::new(sign, n, d)
        } else {
            let (sign, digits) = if let Some(rest) = trimmed.strip_prefix('-') {
                (Sign::Neg, rest)
            } else if let Some(rest) = trimmed.strip_prefix('+') {
                (Sign::Pos, rest)
            } else {
                (Sign::Pos, trimmed)
            };
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("invalid ExactRat `{trimmed}`"),
                ));
            }
            let n = digits
                .parse::<u64>()
                .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat integer u64 overflow"))?;
            Self::new(sign, n, 1)
        }
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, Diagnostic> {
        let ln = i128::from(self.num) * if self.sign == Sign::Neg { -1 } else { 1 };
        let rn = i128::from(rhs.num) * if rhs.sign == Sign::Neg { -1 } else { 1 };
        let ld = i128::from(self.den);
        let rd = i128::from(rhs.den);
        let num = ln
            .checked_mul(rd)
            .and_then(|a| rn.checked_mul(ld).and_then(|b| a.checked_add(b)))
            .ok_or_else(|| Diagnostic::err("E-CGG-LIMIT", "ExactRat add overflow"))?;
        let den = ld
            .checked_mul(rd)
            .ok_or_else(|| Diagnostic::err("E-CGG-LIMIT", "ExactRat mul overflow"))?;
        reduce_i128(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, Diagnostic> {
        let neg_rhs = if rhs.num == 0 {
            rhs
        } else {
            Self {
                sign: match rhs.sign {
                    Sign::Pos => Sign::Neg,
                    Sign::Neg => Sign::Pos,
                },
                num: rhs.num,
                den: rhs.den,
            }
        };
        self.checked_add(neg_rhs)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, Diagnostic> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::zero());
        }
        let sign = if self.sign == rhs.sign {
            Sign::Pos
        } else {
            Sign::Neg
        };
        let n = u128::from(self.num)
            .checked_mul(u128::from(rhs.num))
            .ok_or_else(|| Diagnostic::err("E-CGG-LIMIT", "ExactRat mul overflow"))?;
        let d = u128::from(self.den)
            .checked_mul(u128::from(rhs.den))
            .ok_or_else(|| Diagnostic::err("E-CGG-LIMIT", "ExactRat mul overflow"))?;
        let g = gcd_u128(n, d);
        let rn = u64::try_from(n / g)
            .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat numerator u64 overflow"))?;
        let rd = u64::try_from(d / g)
            .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat denominator u64 overflow"))?;
        Ok(Self {
            sign,
            num: rn,
            den: rd,
        })
    }

    pub fn checked_cmp(self, rhs: Self) -> core::cmp::Ordering {
        let ln = i128::from(self.num) * if self.sign == Sign::Neg { -1 } else { 1 };
        let rn = i128::from(rhs.num) * if rhs.sign == Sign::Neg { -1 } else { 1 };
        (ln * i128::from(rhs.den)).cmp(&(rn * i128::from(self.den)))
    }

    pub fn to_json_value(self) -> Value {
        if self.den == 1 {
            if self.num == 0 {
                return Value::i64_num(0);
            }
            if self.sign == Sign::Pos && self.num <= i64::MAX as u64 {
                return Value::i64_num(self.num as i64);
            }
            if self.sign == Sign::Neg && self.num <= (i64::MAX as u64) + 1 {
                let v = if self.num == (i64::MAX as u64) + 1 {
                    i64::MIN
                } else {
                    -(self.num as i64)
                };
                return Value::i64_num(v);
            }
        }
        let prefix = if self.sign == Sign::Neg { "-" } else { "" };
        if self.den == 1 {
            Value::from(format!("{prefix}{}", self.num))
        } else {
            Value::from(format!("{prefix}{}/{}", self.num, self.den))
        }
    }

    pub fn to_string_repr(self) -> String {
        let prefix = if self.sign == Sign::Neg { "-" } else { "" };
        if self.den == 1 {
            format!("{prefix}{}", self.num)
        } else {
            format!("{prefix}{}/{}", self.num, self.den)
        }
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.checked_cmp(*other)
    }
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

fn reduce_i128(num: i128, den: i128) -> Result<ExactRat, Diagnostic> {
    if den == 0 {
        return Err(Diagnostic::err("E-CGG-SYNTAX", "ExactRat zero denominator"));
    }
    if num == 0 {
        return Ok(ExactRat::zero());
    }
    let sign = if (num < 0) ^ (den < 0) {
        Sign::Neg
    } else {
        Sign::Pos
    };
    let an = num.unsigned_abs();
    let ad = den.unsigned_abs();
    let g = gcd_u128(an, ad);
    let n = u64::try_from(an / g)
        .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat numerator overflow"))?;
    let d = u64::try_from(ad / g)
        .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "ExactRat denominator overflow"))?;
    Ok(ExactRat { sign, num: n, den: d })
}

/// The 4 mutually exclusive compositional fates of a chart cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum CompositionFate {
    Intact = 0,
    Projected = 1,
    Severed = 2,
    OpenLocus = 3,
}

impl CompositionFate {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Intact => "INTACT",
            Self::Projected => "PROJECTED",
            Self::Severed => "SEVERED",
            Self::OpenLocus => "OPEN_LOCUS",
        }
    }

    pub const fn rank(self) -> u8 {
        self as u8
    }

    /// Join closed-vocabulary fates (`INTACT < PROJECTED < SEVERED`).
    pub const fn join_closed(self, other: Self) -> Self {
        match (self, other) {
            (Self::OpenLocus, _) | (_, Self::OpenLocus) => Self::OpenLocus,
            (Self::Severed, _) | (_, Self::Severed) => Self::Severed,
            (Self::Projected, _) | (_, Self::Projected) => Self::Projected,
            (Self::Intact, Self::Intact) => Self::Intact,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LexCategory {
    Carrier,
    Noun,
    Pronoun,
    Numeral,
    Domain,
    VerbAction,
    DoIntervene,
    Observe,
    Pred,
    Property,
    PredComp,
    QuotientRel,
    Neg,
    Causative,
    Putative,
    Copula,
    CompareOp,
    Conj,
    Disj,
    ImpCond,
    QuantAll,
    RestrictAdv,
    AdvDegree,
    AspectTime,
    ModalDeontic,
    ModalCap,
    ModalPoss,
    ModalNec,
    ModalNeg,
    ParticleGen,
    ParticleLoc,
    ParticleMeans,
    ParticleSrc,
    ParticleDst,
    ParticleTopic,
    ParticleEnd,
    ParticleNom,
    ParticleAssess,
    ParticleIff,
    ParticleComp,
    IdiomaticSevered,
    Fw1Monitor,
    DualBareDang,
    DualBareChang,
    Valuation,
    Orientation,
    UnmappedYet,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StaticLexSpec {
    pub glyph: &'static str,
    pub cat: LexCategory,
    pub stratum: Stratum,
    pub forbid_lean_anchors: bool,
}

pub const CANONICAL_STATIC_LEX: &[StaticLexSpec] = &[
    StaticLexSpec { glyph: "之", cat: LexCategory::ParticleGen, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "以", cat: LexCategory::ParticleMeans, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "于", cat: LexCategory::ParticleLoc, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "自", cat: LexCategory::ParticleSrc, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "从", cat: LexCategory::ParticleSrc, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "由", cat: LexCategory::ParticleSrc, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "至", cat: LexCategory::ParticleDst, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "而", cat: LexCategory::Conj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "且", cat: LexCategory::Conj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "并", cat: LexCategory::Conj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "与", cat: LexCategory::Conj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "及", cat: LexCategory::Conj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "以及", cat: LexCategory::Conj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "抑或", cat: LexCategory::Disj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "或", cat: LexCategory::Disj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "则", cat: LexCategory::ImpCond, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "即", cat: LexCategory::ImpCond, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "当且仅当", cat: LexCategory::ParticleIff, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "凡", cat: LexCategory::QuantAll, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "皆", cat: LexCategory::QuantAll, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "每", cat: LexCategory::QuantAll, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "所", cat: LexCategory::ParticleNom, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "可", cat: LexCategory::ModalPoss, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "必", cat: LexCategory::ModalNec, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "无", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "非", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "不", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "未", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "莫", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "靡", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "罔", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "蔑", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "匪", cat: LexCategory::Neg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "厥", cat: LexCategory::Pronoun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "攸", cat: LexCategory::ParticleNom, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "叵", cat: LexCategory::ModalNeg, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "也", cat: LexCategory::ParticleEnd, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "矣", cat: LexCategory::ParticleEnd, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "焉", cat: LexCategory::ParticleEnd, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "仅", cat: LexCategory::RestrictAdv, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "唯", cat: LexCategory::RestrictAdv, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "独", cat: LexCategory::RestrictAdv, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "强", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "使", cat: LexCategory::Causative, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "令", cat: LexCategory::Causative, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "愈", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "越", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "诚", cat: LexCategory::ParticleAssess, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "乃", cat: LexCategory::ParticleAssess, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "既", cat: LexCategory::ParticleAssess, stratum: Stratum::S2, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "故", cat: LexCategory::ParticleAssess, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "因", cat: LexCategory::ParticleAssess, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "虽", cat: LexCategory::ParticleAssess, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "然", cat: LexCategory::ParticleAssess, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "亦", cat: LexCategory::Conj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "互", cat: LexCategory::Conj, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "相", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "为", cat: LexCategory::Copula, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "不如", cat: LexCategory::CompareOp, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "非常", cat: LexCategory::PredComp, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "以为", cat: LexCategory::Putative, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "推", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "止", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "若", cat: LexCategory::ImpCond, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "者", cat: LexCategory::ParticleTopic, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "能", cat: LexCategory::ModalCap, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "循", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "当", cat: LexCategory::DualBareDang, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "应", cat: LexCategory::ModalDeontic, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "宜", cat: LexCategory::ModalDeontic, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "勿", cat: LexCategory::ModalDeontic, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "欲", cat: LexCategory::ModalDeontic, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "敢", cat: LexCategory::ModalDeontic, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "义", cat: LexCategory::Valuation, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "愿", cat: LexCategory::Orientation, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "如", cat: LexCategory::UnmappedYet, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "道", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "名", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "物", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "体", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "兼", cat: LexCategory::Domain, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "戈", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "久", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "表", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "底", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "源", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "外源", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "果", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "退路", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "旧绩", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "外察", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "自盲", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "然否", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "固然", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "自同", cat: LexCategory::Pred, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "君", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "臣", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "父", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "子", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "老", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "幼", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "人", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "民", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "心", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "己", cat: LexCategory::Pronoun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "我", cat: LexCategory::Pronoun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "吾", cat: LexCategory::Pronoun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "他", cat: LexCategory::Pronoun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "此", cat: LexCategory::Pronoun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "彼", cat: LexCategory::Pronoun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "其", cat: LexCategory::Pronoun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "律", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "理", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "用", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "向", cat: LexCategory::Carrier, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "公", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "实", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "虚", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "小", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "大", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "全", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "据", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "病", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "尚", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "历", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "时", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "弱", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "动", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "静", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "天下", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "验", cat: LexCategory::Observe, stratum: Stratum::S2, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "生", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "观", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "照", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "识", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "拿", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "取", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "持", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "放", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "舍", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "交", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "留", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "撤", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "抓", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "束", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "控", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "耗", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "竭", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "扶", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "移", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "盈", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "已", cat: LexCategory::VerbAction, stratum: Stratum::S2, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "补", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "分", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "合", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "入", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "出", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "守", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "保", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "闭", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "开", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "断", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "绝", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "盲", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "锁", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "校", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "察", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "读", cat: LexCategory::Observe, stratum: Stratum::U, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "重读", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "选", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "指", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "概", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "代", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "喜", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "悲", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "知", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "行", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "言", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "思", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "学", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "立", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "成", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "坏", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "化", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "反", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "续", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "返", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "展", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "退", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "进", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "护", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "防", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "探", cat: LexCategory::Observe, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "转", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "通", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "贯", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "兴", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "衰", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "盛", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "灭", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "息", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "枯", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "失", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "得", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "有", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "是", cat: LexCategory::Copula, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "在", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "同", cat: LexCategory::Pred, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "异", cat: LexCategory::Pred, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "等", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "拉", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "切", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "拼", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "借", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "还", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "给", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "夺", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "说", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "问", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "答", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "藏", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "隐", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "骗", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "停", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "溢", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "毁", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "破", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "存", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "亡", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "流", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "核", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "界", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "态", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "步", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "层", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "际", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "量", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "序", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "储", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "患", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "原", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "体", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "限", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "正", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "距", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "率", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "熵", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "害", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "常", cat: LexCategory::DualBareChang, stratum: Stratum::S3, forbid_lean_anchors: true },
    StaticLexSpec { glyph: "新", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "旧", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "绩", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "内", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "外", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "上", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "下", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "多", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "少", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "长", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "短", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "今", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "昔", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "先", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "后", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "本", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "末", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "真", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "假", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "伪", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "善", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "恶", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "贤", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "亲", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "重", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "轻", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "高", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "卑", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "远", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "近", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "美", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "丑", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "尊", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "贵", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "贱", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "蛙", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "鹑", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "趾", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "武", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "天", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "地", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "水", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "火", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "山", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "门", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "路", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "环", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "余", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "裕", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "稳", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "危", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "安", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "治", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "乱", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "明", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "暗", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "广", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "窄", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "缓", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "渐", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "永", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "复", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "仍", cat: LexCategory::AdvDegree, stratum: Stratum::S2, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "一", cat: LexCategory::Numeral, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "二", cat: LexCategory::Numeral, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "两", cat: LexCategory::Numeral, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "三", cat: LexCategory::Numeral, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "白", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "马", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "秦", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "汉", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "关", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "独立", cat: LexCategory::Pred, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "盲区", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "余量", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "内储", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "外补", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "闭环", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "系统", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "接口", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "边界", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "规则", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "信号", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "证据", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "局部", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "全局", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "表面", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "底层", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "足", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "杯", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "桌", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "边", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "桌边", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "扶手", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "栏杆", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "急", cat: LexCategory::AdvDegree, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "鸟", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "雏鸟", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "古松", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "飞鸟", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "羽", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "伤", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "坠", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "信", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "原体", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "无知", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "有所隐", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "向外", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "向内", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "误", cat: LexCategory::Property, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "甲", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "乙", cat: LexCategory::Noun, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "真底", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "伪名", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "新系统", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "不足为据", cat: LexCategory::Pred, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "缘", cat: LexCategory::ParticleSrc, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "承", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "系", cat: LexCategory::Carrier, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "附", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "塞", cat: LexCategory::DoIntervene, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "释", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "离", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "归", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "谓", cat: LexCategory::Putative, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "变", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "养", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "损", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "亏", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
    StaticLexSpec { glyph: "益", cat: LexCategory::VerbAction, stratum: Stratum::S1, forbid_lean_anchors: false },
];

pub const GUARD1_NEUTRAL_CARRIERS: &[&str] = WEN_GUARD1_NEUTRAL_NOUNS;

pub const RELATIONAL_QUOTIENT_OPERATORS: &[&str] = &["只看", "概全", "偏取", "独观", "以小概全", "以表概全"];

pub const DANG_SAFE_WORDS: &[&str] = &[
    "当且仅当", "当@即", "当@今", "当@应", "当下", "当今", "当前", "当时", "当此", "当际",
    "适当", "恰当", "相当", "应当", "当然", "当选", "当做", "当作", "当成", "担当",
    "稳当", "得当", "妥当",
];

pub const DANG_TIME_JIN_WORDS: &[&str] = &["当下", "当今", "当前", "当时", "当此", "当际"];

pub const CHANG_SAFE_WORDS: &[&str] = &[
    "常@恒", "常@频", "常@纲", "常道", "常稳", "常态", "常规", "恒常", "正常", "异常", "非常",
    "日常", "通常", "寻常", "经常", "常常", "常见", "常用", "常有", "常驻", "常德", "五常",
];

pub const CHANG_S1_ETERNAL_WORDS: &[&str] = &["常道", "常稳", "恒常"];
pub const CHANG_S2_FREQ_WORDS: &[&str] = &["常见", "常用", "常有", "经常", "常常"];
pub const CHANG_S3_NORMATIVE_WORDS: &[&str] = &["常德", "五常"];

pub const NORMATIVE_COMPOUNDS: &[&str] = &[
    "应当", "应该", "必须", "当@应", "常@纲", "常德", "五常", "愿", "勿", "应", "宜", "欲", "敢",
    "为了", "应为",
];

pub const MULTI_FIBER_S1_COMPOUNDS: &[(&str, LexCategory, &str)] = &[
    ("既欲", LexCategory::ModalPoss, "fa_explicit_val_premise"),
    ("既愿", LexCategory::ModalPoss, "fa_explicit_val_premise"),
    ("欲坠", LexCategory::Pred, "prospective_s1"),
    ("欲断", LexCategory::Pred, "prospective_s1"),
    ("欲来", LexCategory::Pred, "prospective_s1"),
    ("欲往", LexCategory::Pred, "prospective_s1"),
    ("欲止", LexCategory::Pred, "prospective_s1"),
    ("欲变", LexCategory::Pred, "prospective_s1"),
    ("欲竭", LexCategory::Pred, "prospective_s1"),
    ("欲溢", LexCategory::Pred, "prospective_s1"),
    ("欲灭", LexCategory::Pred, "prospective_s1"),
    ("欲衰", LexCategory::Pred, "prospective_s1"),
    ("相应", LexCategory::VerbAction, "causal_response"),
    ("应对", LexCategory::VerbAction, "causal_response"),
    ("反应", LexCategory::VerbAction, "causal_response"),
    ("感应", LexCategory::VerbAction, "causal_response"),
    ("适应", LexCategory::VerbAction, "causal_response"),
    ("应之", LexCategory::VerbAction, "causal_response"),
    ("相宜", LexCategory::Pred, "structural_fit"),
    ("适宜", LexCategory::Pred, "structural_fit"),
    ("器宜其境", LexCategory::Pred, "structural_fit"),
    ("莫不", LexCategory::QuantAll, "K1.NoExists"),
    ("莫能", LexCategory::QuantAll, "K1.NoExists"),
    ("莫非", LexCategory::QuantAll, "K1.NoExists"),
];

pub const IDIOM_DRIFT_WORDS: &[(&str, &str)] = &[
    ("东西", "domain_entity_carrier"),
    ("马上", "temporal_immediate"),
    ("左右", "approx_neighborhood"),
    ("不高兴", "negated_affect_state"),
];

pub const FW1_MONITOR_GLYPHS: &[(&str, &str)] = &[
    ("已", "closed_past"),
    ("既", "perfective_past"),
    ("曾", "experiential_past"),
    ("仍", "persistence_from_past"),
    ("常@频", "empirical_frequency"),
    ("验", "monitor"),
];

pub const ETERNAL_CLAIM_GLYPHS: &[(&str, &str)] = &[
    ("永", "eternal_invariant"),
    ("恒", "constant_invariant"),
    ("常@恒", "constant_invariant"),
    ("凡", "universal_forall"),
];

pub const F5_TEMPORAL_ALL: &[(&str, Stratum, bool, bool)] = &[
    ("永", Stratum::S1, false, true),
    ("恒", Stratum::S1, false, true),
    ("常@恒", Stratum::S1, false, true),
    ("始", Stratum::S1, false, false),
    ("终", Stratum::S1, false, false),
    ("尽", Stratum::S1, false, false),
    ("已", Stratum::S2, true, false),
    ("既", Stratum::S2, true, false),
    ("曾", Stratum::S2, true, false),
    ("常@频", Stratum::S2, true, false),
    ("先", Stratum::S1, false, false),
    ("早", Stratum::S1, false, false),
    ("仍", Stratum::S2, true, false),
    ("今", Stratum::S1, false, false),
    ("当@今", Stratum::S1, false, false),
    ("乃", Stratum::S1, false, false),
    ("遂", Stratum::S1, false, false),
    ("渐", Stratum::S1, false, false),
    ("顿", Stratum::S1, false, false),
    ("愈", Stratum::S1, false, false),
    ("将", Stratum::S1, false, false),
    ("未", Stratum::S1, false, false),
    ("暂", Stratum::S1, false, false),
    ("后", Stratum::S1, false, false),
    ("晚", Stratum::S1, false, false),
    ("待", Stratum::S1, false, false),
    ("再", Stratum::S1, false, false),
    ("常@纲", Stratum::S3, false, false),
];

pub const COMPARE_CARRIERS: &[&str] = &["稳度", "值", "度"];

pub const COMPARE_OPERATORS: &[(&str, &str)] = &[
    ("不低于", ">="),
    ("不高于", "<="),
    ("不等于", "!="),
    ("高于", ">"),
    ("大于", ">"),
    ("胜于", ">"),
    ("低于", "<"),
    ("小于", "<"),
    ("等于", "=="),
    ("过半", ">1/2"),
];

pub const FUNCTIONAL_PARTICLES: &[&str] = &[
    "的", "之", "不", "非", "未", "莫", "匪", "而", "且", "并", "与", "及", "和", "或", "抑或",
    "若", "则", "即", "以", "于", "自", "从", "由", "至", "使", "令", "者", "也", "矣", "如",
];

pub const fn combinator_from_spec(c: CombinatorId) -> CombinatorSymbol {
    match c {
        CombinatorId::CoreRoot => CombinatorSymbol::CoreRoot,
        CombinatorId::K1Pi => CombinatorSymbol::K1Pi,
        CombinatorId::K1Lam => CombinatorSymbol::K1Lam,
        CombinatorId::K1App => CombinatorSymbol::K1App,
        CombinatorId::K1Let => CombinatorSymbol::K1Let,
        CombinatorId::K2SigmaRefine => CombinatorSymbol::K2SigmaRefine,
        CombinatorId::K2Restrict => CombinatorSymbol::K2Restrict,
        CombinatorId::K2ProjDom => CombinatorSymbol::K2ProjDom,
        CombinatorId::K2ProjCod => CombinatorSymbol::K2ProjCod,
        CombinatorId::K3Prod => CombinatorSymbol::K3Prod,
        CombinatorId::K3Meet => CombinatorSymbol::K3Meet,
        CombinatorId::K3Swap => CombinatorSymbol::K3Swap,
        CombinatorId::K4ContextEq => CombinatorSymbol::K4ContextEq,
        CombinatorId::K4ExactSummary => CombinatorSymbol::K4ExactSummary,
        CombinatorId::K4FiberPin => CombinatorSymbol::K4FiberPin,
        CombinatorId::K4OpSeq => CombinatorSymbol::K4OpSeq,
        CombinatorId::K5Lfp => CombinatorSymbol::K5Lfp,
        CombinatorId::K5Gfp => CombinatorSymbol::K5Gfp,
        CombinatorId::K5Box => CombinatorSymbol::K5Box,
        CombinatorId::K5Reach => CombinatorSymbol::K5Reach,
        CombinatorId::K6aMonitorFW1 => CombinatorSymbol::K6aMonitorFW1,
        CombinatorId::K6bOfferFW2 => CombinatorSymbol::K6bOfferFW2,
        CombinatorId::K6cQuoteWall4 => CombinatorSymbol::K6cQuoteWall4,
    }
}

pub const fn stratum_from_spec(s: SpecStratum) -> Stratum {
    match s {
        SpecStratum::S1 => Stratum::S1,
        SpecStratum::S2 => Stratum::S2,
        SpecStratum::S3 => Stratum::S3,
        SpecStratum::U => Stratum::U,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LexTokenMeta {
    pub glyph: String,
    pub cat: LexCategory,
    pub operator_kind: &'static str,
    pub cgg_kind: &'static str,
    pub combinator: CombinatorSymbol,
    pub stratum: Stratum,
    pub offer_id: Option<u32>,
    pub offer_tag: Option<String>,
    pub forbid_lean_anchors: bool,
    pub idiom_drift: bool,
    pub idiom_coord: Option<String>,
    pub triggers_projected: bool,
    pub is_fw1_monitor: bool,
    pub is_eternal_claim: bool,
    pub is_unmapped: bool,
    pub unmapped_parts: Vec<String>,
    pub exact_rat: Option<ExactRat>,
    pub cmp_op: Option<&'static str>,
    pub sense_tag: Option<String>,
    pub neutral_verb_ops: bool,
    pub role_frame: Option<Value>,
    pub provenance: Option<String>,
}

impl LexTokenMeta {
    pub fn fate(&self) -> CompositionFate {
        if self.is_unmapped {
            CompositionFate::OpenLocus
        } else if self.triggers_projected {
            CompositionFate::Projected
        } else if self.idiom_drift {
            CompositionFate::Severed
        } else {
            CompositionFate::Intact
        }
    }
}

fn op_and_comb_for_cat(cat: LexCategory) -> (&'static str, &'static str, CombinatorSymbol) {
    match cat {
        LexCategory::Carrier
        | LexCategory::Noun
        | LexCategory::Pronoun
        | LexCategory::Numeral
        | LexCategory::Domain
        | LexCategory::IdiomaticSevered
        | LexCategory::Valuation
        | LexCategory::Orientation => ("CARRIER", "Root", CombinatorSymbol::CoreRoot),
        LexCategory::VerbAction => ("VERB_ACTION", "ValenceAct", CombinatorSymbol::K1App),
        LexCategory::DoIntervene => ("DO_INTERVENE", "ValenceAct", CombinatorSymbol::K1App),
        LexCategory::Observe => ("OBSERVE", "FreshRead", CombinatorSymbol::K4ContextEq),
        LexCategory::Pred | LexCategory::Property | LexCategory::PredComp => {
            ("PRED", "RolePred", CombinatorSymbol::K1App)
        }
        LexCategory::QuotientRel => ("QUOTIENT", "QuotPack", CombinatorSymbol::K4ExactSummary),
        LexCategory::Neg | LexCategory::ModalNeg => ("NOT", "Not", CombinatorSymbol::K1App),
        LexCategory::Causative => ("DO_INTERVENE", "ValenceAct", CombinatorSymbol::K1App),
        LexCategory::Putative => ("PERSPECTIVE", "ValenceAct", CombinatorSymbol::K1App),
        LexCategory::Copula => ("DEF_EQ", "WitnessTag", CombinatorSymbol::K4ContextEq),
        LexCategory::CompareOp => ("COMPARE", "RoleApp", CombinatorSymbol::K1App),
        LexCategory::Conj => ("AND", "Meet", CombinatorSymbol::K3Meet),
        LexCategory::Disj => ("OR", "Seq", CombinatorSymbol::K3Meet),
        LexCategory::ImpCond => ("IMPLIES", "Implies", CombinatorSymbol::K1App),
        LexCategory::QuantAll => ("QUANT", "Forall", CombinatorSymbol::K1Pi),
        LexCategory::RestrictAdv => ("RESTRICT", "Restrict", CombinatorSymbol::K2Restrict),
        LexCategory::AdvDegree | LexCategory::AspectTime => {
            ("OBSERVE", "FreshRead", CombinatorSymbol::K4ContextEq)
        }
        LexCategory::ModalDeontic => ("FW2_OFFER", "OfferNode", CombinatorSymbol::K6bOfferFW2),
        LexCategory::ModalCap | LexCategory::ModalPoss | LexCategory::ModalNec => {
            ("PRED", "RolePred", CombinatorSymbol::K1App)
        }
        LexCategory::ParticleGen
        | LexCategory::ParticleLoc
        | LexCategory::ParticleMeans
        | LexCategory::ParticleSrc
        | LexCategory::ParticleDst
        | LexCategory::ParticleTopic
        | LexCategory::ParticleEnd
        | LexCategory::ParticleNom
        | LexCategory::ParticleAssess
        | LexCategory::ParticleComp => ("CARRIER", "Root", CombinatorSymbol::CoreRoot),
        LexCategory::ParticleIff => ("IFF", "Implies", CombinatorSymbol::K1App),
        LexCategory::Fw1Monitor => ("FW1_WINDOW", "Monitor", CombinatorSymbol::K6aMonitorFW1),
        LexCategory::DualBareDang | LexCategory::DualBareChang => {
            ("FW2_OFFER", "OfferNode", CombinatorSymbol::K6bOfferFW2)
        }
        LexCategory::UnmappedYet => ("UNMAPPED_YET", "UnmappedYet", CombinatorSymbol::CoreRoot),
    }
}

pub fn parse_overlay_category_strict(cat_str: &str) -> Option<LexCategory> {
    let up = cat_str.trim().to_ascii_uppercase();
    match up.as_str() {
        "CARRIER" => Some(LexCategory::Carrier),
        "PRED" | "PREDICATE" => Some(LexCategory::Pred),
        "PROPERTY" | "ADJ" => Some(LexCategory::Property),
        "VERB_ACTION" | "VERB" => Some(LexCategory::VerbAction),
        "DO_INTERVENE" => Some(LexCategory::DoIntervene),
        "OBSERVE" => Some(LexCategory::Observe),
        "QUOTIENT" | "QUOTIENT_REL" => Some(LexCategory::QuotientRel),
        "FW2_OFFER" | "MODAL_DEONTIC" => Some(LexCategory::ModalDeontic),
        "ADVERB" | "ADV_DEGREE" => Some(LexCategory::AdvDegree),
        "ASPECT_TIME" => Some(LexCategory::AspectTime),
        "PARTICLE_COMP" => Some(LexCategory::CompareOp),
        "UNMAPPED_YET" => Some(LexCategory::UnmappedYet),
        _ => None,
    }
}

pub fn parse_overlay_category(cat_str: &str) -> LexCategory {
    parse_overlay_category_strict(cat_str).unwrap_or(LexCategory::Carrier)
}

fn stratum_rank(s: Stratum) -> u8 {
    match s {
        Stratum::S1 => 1,
        Stratum::S2 => 2,
        Stratum::S3 => 3,
        Stratum::U => 4,
    }
}

fn has_nonempty_lean_anchors(v: Option<&Value>) -> bool {
    match v {
        None | Some(Value::Null) => false,
        Some(Value::Array(arr)) => !arr.is_empty(),
        Some(Value::String(s)) => !s.trim().is_empty(),
        Some(_) => true,
    }
}

fn lookup_static_any(token: &str, context_school: Option<&str>) -> Option<LexTokenMeta> {
    if let Some(safe) = lookup_safe_compound(token) {
        return Some(safe);
    }
    if let Some(split) = lookup_split_tag(token) {
        return Some(split);
    }
    lookup_static(token, context_school)
}

fn static_fw2_floor(token: &str, context_school: Option<&str>) -> Option<LexTokenMeta> {
    if let Some(st) = lookup_static_any(token, context_school) {
        if matches!(st.stratum, Stratum::S3 | Stratum::U) || st.forbid_lean_anchors {
            return Some(st);
        }
    }
    if NORMATIVE_COMPOUNDS.contains(&token) {
        let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(LexCategory::ModalDeontic);
        return Some(LexTokenMeta {
            glyph: String::from(token),
            cat: LexCategory::ModalDeontic,
            operator_kind: op_kind,
            cgg_kind,
            combinator: comb,
            stratum: Stratum::S3,
            offer_id: Some(1),
            offer_tag: Some(format!("fw2:{token}")),
            forbid_lean_anchors: true,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("normative_compound")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        });
    }
    if NORMATIVE_COMPOUNDS.contains(&token) && !token.contains('@') && token.chars().count() > 1 {
        let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(LexCategory::ModalDeontic);
        return Some(LexTokenMeta {
            glyph: String::from(token),
            cat: LexCategory::ModalDeontic,
            operator_kind: op_kind,
            cgg_kind,
            combinator: comb,
            stratum: Stratum::S3,
            offer_id: Some(1),
            offer_tag: Some(format!("fw2:{token}")),
            forbid_lean_anchors: true,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("normative_compound")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        });
    }
    None
}

pub fn parse_overlay_stratum(raw: Option<&str>, default: Stratum) -> Result<Stratum, Diagnostic> {
    match raw {
        None => Ok(default),
        Some("S1") => Ok(Stratum::S1),
        Some("S2") => Ok(Stratum::S2),
        Some("S3") => Ok(Stratum::S3),
        Some("U") => Ok(Stratum::U),
        Some(other) => Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            format!("invalid overlay stratum `{other}` (expected S1, S2, S3, or U)"),
        )),
    }
}

/// Request-local dynamic overlay (`SituationBinding`, `custom_lexicon_keys`,
/// `verb_registry_overlay`, sequential `X者，Y也`, `context_school`).
#[derive(Clone, Debug, Default)]
pub struct OverlayLexicon {
    pub entries: BTreeMap<String, LexTokenMeta>,
    pub context_school: Option<String>,
    pub binding_keys: Vec<String>,
    pub defined_verbs: Vec<String>,
}

impl OverlayLexicon {
    pub fn from_request(v: &Value) -> Result<Self, Diagnostic> {
        let mut out = Self::default();
        if let Some(school) = v.str("context_school") {
            if !school.is_empty() {
                out.context_school = Some(String::from(school));
            }
        }
        let overlay = v.get("lexicon_overlay");
        if let Some(ov) = overlay {
            if let Some(school) = ov.str("context_school") {
                if !school.is_empty() {
                    out.context_school = Some(String::from(school));
                }
            }
            if let Some(b) = ov.get("binding").and_then(|x| {
                if matches!(x, Value::Null) { None } else { Some(x) }
            }) {
                out.ingest_binding(b)?;
            }
            if let Some(keys) = ov.get("custom_lexicon_keys").and_then(|x| x.as_array()) {
                for item in keys {
                    if let Some(k) = item.as_str() {
                        out.insert_custom_key(k)?;
                    }
                }
            }
            if let Some(entries) = ov.get("custom_entries").and_then(|x| x.as_array()) {
                for item in entries {
                    out.ingest_custom_entry(item)?;
                }
            }
            if let Some(verbs) = ov.get("verb_registry_overlay").and_then(|x| x.as_array()) {
                for item in verbs {
                    if let Some(vb) = item.as_str() {
                        out.check_no_fw2_downgrade(vb, Stratum::S1)?;
                        if !out.entries.contains_key(vb)
                            && lookup_static(vb, out.context_school.as_deref()).is_none_or(|m| m.is_unmapped)
                        {
                            out.register_defined_verb(vb)?;
                        }
                    }
                }
            }
        }
        Ok(out)
    }

    pub fn is_statically_fw2_locked(&self, key: &str) -> bool {
        static_fw2_floor(key, self.context_school.as_deref()).is_some()
    }

    fn check_no_fw2_downgrade(&self, key: &str, proposed_stratum: Stratum) -> Result<(), Diagnostic> {
        if key.is_empty() {
            return Ok(());
        }
        if let Some(st) = static_fw2_floor(key, self.context_school.as_deref()) {
            let required_min = if st.stratum == Stratum::U {
                Stratum::U
            } else {
                Stratum::S3
            };
            if stratum_rank(proposed_stratum) < stratum_rank(required_min) {
                return Err(Diagnostic::err(
                    "E-FW2-SMUGGLE",
                    format!(
                        "E-FW2-SMUGGLE: cannot downgrade statically {} glyph `{key}` to stratum {}",
                        st.stratum.as_str(),
                        proposed_stratum.as_str()
                    ),
                ));
            }
        }
        if let Some(existing) = self.entries.get(key) {
            if matches!(existing.stratum, Stratum::S3 | Stratum::U) || existing.forbid_lean_anchors {
                let required_min = if existing.stratum == Stratum::U {
                    Stratum::U
                } else {
                    Stratum::S3
                };
                if stratum_rank(proposed_stratum) < stratum_rank(required_min) {
                    return Err(Diagnostic::err(
                        "E-FW2-SMUGGLE",
                        format!(
                            "E-FW2-SMUGGLE: cannot downgrade FW2-locked overlay glyph `{key}` from {} to {}",
                            existing.stratum.as_str(),
                            proposed_stratum.as_str()
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    fn insert_overlay_entry(
        &mut self,
        key: &str,
        cat: LexCategory,
        triggers_projected: bool,
        stratum: Stratum,
        offer_tag: Option<String>,
    ) -> Result<(), Diagnostic> {
        if key.is_empty() {
            return Ok(());
        }
        self.check_no_fw2_downgrade(key, stratum)?;
        let static_floor = static_fw2_floor(key, self.context_school.as_deref());
        let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(cat);
        let is_fw2_locked = matches!(stratum, Stratum::S3 | Stratum::U)
            || static_floor.as_ref().is_some_and(|st| st.forbid_lean_anchors);
        let eff_offer_tag = if is_fw2_locked {
            offer_tag
                .filter(|s| !s.is_empty())
                .or_else(|| static_floor.as_ref().and_then(|st| st.offer_tag.clone()))
                .or_else(|| Some(format!("fw2:{key}")))
        } else {
            offer_tag.filter(|s| !s.is_empty())
        };
        let offer_id = if is_fw2_locked || eff_offer_tag.is_some() {
            static_floor
                .as_ref()
                .and_then(|st| st.offer_id)
                .or(Some(1))
        } else {
            None
        };
        let is_unmapped = matches!(cat, LexCategory::UnmappedYet);
        let meta = LexTokenMeta {
            glyph: String::from(key),
            cat,
            operator_kind: op_kind,
            cgg_kind,
            combinator: comb,
            stratum,
            offer_id,
            offer_tag: eff_offer_tag,
            forbid_lean_anchors: is_fw2_locked,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: triggers_projected || RELATIONAL_QUOTIENT_OPERATORS.contains(&key),
            is_fw1_monitor: stratum == Stratum::S2,
            is_eternal_claim: false,
            is_unmapped,
            unmapped_parts: if is_unmapped {
                vec![String::from(key)]
            } else {
                Vec::new()
            },
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("overlay")),
            neutral_verb_ops: key == "抓",
            role_frame: None,
            provenance: None,
        };
        if !self.binding_keys.iter().any(|x| x == key) {
            self.binding_keys.push(String::from(key));
        }
        self.entries.insert(String::from(key), meta);
        Ok(())
    }

    fn ingest_custom_entry(&mut self, item: &Value) -> Result<(), Diagnostic> {
        let Some(glyph) = item.str("glyph") else {
            return Ok(());
        };
        if glyph.is_empty() {
            return Ok(());
        }
        let cat_str = item.str("category").unwrap_or("CARRIER");
        let cat = parse_overlay_category(cat_str);
        // Stratum-safe default: omitted `"stratum"` defaults to `"S2"` (never silently promoted to `"S1"`).
        let stratum = parse_overlay_stratum(item.str("stratum"), Stratum::S2)?;
        self.check_no_fw2_downgrade(glyph, stratum)?;
        let static_floor = static_fw2_floor(glyph, self.context_school.as_deref());
        let is_fw2_locked = matches!(stratum, Stratum::S3 | Stratum::U)
            || static_floor.as_ref().is_some_and(|st| st.forbid_lean_anchors);
        if is_fw2_locked && has_nonempty_lean_anchors(item.get("lean_anchors")) {
            return Err(Diagnostic::err(
                "E-FW2-SMUGGLE",
                format!(
                    "E-FW2-SMUGGLE: Stratum {} custom entry `{glyph}` cannot declare lean_anchors",
                    stratum.as_str()
                ),
            ));
        }
        let is_unmapped = matches!(cat, LexCategory::UnmappedYet);
        let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(cat);
        let is_fw1 = item.get("is_fw1_monitor").and_then(|v| v.as_bool()).unwrap_or(false)
            || stratum == Stratum::S2;
        let is_eternal = item.get("is_eternal_claim").and_then(|v| v.as_bool()).unwrap_or(false);
        let triggers_projected = item
            .get("triggers_projected")
            .and_then(|v| v.as_bool())
            .unwrap_or(false)
            || RELATIONAL_QUOTIENT_OPERATORS.contains(&glyph);
        let raw_offer_tag = item
            .str("offer_tag")
            .filter(|s| !s.is_empty())
            .map(String::from);
        let offer_tag = if is_fw2_locked {
            raw_offer_tag
                .or_else(|| static_floor.as_ref().and_then(|st| st.offer_tag.clone()))
                .or_else(|| Some(format!("fw2:{glyph}")))
        } else {
            raw_offer_tag
        };
        let offer_id = if is_fw2_locked || offer_tag.is_some() {
            static_floor
                .as_ref()
                .and_then(|st| st.offer_id)
                .or(Some(1))
        } else {
            None
        };
        let role_frame = item
            .get("role_frame")
            .filter(|v| !matches!(v, Value::Null))
            .cloned();
        let provenance = match item.str("provenance") {
            None | Some("") => None,
            Some("interactive_overlay") => Some(String::from("interactive_overlay")),
            Some("wen_definition") => Some(String::from("wen_definition")),
            Some(other) => {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("invalid overlay provenance `{other}` (expected interactive_overlay or wen_definition)"),
                ));
            }
        };
        let meta = LexTokenMeta {
            glyph: String::from(glyph),
            cat,
            operator_kind: op_kind,
            cgg_kind,
            combinator: comb,
            stratum,
            offer_id,
            offer_tag,
            forbid_lean_anchors: is_fw2_locked,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected,
            is_fw1_monitor: is_fw1,
            is_eternal_claim: is_eternal,
            is_unmapped,
            unmapped_parts: if is_unmapped { vec![String::from(glyph)] } else { Vec::new() },
            exact_rat: None,
            cmp_op: item.str("cmp_op").and_then(|s| match s {
                ">" => Some(">"),
                "<" => Some("<"),
                ">=" => Some(">="),
                "<=" => Some("<="),
                "==" => Some("=="),
                "!=" => Some("!="),
                _ => None,
            }),
            sense_tag: item.str("sense_tag").map(String::from).or_else(|| Some(String::from("custom_entry"))),
            neutral_verb_ops: glyph == "抓",
            role_frame,
            provenance,
        };
        if !self.binding_keys.iter().any(|x| x == glyph) {
            self.binding_keys.push(String::from(glyph));
        }
        self.entries.insert(String::from(glyph), meta);
        Ok(())
    }

    pub fn register_wen_prelude_entry(
        &mut self,
        glyph: &str,
        cat: LexCategory,
        stratum: Stratum,
        offer_tag: Option<String>,
        triggers_projected: bool,
        sense_tag: Option<String>,
    ) -> Result<(), Diagnostic> {
        if glyph.is_empty() {
            return Ok(());
        }
        self.check_no_fw2_downgrade(glyph, stratum)?;
        let static_floor = static_fw2_floor(glyph, self.context_school.as_deref());
        let is_fw2_locked = matches!(stratum, Stratum::S3 | Stratum::U)
            || static_floor.as_ref().is_some_and(|st| st.forbid_lean_anchors);
        let is_unmapped = matches!(cat, LexCategory::UnmappedYet);
        let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(cat);
        let eff_offer_tag = if is_fw2_locked {
            offer_tag
                .filter(|s| !s.is_empty())
                .or_else(|| static_floor.as_ref().and_then(|st| st.offer_tag.clone()))
                .or_else(|| Some(format!("fw2:{glyph}")))
        } else {
            offer_tag.filter(|s| !s.is_empty())
        };
        let offer_id = if is_fw2_locked || eff_offer_tag.is_some() {
            static_floor
                .as_ref()
                .and_then(|st| st.offer_id)
                .or(Some(1))
        } else {
            None
        };
        if !self.binding_keys.iter().any(|x| x == glyph) {
            self.binding_keys.push(String::from(glyph));
        }
        if matches!(
            cat,
            LexCategory::VerbAction | LexCategory::DoIntervene | LexCategory::Observe
        ) && !self.defined_verbs.iter().any(|v| v == glyph)
        {
            self.defined_verbs.push(String::from(glyph));
        }
        let meta = LexTokenMeta {
            glyph: String::from(glyph),
            cat,
            operator_kind: op_kind,
            cgg_kind,
            combinator: comb,
            stratum,
            offer_id,
            offer_tag: eff_offer_tag,
            forbid_lean_anchors: is_fw2_locked,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: triggers_projected || RELATIONAL_QUOTIENT_OPERATORS.contains(&glyph),
            is_fw1_monitor: stratum == Stratum::S2,
            is_eternal_claim: false,
            is_unmapped,
            unmapped_parts: if is_unmapped {
                vec![String::from(glyph)]
            } else {
                Vec::new()
            },
            exact_rat: None,
            cmp_op: None,
            sense_tag: sense_tag.or_else(|| Some(String::from("wen_definition"))),
            neutral_verb_ops: glyph == "抓",
            role_frame: None,
            provenance: Some(String::from("wen_definition")),
        };
        self.entries.insert(String::from(glyph), meta);
        Ok(())
    }

    fn insert_custom_key(&mut self, key: &str) -> Result<(), Diagnostic> {
        self.insert_custom_key_with_stratum(key, Stratum::S1, None)
    }

    fn insert_custom_key_with_stratum(
        &mut self,
        key: &str,
        stratum: Stratum,
        offer_tag: Option<String>,
    ) -> Result<(), Diagnostic> {
        self.check_no_fw2_downgrade(key, stratum)?;
        if RELATIONAL_QUOTIENT_OPERATORS.contains(&key) {
            return self.insert_overlay_entry(key, LexCategory::QuotientRel, true, stratum, offer_tag);
        }
        if stratum == Stratum::S1 && offer_tag.is_none() {
            if let Some(static_meta) = lookup_static(key, self.context_school.as_deref()) {
                if !static_meta.is_unmapped {
                    if !self.binding_keys.iter().any(|x| x == key) {
                        self.binding_keys.push(String::from(key));
                    }
                    return Ok(());
                }
            }
        }
        self.insert_overlay_entry(key, LexCategory::Carrier, false, stratum, offer_tag)
    }

    fn ingest_binding(&mut self, b: &Value) -> Result<(), Diagnostic> {
        let binding_default_stratum = parse_overlay_stratum(b.str("stratum"), Stratum::S1)?;
        let mut entry_strata: BTreeMap<String, Stratum> = BTreeMap::new();
        for map_key in ["entry_strata", "stratum_map"] {
            if let Some(obj) = b.get(map_key).and_then(|x| x.as_object()) {
                for (k, v) in obj {
                    let st = parse_overlay_stratum(v.as_str(), binding_default_stratum)?;
                    entry_strata.insert(k.clone(), st);
                }
            }
        }

        fn extract_entry_spec<'a>(
            item: &'a Value,
            entry_strata: &BTreeMap<String, Stratum>,
            default_st: Stratum,
        ) -> Result<Option<(&'a str, Stratum, Option<String>)>, Diagnostic> {
            if let Some(p) = item.as_array() {
                let Some(k) = p.first().and_then(|x| x.as_str()) else {
                    return Ok(None);
                };
                let mut st = entry_strata.get(k).copied().unwrap_or(default_st);
                let mut offer_tag: Option<String> = None;
                if let Some(third) = p.get(2) {
                    if let Some(s) = third.as_str() {
                        st = parse_overlay_stratum(Some(s), st)?;
                    } else if third.as_object().is_some() {
                        if let Some(s) = third.str("stratum") {
                            st = parse_overlay_stratum(Some(s), st)?;
                        }
                        offer_tag = third.str("offer_tag").filter(|s| !s.is_empty()).map(String::from);
                    }
                }
                return Ok(Some((k, st, offer_tag)));
            }
            if item.as_object().is_some() {
                let Some(k) = item.str("glyph").or_else(|| item.str("key")) else {
                    return Ok(None);
                };
                let fallback = entry_strata.get(k).copied().unwrap_or(default_st);
                let st = parse_overlay_stratum(item.str("stratum"), fallback)?;
                let offer_tag = item.str("offer_tag").filter(|s| !s.is_empty()).map(String::from);
                return Ok(Some((k, st, offer_tag)));
            }
            Ok(None)
        }

        for field in ["entity_map", "attr_map"] {
            if let Some(arr) = b.get(field).and_then(|x| x.as_array()) {
                for item in arr {
                    if let Some((k, st, offer_tag)) =
                        extract_entry_spec(item, &entry_strata, binding_default_stratum)?
                    {
                        self.insert_custom_key_with_stratum(k, st, offer_tag)?;
                    }
                }
            }
        }
        if let Some(arr) = b.get("edge_map").and_then(|x| x.as_array()) {
            for item in arr {
                if let Some((k, st, offer_tag)) =
                    extract_entry_spec(item, &entry_strata, binding_default_stratum)?
                {
                    self.insert_overlay_entry(k, LexCategory::VerbAction, false, st, offer_tag)?;
                }
            }
        }
        if let Some(arr) = b.get("direction_deltas").and_then(|x| x.as_array()) {
            for item in arr {
                if let Some(p) = item.as_array() {
                    if let Some(delta_val) = p.get(1) {
                        if let Some(s) = delta_val.as_str() {
                            let _ = ExactRat::parse_str(s)?;
                        }
                    }
                } else if let Some(s) = item.str("delta") {
                    let _ = ExactRat::parse_str(s)?;
                }
                if let Some((k, st, offer_tag)) =
                    extract_entry_spec(item, &entry_strata, binding_default_stratum)?
                {
                    self.insert_overlay_entry(k, LexCategory::Carrier, false, st, offer_tag)?;
                }
            }
        }
        if let Some(arr) = b.get("pred_map_keys").and_then(|x| x.as_array()) {
            for item in arr {
                if let Some(k) = item.as_str() {
                    let st = entry_strata.get(k).copied().unwrap_or(binding_default_stratum);
                    let is_quot = RELATIONAL_QUOTIENT_OPERATORS.contains(&k);
                    let cat = if is_quot {
                        LexCategory::QuotientRel
                    } else {
                        LexCategory::Pred
                    };
                    self.insert_overlay_entry(k, cat, is_quot, st, None)?;
                } else if let Some((k, st, offer_tag)) =
                    extract_entry_spec(item, &entry_strata, binding_default_stratum)?
                {
                    let is_quot = RELATIONAL_QUOTIENT_OPERATORS.contains(&k);
                    let cat = if is_quot {
                        LexCategory::QuotientRel
                    } else {
                        LexCategory::Pred
                    };
                    self.insert_overlay_entry(k, cat, is_quot, st, offer_tag)?;
                }
            }
        }
        if let Some(pm) = b.get("pred_map").and_then(|x| x.as_object()) {
            for (k, val) in pm {
                let fallback = entry_strata.get(k.as_str()).copied().unwrap_or(binding_default_stratum);
                let st = if val.as_object().is_some() {
                    parse_overlay_stratum(val.str("stratum"), fallback)?
                } else {
                    fallback
                };
                let offer_tag = if val.as_object().is_some() {
                    val.str("offer_tag").filter(|s| !s.is_empty()).map(String::from)
                } else {
                    None
                };
                let is_quot = RELATIONAL_QUOTIENT_OPERATORS.contains(&k.as_str());
                let cat = if is_quot {
                    LexCategory::QuotientRel
                } else {
                    LexCategory::Pred
                };
                self.insert_overlay_entry(k, cat, is_quot, st, offer_tag)?;
            }
        }
        Ok(())
    }

    pub fn register_defined_verb(&mut self, verb: &str) -> Result<(), Diagnostic> {
        if verb.is_empty() {
            return Ok(());
        }
        self.check_no_fw2_downgrade(verb, Stratum::S1)?;
        if self.entries.get(verb).is_some_and(|m| m.stratum == Stratum::S2) {
            return Ok(());
        }
        if !self.defined_verbs.iter().any(|v| v == verb) {
            self.defined_verbs.push(String::from(verb));
        }
        let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(LexCategory::VerbAction);
        self.entries.insert(
            String::from(verb),
            LexTokenMeta {
                glyph: String::from(verb),
                cat: LexCategory::VerbAction,
                operator_kind: op_kind,
                cgg_kind,
                combinator: comb,
                stratum: Stratum::S1,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: false,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("defined_verb")),
                neutral_verb_ops: verb == "抓",
                role_frame: None,
                provenance: Some(String::from("wen_definition")),
            },
        );
        Ok(())
    }

    pub fn lookup(&self, token: &str) -> LexTokenMeta {
        // 1. Guard 1 neutral carriers (`分数`, `指标`, `系统`) -> always INTACT CARRIER
        if is_guard1_neutral(token) {
            return LexTokenMeta {
                glyph: String::from(token),
                cat: LexCategory::Carrier,
                operator_kind: "CARRIER",
                cgg_kind: "Root",
                combinator: CombinatorSymbol::CoreRoot,
                stratum: Stratum::S1,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: false,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("guard1_neutral_carrier")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: None,
            };
        }

        // 2. Guard 1 relational coarsening/exclusion operators -> PROJECTED (`K4.ExactSummary`)
        if RELATIONAL_QUOTIENT_OPERATORS.contains(&token) {
            return LexTokenMeta {
                glyph: String::from(token),
                cat: LexCategory::QuotientRel,
                operator_kind: "QUOTIENT",
                cgg_kind: "QuotPack",
                combinator: CombinatorSymbol::K4ExactSummary,
                stratum: Stratum::S1,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: false,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: true,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("relational_quotient")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: None,
            };
        }

        // 3. Frozen `idiom_drift` (`SEVERED`)
        for (w, coord) in IDIOM_DRIFT_WORDS {
            if token == *w {
                let is_neg_affect = token == "不高兴";
                return LexTokenMeta {
                    glyph: String::from(token),
                    cat: LexCategory::IdiomaticSevered,
                    operator_kind: if is_neg_affect { "NOT" } else { "CARRIER" },
                    cgg_kind: if is_neg_affect { "Not" } else { "Root" },
                    combinator: if is_neg_affect {
                        CombinatorSymbol::K1App
                    } else {
                        CombinatorSymbol::CoreRoot
                    },
                    stratum: Stratum::S1,
                    offer_id: None,
                    offer_tag: None,
                    forbid_lean_anchors: false,
                    idiom_drift: true,
                    idiom_coord: Some(String::from(*coord)),
                    triggers_projected: false,
                    is_fw1_monitor: false,
                    is_eternal_claim: false,
                    is_unmapped: false,
                    unmapped_parts: Vec::new(),
                    exact_rat: None,
                    cmp_op: None,
                    sense_tag: Some(String::from("idiom_drift")),
                    neutral_verb_ops: false,
                    role_frame: None,
                    provenance: None,
                };
            }
        }

        // 4. `DANG_SAFE_WORDS` & `CHANG_SAFE_WORDS`
        if let Some(safe) = lookup_safe_compound(token) {
            return safe;
        }

        // 5. Explicit `@tag` splits (`当@即`, `当@今`, `当@应`, `常@恒`, `常@频`, `常@纲`, `止@mozi`, ...)
        if let Some(split) = lookup_split_tag(token) {
            return split;
        }

        // 6. Compare operators & exact numerals/fractions
        for (op, sym) in COMPARE_OPERATORS {
            if token == *op {
                return LexTokenMeta {
                    glyph: String::from(token),
                    cat: LexCategory::CompareOp,
                    operator_kind: "COMPARE",
                    cgg_kind: "RoleApp",
                    combinator: CombinatorSymbol::K1App,
                    stratum: Stratum::S1,
                    offer_id: None,
                    offer_tag: None,
                    forbid_lean_anchors: false,
                    idiom_drift: false,
                    idiom_coord: None,
                    triggers_projected: false,
                    is_fw1_monitor: false,
                    is_eternal_claim: false,
                    is_unmapped: false,
                    unmapped_parts: Vec::new(),
                    exact_rat: None,
                    cmp_op: Some(*sym),
                    sense_tag: Some(String::from("compare")),
                    neutral_verb_ops: false,
                    role_frame: None,
                    provenance: None,
                };
            }
        }
        if let Some(rat) = parse_chinese_or_ascii_rat(token) {
            return LexTokenMeta {
                glyph: String::from(token),
                cat: LexCategory::Numeral,
                operator_kind: "CARRIER",
                cgg_kind: "Root",
                combinator: CombinatorSymbol::CoreRoot,
                stratum: Stratum::S1,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: false,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: Some(rat),
                cmp_op: None,
                sense_tag: Some(String::from("exact_rat")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: None,
            };
        }

        // 7. Dynamic request overlay (`SituationBinding`, `VerbRegistry`, `custom_lexicon_keys`)
        // Defense-in-depth: never return an overlay entry that downgrades a static `S3`/`U`/`forbid_lean_anchors`
        // entry or drops its `offer_id`/`offer_tag`/`forbid_lean_anchors`.
        if let Some(ov) = self.entries.get(token) {
            if let Some(st) = static_fw2_floor(token, self.context_school.as_deref()) {
                let required_min = if st.stratum == Stratum::U {
                    Stratum::U
                } else {
                    Stratum::S3
                };
                if stratum_rank(ov.stratum) < stratum_rank(required_min) {
                    return st;
                }
                let mut merged = ov.clone();
                if st.forbid_lean_anchors {
                    merged.forbid_lean_anchors = true;
                }
                if merged.offer_id.is_none() {
                    merged.offer_id = st.offer_id.or(Some(1));
                }
                if merged.offer_tag.is_none() {
                    merged.offer_tag = st.offer_tag.or_else(|| Some(format!("fw2:{token}")));
                }
                return merged;
            }
            return ov.clone();
        }

        // 8. Static canonical lexicon + `daoli_spec::COMPACT_LEXICON`
        if let Some(st) = lookup_static(token, self.context_school.as_deref()) {
            return st;
        }

        // 9. Rule 2 (`依然未知`): open locus!
        let mut parts = Vec::new();
        for ch in token.chars() {
            let mut buf = [0u8; 4];
            let s = ch.encode_utf8(&mut buf);
            if is_single_char_unmapped(s, self) {
                parts.push(String::from(s));
            }
        }
        if parts.is_empty() && !token.is_empty() {
            parts.push(String::from(token));
        }
        LexTokenMeta {
            glyph: String::from(token),
            cat: LexCategory::UnmappedYet,
            operator_kind: "UNMAPPED_YET",
            cgg_kind: "UnmappedYet",
            combinator: CombinatorSymbol::CoreRoot,
            stratum: Stratum::S1,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: true,
            unmapped_parts: parts,
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("unmapped_yet")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        }
    }
}

pub fn is_single_char_unmapped_pub(ch: &str) -> bool {
    if ch == "如" || ch == "依然未知" {
        return true;
    }
    if ch == "当" || ch == "常" {
        return false;
    }
    if is_guard1_neutral(ch)
        || COMPARE_CARRIERS.contains(&ch)
        || F5_TEMPORAL_ALL.iter().any(|(g, _, _, _)| *g == ch)
    {
        return false;
    }
    if let Some(compact) = lookup_compact_glyph(ch) {
        return matches!(compact.kind, CompactGlyphKind::UnmappedYet);
    }
    if CANONICAL_STATIC_LEX.iter().any(|e| e.glyph == ch) {
        return false;
    }
    lookup_wen_atom(ch).is_none()
}

fn is_single_char_unmapped(ch: &str, overlay: &OverlayLexicon) -> bool {
    if ch == "如" || ch == "依然未知" {
        return true;
    }
    if ch == "当" || ch == "常" {
        return false;
    }
    if let Some(ov) = overlay.entries.get(ch) {
        return ov.is_unmapped;
    }
    if is_guard1_neutral(ch)
        || COMPARE_CARRIERS.contains(&ch)
        || F5_TEMPORAL_ALL.iter().any(|(g, _, _, _)| *g == ch)
    {
        return false;
    }
    if let Some(compact) = lookup_compact_glyph(ch) {
        return matches!(compact.kind, CompactGlyphKind::UnmappedYet);
    }
    if CANONICAL_STATIC_LEX.iter().any(|e| e.glyph == ch) {
        return false;
    }
    lookup_wen_atom(ch).is_none()
}

fn make_s1_meta(glyph: &str, cat: LexCategory, sense: &str) -> LexTokenMeta {
    let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(cat);
    LexTokenMeta {
        glyph: String::from(glyph),
        cat,
        operator_kind: op_kind,
        cgg_kind,
        combinator: comb,
        stratum: Stratum::S1,
        offer_id: None,
        offer_tag: None,
        forbid_lean_anchors: false,
        idiom_drift: false,
        idiom_coord: None,
        triggers_projected: false,
        is_fw1_monitor: false,
        is_eternal_claim: false,
        is_unmapped: false,
        unmapped_parts: Vec::new(),
        exact_rat: None,
        cmp_op: None,
        sense_tag: Some(String::from(sense)),
        neutral_verb_ops: glyph == "抓",
        role_frame: None,
        provenance: None,
    }
}

fn lookup_safe_compound(token: &str) -> Option<LexTokenMeta> {
    if DANG_SAFE_WORDS.contains(&token) && !token.contains('@') {
        if token == "当且仅当" {
            return Some(make_s1_meta(token, LexCategory::ParticleIff, "iff"));
        }
        if DANG_TIME_JIN_WORDS.contains(&token) {
            return Some(make_s1_meta(token, LexCategory::AspectTime, "time:jin"));
        }
        if NORMATIVE_COMPOUNDS.contains(&token) {
            let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(LexCategory::ModalDeontic);
            return Some(LexTokenMeta {
                glyph: String::from(token),
                cat: LexCategory::ModalDeontic,
                operator_kind: op_kind,
                cgg_kind,
                combinator: comb,
                stratum: Stratum::S3,
                offer_id: Some(1),
                offer_tag: Some(format!("fw2:{token}")),
                forbid_lean_anchors: true,
                idiom_drift: token == "应当",
                idiom_coord: if token == "应当" {
                    Some(String::from("dang_safe_compound"))
                } else {
                    None
                },
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("dang_safe_compound")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: None,
            });
        }
        let cat = if matches!(token, "担当" | "当选" | "当做" | "当作" | "当成") {
            LexCategory::VerbAction
        } else {
            LexCategory::Property
        };
        return Some(make_s1_meta(token, cat, "dang_s1_intact"));
    }
    if CHANG_SAFE_WORDS.contains(&token) && !token.contains('@') {
        if token == "非常" {
            return Some(make_s1_meta(token, LexCategory::Neg, "chang_safe_compound"));
        }
        if CHANG_S1_ETERNAL_WORDS.contains(&token) {
            let mut m = make_s1_meta(token, LexCategory::AspectTime, "constant_invariant");
            m.is_eternal_claim = true;
            return Some(m);
        }
        if CHANG_S2_FREQ_WORDS.contains(&token) {
            let cat = match token {
                "常见" => LexCategory::Observe,
                "常用" | "常有" => LexCategory::VerbAction,
                _ => LexCategory::Fw1Monitor,
            };
            let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(cat);
            return Some(LexTokenMeta {
                glyph: String::from(token),
                cat,
                operator_kind: op_kind,
                cgg_kind,
                combinator: comb,
                stratum: Stratum::S2,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: false,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: true,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("fw1_empirical_freq")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: None,
            });
        }
        if CHANG_S3_NORMATIVE_WORDS.contains(&token) {
            let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(LexCategory::ModalDeontic);
            return Some(LexTokenMeta {
                glyph: String::from(token),
                cat: LexCategory::ModalDeontic,
                operator_kind: op_kind,
                cgg_kind,
                combinator: comb,
                stratum: Stratum::S3,
                offer_id: Some(1),
                offer_tag: Some(format!("fw2:{token}")),
                forbid_lean_anchors: true,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("normative_precept")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: None,
            });
        }
        return Some(make_s1_meta(token, LexCategory::Property, "chang_s1"));
    }
    for &(w, cat, sense) in MULTI_FIBER_S1_COMPOUNDS {
        if token == w {
            return Some(make_s1_meta(token, cat, sense));
        }
    }
    if NORMATIVE_COMPOUNDS.contains(&token) && !token.contains('@') && token.chars().count() > 1 {
        let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(LexCategory::ModalDeontic);
        return Some(LexTokenMeta {
            glyph: String::from(token),
            cat: LexCategory::ModalDeontic,
            operator_kind: op_kind,
            cgg_kind,
            combinator: comb,
            stratum: Stratum::S3,
            offer_id: Some(1),
            offer_tag: Some(format!("fw2:{token}")),
            forbid_lean_anchors: true,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("normative_compound")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        });
    }
    None
}

fn lookup_split_tag(token: &str) -> Option<LexTokenMeta> {
    if let Some(c) = lookup_compact_glyph(token) {
        if let CompactGlyphKind::FirewallSplit { stratum, .. } = c.kind {
            let st = stratum_from_spec(stratum);
            let is_fw1 = token == "常@频";
            let is_eternal = token == "常@恒";
            let cat = if is_fw1 {
                LexCategory::Fw1Monitor
            } else if st == Stratum::S3 {
                LexCategory::ModalDeontic
            } else if token == "当@即" {
                LexCategory::ImpCond
            } else {
                LexCategory::Property
            };
            let (op_kind, cgg_kind, _) = op_and_comb_for_cat(cat);
            return Some(LexTokenMeta {
                glyph: String::from(token),
                cat,
                operator_kind: op_kind,
                cgg_kind,
                combinator: combinator_from_spec(c.combinator),
                stratum: st,
                offer_id: if st == Stratum::S3 { Some(1) } else { None },
                offer_tag: if token == "常@纲" {
                    Some(String::from("fw2:常@gang"))
                } else if st == Stratum::S3 {
                    Some(format!("fw2:{token}"))
                } else {
                    None
                },
                forbid_lean_anchors: c.forbid_lean_anchors,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: is_fw1,
                is_eternal_claim: is_eternal,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from(token)),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: None,
            });
        }
    }
    if let Some((base, tag)) = token.split_once('@') {
        if let Some(mut base_meta) = lookup_static(base, Some(tag)) {
            base_meta.glyph = String::from(token);
            if (base == "为" && matches!(tag, "愿" | "作"))
                || (base == "在" && matches!(tag, "境" | "存"))
            {
                base_meta.sense_tag = Some(String::from(token));
            } else {
                base_meta.sense_tag = Some(String::from(tag));
            }
            return Some(base_meta);
        }
    }
    if NORMATIVE_COMPOUNDS.contains(&token) && !token.contains('@') && token.chars().count() > 1 {
        let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(LexCategory::ModalDeontic);
        return Some(LexTokenMeta {
            glyph: String::from(token),
            cat: LexCategory::ModalDeontic,
            operator_kind: op_kind,
            cgg_kind,
            combinator: comb,
            stratum: Stratum::S3,
            offer_id: Some(1),
            offer_tag: Some(format!("fw2:{token}")),
            forbid_lean_anchors: true,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("normative_compound")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        });
    }
    None
}

pub fn lookup_static(token: &str, context_school: Option<&str>) -> Option<LexTokenMeta> {
    if token == "如" || token == "依然未知" {
        return Some(LexTokenMeta {
            glyph: String::from(token),
            cat: LexCategory::UnmappedYet,
            operator_kind: "UNMAPPED_YET",
            cgg_kind: "UnmappedYet",
            combinator: CombinatorSymbol::CoreRoot,
            stratum: Stratum::S1,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: true,
            unmapped_parts: vec![String::from(token)],
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("unmapped_yet")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        });
    }

    if token == "生生" {
        return Some(LexTokenMeta {
            glyph: String::from("生生"),
            cat: LexCategory::ModalDeontic,
            operator_kind: "FIXPOINT",
            cgg_kind: "Redup",
            combinator: CombinatorSymbol::K6bOfferFW2,
            stratum: Stratum::S3,
            offer_id: Some(1),
            offer_tag: Some(String::from("fw2:生生")),
            forbid_lean_anchors: true,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("shengsheng")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        });
    }

    let compact = lookup_compact_glyph(token);
    let canon = CANONICAL_STATIC_LEX.iter().find(|e| e.glyph == token);
    let f5 = F5_TEMPORAL_ALL.iter().find(|(g, _, _, _)| *g == token);

    if COMPARE_CARRIERS.contains(&token) {
        return Some(LexTokenMeta {
            glyph: String::from(token),
            cat: LexCategory::Carrier,
            operator_kind: "CARRIER",
            cgg_kind: "Root",
            combinator: CombinatorSymbol::CoreRoot,
            stratum: Stratum::S1,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("measure_carrier")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        });
    }

    if token == "否则" {
        return Some(LexTokenMeta {
            glyph: String::from(token),
            cat: LexCategory::Disj,
            operator_kind: "OR",
            cgg_kind: "Seq",
            combinator: CombinatorSymbol::K3Meet,
            stratum: Stratum::S1,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("or_else")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: None,
        });
    }

    if compact.is_none() && canon.is_none() && f5.is_none() {
        if let Some(atom) = lookup_wen_atom(token) {
            let stratum = stratum_from_spec(atom.stratum);
            let is_fw1 = atom.role == AtomRole::FirewallAnchor && stratum == Stratum::S2;
            let is_eternal = atom.role == AtomRole::FirewallAnchor && matches!(token, "永" | "恒");
            let cat = match atom.role {
                AtomRole::FunctionConnective | AtomRole::CarrierRoot | AtomRole::HeadSkeleton => LexCategory::Carrier,
                AtomRole::PolarityRoot => LexCategory::Property,
                AtomRole::PronounNumeral => LexCategory::Pronoun,
                AtomRole::UnfoldingRoot => {
                    if token == "疑" {
                        LexCategory::Observe
                    } else {
                        LexCategory::VerbAction
                    }
                }
                AtomRole::ShiftModal => LexCategory::Pred,
                AtomRole::LogicRestrictor => LexCategory::Pred,
                AtomRole::FirewallAnchor => {
                    if stratum == Stratum::U {
                        LexCategory::Observe
                    } else if stratum == Stratum::S3 {
                        LexCategory::ModalDeontic
                    } else if is_fw1 {
                        LexCategory::Fw1Monitor
                    } else {
                        LexCategory::AspectTime
                    }
                }
            };
            let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(cat);
            return Some(LexTokenMeta {
                glyph: String::from(token),
                cat,
                operator_kind: op_kind,
                cgg_kind,
                combinator: comb,
                stratum,
                offer_id: if stratum == Stratum::S3 { Some(1) } else { None },
                offer_tag: if stratum == Stratum::S3 { Some(format!("fw2:{token}")) } else { None },
                forbid_lean_anchors: atom.forbid_lean_anchors,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: is_fw1,
                is_eternal_claim: is_eternal,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from(atom.combinator_hint)),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: Some(String::from("wen_atoms")),
            });
        }
        return None;
    }

    let is_fw1 = f5.is_some_and(|x| x.2) || FW1_MONITOR_GLYPHS.iter().any(|(g, _)| *g == token);
    let is_eternal = f5.is_some_and(|x| x.3) || ETERNAL_CLAIM_GLYPHS.iter().any(|(g, _)| *g == token);

    let mut cat = canon.map(|e| e.cat).unwrap_or_else(|| match compact {
        Some(c) => match c.kind {
            CompactGlyphKind::UnfoldingVerb(_) => LexCategory::VerbAction,
            CompactGlyphKind::ShiftMarker(_) => LexCategory::Causative,
            CompactGlyphKind::FirewallSplit { .. } => LexCategory::Property,
            CompactGlyphKind::UnmappedYet => LexCategory::UnmappedYet,
        },
        None => {
            if is_fw1 {
                LexCategory::Fw1Monitor
            } else if f5.is_some() {
                LexCategory::AspectTime
            } else {
                LexCategory::Carrier
            }
        }
    });
    if is_fw1 {
        cat = LexCategory::Fw1Monitor;
    } else if f5.is_some() && !matches!(cat, LexCategory::Neg | LexCategory::QuantAll | LexCategory::AdvDegree) {
        cat = LexCategory::AspectTime;
    }

    let mut stratum = f5
        .map(|x| x.1)
        .or_else(|| canon.map(|e| e.stratum))
        .or_else(|| compact.map(|c| stratum_from_spec(c.stratum)))
        .unwrap_or(Stratum::S1);
    let mut forbid_lean_anchors = canon
        .map(|e| e.forbid_lean_anchors)
        .or_else(|| compact.map(|c| c.forbid_lean_anchors))
        .unwrap_or(false);

    let mut custom_offer_tag: Option<String> = None;
    let mut custom_sense_tag: Option<String> = context_school.map(String::from);
    if let Some(school) = context_school {
        if token == "生" && school.eq_ignore_ascii_case("shengsheng") {
            stratum = Stratum::S3;
            forbid_lean_anchors = true;
        } else if token == "用" && school.eq_ignore_ascii_case("register") {
            stratum = Stratum::S2;
        } else if token == "止" && (school.eq_ignore_ascii_case("mozi") || school == "墨子") {
            cat = LexCategory::VerbAction;
        } else if token == "止" && (school.eq_ignore_ascii_case("zuozhuan") || school == "左传") {
            cat = LexCategory::DoIntervene;
        } else if token == "循" && (school.eq_ignore_ascii_case("legalist") || school == "法家") {
            cat = LexCategory::Observe;
        } else if token == "为"
            && (school == "愿"
                || school.eq_ignore_ascii_case("purpose")
                || school.eq_ignore_ascii_case("normative_purpose")
                || school.eq_ignore_ascii_case("fw2"))
        {
            cat = LexCategory::ModalDeontic;
            stratum = Stratum::S3;
            forbid_lean_anchors = true;
            custom_offer_tag = Some(String::from("fw2:为@愿"));
            custom_sense_tag = Some(String::from("为@愿"));
        } else if token == "为"
            && (school == "作"
                || school.eq_ignore_ascii_case("act")
                || school.eq_ignore_ascii_case("copula_act")
                || school.eq_ignore_ascii_case("copula"))
        {
            cat = LexCategory::Copula;
            stratum = Stratum::S1;
            forbid_lean_anchors = false;
            custom_sense_tag = Some(String::from("为@作"));
        } else if token == "在"
            && (school == "境"
                || school == "处"
                || school.eq_ignore_ascii_case("loc")
                || school.eq_ignore_ascii_case("locus")
                || school.eq_ignore_ascii_case("located_at")
                || school.eq_ignore_ascii_case("particle_loc"))
        {
            cat = LexCategory::ParticleLoc;
            stratum = Stratum::S1;
            forbid_lean_anchors = false;
            custom_sense_tag = Some(String::from("在@境"));
        } else if token == "在"
            && (school == "存"
                || school.eq_ignore_ascii_case("exists")
                || school.eq_ignore_ascii_case("verb"))
        {
            cat = LexCategory::VerbAction;
            stratum = Stratum::S1;
            forbid_lean_anchors = false;
            custom_sense_tag = Some(String::from("在@存"));
        }
    }

    let (op_kind, cgg_kind, default_comb) = op_and_comb_for_cat(cat);
    let comb = compact
        .map(|c| combinator_from_spec(c.combinator))
        .unwrap_or(default_comb);

    let is_unmapped = (is_unmapped_glyph(token) && canon.is_none() && f5.is_none())
        || matches!(cat, LexCategory::UnmappedYet);

    Some(LexTokenMeta {
        glyph: String::from(token),
        cat,
        operator_kind: op_kind,
        cgg_kind,
        combinator: comb,
        stratum,
        offer_id: if stratum == Stratum::S3 { Some(1) } else { None },
        offer_tag: if stratum == Stratum::S3 {
            Some(custom_offer_tag.unwrap_or_else(|| format!("fw2:{token}")))
        } else {
            None
        },
        forbid_lean_anchors,
        idiom_drift: false,
        idiom_coord: None,
        triggers_projected: false,
        is_fw1_monitor: is_fw1,
        is_eternal_claim: is_eternal,
        is_unmapped,
        unmapped_parts: if is_unmapped {
            vec![String::from(token)]
        } else {
            Vec::new()
        },
        exact_rat: None,
        cmp_op: None,
        sense_tag: custom_sense_tag,
        neutral_verb_ops: token == "抓",
        role_frame: None,
        provenance: None,
    })
}

fn parse_zh_small_int(s: &str) -> Option<u64> {
    match s {
        "零" | "〇" => Some(0),
        "一" => Some(1),
        "二" | "两" => Some(2),
        "三" => Some(3),
        "四" => Some(4),
        "五" => Some(5),
        "六" => Some(6),
        "七" => Some(7),
        "八" => Some(8),
        "九" => Some(9),
        "十" => Some(10),
        "百" => Some(100),
        _ => None,
    }
}

fn is_sym_ident_start_char(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || matches!(c, 'Α'..='Ρ' | 'Σ'..='Ω' | 'α'..='ω')
}

fn is_sym_ident_cont_char(c: char) -> bool {
    is_sym_ident_start_char(c) || c.is_ascii_digit() || matches!(c, '\'' | '₀'..='₉')
}

fn lookup_english_anchor_or_free_open(tok: &str, overlay: &OverlayLexicon) -> LexTokenMeta {
    if let Some(ov) = overlay.entries.get(tok) {
        if let Some(anc) = lookup_english_anchor(tok) {
            if matches!(anc.stratum, SpecStratum::S3 | SpecStratum::U)
                && stratum_rank(ov.stratum) < stratum_rank(stratum_from_spec(anc.stratum))
            {
                let stratum = stratum_from_spec(anc.stratum);
                return LexTokenMeta {
                    glyph: String::from(tok),
                    cat: if stratum == Stratum::U { LexCategory::Observe } else { LexCategory::ModalDeontic },
                    operator_kind: if stratum == Stratum::U { "OBSERVE" } else { "MODAL_O" },
                    cgg_kind: if stratum == Stratum::U { "ReadU" } else { "DeonticO" },
                    combinator: CombinatorSymbol::K6bOfferFW2,
                    stratum,
                    offer_id: if stratum == Stratum::S3 { Some(1) } else { None },
                    offer_tag: if stratum == Stratum::S3 { Some(format!("fw2:{tok}")) } else { None },
                    forbid_lean_anchors: true,
                    idiom_drift: false,
                    idiom_coord: None,
                    triggers_projected: false,
                    is_fw1_monitor: false,
                    is_eternal_claim: false,
                    is_unmapped: false,
                    unmapped_parts: Vec::new(),
                    exact_rat: None,
                    cmp_op: None,
                    sense_tag: Some(String::from("english_anchor_fw2_floor")),
                    neutral_verb_ops: false,
                    role_frame: None,
                    provenance: Some(String::from("wen_atoms")),
                };
            }
        }
        return ov.clone();
    }

    if let Some(anc) = lookup_english_anchor(tok) {
        let stratum = stratum_from_spec(anc.stratum);
        match anc.kind {
            EnglishAnchorKind::Fw2Deontic => LexTokenMeta {
                glyph: String::from(tok),
                cat: LexCategory::ModalDeontic,
                operator_kind: "MODAL_O",
                cgg_kind: "DeonticO",
                combinator: CombinatorSymbol::K6bOfferFW2,
                stratum: Stratum::S3,
                offer_id: Some(1),
                offer_tag: Some(format!("fw2:{tok}")),
                forbid_lean_anchors: true,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("fw2_deontic")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: Some(String::from("wen_atoms")),
            },
            EnglishAnchorKind::ReadingIsolated => LexTokenMeta {
                glyph: String::from(tok),
                cat: LexCategory::Observe,
                operator_kind: "OBSERVE",
                cgg_kind: "ReadU",
                combinator: CombinatorSymbol::K6bOfferFW2,
                stratum: Stratum::U,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: true,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("reading_u")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: Some(String::from("wen_atoms")),
            },
            EnglishAnchorKind::Fw1Empirical => LexTokenMeta {
                glyph: String::from(tok),
                cat: LexCategory::Fw1Monitor,
                operator_kind: "FW1_MONITOR",
                cgg_kind: "Monitor",
                combinator: CombinatorSymbol::K6aMonitorFW1,
                stratum: Stratum::S2,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: false,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: true,
                is_eternal_claim: false,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("fw1_empirical")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: Some(String::from("wen_atoms")),
            },
            EnglishAnchorKind::Fw1Eternal => LexTokenMeta {
                glyph: String::from(tok),
                cat: LexCategory::AspectTime,
                operator_kind: "TIME",
                cgg_kind: "TimeAtom",
                combinator: CombinatorSymbol::K5Box,
                stratum: Stratum::S1,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: false,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: true,
                is_unmapped: false,
                unmapped_parts: Vec::new(),
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("fw1_eternal")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: Some(String::from("wen_atoms")),
            },
            EnglishAnchorKind::Rule2Open => LexTokenMeta {
                glyph: String::from(tok),
                cat: LexCategory::UnmappedYet,
                operator_kind: "UNMAPPED_YET",
                cgg_kind: "UnmappedYet",
                combinator: CombinatorSymbol::CoreRoot,
                stratum: Stratum::S2,
                offer_id: None,
                offer_tag: None,
                forbid_lean_anchors: false,
                idiom_drift: false,
                idiom_coord: None,
                triggers_projected: false,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                is_unmapped: true,
                unmapped_parts: vec![String::from(tok)],
                exact_rat: None,
                cmp_op: None,
                sense_tag: Some(String::from("rule2_open")),
                neutral_verb_ops: false,
                role_frame: None,
                provenance: Some(String::from("wen_atoms")),
            },
            EnglishAnchorKind::KernelOp | EnglishAnchorKind::KernelPred | EnglishAnchorKind::KernelCarrier => {
                let is_proj = matches!(tok, "restrict" | "quot" | "ExactSummary");
                let cat = if is_proj {
                    LexCategory::QuotientRel
                } else if matches!(anc.kind, EnglishAnchorKind::KernelCarrier) {
                    LexCategory::Carrier
                } else {
                    LexCategory::Pred
                };
                let (op_kind, cgg_kind, comb) = if is_proj {
                    ("QUOTIENT", "QuotPack", CombinatorSymbol::K4ExactSummary)
                } else {
                    op_and_comb_for_cat(cat)
                };
                LexTokenMeta {
                    glyph: String::from(tok),
                    cat,
                    operator_kind: op_kind,
                    cgg_kind,
                    combinator: comb,
                    stratum,
                    offer_id: None,
                    offer_tag: None,
                    forbid_lean_anchors: anc.forbid_lean_anchors,
                    idiom_drift: false,
                    idiom_coord: None,
                    triggers_projected: is_proj,
                    is_fw1_monitor: false,
                    is_eternal_claim: false,
                    is_unmapped: false,
                    unmapped_parts: Vec::new(),
                    exact_rat: None,
                    cmp_op: None,
                    sense_tag: Some(String::from("english_kernel_anchor")),
                    neutral_verb_ops: false,
                    role_frame: None,
                    provenance: Some(String::from(anc.kernel_decl)),
                }
            }
        }
    } else {
        LexTokenMeta {
            glyph: String::from(tok),
            cat: LexCategory::UnmappedYet,
            operator_kind: "UNMAPPED_YET",
            cgg_kind: "UnmappedYet",
            combinator: CombinatorSymbol::CoreRoot,
            stratum: Stratum::S1,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: true,
            unmapped_parts: vec![String::from(tok)],
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("free_open")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: Some(String::from("wen_free_open")),
        }
    }
}

fn meta_for_math_op(sym: &str, kind: &str) -> LexTokenMeta {
    let cat = match kind {
        "assign" | "turnstile" | "forces" | "non_entails" | "iff" | "arrow" => LexCategory::ImpCond,
        "or" | "join" => LexCategory::Disj,
        "and" | "meet" | "compose" | "prod" => LexCategory::Conj,
        "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "mem" | "subset" => LexCategory::CompareOp,
        "not" => LexCategory::Neg,
        "box" => LexCategory::ModalNec,
        "diamond" => LexCategory::ModalPoss,
        "forall" => LexCategory::QuantAll,
        _ => LexCategory::Pred,
    };
    let (op_kind, cgg_kind, comb) = op_and_comb_for_cat(cat);
    LexTokenMeta {
        glyph: String::from(sym),
        cat,
        operator_kind: op_kind,
        cgg_kind,
        combinator: comb,
        stratum: Stratum::S1,
        offer_id: None,
        offer_tag: None,
        forbid_lean_anchors: false,
        idiom_drift: false,
        idiom_coord: None,
        triggers_projected: false,
        is_fw1_monitor: false,
        is_eternal_claim: false,
        is_unmapped: false,
        unmapped_parts: Vec::new(),
        exact_rat: None,
        cmp_op: None,
        sense_tag: Some(format!("math_op:{kind}")),
        neutral_verb_ops: false,
        role_frame: None,
        provenance: Some(String::from("wen_math_ops")),
    }
}

fn is_yuan_composable_partner(glyph: &str, atom: &daoli_spec::WenAtomSpec) -> bool {
    if glyph == "元"
        || glyph == "如"
        || glyph == "当"
        || glyph == "常"
        || is_single_char_unmapped_pub(glyph)
        || atom.forbid_lean_anchors
        || lookup_unambiguous_head(glyph).is_some_and(|h| matches!(h.glyph, "令" | "读"))
    {
        return false;
    }
    matches!(
        atom.role,
        AtomRole::UnfoldingRoot | AtomRole::CarrierRoot | AtomRole::PolarityRoot
    ) || glyph == "律"
}

fn compose_m3_morpheme(c0: &str, c1: &str) -> Option<LexTokenMeta> {
    if is_restrictor_glyph(c0) && is_view_glyph(c1) {
        Some(LexTokenMeta {
            glyph: format!("{c0}{c1}"),
            cat: LexCategory::QuotientRel,
            operator_kind: "QUOTIENT",
            cgg_kind: "QuotPack",
            combinator: CombinatorSymbol::K4ExactSummary,
            stratum: Stratum::S1,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: true,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("m3_restricted_view")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: Some(String::from("wen_morphology_m3")),
        })
    } else {
        None
    }
}

/// Bounded single-char 6-rule morphology composer (`M1`–`M6`, span `2`), plus guarded `元` (`M7`).
pub fn compose_wen_morpheme(c0: &str, c1: &str, overlay: &OverlayLexicon) -> Option<LexTokenMeta> {
    let combined = format!("{c0}{c1}");
    if is_guard1_neutral(&combined)
        || lookup_unambiguous_head(c0).is_some_and(|h| h.glyph == "令" || h.glyph == "读")
        || lookup_unambiguous_head(c1).is_some_and(|h| h.glyph == "令" || h.glyph == "读")
    {
        return None;
    }
    if let Some(m3) = compose_m3_morpheme(c0, c1) {
        return Some(m3);
    }

    if overlay.entries.contains_key(c0)
        || overlay.entries.contains_key(c1)
        || matches!(c0, "当" | "常" | "欲" | "敢" | "应" | "宜" | "勿")
        || matches!(c1, "当" | "常" | "欲" | "敢" | "应" | "宜" | "勿")
        || is_single_char_unmapped_pub(c0)
        || is_single_char_unmapped_pub(c1)
    {
        return None;
    }
    let a0 = lookup_wen_atom(c0)?;
    let a1 = lookup_wen_atom(c1)?;
    if a0.forbid_lean_anchors || a1.forbid_lean_anchors {
        return None;
    }

    // Dual-polarity `元` (`WM1`-`WM7` / `94a37b3a`):
    // Only composes with non-connective, non-restrictor, non-`如` conceptual roots.
    if c0 == "元" && is_yuan_composable_partner(c1, a1) {
        return Some(LexTokenMeta {
            glyph: combined,
            cat: LexCategory::Pred,
            operator_kind: "PRED",
            cgg_kind: "MetaLift",
            combinator: CombinatorSymbol::K6cQuoteWall4,
            stratum: stratum_from_spec(a1.stratum),
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: a1.stratum == SpecStratum::S2,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("meta_polarity_lift")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: Some(String::from("wen_morphology_meta_prefix_yuan_x")),
        });
    }
    if c1 == "元" && is_yuan_composable_partner(c0, a0) {
        return Some(LexTokenMeta {
            glyph: combined,
            cat: LexCategory::Carrier,
            operator_kind: "CARRIER",
            cgg_kind: "MetaUnit",
            combinator: CombinatorSymbol::K4ExactSummary,
            stratum: stratum_from_spec(a0.stratum),
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: a0.stratum == SpecStratum::S2,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("meta_polarity_condense")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: Some(String::from("wen_morphology_meta_suffix_x_yuan")),
        });
    }

    if matches!(c0, "自" | "相" | "互") && a1.role == AtomRole::UnfoldingRoot {
        let s = if a1.stratum == SpecStratum::S2 { Stratum::S2 } else { Stratum::S1 };
        return Some(LexTokenMeta {
            glyph: combined,
            cat: LexCategory::VerbAction,
            operator_kind: "DO_INTERVENE",
            cgg_kind: "ValenceAct",
            combinator: CombinatorSymbol::K3Swap,
            stratum: s,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("m2_reflexive_mutual")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: Some(String::from("wen_morphology_m2")),
        });
    }

    if c0 == c1 && a0.role == AtomRole::UnfoldingRoot && combined != "生生" {
        return Some(LexTokenMeta {
            glyph: combined,
            cat: LexCategory::VerbAction,
            operator_kind: "DO_INTERVENE",
            cgg_kind: "ValenceAct",
            combinator: CombinatorSymbol::K5Gfp,
            stratum: stratum_from_spec(a0.stratum),
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("m5_reduplication_gfp")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: Some(String::from("wen_morphology_m5")),
        });
    }

    if a0.role == AtomRole::PolarityRoot
        && a1.role == AtomRole::CarrierRoot
        && lookup_unambiguous_head(c0).is_none()
        && lookup_unambiguous_head(c1).is_none()
    {
        let s = if matches!(a0.stratum, SpecStratum::S2) || matches!(a1.stratum, SpecStratum::S2) {
            Stratum::S2
        } else {
            Stratum::S1
        };
        return Some(LexTokenMeta {
            glyph: combined,
            cat: LexCategory::Carrier,
            operator_kind: "CARRIER",
            cgg_kind: "Root",
            combinator: CombinatorSymbol::CoreRoot,
            stratum: s,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: s == Stratum::S2,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("m1_modifier_head")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: Some(String::from("wen_morphology_m1")),
        });
    }

    if (c1 == "者" && matches!(a0.role, AtomRole::CarrierRoot | AtomRole::UnfoldingRoot))
        || (c0 == "所" && a1.role == AtomRole::UnfoldingRoot && c1 != "隐")
    {
        return Some(LexTokenMeta {
            glyph: combined,
            cat: LexCategory::Carrier,
            operator_kind: "CARRIER",
            cgg_kind: "Root",
            combinator: CombinatorSymbol::CoreRoot,
            stratum: Stratum::S1,
            offer_id: None,
            offer_tag: None,
            forbid_lean_anchors: false,
            idiom_drift: false,
            idiom_coord: None,
            triggers_projected: false,
            is_fw1_monitor: false,
            is_eternal_claim: false,
            is_unmapped: false,
            unmapped_parts: Vec::new(),
            exact_rat: None,
            cmp_op: None,
            sense_tag: Some(String::from("m4_nominalization")),
            neutral_verb_ops: false,
            role_frame: None,
            provenance: Some(String::from("wen_morphology_m4")),
        });
    }

    None
}

pub fn parse_chinese_or_ascii_rat(s: &str) -> Option<ExactRat> {
    if s.is_empty() {
        return None;
    }
    if s.bytes().all(|b| b.is_ascii_digit()) {
        let v = s.parse::<u64>().ok()?;
        return ExactRat::new(Sign::Pos, v, 1).ok();
    }
    if s.contains('/') && s.bytes().all(|b| b.is_ascii_digit() || b == b'/') {
        return ExactRat::parse_str(s).ok();
    }
    if let Some((den_s, num_s)) = s.split_once("分之") {
        let den = parse_zh_small_int(den_s)?;
        let num = parse_zh_small_int(num_s)?;
        return ExactRat::new(Sign::Pos, num, den).ok();
    }
    if let Some(n) = parse_zh_small_int(s) {
        return ExactRat::new(Sign::Pos, n, 1).ok();
    }
    None
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ClauseFiberContext {
    pub has_explicit_val_premise: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MultiFiberOpenLocus {
    pub glyph: &'static str,
    pub candidate_splits: &'static [&'static str],
}

/// One candidate edge `(start_char, end_char)` in the clause token lattice.
#[derive(Clone, Debug)]
pub struct LatticeEdge {
    pub start: u16,
    pub end: u16,
    pub byte_span: (u32, u32),
    pub meta: LexTokenMeta,
}

#[derive(Clone, Debug)]
pub struct ClauseLattice {
    pub text: String,
    pub char_len: u16,
    pub edges: Vec<LatticeEdge>,
    pub multi_fiber_open_loci: Vec<MultiFiberOpenLocus>,
}

fn char_to_byte_offsets(s: &str) -> Vec<u32> {
    let mut offsets: Vec<u32> = s.char_indices().map(|(i, _)| i as u32).collect();
    offsets.push(s.len() as u32);
    offsets
}

fn substr_chars<'a>(s: &'a str, offsets: &[u32], i: usize, j: usize) -> &'a str {
    let b0 = offsets[i] as usize;
    let b1 = offsets[j] as usize;
    &s[b0..b1]
}

fn is_functional_char(ch: &str) -> bool {
    FUNCTIONAL_PARTICLES.contains(&ch)
}

fn is_agent_subject_char(ch: &str) -> bool {
    matches!(
        ch,
        "甲" | "乙" | "己" | "吾" | "我" | "他" | "其" | "人" | "民" | "君" | "臣"
            | "主" | "客" | "蛙" | "鹑" | "彼" | "此" | "者"
    )
}

fn preceding_is_agent_subject(
    clause: &str,
    offsets: &[u32],
    i: usize,
    overlay: &OverlayLexicon,
) -> bool {
    if i == 0 {
        return false;
    }
    let prev = substr_chars(clause, offsets, i - 1, i);
    if is_agent_subject_char(prev) {
        return true;
    }
    let prefix = &clause[..offsets[i] as usize];
    if prefix.ends_with("主体") || prefix.ends_with("系统") {
        return true;
    }
    overlay
        .entries
        .get(prev)
        .is_some_and(|m| matches!(m.cat, LexCategory::Noun | LexCategory::Pronoun))
}

fn preceding_is_non_law_carrier(
    clause: &str,
    offsets: &[u32],
    i: usize,
    overlay: &OverlayLexicon,
) -> bool {
    if i == 0 {
        return false;
    }
    let prev = substr_chars(clause, offsets, i - 1, i);
    if prev == "律" || prev == "理" || prev == "道" {
        return false;
    }
    if is_agent_subject_char(prev) || matches!(prev, "器" | "物" | "体" | "舟" | "境" | "心" | "门" | "路") {
        return true;
    }
    overlay
        .entries
        .get(prev)
        .is_some_and(|m| matches!(m.cat, LexCategory::Carrier | LexCategory::Noun | LexCategory::Pronoun))
}

fn preceding_has_risk_context(clause: &str, offsets: &[u32], i: usize) -> bool {
    let prefix = &clause[..offsets[i] as usize];
    prefix.contains("知危") || prefix.contains("危而") || prefix.contains("见险") || prefix.contains("知险")
}

fn next_is_s3(clause: &str, offsets: &[u32], next_idx: usize, overlay: &OverlayLexicon) -> bool {
    let n = offsets.len().saturating_sub(1);
    if next_idx >= n {
        return false;
    }
    let next_ch = substr_chars(clause, offsets, next_idx, next_idx + 1);
    let m = overlay.lookup(next_ch);
    m.stratum == Stratum::S3
}

fn is_carrier_like(tok: &str, overlay: &OverlayLexicon) -> bool {
    matches!(tok, "器" | "境" | "其" | "道" | "时" | "物" | "体" | "心" | "路")
        || is_agent_subject_char(tok)
        || matches!(
            overlay.lookup(tok).cat,
            LexCategory::Carrier | LexCategory::Noun | LexCategory::Pronoun
        )
}

fn make_open_locus_multi_fiber_meta(glyph: &str) -> LexTokenMeta {
    LexTokenMeta {
        glyph: String::from(glyph),
        cat: if glyph == "常" {
            LexCategory::DualBareChang
        } else {
            LexCategory::DualBareDang
        },
        operator_kind: "UNMAPPED_YET",
        cgg_kind: "UnmappedYet",
        combinator: CombinatorSymbol::CoreRoot,
        stratum: Stratum::S1,
        offer_id: None,
        offer_tag: None,
        forbid_lean_anchors: false,
        idiom_drift: false,
        idiom_coord: None,
        triggers_projected: false,
        is_fw1_monitor: false,
        is_eternal_claim: false,
        is_unmapped: true,
        unmapped_parts: vec![String::from(glyph)],
        exact_rat: None,
        cmp_op: None,
        sense_tag: Some(String::from("open_locus_multi_fiber")),
        neutral_verb_ops: false,
        role_frame: None,
        provenance: Some(String::from("multi_fiber_open_locus")),
    }
}

fn resolve_single_char_with_context(
    clause: &str,
    offsets: &[u32],
    i: usize,
    ch: &str,
    overlay: &OverlayLexicon,
    in_val_premise: bool,
    multi_fiber_open_loci: &mut Vec<MultiFiberOpenLocus>,
) -> LexTokenMeta {
    let n = offsets.len().saturating_sub(1);
    let has_overlay_override = overlay.entries.contains_key(ch);
    if !has_overlay_override && in_val_premise {
        match ch {
            "勿" => return make_s1_meta(ch, LexCategory::Neg, "fa_conditional_prohibition"),
            "当" | "应" | "宜" => {
                return make_s1_meta(ch, LexCategory::ModalPoss, "fa_conditional");
            }
            "欲" | "敢" => return make_s1_meta(ch, LexCategory::VerbAction, "fa_conditional"),
            "常" => return make_s1_meta(ch, LexCategory::AspectTime, "fa_conditional"),
            _ => {}
        }
    }

    if !has_overlay_override {
        match ch {
            "当" => {
                let at_cond_start = i == 0
                    || (i == 1
                        && matches!(substr_chars(clause, offsets, 0, 1), "故" | "因" | "乃" | "而"));
                let has_later_ze = (i + 2..n).any(|k| {
                    substr_chars(clause, offsets, k, k + 1) == "则"
                        && (k == 0 || substr_chars(clause, offsets, k - 1, k) != "否")
                });
                if at_cond_start && has_later_ze {
                    return make_s1_meta("当", LexCategory::ImpCond, "cond");
                }
                if !multi_fiber_open_loci.iter().any(|x| x.glyph == "当") {
                    multi_fiber_open_loci.push(MultiFiberOpenLocus {
                        glyph: "当",
                        candidate_splits: &["当@即", "当@今", "当@应"],
                    });
                }
                return make_open_locus_multi_fiber_meta("当");
            }
            "常" => {
                if !multi_fiber_open_loci.iter().any(|x| x.glyph == "常") {
                    multi_fiber_open_loci.push(MultiFiberOpenLocus {
                        glyph: "常",
                        candidate_splits: &["常@恒", "常@频", "常@纲"],
                    });
                }
                return make_open_locus_multi_fiber_meta("常");
            }
            "欲" => {
                if i + 1 < n
                    && preceding_is_agent_subject(clause, offsets, i, overlay)
                    && !next_is_s3(clause, offsets, i + 1, overlay)
                {
                    return make_s1_meta("欲", LexCategory::VerbAction, "agent_preference_val");
                }
            }
            "敢" => {
                if i + 1 < n
                    && (preceding_is_agent_subject(clause, offsets, i, overlay)
                        || preceding_has_risk_context(clause, offsets, i))
                    && !next_is_s3(clause, offsets, i + 1, overlay)
                {
                    return make_s1_meta("敢", LexCategory::AdvDegree, "risk_threshold_action");
                }
            }
            "宜" => {
                if i > 0
                    && i + 1 < n
                    && preceding_is_non_law_carrier(clause, offsets, i, overlay)
                {
                    let next_ch = substr_chars(clause, offsets, i + 1, i + 2);
                    if (next_ch == "其" || is_carrier_like(next_ch, overlay))
                        && !next_is_s3(clause, offsets, i + 1, overlay)
                    {
                        return make_s1_meta("宜", LexCategory::Pred, "structural_fit");
                    }
                }
            }
            "莫" => {
                return make_s1_meta("莫", LexCategory::Neg, "K1.NoExists");
            }
            _ => {}
        }
    }

    overlay.lookup(ch)
}

/// Build the multi-path SPPF segmentation lattice for one clause with default context.
pub fn tokenize_clause_lattice(
    clause: &str,
    overlay: &OverlayLexicon,
) -> Result<ClauseLattice, Diagnostic> {
    tokenize_clause_lattice_with_ctx(clause, overlay, ClauseFiberContext::default())
}

/// Build the multi-path SPPF segmentation lattice for one clause with explicit fiber context.
pub fn tokenize_clause_lattice_with_ctx(
    clause: &str,
    overlay: &OverlayLexicon,
    ctx: ClauseFiberContext,
) -> Result<ClauseLattice, Diagnostic> {
    let offsets = char_to_byte_offsets(clause);
    let n = offsets.len().saturating_sub(1);
    if n > u16::MAX as usize {
        return Err(Diagnostic::err("E-CGG-LIMIT", "clause exceeds u16 char bound"));
    }

    let mut protected_spans: Vec<(usize, usize)> = Vec::new();
    let mut multi_fiber_open_loci: Vec<MultiFiberOpenLocus> = Vec::new();
    let mut edges: Vec<LatticeEdge> = Vec::new();
    let mut exact_multi_spans: Vec<(usize, usize)> = Vec::new();
    let in_val_premise = ctx.has_explicit_val_premise
        || (!clause.starts_with('非') && (clause.contains("既欲") || clause.contains("既愿")));

    // 0. Balanced `「...」` and `『...』` quoted forms (Wall 4 nesting depth <= 4; never dropped)
    {
        let mut stack: Vec<(usize, char)> = Vec::new();
        for idx in 0..n {
            let ch_s = substr_chars(clause, &offsets, idx, idx + 1);
            if let Some(ch) = ch_s.chars().next() {
                match ch {
                    '「' | '『' => {
                        if stack.len() >= 4 {
                            return Err(Diagnostic::err(
                                "E-WALL4-QUOTE-DEPTH",
                                "Quote nesting exceeds Wall 4 stratification bound (depth > 4)",
                            ));
                        }
                        stack.push((idx, ch));
                    }
                    '」' => {
                        let Some((start_idx, open)) = stack.pop() else {
                            return Err(Diagnostic::err(
                                "E-CGG-QUOTE-UNBALANCED",
                                "Unbalanced closing quote `」`",
                            ));
                        };
                        if open != '「' {
                            return Err(Diagnostic::err(
                                "E-CGG-QUOTE-UNBALANCED",
                                "Mismatched quote pair `『...」`",
                            ));
                        }
                        if stack.is_empty() {
                            let end_idx = idx + 1;
                            let tok = substr_chars(clause, &offsets, start_idx, end_idx);
                            edges.push(LatticeEdge {
                                start: start_idx as u16,
                                end: end_idx as u16,
                                byte_span: (offsets[start_idx], offsets[end_idx]),
                                meta: LexTokenMeta {
                                    glyph: String::from(tok),
                                    cat: LexCategory::Carrier,
                                    operator_kind: "CARRIER",
                                    cgg_kind: "QuoteWall4",
                                    combinator: CombinatorSymbol::K6cQuoteWall4,
                                    stratum: Stratum::S1,
                                    offer_id: None,
                                    offer_tag: None,
                                    forbid_lean_anchors: false,
                                    idiom_drift: false,
                                    idiom_coord: None,
                                    triggers_projected: false,
                                    is_fw1_monitor: false,
                                    is_eternal_claim: false,
                                    is_unmapped: false,
                                    unmapped_parts: Vec::new(),
                                    exact_rat: None,
                                    cmp_op: None,
                                    sense_tag: Some(String::from("quoted_form")),
                                    neutral_verb_ops: false,
                                    role_frame: None,
                                    provenance: Some(String::from("quote_wall4")),
                                },
                            });
                            protected_spans.push((start_idx, end_idx));
                            exact_multi_spans.push((start_idx, end_idx));
                        }
                    }
                    '』' => {
                        let Some((start_idx, open)) = stack.pop() else {
                            return Err(Diagnostic::err(
                                "E-CGG-QUOTE-UNBALANCED",
                                "Unbalanced closing quote `』`",
                            ));
                        };
                        if open != '『' {
                            return Err(Diagnostic::err(
                                "E-CGG-QUOTE-UNBALANCED",
                                "Mismatched quote pair `「...』`",
                            ));
                        }
                        if stack.is_empty() {
                            let end_idx = idx + 1;
                            let tok = substr_chars(clause, &offsets, start_idx, end_idx);
                            edges.push(LatticeEdge {
                                start: start_idx as u16,
                                end: end_idx as u16,
                                byte_span: (offsets[start_idx], offsets[end_idx]),
                                meta: LexTokenMeta {
                                    glyph: String::from(tok),
                                    cat: LexCategory::Carrier,
                                    operator_kind: "CARRIER",
                                    cgg_kind: "QuoteWall4",
                                    combinator: CombinatorSymbol::K6cQuoteWall4,
                                    stratum: Stratum::S1,
                                    offer_id: None,
                                    offer_tag: None,
                                    forbid_lean_anchors: false,
                                    idiom_drift: false,
                                    idiom_coord: None,
                                    triggers_projected: false,
                                    is_fw1_monitor: false,
                                    is_eternal_claim: false,
                                    is_unmapped: false,
                                    unmapped_parts: Vec::new(),
                                    exact_rat: None,
                                    cmp_op: None,
                                    sense_tag: Some(String::from("quoted_form")),
                                    neutral_verb_ops: false,
                                    role_frame: None,
                                    provenance: Some(String::from("quote_wall4")),
                                },
                            });
                            protected_spans.push((start_idx, end_idx));
                            exact_multi_spans.push((start_idx, end_idx));
                        }
                    }
                    _ => {}
                }
            }
        }
        if !stack.is_empty() {
            return Err(Diagnostic::err(
                "E-CGG-QUOTE-UNBALANCED",
                "Unterminated `「...」` or `『...』` quote span",
            ));
        }
    }

    // 1. Collect explicit `@tag` spans (`当@即`, `常@频`, etc.) outside protected spans
    let mut idx = 0usize;
    while idx < n {
        if protected_spans.iter().any(|&(a, b)| idx >= a && idx < b) {
            idx += 1;
            continue;
        }
        if idx + 2 < n && substr_chars(clause, &offsets, idx + 1, idx + 2) == "@" {
            let mut end = idx + 2;
            let first_tag = substr_chars(clause, &offsets, end, end + 1);
            if first_tag.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                while end < n {
                    let t = substr_chars(clause, &offsets, end, end + 1);
                    if t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                        end += 1;
                    } else {
                        break;
                    }
                }
            } else {
                end += 1;
            }
            let tok = substr_chars(clause, &offsets, idx, end);
            let meta = overlay.lookup(tok);
            edges.push(LatticeEdge {
                start: idx as u16,
                end: end as u16,
                byte_span: (offsets[idx], offsets[end]),
                meta,
            });
            protected_spans.push((idx, end));
            exact_multi_spans.push((idx, end));
            idx = end;
            continue;
        }
        idx += 1;
    }

    // 2. Atomic Latin / Greek / subscript / snake_case identifiers (`FreeOpen` or `EnglishAnchor`)
    // Runs before digit scanning so `x_0` stays 1 atomic identifier rather than splitting off `0`.
    idx = 0;
    while idx < n {
        if protected_spans.iter().any(|&(a, b)| idx >= a && idx < b) {
            idx += 1;
            continue;
        }
        let ch = substr_chars(clause, &offsets, idx, idx + 1);
        if ch.chars().next().is_some_and(is_sym_ident_start_char) {
            let mut end = idx + 1;
            while end < n {
                if protected_spans.iter().any(|&(a, b)| end >= a && end < b) {
                    break;
                }
                let nc = substr_chars(clause, &offsets, end, end + 1);
                if nc.chars().next().is_some_and(is_sym_ident_cont_char) {
                    end += 1;
                } else if nc == "."
                    && end + 1 < n
                    && substr_chars(clause, &offsets, end + 1, end + 2)
                        .chars()
                        .next()
                        .is_some_and(is_sym_ident_start_char)
                {
                    end += 1;
                } else {
                    break;
                }
            }
            let tok = substr_chars(clause, &offsets, idx, end);
            let meta = lookup_english_anchor_or_free_open(tok, overlay);
            edges.push(LatticeEdge {
                start: idx as u16,
                end: end as u16,
                byte_span: (offsets[idx], offsets[end]),
                meta,
            });
            protected_spans.push((idx, end));
            exact_multi_spans.push((idx, end));
            idx = end;
            continue;
        }
        idx += 1;
    }

    // 2b. Collect ASCII rationals `p/q`, ASCII digit runs & Chinese fractions (`二分之一`, etc.)
    idx = 0;
    while idx < n {
        if protected_spans.iter().any(|&(a, b)| idx >= a && idx < b) {
            idx += 1;
            continue;
        }
        let ch = substr_chars(clause, &offsets, idx, idx + 1);
        if ch.bytes().all(|b| b.is_ascii_digit()) {
            let mut end = idx + 1;
            while end < n
                && substr_chars(clause, &offsets, end, end + 1)
                    .bytes()
                    .all(|b| b.is_ascii_digit())
            {
                end += 1;
            }
            let mut rat_end = end;
            if end + 1 < n
                && substr_chars(clause, &offsets, end, end + 1) == "/"
                && substr_chars(clause, &offsets, end + 1, end + 2)
                    .bytes()
                    .all(|b| b.is_ascii_digit())
            {
                let mut e2 = end + 2;
                while e2 < n
                    && substr_chars(clause, &offsets, e2, e2 + 1)
                        .bytes()
                        .all(|b| b.is_ascii_digit())
                {
                    e2 += 1;
                }
                let rtok = substr_chars(clause, &offsets, idx, e2);
                if ExactRat::parse_str(rtok).is_ok() {
                    rat_end = e2;
                }
            }
            let tok = substr_chars(clause, &offsets, idx, rat_end);
            let meta = overlay.lookup(tok);
            edges.push(LatticeEdge {
                start: idx as u16,
                end: rat_end as u16,
                byte_span: (offsets[idx], offsets[rat_end]),
                meta,
            });
            if rat_end - idx > 1 {
                protected_spans.push((idx, rat_end));
                exact_multi_spans.push((idx, rat_end));
            }
            idx = rat_end;
            continue;
        }
        if idx + 4 <= n && substr_chars(clause, &offsets, idx + 1, idx + 3) == "分之" {
            let tok = substr_chars(clause, &offsets, idx, idx + 4);
            if parse_chinese_or_ascii_rat(tok).is_some() {
                let meta = overlay.lookup(tok);
                edges.push(LatticeEdge {
                    start: idx as u16,
                    end: (idx + 4) as u16,
                    byte_span: (offsets[idx], offsets[idx + 4]),
                    meta,
                });
                protected_spans.push((idx, idx + 4));
                exact_multi_spans.push((idx, idx + 4));
            }
        }
        idx += 1;
    }

    // 2c. Native Math & Formal Operators (`:=`, `⊢`, `⊩`, `⊭`, `→`, `↔`, `∀`, `∃`, `λ`, `∘`, ...)
    idx = 0;
    while idx < n {
        if protected_spans.iter().any(|&(a, b)| idx >= a && idx < b) {
            idx += 1;
            continue;
        }
        let mut matched_op: Option<(usize, &str, &str)> = None;
        for width in (1usize..=2usize).rev() {
            if idx + width <= n
                && !protected_spans.iter().any(|&(a, b)| idx < b && (idx + width) > a)
            {
                let cand = substr_chars(clause, &offsets, idx, idx + width);
                if let Some(op) = lookup_math_operator(cand) {
                    matched_op = Some((width, cand, op.kind));
                    break;
                }
            }
        }
        if let Some((width, cand, kind)) = matched_op {
            let end = idx + width;
            edges.push(LatticeEdge {
                start: idx as u16,
                end: end as u16,
                byte_span: (offsets[idx], offsets[end]),
                meta: meta_for_math_op(cand, kind),
            });
            protected_spans.push((idx, end));
            exact_multi_spans.push((idx, end));
            idx = end;
            continue;
        }
        idx += 1;
    }

    // 3. Collect known multi-char lexemes (length 2..=6) outside protected spans
    for i in 0..n {
        for len in (2usize..=6usize).rev() {
            let j = i + len;
            if j > n {
                continue;
            }
            if exact_multi_spans.iter().any(|&(a, b)| a == i && b == j) {
                continue;
            }
            if protected_spans.iter().any(|&(a, b)| i < b && j > a) {
                continue;
            }
            let tok = substr_chars(clause, &offsets, i, j);
            let is_multi_fiber_s1 = MULTI_FIBER_S1_COMPOUNDS.iter().any(|(w, _, _)| *w == tok);
            let is_known_multi = DANG_SAFE_WORDS.contains(&tok)
                || CHANG_SAFE_WORDS.contains(&tok)
                || NORMATIVE_COMPOUNDS.contains(&tok)
                || is_multi_fiber_s1
                || IDIOM_DRIFT_WORDS.iter().any(|(w, _)| *w == tok)
                || is_guard1_neutral(tok)
                || COMPARE_CARRIERS.contains(&tok)
                || RELATIONAL_QUOTIENT_OPERATORS.contains(&tok)
                || COMPARE_OPERATORS.iter().any(|(op, _)| *op == tok)
                || overlay.entries.contains_key(tok)
                || CANONICAL_STATIC_LEX.iter().any(|e| e.glyph == tok)
                || tok == "生生"
                || tok == "当且仅当"
                || tok == "否则"
                || tok == "抑或"
                || tok == "依然未知";

            if is_known_multi {
                let meta = overlay.lookup(tok);
                edges.push(LatticeEdge {
                    start: i as u16,
                    end: j as u16,
                    byte_span: (offsets[i], offsets[j]),
                    meta,
                });
                exact_multi_spans.push((i, j));
                if DANG_SAFE_WORDS.contains(&tok)
                    || CHANG_SAFE_WORDS.contains(&tok)
                    || NORMATIVE_COMPOUNDS.contains(&tok)
                    || is_multi_fiber_s1
                    || IDIOM_DRIFT_WORDS.iter().any(|(w, _)| *w == tok)
                    || is_guard1_neutral(tok)
                    || COMPARE_CARRIERS.contains(&tok)
                    || RELATIONAL_QUOTIENT_OPERATORS.contains(&tok)
                    || COMPARE_OPERATORS.iter().any(|(op, _)| *op == tok)
                    || tok == "生生"
                    || tok == "当且仅当"
                    || tok == "否则"
                    || tok == "以为"
                    || tok == "依然未知"
                    || overlay.entries.contains_key(tok)
                    || CANONICAL_STATIC_LEX.iter().any(|e| e.glyph == tok)
                {
                    protected_spans.push((i, j));
                }
            }
        }
    }

    // 3b-pre. Guard 1 M3 (`仅/唯/独/偏` + view) MUST bind before general morphology so `元仅观` never hides `仅观`.
    for i in 0..n.saturating_sub(1) {
        let j = i + 2;
        if exact_multi_spans.iter().any(|&(a, b)| a == i && b == j)
            || protected_spans.iter().any(|&(a, b)| i < b && j > a)
        {
            continue;
        }
        let c0 = substr_chars(clause, &offsets, i, i + 1);
        let c1 = substr_chars(clause, &offsets, i + 1, j);
        let comb = format!("{c0}{c1}");
        if !is_guard1_neutral(&comb) {
            if let Some(meta) = compose_m3_morpheme(c0, c1) {
                edges.push(LatticeEdge {
                    start: i as u16,
                    end: j as u16,
                    byte_span: (offsets[i], offsets[j]),
                    meta,
                });
                protected_spans.push((i, j));
                exact_multi_spans.push((i, j));
            }
        }
    }

    // 3b. Bounded 6-rule single-character morphological composition (`M1`–`M6`, span 2) + guarded `M7`
    for i in 0..n.saturating_sub(1) {
        let j = i + 2;
        if exact_multi_spans.iter().any(|&(a, b)| a == i && b == j) {
            continue;
        }
        if protected_spans.iter().any(|&(a, b)| i < b && j > a) {
            continue;
        }
        let c0 = substr_chars(clause, &offsets, i, i + 1);
        let c1 = substr_chars(clause, &offsets, i + 1, j);
        if let Some(meta) = compose_wen_morpheme(c0, c1, overlay) {
            edges.push(LatticeEdge {
                start: i as u16,
                end: j as u16,
                byte_span: (offsets[i], offsets[j]),
                meta,
            });
            protected_spans.push((i, j));
            exact_multi_spans.push((i, j));
        }
    }

    // 4. Single-char edges (skipping indices strictly guarded by atomic protected spans;
    //    `「」『』` are NO LONGER dropped — they are preserved above as atomic quoted forms).
    for i in 0..n {
        let ch = substr_chars(clause, &offsets, i, i + 1);
        if ch.trim().is_empty()
            || matches!(ch, "“" | "”" | "‘" | "’" | "：" | ":")
        {
            continue;
        }
        let covered_by_protected = protected_spans.iter().any(|&(a, b)| i >= a && i < b);
        if covered_by_protected {
            continue;
        }
        let meta = resolve_single_char_with_context(
            clause,
            &offsets,
            i,
            ch,
            overlay,
            in_val_premise,
            &mut multi_fiber_open_loci,
        );
        edges.push(LatticeEdge {
            start: i as u16,
            end: (i + 1) as u16,
            byte_span: (offsets[i], offsets[i + 1]),
            meta,
        });
    }

    // 5. Open-locus multi-char segmentation candidates (`G002`, `G003`, `G004`)
    let char_is_blocked: Vec<bool> = (0..n)
        .map(|k| {
            let c = substr_chars(clause, &offsets, k, k + 1);
            if is_functional_char(c) {
                return true;
            }
            overlay
                .entries
                .get(c)
                .map(|m| {
                    !matches!(
                        m.cat,
                        LexCategory::Carrier
                            | LexCategory::Noun
                            | LexCategory::UnmappedYet
                    )
                })
                .unwrap_or_else(|| {
                    CANONICAL_STATIC_LEX.iter().any(|e| {
                        e.glyph == c
                            && !matches!(
                                e.cat,
                                LexCategory::Carrier
                                    | LexCategory::Noun
                                    | LexCategory::UnmappedYet
                            )
                    })
                })
        })
        .collect();
    let char_is_unmapped: Vec<bool> = (0..n)
        .map(|k| {
            let c = substr_chars(clause, &offsets, k, k + 1);
            is_single_char_unmapped(c, overlay)
        })
        .collect();
    for i in 0..n {
        for len in 2usize..=4usize {
            let j = i + len;
            if j > n {
                continue;
            }
            if exact_multi_spans.iter().any(|&(a, b)| a == i && b == j) {
                continue;
            }
            let crosses_protected = protected_spans
                .iter()
                .any(|&(a, b)| i < b && j > a);
            if crosses_protected {
                continue;
            }
            let mut has_unmapped_char = false;
            let mut has_func = false;
            for k in i..j {
                if char_is_blocked[k] {
                    has_func = true;
                    break;
                }
                if char_is_unmapped[k] {
                    has_unmapped_char = true;
                }
            }
            if has_unmapped_char && !has_func {
                let tok = substr_chars(clause, &offsets, i, j);
                let meta = overlay.lookup(tok);
                edges.push(LatticeEdge {
                    start: i as u16,
                    end: j as u16,
                    byte_span: (offsets[i], offsets[j]),
                    meta,
                });
            }
        }
    }

    edges.sort_by(|a, b| a.start.cmp(&b.start).then(a.end.cmp(&b.end)));

    Ok(ClauseLattice {
        text: String::from(clause),
        char_len: n as u16,
        edges,
        multi_fiber_open_loci,
    })
}
