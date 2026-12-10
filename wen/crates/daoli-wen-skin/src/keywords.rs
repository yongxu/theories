//! The bijective keyword table of the two skins.

/// Which surface the text is written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Skin {
    Zh,
    En,
}

/// Every keyword of `.wenz`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kw {
    /// A top-level unit (only at top level; inside terms `子` is a name).
    Zi,
    Out,
    In,
    Ti,
    Yong,
    Lv,
    Shown,
    Hidden,
    Posited,
    Ctor,
    Stratum,
    WallLi,
    WallYan,
    WallYuan,
    WallWen,
    WallYun,
    WallGui,
    LZero,
    LSucc,
    LMax,
    LIMax,
    Prop,
    Type,
    Sort,
    Arrow,
    Forall,
    Fun,
    Let,
    Match,
    Fix,
}

/// `(keyword, zh, en)`: each column is duplicate-free (checked by a test).
pub const KEYWORDS: &[(Kw, &str, &str)] = &[
    (Kw::Zi, "子", "zi"),
    (Kw::Out, "出", "out"),
    (Kw::In, "内", "in"),
    (Kw::Ti, "体", "ti"),
    (Kw::Yong, "用", "yong"),
    (Kw::Lv, "律", "lv"),
    (Kw::Shown, "透", "shown"),
    (Kw::Hidden, "藏", "hidden"),
    (Kw::Posited, "立", "posited"),
    (Kw::Ctor, "构", "ctor"),
    (Kw::Stratum, "格", "stratum"),
    (Kw::WallLi, "理", "li"),
    (Kw::WallYan, "验", "yan"),
    (Kw::WallYuan, "愿", "yuan"),
    (Kw::WallWen, "闻", "wen"),
    (Kw::WallYun, "运", "yun"),
    (Kw::WallGui, "归", "gui"),
    (Kw::LZero, "零", "0"),
    (Kw::LSucc, "升", "succ"),
    (Kw::LMax, "大", "max"),
    (Kw::LIMax, "极大", "imax"),
    (Kw::Prop, "理境", "Prop"),
    (Kw::Type, "型", "Type"),
    (Kw::Sort, "界", "Sort"),
    (Kw::Arrow, "箭", "->"),
    (Kw::Forall, "全", "forall"),
    (Kw::Fun, "函", "fun"),
    (Kw::Let, "若", "let"),
    (Kw::Match, "析", "match"),
    (Kw::Fix, "驻", "fix"),
];

/// Accepted on input only (printing always uses the table): `令` for `若`.
const ALIASES: &[(Kw, Skin, &str)] = &[(Kw::Let, Skin::Zh, "令")];

/// The spelling of `k` in `skin`.
pub fn kw(k: Kw, skin: Skin) -> &'static str {
    for (key, zh, en) in KEYWORDS {
        if *key == k {
            return match skin {
                Skin::Zh => *zh,
                Skin::En => *en,
            };
        }
    }
    ""
}

/// Does `s` spell `k` in `skin`?
pub fn is_kw(s: &str, k: Kw, skin: Skin) -> bool {
    s == kw(k, skin) || ALIASES.iter().any(|(a, sk, w)| *a == k && *sk == skin && *w == s)
}
