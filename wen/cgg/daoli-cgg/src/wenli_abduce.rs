//! `Op 17` (`wenli-abduce-v1`): Compositional Classical-Chinese Abducer,
//! Cross-Clause `NoErasure` Discharge, and 4-Wall Mode Splitter.
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`, ZERO floats, 1:1 semantic & JSON parity
//! with Lean 4 `WenLiAbduce` (`Syntax.lean` + `Abduce.lean`).

#![forbid(unsafe_code)]

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::Diagnostic;
use crate::json::Value;

pub const WENLI_ABDUCE_SCHEMA_VERSION: &str = "wenli-abduce-v1";
pub const OVERALL_CERTIFICATION: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    Li(usize),
    Yan,
    Yuan,
    Du,
}

impl Mode {
    pub fn base_name(self) -> &'static str {
        match self {
            Self::Li(_) => "li",
            Self::Yan => "yan",
            Self::Yuan => "yuan",
            Self::Du => "du",
        }
    }

    pub fn level_nat(self) -> usize {
        match self {
            Self::Li(n) => n,
            _ => 0,
        }
    }

    pub fn stratum(self) -> String {
        match self {
            Self::Li(0) => String::from("S1"),
            Self::Li(n) => format!("S1@{n}"),
            Self::Yan => String::from("S2"),
            Self::Yuan => String::from("S3"),
            Self::Du => String::from("U"),
        }
    }

    pub fn rank(self) -> usize {
        match self {
            Self::Li(_) => 0,
            Self::Yan => 1,
            Self::Yuan => 2,
            Self::Du => 3,
        }
    }

    pub fn join(self, other: Self) -> Self {
        if self.rank() > other.rank() {
            self
        } else if other.rank() > self.rank() {
            other
        } else {
            match (self, other) {
                (Self::Li(n1), Self::Li(n2)) => Self::Li(if n1 >= n2 { n1 } else { n2 }),
                _ => self,
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Ding,
    Lue,
    Que,
    Tui,
    BotConflict,
    BotFalse,
}

impl Verdict {
    pub fn kind_name(self) -> &'static str {
        match self {
            Self::Ding => "DingV",
            Self::Lue => "LueV",
            Self::Que => "QueV",
            Self::Tui => "StepRetired",
            Self::BotConflict => "EmptyV",
            Self::BotFalse => "FalseV",
        }
    }

    pub fn l1_status(self, has_open_debts: bool) -> &'static str {
        match self {
            Self::Ding => "定",
            Self::Lue => "略",
            Self::Que => "缺",
            Self::Tui => {
                if has_open_debts {
                    "缺"
                } else {
                    "略"
                }
            }
            Self::BotConflict => "缺",
            Self::BotFalse => "定",
        }
    }

    pub fn badge(self) -> &'static str {
        match self {
            Self::Ding => "定",
            Self::Lue => "略",
            Self::Que => "缺",
            Self::Tui => "退",
            Self::BotConflict => "⊥",
            Self::BotFalse => "⊥",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseRel {
    Implies,
    StepSeq,
    RefineAnd,
    AsymmetricOf,
    CoBranch,
    ForAll,
    ModalCan,
    Neg,
    RoleExtract,
}

impl ClauseRel {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Implies => "implies",
            Self::StepSeq => "stepSeq",
            Self::RefineAnd => "refineAnd",
            Self::AsymmetricOf => "asymmetricOf",
            Self::CoBranch => "coBranch",
            Self::ForAll => "forAll",
            Self::ModalCan => "modalCan",
            Self::Neg => "neg",
            Self::RoleExtract => "roleExtract",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AtomKind {
    B0Dynamic,
    S1Entity,
    S2Entity,
    AnonCarrier,
    AtomicIdiom,
    UnmappedYet,
    PolysemyFork,
}

impl AtomKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::B0Dynamic => "b0Dynamic",
            Self::S1Entity => "s1Entity",
            Self::S2Entity => "s2Entity",
            Self::AnonCarrier => "anonCarrier",
            Self::AtomicIdiom => "atomicIdiom",
            Self::UnmappedYet => "unmappedYet",
            Self::PolysemyFork => "polysemyFork",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DebtKind {
    Role,
    Bridge,
    PolaritySplit,
    Replenishment,
    UnmappedYet,
    FinitePrefix,
    NormativeOffer,
    ReadingGloss,
    AnonCarrier,
}

impl DebtKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Role => "role",
            Self::Bridge => "bridge",
            Self::PolaritySplit => "polaritySplit",
            Self::Replenishment => "replenishment",
            Self::UnmappedYet => "unmappedYet",
            Self::FinitePrefix => "finitePrefix",
            Self::NormativeOffer => "normativeOffer",
            Self::ReadingGloss => "readingGloss",
            Self::AnonCarrier => "anonCarrier",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CarrierAtom {
    pub name: String,
    pub kind: AtomKind,
    pub stratum: String,
    pub props: Vec<String>,
    pub clause_index: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelationEdge {
    pub clause_index: usize,
    pub rel: ClauseRel,
    pub source: String,
    pub target: String,
    pub polarity: String,
    pub note: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseRecord {
    pub index: usize,
    pub raw: String,
    pub normalized: String,
    pub negated: bool,
    pub rel: ClauseRel,
    pub carriers: Vec<String>,
    pub ops: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AbducedDebt {
    pub slot: String,
    pub kind: DebtKind,
    pub stratum: String,
    pub prompt: String,
    pub clause_index: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DischargedWitness {
    pub slot: String,
    pub value: String,
    pub provenance_clause: usize,
    pub provenance_text: String,
    pub stratum: String,
    pub rule: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RetiredStep {
    pub clause_index: usize,
    pub trigger: String,
    pub entity: String,
    pub retired_prop: String,
    pub footprint: Vec<String>,
    pub post_state: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConflictRecord {
    pub kind: Verdict,
    pub clause_index: usize,
    pub entity: String,
    pub law: String,
    pub detail: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MetaFork {
    pub locus: String,
    pub branches: Vec<String>,
    pub pruned_to: Option<String>,
    pub clause_index: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModeSplit {
    pub li_s1: Vec<String>,
    pub yan_s2: Vec<String>,
    pub yuan_s3: Vec<String>,
    pub du_u: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WorkingSituation {
    pub raw_text: String,
    pub context_text: String,
    pub normalized_text: String,
    pub clauses: Vec<ClauseRecord>,
    pub verdict: Verdict,
    pub verdict_reason: String,
    pub mode: Mode,
    pub sealable: bool,
    pub seal_blockers: Vec<String>,
    pub information_preserved: bool,
    pub carriers: Vec<CarrierAtom>,
    pub relations: Vec<RelationEdge>,
    pub discharged_witnesses: Vec<DischargedWitness>,
    pub open_debts: Vec<AbducedDebt>,
    pub meta_forks: Vec<MetaFork>,
    pub retired_steps: Vec<RetiredStep>,
    pub conflicts: Vec<ConflictRecord>,
    pub mode_split: ModeSplit,
    pub idioms_protected: Vec<String>,
    pub unmapped_yet: Vec<String>,
    pub fw1_finite_eternal_blocked: bool,
}

fn str_arr(xs: &[String]) -> Value {
    Value::Array(xs.iter().map(|s| Value::from(s.as_str())).collect())
}

impl WorkingSituation {
    pub fn to_json(&self) -> Value {
        let clauses_json: Vec<Value> = self
            .clauses
            .iter()
            .map(|c| {
                Value::object(&[
                    ("index", Value::number(c.index)),
                    ("raw", Value::from(c.raw.as_str())),
                    ("normalized", Value::from(c.normalized.as_str())),
                    ("negated", Value::Bool(c.negated)),
                    ("rel", Value::from(c.rel.as_str())),
                    ("carriers", str_arr(&c.carriers)),
                    ("ops", str_arr(&c.ops)),
                ])
            })
            .collect();

        let carriers_json: Vec<Value> = self
            .carriers
            .iter()
            .map(|c| {
                Value::object(&[
                    ("name", Value::from(c.name.as_str())),
                    ("kind", Value::from(c.kind.as_str())),
                    ("stratum", Value::from(c.stratum.as_str())),
                    ("props", str_arr(&c.props)),
                    ("clause_index", Value::number(c.clause_index)),
                ])
            })
            .collect();

        let relations_json: Vec<Value> = self
            .relations
            .iter()
            .map(|r| {
                Value::object(&[
                    ("clause_index", Value::number(r.clause_index)),
                    ("rel", Value::from(r.rel.as_str())),
                    ("source", Value::from(r.source.as_str())),
                    ("target", Value::from(r.target.as_str())),
                    ("polarity", Value::from(r.polarity.as_str())),
                    ("note", Value::from(r.note.as_str())),
                ])
            })
            .collect();

        let discharged_json: Vec<Value> = self
            .discharged_witnesses
            .iter()
            .map(|d| {
                Value::object(&[
                    ("slot", Value::from(d.slot.as_str())),
                    ("value", Value::from(d.value.as_str())),
                    ("provenance_clause", Value::number(d.provenance_clause)),
                    ("provenance_text", Value::from(d.provenance_text.as_str())),
                    ("stratum", Value::from(d.stratum.as_str())),
                    ("rule", Value::from(d.rule.as_str())),
                ])
            })
            .collect();

        let debts_json: Vec<Value> = self
            .open_debts
            .iter()
            .map(|d| {
                Value::object(&[
                    ("slot", Value::from(d.slot.as_str())),
                    ("kind", Value::from(d.kind.as_str())),
                    ("stratum", Value::from(d.stratum.as_str())),
                    ("prompt", Value::from(d.prompt.as_str())),
                    ("clause_index", Value::number(d.clause_index)),
                ])
            })
            .collect();

        let forks_json: Vec<Value> = self
            .meta_forks
            .iter()
            .map(|m| {
                let pruned = match &m.pruned_to {
                    Some(s) => Value::from(s.as_str()),
                    None => Value::Null,
                };
                Value::object(&[
                    ("locus", Value::from(m.locus.as_str())),
                    ("branches", str_arr(&m.branches)),
                    ("pruned_to", pruned),
                    ("clause_index", Value::number(m.clause_index)),
                ])
            })
            .collect();

        let retired_json: Vec<Value> = self
            .retired_steps
            .iter()
            .map(|r| {
                Value::object(&[
                    ("clause_index", Value::number(r.clause_index)),
                    ("trigger", Value::from(r.trigger.as_str())),
                    ("entity", Value::from(r.entity.as_str())),
                    ("retired_prop", Value::from(r.retired_prop.as_str())),
                    ("footprint", str_arr(&r.footprint)),
                    ("post_state", Value::from(r.post_state.as_str())),
                ])
            })
            .collect();

        let conflicts_json: Vec<Value> = self
            .conflicts
            .iter()
            .map(|c| {
                Value::object(&[
                    ("kind", Value::from(c.kind.kind_name())),
                    ("clause_index", Value::number(c.clause_index)),
                    ("entity", Value::from(c.entity.as_str())),
                    ("law", Value::from(c.law.as_str())),
                    ("detail", Value::from(c.detail.as_str())),
                ])
            })
            .collect();

        let verdict_obj = Value::object(&[
            ("kind", Value::from(self.verdict.kind_name())),
            (
                "l1_status",
                Value::from(self.verdict.l1_status(!self.open_debts.is_empty())),
            ),
            ("badge", Value::from(self.verdict.badge())),
            ("reason", Value::from(self.verdict_reason.as_str())),
        ]);

        let mode_obj = Value::object(&[
            ("base", Value::from(self.mode.base_name())),
            ("level", Value::number(self.mode.level_nat())),
            ("stratum", Value::from(self.mode.stratum())),
            ("sealable", Value::Bool(self.sealable)),
            ("seal_blockers", str_arr(&self.seal_blockers)),
        ]);

        let skeleton_obj = Value::object(&[
            ("carriers", Value::Array(carriers_json)),
            ("relations", Value::Array(relations_json)),
        ]);

        let mode_split_obj = Value::object(&[
            ("li_s1", str_arr(&self.mode_split.li_s1)),
            ("yan_s2", str_arr(&self.mode_split.yan_s2)),
            ("yuan_s3", str_arr(&self.mode_split.yuan_s3)),
            ("du_u", str_arr(&self.mode_split.du_u)),
        ]);

        Value::object(&[
            ("schema_version", Value::from(WENLI_ABDUCE_SCHEMA_VERSION)),
            ("ok", Value::Bool(true)),
            ("raw_text", Value::from(self.raw_text.as_str())),
            ("context_text", Value::from(self.context_text.as_str())),
            ("normalized_text", Value::from(self.normalized_text.as_str())),
            ("clauses", Value::Array(clauses_json)),
            ("verdict", verdict_obj),
            ("mode", mode_obj),
            ("certification", Value::from(OVERALL_CERTIFICATION)),
            ("information_preserved", Value::Bool(self.information_preserved)),
            ("skeleton", skeleton_obj),
            ("discharged_witnesses", Value::Array(discharged_json)),
            ("open_debts", Value::Array(debts_json)),
            ("meta_forks", Value::Array(forks_json)),
            ("retired_steps", Value::Array(retired_json)),
            ("conflicts", Value::Array(conflicts_json)),
            ("mode_split", mode_split_obj),
            ("idioms_protected", str_arr(&self.idioms_protected)),
            ("unmapped_yet", str_arr(&self.unmapped_yet)),
            (
                "fw1_finite_eternal_blocked",
                Value::Bool(self.fw1_finite_eternal_blocked),
            ),
        ])
    }
}

// --- 1. Low-Level Char Utilities ---

fn contains_chars(hay: &[char], pat: &[char]) -> bool {
    if pat.is_empty() {
        return true;
    }
    if hay.len() < pat.len() {
        return false;
    }
    hay.windows(pat.len()).any(|w| w == pat)
}

fn contains_str(hay: &str, pat: &str) -> bool {
    hay.contains(pat)
}

fn contains_any_str(hay: &str, pats: &[&str]) -> bool {
    pats.iter().any(|p| hay.contains(p))
}

fn split_at_first(hay: &[char], pat: &[char]) -> Option<(Vec<char>, Vec<char>)> {
    if pat.is_empty() || hay.len() < pat.len() {
        return None;
    }
    for i in 0..=hay.len() - pat.len() {
        if &hay[i..i + pat.len()] == pat {
            return Some((hay[..i].to_vec(), hay[i + pat.len()..].to_vec()));
        }
    }
    None
}

fn strip_substr(hay: &[char], pat: &[char]) -> Vec<char> {
    if pat.is_empty() {
        return hay.to_vec();
    }
    let mut out = Vec::with_capacity(hay.len());
    let mut i = 0;
    while i < hay.len() {
        if i + pat.len() <= hay.len() && &hay[i..i + pat.len()] == pat {
            i += pat.len();
        } else {
            out.push(hay[i]);
            i += 1;
        }
    }
    out
}

fn strip_many(hay: &[char], pats: &[&str]) -> Vec<char> {
    let mut cur = hay.to_vec();
    for p in pats {
        let p_chars: Vec<char> = p.chars().collect();
        cur = strip_substr(&cur, &p_chars);
    }
    cur
}

fn dedup_strs(xs: Vec<String>) -> Vec<String> {
    let mut out = Vec::new();
    for x in xs {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

fn chars_to_string(cs: &[char]) -> String {
    cs.iter().collect()
}

// --- 2. Norm_0: 1-to-1 Traditional -> Simplified (NEVER mutating `如`) ---

pub fn trad_to_simp_char(c: char) -> char {
    if c == '如' {
        return '如';
    }
    match c {
        '當' => '当', '體' => '体', '讀' => '读', '與' => '与', '無' => '无',
        '為' => '为', '從' => '从', '於' => '于', '則' => '则', '實' => '实',
        '變' => '变', '動' => '动', '觀' => '观', '離' => '离', '復' => '复',
        '續' => '续', '斷' => '断', '開' => '开', '閉' => '闭', '應' => '应',
        '問' => '问', '說' => '说', '龜' => '龟', '東' => '东', '馬' => '马',
        '眾' => '众', '處' => '处', '經' => '经', '緯' => '纬', '穩' => '稳',
        '傷' => '伤', '鳥' => '鸟', '雛' => '雏', '欄' => '栏', '過' => '过',
        '惡' => '恶', '願' => '愿', '驗' => '验', '獨' => '独', '鎖' => '锁',
        '稱' => '称', '鐵' => '铁', '飛' => '飞', '墜' => '坠', '強' => '强',
        '鶴' => '鹤', '鵝' => '鹅', '樹' => '树', '鏈' => '链', '萬' => '万',
        '國' => '国', '難' => '难', '種' => '种', '號' => '号', '剛' => '刚',
        '階' => '阶', '裡' => '里', '裏' => '里', '遷' => '迁', '恆' => '恒',
        '澤' => '泽', '漁' => '渔', '豈' => '岂', '獲' => '获', '載' => '载',
        '後' => '后', '發' => '发', '髮' => '发', '乾' => '干', '幹' => '干',
        '陰' => '阴', '陽' => '阳', '謹' => '谨', '學' => '学', '習' => '习',
        '書' => '书', '語' => '语', '義' => '义', '禮' => '礼', '樂' => '乐',
        '愛' => '爱', '聖' => '圣', '賢' => '贤', '氣' => '气', '靈' => '灵',
        '機' => '机', '術' => '术', '藝' => '艺', '靜' => '静', '見' => '见',
        '視' => '视', '聽' => '听', '聞' => '闻', '雖' => '虽', '猶' => '犹',
        '盡' => '尽', '窮' => '穷', '達' => '达', '關' => '关', '還' => '还',
        '歸' => '归', '來' => '来', '進' => '进', '興' => '兴', '滅' => '灭',
        '長' => '长', '暫' => '暂', '時' => '时', '歷' => '历', '曆' => '历',
        '嘗' => '尝', '嚐' => '尝', '險' => '险', '亂' => '乱', '軍' => '军',
        '戰' => '战', '勝' => '胜', '敗' => '败', '魚' => '鱼', '獸' => '兽',
        '蟲' => '虫', '雲' => '云', '車' => '车', '雞' => '鸡', '龍' => '龙',
        '鳳' => '凤', '虛' => '虚', '將' => '将', '節' => '节', '養' => '养',
        '毀' => '毁', '壞' => '坏', '傾' => '倾', '舉' => '举', '網' => '网',
        '羅' => '罗', '絲' => '丝', '繩' => '绳', '繫' => '系', '聯' => '联',
        '連' => '连', '備' => '备', '積' => '积', '儲' => '储', '損' => '损',
        '執' => '执', '捨' => '舍', '擇' => '择', '選' => '选', '議' => '议',
        '論' => '论', '證' => '证', '據' => '据', '顯' => '显', '隱' => '隐',
        '廣' => '广', '狹' => '狭', '淺' => '浅', '輕' => '轻', '遠' => '远',
        '貴' => '贵', '賤' => '贱', '貧' => '贫', '榮' => '荣', '禍' => '祸',
        '災' => '灾', '懼' => '惧', '憂' => '忧', '驚' => '惊', '誠' => '诚',
        '偽' => '伪', '勢' => '势', '權' => '权', '數' => '数', '計' => '计',
        '測' => '测', '齊' => '齐', '覺' => '觉', '慮' => '虑', '識' => '识',
        '讓' => '让', '奪' => '夺', '給' => '给', '補' => '补', '濟' => '济',
        '護' => '护', '衛' => '卫', '禦' => '御', '敵' => '敌', '師' => '师',
        '專' => '专', '純' => '纯', '雜' => '杂', '紛' => '纷', '簡' => '简',
        '順' => '顺', '違' => '违', '趨' => '趋', '臨' => '临', '濤' => '涛',
        '瀾' => '澜', '淵' => '渊', '葉' => '叶', '華' => '华', '隕' => '陨',
        '墮' => '堕',
        '異' => '异', '麁' => '粗', '篤' => '笃', '隨' => '随',
        '緣' => '缘', '類' => '类', '歎' => '叹',
        _ => c,
    }
}

fn norm0_chars(cs: &[char]) -> Vec<char> {
    cs.iter().map(|&c| trad_to_simp_char(c)).collect()
}

pub fn norm0_string(s: &str) -> String {
    s.chars().map(trad_to_simp_char).collect()
}

// --- 3. Clause Segmentation & Lexicon Tables ---

fn is_clause_delim(c: char) -> bool {
    matches!(
        c,
        '，' | ',' | '。' | '；' | ';' | '、' | '！' | '!' | '？' | '?' | '：' | ':' | '\n'
    )
}

fn is_trim_space(c: char) -> bool {
    matches!(c, ' ' | '\u{3000}' | '\t' | '\r')
}

fn trim_chars(cs: &[char]) -> Vec<char> {
    let start = cs
        .iter()
        .position(|&c| !is_trim_space(c))
        .unwrap_or(cs.len());
    let end = cs[start..]
        .iter()
        .rposition(|&c| !is_trim_space(c))
        .map(|i| start + i + 1)
        .unwrap_or(start);
    cs[start..end].to_vec()
}

fn segment_raw_clauses(s: &str) -> Vec<Vec<char>> {
    let mut clauses = Vec::new();
    let mut cur = Vec::new();
    for c in s.chars() {
        if is_clause_delim(c) {
            let t = trim_chars(&cur);
            if !t.is_empty() {
                clauses.push(t);
            }
            cur.clear();
        } else {
            cur.push(c);
        }
    }
    let t = trim_chars(&cur);
    if !t.is_empty() {
        clauses.push(t);
    }
    clauses
}

const ATOMIC_IDIOMS: &[&str] = &[
    "自强不息", "东西", "所以", "自然", "君子", "稳当", "当今", "非常",
    "无为", "天下", "万物", "中庸", "因果", "缘起", "马上", "左右",
    "是非", "阴阳", "动静", "本来", "究竟",
];

const SAFE_DANG_COMPOUNDS: &[&str] = &[
    "稳当", "应当", "相当", "当然", "当真", "得当", "妥当", "恰当",
    "当今", "当即", "当时", "当年",
];

const S3_DIRECT_TRIGGERS: &[&str] = &[
    "[S3]", "【S3】", "自强不息", "君子", "仁义", "生生", "慎之",
    "应当", "愿", "应", "宜", "勿", "毋", "欲", "敢",
];

const U_DIRECT_TRIGGERS: &[&str] = &[
    "[U]", "【U】", "俗解", "读曰", "读作", "读为", "读",
];

const FW1_FINITE_TRIGGERS: &[&str] = &[
    "[S2]", "【S2】", "昨", "尝", "前", "历", "已", "既", "曾", "昔", "往", "验", "测",
];

const FW1_ETERNAL_TRIGGERS: &[&str] = &[
    "永", "恒", "必常", "万世",
];

const NEG_MARKERS: &[&str] = &[
    "不", "非", "无", "莫", "未", "弗", "毋",
];

const RHETORICAL_NEG_EXCEPTIONS: &[&str] = &[
    "岂不", "岂无", "莫非", "非不",
];

const DRAIN_CHARS: &[char] = &[
    '竭', '耗', '尽', '掏', '伐', '榨', '倾',
];

const TEMPORAL_STEP_WORDS: &[&str] = &[
    "明年", "他日", "来岁", "异日", "后日", "他年", "后", "遂", "终",
];

const EXHAUSTION_MARKERS: &[&str] = &[
    "无", "亡", "竭", "尽", "绝", "匮", "空", "灭",
];

const RETIRE_TRIGGERS: &[&str] = &[
    "折翼", "断", "折", "裂", "毁", "崩", "朽", "枯",
];

const FALL_MARKERS: &[&str] = &[
    "坠", "落", "倾", "陷", "溺",
];

fn is_function_skip_char(c: char) -> bool {
    matches!(
        c,
        '则' | '乃' | '故' | '而' | '亦' | '且' | '或' | '之' | '者' | '所' | '以' | '其'
            | '于' | '与' | '乎' | '哉' | '岂' | '焉' | '能' | '可' | '足' | '有' | '为' | '是'
            | '若' | '虽' | '然' | '但' | '唯' | '惟' | '只' | '将' | '既' | '已' | '曾' | '尝'
            | '昨' | '前' | '历' | '永' | '恒' | '必' | '常' | '今' | '即' | '应' | '愿' | '宜'
            | '勿' | '毋' | '欲' | '敢' | '不' | '非' | '无' | '莫' | '未' | '弗' | '如' | '当' | '读'
            | '俗' | '曰' | '作' | '又' | '反' | '遂' | '终' | '后' | '皆' | '凡' | '悉' | '每'
            | '自' | '相' | '互' | '各' | '彼' | '此' | '何' | '孰' | '安' | '宁' | '甚' | '最'
            | '更' | '愈' | '益' | '至' | '也' | '矣' | '耳' | '兮' | '吗' | '假' | '设'
    )
}

fn is_cjk_punct_skip_char(c: char) -> bool {
    matches!(
        c,
        '「' | '」' | '『' | '』' | '《' | '》' | '“' | '”' | '‘' | '’'
            | '（' | '）' | '【' | '】' | '〈' | '〉' | '—' | '…' | '·' | '‧'
    )
}

const NON_ROPE_SUO_WORDS: &[&str] = &[
    "探索", "思索", "求索", "索求", "线索", "检索", "勒索",
];

const SUO_PHYSICAL_CUES: &[char] = &['抓', '悬', '崖', '铁', '断', '系', '绳'];

fn is_physical_suo_context(norm_cs: &[char], has_prior_rope: bool) -> bool {
    let masked = strip_many(norm_cs, NON_ROPE_SUO_WORDS);
    contains_chars(&masked, &['索'])
        && (has_prior_rope || SUO_PHYSICAL_CUES.iter().any(|ch| norm_cs.contains(ch)))
}

fn is_action_outcome_skip_char(c: char) -> bool {
    matches!(
        c,
        '抓' | '登' | '见' | '载' | '覆' | '渔' | '获' | '得' | '知' | '修' | '治' | '行'
            | '观' | '察' | '用' | '取' | '舍' | '守' | '攻' | '进' | '退' | '生' | '死' | '存'
            | '亡' | '兴' | '衰' | '坠' | '落' | '断' | '折' | '裂' | '毁' | '崩' | '朽' | '稳'
            | '危' | '止' | '定' | '健' | '明' | '枯' | '竭' | '耗' | '尽' | '掏' | '伐' | '榨'
            | '倾' | '绝' | '匮' | '空' | '灭' | '慎' | '成' | '败' | '利' | '害' | '助' | '焚'
            | '愈' | '杀' | '沉' | '浮' | '齐' | '平' | '乱'
    )
}

// --- 4. Seed Entities & anonCarrier Extraction ---

struct SeedEntitySpec {
    name: &'static str,
    kind: AtomKind,
    stratum: &'static str,
    props: &'static [&'static str],
}

const SEED_ENTITIES: &[SeedEntitySpec] = &[
    SeedEntitySpec {
        name: "石雕鸟",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["bird_shape", "anchored", "load_bearing", "intact", "rigid_bounded"],
    },
    SeedEntitySpec {
        name: "铁索",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["anchored", "load_bearing", "intact", "rigid_bounded"],
    },
    SeedEntitySpec {
        name: "飞鸟",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["flying", "light_weight", "bird_shape", "not_load_bearing"],
    },
    SeedEntitySpec {
        name: "古松",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["life_node", "anchored", "load_bearing", "intact", "rigid_bounded"],
    },
    SeedEntitySpec {
        name: "企鹅",
        kind: AtomKind::S2Entity,
        stratum: "S2",
        props: &["biological_bird", "flightless", "light_weight", "not_load_bearing"],
    },
    SeedEntitySpec {
        name: "危崖",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["cliff_hazard"],
    },
    SeedEntitySpec {
        name: "水",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["fluid_medium", "bipolar_capable"],
    },
    SeedEntitySpec {
        name: "泽",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["stock_reservoir", "depletable"],
    },
    SeedEntitySpec {
        name: "舟",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["vessel_carried"],
    },
    SeedEntitySpec {
        name: "鱼",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["renewable_resource"],
    },
    SeedEntitySpec {
        name: "松",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["life_node", "anchored", "load_bearing", "intact", "rigid_bounded"],
    },
    SeedEntitySpec {
        name: "鸟",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["flying", "light_weight", "bird_shape", "not_load_bearing"],
    },
    SeedEntitySpec {
        name: "索",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["anaphoric_chain"],
    },
    SeedEntitySpec {
        name: "崖",
        kind: AtomKind::S1Entity,
        stratum: "S1",
        props: &["cliff_hazard"],
    },
];

const B0_MARKERS: &[&str] = &[
    "抓", "稳", "止", "定", "健", "行", "载", "覆", "坠", "断", "折",
];

fn match_seed_entities(c_norm: &str) -> Vec<&'static SeedEntitySpec> {
    let mut remaining: Vec<char> = c_norm.chars().collect();
    let mut out = Vec::new();
    for spec in SEED_ENTITIES {
        let pat: Vec<char> = spec.name.chars().collect();
        if contains_chars(&remaining, &pat) {
            out.push(spec);
            remaining = strip_substr(&remaining, &pat);
        }
    }
    out
}

fn collect_anon_runs(cs: &[char]) -> Vec<String> {
    let mut runs = Vec::new();
    let mut cur = Vec::new();
    for &c in cs {
        if is_function_skip_char(c)
            || is_action_outcome_skip_char(c)
            || is_cjk_punct_skip_char(c)
            || is_trim_space(c)
            || (c as u32) < 128
        {
            if !cur.is_empty() {
                runs.push(chars_to_string(&cur));
                cur.clear();
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        runs.push(chars_to_string(&cur));
    }
    runs
}

fn chunk_anon_token(s: &str) -> Vec<String> {
    let cs: Vec<char> = s.chars().collect();
    if cs.len() <= 2 {
        vec![String::from(s)]
    } else {
        let mut out = Vec::new();
        let mut i = 0;
        while i < cs.len() {
            if i + 1 < cs.len() {
                out.push(chars_to_string(&cs[i..i + 2]));
                i += 2;
            } else {
                out.push(chars_to_string(&cs[i..i + 1]));
                i += 1;
            }
        }
        out
    }
}

fn extract_anon_carriers(c_norm: &str) -> Vec<String> {
    let non_suo_names: Vec<&str> = SEED_ENTITIES
        .iter()
        .filter(|s| s.name != "索")
        .map(|s| s.name)
        .collect();
    let chars: Vec<char> = c_norm.chars().collect();
    let no_idioms = strip_many(&chars, ATOMIC_IDIOMS);
    let no_non_suo = strip_many(&no_idioms, &non_suo_names);
    let no_seeds = if NON_ROPE_SUO_WORDS
        .iter()
        .any(|w| {
            let pat: Vec<char> = w.chars().collect();
            contains_chars(&no_non_suo, &pat)
        })
    {
        no_non_suo
    } else {
        strip_substr(&no_non_suo, &['索'])
    };
    let no_safe_dang = strip_many(&no_seeds, SAFE_DANG_COMPOUNDS);
    let no_temp = strip_many(&no_safe_dang, TEMPORAL_STEP_WORDS);
    let runs = collect_anon_runs(&no_temp);
    let mut chunked = Vec::new();
    for r in runs {
        chunked.extend(chunk_anon_token(&r));
    }
    dedup_strs(chunked)
}

// --- 5. Per-Clause Operator, Negation, and Wall Scanning ---

fn is_clause_negated(c_norm: &str) -> bool {
    let mut masks: Vec<&str> = Vec::with_capacity(
        ATOMIC_IDIOMS.len() + RHETORICAL_NEG_EXCEPTIONS.len() + SAFE_DANG_COMPOUNDS.len(),
    );
    masks.extend_from_slice(ATOMIC_IDIOMS);
    masks.extend_from_slice(RHETORICAL_NEG_EXCEPTIONS);
    masks.extend_from_slice(SAFE_DANG_COMPOUNDS);
    let chars: Vec<char> = c_norm.chars().collect();
    let masked = strip_many(&chars, &masks);
    NEG_MARKERS.iter().any(|m| {
        let m_chars: Vec<char> = m.chars().collect();
        contains_chars(&masked, &m_chars)
    })
}

fn clause_s3_hits(c_raw: &str, c_norm: &str) -> Vec<String> {
    let mut out: Vec<String> = S3_DIRECT_TRIGGERS
        .iter()
        .filter(|&&t| contains_str(c_raw, t) || contains_str(c_norm, t))
        .map(|&t| String::from(t))
        .collect();
    let norm_chars: Vec<char> = c_norm.chars().collect();
    let stripped = strip_many(&norm_chars, &["定义", "意义", "语义", "仁义"]);
    if contains_chars(&stripped, &['义']) {
        out.push(String::from("义"));
    }
    dedup_strs(out)
}

fn clause_u_hits(c_raw: &str, c_norm: &str) -> Vec<String> {
    let out: Vec<String> = U_DIRECT_TRIGGERS
        .iter()
        .filter(|&&t| contains_str(c_raw, t) || contains_str(c_norm, t))
        .map(|&t| String::from(t))
        .collect();
    dedup_strs(out)
}

fn has_bare_dang(c_norm: &str) -> bool {
    let chars: Vec<char> = c_norm.chars().collect();
    let masked = strip_many(&chars, SAFE_DANG_COMPOUNDS);
    contains_chars(&masked, &['当'])
}

fn split_connector(c_norm: &str) -> Option<(&'static str, String, String, ClauseRel)> {
    const CONNECTORS: &[(&str, ClauseRel)] = &[
        ("而后", ClauseRel::StepSeq),
        ("然后", ClauseRel::StepSeq),
        ("则", ClauseRel::Implies),
        ("乃", ClauseRel::StepSeq),
        ("故", ClauseRel::AsymmetricOf),
        ("即", ClauseRel::Implies),
        ("遂", ClauseRel::StepSeq),
    ];
    let chars: Vec<char> = c_norm.chars().collect();
    for &(conn, rel) in CONNECTORS {
        let pat: Vec<char> = conn.chars().collect();
        if let Some((lhs, rhs)) = split_at_first(&chars, &pat) {
            let l_str = chars_to_string(&trim_chars(&lhs));
            let r_str = chars_to_string(&trim_chars(&rhs));
            return Some((conn, l_str, r_str, rel));
        }
    }
    None
}

fn detect_clause_rel(c_norm: &str, neg: bool) -> ClauseRel {
    if let Some((_, _, _, rel)) = split_connector(c_norm) {
        return rel;
    }
    if contains_any_str(c_norm, &["亦", "又", "反"]) {
        ClauseRel::CoBranch
    } else if contains_any_str(c_norm, &["凡", "皆", "悉", "每"]) {
        ClauseRel::ForAll
    } else if contains_any_str(c_norm, &["能", "可", "足"]) {
        ClauseRel::ModalCan
    } else if contains_any_str(c_norm, &["者", "所", "以"]) {
        ClauseRel::RoleExtract
    } else if contains_any_str(c_norm, &["而", "且"]) {
        ClauseRel::RefineAnd
    } else if neg {
        ClauseRel::Neg
    } else {
        ClauseRel::RoleExtract
    }
}

fn detect_clause_ops(c_norm: &str, neg: bool) -> Vec<String> {
    const BASE_OPS: &[(&str, &str)] = &[
        ("而后", "而后"), ("然后", "然后"), ("则", "则"), ("乃", "乃"), ("故", "故"),
        ("而", "而"), ("亦", "亦"), ("能", "能"), ("可", "可"), ("之", "之"),
        ("抓", "抓"), ("稳", "稳"), ("如", "如"), ("断", "断"), ("折翼", "折翼"),
    ];
    let norm_chars: Vec<char> = c_norm.chars().collect();
    let wen_pat: Vec<char> = "稳当".chars().collect();
    let mut hits = Vec::new();
    for &(pat, tag) in BASE_OPS {
        if pat == "稳" {
            let m = strip_substr(&norm_chars, &wen_pat);
            if contains_chars(&m, &['稳']) {
                hits.push(String::from(tag));
            }
        } else if contains_str(c_norm, pat) {
            hits.push(String::from(tag));
        }
    }
    if neg {
        hits.push(String::from("neg"));
    }
    dedup_strs(hits)
}

fn extract_modal_action(c_norm: &str) -> Option<(String, String)> {
    const MARKERS: &[&str] = &["能", "可", "足以"];
    let chars: Vec<char> = c_norm.chars().collect();
    for &m in MARKERS {
        let pat: Vec<char> = m.chars().collect();
        if let Some((lhs, rhs)) = split_at_first(&chars, &pat) {
            let subj = chars_to_string(&trim_chars(&lhs));
            let pred = chars_to_string(&trim_chars(&rhs));
            if !pred.is_empty() {
                return Some((subj, pred));
            }
        }
    }
    None
}

// --- 6. Cross-Clause Abduction State & NoErasure Discharge ---

#[derive(Clone, Debug)]
struct GroundedCarrier {
    name: String,
    clause_index: usize,
    raw_clause: String,
    props: Vec<String>,
}

#[derive(Clone, Debug)]
struct ModalBranch {
    _clause_index: usize,
    carrier: String,
    op: String,
    polarity: String,
}

#[derive(Default)]
struct AbduceState {
    active_carrier: Option<GroundedCarrier>,
    active_agent: Option<(String, usize, String)>,
    prev_clause_norm: Option<String>,
    grounded: Vec<GroundedCarrier>,
    retired_names: Vec<String>,
    modal_branches: Vec<ModalBranch>,
    depletion: Option<(usize, String)>,
    carriers: Vec<CarrierAtom>,
    relations: Vec<RelationEdge>,
    discharged: Vec<DischargedWitness>,
    debts: Vec<AbducedDebt>,
    meta_forks: Vec<MetaFork>,
    retired_steps: Vec<RetiredStep>,
    conflicts: Vec<ConflictRecord>,
    li_s1: Vec<String>,
    yan_s2: Vec<String>,
    yuan_s3: Vec<String>,
    du_u: Vec<String>,
}

fn add_unique_carrier(xs: &mut Vec<CarrierAtom>, c: CarrierAtom) {
    if !xs
        .iter()
        .any(|x| x.name == c.name && x.kind == c.kind && x.clause_index == c.clause_index)
    {
        xs.push(c);
    }
}

fn add_unique_debt(xs: &mut Vec<AbducedDebt>, d: AbducedDebt) {
    if !xs.iter().any(|x| x.slot == d.slot) {
        xs.push(d);
    }
}

fn add_unique_discharge(xs: &mut Vec<DischargedWitness>, w: DischargedWitness) {
    if !xs
        .iter()
        .any(|x| x.slot == w.slot && x.value == w.value)
    {
        xs.push(w);
    }
}

fn push_unique_str(xs: &mut Vec<String>, s: String) {
    if !xs.contains(&s) {
        xs.push(s);
    }
}

fn retire_prop_from_carrier(prop_name: &str, g: &GroundedCarrier) -> GroundedCarrier {
    GroundedCarrier {
        name: g.name.clone(),
        clause_index: g.clause_index,
        raw_clause: g.raw_clause.clone(),
        props: g
            .props
            .iter()
            .filter(|p| p.as_str() != prop_name)
            .cloned()
            .collect(),
    }
}

fn prune_dang_fork(all_norm: &str) -> Option<&'static str> {
    if contains_any_str(all_norm, &["君", "慎", "勿", "宜", "愿", "应", "仁义", "自强不息"]) {
        Some("当@应[S3]")
    } else if contains_any_str(all_norm, &["今", "时", "昔", "前", "年", "日"]) {
        Some("当@今[S1]")
    } else if contains_any_str(all_norm, &["则", "即", "乃", "便"]) {
        Some("当@即[S1]")
    } else {
        None
    }
}

fn step_one_clause(all_norm: &str, st: &mut AbduceState, idx: usize, raw_cs: &[char]) -> ClauseRecord {
    let c_raw = chars_to_string(raw_cs);
    let norm_cs = norm0_chars(raw_cs);
    let c_norm = chars_to_string(&norm_cs);
    let neg = is_clause_negated(&c_norm);
    let rel = detect_clause_rel(&c_norm, neg);
    let ops = detect_clause_ops(&c_norm, neg);

    // 1. Protected idioms in this clause
    let mut clause_idioms = Vec::new();
    for &idm in ATOMIC_IDIOMS {
        if contains_str(&c_norm, idm) {
            clause_idioms.push(String::from(idm));
            add_unique_carrier(
                &mut st.carriers,
                CarrierAtom {
                    name: String::from(idm),
                    kind: AtomKind::AtomicIdiom,
                    stratum: String::from("S1"),
                    props: vec![String::from("atomic_idiom")],
                    clause_index: idx,
                },
            );
            push_unique_str(&mut st.li_s1, format!("idiom:{idm}"));
        }
    }

    // 2. Rule 2 `如`
    if contains_chars(&norm_cs, &['如']) {
        add_unique_carrier(
            &mut st.carriers,
            CarrierAtom {
                name: String::from("如"),
                kind: AtomKind::UnmappedYet,
                stratum: String::from("S2"),
                props: vec![String::from("unmapped_yet")],
                clause_index: idx,
            },
        );
        add_unique_debt(
            &mut st.debts,
            AbducedDebt {
                slot: String::from("?op_如"),
                kind: DebtKind::UnmappedYet,
                stratum: String::from("S2"),
                prompt: String::from("Rule 2: `如` 保持为依然未知 (unmapped_yet)，绝不静默改写或删禁"),
                clause_index: idx,
            },
        );
        push_unique_str(&mut st.yan_s2, String::from("如[依然未知]"));
    }

    // 3. Unbypassable `S3` & `U`
    let s3_hits = clause_s3_hits(&c_raw, &c_norm);
    if !s3_hits.is_empty() {
        for h in s3_hits {
            push_unique_str(&mut st.yuan_s3, h);
        }
        add_unique_debt(
            &mut st.debts,
            AbducedDebt {
                slot: String::from("?offer_S3"),
                kind: DebtKind::NormativeOffer,
                stratum: String::from("S3"),
                prompt: String::from("独 ⊭ (FW2): 愿向 S3 不可由动力学推得 (lean_anchors=[])"),
                clause_index: idx,
            },
        );
    }

    let u_hits = clause_u_hits(&c_raw, &c_norm);
    if !u_hits.is_empty() {
        for h in u_hits {
            push_unique_str(&mut st.du_u, h);
        }
        add_unique_debt(
            &mut st.debts,
            AbducedDebt {
                slot: String::from("?reading_U"),
                kind: DebtKind::ReadingGloss,
                stratum: String::from("U"),
                prompt: String::from("读 [U]: 俗解/读曰层与 S1/S2/S3 严格隔离"),
                clause_index: idx,
            },
        );
    }

    // 4. Bare `当` polysemy fork
    if has_bare_dang(&c_norm) {
        let pruned = prune_dang_fork(all_norm);
        let mf = MetaFork {
            locus: String::from("当"),
            branches: vec![
                String::from("当@今[S1]"),
                String::from("当@即[S1]"),
                String::from("当@应[S3]"),
            ],
            pruned_to: pruned.map(String::from),
            clause_index: idx,
        };
        let stratum_str = if pruned == Some("当@应[S3]") {
            "S3"
        } else {
            "S1"
        };
        st.meta_forks.push(mf);
        add_unique_carrier(
            &mut st.carriers,
            CarrierAtom {
                name: String::from("当"),
                kind: AtomKind::PolysemyFork,
                stratum: String::from(stratum_str),
                props: vec![String::from("meta_fork")],
                clause_index: idx,
            },
        );
        match pruned {
            Some("当@应[S3]") => {
                push_unique_str(&mut st.yuan_s3, String::from("当@应[S3]"));
                add_unique_debt(
                    &mut st.debts,
                    AbducedDebt {
                        slot: String::from("?offer_S3"),
                        kind: DebtKind::NormativeOffer,
                        stratum: String::from("S3"),
                        prompt: String::from("独 ⊭ (FW2): `当` 依上下文消歧为 `当@应[S3]`"),
                        clause_index: idx,
                    },
                );
            }
            Some(p) => {
                add_unique_discharge(
                    &mut st.discharged,
                    DischargedWitness {
                        slot: format!("?fork_当@{idx}"),
                        value: String::from(p),
                        provenance_clause: idx,
                        provenance_text: c_norm.clone(),
                        stratum: String::from("S1"),
                        rule: String::from("NoErasure.PolysemyPrune"),
                    },
                );
                push_unique_str(&mut st.li_s1, String::from(p));
            }
            None => {
                add_unique_debt(
                    &mut st.debts,
                    AbducedDebt {
                        slot: String::from("?fork_当"),
                        kind: DebtKind::Role,
                        stratum: String::from("S1"),
                        prompt: String::from("裸`当`存在多义分叉 ⟨当@今[S1]∥当@即[S1]∥当@应[S3]⟩，需上下文消歧"),
                        clause_index: idx,
                    },
                );
            }
        }
    }

    // 5. Seed entities & b0Dynamic & anonCarriers
    let has_prior_rope = st
        .carriers
        .iter()
        .any(|c| c.name == "铁索" || c.name == "索");
    let raw_seeds = match_seed_entities(&c_norm);
    let seeds: Vec<&'static SeedEntitySpec> = raw_seeds
        .into_iter()
        .filter(|spec| {
            if spec.name == "索" {
                is_physical_suo_context(&norm_cs, has_prior_rope)
            } else {
                true
            }
        })
        .collect();
    let anons = extract_anon_carriers(&c_norm);
    let wen_pat: Vec<char> = "稳当".chars().collect();
    let b0s: Vec<&'static str> = B0_MARKERS
        .iter()
        .copied()
        .filter(|&m| {
            if m == "稳" {
                contains_chars(&strip_substr(&norm_cs, &wen_pat), &['稳'])
            } else {
                contains_str(&c_norm, m)
            }
        })
        .collect();

    let mut seed_names = Vec::with_capacity(seeds.len());
    for spec in &seeds {
        seed_names.push(String::from(spec.name));
        let resolved_name: String = if spec.name == "索" {
            match &st.active_carrier {
                Some(g) => {
                    if g.name == "铁索" {
                        String::from("铁索")
                    } else {
                        String::from("索")
                    }
                }
                None => String::from("铁索"),
            }
        } else {
            String::from(spec.name)
        };
        let resolved_props: Vec<String> = if spec.name == "索" {
            ["anchored", "load_bearing", "intact", "rigid_bounded"]
                .iter()
                .map(|&s| String::from(s))
                .collect()
        } else {
            spec.props.iter().map(|&s| String::from(s)).collect()
        };
        let ca = CarrierAtom {
            name: resolved_name.clone(),
            kind: spec.kind,
            stratum: String::from(spec.stratum),
            props: resolved_props.clone(),
            clause_index: idx,
        };
        if spec.stratum == "S2" {
            push_unique_str(&mut st.yan_s2, resolved_name.clone());
        } else {
            push_unique_str(&mut st.li_s1, resolved_name.clone());
        }
        let existing = st
            .grounded
            .iter()
            .find(|g| g.name == resolved_name)
            .cloned();
        let g_new = match &existing {
            Some(g) => g.clone(),
            None => GroundedCarrier {
                name: resolved_name,
                clause_index: idx,
                raw_clause: c_raw.clone(),
                props: resolved_props,
            },
        };
        add_unique_carrier(&mut st.carriers, ca);
        st.active_carrier = Some(g_new.clone());
        if existing.is_none() {
            st.grounded.push(g_new);
        }
    }

    for b in b0s {
        add_unique_carrier(
            &mut st.carriers,
            CarrierAtom {
                name: String::from(b),
                kind: AtomKind::B0Dynamic,
                stratum: String::from("S1"),
                props: vec![String::from("b0_operator")],
                clause_index: idx,
            },
        );
    }

    for w in &anons {
        let ca = CarrierAtom {
            name: w.clone(),
            kind: AtomKind::AnonCarrier,
            stratum: String::from("S1"),
            props: vec![String::from("unregistered_carrier")],
            clause_index: idx,
        };
        let g_new = GroundedCarrier {
            name: w.clone(),
            clause_index: idx,
            raw_clause: c_raw.clone(),
            props: vec![String::from("unregistered_carrier")],
        };
        let d = AbducedDebt {
            slot: format!("?体_{w}"),
            kind: DebtKind::AnonCarrier,
            stratum: String::from("S1"),
            prompt: format!("未预登记实体 `{w}` 需补足承载/物理条件"),
            clause_index: idx,
        };
        add_unique_carrier(&mut st.carriers, ca);
        add_unique_debt(&mut st.debts, d);
        st.grounded.push(g_new.clone());
        push_unique_str(&mut st.li_s1, format!("?体_{w}"));
        if st.active_carrier.is_none() {
            st.active_carrier = Some(g_new);
        }
    }

    // 6. Agent detection
    if contains_str(&c_norm, "登危崖") || contains_str(&c_norm, "登") {
        st.active_agent = Some((String::from("登崖者"), idx, c_raw.clone()));
    } else if contains_any_str(
        &c_norm,
        &["君子", "君", "圣人", "贤者", "渔者", "人", "我", "士", "匠", "师"],
    ) {
        let ag_name = if contains_str(&c_norm, "君子") {
            "君子"
        } else if contains_str(&c_norm, "君") {
            "君"
        } else {
            "行者"
        };
        st.active_agent = Some((String::from(ag_name), idx, c_raw.clone()));
    }

    // 7. Anaphora (`之`) binding via activeCarrier (`NoErasure`)
    if contains_chars(&norm_cs, &['之']) && !contains_str(&c_norm, "慎之") {
        if let Some(g) = &st.active_carrier {
            add_unique_discharge(
                &mut st.discharged,
                DischargedWitness {
                    slot: format!("?指代_之@{idx}"),
                    value: g.name.clone(),
                    provenance_clause: g.clause_index,
                    provenance_text: g.raw_clause.clone(),
                    stratum: String::from("S1"),
                    rule: String::from("NoErasure.AnaphoraBind"),
                },
            );
        }
    }

    // 8. Dynamic Step Retirement (`退`: `StepRetired` + `Footprint` cascade without `⊥`)
    if let Some(&trig) = RETIRE_TRIGGERS.iter().find(|&&t| contains_str(&c_norm, t)) {
        if let Some(g) = st.active_carrier.clone() {
            if !g.props.iter().any(|p| p == "unregistered_carrier") {
                let retired_prop = if trig == "折翼" { "flying" } else { "intact" };
                let fp: Vec<String> = if trig == "折翼" {
                    vec![String::from("aerial_flight"), String::from("load_bearing")]
                } else {
                    vec![String::from("load_bearing"), String::from("grab_stable")]
                };
                let rs = RetiredStep {
                    clause_index: idx,
                    trigger: String::from(trig),
                    entity: g.name.clone(),
                    retired_prop: String::from(retired_prop),
                    footprint: fp,
                    post_state: String::new(),
                };
                let g_mid = retire_prop_from_carrier(retired_prop, &g);
                let g_updated = retire_prop_from_carrier("load_bearing", &g_mid);
                let rel_edge = RelationEdge {
                    clause_index: idx,
                    rel: ClauseRel::StepSeq,
                    source: g.name.clone(),
                    target: format!("退({trig}:{retired_prop})"),
                    polarity: String::from("neg"),
                    note: String::from("L2b 退: StepRetired + Footprint 级联退场，无静态 ⊥"),
                };
                st.active_carrier = Some(g_updated.clone());
                for x in &mut st.grounded {
                    if x.name == g.name {
                        *x = g_updated.clone();
                    }
                }
                push_unique_str(&mut st.retired_names, g.name);
                st.retired_steps.push(rs);
                st.relations.push(rel_edge);
            }
        }
    }

    // Update postState of retired step if fall clause (`乃坠` / `落`) follows
    if !st.retired_steps.is_empty() && FALL_MARKERS.iter().any(|&f| contains_str(&c_norm, f)) {
        for r in &mut st.retired_steps {
            if r.post_state.is_empty() {
                r.post_state = c_norm.clone();
            }
        }
        st.relations.push(RelationEdge {
            clause_index: idx,
            rel: ClauseRel::StepSeq,
            source: String::from("退后态"),
            target: c_norm.clone(),
            polarity: String::from("neg"),
            note: String::from("StepReach -> 坠落终态"),
        });
    }

    // 9. Pattern (a): Same-carrier bipolar split (`P1 观与盲`, e.g. `水能载舟，亦能覆舟`)
    if let Some((lhs_raw, op_str)) = extract_modal_action(&c_norm) {
        let lhs_chars: Vec<char> = lhs_raw.chars().collect();
        let clean_lhs_cs = trim_chars(&strip_many(
            &lhs_chars,
            &[
                "亦", "又", "而", "反", "且", "故", "则", "乃", "不", "非", "无", "莫", "未", "弗",
            ],
        ));
        let clean_lhs = chars_to_string(&clean_lhs_cs);
        let explicit_c: Option<String> = if !clean_lhs.is_empty() {
            match match_seed_entities(&clean_lhs).first() {
                Some(s) => Some(String::from(s.name)),
                None => Some(clean_lhs),
            }
        } else {
            st.modal_branches.first().map(|mb| mb.carrier.clone())
        };
        if let Some(carrier_name) = explicit_c {
            let pol = if neg { "neg" } else { "pos" };
            let prev_match = st
                .modal_branches
                .iter()
                .find(|mb| mb.carrier == carrier_name && (mb.op != op_str || mb.polarity != pol))
                .cloned();
            st.modal_branches.push(ModalBranch {
                _clause_index: idx,
                carrier: carrier_name.clone(),
                op: op_str.clone(),
                polarity: String::from(pol),
            });
            match prev_match {
                Some(pm) => {
                    let slot_str = format!("?境_分化条件({carrier_name}: {} vs {op_str})", pm.op);
                    st.relations.push(RelationEdge {
                        clause_index: idx,
                        rel: ClauseRel::CoBranch,
                        source: carrier_name.clone(),
                        target: format!("{} vs {op_str}", pm.op),
                        polarity: String::from("split"),
                        note: String::from("P1 观与盲: 同载体双支分裂 (FiberSplit -> QueV)"),
                    });
                    add_unique_debt(
                        &mut st.debts,
                        AbducedDebt {
                            slot: slot_str,
                            kind: DebtKind::PolaritySplit,
                            stratum: String::from("S1"),
                            prompt: format!(
                                "同载体 `{carrier_name}` 在不同境界下分裂出对立效应 (`{}` vs `{op_str}`)",
                                pm.op
                            ),
                            clause_index: idx,
                        },
                    );
                }
                None => {
                    st.relations.push(RelationEdge {
                        clause_index: idx,
                        rel: ClauseRel::ModalCan,
                        source: carrier_name,
                        target: op_str,
                        polarity: String::from(pol),
                        note: String::from("能/可模态支"),
                    });
                }
            }
        }
    }

    // 10. Pattern (b): Depletion + temporal step -> exhaustion (`P2 存与耗`)
    let has_drain = DRAIN_CHARS.iter().any(|&dc| norm_cs.contains(&dc));
    if has_drain {
        let dep_c = if let Some(s) = seeds.first() {
            String::from(s.name)
        } else if let Some(a) = anons.first() {
            a.clone()
        } else if let Some(g) = &st.active_carrier {
            g.name.clone()
        } else {
            String::from("蓄体")
        };
        st.depletion = Some((idx, dep_c));
    }
    if let Some((d_idx, ref dep_c)) = st.depletion {
        let has_temp = TEMPORAL_STEP_WORDS.iter().any(|&tw| contains_str(&c_norm, tw));
        let has_exh = EXHAUSTION_MARKERS.iter().any(|&ew| contains_str(&c_norm, ew));
        if idx > d_idx && has_temp && has_exh {
            let slot_str = format!("?补_外源回复({dep_c})");
            st.relations.push(RelationEdge {
                clause_index: idx,
                rel: ClauseRel::StepSeq,
                source: dep_c.clone(),
                target: String::from("耗竭归零(无存)"),
                polarity: String::from("neg"),
                note: String::from("P2 存与耗: 竭取 + 时间步推演 -> 耗竭骨架"),
            });
            add_unique_debt(
                &mut st.debts,
                AbducedDebt {
                    slot: slot_str,
                    kind: DebtKind::Replenishment,
                    stratum: String::from("S1"),
                    prompt: format!(
                        "P2 存与耗: 对 `{dep_c}` 的竭取在时间步后归零，需外源回复/休养条件"
                    ),
                    clause_index: idx,
                },
            );
        }
    }

    // 11. Pattern (c): Conditional / sequential refinement (`则/乃/故/而后`) + cross-clause `NoErasure` discharge
    let is_fall_post = !st.retired_steps.is_empty() && FALL_MARKERS.iter().any(|&f| contains_str(&c_norm, f));
    if !is_fall_post {
        if let Some((conn, ante_raw, cons, c_rel)) = split_connector(&c_norm) {
            let ante = if ante_raw.is_empty() {
                st.prev_clause_norm
                    .clone()
                    .unwrap_or_else(|| String::from("前境"))
            } else {
                ante_raw
            };
            let pol = if neg { "neg" } else { "pos" };
            let target_str = if cons.is_empty() {
                String::from("续态")
            } else {
                cons.clone()
            };
            st.relations.push(RelationEdge {
                clause_index: idx,
                rel: c_rel,
                source: ante.clone(),
                target: target_str,
                polarity: String::from(pol),
                note: format!("组合算子 `{conn}` 导出关系"),
            });
            let cons_chars: Vec<char> = cons.chars().collect();
            let is_grab_stable = contains_str(&ante, "抓")
                && contains_chars(&strip_substr(&cons_chars, &wen_pat), &['稳'])
                && !neg;
            if is_grab_stable {
                match &st.active_agent {
                    Some((ag, ag_idx, ag_raw)) => {
                        add_unique_discharge(
                            &mut st.discharged,
                            DischargedWitness {
                                slot: String::from("?己"),
                                value: ag.clone(),
                                provenance_clause: *ag_idx,
                                provenance_text: ag_raw.clone(),
                                stratum: String::from("S1"),
                                rule: String::from("NoErasure.AgentContext"),
                            },
                        );
                    }
                    None => {
                        add_unique_debt(
                            &mut st.debts,
                            AbducedDebt {
                                slot: String::from("?己"),
                                kind: DebtKind::Role,
                                stratum: String::from("S1"),
                                prompt: String::from("施事主体 `?己` 缺省"),
                                clause_index: idx,
                            },
                        );
                    }
                }
                match &st.active_carrier {
                    Some(g) => {
                        if g.props.iter().any(|p| p == "not_load_bearing")
                            || st.retired_names.contains(&g.name)
                        {
                            st.conflicts.push(ConflictRecord {
                                kind: Verdict::BotFalse,
                                clause_index: idx,
                                entity: g.name.clone(),
                                law: String::from("LightFlyingNode -> NotLoadBearingAnchor"),
                                detail: format!(
                                    "实体 `{}` 不满足承重锚定，`抓则稳` 被 S1 结构律证伪 (⊥)",
                                    g.name
                                ),
                            });
                        } else if g.props.iter().any(|p| p == "anchored")
                            && g.props.iter().any(|p| p == "load_bearing")
                            && g.props.iter().any(|p| p == "intact")
                        {
                            let ws1 = [
                                DischargedWitness {
                                    slot: String::from("?体"),
                                    value: g.name.clone(),
                                    provenance_clause: g.clause_index,
                                    provenance_text: g.raw_clause.clone(),
                                    stratum: String::from("S1"),
                                    rule: String::from("NoErasure.CarrierGrounding"),
                                },
                                DischargedWitness {
                                    slot: String::from("anchored"),
                                    value: format!("{}.anchored=true", g.name),
                                    provenance_clause: g.clause_index,
                                    provenance_text: g.raw_clause.clone(),
                                    stratum: String::from("S1"),
                                    rule: String::from("NoErasure.S1StructProp"),
                                },
                                DischargedWitness {
                                    slot: String::from("load_bearing"),
                                    value: format!("{}.load_bearing=true", g.name),
                                    provenance_clause: g.clause_index,
                                    provenance_text: g.raw_clause.clone(),
                                    stratum: String::from("S1"),
                                    rule: String::from("NoErasure.S1StructProp"),
                                },
                                DischargedWitness {
                                    slot: String::from("intact"),
                                    value: format!("{}.intact=true", g.name),
                                    provenance_clause: g.clause_index,
                                    provenance_text: g.raw_clause.clone(),
                                    stratum: String::from("S1"),
                                    rule: String::from("NoErasure.S1StructProp"),
                                },
                                DischargedWitness {
                                    slot: String::from("?境_桥接条件(抓 -> 稳)"),
                                    value: format!("via {} [S1 intact]", g.name),
                                    provenance_clause: g.clause_index,
                                    provenance_text: g.raw_clause.clone(),
                                    stratum: String::from("S1"),
                                    rule: String::from("NoErasure.BridgeGrounded"),
                                },
                            ];
                            for w in ws1 {
                                add_unique_discharge(&mut st.discharged, w);
                            }
                        } else {
                            let g_name = g.name.clone();
                            let g_cidx = g.clause_index;
                            let g_raw = g.raw_clause.clone();
                            add_unique_discharge(
                                &mut st.discharged,
                                DischargedWitness {
                                    slot: String::from("?体"),
                                    value: g_name.clone(),
                                    provenance_clause: g_cidx,
                                    provenance_text: g_raw,
                                    stratum: String::from("S1"),
                                    rule: String::from("NoErasure.CarrierGrounding"),
                                },
                            );
                            let ds = [
                                AbducedDebt {
                                    slot: String::from("anchored"),
                                    kind: DebtKind::Role,
                                    stratum: String::from("S1"),
                                    prompt: format!("需确认 `{g_name}` 已锚定 (anchored)"),
                                    clause_index: idx,
                                },
                                AbducedDebt {
                                    slot: String::from("load_bearing"),
                                    kind: DebtKind::Role,
                                    stratum: String::from("S1"),
                                    prompt: format!("需确认 `{g_name}` 可承重 (load_bearing)"),
                                    clause_index: idx,
                                },
                                AbducedDebt {
                                    slot: String::from("intact"),
                                    kind: DebtKind::Role,
                                    stratum: String::from("S1"),
                                    prompt: format!("需确认 `{g_name}` 未损毁 (intact)"),
                                    clause_index: idx,
                                },
                                AbducedDebt {
                                    slot: String::from("?境_桥接条件(抓 -> 稳)"),
                                    kind: DebtKind::Bridge,
                                    stratum: String::from("S1"),
                                    prompt: format!("需补足 `{ante}` 到 `{cons}` 之物理桥接条件"),
                                    clause_index: idx,
                                },
                            ];
                            for d in ds {
                                add_unique_debt(&mut st.debts, d);
                            }
                        }
                    }
                    None => {
                        let ds = [
                            AbducedDebt {
                                slot: String::from("?体"),
                                kind: DebtKind::Role,
                                stratum: String::from("S1"),
                                prompt: String::from("受事载体 `?体` 缺省（抓之对象未见）"),
                                clause_index: idx,
                            },
                            AbducedDebt {
                                slot: String::from("anchored"),
                                kind: DebtKind::Role,
                                stratum: String::from("S1"),
                                prompt: String::from("需锚定前提 (anchored)"),
                                clause_index: idx,
                            },
                            AbducedDebt {
                                slot: String::from("load_bearing"),
                                kind: DebtKind::Role,
                                stratum: String::from("S1"),
                                prompt: String::from("需承重前提 (load_bearing)"),
                                clause_index: idx,
                            },
                            AbducedDebt {
                                slot: String::from("intact"),
                                kind: DebtKind::Role,
                                stratum: String::from("S1"),
                                prompt: String::from("需完好前提 (intact)"),
                                clause_index: idx,
                            },
                            AbducedDebt {
                                slot: String::from("?境_桥接条件(抓 -> 稳)"),
                                kind: DebtKind::Bridge,
                                stratum: String::from("S1"),
                                prompt: String::from("需补足 `抓` 到 `稳` 之物理承载条件"),
                                clause_index: idx,
                            },
                        ];
                        for d in ds {
                            add_unique_debt(&mut st.debts, d);
                        }
                    }
                }
            } else {
                match &st.active_agent {
                    Some((ag, ag_idx, ag_raw)) => {
                        add_unique_discharge(
                            &mut st.discharged,
                            DischargedWitness {
                                slot: String::from("?己"),
                                value: ag.clone(),
                                provenance_clause: *ag_idx,
                                provenance_text: ag_raw.clone(),
                                stratum: String::from("S1"),
                                rule: String::from("NoErasure.AgentContext"),
                            },
                        );
                    }
                    None => {
                        add_unique_debt(
                            &mut st.debts,
                            AbducedDebt {
                                slot: String::from("?己"),
                                kind: DebtKind::Role,
                                stratum: String::from("S1"),
                                prompt: String::from("施事主体 `?己` 缺省"),
                                clause_index: idx,
                            },
                        );
                    }
                }
                let bridge_slot = format!("?境_桥接条件({ante} -> {cons})");
                if !anons.is_empty() {
                    add_unique_debt(
                        &mut st.debts,
                        AbducedDebt {
                            slot: bridge_slot,
                            kind: DebtKind::Bridge,
                            stratum: String::from("S1"),
                            prompt: format!("需补足 `{ante}` 至 `{cons}` 成立之边界条件"),
                            clause_index: idx,
                        },
                    );
                } else if let Some(g) = &st.active_carrier {
                    if g.props.iter().any(|p| p == "anchored")
                        && g.props.iter().any(|p| p == "load_bearing")
                        && g.props.iter().any(|p| p == "intact")
                        && !neg
                    {
                        add_unique_discharge(
                            &mut st.discharged,
                            DischargedWitness {
                                slot: bridge_slot,
                                value: format!("via {}", g.name),
                                provenance_clause: g.clause_index,
                                provenance_text: g.raw_clause.clone(),
                                stratum: String::from("S1"),
                                rule: String::from("NoErasure.BridgeGrounded"),
                            },
                        );
                    } else {
                        add_unique_debt(
                            &mut st.debts,
                            AbducedDebt {
                                slot: bridge_slot,
                                kind: DebtKind::Bridge,
                                stratum: String::from("S1"),
                                prompt: format!("需补足 `{ante}` 至 `{cons}` 成立之边界条件"),
                                clause_index: idx,
                            },
                        );
                    }
                } else {
                    add_unique_debt(
                        &mut st.debts,
                        AbducedDebt {
                            slot: bridge_slot,
                            kind: DebtKind::Bridge,
                            stratum: String::from("S1"),
                            prompt: format!("需补足 `{ante}` 至 `{cons}` 成立之边界条件"),
                            clause_index: idx,
                        },
                    );
                }
            }
        }
    }

    st.prev_clause_norm = Some(c_norm.clone());
    let mut clause_carriers_raw = Vec::with_capacity(seed_names.len() + anons.len() + clause_idioms.len());
    clause_carriers_raw.extend(seed_names);
    clause_carriers_raw.extend(anons);
    clause_carriers_raw.extend(clause_idioms);
    let clause_carriers = dedup_strs(clause_carriers_raw);

    ClauseRecord {
        index: idx,
        raw: c_raw,
        normalized: c_norm,
        negated: neg,
        rel,
        carriers: clause_carriers,
        ops,
    }
}

// --- 7. Top-Level abduce_with_context & abduce_text ---

fn check_fw1(all_norm: &str) -> bool {
    let has_fin = FW1_FINITE_TRIGGERS.iter().any(|&t| contains_str(all_norm, t));
    let has_etr = FW1_ETERNAL_TRIGGERS.iter().any(|&t| contains_str(all_norm, t));
    has_fin && has_etr
}

pub fn abduce_with_context(context: &str, text: &str) -> WorkingSituation {
    let ctx_clauses = segment_raw_clauses(context);
    let txt_clauses = segment_raw_clauses(text);
    let mut all_raw_clauses = Vec::with_capacity(ctx_clauses.len() + txt_clauses.len());
    all_raw_clauses.extend(ctx_clauses);
    all_raw_clauses.extend(txt_clauses);

    let norm_txt = norm0_string(text);
    let norm_ctx = norm0_string(context);
    let all_norm = if norm_ctx.is_empty() {
        norm_txt.clone()
    } else {
        format!("{norm_ctx}。{norm_txt}")
    };

    let idioms_protected: Vec<String> = ATOMIC_IDIOMS
        .iter()
        .filter(|&&idm| contains_str(&all_norm, idm))
        .map(|&s| String::from(s))
        .collect();
    let has_ru = all_norm.contains('如');
    let unmapped_yet = if has_ru {
        vec![String::from("如")]
    } else {
        Vec::new()
    };
    let fw1_blocked = check_fw1(&all_norm);

    let mut st = AbduceState::default();
    if fw1_blocked {
        st.yan_s2.push(String::from("FW1(有限→永恒被阻)"));
        st.debts.push(AbducedDebt {
            slot: String::from("?fw1_finite_to_eternal"),
            kind: DebtKind::FinitePrefix,
            stratum: String::from("S2"),
            prompt: String::from("验 ⊭ (FW1): 有限过去/已测样本永不能签发永恒必然证书 (NEVER_CERTIFIED_BY_FINITE_LOGS)"),
            clause_index: 0,
        });
    }

    let mut clause_recs = Vec::with_capacity(all_raw_clauses.len());
    for (idx, raw_cs) in all_raw_clauses.iter().enumerate() {
        let rec = step_one_clause(&all_norm, &mut st, idx, raw_cs);
        clause_recs.push(rec);
    }

    let mode0 = Mode::Li(0);
    let mode1 = if !st.yan_s2.is_empty() || fw1_blocked || has_ru {
        mode0.join(Mode::Yan)
    } else {
        mode0
    };
    let mode2 = if !st.yuan_s3.is_empty() {
        mode1.join(Mode::Yuan)
    } else {
        mode1
    };
    let final_mode = if !st.du_u.is_empty() {
        mode2.join(Mode::Du)
    } else {
        mode2
    };

    let has_unpruned_fork = st.meta_forks.iter().any(|mf| mf.pruned_to.is_none());
    let has_negated = clause_recs.iter().any(|c| c.negated);
    let has_semantic_content = !st.carriers.is_empty()
        || !st.relations.is_empty()
        || !st.yuan_s3.is_empty()
        || !st.du_u.is_empty()
        || has_ru
        || fw1_blocked;
    let has_pred_or_witness = !st.relations.is_empty() || !st.discharged.is_empty();
    let needs_pred_debt = !clause_recs.is_empty() && has_semantic_content && !has_pred_or_witness;
    if needs_pred_debt && st.debts.is_empty() {
        st.debts.push(AbducedDebt {
            slot: String::from("?pred_missing"),
            kind: DebtKind::Role,
            stratum: String::from("S1"),
            prompt: String::from("仅有载体而缺少谓词/关系见证，不能封存为定 (DingV)"),
            clause_index: 0,
        });
    }

    let mut seal_blockers = Vec::new();
    if clause_recs.is_empty() {
        seal_blockers.push(String::from("empty_input"));
    }
    if !clause_recs.is_empty() && !has_semantic_content {
        seal_blockers.push(String::from("no_semantic_carriers"));
    }
    if needs_pred_debt {
        seal_blockers.push(String::from("missing_predicate_or_relation"));
    }
    if !st.conflicts.is_empty() {
        seal_blockers.push(String::from("static_conflict"));
    }
    if !st.retired_steps.is_empty() {
        seal_blockers.push(String::from("step_retired"));
    }
    if !st.du_u.is_empty() {
        seal_blockers.push(String::from("isolated_reading:U"));
    }
    if !st.yuan_s3.is_empty() {
        seal_blockers.push(String::from("normative_s3_wall:独⊭"));
    }
    if fw1_blocked {
        seal_blockers.push(String::from("fw1_finite_cannot_certify_eternal:验⊭"));
    }
    if has_ru {
        seal_blockers.push(String::from("unmapped_yet:如"));
    }
    if !st.debts.is_empty() {
        seal_blockers.push(String::from("open_debts"));
    }
    if has_unpruned_fork {
        seal_blockers.push(String::from("open_meta_fork:当"));
    }
    if has_negated {
        seal_blockers.push(String::from("negated_clause_blocks_positive_seal"));
    }

    let sealable = !clause_recs.is_empty()
        && has_semantic_content
        && has_pred_or_witness
        && final_mode == Mode::Li(0)
        && !fw1_blocked
        && !has_ru
        && st.conflicts.is_empty()
        && st.retired_steps.is_empty()
        && st.debts.is_empty()
        && !has_unpruned_fork
        && !has_negated;

    let (verdict, verdict_reason) = if clause_recs.is_empty() || !has_semantic_content {
        (
            Verdict::BotConflict,
            String::from("输入为空或不含有效文理载体 (EmptyV)"),
        )
    } else if !st.conflicts.is_empty() {
        (
            Verdict::BotFalse,
            String::from("命中 S1 结构律反例冲突，前提被证伪 (FalseV)"),
        )
    } else if !st.retired_steps.is_empty() {
        (
            Verdict::Tui,
            String::from("动态步骤触发属性退场 (StepRetired / 退)，依 Footprint 级联退场而无静态 ⊥"),
        )
    } else if !st.debts.is_empty()
        || has_unpruned_fork
        || has_negated
        || !has_pred_or_witness
        || final_mode != Mode::Li(0)
    {
        (
            Verdict::Que,
            String::from("尚有未核销缺口 / 境界壁垒 / 缺少谓词关系或歧义分叉，保持为 缺 (QueV)"),
        )
    } else {
        (
            Verdict::Ding,
            String::from("全部隐含前提已跨句核销且位于洁净 S1 境域，信息未擦除 (DingV)"),
        )
    };

    let info_preserved = st
        .discharged
        .iter()
        .all(|w| !w.provenance_text.is_empty())
        && st
            .retired_steps
            .iter()
            .all(|r| !r.entity.is_empty() && !r.retired_prop.is_empty())
        && if has_ru {
            unmapped_yet == [String::from("如")]
        } else {
            true
        };

    WorkingSituation {
        raw_text: String::from(text),
        context_text: String::from(context),
        normalized_text: norm_txt,
        clauses: clause_recs,
        verdict,
        verdict_reason,
        mode: final_mode,
        sealable,
        seal_blockers,
        information_preserved: info_preserved,
        carriers: st.carriers,
        relations: st.relations,
        discharged_witnesses: st.discharged,
        open_debts: st.debts,
        meta_forks: st.meta_forks,
        retired_steps: st.retired_steps,
        conflicts: st.conflicts,
        mode_split: ModeSplit {
            li_s1: st.li_s1,
            yan_s2: st.yan_s2,
            yuan_s3: st.yuan_s3,
            du_u: st.du_u,
        },
        idioms_protected,
        unmapped_yet,
        fw1_finite_eternal_blocked: fw1_blocked,
    }
}

pub fn abduce_text(text: &str) -> WorkingSituation {
    abduce_with_context("", text)
}

pub fn execute_wenli_abduce_op(v: &Value) -> Result<Value, Diagnostic> {
    if v.as_object().is_none() {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            "Op 17 input must be a JSON object",
        ));
    }
    if let Some(sv) = v.get("schema_version") {
        match sv.as_str() {
            Some(WENLI_ABDUCE_SCHEMA_VERSION) => {}
            Some(other) => {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("Unsupported schema_version `{other}` (expected `{WENLI_ABDUCE_SCHEMA_VERSION}`)"),
                ));
            }
            None => {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    "`schema_version` must be a string",
                ));
            }
        }
    }
    let text = match v.get("text") {
        Some(val) => val.as_str().ok_or_else(|| {
            Diagnostic::err("E-CGG-SYNTAX", "`text` field must be a string")
        })?,
        None => {
            return Err(Diagnostic::err("E-CGG-SYNTAX", "Missing `text` field"));
        }
    };
    let context = match v.get("context") {
        None | Some(Value::Null) => "",
        Some(val) => val.as_str().ok_or_else(|| {
            Diagnostic::err("E-CGG-SYNTAX", "`context` field must be a string")
        })?,
    };
    Ok(abduce_with_context(context, text).to_json())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn norm0_preserves_ru_and_converts_trad() {
        assert_eq!(norm0_string("假如抓則穩當"), "假如抓则稳当");
        assert_eq!(norm0_string("當體讀與無為"), "当体读与无为");
    }

    #[test]
    fn grab_stable_abduces_and_discharges_with_context() {
        let q = abduce_text("抓则稳");
        assert_eq!(q.verdict, Verdict::Que);
        assert!(!q.sealable);
        assert!(q.open_debts.iter().any(|d| d.slot == "?己"));
        assert!(q.open_debts.iter().any(|d| d.slot == "?体"));

        let d = abduce_text("登危崖，见铁索，抓则稳");
        assert_eq!(d.verdict, Verdict::Ding);
        assert!(d.sealable);
        assert!(d.open_debts.is_empty());
        assert!(d.discharged_witnesses.iter().any(|w| w.slot == "?己" && w.value == "登崖者"));
        assert!(d.discharged_witnesses.iter().any(|w| w.slot == "?体" && w.value == "铁索"));

        let ctx_d = abduce_with_context("登危崖，见铁索", "抓则稳");
        assert_eq!(ctx_d.verdict, Verdict::Ding);
        assert!(ctx_d.sealable);
        assert_eq!(ctx_d.raw_text, "抓则稳");
        assert_eq!(ctx_d.context_text, "登危崖，见铁索");
    }

    #[test]
    fn four_walls_and_dynamics_match_laws() {
        let f = abduce_text("见飞鸟，抓则稳");
        assert_eq!(f.verdict, Verdict::BotFalse);
        assert!(!f.sealable);

        let tui = abduce_text("见铁索，抓之，索断，乃坠");
        assert_eq!(tui.verdict, Verdict::Tui);
        assert!(!tui.sealable);
        assert_eq!(tui.retired_steps.len(), 1);
        assert_eq!(tui.retired_steps[0].entity, "铁索");
        assert_eq!(tui.retired_steps[0].post_state, "乃坠");

        let ru = abduce_text("假如抓则稳");
        assert_eq!(ru.mode, Mode::Yan);
        assert_eq!(ru.unmapped_yet, vec![String::from("如")]);
        assert!(!ru.sealable);

        let s3 = abduce_text("天行健，君子以自强不息");
        assert_eq!(s3.mode, Mode::Yuan);
        assert!(!s3.sealable);
        assert!(s3.idioms_protected.contains(&String::from("君子")));
        assert!(s3.idioms_protected.contains(&String::from("自强不息")));

        let fw1 = abduce_text("昨验皆稳，故永恒稳");
        assert!(fw1.fw1_finite_eternal_blocked);
        assert!(!fw1.sealable);

        let empty = abduce_text(" ，。 ");
        assert_eq!(empty.verdict, Verdict::BotConflict);

        let ascii = abduce_text("hello world 123");
        assert_eq!(ascii.verdict, Verdict::BotConflict);
        assert!(!ascii.sealable);
        assert!(ascii.seal_blockers.contains(&String::from("no_semantic_carriers")));
    }

    #[test]
    fn bipolar_split_and_depletion_and_anon_carriers() {
        let p1 = abduce_text("水能载舟，亦能覆舟");
        assert_eq!(p1.verdict, Verdict::Que);
        assert!(p1.open_debts.iter().any(|d| d.kind == DebtKind::PolaritySplit));

        let p1_neg = abduce_text("水能载舟，亦不能覆舟");
        assert_eq!(p1_neg.verdict, Verdict::Que);
        assert!(p1_neg.open_debts.iter().any(|d| d.kind == DebtKind::PolaritySplit && d.slot.contains("水:")));
        assert!(!p1_neg.relations.iter().any(|r| r.source == "不"));

        let p2 = abduce_text("竭泽而渔，岂不获得，而明年无鱼");
        assert_eq!(p2.verdict, Verdict::Que);
        assert!(p2.open_debts.iter().any(|d| d.kind == DebtKind::Replenishment));
        assert!(p2.clauses.iter().all(|c| !c.negated || c.normalized != "岂不获得"));

        let anon = abduce_text("木朽则折");
        assert!(anon.open_debts.iter().any(|d| d.slot == "?体_木"));
        assert_eq!(anon.verdict, Verdict::Que);
        assert!(!anon.sealable);

        let wu = abduce_text("毋自欺也");
        assert_eq!(wu.mode, Mode::Yuan);
        assert!(!wu.sealable);

        let cjk = abduce_text("問：「若椽全自獨作舍者。」");
        assert!(cjk
            .carriers
            .iter()
            .all(|c| !c.name.contains('「') && !c.name.contains('」')));

        let tansuo = abduce_text("探索未知之理");
        assert!(!tansuo.carriers.iter().any(|c| c.name == "铁索" || c.name == "索"));
        assert!(!tansuo.sealable);

        let bare = abduce_text("铁索");
        assert_eq!(bare.verdict, Verdict::Que);
        assert!(!bare.sealable);
        assert!(bare.open_debts.iter().any(|d| d.slot == "?pred_missing"));

        let cws = abduce_text("此二我執麁故易斷");
        assert_ne!(cws.verdict, Verdict::Tui);
        assert!(!cws.sealable);
    }
}
