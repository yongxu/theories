//! Self-bootstrapping `L₀` (`04c` 14 primitives + 4 walls, axioms = 0) and `《理经》` Layers 1–5 acyclic canon.

use alloc::collections::BTreeMap;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

pub const CANON_VERSION: &str = "04c-first-principles";

pub const S0_ATOMS: [&str; 14] = [
    "域", "化", "境", "合", "同", "非", "凡", "有",
    "动", "施", "迭", "量", "称", "愿",
];

pub const FOUR_WALLS: [&str; 4] = ["理", "验", "愿", "闻"];

pub const SCALE_SUBOPS: [&str; 4] = ["零", "益", "不逾", "一"];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StratumTag {
    S1,
    S2,
    S3,
    U,
}

impl StratumTag {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::S1 => "S1",
            Self::S2 => "S2",
            Self::S3 => "S3",
            Self::U => "U",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonDef {
    pub glyph: &'static str,
    pub layer: u8,
    pub rank: u8,
    pub stratum: StratumTag,
    pub deps: &'static [&'static str],
    pub expr: &'static str,
    pub s2_guard: &'static str,
}

pub const CANON_TABLE: &[CanonDef] = &[
    // Layer 0 (L0, 14 pure primitives, rank 0)
    CanonDef { glyph: "域", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Domain(域)", s2_guard: "" },
    CanonDef { glyph: "化", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Morph(f : A → B)", s2_guard: "" },
    CanonDef { glyph: "境", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Horizon(p : 里 → 表)", s2_guard: "" },
    CanonDef { glyph: "合", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.ProdAnd(×, ⟨,⟩, π₁, π₂, ∧)", s2_guard: "" },
    CanonDef { glyph: "同", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Eq(x = y)", s2_guard: "" },
    CanonDef { glyph: "非", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Not(¬P)", s2_guard: "" },
    CanonDef { glyph: "凡", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.PiV(∀ x:域, P(x) → Q(x))", s2_guard: "" },
    CanonDef { glyph: "有", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.SigmaV(∃ x:域, P(x))", s2_guard: "" },
    CanonDef { glyph: "动", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Step(R : S → S → Prop)", s2_guard: "" },
    CanonDef { glyph: "施", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Intervene(ch, doStep, WriteIso)", s2_guard: "" },
    CanonDef { glyph: "迭", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Fix(.lfp / .gfp)", s2_guard: "" },
    CanonDef { glyph: "量", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Scale(零, 益, 不逾)", s2_guard: "" },
    CanonDef { glyph: "称", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "S0.Quote(v < n, expr)", s2_guard: "" },
    CanonDef { glyph: "愿", layer: 0, rank: 0, stratum: StratumTag::S3, deps: &[], expr: "S0.ValStance(ModeBase.yuan)", s2_guard: "" },
    // Layer 1 (rank 1..3)
    CanonDef { glyph: "异", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["非", "同"], expr: "非(同(甲, 乙))", s2_guard: "" },
    CanonDef { glyph: "悖", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["非", "凡", "同"], expr: "非(凡实, 同(实, 实))", s2_guard: "" },
    CanonDef { glyph: "蕴", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["域", "化", "同"], expr: "域{实 | 同(化(实), 表)}", s2_guard: "" },
    CanonDef { glyph: "同蕴", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["化", "同"], expr: "同(化(甲), 化(乙))", s2_guard: "" },
    CanonDef { glyph: "闭蕴", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["蕴", "略"], expr: "略(蕴(表))", s2_guard: "" },
    CanonDef { glyph: "探蕴", layer: 1, rank: 2, stratum: StratumTag::S2, deps: &["境", "蕴"], expr: "RefinesView(境, 蕴(表))", s2_guard: "于当前探境成立" },
    CanonDef { glyph: "子", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["域", "境", "迭"], expr: "自闭合持久内生宏单元", s2_guard: "" },
    CanonDef { glyph: "元子", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["域", "境", "迭"], expr: "自闭合持久宏纤维单元", s2_guard: "" },
    CanonDef { glyph: "合子", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["元子", "合"], expr: "异蕴相合且非退化常值之大子", s2_guard: "" },
    CanonDef { glyph: "内蕴上透", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["裂蕴", "化"], expr: "p₁裂 ⇒ (p₂∘p₁)必裂 (静态不可屏蔽)", s2_guard: "" },
    CanonDef { glyph: "跨蕴合透", layer: 1, rank: 4, stratum: StratumTag::S1, deps: &["闭蕴", "合"], expr: "∀b, 闭蕴(p₁,b) ∧ 异命运(b₁,b₂) ∈ p₂⁻¹(c) ⇒ 裂蕴(p₂∘p₁,c)", s2_guard: "" },
    CanonDef { glyph: "动振荡屏蔽", layer: 2, rank: 4, stratum: StratumTag::S1, deps: &["动象", "闭蕴"], expr: "¬DynamicXiang(p₁) ∧ p₁振荡⊂p₂⁻¹(c) ⇒ DynamicXiang(p₂∘p₁)", s2_guard: "" },
    CanonDef { glyph: "析", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["境", "化", "凡", "同"], expr: "凡实, 同(他化(前境(实)), 后境(实))", s2_guard: "" },
    CanonDef { glyph: "空", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "非", "有"], expr: "非(有实 ∈ 蕴(表))", s2_guard: "" },
    CanonDef { glyph: "定", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "有", "凡", "合"], expr: "合(有实 ∈ 蕴(表), 凡实 ∈ 蕴(表), 然(实))", s2_guard: "" },
    CanonDef { glyph: "妄", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "有", "凡", "非", "合"], expr: "合(有实 ∈ 蕴(表), 凡实 ∈ 蕴(表), 非(然(实)))", s2_guard: "" },
    CanonDef { glyph: "缺", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "有", "非", "合"], expr: "合(有甲 ∈ 蕴(表).然(甲), 有乙 ∈ 蕴(表).非(然(乙)))", s2_guard: "" },
    CanonDef { glyph: "裂蕴", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["缺"], expr: "缺(蕴(表))", s2_guard: "" },
    CanonDef { glyph: "动裂", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "动", "有", "异", "合"], expr: "有甲乙, 合(同蕴(甲,乙), 异(化(动(甲)), 化(动(乙))))", s2_guard: "" },
    CanonDef { glyph: "略", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "凡"], expr: "凡甲乙, 若同蕴(甲,乙) 且 然(甲) 则 然(乙)", s2_guard: "" },
    CanonDef { glyph: "盲", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["缺", "有"], expr: "有表, 缺(蕴(表))", s2_guard: "" },
    CanonDef { glyph: "静裂", layer: 1, rank: 4, stratum: StratumTag::S1, deps: &["盲"], expr: "盲(化)", s2_guard: "" },
    // Layer 2 (rank 1..3)
    CanonDef { glyph: "群", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["域", "化", "合", "同"], expr: "群作于域(自同构群 G ↷ 域)", s2_guard: "" },
    CanonDef { glyph: "满", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["化", "凡", "有", "同"], expr: "凡表, 有实, 同(化(实), 表)", s2_guard: "" },
    CanonDef { glyph: "逆", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["化", "凡", "同", "合"], expr: "合(凡实 同(后(前(实)), 实), 凡表 同(前(后(表)), 表))", s2_guard: "" },
    CanonDef { glyph: "左逆", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["化", "凡", "同"], expr: "凡实, 同(后(前(实)), 实)", s2_guard: "" },
    CanonDef { glyph: "全逆", layer: 2, rank: 2, stratum: StratumTag::S1, deps: &["逆"], expr: "逆(前, 后)", s2_guard: "" },
    CanonDef { glyph: "属", layer: 2, rank: 2, stratum: StratumTag::S1, deps: &["同蕴", "凡", "同"], expr: "凡甲乙, 若同蕴(甲, 乙) 则 同(甲, 乙)", s2_guard: "" },
    CanonDef { glyph: "归", layer: 2, rank: 2, stratum: StratumTag::S1, deps: &["满", "同蕴", "凡", "合"], expr: "满(后) ∧ 凡甲乙(同蕴(后,甲,乙) ↔ 同蕴(前,甲,乙))", s2_guard: "" },
    CanonDef { glyph: "契", layer: 2, rank: 2, stratum: StratumTag::S1, deps: &["化", "逆", "有"], expr: "有他化, 逆(本化, 他化)", s2_guard: "" },
    CanonDef { glyph: "动契", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["契", "动", "域"], expr: "契(化) ∧ 保动(化)", s2_guard: "" },
    CanonDef { glyph: "象", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["略", "同蕴", "动", "施"], expr: "静象(略) ∨ 动象(动保同蕴) ∨ 施象(施保同蕴∧写隔离)", s2_guard: "" },
    CanonDef { glyph: "静象", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["略"], expr: "略(化)", s2_guard: "" },
    CanonDef { glyph: "动象", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["同蕴", "动", "凡"], expr: "凡甲乙, 若同蕴(甲,乙) 则 同蕴(动(甲),动(乙))", s2_guard: "" },
    CanonDef { glyph: "施象", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["同蕴", "施", "凡", "合"], expr: "凡道, 凡施保同蕴 ∧ 写隔离", s2_guard: "" },
    // Layer 3 (rank 1..4)
    CanonDef { glyph: "图册", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["合", "域"], expr: "合(覆境片, 项, 值, 覆, 容)", s2_guard: "" },
    CanonDef { glyph: "覆境", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["图册", "境"], expr: "覆(片, 境)", s2_guard: "" },
    CanonDef { glyph: "守", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["境", "动", "迭", "凡"], expr: "凡态 ∈ 迭.lfp(动, 初实), 然(域, 态)", s2_guard: "" },
    CanonDef { glyph: "退", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["动", "非", "境"], expr: "既证于前态, 经动而不复然, 卸前证入退账", s2_guard: "" },
    CanonDef { glyph: "止", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["施", "有", "凡", "同", "合"], expr: "有静机, 凡态, 同(施.channel(doStep(道,静机,态)), 施.channel(态)) ∧ 写隔离", s2_guard: "" },
    CanonDef { glyph: "器", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["域", "化", "动", "量", "凡"], expr: "具储·耗·补三量, 凡动, 不逾(益(后储, 耗), 益(前储, 补))", s2_guard: "" },
    CanonDef { glyph: "可续", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["动", "迭"], expr: "迭.gfp(可续步, 初态)", s2_guard: "" },
    CanonDef { glyph: "步传", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["图册", "凡", "合", "同"], expr: "合(覆(片,始), 覆(片,末), 凡化, 若容(片,化) 则 同(化(末), 值化(化(始))))", s2_guard: "" },
    CanonDef { glyph: "贯", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["图册", "凡", "有"], expr: "有全局化, 凡片, 凡项 ∈ 覆(片), 容(片, 全局化)", s2_guard: "" },
    CanonDef { glyph: "环贯", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["图册", "贯"], expr: "沿闭环步传无阻且存在全局截面", s2_guard: "" },
    CanonDef { glyph: "逾", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["量", "异", "合"], expr: "合(量.不逾(乙, 甲), 异(甲, 乙))", s2_guard: "" },
    CanonDef { glyph: "小", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["逾"], expr: "逾(乙, 甲)", s2_guard: "" },
    CanonDef { glyph: "阻", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["贯", "非"], expr: "非(贯(图册))", s2_guard: "" },
    CanonDef { glyph: "环阻", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["阻"], expr: "沿闭环无可贯截面之拓扑阻", s2_guard: "" },
    CanonDef { glyph: "戾", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["步传", "迭", "异", "凡"], expr: "沿闭环迭步传一周, 凡初值, 异(终值, 初值)", s2_guard: "" },
    CanonDef { glyph: "环戾", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["戾"], expr: "闭环全移和乐非平凡之戾", s2_guard: "" },
    CanonDef { glyph: "竭", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["器", "可续", "逾", "非", "合"], expr: "合(凡步补同于零, 定耗逾零) → 非(可续(初态))", s2_guard: "" },
    CanonDef { glyph: "余", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["器", "逾", "量", "有", "合"], expr: "有量 r, 合(逾(r, 零), 量.不逾(量.益(底线, r), 储))", s2_guard: "" },
    CanonDef { glyph: "有余", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["余"], expr: "余(器, 底线)", s2_guard: "" },
    CanonDef { glyph: "留白", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["余"], expr: "余(器, 底线)", s2_guard: "" },
    CanonDef { glyph: "凡戾必阻", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["戾", "阻", "悖"], expr: "若戾(图册)∧贯(图册) 则 悖", s2_guard: "" },
    // Layer 4 (rank 1..4) — Mohist 4 walls: 理 · 验 · 愿 · 闻
    CanonDef { glyph: "恒", layer: 4, rank: 1, stratum: StratumTag::S1, deps: &["化", "量", "凡"], expr: "凡步 ∈ 量, 然(域, 求值(轨, 步))", s2_guard: "" },
    CanonDef { glyph: "闻", layer: 4, rank: 1, stratum: StratumTag::U, deps: &["称"], expr: "U.Hearsay(未核外来输入，闻不入理)", s2_guard: "" },
    CanonDef { glyph: "验", layer: 4, rank: 3, stratum: StratumTag::S2, deps: &["境", "逾", "凡", "同"], expr: "立前境唯观小于定界之步以校轨", s2_guard: "前境限小于定界，不保界外" },
    CanonDef { glyph: "同格自称", layer: 4, rank: 2, stratum: StratumTag::S1, deps: &["称", "悖"], expr: "同格全映全移自称必悖", s2_guard: "" },
    CanonDef { glyph: "律不推愿", layer: 4, rank: 3, stratum: StratumTag::S1, deps: &["愿", "略", "缺", "悖"], expr: "纯律对愿立去愿之境, 独⊭", s2_guard: "" },
    CanonDef { glyph: "验不证恒", layer: 4, rank: 4, stratum: StratumTag::S2, deps: &["验", "恒", "盲", "悖"], expr: "前境盲于界外, 验⊭", s2_guard: "有限步观测永不证永恒安全" },
    // Layer 5 (rank 2..5) — Three-regime triad: 和 / 齐同 / 乱
    CanonDef { glyph: "武", layer: 5, rank: 2, stratum: StratumTag::S1, deps: &["止"], expr: "止(戈)", s2_guard: "" },
    CanonDef { glyph: "生命", layer: 5, rank: 3, stratum: StratumTag::S1, deps: &["器", "守", "逾"], expr: "合(开放之器, 守(底线之上储), 步补逾零)", s2_guard: "" },
    CanonDef { glyph: "齐同", layer: 5, rank: 4, stratum: StratumTag::S1, deps: &["余", "缺", "蕴", "异", "非"], expr: "合(多蕴异, 单粗化致缺, 非(余))", s2_guard: "" },
    CanonDef { glyph: "乱", layer: 5, rank: 4, stratum: StratumTag::S1, deps: &["缺", "阻", "竭"], expr: "合(破界散束, 图册多环阻戾, 器竭失守)", s2_guard: "" },
    CanonDef { glyph: "锁", layer: 5, rank: 4, stratum: StratumTag::S1, deps: &["盲", "可续", "守", "器", "非"], expr: "合(守(内境, 初态), 盲(内境, 可续), 非(可续(初态)))", s2_guard: "" },
    CanonDef { glyph: "和", layer: 5, rank: 5, stratum: StratumTag::S1, deps: &["齐同", "余", "逾", "器", "守", "止"], expr: "合(异蕴不齐同, 不逾(总耗, 总补), 守(底线, 共储), 有共余∧超余则止耦)", s2_guard: "" },
    CanonDef { glyph: "镜", layer: 5, rank: 5, stratum: StratumTag::S1, deps: &["齐同", "余", "缺", "定", "逾", "止", "愿", "称"], expr: "合(缺非妄定, 他愿写隔离, 称上不缩齐同, 超共余止增幅)", s2_guard: "" },
];

pub fn lookup_canon(glyph: &str) -> Option<&'static CanonDef> {
    let normalized = match glyph {
        "缕" => "蕴",
        "同缕" => "同蕴",
        "不越" => "不逾",
        _ => glyph,
    };
    CANON_TABLE.iter().find(|d| d.glyph == normalized)
}

pub fn is_s0_atom(glyph: &str) -> bool {
    S0_ATOMS.contains(&glyph)
}

pub fn is_registered_operator(glyph: &str) -> bool {
    lookup_canon(glyph).is_some()
        || SCALE_SUBOPS.contains(&glyph)
        || matches!(
            glyph,
            "蕴" | "闭蕴" | "异蕴" | "探蕴" | "子" | "元子" | "合子" | "活子" | "临" | "暂临" | "退临" | "临境" | "临文" | "理" | "不及"
        )
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CustomDefInfo {
    pub glyph: String,
    pub rank: u8,
    pub stratum: StratumTag,
    pub expr: String,
    pub deps: Vec<String>,
    pub s2_guard: String,
    pub guard_stripped: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnfoldTreeNode {
    pub glyph: String,
    pub rank: u8,
    pub stratum: StratumTag,
    pub expr: String,
    pub s2_guard: String,
    pub children: Vec<UnfoldTreeNode>,
}

pub fn unfold_glyph_tree(
    glyph: &str,
    depth: u8,
    simulate_shift: bool,
    custom_defs: &BTreeMap<String, CustomDefInfo>,
    visited: &mut Vec<String>,
) -> (UnfoldTreeNode, String) {
    if visited.iter().any(|v| v == glyph) {
        let node = UnfoldTreeNode {
            glyph: glyph.to_string(),
            rank: 0,
            stratum: StratumTag::S1,
            expr: String::from("E_CIRCULAR_DISCHARGE"),
            s2_guard: String::new(),
            children: Vec::new(),
        };
        return (node, String::from("E_CIRCULAR_DISCHARGE"));
    }

    if let Some(c) = custom_defs.get(glyph) {
        let mut s2_guard = c.s2_guard.clone();
        if simulate_shift && !s2_guard.is_empty() {
            s2_guard.push_str(" [移境重开]");
        }
        let mut children = Vec::new();
        let mut expanded = Vec::new();
        if depth > 0 {
            visited.push(glyph.to_string());
            for dep in &c.deps {
                let (ch, exp) = unfold_glyph_tree(dep, depth - 1, simulate_shift, custom_defs, visited);
                children.push(ch);
                expanded.push(exp);
            }
            visited.pop();
        }
        let expanded_s0 = if expanded.is_empty() {
            c.expr.clone()
        } else {
            alloc::format!("{} [展开: {}]", c.expr, expanded.join(" · "))
        };
        return (
            UnfoldTreeNode {
                glyph: glyph.to_string(),
                rank: c.rank,
                stratum: c.stratum,
                expr: c.expr.clone(),
                s2_guard,
                children,
            },
            expanded_s0,
        );
    }

    if let Some(def) = lookup_canon(glyph) {
        let mut s2_guard = String::from(def.s2_guard);
        if simulate_shift && !s2_guard.is_empty() {
            s2_guard.push_str(" [移境重开]");
        }
        let mut children = Vec::new();
        let mut expanded = Vec::new();
        if depth > 0 && !def.deps.is_empty() && !(def.stratum == StratumTag::S2 && simulate_shift) {
            visited.push(glyph.to_string());
            for &dep in def.deps {
                let (ch, exp) = unfold_glyph_tree(dep, depth - 1, simulate_shift, custom_defs, visited);
                children.push(ch);
                expanded.push(exp);
            }
            visited.pop();
        }
        let expanded_s0 = if expanded.is_empty() || def.rank == 0 {
            String::from(def.expr)
        } else {
            alloc::format!("{} [S₀展: {}]", def.expr, expanded.join(" ∧ "))
        };
        return (
            UnfoldTreeNode {
                glyph: glyph.to_string(),
                rank: def.rank,
                stratum: def.stratum,
                expr: String::from(def.expr),
                s2_guard,
                children,
            },
            expanded_s0,
        );
    }

    // Free open symbol (e.g. `戈`, unknown `磬`) stays unclassified (`U`), never promoted to `S1`.
    let node = UnfoldTreeNode {
        glyph: glyph.to_string(),
        rank: 0,
        stratum: StratumTag::U,
        expr: alloc::format!("FreeSym({})", glyph),
        s2_guard: String::new(),
        children: Vec::new(),
    };
    (node, alloc::format!("FreeSym({})", glyph))
}
