//! The hand-written part of the trunk -> native port, kept apart from the
//! converter so that nothing is a silent special case in its code.
//!
//! Three tables:
//! * [`ITEM_OVERRIDES`]: items the native stack cannot say as the trunk writes
//!   them. Each entry gives the item (its zh name), the native text that replaces
//!   the mechanical conversion, and why.
//! * [`UNIT_OVERRIDES`]: items moved out of their contract into a unit of their own.
//! * [`EXCLUDED_UNITS`]: units the native checker (or the skin in front of it)
//!   refuses, with the refused item and the error as observed. An excluded unit is
//!   left out of `wen/wen-native/` together with every unit that depends on it;
//!   the admission test checks that each one is still refused exactly so.

/// One item whose native text is written by hand.
pub struct ItemOverride {
    /// The item's zh name in the trunk.
    pub item: &'static str,
    /// Comment lines (without the leading `; `) printed above the native text,
    /// in place of the trunk's comment above the item.
    pub note: &'static [&'static str],
    /// The native declaration, verbatim.
    pub text: &'static str,
    /// Why the mechanical conversion cannot be used.
    pub why: &'static str,
}

/// Items moved into a unit of their own (placed right after the contract they
/// leave, or later if their citations require it).
pub struct UnitOverride {
    pub id: &'static str,
    pub zh: &'static str,
    pub en: &'static str,
    pub items: &'static [&'static str],
    pub why: &'static str,
}

/// A unit left out of the native corpus because admission refuses it.
pub struct ExcludedUnit {
    pub unit: &'static str,
    pub item: &'static str,
    pub error: &'static str,
    pub reason: &'static str,
}

pub const ITEM_OVERRIDES: &[ItemOverride] = &[
    ItemOverride {
        item: "四壁分层证",
        note: &[
            "四壁分层证 (hand-written override, tests/native_port/overrides.rs): the trunk's sentence,",
            "unchanged (it is 展隙's sentence). Only the trunk's stratum (格 2) and its proof wrapper",
            "(述 2 1 ...), which quoted 展隙 from stratum 1 into stratum 2, are dropped: the native stack",
            "has neither a per-item stratum nor Quote, so the proof cites 展隙 directly.",
        ],
        text: "(出 律 藏 四壁分层证|wall4_stratified_quote_witness [u v] (理)
  ([A : (型 u)] [B : (型 v)] [same : (箭 B B 理境)] [f : (箭 B B)]
   [hMoves : (全 ([b : B]) (非 (same b (f b))))]
   [psi : (箭 A A B)]) :
  (非 ((@ 有 (升 u)) A (函 ([a : A]) (全 ([x : A]) (same (psi a x) ((@ 展隙算 u v) A B f psi x)))))) :=
  ((@ 展隙 u v) A B same f hMoves psi))",
        why: "The trunk proves it with Quote (述 2 1 …) under (格 2); the native stack has neither Quote \
              nor a per-item stratum. The statement is the trunk's, verbatim; only (格 2) and the 述 \
              wrapper around the proof are dropped. What the stratum and the quotation recorded (that \
              the witness is read one stratum up) has no native form and is not restated.",
    },
    ItemOverride {
        item: "验录样",
        note: &[
            "验 specimen, now a real posit (hand-written override, tests/native_port/overrides.rs): the verdict",
            "one finite run of a monitor returned, recorded as observed. It stands on 验 without proof.",
        ],
        text: "(出 用 立 验录样|observed_verdict_specimen (验) () : 然否)",
        why: "Wen-Core has no posit form, so the trunk writes the specimen as a 立封 datum with the value \
              真然; the native stack has one (立 under a wall). The posited item has no value, so the \
              law cannot look inside it, which is what the seal stood for.",
    },
    ItemOverride {
        item: "愿向样",
        note: &[
            "愿 specimen, now a real posit (hand-written override, tests/native_port/overrides.rs): an evaluative",
            "target chosen as a stance (which Boolean outcomes count as acceptable). It stands on 愿.",
        ],
        text: "(出 用 立 愿向样|stance_target_specimen (愿) () : (箭 然否 理境))",
        why: "As 验录样: the trunk's 立封 datum (函 ([b : 然否]) ((@ 同 1) 然否 b 真然)) becomes a posit under \
              愿; the chosen target is no longer derivable from the corpus.",
    },
];

pub const UNIT_OVERRIDES: &[UnitOverride] = &[UnitOverride {
    id: "C2-FIREWALL-WALLED",
    zh: "二不推壁样",
    en: "Firewalls/WalledSpecimens",
    items: &["验录样", "验录二值样", "愿向样", "愿向样不推"],
    why: "The two walled specimens and the two small laws citing them (which inherit the walls) leave \
          C2-FIREWALL, whose remaining items are pure 理, so that the referee's fail-closed tests have \
          one unit that really stands on 验 and 愿.",
}];

pub const EXCLUDED_UNITS: &[ExcludedUnit] = &[];

/// What changed by name relative to the hand port this generator replaced
/// (wen/wen-native on main at 164d3edee0: 13 units, 187 items, 90 laws), so
/// that the old figures are not read as carried over item by item. None of it
/// is a conversion defect: the trunk is the source, and all of it is ported.
pub const HAND_PORT_DIFFERENCES: &[&str] = &[
    "乘换二|mul_two_comm (law, C2-GENESIS in the hand port) has no namesake: it is the special case m * 2 = 2 * m \
     of the trunk's 乘换|mul_comm, which 纯链幂界 now cites instead",
    "覆转|cover_transport (definition) has no namesake: the trunk's item is 然异或|bool_xor (the bridges now read \
     that name)",
    "然真|bool_is_true, 数非零谓|nat_is_succ and 数前|nat_pred were 内 (interior) in the hand port and are 出 here, \
     since the trunk marks no item interior",
    "覆全, 覆环, 环行定点, 纯链幂界 and the walls of 验不推常 and 独不推义 follow the trunk's text, which differs \
     from the hand port's",
    "四壁分层证 states the trunk's sentence (展隙's), not the hand port's restatement with a stratification half; \
     柱四壁分层证 and 全脊总契 are therefore the trunk's too",
];
