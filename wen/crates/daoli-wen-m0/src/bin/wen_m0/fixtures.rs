pub(crate) const BOOTSTRAP_LOGIC: &str =
    include_str!("../../../../../wen-native/00_c0_bootstrap.wenz");

pub(crate) const CLOSED_BAY_WENZ: &str = r#"
(子 CLOSED-BAY-BALANCE|"闭湾稳态"|"ClosedBayBalance"
(出 体 透 湾态|BayState 湾态归|BayState.rec (理) () : (型 零)
  (构 湾录|BayState.mk ([closed_ok : 然否] [non_harvest_drop : 然否]) : 湾态))
(出 用 透 闭湾守恒|closed_bay_ok (理) ([s : 湾态]) : 理境 :=
  (然真 (析 s : (函 ([_ : 湾态]) 然否) [湾录 (c d) => c])))
(出 律 藏 闭湾稳态律|closed_bay_balance_law (理) ([s : 湾态] [hc : (闭湾守恒 s)]) : (闭湾守恒 s) := hc)
)

(子 CLOSED-BAY-SAMPLES|"闭湾取证"|"ClosedBaySamples"
(出 用 立 蟹湾实|crab_bay_obs (验) () : 湾态)
(出 用 立 蟹湾闭假|crab_closed_premise (验) () : (闭湾守恒 蟹湾实))
)
"#;

pub(crate) const OPEN_BAY_EVOLVED_WENZ: &str = r#"
(子 OPEN-BAY-BALANCE|"开湾平衡"|"OpenBayBalance"
(出 体 透 开湾态|OpenBayState 开湾归|OpenBayState.rec (理) () : (型 零)
  (构 开湾录|OpenBayState.mk ([harvest_ok : 然否] [ext_loss : 然否]) : 开湾态))
(出 用 透 捕捞核|harvest_checked (理) ([x : 开湾态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 开湾态]) 然否) [开湾录 (h e) => h])))
(出 用 透 外损核|non_harvest_checked (理) ([x : 开湾态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 开湾态]) 然否) [开湾录 (h e) => e])))
(出 用 透 开湾平衡|open_bay_balanced (理) ([x : 开湾态]) : 理境 :=
  (合 (捕捞核 x) (外损核 x)))
(出 律 藏 开湾平衡律|open_bay_balance_law (理)
  ([x : 开湾态] [hh : (捕捞核 x)] [he : (外损核 x)]) : (开湾平衡 x) :=
  (合立 (捕捞核 x) (外损核 x) hh he))
)

(子 OPEN-BAY-SAMPLES|"开湾取证"|"OpenBaySamples"
(出 用 立 蟹开湾实|crab_open_obs (验) () : 开湾态)
(出 用 立 蟹捕捞证|crab_harvest_ev (验) () : (捕捞核 蟹开湾实))
(出 用 立 蟹外损证|crab_non_harvest_ev (验) () : (外损核 蟹开湾实))
)
"#;
