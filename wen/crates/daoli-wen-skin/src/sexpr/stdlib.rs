//! Pure embedded S-expression standard library (`STDLIB_SEXPR`).
//!
//! ZERO domain hardcoding in Rust: all variadic sugar (`箭`, `且`), alignment
//! concepts (`写闭`, `气隔切`, `负动`), and composite Stratum C audits (`闭环审`)
//! are defined purely via `(算 ...)` and bounded right-fold `(叠右 ...)`,
//! expanded through the exact same hygienic DAG expander used for user code.

/// Core Stratum B + Stratum C standard operators embedded in every `sexpr` compile
/// (when `SexprOptions::load_stdlib` is enabled).
pub const STDLIB_SEXPR: &str = r#";; ===== 标准算子库（纯算子定义，零 Rust 领域硬编码）=====

;; 1. 核域语法糖：变长箭 / 变长且 / 写闭 / 气隔切 / 负动
(算 (箭二 A B)
  :文式 "〔A〕 → 〔B〕"
  (凡 ([_ : A]) B))

(算 (箭 ts...)
  :文式 "〔ts〕"
  (叠右 箭二 ts))

(算 (且 ps...)
  :文式 "〔ps〕"
  (叠右 合 ps))

(算 (写闭 :点 V :边 E :源 W :标 v)
  :文式 "于〔点〕〔边〕，〔源〕写达〔标〕"
  (分命 (W v) (有 (函 ([p : V]) (合 (W p) (E p v))))))

(算 (气隔切 :名 名号 :点 V :边 E :源 W :锚 a)
  :文式 "气隔切〔名号〕：于〔点〕〔边〕隔〔源〕护〔锚〕"
  (型 名号 :返 理境
    (立护 ([护 : (箭 V 理境)]
           [锚在 : (护 a)]
           [离源 : (凡 ([v : V]) (箭 (W v) (非 (护 v))))]
           [逆闭 : (凡 ([v : V]) (箭 (护 v) (凡 ([u : V]) (箭 (E u v) (护 u)))))]))))

(算 (负动 :名 名号 :态 S :核 K :害 Bad)
  :文式 "负动〔名号〕：〔态〕经〔核〕坠〔害〕"
  (定 名号 ([s : S]) :返 理境
    (合 (K s) (Bad s))))

;; 2. 懂审复合算子（Stratum C，仅限顶层，禁入理项）
(算 (闭环审 :察 c :移 m :接 j :纤 f :择 z)
  :文式 "闭环审：察〔察〕移〔移〕接〔接〕纤〔纤〕择〔择〕"
  (组 c m j f z))
"#;
