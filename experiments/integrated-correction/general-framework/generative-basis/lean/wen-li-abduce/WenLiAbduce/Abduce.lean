import WenLiAbduce.Syntax

set_option genInjectivity false

/-!
# WenLiAbduce.Abduce — Compositional Classical-Chinese Abducer (`0` axioms, `Init`-only)

Executable `abduceText : String → WorkingSituation` and `abduceWithContext : String → String → WorkingSituation`
operating over `List Char` for kernel-reducible proofs (`rfl`/`decide`) and 1:1 parity with `wenli_abduce.rs`.
-/

namespace WenLiAbduce

/-! ## 1. Low-Level `List Char` Utilities -/

def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, p :: ps => if h == p then startsWithChars hs ps else false

def containsCharsAux : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, pat =>
    if startsWithChars (h :: hs) pat then true else containsCharsAux hs pat

def containsChars (hay pat : List Char) : Bool :=
  containsCharsAux hay pat

def containsStr (hay pat : String) : Bool :=
  containsChars (strToChars hay) (strToChars pat)

def containsAnyChars (hay : List Char) (pats : List (List Char)) : Bool :=
  pats.any (fun p => containsChars hay p)

def elemChar (c : Char) : List Char → Bool
  | [] => false
  | x :: xs => if c == x then true else elemChar c xs

def splitAtFirstAux (pat : List Char) (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if startsWithChars (c :: cs) pat then
      some (acc.reverse, (c :: cs).drop pat.length)
    else
      splitAtFirstAux pat (c :: acc) cs

def splitAtFirst (hay pat : List Char) : Option (List Char × List Char) :=
  match pat with
  | [] => none
  | _ :: _ => splitAtFirstAux pat [] hay

def stripSubstrFuel : Nat → List Char → List Char → List Char
  | 0, hay, _ => hay
  | _, [], _ => []
  | fuel + 1, c :: cs, pat =>
    if pat.isEmpty then c :: cs
    else if startsWithChars (c :: cs) pat then
      stripSubstrFuel fuel ((c :: cs).drop pat.length) pat
    else
      c :: stripSubstrFuel fuel cs pat

def stripSubstr (hay pat : List Char) : List Char :=
  stripSubstrFuel (hay.length + 1) hay pat

def stripManyChars (hay : List Char) (pats : List (List Char)) : List Char :=
  pats.foldl stripSubstr hay

def dedupStrsAux (seen : List String) : List String → List String
  | [] => []
  | x :: xs => if seen.contains x then dedupStrsAux seen xs else x :: dedupStrsAux (x :: seen) xs

def dedupStrs (xs : List String) : List String :=
  dedupStrsAux [] xs

/-! ## 2. `Norm_0`: 1-to-1 Traditional → Simplified (NEVER mutating `如`) -/

def tradToSimpChar (c : Char) : Char :=
  if c == '如' then '如'
  else match c with
  | '當' => '当' | '體' => '体' | '讀' => '读' | '與' => '与' | '無' => '无'
  | '為' => '为' | '從' => '从' | '於' => '于' | '則' => '则' | '實' => '实'
  | '變' => '变' | '動' => '动' | '觀' => '观' | '離' => '离' | '復' => '复'
  | '續' => '续' | '斷' => '断' | '開' => '开' | '閉' => '闭' | '應' => '应'
  | '問' => '问' | '說' => '说' | '龜' => '龟' | '東' => '东' | '馬' => '马'
  | '眾' => '众' | '處' => '处' | '經' => '经' | '緯' => '纬' | '穩' => '稳'
  | '傷' => '伤' | '鳥' => '鸟' | '雛' => '雏' | '欄' => '栏' | '過' => '过'
  | '惡' => '恶' | '願' => '愿' | '驗' => '验' | '獨' => '独' | '鎖' => '锁'
  | '稱' => '称' | '鐵' => '铁' | '飛' => '飞' | '墜' => '坠' | '強' => '强'
  | '鶴' => '鹤' | '鵝' => '鹅' | '樹' => '树' | '鏈' => '链' | '萬' => '万'
  | '國' => '国' | '難' => '难' | '種' => '种' | '號' => '号' | '剛' => '刚'
  | '階' => '阶' | '裡' => '里' | '裏' => '里' | '遷' => '迁' | '恆' => '恒'
  | '澤' => '泽' | '漁' => '渔' | '豈' => '岂' | '獲' => '获' | '載' => '载'
  | '後' => '后' | '發' => '发' | '髮' => '发' | '乾' => '干' | '幹' => '干'
  | '陰' => '阴' | '陽' => '阳' | '謹' => '谨' | '學' => '学' | '習' => '习'
  | '書' => '书' | '語' => '语' | '義' => '义' | '禮' => '礼' | '樂' => '乐'
  | '愛' => '爱' | '聖' => '圣' | '賢' => '贤' | '氣' => '气' | '靈' => '灵'
  | '機' => '机' | '術' => '术' | '藝' => '艺' | '靜' => '静' | '見' => '见'
  | '視' => '视' | '聽' => '听' | '聞' => '闻' | '雖' => '虽' | '猶' => '犹'
  | '盡' => '尽' | '窮' => '穷' | '達' => '达' | '關' => '关' | '還' => '还'
  | '歸' => '归' | '來' => '来' | '進' => '进' | '興' => '兴' | '滅' => '灭'
  | '長' => '长' | '暫' => '暂' | '時' => '时' | '歷' => '历' | '曆' => '历'
  | '嘗' => '尝' | '嚐' => '尝' | '險' => '险' | '亂' => '乱' | '軍' => '军'
  | '戰' => '战' | '勝' => '胜' | '敗' => '败' | '魚' => '鱼' | '獸' => '兽'
  | '蟲' => '虫' | '雲' => '云' | '車' => '车' | '雞' => '鸡' | '龍' => '龙'
  | '鳳' => '凤' | '虛' => '虚' | '將' => '将' | '節' => '节' | '養' => '养'
  | '毀' => '毁' | '壞' => '坏' | '傾' => '倾' | '舉' => '举' | '網' => '网'
  | '羅' => '罗' | '絲' => '丝' | '繩' => '绳' | '繫' => '系' | '聯' => '联'
  | '連' => '连' | '備' => '备' | '積' => '积' | '儲' => '储' | '損' => '损'
  | '執' => '执' | '捨' => '舍' | '擇' => '择' | '選' => '选' | '議' => '议'
  | '論' => '论' | '證' => '证' | '據' => '据' | '顯' => '显' | '隱' => '隐'
  | '廣' => '广' | '狹' => '狭' | '淺' => '浅' | '輕' => '轻' | '遠' => '远'
  | '貴' => '贵' | '賤' => '贱' | '貧' => '贫' | '榮' => '荣' | '禍' => '祸'
  | '災' => '灾' | '懼' => '惧' | '憂' => '忧' | '驚' => '惊' | '誠' => '诚'
  | '偽' => '伪' | '勢' => '势' | '權' => '权' | '數' => '数' | '計' => '计'
  | '測' => '测' | '齊' => '齐' | '覺' => '觉' | '慮' => '虑' | '識' => '识'
  | '讓' => '让' | '奪' => '夺' | '給' => '给' | '補' => '补' | '濟' => '济'
  | '護' => '护' | '衛' => '卫' | '禦' => '御' | '敵' => '敌' | '師' => '师'
  | '專' => '专' | '純' => '纯' | '雜' => '杂' | '紛' => '纷' | '簡' => '简'
  | '順' => '顺' | '違' => '违' | '趨' => '趋' | '臨' => '临' | '濤' => '涛'
  | '瀾' => '澜' | '淵' => '渊' | '葉' => '叶' | '華' => '华' | '隕' => '陨'
  | '墮' => '堕'
  | '異' => '异' | '麁' => '粗' | '篤' => '笃' | '隨' => '随'
  | '緣' => '缘' | '類' => '类' | '歎' => '叹'
  | _ => c

def norm0Chars (cs : List Char) : List Char :=
  cs.map tradToSimpChar

def norm0String (s : String) : String :=
  String.ofList (norm0Chars (strToChars s))

/-! ## 3. Clause Segmentation & Pre-Decoded `List Char` Lexicon Tables -/

def isClauseDelim (c : Char) : Bool :=
  elemChar c ['，', ',', '。', '；', ';', '、', '！', '!', '？', '?', '：', ':', '\n']

def isTrimSpace (c : Char) : Bool :=
  elemChar c [' ', '　', '\t', '\r']

def trimLeftChars : List Char → List Char
  | [] => []
  | c :: cs => if isTrimSpace c then trimLeftChars cs else c :: cs

def trimChars (cs : List Char) : List Char :=
  (trimLeftChars (trimLeftChars cs).reverse).reverse

def splitClausesAux (cur : List Char) : List Char → List (List Char)
  | [] =>
    let t := trimChars cur.reverse
    if t.isEmpty then [] else [t]
  | c :: cs =>
    if isClauseDelim c then
      let t := trimChars cur.reverse
      if t.isEmpty then splitClausesAux [] cs else t :: splitClausesAux [] cs
    else
      splitClausesAux (c :: cur) cs

def segmentRawClauses (s : String) : List (List Char) :=
  splitClausesAux [] (strToChars s)

/-- Atomic idioms protected from compositional splitting (`idiom_drift`). -/
def atomicIdiomChars : List (String × List Char) :=
  [ ("自强不息", ['自', '强', '不', '息'])
  , ("东西", ['东', '西'])
  , ("所以", ['所', '以'])
  , ("自然", ['自', '然'])
  , ("君子", ['君', '子'])
  , ("稳当", ['稳', '当'])
  , ("当今", ['当', '今'])
  , ("非常", ['非', '常'])
  , ("无为", ['无', '为'])
  , ("天下", ['天', '下'])
  , ("万物", ['万', '物'])
  , ("中庸", ['中', '庸'])
  , ("因果", ['因', '果'])
  , ("缘起", ['缘', '起'])
  , ("马上", ['马', '上'])
  , ("左右", ['左', '右'])
  , ("是非", ['是', '非'])
  , ("阴阳", ['阴', '阳'])
  , ("动静", ['动', '静'])
  , ("本来", ['本', '来'])
  , ("究竟", ['究', '竟'])
  ]

def atomicIdioms : List String :=
  atomicIdiomChars.map (·.1)

def safeDangPatChars : List (List Char) :=
  [ ['稳', '当'], ['应', '当'], ['相', '当'], ['当', '然']
  , ['当', '真'], ['得', '当'], ['妥', '当'], ['恰', '当']
  , ['当', '今'], ['当', '即'], ['当', '时'], ['当', '年'] ]

def s3DirectPatChars : List (String × List Char) :=
  [ ("[S3]", ['[', 'S', '3', ']']), ("【S3】", ['【', 'S', '3', '】'])
  , ("自强不息", ['自', '强', '不', '息']), ("君子", ['君', '子'])
  , ("仁义", ['仁', '义']), ("生生", ['生', '生'])
  , ("慎之", ['慎', '之']), ("应当", ['应', '当'])
  , ("愿", ['愿']), ("应", ['应']), ("宜", ['宜'])
  , ("勿", ['勿']), ("毋", ['毋']), ("欲", ['欲']), ("敢", ['敢']) ]

def uDirectPatChars : List (String × List Char) :=
  [ ("[U]", ['[', 'U', ']']), ("【U】", ['【', 'U', '】'])
  , ("俗解", ['俗', '解']), ("读曰", ['读', '曰'])
  , ("读作", ['读', '作']), ("读为", ['读', '为']), ("读", ['读']) ]

def fw1FinitePatChars : List (List Char) :=
  [ ['[', 'S', '2', ']'], ['【', 'S', '2', '】']
  , ['昨'], ['尝'], ['前'], ['历'], ['已'], ['既'], ['曾'], ['昔'], ['往'], ['验'], ['测'] ]

def fw1EternalPatChars : List (List Char) :=
  [ ['永'], ['恒'], ['必', '常'], ['万', '世'] ]

def negMarkerChars : List Char :=
  ['不', '非', '无', '莫', '未', '弗', '毋']

def negMarkerPatChars : List (List Char) :=
  negMarkerChars.map (fun c => [c])

def rhetoricalExceptionPats : List (List Char) :=
  [ ['岂', '不'], ['岂', '无'], ['莫', '非'], ['非', '不'] ]

def drainChars : List Char :=
  ['竭', '耗', '尽', '掏', '伐', '榨', '倾']

def temporalStepPatChars : List (List Char) :=
  [ ['明', '年'], ['他', '日'], ['来', '岁'], ['异', '日']
  , ['后', '日'], ['他', '年'], ['后'], ['遂'], ['终'] ]

def exhaustionCharList : List Char :=
  ['无', '亡', '竭', '尽', '绝', '匮', '空', '灭']

def retireTriggerPats : List (String × List Char) :=
  [ ("折翼", ['折', '翼']), ("断", ['断']), ("折", ['折']), ("裂", ['裂'])
  , ("毁", ['毁']), ("崩", ['崩']), ("朽", ['朽']), ("枯", ['枯']) ]

def fallCharList : List Char :=
  ['坠', '落', '倾', '陷', '溺']

def functionSkipChars : List Char :=
  [ '则', '乃', '故', '而', '亦', '且', '或', '之', '者', '所', '以', '其',
    '于', '与', '乎', '哉', '岂', '焉', '能', '可', '足', '有', '为', '是',
    '若', '虽', '然', '但', '唯', '惟', '只', '将', '既', '已', '曾', '尝',
    '昨', '前', '历', '永', '恒', '必', '常', '今', '即', '应', '愿', '宜',
    '勿', '毋', '欲', '敢', '不', '非', '无', '莫', '未', '弗', '如', '当', '读',
    '俗', '曰', '作', '又', '反', '遂', '终', '后', '皆', '凡', '悉', '每',
    '自', '相', '互', '各', '彼', '此', '何', '孰', '安', '宁', '甚', '最',
    '更', '愈', '益', '至', '也', '矣', '耳', '兮', '吗', '假', '设' ]

def cjkPunctSkipChars : List Char :=
  [ '「', '」', '『', '』', '《', '》', '“', '”', '‘', '’'
  , '（', '）', '【', '】', '〈', '〉', '—', '…', '·', '‧' ]

def nonRopeSuoWords : List (List Char) :=
  [ ['探', '索'], ['思', '索'], ['求', '索'], ['索', '求']
  , ['线', '索'], ['检', '索'], ['勒', '索'] ]

def suoPhysicalCueChars : List Char :=
  ['抓', '悬', '崖', '铁', '断', '系', '绳']

def isPhysicalSuoContextChars (normCs : List Char) (hasPriorRope : Bool) : Bool :=
  let masked := stripManyChars normCs nonRopeSuoWords
  containsChars masked ['索'] &&
  (hasPriorRope || suoPhysicalCueChars.any (fun ch => elemChar ch normCs))

def actionOutcomeSkipChars : List Char :=
  [ '抓', '登', '见', '载', '覆', '渔', '获', '得', '知', '修', '治', '行',
    '观', '察', '用', '取', '舍', '守', '攻', '进', '退', '生', '死', '存',
    '亡', '兴', '衰', '坠', '落', '断', '折', '裂', '毁', '崩', '朽', '稳',
    '危', '止', '定', '健', '明', '枯', '竭', '耗', '尽', '掏', '伐', '榨',
    '倾', '绝', '匮', '空', '灭', '慎', '成', '败', '利', '害', '助', '焚',
    '愈', '杀', '沉', '浮', '齐', '平', '乱' ]

/-! ## 4. Seed Entities & `anonCarrier` Extraction -/

structure SeedEntitySpec where
  name : String
  pat : List Char
  kind : AtomKind
  stratum : String
  props : List String

def seedEntities : List SeedEntitySpec :=
  [ { name := "石雕鸟", pat := ['石', '雕', '鸟'], kind := .s1Entity, stratum := "S1", props := ["bird_shape", "anchored", "load_bearing", "intact", "rigid_bounded"] }
  , { name := "铁索", pat := ['铁', '索'], kind := .s1Entity, stratum := "S1", props := ["anchored", "load_bearing", "intact", "rigid_bounded"] }
  , { name := "飞鸟", pat := ['飞', '鸟'], kind := .s1Entity, stratum := "S1", props := ["flying", "light_weight", "bird_shape", "not_load_bearing"] }
  , { name := "古松", pat := ['古', '松'], kind := .s1Entity, stratum := "S1", props := ["life_node", "anchored", "load_bearing", "intact", "rigid_bounded"] }
  , { name := "企鹅", pat := ['企', '鹅'], kind := .s2Entity, stratum := "S2", props := ["biological_bird", "flightless", "light_weight", "not_load_bearing"] }
  , { name := "危崖", pat := ['危', '崖'], kind := .s1Entity, stratum := "S1", props := ["cliff_hazard"] }
  , { name := "水", pat := ['水'], kind := .s1Entity, stratum := "S1", props := ["fluid_medium", "bipolar_capable"] }
  , { name := "泽", pat := ['泽'], kind := .s1Entity, stratum := "S1", props := ["stock_reservoir", "depletable"] }
  , { name := "舟", pat := ['舟'], kind := .s1Entity, stratum := "S1", props := ["vessel_carried"] }
  , { name := "鱼", pat := ['鱼'], kind := .s1Entity, stratum := "S1", props := ["renewable_resource"] }
  , { name := "松", pat := ['松'], kind := .s1Entity, stratum := "S1", props := ["life_node", "anchored", "load_bearing", "intact", "rigid_bounded"] }
  , { name := "鸟", pat := ['鸟'], kind := .s1Entity, stratum := "S1", props := ["flying", "light_weight", "bird_shape", "not_load_bearing"] }
  , { name := "索", pat := ['索'], kind := .s1Entity, stratum := "S1", props := ["anaphoric_chain"] }
  , { name := "崖", pat := ['崖'], kind := .s1Entity, stratum := "S1", props := ["cliff_hazard"] }
  ]

def filterSuoSeeds (normCs : List Char) (hasPriorRope : Bool) :
    List SeedEntitySpec → List SeedEntitySpec
  | [] => []
  | sp :: rest =>
    if sp.name == "索" then
      if isPhysicalSuoContextChars normCs hasPriorRope then
        sp :: filterSuoSeeds normCs hasPriorRope rest
      else
        filterSuoSeeds normCs hasPriorRope rest
    else
      sp :: filterSuoSeeds normCs hasPriorRope rest

def b0MarkerChars : List (String × Char) :=
  [ ("抓", '抓'), ("稳", '稳'), ("止", '止'), ("定", '定'), ("健", '健')
  , ("行", '行'), ("载", '载'), ("覆", '覆'), ("坠", '坠'), ("断", '断'), ("折", '折') ]

def matchSeedEntitiesChars (normCs : List Char) : List SeedEntitySpec :=
  let rec go (remaining : List Char) : List SeedEntitySpec → List SeedEntitySpec
    | [] => []
    | spec :: rest =>
      if containsChars remaining spec.pat then
        spec :: go (stripSubstr remaining spec.pat) rest
      else
        go remaining rest
  go normCs seedEntities

def collectAnonRuns (cur : List Char) : List Char → List (List Char)
  | [] =>
    if cur.isEmpty then [] else [cur.reverse]
  | c :: cs =>
    if elemChar c functionSkipChars || elemChar c actionOutcomeSkipChars ||
       elemChar c cjkPunctSkipChars || isTrimSpace c || c.toNat < 128 then
      if cur.isEmpty then collectAnonRuns [] cs
      else cur.reverse :: collectAnonRuns [] cs
    else
      collectAnonRuns (c :: cur) cs

def chunkAnonChars : List Char → List String
  | [] => []
  | [a] => [String.ofList [a]]
  | [a, b] => [String.ofList [a, b]]
  | a :: b :: c :: rest => String.ofList [a, b] :: chunkAnonChars (c :: rest)

def extractAnonCarriersChars (normCs : List Char) : List String :=
  let noIdioms := stripManyChars normCs (atomicIdiomChars.map (·.2))
  let nonSuoPats := (seedEntities.filter (fun s => s.name != "索")).map (·.pat)
  let noNonSuo := stripManyChars noIdioms nonSuoPats
  let noSeeds :=
    if containsAnyChars noNonSuo nonRopeSuoWords then noNonSuo
    else stripSubstr noNonSuo ['索']
  let noSafeDang := stripManyChars noSeeds safeDangPatChars
  let noTemp := stripManyChars noSafeDang temporalStepPatChars
  let runs := collectAnonRuns [] noTemp
  dedupStrs (runs.foldl (fun acc r => acc ++ chunkAnonChars r) [])

/-! ## 5. Per-Clause Operator, Negation, and Wall Scanning (`List Char`) -/

def isClauseNegatedChars (normCs : List Char) : Bool :=
  let masked := stripManyChars normCs ((atomicIdiomChars.map (·.2)) ++ rhetoricalExceptionPats ++ safeDangPatChars)
  negMarkerChars.any (fun m => elemChar m masked)

def clauseS3HitsChars (rawCs normCs : List Char) : List String :=
  let direct := s3DirectPatChars.filterMap (fun (name, pat) =>
    if containsChars rawCs pat || containsChars normCs pat then some name else none)
  let stripped := stripManyChars normCs [['定', '义'], ['意', '义'], ['语', '义'], ['仁', '义']]
  let yiCheck := if elemChar '义' stripped then ["义"] else []
  dedupStrs (direct ++ yiCheck)

def clauseUHitsChars (rawCs normCs : List Char) : List String :=
  dedupStrs (uDirectPatChars.filterMap (fun (name, pat) =>
    if containsChars rawCs pat || containsChars normCs pat then some name else none))

def hasBareDangChars (normCs : List Char) : Bool :=
  let masked := stripManyChars normCs safeDangPatChars
  elemChar '当' masked

def splitConnectorChars (normCs : List Char) : Option (String × List Char × List Char × ClauseRel) :=
  let connectors : List (String × List Char × ClauseRel) :=
    [ ("而后", ['而', '后'], .stepSeq)
    , ("然后", ['然', '后'], .stepSeq)
    , ("则", ['则'], .implies)
    , ("乃", ['乃'], .stepSeq)
    , ("故", ['故'], .asymmetricOf)
    , ("即", ['即'], .implies)
    , ("遂", ['遂'], .stepSeq)
    ]
  let rec findConn : List (String × List Char × ClauseRel) → Option (String × List Char × List Char × ClauseRel)
    | [] => none
    | (conn, pat, rel) :: rest =>
      match splitAtFirst normCs pat with
      | some (lhs, rhs) => some (conn, trimChars lhs, trimChars rhs, rel)
      | none => findConn rest
  findConn connectors

def detectClauseRelChars (normCs : List Char) (neg : Bool) : ClauseRel :=
  match splitConnectorChars normCs with
  | some (_, _, _, rel) => rel
  | none =>
    if negMarkerChars.any (fun _ => false) then .neg
    else if elemChar '亦' normCs || elemChar '又' normCs || elemChar '反' normCs then .coBranch
    else if elemChar '凡' normCs || elemChar '皆' normCs || elemChar '悉' normCs || elemChar '每' normCs then .forAll
    else if elemChar '能' normCs || elemChar '可' normCs || elemChar '足' normCs then .modalCan
    else if elemChar '者' normCs || elemChar '所' normCs || elemChar '以' normCs then .roleExtract
    else if elemChar '而' normCs || elemChar '且' normCs then .refineAnd
    else if neg then .neg
    else .roleExtract

def detectClauseOpsChars (normCs : List Char) (neg : Bool) : List String :=
  let baseOps : List (String × List Char) :=
    [ ("而后", ['而', '后']), ("然后", ['然', '后']), ("则", ['则']), ("乃", ['乃'])
    , ("故", ['故']), ("而", ['而']), ("亦", ['亦']), ("能", ['能']), ("可", ['可'])
    , ("之", ['之']), ("抓", ['抓']), ("稳", ['稳']), ("如", ['如'])
    , ("断", ['断']), ("折翼", ['折', '翼'])
    ]
  let hit1 := baseOps.filterMap fun (tag, pat) =>
    if tag == "稳" then
      let m := stripSubstr normCs ['稳', '当']
      if elemChar '稳' m then some tag else none
    else if containsChars normCs pat then some tag else none
  let hitNeg := if neg then ["neg"] else []
  dedupStrs (hit1 ++ hitNeg)

def extractModalActionChars (normCs : List Char) : Option (List Char × List Char) :=
  let markers : List (List Char) := [['能'], ['可'], ['足', '以']]
  let rec findM : List (List Char) → Option (List Char × List Char)
    | [] => none
    | m :: rest =>
      match splitAtFirst normCs m with
      | some (lhs, rhs) =>
        let subj := trimChars lhs
        let pred := trimChars rhs
        if pred.isEmpty then findM rest else some (subj, pred)
      | none => findM rest
  findM markers

/-! ## 6. Cross-Clause Abduction State & `NoErasure` Discharge -/

structure GroundedCarrier where
  name : String
  clauseIndex : Nat
  rawClause : String
  props : List String

structure ModalBranch where
  clauseIndex : Nat
  carrier : String
  op : String
  polarity : String

structure AbduceState where
  activeCarrier : Option GroundedCarrier
  activeAgent : Option (String × Nat × String)
  prevClauseNorm : Option String
  grounded : List GroundedCarrier
  retiredNames : List String
  modalBranches : List ModalBranch
  depletion : Option (Nat × String)
  carriers : List CarrierAtom
  relations : List RelationEdge
  discharged : List DischargedWitness
  debts : List AbducedDebt
  metaForks : List MetaFork
  retiredSteps : List RetiredStep
  conflicts : List ConflictRecord
  liS1 : List String
  yanS2 : List String
  yuanS3 : List String
  duU : List String

def emptyState : AbduceState :=
  { activeCarrier := none
  , activeAgent := none
  , prevClauseNorm := none
  , grounded := []
  , retiredNames := []
  , modalBranches := []
  , depletion := none
  , carriers := []
  , relations := []
  , discharged := []
  , debts := []
  , metaForks := []
  , retiredSteps := []
  , conflicts := []
  , liS1 := []
  , yanS2 := []
  , yuanS3 := []
  , duU := []
  }

def addUniqueCarrier (xs : List CarrierAtom) (c : CarrierAtom) : List CarrierAtom :=
  if xs.any (fun x => x.name == c.name && x.kind == c.kind && x.clauseIndex == c.clauseIndex) then xs
  else xs ++ [c]

def addUniqueDebt (xs : List AbducedDebt) (d : AbducedDebt) : List AbducedDebt :=
  if xs.any (fun x => x.slot == d.slot) then xs else xs ++ [d]

def addUniqueDischarge (xs : List DischargedWitness) (w : DischargedWitness) : List DischargedWitness :=
  if xs.any (fun x => x.slot == w.slot && x.value == w.value) then xs else xs ++ [w]

def retirePropFromCarrier (propName : String) (g : GroundedCarrier) : GroundedCarrier :=
  { g with props := g.props.filter (· != propName) }

def pruneDangForkChars (allNormCs : List Char) : Option String :=
  if containsAnyChars allNormCs [['君'], ['慎'], ['勿'], ['宜'], ['愿'], ['应'], ['仁', '义'], ['自', '强', '不', '息']] then
    some "当@应[S3]"
  else if containsAnyChars allNormCs [['今'], ['时'], ['昔'], ['前'], ['年'], ['日']] then
    some "当@今[S1]"
  else if containsAnyChars allNormCs [['则'], ['即'], ['乃'], ['便']] then
    some "当@即[S1]"
  else
    none

def applySeedStep (idx : Nat) (cRaw : String) (acc : AbduceState) (spec : SeedEntitySpec) : AbduceState :=
  let resolvedName :=
    if spec.name == "索" then
      match acc.activeCarrier with
      | some g => if g.name == "铁索" then "铁索" else "索"
      | none => "铁索"
    else spec.name
  let resolvedProps :=
    if spec.name == "索" then ["anchored", "load_bearing", "intact", "rigid_bounded"]
    else spec.props
  let ca : CarrierAtom := { name := resolvedName, kind := spec.kind, stratum := spec.stratum, props := resolvedProps, clauseIndex := idx }
  let acc1 : AbduceState :=
    if spec.stratum == "S2" then { acc with yanS2 := dedupStrs (acc.yanS2 ++ [resolvedName]) }
    else { acc with liS1 := dedupStrs (acc.liS1 ++ [resolvedName]) }
  let existing := acc1.grounded.find? (fun (g : GroundedCarrier) => g.name == resolvedName)
  let gNew : GroundedCarrier := match existing with
    | some g => g
    | none => { name := resolvedName, clauseIndex := idx, rawClause := cRaw, props := resolvedProps }
  { acc1 with
    carriers := addUniqueCarrier acc1.carriers ca
    activeCarrier := some gNew
    grounded := if existing.isSome then acc1.grounded else acc1.grounded ++ [gNew] }

def applySeedList (idx : Nat) (cRaw : String) (seeds : List SeedEntitySpec) (st : AbduceState) : AbduceState :=
  seeds.foldl (applySeedStep idx cRaw) st

def applyAnonStep (idx : Nat) (cRaw : String) (acc : AbduceState) (w : String) : AbduceState :=
  let ca : CarrierAtom := { name := w, kind := .anonCarrier, stratum := "S1", props := ["unregistered_carrier"], clauseIndex := idx }
  let gNew : GroundedCarrier := { name := w, clauseIndex := idx, rawClause := cRaw, props := ["unregistered_carrier"] }
  let d : AbducedDebt := { slot := strAppend "?体_" w, kind := .anonCarrier, stratum := "S1", prompt := strCat ["未预登记实体 `", w, "` 需补足承载/物理条件"], clauseIndex := idx }
  let acc1 : AbduceState := { acc with
    carriers := addUniqueCarrier acc.carriers ca
    debts := addUniqueDebt acc.debts d
    grounded := acc.grounded ++ [gNew]
    liS1 := dedupStrs (acc.liS1 ++ [strAppend "?体_" w]) }
  if acc1.activeCarrier.isNone then { acc1 with activeCarrier := some gNew } else acc1

def applyAnonList (idx : Nat) (cRaw : String) (anons : List String) (st : AbduceState) : AbduceState :=
  anons.foldl (applyAnonStep idx cRaw) st

def applyRetireOnly (idx : Nat) (normCs : List Char) (st : AbduceState) : AbduceState :=
  match retireTriggerPats.find? (fun (_, pat) => containsChars normCs pat) with
  | some (trig, _) =>
    match st.activeCarrier with
    | some g =>
      if !(g.props.contains "unregistered_carrier") then
        let retiredProp := if trig == "折翼" then "flying" else "intact"
        let fp := if trig == "折翼" then ["aerial_flight", "load_bearing"] else ["load_bearing", "grab_stable"]
        let rs : RetiredStep := { clauseIndex := idx, trigger := trig, entity := g.name, retiredProp := retiredProp, footprint := fp, postState := "" }
        let gUpdated := retirePropFromCarrier "load_bearing" (retirePropFromCarrier retiredProp g)
        let relEdge : RelationEdge := { clauseIndex := idx, rel := .stepSeq, source := g.name, target := strCat ["退(", trig, ":", retiredProp, ")"], polarity := "neg", note := "L2b 退: StepRetired + Footprint 级联退场，无静态 ⊥" }
        { st with
          activeCarrier := some gUpdated
          grounded := st.grounded.map (fun (x : GroundedCarrier) => if x.name == g.name then gUpdated else x)
          retiredNames := dedupStrs (st.retiredNames ++ [g.name])
          retiredSteps := st.retiredSteps ++ [rs]
          relations := st.relations ++ [relEdge] }
      else st
    | none => st
  | none => st

def applyRetireAndFall (idx : Nat) (normCs : List Char) (cNorm : String) (st : AbduceState) : AbduceState :=
  let st9 := applyRetireOnly idx normCs st
  if !st9.retiredSteps.isEmpty && fallCharList.any (fun f => elemChar f normCs) then
    let updated := st9.retiredSteps.map (fun (r : RetiredStep) => if r.postState == "" then { r with postState := cNorm } else r)
    let relEdge : RelationEdge := { clauseIndex := idx, rel := .stepSeq, source := "退后态", target := cNorm, polarity := "neg", note := "StepReach -> 坠落终态" }
    { st9 with retiredSteps := updated, relations := st9.relations ++ [relEdge] }
  else st9

def addConnectorEdge (idx : Nat) (cRel : ClauseRel) (ante cons conn : String) (neg : Bool)
    (st : AbduceState) : AbduceState :=
  let pol := if neg then "neg" else "pos"
  let edge : RelationEdge :=
    { clauseIndex := idx, rel := cRel, source := ante,
      target := if cons.isEmpty then "续态" else cons,
      polarity := pol, note := strCat ["组合算子 `", conn, "` 导出关系"] }
  { st with relations := st.relations ++ [edge] }

def applyAgentDischarge (idx : Nat) (st : AbduceState) : AbduceState :=
  match st.activeAgent with
  | some (ag, agIdx, agRaw) =>
    { st with discharged := addUniqueDischarge st.discharged { slot := "?己", value := ag, provenanceClause := agIdx, provenanceText := agRaw, stratum := "S1", rule := "NoErasure.AgentContext" } }
  | none =>
    { st with debts := addUniqueDebt st.debts { slot := "?己", kind := .role, stratum := "S1", prompt := "施事主体 `?己` 缺省", clauseIndex := idx } }

def applyConnectorStep (idx : Nat) (normCs : List Char) (neg : Bool) (anons : List String) (st : AbduceState) : AbduceState :=
  let isFallPost := !st.retiredSteps.isEmpty && fallCharList.any (fun f => elemChar f normCs)
  if isFallPost then st
  else match splitConnectorChars normCs with
  | some (conn, anteCs, consCs, cRel) =>
    let anteRaw := String.ofList anteCs
    let cons := String.ofList consCs
    let ante := if anteRaw.isEmpty then st.prevClauseNorm.getD "前境" else anteRaw
    let acc0 := addConnectorEdge idx cRel ante cons conn neg st
    let acc1 := applyAgentDischarge idx acc0
    let isGrabStable := elemChar '抓' anteCs && elemChar '稳' (stripSubstr consCs ['稳', '当']) && !neg
    if isGrabStable then
      match acc1.activeCarrier with
      | some g =>
        if g.props.contains "not_load_bearing" || acc1.retiredNames.contains g.name then
          let conf : ConflictRecord :=
            { kind := .botFalse
            , clauseIndex := idx
            , entity := g.name
            , law := "LightFlyingNode -> NotLoadBearingAnchor"
            , detail := strCat ["实体 `", g.name, "` 不满足承重锚定，`抓则稳` 被 S1 结构律证伪 (⊥)"] }
          { acc1 with conflicts := acc1.conflicts ++ [conf] }
        else if g.props.contains "anchored" && g.props.contains "load_bearing" && g.props.contains "intact" then
          let ws1 : List DischargedWitness :=
            [ { slot := "?体", value := g.name, provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.CarrierGrounding" }
            , { slot := "anchored", value := strAppend g.name ".anchored=true", provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.S1StructProp" }
            , { slot := "load_bearing", value := strAppend g.name ".load_bearing=true", provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.S1StructProp" }
            , { slot := "intact", value := strAppend g.name ".intact=true", provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.S1StructProp" }
            , { slot := "?境_桥接条件(抓 -> 稳)", value := strCat ["via ", g.name, " [S1 intact]"], provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.BridgeGrounded" }
            ]
          { acc1 with discharged := ws1.foldl addUniqueDischarge acc1.discharged }
        else
          let ds : List AbducedDebt :=
            [ { slot := "anchored", kind := .role, stratum := "S1", prompt := strCat ["需确认 `", g.name, "` 已锚定 (anchored)"], clauseIndex := idx }
            , { slot := "load_bearing", kind := .role, stratum := "S1", prompt := strCat ["需确认 `", g.name, "` 可承重 (load_bearing)"], clauseIndex := idx }
            , { slot := "intact", kind := .role, stratum := "S1", prompt := strCat ["需确认 `", g.name, "` 未损毁 (intact)"], clauseIndex := idx }
            , { slot := "?境_桥接条件(抓 -> 稳)", kind := .bridge, stratum := "S1", prompt := strCat ["需补足 `", ante, "` 到 `", cons, "` 之物理桥接条件"], clauseIndex := idx }
            ]
          { acc1 with
            discharged := addUniqueDischarge acc1.discharged { slot := "?体", value := g.name, provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.CarrierGrounding" }
            debts := ds.foldl addUniqueDebt acc1.debts }
      | none =>
        let ds : List AbducedDebt :=
          [ { slot := "?体", kind := .role, stratum := "S1", prompt := "受事载体 `?体` 缺省（抓之对象未见）", clauseIndex := idx }
          , { slot := "anchored", kind := .role, stratum := "S1", prompt := "需锚定前提 (anchored)", clauseIndex := idx }
          , { slot := "load_bearing", kind := .role, stratum := "S1", prompt := "需承重前提 (load_bearing)", clauseIndex := idx }
          , { slot := "intact", kind := .role, stratum := "S1", prompt := "需完好前提 (intact)", clauseIndex := idx }
          , { slot := "?境_桥接条件(抓 -> 稳)", kind := .bridge, stratum := "S1", prompt := "需补足 `抓` 到 `稳` 之物理承载条件", clauseIndex := idx }
          ]
        { acc1 with debts := ds.foldl addUniqueDebt acc1.debts }
    else
      let bridgeSlot := strCat ["?境_桥接条件(", ante, " -> ", cons, ")"]
      if !anons.isEmpty then
        { acc1 with debts := addUniqueDebt acc1.debts { slot := bridgeSlot, kind := .bridge, stratum := "S1", prompt := strCat ["需补足 `", ante, "` 至 `", cons, "` 成立之边界条件"], clauseIndex := idx } }
      else match acc1.activeCarrier with
        | some g =>
          if g.props.contains "anchored" && g.props.contains "load_bearing" && g.props.contains "intact" && !neg then
            { acc1 with discharged := addUniqueDischarge acc1.discharged { slot := bridgeSlot, value := strAppend "via " g.name, provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.BridgeGrounded" } }
          else
            { acc1 with debts := addUniqueDebt acc1.debts { slot := bridgeSlot, kind := .bridge, stratum := "S1", prompt := strCat ["需补足 `", ante, "` 至 `", cons, "` 成立之边界条件"], clauseIndex := idx } }
        | none =>
          { acc1 with debts := addUniqueDebt acc1.debts { slot := bridgeSlot, kind := .bridge, stratum := "S1", prompt := strCat ["需补足 `", ante, "` 至 `", cons, "` 成立之边界条件"], clauseIndex := idx } }
  | none => st

def applyIdiomStep (idx : Nat) (normCs : List Char) (st : AbduceState) : AbduceState :=
  let clauseIdioms := atomicIdiomChars.filterMap (fun (idm, pat) =>
    if containsChars normCs pat then some idm else none)
  clauseIdioms.foldl (fun (acc : AbduceState) (idm : String) =>
    let ca : CarrierAtom := { name := idm, kind := .atomicIdiom, stratum := "S1", props := ["atomic_idiom"], clauseIndex := idx }
    { acc with carriers := addUniqueCarrier acc.carriers ca, liS1 := dedupStrs (acc.liS1 ++ [strAppend "idiom:" idm]) }
  ) st

def applyRuStep (idx : Nat) (normCs : List Char) (st : AbduceState) : AbduceState :=
  if elemChar '如' normCs then
    let ca : CarrierAtom := { name := "如", kind := .unmappedYet, stratum := "S2", props := ["unmapped_yet"], clauseIndex := idx }
    let d : AbducedDebt := { slot := "?op_如", kind := .unmappedYet, stratum := "S2", prompt := "Rule 2: `如` 保持为依然未知 (unmapped_yet)，绝不静默改写或删禁", clauseIndex := idx }
    { st with
      carriers := addUniqueCarrier st.carriers ca
      debts := addUniqueDebt st.debts d
      yanS2 := dedupStrs (st.yanS2 ++ ["如[依然未知]"]) }
  else st

def applyS3Step (idx : Nat) (rawCs normCs : List Char) (st : AbduceState) : AbduceState :=
  let s3Hits := clauseS3HitsChars rawCs normCs
  if s3Hits.isEmpty then st
  else
    let d : AbducedDebt := { slot := "?offer_S3", kind := .normativeOffer, stratum := "S3", prompt := "独 ⊭ (FW2): 愿向 S3 不可由动力学推得 (lean_anchors=[])", clauseIndex := idx }
    { st with
      yuanS3 := dedupStrs (st.yuanS3 ++ s3Hits)
      debts := addUniqueDebt st.debts d }

def applyUStep (idx : Nat) (rawCs normCs : List Char) (st : AbduceState) : AbduceState :=
  let uHits := clauseUHitsChars rawCs normCs
  if uHits.isEmpty then st
  else
    let d : AbducedDebt := { slot := "?reading_U", kind := .readingGloss, stratum := "U", prompt := "读 [U]: 俗解/读曰层与 S1/S2/S3 严格隔离", clauseIndex := idx }
    { st with
      duU := dedupStrs (st.duU ++ uHits)
      debts := addUniqueDebt st.debts d }

def applyDangForkStep (allNormCs : List Char) (idx : Nat) (normCs : List Char) (cNorm : String) (st : AbduceState) : AbduceState :=
  if hasBareDangChars normCs then
    let pruned := pruneDangForkChars allNormCs
    let mf : MetaFork := { locus := "当", branches := ["当@今[S1]", "当@即[S1]", "当@应[S3]"], prunedTo := pruned, clauseIndex := idx }
    let stratumStr := if pruned == some "当@应[S3]" then "S3" else "S1"
    let ca : CarrierAtom := { name := "当", kind := .polysemyFork, stratum := stratumStr, props := ["meta_fork"], clauseIndex := idx }
    let stA : AbduceState := { st with metaForks := st.metaForks ++ [mf], carriers := addUniqueCarrier st.carriers ca }
    match pruned with
    | some "当@应[S3]" =>
      let d : AbducedDebt := { slot := "?offer_S3", kind := .normativeOffer, stratum := "S3", prompt := "独 ⊭ (FW2): `当` 依上下文消歧为 `当@应[S3]`", clauseIndex := idx }
      { stA with yuanS3 := dedupStrs (stA.yuanS3 ++ ["当@应[S3]"]), debts := addUniqueDebt stA.debts d }
    | some p =>
      let w : DischargedWitness := { slot := strAppend "?fork_当@" (toString idx), value := p, provenanceClause := idx, provenanceText := cNorm, stratum := "S1", rule := "NoErasure.PolysemyPrune" }
      { stA with discharged := addUniqueDischarge stA.discharged w, liS1 := dedupStrs (stA.liS1 ++ [p]) }
    | none =>
      let d : AbducedDebt := { slot := "?fork_当", kind := .role, stratum := "S1", prompt := "裸`当`存在多义分叉 ⟨当@今[S1]∥当@即[S1]∥当@应[S3]⟩，需上下文消歧", clauseIndex := idx }
      { stA with debts := addUniqueDebt stA.debts d }
  else st

def applyB0Step (idx : Nat) (normCs : List Char) (st : AbduceState) : AbduceState :=
  let b0s := b0MarkerChars.filterMap (fun (m, ch) =>
    if ch == '稳' then
      if elemChar '稳' (stripSubstr normCs ['稳', '当']) then some m else none
    else if elemChar ch normCs then some m else none)
  b0s.foldl (fun (acc : AbduceState) (b : String) =>
    let ca : CarrierAtom := { name := b, kind := .b0Dynamic, stratum := "S1", props := ["b0_operator"], clauseIndex := idx }
    { acc with carriers := addUniqueCarrier acc.carriers ca }
  ) st

def applyAgentStep (idx : Nat) (normCs : List Char) (cRaw : String) (st : AbduceState) : AbduceState :=
  if elemChar '登' normCs then
    { st with activeAgent := some ("登崖者", idx, cRaw) }
  else if containsAnyChars normCs [['君', '子'], ['君'], ['圣', '人'], ['贤', '者'], ['渔', '者'], ['人'], ['我'], ['士'], ['匠'], ['师']] then
    let agName := if containsChars normCs ['君', '子'] then "君子" else if elemChar '君' normCs then "君" else "行者"
    { st with activeAgent := some (agName, idx, cRaw) }
  else st

def applyAnaphoraStep (idx : Nat) (normCs : List Char) (st : AbduceState) : AbduceState :=
  if elemChar '之' normCs && !containsChars normCs ['慎', '之'] then
    match st.activeCarrier with
    | some g =>
      let w : DischargedWitness := { slot := strAppend "?指代_之@" (toString idx), value := g.name, provenanceClause := g.clauseIndex, provenanceText := g.rawClause, stratum := "S1", rule := "NoErasure.AnaphoraBind" }
      { st with discharged := addUniqueDischarge st.discharged w }
    | none => st
  else st

def applyModalStep (idx : Nat) (normCs : List Char) (neg : Bool) (st : AbduceState) : AbduceState :=
  match extractModalActionChars normCs with
  | some (lhsCs, opCs) =>
    let opStr := String.ofList opCs
    let stripLhs := [['亦'], ['又'], ['而'], ['反'], ['且'], ['故'], ['则'], ['乃']] ++ negMarkerPatChars
    let cleanLhsCs := trimChars (stripManyChars lhsCs stripLhs)
    let explicitC : Option String :=
      if !cleanLhsCs.isEmpty then
        match (matchSeedEntitiesChars cleanLhsCs).head? with
        | some s => some s.name
        | none => some (String.ofList cleanLhsCs)
      else
        st.modalBranches.head?.map (fun (mb : ModalBranch) => mb.carrier)
    match explicitC with
    | some carrierName =>
      let pol := if neg then "neg" else "pos"
      let prevMatch := st.modalBranches.find? (fun (mb : ModalBranch) => mb.carrier == carrierName && (mb.op != opStr || mb.polarity != pol))
      let acc1 : AbduceState := { st with modalBranches := st.modalBranches ++ [{ clauseIndex := idx, carrier := carrierName, op := opStr, polarity := pol }] }
      match prevMatch with
      | some pm =>
        let slotStr := strCat ["?境_分化条件(", carrierName, ": ", pm.op, " vs ", opStr, ")"]
        let edge : RelationEdge := { clauseIndex := idx, rel := .coBranch, source := carrierName, target := strCat [pm.op, " vs ", opStr], polarity := "split", note := "P1 观与盲: 同载体双支分裂 (FiberSplit -> QueV)" }
        let debt : AbducedDebt := { slot := slotStr, kind := .polaritySplit, stratum := "S1", prompt := strCat ["同载体 `", carrierName, "` 在不同境界下分裂出对立效应 (`", pm.op, "` vs `", opStr, "`)"], clauseIndex := idx }
        { acc1 with relations := acc1.relations ++ [edge], debts := addUniqueDebt acc1.debts debt }
      | none =>
        let edge : RelationEdge := { clauseIndex := idx, rel := .modalCan, source := carrierName, target := opStr, polarity := pol, note := "能/可模态支" }
        { acc1 with relations := acc1.relations ++ [edge] }
    | none => st
  | none => st

def applyDepletionStep (idx : Nat) (normCs : List Char) (seeds : List SeedEntitySpec) (anons : List String) (st : AbduceState) : AbduceState :=
  let hasDrain := drainChars.any (fun dc => elemChar dc normCs)
  let stDep : AbduceState :=
    if hasDrain then
      let depC := match seeds.head? with
        | some s => s.name
        | none => match anons.head? with
          | some a => a
          | none => match st.activeCarrier with
            | some g => g.name
            | none => "蓄体"
      { st with depletion := some (idx, depC) }
    else st
  match stDep.depletion with
  | some (dIdx, depC) =>
    let hasTemp := containsAnyChars normCs temporalStepPatChars
    let hasExh := exhaustionCharList.any (fun ew => elemChar ew normCs)
    if idx > dIdx && hasTemp && hasExh then
      let slotStr := strCat ["?补_外源回复(", depC, ")"]
      let edge : RelationEdge := { clauseIndex := idx, rel := .stepSeq, source := depC, target := "耗竭归零(无存)", polarity := "neg", note := "P2 存与耗: 竭取 + 时间步推演 -> 耗竭骨架" }
      let debt : AbducedDebt := { slot := slotStr, kind := .replenishment, stratum := "S1", prompt := strCat ["P2 存与耗: 对 `", depC, "` 的竭取在时间步后归零，需外源回复/休养条件"], clauseIndex := idx }
      { stDep with relations := stDep.relations ++ [edge], debts := addUniqueDebt stDep.debts debt }
    else stDep
  | none => st

def stepOneClause (allNormCs : List Char) (st : AbduceState) (idx : Nat) (rawCs : List Char) :
    AbduceState × ClauseRecord :=
  let cRaw := String.ofList rawCs
  let normCs := norm0Chars rawCs
  let cNorm := String.ofList normCs
  let neg := isClauseNegatedChars normCs
  let rel := detectClauseRelChars normCs neg
  let ops := detectClauseOpsChars normCs neg
  let clauseIdioms := atomicIdiomChars.filterMap (fun (idm, pat) =>
    if containsChars normCs pat then some idm else none)
  let hasPriorRope := st.carriers.any (fun c => c.name == "铁索" || c.name == "索")
  let seeds := filterSuoSeeds normCs hasPriorRope (matchSeedEntitiesChars normCs)
  let anons := extractAnonCarriersChars normCs

  let st1 := applyIdiomStep idx normCs st
  let st2 := applyRuStep idx normCs st1
  let st3 := applyS3Step idx rawCs normCs st2
  let st4 := applyUStep idx rawCs normCs st3
  let st5 := applyDangForkStep allNormCs idx normCs cNorm st4
  let st6a := applySeedList idx cRaw seeds st5
  let st6b := applyB0Step idx normCs st6a
  let st6c := applyAnonList idx cRaw anons st6b
  let st7 := applyAgentStep idx normCs cRaw st6c
  let st8 := applyAnaphoraStep idx normCs st7
  let st10 := applyRetireAndFall idx normCs cNorm st8
  let st11 := applyModalStep idx normCs neg st10
  let st12 := applyDepletionStep idx normCs seeds anons st11
  let st13 := applyConnectorStep idx normCs neg anons st12
  let st14 : AbduceState := { st13 with prevClauseNorm := some cNorm }
  let clauseCarriers := dedupStrs ((seeds.map (·.name)) ++ anons ++ clauseIdioms)
  let recOut : ClauseRecord :=
    { index := idx
    , raw := cRaw
    , normalized := cNorm
    , negated := neg
    , rel := rel
    , carriers := clauseCarriers
    , ops := ops
    }
  (st14, recOut)

def runClauses (allNormCs : List Char) (st : AbduceState) (idx : Nat) :
    List (List Char) → AbduceState × List ClauseRecord
  | [] => (st, [])
  | c :: cs =>
    let (st1, rec1) := stepOneClause allNormCs st idx c
    let (stFin, recs) := runClauses allNormCs st1 (idx + 1) cs
    (stFin, rec1 :: recs)

/-! ## 7. Modular Mode / Sealability / Verdict Adjudicators & Top-Level Entry Points -/

def checkFW1Chars (allNormCs : List Char) : Bool :=
  let hasFin := containsAnyChars allNormCs fw1FinitePatChars
  let hasEtr := containsAnyChars allNormCs fw1EternalPatChars
  hasFin && hasEtr

def computeMode (hasYanS2 fw1Blocked hasRu hasYuanS3 hasDuU : Bool) : Mode :=
  let m0 : Mode := .li 0
  let m1 := if hasYanS2 || fw1Blocked || hasRu then Mode.join m0 .yan else m0
  let m2 := if hasYuanS3 then Mode.join m1 .yuan else m1
  if hasDuU then Mode.join m2 .du else m2

def computeSealable (hasClauses hasSemantic hasPredOrWitness : Bool) (m : Mode)
    (fw1Blocked noRu noConflicts noRetired noDebts noUnpruned noNeg : Bool) : Bool :=
  hasClauses && hasSemantic && hasPredOrWitness && (m == .li 0) && !fw1Blocked && noRu &&
  noConflicts && noRetired && noDebts && noUnpruned && noNeg

def computeVerdict (hasClauses hasSemantic hasPredOrWitness hasConflicts hasRetired hasDebts hasUnpruned hasNeg : Bool)
    (m : Mode) : Verdict × String :=
  if !hasClauses || !hasSemantic then
    (.botConflict, "输入为空或不含有效文理载体 (EmptyV)")
  else if hasConflicts then
    (.botFalse, "命中 S1 结构律反例冲突，前提被证伪 (FalseV)")
  else if hasRetired then
    (.tui, "动态步骤触发属性退场 (StepRetired / 退)，依 Footprint 级联退场而无静态 ⊥")
  else if hasDebts || hasUnpruned || hasNeg || !hasPredOrWitness || (m != .li 0) then
    (.que, "尚有未核销缺口 / 境界壁垒 / 缺少谓词关系或歧义分叉，保持为 缺 (QueV)")
  else
    (.ding, "全部隐含前提已跨句核销且位于洁净 S1 境域，信息未擦除 (DingV)")

def computeInfoPreserved (finSt : AbduceState) (allNormCs : List Char) (unmappedYet : List String) : Bool :=
  finSt.discharged.all (fun w => !w.provenanceText.isEmpty) &&
  finSt.retiredSteps.all (fun r => !r.entity.isEmpty && !r.retiredProp.isEmpty) &&
  (if elemChar '如' allNormCs then unmappedYet == ["如"] else true)

def runAbduceCtx (allNormCs : List Char) (fw1Blocked : Bool) (context text : String) :
    AbduceState × List ClauseRecord :=
  let allRawClauses := segmentRawClauses context ++ segmentRawClauses text
  let initSt0 := emptyState
  let initSt1 : AbduceState :=
    if fw1Blocked then
      let d : AbducedDebt :=
        { slot := "?fw1_finite_to_eternal"
        , kind := .finitePrefix
        , stratum := "S2"
        , prompt := "验 ⊭ (FW1): 有限过去/已测样本永不能签发永恒必然证书 (NEVER_CERTIFIED_BY_FINITE_LOGS)"
        , clauseIndex := 0 }
      { initSt0 with
        yanS2 := ["FW1(有限→永恒被阻)"]
        debts := [d] }
    else initSt0
  runClauses allNormCs initSt1 0 allRawClauses

def allNormOf (context text : String) : List Char :=
  let normTxtCs := norm0Chars (strToChars text)
  let normCtxCs := norm0Chars (strToChars context)
  if normCtxCs.isEmpty then normTxtCs else normCtxCs ++ ['。'] ++ normTxtCs

def abduceOfRun (context text : String) (allNormCs : List Char)
    (finSt : AbduceState) (clauseRecs : List ClauseRecord) : WorkingSituation :=
  let normTxt := String.ofList (norm0Chars (strToChars text))
  let idiomsProtected := atomicIdiomChars.filterMap (fun (idm, pat) =>
    if containsChars allNormCs pat then some idm else none)
  let hasRu := elemChar '如' allNormCs
  let unmappedYet := if hasRu then ["如"] else []
  let fw1Blocked := checkFW1Chars allNormCs

  let finalMode := computeMode (!finSt.yanS2.isEmpty) fw1Blocked hasRu (!finSt.yuanS3.isEmpty) (!finSt.duU.isEmpty)

  let hasUnprunedFork := finSt.metaForks.any (fun mf => mf.prunedTo.isNone)
  let hasNegated := clauseRecs.any (fun c => c.negated)
  let hasSemanticContent :=
    !finSt.carriers.isEmpty ||
    !finSt.relations.isEmpty ||
    !finSt.yuanS3.isEmpty ||
    !finSt.duU.isEmpty ||
    hasRu ||
    fw1Blocked
  let hasPredOrWitness := !finSt.relations.isEmpty || !finSt.discharged.isEmpty
  let needsPredDebt := !clauseRecs.isEmpty && hasSemanticContent && !hasPredOrWitness
  let finalDebts :=
    if needsPredDebt && finSt.debts.isEmpty then
      finSt.debts ++
        [{ slot := "?pred_missing"
         , kind := .role
         , stratum := "S1"
         , prompt := "仅有载体而缺少谓词/关系见证，不能封存为定 (DingV)"
         , clauseIndex := 0 }]
    else finSt.debts

  let blockers0 : List String := []
  let blockers1 := if clauseRecs.isEmpty then blockers0 ++ ["empty_input"] else blockers0
  let blockers1b := if !clauseRecs.isEmpty && !hasSemanticContent then blockers1 ++ ["no_semantic_carriers"] else blockers1
  let blockers1c := if needsPredDebt then blockers1b ++ ["missing_predicate_or_relation"] else blockers1b
  let blockers2 := if !finSt.conflicts.isEmpty then blockers1c ++ ["static_conflict"] else blockers1c
  let blockers3 := if !finSt.retiredSteps.isEmpty then blockers2 ++ ["step_retired"] else blockers2
  let blockers4 := if !finSt.duU.isEmpty then blockers3 ++ ["isolated_reading:U"] else blockers3
  let blockers5 := if !finSt.yuanS3.isEmpty then blockers4 ++ ["normative_s3_wall:独⊭"] else blockers4
  let blockers6 := if fw1Blocked then blockers5 ++ ["fw1_finite_cannot_certify_eternal:验⊭"] else blockers5
  let blockers7 := if hasRu then blockers6 ++ ["unmapped_yet:如"] else blockers6
  let blockers8 := if !finalDebts.isEmpty then blockers7 ++ ["open_debts"] else blockers7
  let blockers9 := if hasUnprunedFork then blockers8 ++ ["open_meta_fork:当"] else blockers8
  let sealBlockers := if hasNegated then blockers9 ++ ["negated_clause_blocks_positive_seal"] else blockers9

  let sealable := computeSealable (!clauseRecs.isEmpty) hasSemanticContent hasPredOrWitness finalMode
    fw1Blocked (!hasRu) finSt.conflicts.isEmpty finSt.retiredSteps.isEmpty
    finalDebts.isEmpty (!hasUnprunedFork) (!hasNegated)

  let (verdict, vReason) := computeVerdict (!clauseRecs.isEmpty) hasSemanticContent hasPredOrWitness
    (!finSt.conflicts.isEmpty) (!finSt.retiredSteps.isEmpty) (!finalDebts.isEmpty)
    hasUnprunedFork hasNegated finalMode

  let infoPreserved := computeInfoPreserved finSt allNormCs unmappedYet

  { rawText := text
  , contextText := context
  , normalizedText := normTxt
  , clauses := clauseRecs
  , verdict := verdict
  , verdictReason := vReason
  , mode := finalMode
  , sealable := sealable
  , sealBlockers := sealBlockers
  , informationPreserved := infoPreserved
  , carriers := finSt.carriers
  , relations := finSt.relations
  , dischargedWitnesses := finSt.discharged
  , openDebts := finalDebts
  , metaForks := finSt.metaForks
  , retiredSteps := finSt.retiredSteps
  , conflicts := finSt.conflicts
  , modeSplit := { liS1 := finSt.liS1, yanS2 := finSt.yanS2, yuanS3 := finSt.yuanS3, duU := finSt.duU }
  , idiomsProtected := idiomsProtected
  , unmappedYet := unmappedYet
  , fw1FiniteEternalBlocked := fw1Blocked
  }

def abduceWithContext (context text : String) : WorkingSituation :=
  let allNormCs := allNormOf context text
  let res := runAbduceCtx allNormCs (checkFW1Chars allNormCs) context text
  abduceOfRun context text allNormCs res.1 res.2

def abduceText (text : String) : WorkingSituation :=
  abduceWithContext "" text

end WenLiAbduce
