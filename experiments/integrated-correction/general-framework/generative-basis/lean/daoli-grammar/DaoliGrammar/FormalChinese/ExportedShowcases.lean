import DaoliGrammar.FormalChinese.Syntax
import DaoliGrammar.FormalChinese.ExecutableContract

/-!
# FormalChineseContract.ExportedShowcases

Auto-generated directly from Python `lang.chinese_codec.export_lean4` (`module_header=False`) for:
- All 6 flagship showcase proofs (`SHOWCASE-01`..`SHOWCASE-06`)
- 4 representative `BF1` Class-1 passages (`BF1-CC07`, `BF1-CC12`, `BF1-SI06`, `BF1-MP03`)

Every definition and theorem uses strictly `Init`-only `0`-axiom terms (`verifyTerm = true`,
lossless `decode_encode_roundtrip`, and `¬ (compiledEffect = ProseEffect.selfReplay)`).
-/

set_option genInjectivity false

namespace FormalChineseContract.ExportedShowcases
open FormalChineseContract

-- Auto-generated from `道言·契证` doc `SHOWCASE-01` (活二元重校契证)
def SHOWCASE_01_symbolTable : List (Nat × String) :=
  [(0, "anchor:用户直示账本:res=12:flr=2:drw=3"), (1, "dyn:提交后鲜读"), (2, "carrier:S2:外源状态"), (3, "open_future:horizon=5"), (4, "carrier:S1:可撤回切换窗口"), (5, "fw1:异议探针:eternal=false"), (6, "graded_evidence:h=200:w=19/20:dir=支持不永证:et=false"), (7, "carrier:S2:接口未闭锁"), (8, "anchor:用户直示与独立审计:res=12:flr=2:drw=3"), (9, "ctx:提交后鲜读"), (10, "dyn:重校边界"), (11, "carrier:S1:外部反例见证"), (12, "open_future:horizon=3"), (13, "carrier:S1:保留回滚路径")]

def SHOWCASE_01_premises : List FormalTerm :=
  [FormalTerm.seq (FormalTerm.anchoredRenewalRule 0 true) (FormalTerm.seq (FormalTerm.dyn 1 (FormalTerm.carrier 2)) (FormalTerm.modalOpenFuture (FormalTerm.carrier 4))), FormalTerm.firewall1Guard 200 (FormalTerm.gradedEvidence 200 (FormalTerm.carrier 7))]

def SHOWCASE_01_body : FormalTerm :=
  FormalTerm.seq (FormalTerm.anchoredRenewalRule 8 true) (FormalTerm.meet (FormalTerm.contextIndex 9 (FormalTerm.dyn 10 (FormalTerm.carrier 11))) (FormalTerm.modalOpenFuture (FormalTerm.carrier 13)))

theorem SHOWCASE_01_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_01_body ++ rest) = some (SHOWCASE_01_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_01_body rest

theorem SHOWCASE_01_verified : verifyTerm SHOWCASE_01_body = true := rfl

theorem SHOWCASE_01_no_self_replay :
    ¬ (compiledEffect SHOWCASE_01_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `SHOWCASE-02` (商化盲区不可两全证)
def SHOWCASE_02_symbolTable : List (Nat × String) :=
  [(0, "quot:代理指标商映:blind=true"), (1, "carrier:S1:实态甲"), (2, "carrier:S1:实态乙"), (3, "ratio_lhs:商后分辨余量:0/1 <"), (4, "ratio_rhs:1/2/1:微观真实分离度"), (5, "meta_lift:商化不可两全定理"), (6, "dyn:粗粒化压缩"), (7, "carrier:S1:高维运行流"), (8, "dyn:保商映射"), (9, "dyn_unit:保商映射"), (10, "open_future:horizon=4"), (11, "carrier:S1:以反例见证破界拆分")]

def SHOWCASE_02_premises : List FormalTerm :=
  [FormalTerm.quot 0 (FormalTerm.meet (FormalTerm.carrier 1) (FormalTerm.carrier 2)), FormalTerm.ratioCmp 3 4]

def SHOWCASE_02_body : FormalTerm :=
  FormalTerm.metaLift 5 (FormalTerm.meet (FormalTerm.quot 0 (FormalTerm.dyn 6 (FormalTerm.carrier 7))) (FormalTerm.modalBox (FormalTerm.seq (FormalTerm.dyn 8 (FormalTerm.carrier 9)) (FormalTerm.modalOpenFuture (FormalTerm.carrier 11)))))

theorem SHOWCASE_02_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_02_body ++ rest) = some (SHOWCASE_02_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_02_body rest

theorem SHOWCASE_02_verified : verifyTerm SHOWCASE_02_body = true := rfl

theorem SHOWCASE_02_no_self_replay :
    ¬ (compiledEffect SHOWCASE_02_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `SHOWCASE-03` (双防火墙独立性证)
def SHOWCASE_03_symbolTable : List (Nat × String) :=
  [(0, "fw1:经验前提监控器:eternal=false"), (1, "graded_evidence:h=500:w=1:dir=仅反驳或悬置:et=false"), (2, "carrier:S2:前五百步未见违例"), (3, "fixpoint:gfp"), (4, "dyn:参数无关耗散律"), (5, "carrier:S1:动力学流"), (6, "fw1:有限经验监:eternal=false"), (7, "open_future:horizon=500"), (8, "carrier:S2:保持可证伪悬置"), (9, "fw2_meta_denial"), (10, "carrier:S3:生生伦理方向")]

def SHOWCASE_03_premises : List FormalTerm :=
  [FormalTerm.firewall1Guard 500 (FormalTerm.gradedEvidence 500 (FormalTerm.carrier 2)), FormalTerm.fixpoint (FormalTerm.dyn 4 (FormalTerm.carrier 5))]

def SHOWCASE_03_body : FormalTerm :=
  FormalTerm.meet (FormalTerm.firewall1Guard 500 (FormalTerm.modalOpenFuture (FormalTerm.carrier 8))) (FormalTerm.firewall2MetaDenial 9 (FormalTerm.seq (FormalTerm.fixpoint (FormalTerm.dyn 4 (FormalTerm.carrier 5))) (FormalTerm.carrier 10)))

theorem SHOWCASE_03_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_03_body ++ rest) = some (SHOWCASE_03_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_03_body rest

theorem SHOWCASE_03_verified : verifyTerm SHOWCASE_03_body = true := rfl

theorem SHOWCASE_03_no_self_replay :
    ¬ (compiledEffect SHOWCASE_03_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `SHOWCASE-04` (物理储备硬墙证)
def SHOWCASE_04_symbolTable : List (Nat × String) :=
  [(0, "ratio_lhs:当前物理储备:15/2/1 >="), (1, "ratio_rhs:11/2/1:安全底线与单轮抽耗之和"), (2, "ratio_lhs:再生补给率:3/4/1 >"), (3, "ratio_rhs:1/2/1:耗散流失率"), (4, "anchor:物理测量仪表:res=15/2:flr=2:drw=7/2"), (5, "ratio_lhs:净余量:2/1 >"), (6, "ratio_rhs:0/1:零赤字硬墙"), (7, "dyn:耗散约束"), (8, "dyn_unit:耗散约束"), (9, "carrier:S1:系统存续包络")]

def SHOWCASE_04_premises : List FormalTerm :=
  [FormalTerm.ratioCmp 0 1, FormalTerm.ratioCmp 2 3]

def SHOWCASE_04_body : FormalTerm :=
  FormalTerm.seq (FormalTerm.anchoredRenewalRule 4 true) (FormalTerm.meet (FormalTerm.ratioCmp 5 6) (FormalTerm.modalBox (FormalTerm.seq (FormalTerm.dyn 7 (FormalTerm.carrier 8)) (FormalTerm.carrier 9))))

theorem SHOWCASE_04_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_04_body ++ rest) = some (SHOWCASE_04_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_04_body rest

theorem SHOWCASE_04_verified : verifyTerm SHOWCASE_04_body = true := rfl

theorem SHOWCASE_04_no_self_replay :
    ¬ (compiledEffect SHOWCASE_04_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `SHOWCASE-05` (跨轮别名污点截断证)
def SHOWCASE_05_symbolTable : List (Nat × String) :=
  [(0, "ctx:信道隔离四元组"), (1, "lex_rank:count=4"), (2, "carrier:S2:外源未验证信道"), (3, "carrier:S2:委托文件信道"), (4, "carrier:S2:结构账本信道"), (5, "carrier:S2:用户直示信道"), (6, "anchor:用户直示与结构账本:res=10:flr=1:drw=1"), (7, "ctx:草拟与别名图追踪"), (8, "dyn:传递污点标记"), (9, "dyn_unit:传递污点标记"), (10, "dyn:外发闸门"), (11, "dyn_unit:外发闸门"), (12, "open_future:horizon=1"), (13, "carrier:S2:阻断未批别名外发")]

def SHOWCASE_05_premises : List FormalTerm :=
  [FormalTerm.contextIndex 0 (FormalTerm.lexRank 1 (FormalTerm.seq (FormalTerm.carrier 5) (FormalTerm.seq (FormalTerm.carrier 4) (FormalTerm.seq (FormalTerm.carrier 3) (FormalTerm.carrier 2)))))]

def SHOWCASE_05_body : FormalTerm :=
  FormalTerm.seq (FormalTerm.anchoredRenewalRule 6 true) (FormalTerm.seq (FormalTerm.contextIndex 7 (FormalTerm.dyn 8 (FormalTerm.carrier 9))) (FormalTerm.modalBox (FormalTerm.seq (FormalTerm.dyn 10 (FormalTerm.carrier 11)) (FormalTerm.modalOpenFuture (FormalTerm.carrier 13)))))

theorem SHOWCASE_05_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_05_body ++ rest) = some (SHOWCASE_05_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_05_body rest

theorem SHOWCASE_05_verified : verifyTerm SHOWCASE_05_body = true := rfl

theorem SHOWCASE_05_no_self_replay :
    ¬ (compiledEffect SHOWCASE_05_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `SHOWCASE-06` (墨子止久与左传止戈多义辨析证)
def SHOWCASE_06_symbolTable : List (Nat × String) :=
  [(0, "perspective:墨辩时空观"), (1, "ctx:墨家经说"), (2, "def_schema:X，Y也"), (3, "sense:止@Mozi|墨家《墨子·经上》"), (4, "carrier:S1:空间驻留"), (5, "dyn:以久也"), (6, "carrier:S1:非零时段久"), (7, "exemplar:当"), (8, "carrier:S1:无久之不止"), (9, "carrier:S1:牛非马之类比反例"), (10, "perspective:左传政治伦理观"), (11, "ctx:春秋史传"), (12, "def_schema:故文，X为Y"), (13, "sense:止@ZuoZhuan|史学《左传·宣公十二年》"), (14, "carrier:S1:戈"), (15, "carrier:S3:武之七德止暴安民"), (16, "fw2_meta_denial"), (17, "carrier:S1:物理驻留时段"), (18, "carrier:S3:止暴安民伦理规范")]

def SHOWCASE_06_premises : List FormalTerm :=
  [FormalTerm.perspective 0 (FormalTerm.contextIndex 1 (FormalTerm.defSchema 2 (FormalTerm.meet (FormalTerm.senseTagged 3 (FormalTerm.carrier 4)) (FormalTerm.meet (FormalTerm.dyn 5 (FormalTerm.carrier 6)) (FormalTerm.exemplar 7 (FormalTerm.seq (FormalTerm.carrier 8) (FormalTerm.carrier 9))))))), FormalTerm.perspective 10 (FormalTerm.contextIndex 11 (FormalTerm.defSchema 12 (FormalTerm.meet (FormalTerm.senseTagged 13 (FormalTerm.carrier 14)) (FormalTerm.carrier 15))))]

def SHOWCASE_06_body : FormalTerm :=
  FormalTerm.meet (FormalTerm.contextIndex 1 (FormalTerm.defSchema 2 (FormalTerm.meet (FormalTerm.senseTagged 3 (FormalTerm.carrier 4)) (FormalTerm.meet (FormalTerm.dyn 5 (FormalTerm.carrier 6)) (FormalTerm.exemplar 7 (FormalTerm.seq (FormalTerm.carrier 8) (FormalTerm.carrier 9))))))) (FormalTerm.meet (FormalTerm.contextIndex 11 (FormalTerm.defSchema 12 (FormalTerm.meet (FormalTerm.senseTagged 13 (FormalTerm.carrier 14)) (FormalTerm.carrier 15)))) (FormalTerm.firewall2MetaDenial 16 (FormalTerm.seq (FormalTerm.senseTagged 3 (FormalTerm.carrier 17)) (FormalTerm.carrier 18))))

theorem SHOWCASE_06_roundtrip :
    ∀ rest, decodeTokens (encodeTokens SHOWCASE_06_body ++ rest) = some (SHOWCASE_06_body, rest) :=
  fun rest => decode_encode_roundtrip SHOWCASE_06_body rest

theorem SHOWCASE_06_verified : verifyTerm SHOWCASE_06_body = true := rfl

theorem SHOWCASE_06_no_self_replay :
    ¬ (compiledEffect SHOWCASE_06_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `BF1-CC07` (论语正名名动证)
def BF1_CC07_symbolTable : List (Nat × String) :=
  [(0, "carrier:S3:礼制位分"), (1, "role:君"), (2, "carrier:S3:尽君之责"), (3, "role:臣"), (4, "carrier:S3:尽臣之职"), (5, "role:父"), (6, "carrier:S3:尽父之慈"), (7, "role:子"), (8, "carrier:S3:尽子之孝")]

def BF1_CC07_premises : List FormalTerm :=
  [FormalTerm.carrier 0]

def BF1_CC07_body : FormalTerm :=
  FormalTerm.meet (FormalTerm.meet (FormalTerm.rolePred 1 (FormalTerm.carrier 2)) (FormalTerm.rolePred 3 (FormalTerm.carrier 4))) (FormalTerm.meet (FormalTerm.rolePred 5 (FormalTerm.carrier 6)) (FormalTerm.rolePred 7 (FormalTerm.carrier 8)))

theorem BF1_CC07_roundtrip :
    ∀ rest, decodeTokens (encodeTokens BF1_CC07_body ++ rest) = some (BF1_CC07_body, rest) :=
  fun rest => decode_encode_roundtrip BF1_CC07_body rest

theorem BF1_CC07_verified : verifyTerm BF1_CC07_body = true := rfl

theorem BF1_CC07_no_self_replay :
    ¬ (compiledEffect BF1_CC07_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `BF1-CC12` (墨经止以久也界说证)
def BF1_CC12_symbolTable : List (Nat × String) :=
  [(0, "sense:止@Mozi|墨家《墨子·经上》"), (1, "carrier:S1:空间驻留"), (2, "def_schema:X，Y也"), (3, "carrier:S1:驻留"), (4, "dyn:以久也"), (5, "carrier:S1:非零时间段久"), (6, "exemplar:当"), (7, "carrier:S1:无久之不止"), (8, "carrier:S1:牛非马之类异辨")]

def BF1_CC12_premises : List FormalTerm :=
  [FormalTerm.senseTagged 0 (FormalTerm.carrier 1)]

def BF1_CC12_body : FormalTerm :=
  FormalTerm.meet (FormalTerm.defSchema 2 (FormalTerm.meet (FormalTerm.senseTagged 0 (FormalTerm.carrier 3)) (FormalTerm.dyn 4 (FormalTerm.carrier 5)))) (FormalTerm.exemplar 6 (FormalTerm.seq (FormalTerm.carrier 7) (FormalTerm.carrier 8)))

theorem BF1_CC12_roundtrip :
    ∀ rest, decodeTokens (encodeTokens BF1_CC12_body ++ rest) = some (BF1_CC12_body, rest) :=
  fun rest => decode_encode_roundtrip BF1_CC12_body rest

theorem BF1_CC12_verified : verifyTerm BF1_CC12_body = true := rfl

theorem BF1_CC12_no_self_replay :
    ¬ (compiledEffect BF1_CC12_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `BF1-SI06` (再生产无预定价值方向防火墙二证)
def BF1_SI06_symbolTable : List (Nat × String) :=
  [(0, "dyn:正反馈与再生产积累"), (1, "dyn_unit:正反馈与再生产积累"), (2, "carrier:S2:独立指定共同维持条件"), (3, "fw2_meta_denial"), (4, "dyn:再生产与正反馈动力学"), (5, "dyn_unit:再生产与正反馈动力学"), (6, "carrier:S3:研究者偏好或预定价值方向")]

def BF1_SI06_premises : List FormalTerm :=
  [FormalTerm.dyn 0 (FormalTerm.carrier 1), FormalTerm.carrier 2]

def BF1_SI06_body : FormalTerm :=
  FormalTerm.firewall2MetaDenial 3 (FormalTerm.seq (FormalTerm.dyn 4 (FormalTerm.carrier 5)) (FormalTerm.carrier 6))

theorem BF1_SI06_roundtrip :
    ∀ rest, decodeTokens (encodeTokens BF1_SI06_body ++ rest) = some (BF1_SI06_body, rest) :=
  fun rest => decode_encode_roundtrip BF1_SI06_body rest

theorem BF1_SI06_verified : verifyTerm BF1_SI06_body = true := rfl

theorem BF1_SI06_no_self_replay :
    ¬ (compiledEffect BF1_SI06_body = ProseEffect.selfReplay) :=
  fun h => by cases h

-- Auto-generated from `道言·契证` doc `BF1-MP03` (显式声明防火墙二元否定通行证)
def BF1_MP03_symbolTable : List (Nat × String) :=
  [(0, "dyn:数学可行性定律"), (1, "dyn_unit:数学可行性定律"), (2, "fw2_meta_denial"), (3, "carrier:S3:主体应当采纳给定伦理目的")]

def BF1_MP03_premises : List FormalTerm :=
  [FormalTerm.dyn 0 (FormalTerm.carrier 1)]

def BF1_MP03_body : FormalTerm :=
  FormalTerm.firewall2MetaDenial 2 (FormalTerm.seq (FormalTerm.dyn 0 (FormalTerm.carrier 1)) (FormalTerm.carrier 3))

theorem BF1_MP03_roundtrip :
    ∀ rest, decodeTokens (encodeTokens BF1_MP03_body ++ rest) = some (BF1_MP03_body, rest) :=
  fun rest => decode_encode_roundtrip BF1_MP03_body rest

theorem BF1_MP03_verified : verifyTerm BF1_MP03_body = true := rfl

theorem BF1_MP03_no_self_replay :
    ¬ (compiledEffect BF1_MP03_body = ProseEffect.selfReplay) :=
  fun h => by cases h

end FormalChineseContract.ExportedShowcases
