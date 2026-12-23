//! 「使」 end to end: the checked chapter, sentences that use it from another
//! chapter, and false sentences the compiler or kernel must refuse.

use daoli_wen_skin::classical::general::GeneralSession;
use std::path::{Path, PathBuf};

const SHI: &str = include_str!("../../../examples/general/shi_intervention.gwen");

/// Compile the 「使」 chapter, then a separate chapter that says `body`.
fn say(body: &str) -> Result<(), String> {
    let mut sess = GeneralSession::with_bootstrap().unwrap();
    let doc = format!("{SHI}\n篇 USE-SHI 「用使」 「UseShi」。\n引 DAO-SHI-INTERVENTION。\n{body}\n");
    let bundle = sess.compile(&doc).map_err(|e| e.to_string())?;
    assert_eq!(bundle.chapters.len(), 2);
    for ch in &bundle.chapters {
        assert!(ch.dual_edition_verified, "{} zh/en editions differ", ch.id);
        assert_eq!(ch.wall_bits, 0, "{} must stay in pure 理", ch.id);
    }
    Ok(())
}

#[test]
fn true_sentences_about_shi_are_accepted() {
    // Seeing: left alone, rooster and day agree.
    say("律曰 甲|use_a (s : 晨景) : 景读 鸡 (任 晨机构 随晨 s) = 景读 天 (任 晨机构 随晨 s) 证 := 展。").unwrap();
    // Doing: making the rooster crow leaves the day as it would have been.
    say("律曰 乙|use_b (s : 晨景) : 景读 天 (使 晨机构 随晨 鸡 鸣 s) = 景读 天 (任 晨机构 随晨 s) 证 := 展。").unwrap();
    // A lemma from the chapter can be cited.
    say("律曰 丁|use_d (s : 晨景) : 景读 天 (任 晨机构 随晨 (使 晨机构 随晨 晨 亮 s)) = 真然 证 := 使晨亮再任则天明 s。").unwrap();
}

#[test]
fn false_sentences_about_shi_are_refused() {
    let cases = [
        // Crowing brings the day. One step cannot tell, so take the step after it.
        ("律曰 伪|bad (s : 晨景) : 景读 天 (任 晨机构 随晨 (使 晨机构 随晨 鸡 鸣 s)) = 真然 证 := 展。", "E-GEN-REFL"),
        // What holds when left alone still holds after 使.
        ("律曰 伪|bad (s : 晨景) : 景读 鸡 (使 晨机构 随晨 鸡 鸣 s) = 景读 天 (使 晨机构 随晨 鸡 鸣 s) 证 := 展。", "E-GEN-REFL"),
        // The same, passing the seeing law off as its proof.
        ("律曰 伪|bad (s : 晨景) : 景读 鸡 (使 晨机构 随晨 鸡 鸣 s) = 景读 天 (使 晨机构 随晨 鸡 鸣 s) 证 := 闻鸡知明 s。", "TypeMismatch"),
        // An undefined character inside the sentence.
        ("律曰 伪|bad (s : 晨景) : 景读 天 (使 晨机构 随晨 狗 鸣 s) = 景读 天 (任 晨机构 随晨 s) 证 := 展。", "E-GEN-UNBOUND"),
    ];
    for (body, why) in cases {
        let err = say(body).expect_err(body);
        assert!(err.contains(why), "{body}\nrefused for another reason: {err}");
    }
    // 展 failing only means two sides do not compute alike. The first two are false outright:
    say("律曰 真甲|neg_a : ¬ (∀ (s : 晨景), 景读 天 (任 晨机构 随晨 (使 晨机构 随晨 鸡 鸣 s)) = 真然) 证 := 使鸡鸣再任未必天明。").unwrap();
    say("律曰 真乙|neg_b : ¬ (∀ (s : 晨景), 景读 鸡 (使 晨机构 随晨 鸡 鸣 s) = 景读 天 (使 晨机构 随晨 鸡 鸣 s)) 证 := 使鸡鸣则鸡天可异。").unwrap();
    // Exchanging the two roles is refused, by the types alone: both sides are the same words.
    let err = say("律曰 伪|bad (s : 晨景) : 景读 天 (使 晨机构 随晨 鸣 鸡 s) = 景读 天 (使 晨机构 随晨 鸣 鸡 s) 证 := 展。").unwrap_err();
    assert!(err.contains("TypeMismatch"), "{err}");
}

/// A system the chapter knows nothing about: a sluice that lets water through.
const SLUICE: &str = r#"
立型 塘处|PondChan 归 塘处归|PondChan.rec : Type 0
  | 构 闸|PondChan.gate : 塘处
  | 构 水|PondChan.water : 塘处。
立型 塘景|Pond 归 塘景归|Pond.rec : Type 0
  | 构 塘立|Pond.mk (g : 然否) (w : 然否) : 塘景。
定义 塘读|pond_read (i : 塘处) (s : 塘景) : 然否 :=
  析 s 归 (λ (_ : 塘景) => 然否) {
    | 塘立 (g w) => 析 i 归 (λ (_ : 塘处) => 然否) { | 闸 () => g | 水 () => w }
  }。
定义 塘换|pond_override (sys : 塘处 → (塘景 → 然否)) (i : 塘处) (m : 塘景 → 然否) (j : 塘处) : 塘景 → 然否 :=
  析 i 归 (λ (_ : 塘处) => 塘景 → 然否) {
    | 闸 () => 析 j 归 (λ (_ : 塘处) => 塘景 → 然否) { | 闸 () => m | 水 () => sys 水 }
    | 水 () => 析 j 归 (λ (_ : 塘处) => 塘景 → 然否) { | 闸 () => sys 闸 | 水 () => m }
  }。
律曰 塘换中|pond_override_eq (sys : 塘处 → (塘景 → 然否)) (i : 塘处) (m : 塘景 → 然否) : 塘换 sys i m i = m
  证 := 析 i 归 (λ (k : 塘处) => 塘换 sys k m k = m) { | 闸 () => 展 | 水 () => 展 }。
律曰 塘换外|pond_override_ne (sys : 塘处 → (塘景 → 然否)) (i : 塘处) (m : 塘景 → 然否) (j : 塘处) :
  ¬ (j = i) → 塘换 sys i m j = sys j
  证 := 析 i 归 (λ (k : 塘处) => ¬ (j = k) → 塘换 sys k m j = sys j) {
    | 闸 () => 析 j 归 (λ (l : 塘处) => ¬ (l = 闸) → 塘换 sys 闸 m l = sys l) {
        | 闸 () => λ (h : ¬ (闸 = 闸)) => 空消命 (塘换 sys 闸 m 闸 = sys 闸) (h 展)
        | 水 () => λ (_ : ¬ (水 = 闸)) => 展 }
    | 水 () => 析 j 归 (λ (l : 塘处) => ¬ (l = 水) → 塘换 sys 水 m l = sys l) {
        | 闸 () => λ (_ : ¬ (闸 = 水)) => 展
        | 水 () => λ (h : ¬ (水 = 水)) => 空消命 (塘换 sys 水 m 水 = sys 水) (h 展) }
  }。
定义 随闸|pond_follow (_i : 塘处) (s : 塘景) : 然否 := 塘读 闸 s。
定义 塘机构|pond_system : (@ 机构 0 0 0 0) 塘景 塘处 (λ (_ : 塘处) => 然否) (塘景 → 然否) :=
  (@ 机构立 0 0 0 0) 塘景 塘处 (λ (_ : 塘处) => 然否) (塘景 → 然否) 塘读 随闸
    (λ (sys : 塘处 → (塘景 → 然否)) (s : 塘景) => 塘立 (sys 闸 s) (sys 水 s)) 塘换 塘换中 塘换外。
定义 开|pond_open (_s : 塘景) : 然否 := 真然。
"#;

#[test]
fn shi_works_on_a_system_the_chapter_does_not_know() {
    // Open the sluice, then leave it alone: the water comes.
    say(&format!("{SLUICE}\n律曰 使闸开则水至|pond_a (s : 塘景) : 塘读 水 (任 塘机构 随闸 (使 塘机构 随闸 闸 开 s)) = 真然 证 := 展。")).unwrap();
    // Put water there, then leave it alone: the sluice is not thereby open.
    let err = say(&format!("{SLUICE}\n律曰 使水至则闸开|pond_b (s : 塘景) : 塘读 闸 (任 塘机构 随闸 (使 塘机构 随闸 水 开 s)) = 真然 证 := 展。")).unwrap_err();
    assert!(err.contains("E-GEN-REFL"), "{err}");
    // It is false outright: a shut sluice stays shut.
    say(&format!("{SLUICE}\n律曰 使水至未必闸开|pond_c : ¬ (∀ (s : 塘景), 塘读 闸 (任 塘机构 随闸 (使 塘机构 随闸 水 开 s)) = 真然) 证 := 函 h => 真异假 ((@ 同对 1) 然否 假然 真然 (h (塘立 假然 假然)))。")).unwrap();
}

/// The same places under other mechanisms are another world, and the sentence says which.
#[test]
fn what_shi_says_depends_on_the_mechanisms_named() {
    // Everything follows the dawn; or everything stays as it is.
    let still = "定义 各守|stay (i : 三处) (s : 晨景) : 然否 := 景读 i s。";
    let law = |sys: &str, day: &str| {
        format!("{still}\n律曰 甲|use_a (s : 晨景) : 景读 天 (任 晨机构 {sys} s) = 景读 {day} s 证 := 展。")
    };
    say(&law("随晨", "晨")).unwrap();
    say(&law("各守", "天")).unwrap();
    for (sys, day) in [("各守", "晨"), ("随晨", "天")] {
        let err = say(&law(sys, day)).unwrap_err();
        assert!(err.contains("E-GEN-REFL"), "{err}");
    }
    // A sentence that does not say which world is refused.
    for (unsaid, why) in [("任 s", "E-GEN-UNSOLVED-META"), ("任 晨机构 s", "TypeMismatch"), ("使 鸡 鸣 s", "E-GEN-UNSOLVED-META")] {
        let err = say(&format!("律曰 伪|bad (s : 晨景) : 景读 天 ({unsaid}) = 景读 天 ({unsaid}) 证 := 展。")).unwrap_err();
        assert!(err.contains(why), "{unsaid}\nrefused for another reason: {err}");
    }
}

fn gwen_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            gwen_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "gwen") {
            out.push(path);
        }
    }
}

/// Exactly one file of the General corpus writes 「定义 使|」. This reads the text, so it
/// would miss a second 使 brought in another way.
#[test]
fn shi_is_defined_once_in_the_general_corpus() {
    let mut files = Vec::new();
    gwen_files(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/general"), &mut files);
    let owners: Vec<_> = files
        .iter()
        .filter(|p| std::fs::read_to_string(p).unwrap().contains("定义 使|"))
        .map(|p| p.file_name().unwrap().to_string_lossy().into_owned())
        .collect();
    assert_eq!(owners, ["shi_intervention.gwen"]);
}
