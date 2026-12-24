//! 「竭泽而渔」: the page for readers shows lines of the checked chapter and what the program
//! writes them out as, not copies that may have drifted from them. (That the premise which the
//! source leaves unsaid is needed is shown in the chapter, by an example without it.)

use daoli_wen_skin::classical::general::{compile_document, render_carried};

const CHAPTER: &str = include_str!("../../../examples/general/jie_ze_er_yu.gwen");
const PAGE: &str = include_str!("../../../examples/general/jie_ze_er_yu.html");

fn one_line(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn on_the_page(class: &str) -> Vec<String> {
    let mark = format!("<code class=\"{class}");
    let after = PAGE.split(&mark).skip(1).map(|s| s.split_once('>').unwrap().1);
    after.map(|s| one_line(s.split("</code>").next().unwrap())).collect()
}

#[test]
fn the_page_shows_what_was_checked() {
    let bundle = compile_document(CHAPTER).unwrap_or_else(|e| panic!("{e:?}"));
    let chapter = one_line(CHAPTER);
    let lines = on_the_page("wen");
    assert!(lines.len() >= 8, "found only {} lines of Wen on the page", lines.len());
    for line in lines {
        assert!(chapter.contains(&line), "not in the chapter: {line}");
    }
    let written_out = render_carried(bundle.chapters.last().unwrap());
    let shown = on_the_page("full");
    assert!(!shown.is_empty());
    for line in shown {
        assert!(written_out.contains(&line), "not what the program writes: {line}");
    }
    assert!(written_out.contains("所承的这些可以同时成立，见例 泽之例"));
    assert!(!written_out.contains("没有例子说明"), "every law's premises are shown to go together");
}
