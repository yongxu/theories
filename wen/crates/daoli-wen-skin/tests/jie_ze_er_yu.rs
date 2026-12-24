//! 「竭泽而渔」: the page for readers shows lines of the checked chapter, not a copy that
//! may have drifted from it. (That some answers are undetermined is proved in the chapter,
//! by pairs of situations with opposite answers.)

use daoli_wen_skin::classical::general::compile_document;

const CHAPTER: &str = include_str!("../../../examples/general/jie_ze_er_yu.gwen");
const PAGE: &str = include_str!("../../../examples/general/jie_ze_er_yu.html");

fn one_line(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn every_wen_line_on_the_page_is_in_the_checked_chapter() {
    compile_document(CHAPTER).unwrap_or_else(|e| panic!("{e:?}"));
    let chapter = one_line(CHAPTER);
    // The words for the five ways a fish can be are underlined on the page.
    let page = PAGE.replace("<i>", "").replace("</i>", "");
    let lines: Vec<_> =
        page.split("<code class=\"wen\">").skip(1).map(|s| one_line(s.split("</code>").next().unwrap())).collect();
    assert!(lines.len() >= 5, "found only {} lines of Wen on the page", lines.len());
    for line in lines {
        assert!(chapter.contains(&line), "not in the chapter: {line}");
    }
}
