//! Native and browser hosts use the very same reader and kernel.
use daoli_wen_skin::classical::art::{check, check_native};

#[cfg(not(target_arch = "wasm32"))]
fn main() {
    use std::io::{self, Read};
    let mut source = String::new();
    io::stdin().read_to_string(&mut source).expect("UTF-8");
    let mode = std::env::args().nth(1);
    if mode.as_deref() == Some("--native") {
        let (english, face, root) = check_native(&source).unwrap_or_else(|msg| {
            eprintln!("{msg}");
            std::process::exit(1)
        });
        eprintln!("Face {face}\nRoot {root}");
        print!("{english}");
        return;
    }
    let page = check(&source).unwrap_or_else(|msg| {
        eprintln!("{msg}");
        std::process::exit(1)
    });
    for r in page.readings {
        eprintln!("第{}句　{}\n{}", r.sentence, r.title, r.detail);
    }
    eprintln!("Face {}\nRoot {}", page.face, page.root);
    match mode.as_deref() {
        Some("--en") => print!("{}", page.english),
        None => print!("{}", page.chinese),
        _ => {
            eprintln!("wen_art [--en] < page.txt 或 wen_art --native < book.wenz");
            std::process::exit(2)
        }
    }
}

#[cfg(target_arch = "wasm32")]
fn main() {}

#[cfg(target_arch = "wasm32")]
mod browser {
    use std::cell::RefCell;
    thread_local!(
        static INPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
        static OUTPUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    );
    #[no_mangle]
    pub extern "C" fn art_begin() {
        INPUT.with_borrow_mut(Vec::clear);
        OUTPUT.with_borrow_mut(Vec::clear);
    }
    #[no_mangle]
    pub extern "C" fn art_push_byte(byte: u8) {
        INPUT.with_borrow_mut(|s| {
            if s.len() <= 1 << 20 {
                s.push(byte)
            }
        });
    }
    #[no_mangle]
    pub extern "C" fn art_check_native() -> usize {
        let result = INPUT.with_borrow(|s| {
            std::str::from_utf8(s)
                .map_err(|_| String::from("请用 UTF-8。"))
                .and_then(super::check_native)
        });
        output(match result {
            Err(msg) => format!("error\0{msg}"),
            Ok((en, face, root)) => format!("ok\0{en}\0{face}\0{root}"),
        })
    }

    // NUL never occurs in an accepted page. Avoid a second parser or
    // serialization dependency; the host copies the bytes before reentry.
    #[no_mangle]
    pub extern "C" fn art_verify() -> usize {
        let result = INPUT.with_borrow(|s| {
            std::str::from_utf8(s)
                .map_err(|_| String::from("请用 UTF-8。"))
                .and_then(super::check)
        });
        let text = match result {
            Err(msg) => format!("error\0{msg}"),
            Ok(p) => {
                let mut parts = vec![String::from("ok"), p.chinese, p.english, p.face, p.root];
                for r in p.readings {
                    parts.extend([r.sentence.to_string(), r.title, r.detail]);
                }
                parts.join("\0")
            }
        };
        output(text)
    }

    fn output(text: String) -> usize {
        OUTPUT.with_borrow_mut(|out| {
            *out = text.into_bytes();
            out.len()
        })
    }
    #[no_mangle]
    pub extern "C" fn art_result_ptr() -> *const u8 {
        OUTPUT.with_borrow(|out| out.as_ptr())
    }
}
