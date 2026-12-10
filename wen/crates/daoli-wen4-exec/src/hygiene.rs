//! Zero-Western-Skeleton and Zero-Retired-Token static hygiene gate (`wen4_grammar_v1`).

use alloc::string::ToString;

use crate::error::ExecError;

const FORBIDDEN_WESTERN: &[&str] = &[
    "(", ")", "[", "]", "{", "}", "->", "=>", ":", ";", "@", ".{", "——",
];

const RETIRED_TOKENS: &[&str] = &["并证", "称", "迭", "略", "谬"];

/// Verify a Wen 4.0 source string has zero Western brackets/ASCII skeletons and zero retired tokens
/// outside literal `「...」` / `『...』` quotation passages.
pub fn check_wen4_hygiene(source: &str) -> Result<(), ExecError> {
    let mut quote_depth = 0usize;
    let mut inner_quote = 0usize;
    let mut pos = 0usize;

    while pos < source.len() {
        let rest = &source[pos..];
        let ch = rest.chars().next().unwrap();

        if ch == '「' {
            quote_depth += 1;
            pos += ch.len_utf8();
            continue;
        }
        if ch == '」' {
            quote_depth = quote_depth.saturating_sub(1);
            pos += ch.len_utf8();
            continue;
        }
        if ch == '『' {
            inner_quote += 1;
            pos += ch.len_utf8();
            continue;
        }
        if ch == '』' {
            inner_quote = inner_quote.saturating_sub(1);
            pos += ch.len_utf8();
            continue;
        }

        if quote_depth == 0 && inner_quote == 0 {
            if ch.is_ascii_alphabetic() {
                return Err(ExecError::WesternSkeletonForbidden {
                    token: ch.to_string(),
                    offset: pos,
                });
            }
            for &tok in FORBIDDEN_WESTERN {
                if rest.starts_with(tok) {
                    return Err(ExecError::WesternSkeletonForbidden {
                        token: tok.to_string(),
                        offset: pos,
                    });
                }
            }
            for &ret in RETIRED_TOKENS {
                if rest.starts_with(ret) {
                    return Err(ExecError::RetiredLegacyToken {
                        token: ret.to_string(),
                        offset: pos,
                    });
                }
            }
            // Standalone `化` is retired; only `细化` (DECL-05) or `规范化`/`同构化` is permitted if explicit `细化`.
            if ch == '化' {
                let prev_ch = source[..pos].chars().next_back();
                if prev_ch != Some('细') {
                    return Err(ExecError::RetiredLegacyToken {
                        token: "化".to_string(),
                        offset: pos,
                    });
                }
            }
        }

        pos += ch.len_utf8();
    }

    Ok(())
}
