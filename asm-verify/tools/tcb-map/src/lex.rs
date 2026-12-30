// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Lean 4 lexical scanner: comment/string stripping, `import` edges, `@[...]` attributes,
//! and docstrings (`[OUTSIDE TCB]`, `[AUDIT/LINTER]` front-end).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]`. Shared lexical front-end for `tcb-map` and `repo-common`,
//!   so comments and string/char literals can neither mask nor trigger matches in audit tools.
//!   It never affects what the Lean kernel checks.
//! - **Purpose:** [`lex`] blanks `--` line comments, nested `/- ... -/` block comments
//!   (including `/-- ... -/` docstrings and `/-! ... -/` module docs), `"..."` strings, `r#"..."#`
//!   raw strings, and `'c'` char literals with spaces, preserving every `\n` and the byte length,
//!   so byte offsets and line numbers in the stripped code match the raw source exactly.
//!
//! # Key Types & Functions
//! - [`strip_comments_and_strings`], [`lex`] / [`Stripped`], [`Comment`], [`CommentKind`].
//! - [`ImportEdge`] / [`extract_imports`] / [`extract_imports_from_str`].
//! - [`Attribute`] / [`declaration_attributes`].
//! - [`clean_doc_comment`]: `/-- ... -/` text -> dedented docstring body.
//! - [`ident_char_before`], [`line_starts`], [`skip_ws`]: low-level byte helpers shared with
//!   `repo-common::lean_scan`.

use regex::Regex;
use std::sync::LazyLock;

// ---------------------------------------------------------------------------------------------
// Lexing
// ---------------------------------------------------------------------------------------------

/// The syntactic kind of a Lean comment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommentKind {
    /// `-- ...` up to (not including) the newline.
    Line,
    /// `/- ... -/` (nestable).
    Block,
    /// `/-- ... -/` declaration docstring.
    Doc,
    /// `/-! ... -/` module/section documentation.
    ModuleDoc,
}

/// A comment's kind and byte range `[start, end)` in the source.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Comment {
    pub kind: CommentKind,
    pub start: usize,
    pub end: usize,
}

/// Result of [`lex`]: the stripped code and every top-level comment in source order.
#[derive(Debug, Clone)]
pub struct Stripped {
    /// The source with comments and string/char literals replaced by spaces (newlines kept).
    pub code: String,
    /// Top-level comments in source order (nested block comments are part of their parent).
    pub comments: Vec<Comment>,
}

/// Blank out Lean comments (`--` line comments and nestable `/- ... -/` block comments), string
/// literals (`"..."`, `r#"..."#`), and char literals (`'c'`) with spaces, preserving `\n` line
/// breaks and byte length so line numbers and byte offsets remain exact.
pub fn strip_comments_and_strings(source: &str) -> String {
    lex(source).code
}

/// Lean 4 `Lean.isLetterLike` (`Init/Meta/Defs.lean`).
#[inline]
pub fn is_lean_letter_like(ch: char) -> bool {
    let c = ch as u32;
    ((0x03b1..=0x03c9).contains(&c) && c != 0x03bb) // Lower Greek, except λ
        || ((0x0391..=0x03a9).contains(&c) && c != 0x03a0 && c != 0x03a3) // Upper Greek, except Π, Σ
        || (0x03ca..=0x03fb).contains(&c) // Coptic letters
        || (0x1f00..=0x1ffe).contains(&c) // Polytonic Greek Extended
        || (0x2100..=0x214f).contains(&c) // Letterlike Symbols
        || (0x1d49c..=0x1d59f).contains(&c) // Mathematical Script/Double-struck/Fraktur
        || ((0x00c0..=0x00ff).contains(&c) && c != 0x00d7 && c != 0x00f7) // Latin-1 letters except ×, ÷
        || (0x0100..=0x017f).contains(&c) // Latin Extended-A
}

/// Lean 4 `Lean.isSubScriptAlnum` (`Init/Meta/Defs.lean`).
#[inline]
pub fn is_lean_subscript_alnum(ch: char) -> bool {
    let c = ch as u32;
    (0x2080..=0x2089).contains(&c)
        || (0x2090..=0x209c).contains(&c)
        || (0x1d62..=0x1d6a).contains(&c)
        || c == 0x2c7c
}

/// Lean 4 `Lean.isIdFirst` (`Init/Meta/Defs.lean`).
#[inline]
pub fn is_lean_id_first(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_' || is_lean_letter_like(ch)
}

/// Lean 4 `Lean.isIdRest` (`Init/Meta/Defs.lean`).
#[inline]
pub fn is_lean_id_rest(ch: char) -> bool {
    ch.is_ascii_alphanumeric()
        || matches!(ch, '_' | '\'' | '!' | '?')
        || is_lean_letter_like(ch)
        || is_lean_subscript_alnum(ch)
}

/// Can the character ending at byte `i` of `source` continue an identifier?
pub fn ident_char_before(source: &str, i: usize) -> bool {
    source[..i].chars().next_back().is_some_and(is_lean_id_rest)
}

/// If a Lean guillemet-escaped identifier `«...»` starts at byte `i`, return the byte offset
/// immediately past the closing `»` (or `bytes.len()` if unclosed).
#[inline]
fn skip_guillemet(bytes: &[u8], i: usize) -> Option<usize> {
    if bytes.get(i) == Some(&0xC2) && bytes.get(i + 1) == Some(&0xAB) {
        let mut k = i + 2;
        while k < bytes.len() {
            if bytes[k] == 0xC2 && bytes.get(k + 1) == Some(&0xBB) {
                return Some(k + 2);
            }
            k += 1;
        }
        Some(bytes.len())
    } else {
        None
    }
}

#[inline]
fn take_lean_digits(bytes: &[u8], mut j: usize, is_digit: fn(u8) -> bool) -> usize {
    let n = bytes.len();
    while j < n {
        if is_digit(bytes[j]) {
            j += 1;
        } else if bytes[j] == b'_' {
            let mut k = j + 1;
            while k < n && bytes[k] == b'_' {
                k += 1;
            }
            if k < n && is_digit(bytes[k]) {
                j = k + 1;
            } else {
                break;
            }
        } else {
            break;
        }
    }
    j
}

/// Scan a Lean 4 numeral starting at ASCII digit `bytes[i]` (`0b`/`0o`/`0x` base literals, `_`
/// digit separators, decimal/scientific literals without consuming `..` range operators or
/// trailing non-exponent identifiers such as `0r"\"`). Returns the byte offset past the numeral.
fn scan_lean_numeral(bytes: &[u8], i: usize) -> usize {
    let n = bytes.len();
    if bytes[i] == b'0' && i + 1 < n {
        match bytes[i + 1] {
            b'b' | b'B' => {
                let end = take_lean_digits(bytes, i + 2, |b| matches!(b, b'0' | b'1'));
                if end > i + 2 {
                    return end;
                }
            }
            b'o' | b'O' => {
                let end = take_lean_digits(bytes, i + 2, |b| matches!(b, b'0'..=b'7'));
                if end > i + 2 {
                    return end;
                }
            }
            b'x' | b'X' => {
                let end = take_lean_digits(bytes, i + 2, |b| b.is_ascii_hexdigit());
                if end > i + 2 {
                    return end;
                }
            }
            _ => {}
        }
    }
    let mut j = take_lean_digits(bytes, i, |b| b.is_ascii_digit());
    if j + 1 < n && bytes[j] == b'.' && bytes[j + 1].is_ascii_digit() {
        j = take_lean_digits(bytes, j + 1, |b| b.is_ascii_digit());
    }
    if j < n && matches!(bytes[j], b'e' | b'E') {
        let mut k = j + 1;
        if k < n && matches!(bytes[k], b'+' | b'-') {
            k += 1;
        }
        if k < n && bytes[k].is_ascii_digit() {
            j = take_lean_digits(bytes, k, |b| b.is_ascii_digit());
        }
    }
    j
}

/// If a char literal starts at byte `i` (`source[i] == '\''`), return the byte just past it.
fn char_literal_end(source: &str, i: usize) -> Option<usize> {
    let rest = &source[i + 1..];
    let mut chars = rest.char_indices();
    let (_, c) = chars.next()?;
    let body_end = match c {
        '\'' | '\n' => return None,
        '\\' => {
            let (j, e) = chars.next()?;
            let mut end = j + e.len_utf8();
            match e {
                'x' => end += 2,
                'u' if rest.get(end..)?.starts_with('{') => end += rest[end..].find('}')? + 1,
                'u' => end += 4,
                _ => {}
            }
            end
        }
        _ => c.len_utf8(),
    };
    rest.get(body_end..)?
        .starts_with('\'')
        .then_some(i + 1 + body_end + 1)
}

/// If a raw string `r"..."` / `r#"..."#` starts at byte `i`, return the byte just past it (or
/// the end of input if it is unterminated).
fn raw_string_end(source: &str, i: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    let mut j = i + 1;
    while j < bytes.len() && bytes[j] == b'#' {
        j += 1;
    }
    if bytes.get(j) != Some(&b'"') {
        return None;
    }
    let closing = format!("\"{}", "#".repeat(j - i - 1));
    let body = j + 1;
    Some(
        source[body..]
            .find(&closing)
            .map_or(source.len(), |k| body + k + closing.len()),
    )
}

/// Scan an interpolated string literal chunk (`s!"..."`, `m!"..."`, `f!"..."`) starting at
/// `start` (just after the opening `"` or closing `}` of an interpolation), blanking literal
/// bytes with spaces (preserving `\n`) until the closing `"` or an unescaped `{` interpolation
/// opener (pushing a fresh brace-depth counter onto `interp_depths` and keeping `{` intact).
fn scan_interp_str_chunk(
    source: &str,
    out: &mut [u8],
    start: usize,
    interp_depths: &mut Vec<usize>,
) -> usize {
    let bytes = source.as_bytes();
    let n = bytes.len();
    let blank = |out: &mut [u8], from: usize, to: usize| {
        for b in &mut out[from..to] {
            if *b != b'\n' {
                *b = b' ';
            }
        }
    };
    let mut j = start;
    while j < n {
        match bytes[j] {
            b'\\' => {
                let esc_len = source[j + 1..].chars().next().map_or(0, char::len_utf8);
                j = (j + 1 + esc_len).min(n);
            }
            b'"' => {
                let stop = (j + 1).min(n);
                blank(out, start, stop);
                return stop;
            }
            b'{' => {
                blank(out, start, j);
                interp_depths.push(0);
                return j + 1;
            }
            _ => j += 1,
        }
    }
    blank(out, start, n);
    n
}

/// Lex `source`, blanking comments and string/char literals (see [`strip_comments_and_strings`])
/// and recording the byte range and kind of every top-level comment. Tracks Lean guillemet
/// identifiers (`«...»`) and interpolated strings (`s!"..."`, `m!"..."`, `f!"..."`) so quotes or
/// comments inside them cannot desynchronize the scanner.
pub fn lex(source: &str) -> Stripped {
    let bytes = source.as_bytes();
    let n = bytes.len();
    let mut out: Vec<u8> = bytes.to_vec();
    let mut comments = Vec::new();
    let mut interp_depths: Vec<usize> = Vec::new();
    let blank = |out: &mut [u8], start: usize, stop: usize| {
        for b in &mut out[start..stop] {
            if *b != b'\n' {
                *b = b' ';
            }
        }
    };

    // Forward lexical context matching Lean 4's scanner so zero-hash raw strings (`r"..."`)
    // are recognized after numerals (`0r"\"`) and range operators (`0..r"\"`), while field
    // projections (`S.r"\""`), dot-identifiers (`.r"\""`), and name literals (`` `r"\"" ``)
    // cannot flip quote parity.
    let mut prev_single_dot = false;
    let mut prev_backtick = false;
    let mut dot_ok = true;
    let mut prev_was_interp_prefix = false;

    let mut i = 0;
    while i < n {
        let next = bytes.get(i + 1).copied();
        if bytes[i] == b'/' && next == Some(b'-') {
            let kind = match bytes.get(i + 2) {
                Some(b'-') => CommentKind::Doc,
                Some(b'!') => CommentKind::ModuleDoc,
                _ => CommentKind::Block,
            };
            let start = i;
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'-') {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            let end = i.min(n);
            blank(&mut out, start, end);
            comments.push(Comment { kind, start, end });
            i = end;
            prev_single_dot = false;
            prev_backtick = false;
            dot_ok = true;
            prev_was_interp_prefix = false;
        } else if bytes[i] == b'-' && next == Some(b'-') {
            let end = source[i..].find('\n').map_or(n, |k| i + k);
            blank(&mut out, i, end);
            comments.push(Comment {
                kind: CommentKind::Line,
                start: i,
                end,
            });
            i = end;
            prev_single_dot = false;
            prev_backtick = false;
            dot_ok = true;
            prev_was_interp_prefix = false;
        } else if let Some(after_g) = skip_guillemet(bytes, i) {
            // Lean guillemet-escaped identifier `«...»`: leave intact and skip until `»` so
            // embedded `"`, `'`, `--`, or `/-` cannot start a string or comment.
            i = after_g;
            prev_single_dot = false;
            prev_backtick = false;
            dot_ok = true;
            prev_was_interp_prefix = false;
        } else if !prev_single_dot
            && !prev_backtick
            && bytes[i] == b'r'
            && let Some(end) = raw_string_end(source, i)
        {
            blank(&mut out, i, end);
            i = end;
            prev_single_dot = false;
            prev_backtick = false;
            dot_ok = false;
            prev_was_interp_prefix = false;
        } else if bytes[i] == b'"' {
            if prev_was_interp_prefix {
                out[i] = b' ';
                i = scan_interp_str_chunk(source, &mut out, i + 1, &mut interp_depths);
                dot_ok = !interp_depths.is_empty();
            } else {
                let mut j = i + 1;
                while j < n {
                    match bytes[j] {
                        b'\\' => {
                            let esc_len =
                                source[j + 1..].chars().next().map_or(0, char::len_utf8);
                            j = (j + 1 + esc_len).min(n);
                        }
                        b'"' => {
                            j += 1;
                            break;
                        }
                        _ => j += 1,
                    }
                }
                let stop = j.min(n);
                blank(&mut out, i, stop);
                i = stop;
                dot_ok = false;
            }
            prev_single_dot = false;
            prev_backtick = false;
            prev_was_interp_prefix = false;
        } else if bytes[i] == b'\'' && let Some(end) = char_literal_end(source, i) {
            blank(&mut out, i, end);
            i = end;
            prev_single_dot = false;
            prev_backtick = false;
            dot_ok = false;
            prev_was_interp_prefix = false;
        } else if bytes[i] == b'{' && !interp_depths.is_empty() {
            *interp_depths.last_mut().unwrap() += 1;
            i += 1;
            prev_single_dot = false;
            prev_backtick = false;
            dot_ok = true;
            prev_was_interp_prefix = false;
        } else if bytes[i] == b'}' && !interp_depths.is_empty() {
            if *interp_depths.last().unwrap() > 0 {
                *interp_depths.last_mut().unwrap() -= 1;
                i += 1;
                dot_ok = true;
            } else {
                interp_depths.pop();
                i = scan_interp_str_chunk(source, &mut out, i + 1, &mut interp_depths);
                dot_ok = !interp_depths.is_empty();
            }
            prev_single_dot = false;
            prev_backtick = false;
            prev_was_interp_prefix = false;
        } else if bytes[i].is_ascii_digit() {
            i = scan_lean_numeral(bytes, i);
            prev_single_dot = false;
            prev_backtick = false;
            dot_ok = true;
            prev_was_interp_prefix = false;
        } else if bytes[i] == b'.' {
            if next == Some(b'.') {
                while i < n && bytes[i] == b'.' {
                    i += 1;
                }
                prev_single_dot = false;
            } else {
                prev_single_dot = dot_ok;
                i += 1;
            }
            prev_backtick = false;
            dot_ok = false;
            prev_was_interp_prefix = false;
        } else if bytes[i] == b'`' {
            i += 1;
            prev_single_dot = false;
            prev_backtick = true;
            dot_ok = false;
            prev_was_interp_prefix = false;
        } else {
            let ch = source[i..].chars().next().unwrap();
            if is_lean_id_first(ch) {
                let ident_start = i;
                i += ch.len_utf8();
                while i < n {
                    let next_ch = source[i..].chars().next().unwrap();
                    if is_lean_id_rest(next_ch) {
                        i += next_ch.len_utf8();
                    } else {
                        break;
                    }
                }
                prev_was_interp_prefix = !prev_single_dot
                    && !prev_backtick
                    && matches!(&source[ident_start..i], "s!" | "m!" | "f!");
                prev_single_dot = false;
                prev_backtick = false;
                dot_ok = true;
            } else {
                i += ch.len_utf8();
                prev_single_dot = false;
                prev_backtick = false;
                dot_ok = ch.is_ascii_whitespace()
                    || matches!(
                        ch,
                        '(' | '[' | '{' | ')' | ']' | '}' | ',' | ';' | ':' | '=' | '<' | '>'
                            | '@' | '|' | '⟨' | '⟩'
                    );
                prev_was_interp_prefix = false;
            }
        }
    }

    let code = String::from_utf8(out)
        .expect("blanking ranges delimited by ASCII bytes with spaces preserves UTF-8");
    Stripped { code, comments }
}

/// Strip the `/--` (or `/-!`) opener and `-/` closer from a doc comment, drop up to four
/// leading spaces of indentation per line, and trim the result.
pub fn clean_doc_comment(comment_text: &str) -> String {
    let t = comment_text.trim();
    let t = t
        .strip_prefix("/--")
        .or_else(|| t.strip_prefix("/-!"))
        .unwrap_or(t);
    let t = t.trim_end();
    let t = t.strip_suffix("-/").unwrap_or(t);
    t.lines()
        .map(|l| {
            let drop = l.bytes().take(4).take_while(|&b| b == b' ').count();
            &l[drop..]
        })
        .collect::<Vec<_>>()
        .join("\n")
        .trim()
        .to_string()
}

// ---------------------------------------------------------------------------------------------
// Imports and attributes
// ---------------------------------------------------------------------------------------------

static MOD_NAME_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^(?:(?:[A-Za-z0-9_']+|«[^»]+»)\.)*(?:[A-Za-z0-9_']+|«[^»]+»)$").unwrap()
});

/// A direct `import` edge in a Lean source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportEdge {
    /// Imported module name with `«»` quotes removed.
    pub imported: String,
    /// 1-based line of the `import`.
    pub line: usize,
    /// The trimmed raw source line.
    pub raw_line: String,
    /// Whether this import clause carries the `public` modifier (`public import ...`).
    pub is_public: bool,
    /// Whether this import clause carries the `meta` modifier (`meta import ...`).
    pub is_meta: bool,
    /// Whether this import clause carries `all` (`import all ...`).
    pub is_all: bool,
}

fn next_header_token<'a>(code: &'a str, pos: &mut usize) -> Option<(usize, &'a str)> {
    let bytes = code.as_bytes();
    let n = bytes.len();
    while *pos < n && bytes[*pos].is_ascii_whitespace() {
        *pos += 1;
    }
    if *pos >= n {
        return None;
    }
    let start = *pos;
    while *pos < n && !bytes[*pos].is_ascii_whitespace() {
        if bytes[*pos] == 0xC2 && bytes.get(*pos + 1) == Some(&0xAB) {
            *pos += 2;
            while *pos < n {
                if bytes[*pos] == 0xC2 && bytes.get(*pos + 1) == Some(&0xBB) {
                    *pos += 2;
                    break;
                }
                *pos += 1;
            }
        } else {
            *pos += 1;
        }
    }
    Some((start, &code[start..*pos]))
}

/// Extract all `import <Module>` edges from stripped code lines and raw source lines, including
/// multiline `import` clauses and split `public` / `meta` / `all` modifiers.
pub fn extract_imports<S: AsRef<str>>(code_lines: &[S], raw_lines: &[S]) -> Vec<ImportEdge> {
    let code = code_lines
        .iter()
        .map(S::as_ref)
        .collect::<Vec<_>>()
        .join("\n");
    let source = raw_lines
        .iter()
        .map(S::as_ref)
        .collect::<Vec<_>>()
        .join("\n");
    extract_imports_from_str(&code, &source)
}

/// Extract all `import <Module>` edges directly from whole-file `code` and raw `source` strings
/// (handling multiline `import` clauses and split `public` / `meta` / `all` modifiers).
pub fn extract_imports_from_str(code: &str, source: &str) -> Vec<ImportEdge> {
    if !code.contains("import") {
        return Vec::new();
    }
    let starts = line_starts(code);
    let raw_lines: Vec<&str> = source.lines().collect();
    let line_at = |offset: usize| starts.partition_point(|&s| s <= offset);
    let mut imports = Vec::new();
    let mut pos = 0;

    // Skip optional leading `module` / `prelude` header keywords.
    loop {
        let saved = pos;
        match next_header_token(code, &mut pos) {
            Some((_, "module" | "prelude")) => {}
            _ => {
                pos = saved;
                break;
            }
        }
    }

    // Parse zero or more `[public | meta]* import [all] <ModuleName>` clauses across lines.
    loop {
        let mut is_public = false;
        let mut is_meta = false;
        let import_start;
        loop {
            match next_header_token(code, &mut pos) {
                Some((_, "public")) => is_public = true,
                Some((_, "meta")) => is_meta = true,
                Some((start, "import")) => {
                    import_start = start;
                    break;
                }
                _ => {
                    return imports;
                }
            }
        }
        let mut is_all = false;
        let mod_tok = match next_header_token(code, &mut pos) {
            Some((_, "all")) => {
                is_all = true;
                next_header_token(code, &mut pos)
            }
            other => other,
        };
        let Some((_, raw_mod)) = mod_tok else {
            break;
        };
        if !MOD_NAME_RE.is_match(raw_mod) {
            break;
        }
        let line = line_at(import_start);
        let raw_line = raw_lines
            .get(line.saturating_sub(1))
            .map(|s| s.trim().to_string())
            .unwrap_or_default();
        imports.push(ImportEdge {
            imported: raw_mod.replace(['«', '»'], ""),
            line,
            raw_line,
            is_public,
            is_meta,
            is_all,
        });
    }
    imports
}

/// A single attribute in a declaration's `@[...]` list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attribute {
    /// 1-based line on which the attribute's entry starts.
    pub line: usize,
    /// Byte offset at which the attribute's entry starts.
    pub offset: usize,
    /// Attribute name, e.g. `simp` or `implemented_by`.
    pub name: String,
}

/// Byte offsets of the start of every line of `text` (line `k` (1-based) starts at `[k - 1]`).
pub fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(i, _)| i + 1))
        .collect()
}

/// Advance `p` past ASCII whitespace in `bytes`.
pub fn skip_ws(bytes: &[u8], mut p: usize) -> usize {
    while p < bytes.len() && bytes[p].is_ascii_whitespace() {
        p += 1;
    }
    p
}

/// Extract every attribute from the `@[attr₁, attr₂ args, ...]` and
/// `attribute [attr₁, attr₂ args, ...]` lists in `code` (comments and strings already stripped).
/// Lists may span lines, entries are split at top-level commas (commas nested in `()`/`[]`/`{}`
/// belong to an entry's arguments), and `local`/`scoped` modifiers are skipped so that the
/// attribute's own name is reported.
pub fn declaration_attributes(code: &str) -> Vec<Attribute> {
    if !code.contains("@[") && !code.contains("attribute") {
        return Vec::new();
    }
    let bytes = code.as_bytes();
    let starts = line_starts(code);
    let line_at = |pos: usize| starts.partition_point(|&s| s <= pos);
    let mut attrs = Vec::new();
    let mut entry_name = |start: usize, end: usize| {
        let entry = code[start..end].trim_start();
        let entry = ["local", "scoped"]
            .iter()
            .find_map(|m| {
                entry
                    .strip_prefix(m)
                    .filter(|rest| rest.starts_with(char::is_whitespace))
            })
            .unwrap_or(entry)
            .trim_start();
        let name: String = entry
            .chars()
            .take_while(|c| {
                c.is_alphanumeric() || matches!(c, '_' | '.' | '!' | '?' | '\'' | '«' | '»')
            })
            .filter(|&c| !matches!(c, '«' | '»'))
            .collect();
        if !name.is_empty() {
            let offset = start + (code[start..end].len() - code[start..end].trim_start().len());
            attrs.push(Attribute {
                line: line_at(offset),
                offset,
                name,
            });
        }
    };

    let next_bracket = |from: usize| -> Option<usize> {
        let mut p = from;
        while p < bytes.len() {
            if let Some(after_g) = skip_guillemet(bytes, p) {
                p = after_g;
                continue;
            }
            if bytes[p] == b'@' && bytes.get(p + 1) == Some(&b'[') {
                return Some(p + 1);
            }
            if bytes[p] == b'a'
                && code[p..].starts_with("attribute")
                && !ident_char_before(code, p)
            {
                let after_kw = p + "attribute".len();
                let open = skip_ws(bytes, after_kw);
                if bytes.get(open) == Some(&b'[') {
                    return Some(open);
                }
                p = after_kw;
                continue;
            }
            p += 1;
        }
        None
    };

    let mut i = 0;
    while let Some(open) = next_bracket(i) {
        let mut depth = 1;
        let mut entry_start = open + 1;
        let mut j = open + 1;
        while j < bytes.len() && depth > 0 {
            if let Some(after_g) = skip_guillemet(bytes, j) {
                j = after_g;
                continue;
            }
            match bytes[j] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        entry_name(entry_start, j);
                    }
                }
                b',' if depth == 1 => {
                    entry_name(entry_start, j);
                    entry_start = j + 1;
                }
                _ => {}
            }
            j += 1;
        }
        if depth > 0 {
            entry_name(entry_start, bytes.len());
        }
        i = j;
    }
    attrs
}
