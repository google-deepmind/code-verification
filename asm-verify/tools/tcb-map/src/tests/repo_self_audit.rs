// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Live-repository self-audit and Canonical Convention Table synchronization tests (`[TEST ONLY]`).

use super::*;
use std::fs;
use std::path::Path;

#[test]
fn package_passes() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let ws = Workspace::load(&root).unwrap();
    assert!(
        ws.modules.len() > 50,
        "expected the arm64-semantics modules"
    );
    let v = ws.check_all();
    assert!(v.is_empty(), "trust guard violations:\n{v:#?}");
    let tree = ws.trust_tree().unwrap();
    assert!(
        tree.violations.is_empty(),
        "unclassified repository paths:\n{:#?}",
        tree.violations
    );
    let rendered = tree.render();
    assert!(
        rendered.contains("Arm64/")
            && rendered.contains("[mixed: tcb + testing + infra + doc]"),
        "{rendered}"
    );
    assert!(
        rendered.contains("Arm64/Trusted/") && rendered.contains("[mixed: tcb + doc]"),
        "{rendered}"
    );
    assert!(
        rendered.contains("Arm64/Testing/") && rendered.contains("[mixed: testing + infra + doc]"),
        "{rendered}"
    );
    assert!(
        rendered.contains("CaseStudies/")
            && rendered.contains("[mixed: case-studies-tcb + proof +"),
        "{rendered}"
    );
    assert!(!rendered.contains("\n  Examples/"), "{rendered}");
    assert!(
        rendered.contains("tools/elf2lean/src/")
            && rendered.contains("tools/elf2lean/src/trusted_common/")
            && rendered.contains("tools/elf2lean/src/untrusted_atoms/")
            && rendered.contains("tools/elf2lean/src/tests.rs"),
        "{rendered}"
    );
}


#[test]
fn tcb_rust_import_repo_is_clean() {
    let root = crate::discovery::default_repo_root();
    if !root.join("tools/elf2lean/src/lib.rs").exists() {
        return;
    }
    let v = crate::tcb_rust_import::check(&root).unwrap();
    assert!(v.is_empty(), "{v:#?}");
}


#[test]
fn spec_allowlists_have_no_stale_entries() {
    assert!(
        crate::policy::SPEC_MACRO_SYNTAX_ALLOWLIST
            .windows(2)
            .all(|w| w[0] < w[1]),
        "SPEC_MACRO_SYNTAX_ALLOWLIST must be strictly sorted"
    );
    let root = crate::discovery::default_repo_root();
    let mut allowed_paths: Vec<String> = crate::policy::SPEC_MACRO_SYNTAX_ALLOWLIST
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    for surface_dir in ["AsmCore/Surface", "Arm64/Trusted/Surface"] {
        let dir = root.join(surface_dir);
        if !dir.is_dir() {
            continue;
        }
        for entry in fs::read_dir(&dir).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name().to_string_lossy().to_string();
            if name.ends_with(".lean") {
                allowed_paths.push(format!("{surface_dir}/{name}"));
            }
        }
    }
    let has_x86 = root.join("X86").is_dir();
    for path in allowed_paths {
        if !has_x86 && (path == "SpecsX86.lean" || path.starts_with("SpecsX86/")) {
            continue;
        }
        let full = root.join(&path);
        assert!(
            full.exists(),
            "stale allowlist entry `{path}`: file does not exist; remove it from SPEC_MACRO_SYNTAX_ALLOWLIST"
        );
        let source = fs::read_to_string(&full).unwrap();
        let code = strip_comments_and_strings(&source);
        let has_spec_line_rule = crate::policy::LINE_RULES
            .iter()
            .filter(|r| matches!(r.scope, crate::policy::Scope::SpecNonSurface))
            .any(|r| code.lines().any(|line| r.pattern.is_match(line)));
        let has_spec_attr = crate::lex::declaration_attributes(&code)
            .iter()
            .any(|a| {
                let base = a.name.rsplit('.').next().unwrap_or(&a.name);
                crate::policy::SPEC_FORBIDDEN_ATTRIBUTES
                    .iter()
                    .any(|(n, _)| *n == a.name || *n == base)
            });
        let reexports_asm_core_surface = path.starts_with("Arm64/Trusted/Surface/")
            && crate::lex::extract_imports_from_str(&code, &source)
                .iter()
                .any(|e| e.imported.starts_with("AsmCore.Surface."));
        assert!(
            has_spec_line_rule || has_spec_attr || reexports_asm_core_surface,
            "`{path}` is permitted to define macros/syntax/notations, so it must actually use one or re-export `AsmCore.Surface.*` (move pure definitions to `Spec/` or remove stale `SPEC_MACRO_SYNTAX_ALLOWLIST` entries)"
        );
    }

    assert!(
        crate::policy::CONCURRENT_API_SPEC_ALLOWLIST
            .windows(2)
            .all(|w| w[0] < w[1]),
        "CONCURRENT_API_SPEC_ALLOWLIST must be strictly sorted"
    );
    assert!(
        crate::policy::CONCURRENT_API_SPEC_PROOFLIB_IMPORTS
            .windows(2)
            .all(|w| w[0] < w[1]),
        "CONCURRENT_API_SPEC_PROOFLIB_IMPORTS must be strictly sorted"
    );
    for &mod_name in crate::policy::CONCURRENT_API_SPEC_PROOFLIB_IMPORTS {
        let rel = format!("{}.lean", mod_name.replace('.', "/"));
        assert!(
            root.join(&rel).exists(),
            "stale CONCURRENT_API_SPEC_PROOFLIB_IMPORTS entry `{mod_name}` (`{rel}`): file does not exist"
        );
    }
    for &path in crate::policy::CONCURRENT_API_SPEC_ALLOWLIST {
        let full = root.join(path);
        assert!(
            full.exists(),
            "stale CONCURRENT_API_SPEC_ALLOWLIST entry `{path}`: file does not exist"
        );
        let mod_name = crate::discovery::module_name_of_path(path);
        assert_eq!(
            classify(&mod_name).map(|c| c.role),
            Some(Role::Spec),
            "CONCURRENT_API_SPEC_ALLOWLIST entry `{path}` must be Role::Spec"
        );
        let source = fs::read_to_string(&full).unwrap();
        let code = strip_comments_and_strings(&source);
        let imports = crate::lex::extract_imports_from_str(&code, &source);
        assert!(
            imports.iter().any(|e| {
                crate::policy::CONCURRENT_API_SPEC_PROOFLIB_IMPORTS
                    .contains(&e.imported.as_str())
            }),
            "unused CONCURRENT_API_SPEC_ALLOWLIST entry `{path}`: imports none of CONCURRENT_API_SPEC_PROOFLIB_IMPORTS"
        );
    }
}


fn extract_convention_table<'a>(lines: impl Iterator<Item = &'a str>) -> String {
    let mut inside = false;
    let mut in_html_comment = false;
    let mut out = Vec::new();
    for line in lines {
        let trimmed = line.trim();
        if trimmed == "<!-- BEGIN CANONICAL CONVENTION TABLE -->" {
            inside = true;
            continue;
        }
        if trimmed == "<!-- END CANONICAL CONVENTION TABLE -->" {
            return out.join("\n");
        }
        if inside {
            if in_html_comment {
                if trimmed.ends_with("-->") {
                    in_html_comment = false;
                }
                continue;
            }
            if trimmed.starts_with("<!--") {
                if !trimmed.ends_with("-->") {
                    in_html_comment = true;
                }
                continue;
            }
            // Trim any trailing HTML or line comment after the closing `|` of a table row.
            let cleaned = match line.rfind('|') {
                Some(idx) => {
                    let tail = line[idx + 1..].trim();
                    if tail.starts_with("<!--") || tail.starts_with("//") {
                        &line[..=idx]
                    } else {
                        line
                    }
                }
                None => line,
            };
            out.push(cleaned);
        }
    }
    panic!("missing CANONICAL CONVENTION TABLE markers");
}


#[test]
fn canonical_convention_table_in_readme_and_policy_matches_live_classifier() {
    use crate::policy::{
        TrustCategory, TrustedTcbTier, classify_path, classify_trusted_tcb_module,
    };

    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let readme = fs::read_to_string(manifest.join("README.md")).unwrap();
    let policy_rs = fs::read_to_string(manifest.join("src/policy.rs")).unwrap();

    let readme_table = extract_convention_table(readme.lines());
    let policy_doc_lines: Vec<&str> = policy_rs
        .lines()
        .filter_map(|l| l.strip_prefix("//! ").or_else(|| l.strip_prefix("//!")))
        .collect();
    let policy_table = extract_convention_table(policy_doc_lines.into_iter());
    assert_eq!(
        readme_table, policy_table,
        "`tools/tcb-map/README.md` and `tools/tcb-map/src/policy.rs` convention tables drifted"
    );

    let data_rows: Vec<&str> = readme_table.lines().skip(2).collect();
    assert!(!data_rows.is_empty());
    for row in data_rows {
        let cells: Vec<&str> = row.trim().trim_matches('|').split('|').map(str::trim).collect();
        assert_eq!(cells.len(), 5, "expected 5 columns in row: {row}");
        let sample_path = cells[1].trim_matches('`');
        let expected_cat = match cells[2].trim_matches('`') {
            "tcb" => TrustCategory::Tcb,
            "case-studies-tcb" => TrustCategory::CaseStudiesTcb,
            "proof" => TrustCategory::Proof,
            "testing" => TrustCategory::Testing,
            "infra" => TrustCategory::Infra,
            "doc" => TrustCategory::Doc,
            other => panic!("unknown trust bucket `{other}` in row: {row}"),
        };
        assert_eq!(
            classify_path(sample_path),
            Some(expected_cat),
            "sample path `{sample_path}` in convention table disagreed with `classify_path`"
        );
        let role_cell = cells[3];
        if role_cell.trim_matches('`') == "-" {
            assert!(
                !sample_path.ends_with(".lean"),
                "Lean sample path `{sample_path}` must declare its `(Lib, Role)` in table"
            );
        } else {
            let mod_name = crate::discovery::module_name_of_path(sample_path);
            let cls = classify(&mod_name).unwrap_or_else(|| {
                panic!("sample Lean module `{mod_name}` (`{sample_path}`) returned `None`")
            });
            let (lib_role_raw, tier_raw) = match role_cell.split_once(' ') {
                Some((lr, t)) => (lr, Some(t)),
                None => (role_cell, None),
            };
            assert_eq!(
                format!("{:?}:{:?}", cls.lib, cls.role),
                lib_role_raw.trim_matches('`'),
                "sample `{sample_path}` disagreed with `discovery::classify`"
            );
            match tier_raw {
                None => assert!(
                    !(matches!(cls.lib, Lib::AsmCore | Lib::Arm64) && cls.role == Role::Spec),
                    "`AsmCore:Spec` / `Arm64:Spec` row `{sample_path}` must specify its `TrustedTcbTier`"
                ),
                Some("(`CoreInitOnly`)") => assert_eq!(
                    classify_trusted_tcb_module(&mod_name),
                    Some(TrustedTcbTier::CoreInitOnly),
                    "{sample_path}"
                ),
                Some("(`SurfaceMacro`)") => assert_eq!(
                    classify_trusted_tcb_module(&mod_name),
                    Some(TrustedTcbTier::SurfaceMacro),
                    "{sample_path}"
                ),
                Some(other) => panic!("unexpected tier `{other}` in row: {row}"),
            }
        }
    }
}


#[test]
fn whole_process_packages_and_library_spec_modules_match_live_repo() {
    assert!(
        policy::WHOLE_PROCESS_PACKAGES
            .windows(2)
            .all(|w| w[0] < w[1]),
        "WHOLE_PROCESS_PACKAGES must be strictly sorted"
    );
    assert!(
        policy::LIBRARY_API_PACKAGES
            .windows(2)
            .all(|w| w[0] < w[1]),
        "LIBRARY_API_PACKAGES must be strictly sorted"
    );
    for &pkg in policy::LIBRARY_API_PACKAGES {
        assert!(
            !policy::WHOLE_PROCESS_PACKAGES.contains(&pkg),
            "`{pkg}` must not appear in both WHOLE_PROCESS_PACKAGES and LIBRARY_API_PACKAGES"
        );
    }
    assert!(
        policy::LIBRARY_SPEC_MODULES
            .windows(2)
            .all(|w| w[0] < w[1]),
        "LIBRARY_SPEC_MODULES must be strictly sorted"
    );

    let root = crate::discovery::default_repo_root();
    let has_x86 = root.join("X86").is_dir();
    for &lib_mod in policy::LIBRARY_SPEC_MODULES {
        if !has_x86 && (lib_mod == "SpecsX86" || lib_mod.starts_with("SpecsX86.")) {
            continue;
        }
        let rel = format!("{}.lean", lib_mod.replace('.', "/"));
        assert!(
            root.join(&rel).exists(),
            "stale LIBRARY_SPEC_MODULES entry `{lib_mod}` (`{rel}`): file does not exist"
        );
    }

    let live_ws = Workspace::load(&root).unwrap();
    for &pkg in policy::WHOLE_PROCESS_PACKAGES {
        assert!(
            root.join("CaseStudies").join(pkg).is_dir(),
            "stale WHOLE_PROCESS_PACKAGES entry `{pkg}`: `CaseStudies/{pkg}` does not exist"
        );
        let closure = live_ws.whole_process_trusted_closure(pkg);
        assert!(
            !closure.is_empty(),
            "WHOLE_PROCESS_PACKAGES entry `{pkg}` has no `Spec`/`Theorems` modules"
        );
    }
    for &pkg in policy::LIBRARY_API_PACKAGES {
        assert!(
            root.join("CaseStudies").join(pkg).is_dir(),
            "stale LIBRARY_API_PACKAGES entry `{pkg}`: `CaseStudies/{pkg}` does not exist"
        );
        let closure = live_ws.whole_process_trusted_closure(pkg);
        assert!(
            !closure.is_empty(),
            "LIBRARY_API_PACKAGES entry `{pkg}` has no `Spec` modules"
        );
        let has_spec = closure
            .keys()
            .any(|m| classify(m).is_some_and(|c| c.role == Role::Spec));
        assert!(
            has_spec,
            "LIBRARY_API_PACKAGES entry `{pkg}` has no `Spec` modules"
        );
    }

    // Every active `CaseStudies/<Pkg>` directory with trusted `Spec`/`Theorems` modules must
    // be guarded in `WHOLE_PROCESS_PACKAGES` or `LIBRARY_API_PACKAGES`, or explicitly depend on
    // opt-in library-spec (`Specs.Dsl*`) or program-equivalence (`Equivalence.*`) vocabulary.
    for entry in fs::read_dir(root.join("CaseStudies")).unwrap() {
        let entry = entry.unwrap();
        if !entry.file_type().unwrap().is_dir() {
            continue;
        }
        let pkg = entry.file_name().to_string_lossy().to_string();
        if policy::WHOLE_PROCESS_PACKAGES.contains(&pkg.as_str())
            || policy::LIBRARY_API_PACKAGES.contains(&pkg.as_str())
        {
            continue;
        }
        let closure = live_ws.whole_process_trusted_closure(&pkg);
        if closure.is_empty() {
            continue;
        }
        let uses_library_spec = policy::LIBRARY_SPEC_MODULES
            .iter()
            .any(|m| closure.contains_key(*m));
        let uses_equivalence = closure.keys().any(|m| {
            classify(m).is_some_and(|c| c.lib == Lib::Equivalence)
        });
        assert!(
            uses_library_spec || uses_equivalence,
            "active `CaseStudies/{pkg}` has trusted modules (no `Specs.Dsl*` or `Equivalence.*` imports) but is missing from `WHOLE_PROCESS_PACKAGES` or `LIBRARY_API_PACKAGES` in `tools/tcb-map/src/policy.rs`"
        );
    }
}

