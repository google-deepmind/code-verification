// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Trust-tree rendering, `--no-case-studies`, and `tcb_rust_import` tests (`[TEST ONLY]`).

use super::*;

#[test]
fn trust_tree_mixed_and_homogeneous_leaves_and_json() {
    let report = tree::TreeReport::from_entries([
        ("Arm64/Trusted/ISA/Decode.lean".to_string(), 100),
        ("Arm64/Trusted/README.md".to_string(), 25),
        ("Arm64/Testing/UnitTests.lean".to_string(), 50),
        ("ProofLib/SepLogic/WP.lean".to_string(), 200),
        ("CaseStudies/Widget/Spec.lean".to_string(), 40),
        ("CaseStudies/Widget/Spec/Model.lean".to_string(), 60),
        (
            "CaseStudies/Widget/Proofs/ParseProof.lean".to_string(),
            300,
        ),
        ("CaseStudies/Widget/Testing/Audit.lean".to_string(), 30),
        ("tools/elf2lean/src/lib.rs".to_string(), 40),
        ("tools/elf2lean/src/main.rs".to_string(), 20),
        (
            "tools/elf2lean/src/trusted_common/mod.rs".to_string(),
            80,
        ),
        (
            "tools/elf2lean/src/untrusted_atoms/mod.rs".to_string(),
            120,
        ),
        ("tools/elf2lean/src/tests.rs".to_string(), 70),
        ("tools/tcb-map/src/lib.rs".to_string(), 90),
    ]);
    assert!(report.violations.is_empty(), "{:#?}", report.violations);
    assert_eq!(
        report.root.subdirs["Arm64"].tag(),
        "[mixed: tcb + testing + doc]"
    );
    assert_eq!(
        report.root.subdirs["Arm64"].subdirs["Trusted"].tag(),
        "[mixed: tcb + doc]"
    );
    assert!(
        report.root.subdirs["Arm64"].subdirs["Trusted"].is_code_homogeneous()
    );
    assert_eq!(
        report.root.subdirs["Arm64"].subdirs["Testing"].tag(),
        "[testing]"
    );
    assert_eq!(report.root.subdirs["ProofLib"].tag(), "[proof]");
    assert_eq!(
        report.root.subdirs["CaseStudies"].tag(),
        "[mixed: case-studies-tcb + proof + testing]"
    );
    assert_eq!(
        report.root.subdirs["tools"].subdirs["elf2lean"].subdirs["src"].tag(),
        "[mixed: tcb + proof + testing + infra]"
    );
    let rendered = report.render();
    assert!(
        rendered.contains("tools/elf2lean/src/lib.rs") && rendered.contains("[infra]"),
        "{rendered}"
    );

    let json_str = report.to_json_pretty();
    let val: serde_json::Value = serde_json::from_str(&json_str).unwrap();
    assert_eq!(
        val["children"]["Arm64/"]["category"],
        "mixed: tcb + testing + doc"
    );
    assert_eq!(val["children"]["Arm64/"]["code_lines"], 175);
    assert_eq!(
        val["children"]["Arm64/"]["rollup"]["categories"],
        serde_json::json!(["tcb", "testing", "doc"])
    );
    assert_eq!(
        val["children"]["Arm64/"]["rollup"]["totals"]["code_lines"],
        175
    );
    assert_eq!(
        val["children"]["Arm64/"]["rollup"]["by_category"]["tcb"]["code_lines"],
        100
    );
    assert_eq!(
        val["children"]["Arm64/"]["rollup"]["by_category"]["testing"]["code_lines"],
        50
    );
    assert_eq!(
        val["children"]["Arm64/"]["rollup"]["by_category"]["doc"]["code_lines"],
        25
    );
    assert_eq!(
        val["children"]["Arm64/"]["children"]["Trusted/"]["category"],
        "mixed: tcb + doc"
    );
    assert_eq!(
        val["children"]["Arm64/"]["children"]["Trusted/"]["children"]["README.md"]["category"],
        "doc"
    );
    assert!(
        val["children"]["Arm64/"]["children"]["Trusted/"]["children"]["README.md"]
            .get("rollup")
            .is_none()
    );
}


#[test]
fn trust_tree_reports_unclassified_path() {
    let report = tree::TreeReport::from_entries([
        ("Arm64/Trusted/ISA/Decode.lean".to_string(), 10),
        ("mystery_dir/foo.txt".to_string(), 5),
    ]);
    assert_eq!(report.violations.len(), 1);
    assert_eq!(report.violations[0].path, "mystery_dir/foo.txt");
    assert_eq!(report.violations[0].rule, tree::RULE);
}


#[test]
fn tcb_rust_import_allows_module_declarations_and_external_crates() {
    use crate::tcb_rust_import::check_source;
    let ok = "//! Docs may mention `untrusted_atoms::extract` and `repo_common::lean_scan`.\n\
              /// `crate::untrusted_driver::extract` feeds this. // and so does test_infra::x\n\
              #[cfg(test)]\n\
              mod test_infra;\n\
              pub mod trusted_common;\n\
              pub mod untrusted_driver;\n\
              pub mod untrusted_atoms;\n\
              use object::read::elf::ElfFile64; // ELF parsing via the `object` crate\n\
              use crate::trusted_common::{ObjObject, RelocType};\n\
              use sha2::Sha256;\n\
              pub fn f(x: &ObjObject) -> usize { x.sections.len() }\n";
    let v = check_source("tools/elf2lean/src/lib.rs", ok, &["repo_common", "spec_oracle"]);
    assert!(v.is_empty(), "{v:?}");
}


#[test]
fn tcb_rust_import_rejects_untrusted_modules_and_non_tcb_crates() {
    use crate::tcb_rust_import::{RULE, check_source};
    let bad = "use crate::untrusted_driver::{Cli, Toolchain};\n\
               use repo_common::discovery::walk_lean_files;\n\
               extern crate repo_common;\n\
               pub fn g() { let _ = super::untrusted_atoms::extract::extract_atoms; }\n\
               pub fn h() { let _ = test_infra::mock_harness::helper(); }\n\
               pub fn t1() { let _ = crate::tests::helper(); }\n\
               pub fn t2() { let _ = self::reloc_tests::helper(); }\n\
               pub fn ok() { let _ = repo_common_like::thing; }\n";
    let v = check_source(
        "tools/elf2lean/src/trusted_extractor/mod.rs",
        bad,
        &["repo_common"],
    );
    assert_eq!(
        v.iter().map(|v| v.line).collect::<Vec<_>>(),
        vec![1, 2, 3, 4, 5, 6, 7],
        "{v:#?}"
    );
    assert!(v.iter().all(|v| v.rule == RULE));
    assert!(v[0].text.contains("untrusted_driver"), "{}", v[0].text);
    assert!(v[1].text.contains("repo_common"), "{}", v[1].text);
    assert!(v[4].text.contains("test_infra"), "{}", v[4].text);
    assert!(v[5].text.contains("tests"), "{}", v[5].text);
    assert!(v[6].text.contains("reloc_tests"), "{}", v[6].text);
}


#[test]
fn tcb_rust_import_workspace_crates_follow_classify_path() {
    use crate::tcb_rust_import::workspace_crates;
    let paths = [
        "tools/dev/repo-common/Cargo.toml".to_string(),
        "tools/elf2lean/Cargo.toml".to_string(),
        "tools/proc-snapshot/Cargo.toml".to_string(),
        "tools/dev/spec-oracle/Cargo.toml".to_string(),
        "tools/Cargo.toml".to_string(),
        "tools/dev/Cargo.toml".to_string(),
        "CaseStudies/Widget/Implementation/Cargo.toml".to_string(),
    ];
    assert_eq!(
        workspace_crates(&paths),
        vec![
            ("elf2lean".to_string(), true),
            ("proc_snapshot".to_string(), false),
            ("repo_common".to_string(), false),
            ("spec_oracle".to_string(), false),
        ]
    );
}


#[test]
fn no_case_studies_excludes_case_study_paths_from_tree_and_totals() {
    use crate::policy::{TrustCategory, is_case_study_path};
    use crate::tree::{SizeMetrics, TreeReport};

    assert!(is_case_study_path("VerifiedLibraries.lean"));
    assert!(is_case_study_path("VerifiedLibraries/Common/Spec/CAlloc.lean"));
    assert!(is_case_study_path("CaseStudies/Alpha/Spec/Top.lean"));
    assert!(is_case_study_path("CaseStudies/Alpha/Theorems/Top.lean"));
    assert!(is_case_study_path("CaseStudies/Alpha/Implementation/src/lib.rs"));
    assert!(is_case_study_path("third_party/hashbrown-0.17.1/src/lib.rs"));
    assert!(!is_case_study_path("third_party/iris-lean-391b22c6/Iris/Algebra/Auth.lean"));
    assert!(!is_case_study_path("third_party/batteries-f2effa3d/Batteries/Data/List/Perm.lean"));
    assert!(is_case_study_path("tools/proc-snapshot/src/lib.rs"));
    assert!(!is_case_study_path("Arm64/Trusted/ISA/Syntax.lean"));
    assert!(!is_case_study_path("ProofLib/SepLogic.lean"));
    assert!(!is_case_study_path("tools/elf2lean/src/lib.rs"));

    let entries = vec![
        (
            "Arm64/Trusted/ISA/Syntax.lean".to_string(),
            SizeMetrics {
                files: 1,
                code_lines: 100,
            },
        ),
        (
            "ProofLib/SepLogic.lean".to_string(),
            SizeMetrics {
                files: 1,
                code_lines: 200,
            },
        ),
        (
            "VerifiedLibraries/Common/Spec/CAlloc.lean".to_string(),
            SizeMetrics {
                files: 1,
                code_lines: 50,
            },
        ),
        (
            "CaseStudies/Alpha/Spec/Top.lean".to_string(),
            SizeMetrics {
                files: 1,
                code_lines: 75,
            },
        ),
    ];
    let report = TreeReport::from_file_metrics_filtered(entries, true);
    assert!(report.violations.is_empty());
    assert_eq!(report.root.files, 2);
    assert_eq!(report.root.code_lines, 300);
    assert_eq!(
        report.totals.get(&TrustCategory::CaseStudiesTcb).copied().unwrap_or_default().files,
        0
    );
    let rendered = report.render();
    assert!(!rendered.contains("VerifiedLibraries/"), "{rendered}");
    assert!(!rendered.contains("CaseStudies/"), "{rendered}");
    assert!(!rendered.contains("[case-studies-tcb]"), "{rendered}");
    assert!(rendered.contains("Arm64/"), "{rendered}");
    assert!(rendered.contains("ProofLib/"), "{rendered}");
}

