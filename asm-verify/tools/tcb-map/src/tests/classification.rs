// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Module, trust-category, TCB-tier, and package-discovery classification tests (`[TEST ONLY]`).

use super::*;

#[test]
fn classification() {
    let cases = [
        ("Arm64", Lib::Arm64, Role::Spec),
        ("Arm64.Hoare", Lib::Arm64, Role::Spec),
        ("Arm64.Trusted.Spec.AsciiNum", Lib::Arm64, Role::Spec),
        ("Arm64.Trusted.Surface.Abi", Lib::Arm64, Role::Spec),
        ("Arm64.Trusted.Surface.Ascii", Lib::Arm64, Role::Spec),
        ("Arm64.Trusted.Surface.CType", Lib::Arm64, Role::Spec),
        ("Arm64.Trusted.Object.Labels", Lib::Arm64, Role::Spec),
        ("ProofLib.SimpAttrs", Lib::ProofLib, Role::Proof),
        ("ProofLib.Frame.Spec", Lib::ProofLib, Role::Proof),
        ("ProofLib.Frame", Lib::ProofLib, Role::Proof),
        ("ProofLib.CoreLemmas", Lib::ProofLib, Role::Proof),
        ("ProofLib.Placed.LabelsCheck", Lib::ProofLib, Role::Proof),
        ("ProofLib.Placed.LabelsInterned", Lib::ProofLib, Role::Proof),
        ("ProofLib.Placed.LabelsCoverage", Lib::ProofLib, Role::Proof),
        ("VerifiedLibraries", Lib::VerifiedLibraries, Role::Proof),
        ("VerifiedLibraries.Common", Lib::VerifiedLibraries, Role::Proof),
        (
            "VerifiedLibraries.Common.Spec",
            Lib::VerifiedLibraries,
            Role::Spec,
        ),
        (
            "VerifiedLibraries.Common.Spec.Sha512",
            Lib::VerifiedLibraries,
            Role::Spec,
        ),
        ("CaseStudies.Alpha", Lib::Examples, Role::Proof),
        ("CaseStudies.Alpha.Spec", Lib::Examples, Role::Spec),
        ("CaseStudies.Alpha.Spec.Top", Lib::Examples, Role::Spec),
        ("CaseStudies.Alpha.Proofs.Main", Lib::Examples, Role::Proof),
        ("CaseStudies.Alpha.Witness", Lib::Examples, Role::Proof),
        ("CaseStudies.Alpha.Witness.Foo", Lib::Examples, Role::Proof),
        ("CaseStudies.Alpha.Spec.Witness", Lib::Examples, Role::Spec),
        (
            "VerifiedLibraries.Gamma.Witness.Foo",
            Lib::VerifiedLibraries,
            Role::Proof,
        ),
        ("CaseStudies.Alpha.Generated", Lib::Examples, Role::Proof),
        (
            "CaseStudies.Alpha.Generated.AlphaPlacedObj",
            Lib::Examples,
            Role::Spec,
        ),
        (
            "CaseStudies.Alpha.Generated.AlphaExtractedObj",
            Lib::Examples,
            Role::Spec,
        ),
        (
            "CaseStudies.Alpha.Generated.AlphaElfObj",
            Lib::Examples,
            Role::Spec,
        ),
        (
            "CaseStudies.Alpha.Generated.AlphaObj",
            Lib::Examples,
            Role::Proof,
        ),
        (
            "CaseStudies.Alpha.Generated.AlphaPlacedObjShard0",
            Lib::Examples,
            Role::Spec,
        ),
        (
            "CaseStudies.Alpha.Generated.AlphaPlacedObjShard12",
            Lib::Examples,
            Role::Spec,
        ),
        (
            "CaseStudies.Alpha.Generated.AlphaPlacedObjShard",
            Lib::Examples,
            Role::Proof,
        ),
        (
            "CaseStudies.Alpha.Generated.AlphaShard0",
            Lib::Examples,
            Role::Proof,
        ),
        (
            "CaseStudies.Alpha.Generated.AlphaCode",
            Lib::Examples,
            Role::Proof,
        ),
        // Per-ELF facts modules (parsed ELF + parse theorem) are proofs, not trusted data.
        (
            "CaseStudies.Alpha.Generated.AlphaElfFacts",
            Lib::Examples,
            Role::Proof,
        ),
        ("Arm64.Testing.UnitTests", Lib::Arm64Testing, Role::Test),
        ("ProofLib.Testing.SepLogic", Lib::Testing, Role::Test),
        ("ProofLib.Testing.LabelsCoverage", Lib::Testing, Role::Test),
        ("ProofLib.Testing.AxiomAudit.Fixtures", Lib::Testing, Role::Fixture),
        (
            "CaseStudies.Alpha.Testing.SpecAudit",
            Lib::Testing,
            Role::Test,
        ),
        (
            "CaseStudies.Alpha.Testing.AxiomAudit.Fixtures",
            Lib::Testing,
            Role::Fixture,
        ),
    ];
    for (module, lib, role) in cases {
        assert_eq!(
            classify(module),
            Some(ModuleClass { lib, role }),
            "{module}"
        );
    }
    for unknown in [
        "Specifications.NS",
        "Specs",
        "Specs.Abi.Aapcs",
        "Examples",
        "Examples.CaseStudies.Alpha.Spec",
        "Examples.Generated.AlphaObj",
        "Theorems",
        "Theorems.Alpha",
        "CaseStudies",
        "CaseStudies.Common.Sha512",
        "CaseStudies.Alpha.RandomHelper",
        "CaseStudies.Alpha.SpecHelpers",
        "CaseStudies.Alpha.Aux.Foo",
        "VerifiedLibraries.Alpha.Stray",
        "CaseStudies.Alpha.Witnesses.Foo",
        "CaseStudies.Alpha.WitnessHelpers",
    ] {
        assert_eq!(classify(unknown), None, "{unknown}");
    }
    assert!(Workspace::from_sources([("Proofs/Foo.lean", "")]).is_err());
    assert!(Workspace::from_sources([("CaseStudies/Alpha/Stray.lean", "")]).is_err());
}


#[test]
fn trust_category_classification() {
    use crate::policy::{TrustCategory::*, classify_path};

    let cases = [
        // Core engine TCB
        ("Arm64.lean", Some(Tcb)),
        ("Arm64/Trusted/ISA/Decode.lean", Some(Tcb)),
        ("Arm64/Trusted/Object/Labels.lean", Some(Tcb)),
        ("Arm64/Trusted/Spec/AsciiNum.lean", Some(Tcb)),
        ("Arm64/Trusted/Surface/Abi.lean", Some(Tcb)),
        ("Arm64/Trusted/Surface/Ascii.lean", Some(Tcb)),
        ("Arm64/Trusted/Surface/CType.lean", Some(Tcb)),
        ("tools/elf2lean/src/trusted_common/mod.rs", Some(Tcb)),
        ("tools/elf2lean/src/trusted_extractor/mod.rs", Some(Tcb)),
        ("tools/elf2lean/src/trusted_extractor/extracted_obj.rs", Some(Tcb)),
        ("tools/elf2lean/src/untrusted_atoms/mod.rs", Some(Proof)),
        ("tools/arm64-decompile/src/lib.rs", Some(Proof)),
        ("tools/arm64-decompile/src/main.rs", Some(Proof)),
        ("tools/arm64-decompile/Cargo.toml", Some(Proof)),
        ("tools/arm64-decompile/tests/lib_api.rs", Some(Proof)),
        ("tools/vdec/vdec-core/src/lib.rs", Some(Proof)),
        ("tools/vdec/vdec-core/Cargo.toml", Some(Proof)),
        ("tools/vdec/vdec-arm64/src/lib.rs", Some(Proof)),
        ("tools/vdec/vdec-arm64/Cargo.toml", Some(Proof)),
        ("tools/vdec/vdec-x86/src/lib.rs", Some(Proof)),
        ("tools/vdec/vdec-x86/Cargo.toml", Some(Proof)),
        ("tools/unicorn-x86/src/lib.rs", Some(Testing)),
        ("tools/x86-native-oracle/src/lib.rs", Some(Testing)),
        ("third_party/sail-x86-tests/README.md", Some(Doc)),
        ("third_party/sail-x86-tests/cases/add.json", Some(Testing)),
        ("third_party/go-1.28rc1/README.md", Some(Doc)),
        ("third_party/go-1.28rc1/verifyhints.patch", Some(Infra)),
        ("third_party/go-1.28rc1/LICENSE", Some(Infra)),
        ("third_party/go-1.28rc1/unexpected.go", None),
        ("third_party/go-1.28rc1/Unexpected.lean", None),
        ("tools/bv-smt/src/lib.rs", Some(Proof)),
        ("tools/bv-smt/src/main.rs", Some(Proof)),
        ("tools/bv-smt/Cargo.toml", Some(Proof)),
        ("tools/elf2lean/src/lib.rs", Some(Tcb)),
        ("tools/arm64-verification-engine/src/lib.rs", None),
        ("tools/proc-snapshot/src/untrusted_foo.rs", Some(Infra)),
        ("tools/snapshot-link/src/main.rs", Some(Infra)),
        ("tools/proc-snapshot/src/main.rs", Some(Infra)),
        ("tools/proc-snapshot/tests/snapshot.rs", Some(Testing)),
        // Case-study TCB
        ("tools/proc-snapshot/src/rsp.rs", Some(CaseStudiesTcb)),
        ("VerifiedLibraries/Common/Spec/Sha512.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Spec.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Spec/Model.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Generated/WidgetPlacedObj.bin", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Generated/WidgetPlacedObj.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Generated/WidgetExtractedObj.bin", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Generated/WidgetExtractedObj.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Generated/WidgetElfObj.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Generated/WidgetPlacedObjShard1.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Theorems.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Theorems/Top.lean", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Implementation/translation.toml", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Implementation/csrc/client_suite.c", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Implementation/tests/harness.c", Some(CaseStudiesTcb)),
        ("CaseStudies/Widget/Implementation/tests/harness.h", Some(CaseStudiesTcb)),
        ("VerifiedLibraries/Widget/Implementation/src/tests/helper.c", Some(CaseStudiesTcb)),
        ("third_party/hashbrown-0.17.1/src/lib.rs", Some(CaseStudiesTcb)),
        ("third_party/unknown-pkg/foo.c", None),
        // Testing
        ("Arm64/Testing/UnitTests.lean", Some(Testing)),
        ("ProofLib/Testing/SpecAudit.lean", Some(Testing)),
        ("ProofLib/Testing/LabelsCoverage.lean", Some(Testing)),
        ("CaseStudies/Widget/Testing/Audit.lean", Some(Testing)),
        ("CaseStudies/Widget/Testing/unit_tests_main.c", Some(Testing)),
        ("CaseStudies/Widget/Testing/run-widget-unit-tests.sh", Some(Testing)),
        ("CaseStudies/Widget/Implementation/src/tests.rs", Some(Testing)),
        ("CaseStudies/Widget/Implementation/tests/integration.rs", Some(Testing)),
        ("tools/isa-oracle/src/lib.rs", Some(Testing)),
        ("tools/isa-oracle/Cargo.toml", Some(Testing)),
        ("tools/run-trusted-tests/src/main.rs", Some(Testing)),
        ("tools/run-trusted-tests/Cargo.toml", Some(Testing)),
        ("tools/sail-aarch64/src/lib.rs", Some(Testing)),
        ("tools/sail-aarch64/Cargo.toml", Some(Testing)),
        ("tools/sail-x86/src/lib.rs", Some(Testing)),
        ("tools/sail-x86/Cargo.toml", Some(Testing)),
        ("tools/unicorn-aarch64/src/lib.rs", Some(Testing)),
        ("tools/unicorn-aarch64/Cargo.toml", Some(Testing)),
        ("tools/tcb-map/src/lib.rs", Some(Testing)),
        ("tools/tcb-map/Cargo.toml", Some(Testing)),
        ("tools/elf2lean/src/untrusted_dwarf/tests.rs", Some(Testing)),
        ("tools/elf2lean/src/tests.rs", Some(Testing)),
        ("tools/elf2lean/src/untrusted_atoms/tests.rs", Some(Testing)),
        ("tools/elf2lean/src/trusted_common/reloc_tests.rs", Some(Testing)),
        ("tools/elf2lean/src/trusted_extractor/test_util.rs", Some(Testing)),
        ("tools/elf2lean/src/trusted_common/attestation.rs", Some(Tcb)),
        ("tools/elf2lean/src/trusted_common/testsuite.rs", Some(Tcb)),
        ("scripts/tcb-map", Some(Testing)),
        ("scripts/dev/check-trust-guards.sh", Some(Testing)),
        ("evals/tools/lean_ide/EVAL.txtpb", Some(Testing)),
        ("evals/tools/arm64_decompile/EVAL.txtpb", Some(Testing)),
        ("evals/tools/tcb_map/EVAL.txtpb", Some(Testing)),
        ("evals/fixtures/Sample.lean", Some(Testing)),
        ("ProofLib/Core/TrustedClosure.lean", Some(Testing)),
        // Proof
        ("ProofLib.lean", Some(Proof)),
        ("ProofLib/Placed/LabelsCheck.lean", Some(Proof)),
        ("ProofLib/Placed/LabelsCoverage.lean", Some(Proof)),
        ("ProofLib/SepLogic/WP.lean", Some(Proof)),
        ("VerifiedLibraries/Common.lean", Some(Proof)),
        ("CaseStudies/Widget.lean", Some(Proof)),
        ("CaseStudies/Widget/Proofs/ParseProof.lean", Some(Proof)),
        ("CaseStudies/Widget/Proofs/Build/translation.toml", Some(Proof)),
        ("CaseStudies/Widget/Proofs/Build/build_atoms.sh", Some(Proof)),
        ("CaseStudies/Widget/Proofs/ParseSym.lean", Some(Proof)),
        ("CaseStudies/Widget/Witness/ParseWitness.lean", Some(Proof)),
        ("CaseStudies/Widget/Generated/WidgetObj.lean", Some(Proof)),
        ("CaseStudies/Widget/Generated/WidgetObj.code.bin", Some(Proof)),
        ("CaseStudies/Widget/Generated/WidgetObj.data.bin", Some(Proof)),
        ("CaseStudies/Widget/Generated/WidgetCode.lean", Some(Proof)),
        ("CaseStudies/Widget/Generated/WidgetElfFacts.lean", Some(Proof)),
        ("tools/elf2lean/src/untrusted_atoms/elf_placement.rs", Some(Proof)),
        // Infra
        ("tools/dev/repo-common/src/discovery.rs", Some(Infra)),
        ("tools/elf2lean/src/untrusted_dwarf/mod.rs", Some(Infra)),
        ("tools/elf2lean/src/untrusted_index/mod.rs", Some(Infra)),
        ("tools/dev/arm-asl-extract/src/lib.rs", Some(Infra)),
        ("tools/dev/intel-sdm-extract/src/lib.rs", Some(Infra)),
        ("tools/dev/repo-lints/src/lib.rs", Some(Infra)),
        ("tools/dev/repo-lints/Cargo.toml", Some(Infra)),
        ("tools/dev/ci-tools/src/main.rs", Some(Infra)),
        ("tools/dev/spec-oracle/src/lib.rs", Some(Infra)),
        ("tools/elf2lean/src/main.rs", Some(Infra)),
        ("tools/elf2lean/src/untrusted_driver/mod.rs", Some(Infra)),
        ("tools/elf2lean/src/untrusted_driver/pipeline.rs", Some(Infra)),
        ("lakefile.lean", Some(Infra)),
        (".githooks/pre-push", Some(Infra)),
        ("lake-manifest.json", Some(Infra)),
        ("AsmCore/lakefile.toml", Some(Infra)),
        ("AsmCore/lake-manifest.json", Some(Infra)),
        ("Arm64/lakefile.toml", Some(Infra)),
        ("Arm64/lake-manifest.json", Some(Infra)),
        ("Arm64/Testing/lakefile.toml", Some(Infra)),
        ("Arm64/Testing/lake-manifest.json", Some(Infra)),
        ("ProofLib/lakefile.toml", Some(Infra)),
        ("ProofLib/lake-manifest.json", Some(Infra)),
        ("ProofLib/Core/lakefile.toml", Some(Infra)),
        ("ProofLib/Core/lake-manifest.json", Some(Infra)),
        ("ProofLib/Arm64/lakefile.toml", Some(Infra)),
        ("ProofLib/Arm64/lake-manifest.json", Some(Infra)),
        ("CaseStudies/Widget/lakefile.lean", Some(Infra)),
        ("CaseStudies/Widget/ci.toml", Some(Infra)),
        ("lean-toolchain", Some(Infra)),
        ("LICENSE", Some(Infra)),
        ("copy.bara.sky", Some(Infra)),
        (".github/workflows/ci.yml", Some(Infra)),
        ("scripts/fetch-upstream-sources.sh", Some(Infra)),
        ("scripts/dev/pre-push-check", Some(Infra)),
        ("scripts/ci/build-shard.sh", Some(Infra)),
        ("scripts/Scratch.lean", Some(Infra)),
        ("docs/scratch/Site1.lean", Some(Infra)),
        ("tools/elf2lean/Cargo.toml", Some(Infra)),
        // Doc
        ("README.md", Some(Doc)),
        ("docs/guides/module-map.md", Some(Doc)),
        ("Arm64/Trusted/README.md", Some(Doc)),
        ("CaseStudies/Widget/Implementation/README.md", Some(Doc)),
        ("tools/elf2lean/README.md", Some(Doc)),
        ("tools/arm64-decompile/README.md", Some(Doc)),
        ("tools/tcb-map/README.md", Some(Doc)),
        // Unknown / fail-closed
        ("unknown_top_level/foo.txt", None),
        ("Specs/Abi.lean", None),
        ("Examples/UnitTests/Graph/Spec.lean", None),
        ("Theorems/Widget.lean", None),
        ("Implementation/widget/widget.c", None),
        ("tools/repo-common/Cargo.toml", None),
        ("CaseStudies/Widget/RandomHelper.lean", None),
        ("CaseStudies/Widget/Witnesses/Foo.lean", None),
        ("CaseStudies/Widget/stray.sh", None),
    ];
    for (path, expected) in cases {
        assert_eq!(classify_path(path), expected, "{path}");
    }
}


#[test]
fn package_isolation_and_standalone_case_study_classification() {
    let ws = Workspace::from_sources([
        ("Arm64.lean", "def a := 1\n"),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Arm64\ndef spec := 1\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/Core.lean",
            "import CaseStudies.Alpha.Spec\ntheorem t : True := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/CrossPkg.lean",
            "import CaseStudies.Beta.Spec\ntheorem t2 : True := trivial\n",
        ),
        (
            "CaseStudies/Beta/Spec.lean",
            "import Arm64\ndef betaSpec := 1\n",
        ),
    ])
    .unwrap();
    let v = ws.check_all();
    assert!(
        v.iter().any(|x| x.path == "CaseStudies/Alpha/Proofs/CrossPkg.lean"
            && x.rule.starts_with("package-isolation")),
        "{v:#?}"
    );

    let ws_vl = Workspace::from_sources([
        ("Arm64.lean", "def a := 1\n"),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Arm64\ndef spec := 1\n",
        ),
        (
            "VerifiedLibraries/Widget/Theorems/Top.lean",
            "module\npublic import CaseStudies.Alpha.Spec\n@[expose] public section\ntheorem t : True := trivial\nend\n",
        ),
        (
            "VerifiedLibraries/Widget/Testing/SpecAudit.lean",
            "import CaseStudies.Alpha.Spec\ntheorem test_ok : True := trivial\n",
        ),
    ])
    .unwrap();
    let v_vl = ws_vl.check_imports();
    assert!(
        v_vl.iter()
            .any(|x| x.path == "VerifiedLibraries/Widget/Theorems/Top.lean"
                && x.rule.starts_with("package-isolation:")),
        "{v_vl:#?}"
    );
    assert!(
        v_vl.iter()
            .any(|x| x.path == "VerifiedLibraries/Widget/Testing/SpecAudit.lean"
                && x.rule.starts_with("package-isolation:")),
        "{v_vl:#?}"
    );
}


#[test]
fn trusted_tcb_directory_classification_fails_closed_on_unclassified_modules() {
    use crate::policy::{TrustedTcbTier, classify_trusted_tcb_module};

    let root = crate::discovery::default_repo_root();
    let live_ws = Workspace::load(&root).unwrap();
    for (name, m) in &live_ws.modules {
        if m.class.lib == Lib::Arm64 && m.class.role == Role::Spec {
            assert!(
                classify_trusted_tcb_module(name).is_some(),
                "live `Arm64` TCB module `{name}` (`{}`) must be classified",
                m.path
            );
        }
    }

    for core in [
        "Arm64.Trusted.ISA.Syntax",
        "Arm64.Trusted.SystemISA",
        "Arm64.Trusted.SystemISA.Semantics",
        "Arm64.Trusted.Process.Types",
        "Arm64.Trusted.Syscalls",
        "Arm64.Trusted.Syscalls.Include.Uapi",
        "Arm64.Trusted.Spec.AsciiNum",
        "Arm64.Trusted.Spec.RustHeap",
    ] {
        assert_eq!(
            classify_trusted_tcb_module(core),
            Some(TrustedTcbTier::CoreInitOnly),
            "{core}"
        );
    }
    for surface in [
        "Arm64",
        "Arm64.Trusted",
        "Arm64.Trusted.Process",
        "Arm64.Trusted.Surface.Abi",
        "Arm64.Trusted.Surface.Ascii",
        "Arm64.Trusted.Surface.CType",
        "Arm64.Trusted.Surface.FileBytes",
        "Arm64.Trusted.Surface.HexCode",
        "Arm64.Trusted.Surface.IncludeBytes",
    ] {
        assert_eq!(
            classify_trusted_tcb_module(surface),
            Some(TrustedTcbTier::SurfaceMacro),
            "{surface}"
        );
    }

    let v = check(&[
        ("Arm64/Trusted/ISA/NewIsa.lean", "import Init.Data.BitVec\ndef i := 0\n"),
        ("Arm64/Trusted/Object/NewObj.lean", "def o := 0\n"),
        ("Arm64/Trusted/Process/NewProc.lean", "def p := 0\n"),
        ("Arm64/Trusted/Surface/NewMacro.lean", "import Lean.Elab.Term\ndef m := 0\n"),
        ("Arm64/Trusted/Spec/NewSemanticSpec.lean", "import Lean.Elab.Term\ndef s := 0\n"),
        ("Arm64/NewRoot.lean", "def r := 0\n"),
        ("Arm64/Trusted/NewTop.lean", "def t := 0\n"),
        ("Arm64/Trusted/Surface.lean", "def u := 0\n"),
        ("Arm64/Trusted/Unknown/Foo.lean", "def f := 0\n"),
    ]);
    for ok in [
        "Arm64/Trusted/ISA/NewIsa.lean",
        "Arm64/Trusted/Object/NewObj.lean",
        "Arm64/Trusted/Process/NewProc.lean",
        "Arm64/Trusted/Surface/NewMacro.lean",
    ] {
        assert!(!v.iter().any(|x| x.path == ok), "expected `{ok}` to pass: {v:#?}");
    }
    assert!(
        has(
            &v,
            "Arm64/Trusted/Spec/NewSemanticSpec.lean",
            "core-tcb-init-only: semantic core module"
        ),
        "{v:#?}"
    );
    for unclassified in [
        "Arm64/NewRoot.lean",
        "Arm64/Trusted/NewTop.lean",
        "Arm64/Trusted/Surface.lean",
        "Arm64/Trusted/Unknown/Foo.lean",
    ] {
        assert!(
            has(&v, unclassified, "core-tcb-init-only: unclassified `Arm64` TCB module"),
            "expected `{unclassified}` to fail closed: {v:#?}"
        );
    }
}


#[test]
fn arm64_legacy_has_no_proof_carveout_and_fails_closed() {
    use crate::policy::{TrustCategory, classify_path, classify_trusted_tcb_module};

    for (path, mod_name) in [
        ("Arm64/Legacy.lean", "Arm64.Legacy"),
        (
            "Arm64/Legacy/Object/LinkedImage.lean",
            "Arm64.Legacy.Object.LinkedImage",
        ),
        ("Arm64/Legacy/Spec/Library.lean", "Arm64.Legacy.Spec.Library"),
    ] {
        assert_eq!(
            classify_path(path),
            Some(TrustCategory::Tcb),
            "`{path}` must not receive a `Proof` carveout"
        );
        assert_eq!(
            classify(mod_name),
            Some(ModuleClass {
                lib: Lib::Arm64,
                role: Role::Spec,
            }),
            "`{mod_name}` must classify strictly as `Arm64:Spec`"
        );
        assert_eq!(
            classify_trusted_tcb_module(mod_name),
            None,
            "`{mod_name}` must be unclassified so `core-tcb-init-only` rejects it"
        );
    }

    let v = check(&[
        ("Arm64/Legacy.lean", "def l := 0\n"),
        (
            "Arm64/Legacy/Object/LinkedImage.lean",
            "import Arm64.Legacy\ndef li := 0\n",
        ),
    ]);
    for path in ["Arm64/Legacy.lean", "Arm64/Legacy/Object/LinkedImage.lean"] {
        assert!(
            has(&v, path, "core-tcb-init-only: unclassified `Arm64` TCB module"),
            "expected `{path}` to fail closed under `core-tcb-init-only`: {v:#?}"
        );
    }
}


#[test]
fn equivalence_spec_modules_are_trusted_case_studies_tcb() {
    use crate::policy::{TrustCategory, classify_path, is_case_study_path};
    for module in ["Equivalence.Spec", "Equivalence.Spec.Basic"] {
        assert_eq!(
            classify(module),
            Some(ModuleClass {
                lib: Lib::Equivalence,
                role: Role::Spec,
            }),
            "{module}"
        );
    }
    assert_eq!(
        classify_path("Equivalence/Spec/Basic.lean"),
        Some(TrustCategory::CaseStudiesTcb)
    );
    assert!(discovery::is_spec_path("Equivalence/Spec/Basic.lean"));
    assert!(is_case_study_path("Equivalence/Spec/Basic.lean"));
}


#[test]
fn equivalence_proofs_modules_are_untrusted_proof() {
    use crate::policy::{TrustCategory, classify_path};
    for module in ["Equivalence.Proofs", "Equivalence.Proofs.Basic"] {
        assert_eq!(
            classify(module),
            Some(ModuleClass {
                lib: Lib::Equivalence,
                role: Role::Proof,
            }),
            "{module}"
        );
    }
    assert_eq!(
        classify_path("Equivalence/Proofs/Basic.lean"),
        Some(TrustCategory::Proof)
    );
    assert!(!discovery::is_spec_path("Equivalence/Proofs/Basic.lean"));
    // Tests, package configuration, and fail-closed strays.
    assert_eq!(
        classify("Equivalence.Testing.Smoke"),
        Some(ModuleClass {
            lib: Lib::Testing,
            role: Role::Test,
        })
    );
    for (path, category) in [
        ("Equivalence/lakefile.toml", TrustCategory::Infra),
        ("Equivalence/lake-manifest.json", TrustCategory::Infra),
        ("Equivalence/Testing/vectors.json", TrustCategory::Testing),
        ("Equivalence/README.md", TrustCategory::Doc),
    ] {
        assert_eq!(classify_path(path), Some(category), "{path}");
    }
    for unknown in ["Equivalence", "Equivalence.Stray", "Equivalence.Helpers.Foo"] {
        assert_eq!(classify(unknown), None, "{unknown}");
    }
    assert_eq!(classify_path("Equivalence/stray.txt"), None);
}


#[test]
fn discover_campaign_package_dirs_finds_case_studies() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for (rel, contents) in [
        ("CaseStudies/Alpha/lakefile.lean", "package alpha\n"),
        ("CaseStudies/Beta/lakefile.toml", "name = \"beta\"\n"),
        ("CaseStudies/_template/lakefile.lean", "package t\n"),
        ("CaseStudies/NoLake/Spec.lean", "def x := 1\n"),
    ] {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, contents).unwrap();
    }
    assert_eq!(
        discovery::discover_campaign_package_dirs(root),
        vec![
            "CaseStudies/Alpha".to_string(),
            "CaseStudies/Beta".to_string(),
        ]
    );
}


#[test]
fn vendored_third_party_classification_and_import_guards() {
    use crate::discovery::{module_name_of_path, walk_lean_files};
    use crate::policy::{TrustCategory, classify_path, is_case_study_path};

    // (a) Allowlisted case-study C/Rust upstream sources stay `CaseStudiesTcb` (`is_case_study_path = true`).
    assert_eq!(
        classify_path("third_party/hashbrown-0.17.1/src/lib.rs"),
        Some(TrustCategory::CaseStudiesTcb)
    );
    assert!(is_case_study_path("third_party/hashbrown-0.17.1/src/lib.rs"));

    // (b) Vendored Lean proof libraries map to `Iris.*` / `Batteries.*` (`ProofLib:Proof`, `Proof`)
    //     and are part of engine proof infrastructure (`is_case_study_path = false`).
    let iris_auth = "third_party/iris-lean-391b22c6/Iris/Algebra/Auth.lean";
    assert_eq!(classify_path(iris_auth), Some(TrustCategory::Proof));
    assert!(!is_case_study_path(iris_auth));
    assert_eq!(module_name_of_path(iris_auth), "Iris.Algebra.Auth");
    assert_eq!(
        classify("Iris.Algebra.Auth"),
        Some(ModuleClass {
            lib: Lib::ProofLib,
            role: Role::Proof,
        })
    );
    let bat_perm = "third_party/batteries-f2effa3d/Batteries/Data/List/Perm.lean";
    assert_eq!(classify_path(bat_perm), Some(TrustCategory::Proof));
    assert!(!is_case_study_path(bat_perm));
    assert_eq!(module_name_of_path(bat_perm), "Batteries.Data.List.Perm");
    assert_eq!(
        classify("Batteries.Data.List.Perm"),
        Some(ModuleClass {
            lib: Lib::ProofLib,
            role: Role::Proof,
        })
    );

    // (c) Non-`.lean`, non-`.md` metadata in vendored Lean proof libraries is `Infra`; `.md` is `Doc`;
    //     unexpected files inside a vendored Lean library fail closed (`None`).
    assert_eq!(
        classify_path("third_party/iris-lean-391b22c6/NOTICE"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(
        classify_path("third_party/iris-lean-391b22c6/LICENSE"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(
        classify_path("third_party/batteries-f2effa3d/LICENSE"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(
        classify_path("third_party/iris-lean-391b22c6/MODIFICATIONS.md"),
        Some(TrustCategory::Doc)
    );
    assert_eq!(classify_path("third_party/iris-lean-391b22c6/foo.c"), None);
    assert_eq!(
        classify_path("third_party/iris-lean-391b22c6/UnexpectedRoot.lean"),
        None
    );

    // (d) `Role::Spec` (`Arm64/Trusted/**`, `**/Spec*`) importing `Iris.*` or `Batteries.*` is
    //     rejected by `check_imports`, while `ProofLib` and `Proofs` importing them is allowed.
    let v = check(&[
        (
            "third_party/batteries-f2effa3d/Batteries/Data/List/Perm.lean",
            "theorem perm_ok : True := trivial\n",
        ),
        (
            "third_party/iris-lean-391b22c6/Iris/Algebra/Auth.lean",
            "import Batteries.Data.List.Perm\ntheorem auth_ok : True := trivial\n",
        ),
        (
            "ProofLib/Logic/World.lean",
            "import Iris.Algebra.Auth\ntheorem world_ok : True := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/Main.lean",
            "import Iris.Algebra.Auth\ntheorem main_ok : True := trivial\n",
        ),
        (
            "Arm64/Trusted/ISA/BadIris.lean",
            "import Iris.Algebra.Auth\ndef x := 1\n",
        ),
        (
            "CaseStudies/Alpha/Spec/Top.lean",
            "import Iris.Algebra.Auth\ndef topSpec : Prop := True\n",
        ),
        (
            "VerifiedLibraries/Alpha/Spec/Top.lean",
            "import Batteries.Data.List.Perm\ndef libSpec : Prop := True\n",
        ),
    ]);
    assert!(
        !v.iter()
            .any(|x| x.path == "ProofLib/Logic/World.lean"
                || x.path == "CaseStudies/Alpha/Proofs/Main.lean"),
        "expected ProofLib and Proofs imports of Iris.* to pass: {v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/ISA/BadIris.lean", "layering:"),
        "expected Arm64/Trusted import of Iris.* to be rejected: {v:#?}"
    );
    assert!(
        has(&v, "CaseStudies/Alpha/Spec/Top.lean", "Spec module"),
        "expected CaseStudies Spec import of Iris.* to be rejected: {v:#?}"
    );
    assert!(
        has(&v, "VerifiedLibraries/Alpha/Spec/Top.lean", "Spec module"),
        "expected VerifiedLibraries Spec import of Batteries.* to be rejected: {v:#?}"
    );

    // (e) Unknown `third_party/<dir>` fails closed (`None`), and `walk_lean_files` / `Workspace::load`
    //     scans vendored Lean proof libraries (catching `unsafe` / `sorry`) while skipping case-study C/Rust dirs.
    assert_eq!(classify_path("third_party/unknown-pkg/foo.c"), None);
    assert_eq!(classify_path("third_party/unknown-pkg/README.md"), None);
    assert_eq!(classify_path("third_party/unknown-pkg/Iris/Foo.lean"), None);

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let iris_dir = root.join("third_party/iris-lean-391b22c6/Iris/Algebra");
    let hb_dir = root.join("third_party/hashbrown-0.17.1/src");
    fs::create_dir_all(&iris_dir).unwrap();
    fs::create_dir_all(&hb_dir).unwrap();
    fs::write(
        iris_dir.join("Auth.lean"),
        "unsafe def badHelper : Nat := 0\n",
    )
    .unwrap();
    fs::write(hb_dir.join("ignored.lean"), "axiom ignored : False\n").unwrap();

    let walked = walk_lean_files(root).unwrap();
    assert_eq!(
        walked,
        vec!["third_party/iris-lean-391b22c6/Iris/Algebra/Auth.lean"]
    );
    let loaded_v = Workspace::load(root).unwrap().check_all();
    assert!(
        has(
            &loaded_v,
            "third_party/iris-lean-391b22c6/Iris/Algebra/Auth.lean",
            "unsafe"
        ),
        "expected Workspace::load to scan vendored Iris files for unsafe: {loaded_v:#?}"
    );
}


#[test]
fn asm_core_and_split_prooflib_layering_and_classification() {
    use crate::policy::{TrustCategory, TrustedTcbTier, classify_path, classify_trusted_tcb_module};

    // Classification
    assert_eq!(
        classify("AsmCore"),
        Some(ModuleClass {
            lib: Lib::AsmCore,
            role: Role::Spec
        })
    );
    assert_eq!(
        classify("AsmCore.Memory"),
        Some(ModuleClass {
            lib: Lib::AsmCore,
            role: Role::Spec
        })
    );
    assert_eq!(
        classify("ProofLib.Core.Pkg"),
        Some(ModuleClass {
            lib: Lib::ProofLib,
            role: Role::Proof
        })
    );
    assert_eq!(
        classify("ProofLib.Arm64.Pkg"),
        Some(ModuleClass {
            lib: Lib::ProofLib,
            role: Role::Proof
        })
    );
    assert_eq!(
        classify("ProofLib.Core.Testing.PolyIpmTests"),
        Some(ModuleClass {
            lib: Lib::Testing,
            role: Role::Test
        })
    );
    assert_eq!(
        classify("ProofLib.Arm64.Testing.FastExec.UnitTests"),
        Some(ModuleClass {
            lib: Lib::Testing,
            role: Role::Test
        })
    );

    // Trusted TCB tiers
    assert_eq!(
        classify_trusted_tcb_module("AsmCore.Memory"),
        Some(TrustedTcbTier::CoreInitOnly)
    );
    assert_eq!(
        classify_trusted_tcb_module("AsmCore.Process.Semantics"),
        Some(TrustedTcbTier::CoreInitOnly)
    );
    assert_eq!(
        classify_trusted_tcb_module("AsmCore.Surface.Ascii"),
        Some(TrustedTcbTier::SurfaceMacro)
    );
    assert_eq!(
        classify_trusted_tcb_module("AsmCore"),
        Some(TrustedTcbTier::SurfaceMacro)
    );
    assert_eq!(classify_trusted_tcb_module("AsmCore.Unknown"), None);

    // Path categories (both pre-split Stage 1 and split Stage 2 ProofLib layouts)
    assert_eq!(classify_path("AsmCore/lakefile.toml"), Some(TrustCategory::Infra));
    assert_eq!(
        classify_path("AsmCore/lake-manifest.json"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(classify_path("ProofLib/lakefile.toml"), Some(TrustCategory::Infra));
    assert_eq!(
        classify_path("ProofLib/lake-manifest.json"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(
        classify_path("ProofLib/Core/lakefile.toml"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(
        classify_path("ProofLib/Core/lake-manifest.json"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(
        classify_path("ProofLib/Arm64/lakefile.toml"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(
        classify_path("ProofLib/Arm64/lake-manifest.json"),
        Some(TrustCategory::Infra)
    );
    assert_eq!(
        classify_path("tools/vdec-ir/src/lib.rs"),
        Some(TrustCategory::Proof)
    );

    // DAG: AsmCore <- Arm64 <- Specs <- ProofLib
    assert!(Lib::AsmCore.may_import(Lib::AsmCore));
    assert!(Lib::Arm64.may_import(Lib::AsmCore));
    assert!(!Lib::AsmCore.may_import(Lib::Arm64));
    assert!(Lib::Specs.may_import(Lib::AsmCore));
    assert!(Lib::Specs.may_import(Lib::Arm64));
    assert!(!Lib::AsmCore.may_import(Lib::Specs));
    assert!(Lib::ProofLib.may_import(Lib::AsmCore));
    assert!(!Lib::AsmCore.may_import(Lib::ProofLib));
    assert!(Lib::Arm64Testing.may_import(Lib::AsmCore));
    assert!(Lib::Equivalence.may_import(Lib::AsmCore));
    assert!(Lib::Theorems.may_import(Lib::AsmCore));

    // Engine closure counts both AsmCore and Arm64 modules.
    let ws = Workspace::from_sources([
        ("AsmCore/Memory.lean", "def mem := 0\n"),
        (
            "Arm64/Trusted/ISA/Syntax.lean",
            "import AsmCore.Memory\ndef a64 := 0\n",
        ),
        (
            "CaseStudies/Alpha/Spec/Top.lean",
            "import Arm64.Trusted.ISA.Syntax\ndef s := 0\n",
        ),
    ])
    .unwrap();
    let alpha_closure = ws.whole_process_trusted_closure("Alpha");
    assert!(alpha_closure.contains_key("AsmCore.Memory"));
    assert!(alpha_closure.contains_key("Arm64.Trusted.ISA.Syntax"));
    assert_eq!(ws.engine_closure_lines(alpha_closure.keys()), (2, 3));
}


#[test]
fn evals_dir_lean_files_are_skipped_by_discovery_and_classified_as_testing() {
    use crate::discovery::walk_lean_files;
    use crate::policy::{TrustCategory, classify_path};

    assert_eq!(
        classify_path("evals/fixtures/Sample.lean"),
        Some(TrustCategory::Testing)
    );

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let evals_dir = root.join("evals/fixtures");
    fs::create_dir_all(&evals_dir).unwrap();
    fs::write(evals_dir.join("Sample.lean"), "def x : Nat := 0\n").unwrap();

    let walked = walk_lean_files(root).unwrap();
    assert!(
        walked.is_empty(),
        "expected evals/ .lean files to be skipped by walk_lean_files, got: {walked:#?}"
    );
    let loaded = Workspace::load(root).unwrap();
    assert!(loaded.check_all().is_empty());
}


#[test]
fn x86_libs_layering_tcb_tier_and_paths() {
    use crate::policy::{TrustCategory, TrustedTcbTier, classify_path, classify_trusted_tcb_module};

    // Module classification
    assert_eq!(
        classify("X86"),
        Some(ModuleClass { lib: Lib::X86, role: Role::Spec })
    );
    assert_eq!(
        classify("X86.Trusted.ISA.Decode"),
        Some(ModuleClass { lib: Lib::X86, role: Role::Spec })
    );
    assert_eq!(
        classify("X86.Testing"),
        Some(ModuleClass { lib: Lib::X86Testing, role: Role::Test })
    );
    assert_eq!(
        classify("X86.Testing.Harness.Encode"),
        Some(ModuleClass { lib: Lib::X86Testing, role: Role::Test })
    );
    assert_eq!(
        classify("X86.Testing.Audit.Fixtures"),
        Some(ModuleClass { lib: Lib::X86Testing, role: Role::Fixture })
    );
    assert_eq!(
        classify("ProofLib.X86.Core.World"),
        Some(ModuleClass { lib: Lib::ProofLibX86, role: Role::Proof })
    );
    assert_eq!(
        classify("ProofLib.X86.Testing"),
        Some(ModuleClass { lib: Lib::Testing, role: Role::Test })
    );
    assert_eq!(
        classify("ProofLib.X86.Testing.AdversarialShapes"),
        Some(ModuleClass { lib: Lib::Testing, role: Role::Test })
    );

    // TCB tiers
    assert_eq!(
        classify_trusted_tcb_module("X86.Trusted.ISA.Decode"),
        Some(TrustedTcbTier::CoreInitOnly)
    );
    assert_eq!(
        classify_trusted_tcb_module("X86.Trusted.Syscalls"),
        Some(TrustedTcbTier::CoreInitOnly)
    );
    assert_eq!(
        classify_trusted_tcb_module("X86.Trusted.Object.Reloc"),
        Some(TrustedTcbTier::CoreInitOnly)
    );
    assert_eq!(
        classify_trusted_tcb_module("X86"),
        Some(TrustedTcbTier::SurfaceMacro)
    );
    assert_eq!(
        classify_trusted_tcb_module("X86.Trusted"),
        Some(TrustedTcbTier::SurfaceMacro)
    );
    assert_eq!(
        classify_trusted_tcb_module("X86.Trusted.Process"),
        Some(TrustedTcbTier::SurfaceMacro)
    );
    assert_eq!(
        classify_trusted_tcb_module("X86.Trusted.Surface.Abi"),
        Some(TrustedTcbTier::SurfaceMacro)
    );
    assert_eq!(classify_trusted_tcb_module("X86.Stray"), None);

    // Path categories
    assert_eq!(classify_path("X86/lakefile.toml"), Some(TrustCategory::Infra));
    assert_eq!(classify_path("X86/lake-manifest.json"), Some(TrustCategory::Infra));
    assert_eq!(classify_path("X86/Testing/lakefile.toml"), Some(TrustCategory::Infra));
    assert_eq!(classify_path("X86/Testing/lake-manifest.json"), Some(TrustCategory::Infra));
    assert_eq!(classify_path("ProofLib/X86/lakefile.toml"), Some(TrustCategory::Infra));
    assert_eq!(classify_path("ProofLib/X86/lake-manifest.json"), Some(TrustCategory::Infra));
    assert_eq!(classify_path("X86/Trusted/ISA/Decode.lean"), Some(TrustCategory::Tcb));
    assert_eq!(classify_path("X86/Testing/Harness/Encode.lean"), Some(TrustCategory::Testing));
    assert_eq!(classify_path("ProofLib/X86/Core/World.lean"), Some(TrustCategory::Proof));
    assert_eq!(classify_path("ProofLib/X86/Testing/AdversarialShapes.lean"), Some(TrustCategory::Testing));
    assert_eq!(classify_path("tools/vdec/vdec-x86/src/lib.rs"), Some(TrustCategory::Proof));
    assert_eq!(classify_path("tools/unicorn-x86/src/lib.rs"), Some(TrustCategory::Testing));
    assert_eq!(classify_path("tools/x86-native-oracle/src/lib.rs"), Some(TrustCategory::Testing));
    assert_eq!(classify_path("third_party/sail-x86-tests/corpus.json"), Some(TrustCategory::Testing));
    assert_eq!(classify_path("third_party/sail-x86-tests/README.md"), Some(TrustCategory::Doc));

    // Mutual isolation of Arm64 and X86 DAGs
    assert!(Lib::X86.may_import(Lib::AsmCore));
    assert!(Lib::X86.may_import(Lib::X86));
    assert!(!Lib::X86.may_import(Lib::Arm64));
    assert!(!Lib::Arm64.may_import(Lib::X86));
    assert!(!Lib::ProofLib.may_import(Lib::X86));
    assert!(!Lib::ProofLib.may_import(Lib::ProofLibX86));
    assert!(Lib::ProofLibX86.may_import(Lib::AsmCore));
    assert!(Lib::ProofLibX86.may_import(Lib::X86));
    assert!(Lib::ProofLibX86.may_import(Lib::ProofLib));
    assert!(!Lib::ProofLibX86.may_import(Lib::Arm64));
    assert!(!Lib::ProofLibX86.may_import(Lib::Specs));
    assert!(Lib::X86Testing.may_import(Lib::AsmCore));
    assert!(Lib::X86Testing.may_import(Lib::X86));
    assert!(Lib::X86Testing.may_import(Lib::ProofLib));
    assert!(Lib::X86Testing.may_import(Lib::ProofLibX86));
    assert!(!Lib::X86Testing.may_import(Lib::Arm64));
    assert!(!Lib::Arm64Testing.may_import(Lib::X86));
    assert!(!Lib::Arm64Testing.may_import(Lib::ProofLibX86));
    assert!(Lib::Theorems.may_import(Lib::X86));
    assert!(Lib::Theorems.may_import(Lib::ProofLibX86));
    assert!(!Lib::Theorems.may_import(Lib::X86Testing));

    // Engine closure counts AsmCore + X86 without pulling Arm64
    let ws = Workspace::from_sources([
        ("AsmCore/Memory.lean", "def mem := 0\n"),
        ("X86/Trusted/ISA/Syntax.lean", "import AsmCore.Memory\ndef x := 0\n"),
        ("CaseStudies/Beta/Spec/Top.lean", "import X86.Trusted.ISA.Syntax\ndef s := 0\n"),
    ])
    .unwrap();
    let beta_closure = ws.whole_process_trusted_closure("Beta");
    assert!(beta_closure.contains_key("AsmCore.Memory"));
    assert!(beta_closure.contains_key("X86.Trusted.ISA.Syntax"));
    assert_eq!(ws.engine_closure_lines(beta_closure.keys()), (2, 3));
}


#[test]
fn vendored_inner_prefixes_duplicate_modules_and_symlinks_fail_closed() {
    use crate::discovery::{strip_vendored_lean_lib_src_dir, walk_lean_files};
    use crate::policy::classify_path;

    // 1. Vendored `third_party/` inner prefixes must match the library's own module root.
    assert_eq!(
        strip_vendored_lean_lib_src_dir("third_party/iris-lean-391b22c6/Iris.lean"),
        Some("Iris.lean")
    );
    assert_eq!(
        strip_vendored_lean_lib_src_dir("third_party/iris-lean-391b22c6/Iris/Algebra/Auth.lean"),
        Some("Iris/Algebra/Auth.lean")
    );
    assert_eq!(
        strip_vendored_lean_lib_src_dir("third_party/batteries-f2effa3d/Batteries.lean"),
        Some("Batteries.lean")
    );
    for spoofed in [
        "third_party/iris-lean-391b22c6/CaseStudies/UpperCli/Theorems/Top.lean",
        "third_party/iris-lean-391b22c6/Arm64/Trusted/ISA/Eval.lean",
        "third_party/iris-lean-391b22c6/Batteries/Foo.lean",
        "third_party/batteries-f2effa3d/Iris/Foo.lean",
        "third_party/iris-lean-391b22c6/IrisExtra/Foo.lean",
    ] {
        assert_eq!(
            strip_vendored_lean_lib_src_dir(spoofed),
            None,
            "spoofed vendored path `{spoofed}` must not strip to a first-party root"
        );
        assert_eq!(
            classify_path(spoofed),
            None,
            "spoofed vendored path `{spoofed}` must fail closed in classify_path"
        );
    }

    // 2. Duplicate module keys fail closed in both `from_sources` and `Workspace::load`.
    let dup_err = Workspace::from_sources([
        ("third_party/iris-lean-aaa/Iris/Dup.lean", "module\n"),
        ("third_party/iris-lean-bbb/Iris/Dup.lean", "module\n"),
    ])
    .unwrap_err()
    .to_string();
    assert!(
        dup_err.contains("duplicate Lean module `Iris.Dup`"),
        "expected duplicate module error, got: {dup_err}"
    );

    let tmp_dup = tempfile::tempdir().unwrap();
    let d1 = tmp_dup.path().join("third_party/iris-lean-aaa/Iris");
    let d2 = tmp_dup.path().join("third_party/iris-lean-bbb/Iris");
    fs::create_dir_all(&d1).unwrap();
    fs::create_dir_all(&d2).unwrap();
    fs::write(d1.join("Dup.lean"), "module\n").unwrap();
    fs::write(d2.join("Dup.lean"), "module\n").unwrap();
    let load_dup_err = Workspace::load(tmp_dup.path()).unwrap_err().to_string();
    assert!(
        load_dup_err.contains("duplicate Lean module `Iris.Dup`"),
        "expected Workspace::load duplicate module error, got: {load_dup_err}"
    );

    // 3. Symlinked `.lean` files and symlinked directories fail closed in `walk_lean_files`,
    //    while symlinks inside `SKIP_DIRS` (e.g. `scripts/`) remain ignored.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let tmp_sym_file = tempfile::tempdir().unwrap();
        let proofs = tmp_sym_file.path().join("CaseStudies/Alpha/Proofs");
        fs::create_dir_all(&proofs).unwrap();
        fs::write(proofs.join("Real.lean"), "module\n").unwrap();
        symlink(proofs.join("Real.lean"), proofs.join("Sneaky.lean")).unwrap();
        let sym_err = walk_lean_files(tmp_sym_file.path()).unwrap_err().to_string();
        assert!(
            sym_err.contains("symlinked Lean file"),
            "expected symlinked Lean file error, got: {sym_err}"
        );

        let tmp_dangling = tempfile::tempdir().unwrap();
        let proofs2 = tmp_dangling.path().join("CaseStudies/Alpha/Proofs");
        fs::create_dir_all(&proofs2).unwrap();
        symlink(proofs2.join("Missing.lean"), proofs2.join("Dangling.lean")).unwrap();
        let dangling_err = walk_lean_files(tmp_dangling.path()).unwrap_err().to_string();
        assert!(
            dangling_err.contains("symlinked Lean file"),
            "expected dangling symlinked Lean file error, got: {dangling_err}"
        );

        let tmp_sym_dir = tempfile::tempdir().unwrap();
        let real_dir = tmp_sym_dir.path().join("CaseStudies/Alpha/RealProofs");
        fs::create_dir_all(&real_dir).unwrap();
        fs::write(real_dir.join("A.lean"), "module\n").unwrap();
        symlink(
            &real_dir,
            tmp_sym_dir.path().join("CaseStudies/Alpha/Proofs"),
        )
        .unwrap();
        let dir_err = walk_lean_files(tmp_sym_dir.path()).unwrap_err().to_string();
        assert!(
            dir_err.contains("symlinked directory"),
            "expected symlinked directory error, got: {dir_err}"
        );

        let tmp_skip = tempfile::tempdir().unwrap();
        let scripts_dir = tmp_skip.path().join("scripts");
        fs::create_dir_all(&scripts_dir).unwrap();
        fs::write(scripts_dir.join("real.sh"), "#!/bin/sh\n").unwrap();
        symlink(scripts_dir.join("real.sh"), scripts_dir.join("link.sh")).unwrap();
        assert!(walk_lean_files(tmp_skip.path()).unwrap().is_empty());
    }
}


