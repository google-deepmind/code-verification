// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Import-DAG layering, spec/package isolation, and whole-process closure tests (`[TEST ONLY]`).

use super::*;
use std::collections::BTreeSet;

#[test]
fn spec_may_only_import_spec() {
    let v = check(&[
        ("Arm64.lean", "def Base := Nat\n"),
        (
            "ProofLib/Lemmas.lean",
            "import Arm64\ntheorem t : True := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Arm64\nimport ProofLib.Lemmas\n",
        ),
        ("CaseStudies/Alpha.lean", "import CaseStudies.Alpha.Spec\n"),
    ]);
    assert!(
        has(&v, "CaseStudies/Alpha/Spec.lean", "may only import Spec modules"),
        "{v:#?}"
    );
    assert!(
        !has(&v, "CaseStudies/Alpha.lean", "may only import Spec"),
        "{v:#?}"
    );
}


#[test]
fn unvendored_external_libraries_and_iris_layering_enforced() {
    let v = check(&[
        ("Arm64.lean", "def Base := Nat\n"),
        (
            "Arm64/Trusted/Spec/SepLogic.lean",
            "import Qq\nimport Iris.BI\ndef X := 1\n",
        ),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Arm64\nimport Qq\nimport Iris.BI\n",
        ),
        (
            "CaseStudies/Alpha/Theorems.lean",
            "import CaseStudies.Alpha.Spec\nimport Qq\n",
        ),
        (
            "CaseStudies/Alpha.lean",
            "import CaseStudies.Alpha.Spec\n",
        ),
        (
            "ProofLib/SepLogic/Basic.lean",
            "import Arm64\nimport Qq\nimport Iris.BI\nimport Iris.ProofMode\nimport Batteries.Data.List.Basic\n",
        ),
        (
            "ProofLib/Testing/UnitTests.lean",
            "import Qq\nimport Iris.BI\n",
        ),
    ]);
    for path in [
        "Arm64/Trusted/Spec/SepLogic.lean",
        "CaseStudies/Alpha/Spec.lean",
        "CaseStudies/Alpha/Theorems.lean",
        "ProofLib/SepLogic/Basic.lean",
        "ProofLib/Testing/UnitTests.lean",
    ] {
        assert!(
            has(&v, path, "import of unknown library `Qq`"),
            "expected `{path}` to reject unknown external `Qq`, got {v:#?}"
        );
    }
    assert!(
        !has(
            &v,
            "ProofLib/SepLogic/Basic.lean",
            "unresolved import `Iris.BI`"
        ) && !has(
            &v,
            "ProofLib/SepLogic/Basic.lean",
            "unresolved import `Iris.ProofMode`"
        ),
        "expected upstream Lake `Iris.*` proof-library imports in ProofLib to resolve: {v:#?}"
    );
    assert!(
        has(
            &v,
            "ProofLib/SepLogic/Basic.lean",
            "unresolved import `Batteries.Data.List.Basic`"
        ),
        "expected unvendored `Batteries` direct import to fail resolution: {v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/Spec/SepLogic.lean", "layering:"),
        "expected `Arm64` to reject `Iris.BI`: {v:#?}"
    );
    assert!(
        has(&v, "CaseStudies/Alpha/Spec.lean", "Spec module"),
        "expected `Spec` to reject `Iris.BI`: {v:#?}"
    );
    assert!(
        !v.iter().any(|x| x.path == "CaseStudies/Alpha.lean"),
        "{v:#?}"
    );
}


#[test]
fn trusted_specs_never_import_prooflib() {
    let v = check(&[
        ("Arm64.lean", "def Base := Nat\n"),
        ("Arm64/Trusted/Surface/Abi.lean", "import Arm64\ndef Spec := Nat\n"),
        (
            "Arm64/Trusted/Spec/Bad.lean",
            "import Arm64\nimport ProofLib.Abi.Spec\n",
        ),
        ("Arm64/Trusted/Spec/BadMathlib.lean", "import Mathlib.Tactic\n"),
        (
            "ProofLib/Abi/Spec.lean",
            "import Arm64.Trusted.Surface.Abi\ndef Y := 1\n",
        ),
        (
            "ProofLib/Abi.lean",
            "import Arm64.Trusted.Surface.Abi\ntheorem t : True := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Arm64\nimport Arm64.Trusted.Surface.Abi\nimport ProofLib.Abi.Spec\n",
        ),
        (
            "CaseStudies/Alpha.lean",
            "import CaseStudies.Alpha.Spec\nimport ProofLib.Abi\n",
        ),
        (
            "CaseStudies/Alpha/Theorems.lean",
            "import CaseStudies.Alpha.Spec\nimport CaseStudies.Alpha\nimport Arm64.Trusted.Surface.Abi\nimport ProofLib.Abi\n",
        ),
    ]);
    // Even a `ProofLib` module named `Spec` is untrusted `Proof`.
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Spec.lean",
            "may only import Spec modules, not `ProofLib.Abi.Spec`"
        ),
        "{v:#?}"
    );
    assert!(
        has(&v, "ProofLib/Abi/Spec.lean", "ProofLib module named `Spec`"),
        "{v:#?}"
    );
    assert!(has(&v, "Arm64/Trusted/Spec/Bad.lean", "layering"), "{v:#?}");
    assert!(
        has(&v, "Arm64/Trusted/Spec/Bad.lean", "may only import Spec modules"),
        "{v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/Spec/BadMathlib.lean", "import of unknown library `Mathlib.Tactic`"),
        "{v:#?}"
    );
    // Allowed edges: Spec -> Arm64 spec vocabulary, Proof -> ProofLib, ProofLib -> Arm64,
    // Theorems -> Arm64 + Spec + Proof + ProofLib.
    for (path, needle) in [
        ("CaseStudies/Alpha/Spec.lean", "`Arm64.Trusted.Surface.Abi`"),
        ("CaseStudies/Alpha.lean", "may only import"),
        ("CaseStudies/Alpha.lean", "layering"),
        ("ProofLib/Abi.lean", "layering"),
        ("Arm64/Trusted/Surface/Abi.lean", "layering"),
        ("CaseStudies/Alpha/Theorems.lean", "layering"),
        ("CaseStudies/Alpha/Theorems.lean", "may only import"),
    ] {
        assert!(!has(&v, path, needle), "{path}: {needle}: {v:#?}");
    }
}


#[test]
fn concurrent_api_spec_prooflib_import_allowlist_is_scoped() {
    let allowed_imp = policy::CONCURRENT_API_SPEC_PROOFLIB_IMPORTS[0];
    let allowed_path = format!("{}.lean", allowed_imp.replace('.', "/"));
    let mut sources: Vec<(&str, String)> = vec![
        (&allowed_path, "def wp := 0\n".to_string()),
        (
            "ProofLib/Arm64/Concurrent/Lib/Ipm.lean",
            "def ipm := 0\n".to_string(),
        ),
        (
            "CaseStudies/Alpha/Spec/Api.lean",
            format!("public import {allowed_imp}\ndef bad := 0\n"),
        ),
    ];
    for &spec_path in policy::CONCURRENT_API_SPEC_ALLOWLIST {
        sources.push((
            spec_path,
            format!(
                "public import {allowed_imp}\n\
                 import ProofLib.Arm64.Concurrent.Lib.Ipm\n\
                 def ok := 0\n"
            ),
        ));
    }
    let refs: Vec<(&str, &str)> = sources.iter().map(|(p, s)| (*p, s.as_str())).collect();
    let v = check(&refs);
    // Non-allowlisted Spec modules are still rejected even for allowlisted ProofLib vocabulary.
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Spec/Api.lean",
            &format!("may only import Spec modules, not `{allowed_imp}`"),
        ),
        "{v:#?}"
    );
    // Allowlisted concurrent-API Spec modules may import CONCURRENT_API_SPEC_PROOFLIB_IMPORTS,
    // but are still rejected on any non-allowlisted ProofLib module (such as Ipm tactics).
    for &spec_path in policy::CONCURRENT_API_SPEC_ALLOWLIST {
        assert!(
            !has(&v, spec_path, allowed_imp),
            "{spec_path} should allow `{allowed_imp}`: {v:#?}"
        );
        assert!(
            has(
                &v,
                spec_path,
                "may only import Spec modules, not `ProofLib.Arm64.Concurrent.Lib.Ipm`",
            ),
            "{spec_path} should reject non-allowlisted ProofLib import: {v:#?}"
        );
    }
}


#[test]
fn spec_top_naming_forbids_spec_cli() {
    let v = check(&[
        ("CaseStudies/Alpha/Spec/Cli.lean", "def X := 1\n"),
        ("VerifiedLibraries/Alpha/Spec/Cli.lean", "def Y := 1\n"),
        ("CaseStudies/Widget/Spec/Top.lean", "def Z := 1\n"),
        ("CaseStudies/Widget/Spec/Client.lean", "def C := 1\n"),
        ("CaseStudies/Widget/Proofs/Cli.lean", "def P := 1\n"),
    ]);
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Spec/Cli.lean",
            "non-uniform top-level Spec filename"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "VerifiedLibraries/Alpha/Spec/Cli.lean",
            "non-uniform top-level Spec filename"
        ),
        "{v:#?}"
    );
    for ok in [
        "CaseStudies/Widget/Spec/Top.lean",
        "CaseStudies/Widget/Spec/Client.lean",
        "CaseStudies/Widget/Proofs/Cli.lean",
    ] {
        assert!(!v.iter().any(|x| x.path == ok), "{ok}: {v:#?}");
    }
}


#[test]
fn layering() {
    let v = check(&[
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Mathlib.Data.Matrix.Basic\ndef X := 1\n",
        ),
        ("ProofLib/Bad.lean", "import CaseStudies.Alpha.Spec\n"),
        ("ProofLib/BadMathlib.lean", "import Mathlib.Tactic\n"),
        ("Arm64/Bad.lean", "import Arm64.Testing.UnitTests\n"),
        (
            "Arm64/BadMathlib.lean",
            "import Mathlib.Data.Matrix.Basic\n",
        ),
        ("Arm64/BadProofLib.lean", "import ProofLib\n"),
        ("ProofLib.lean", "import Arm64.Bad\n"),
        ("Arm64/Testing/UnitTests.lean", "import CaseStudies.Alpha.Spec\n"),
    ]);
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Spec.lean",
            "import of unknown library `Mathlib.Data.Matrix.Basic`"
        ),
        "{v:#?}"
    );
    assert!(has(&v, "ProofLib/Bad.lean", "layering"), "{v:#?}");
    assert!(
        has(&v, "ProofLib/BadMathlib.lean", "unknown library `Mathlib.Tactic`"),
        "{v:#?}"
    );
    assert!(has(&v, "Arm64/Bad.lean", "layering"), "{v:#?}");
    assert!(
        has(&v, "Arm64/BadMathlib.lean", "unknown library `Mathlib.Data.Matrix.Basic`"),
        "{v:#?}"
    );
    assert!(has(&v, "Arm64/BadProofLib.lean", "layering"), "{v:#?}");
    assert!(!has(&v, "ProofLib.lean", "layering"), "{v:#?}");
    assert!(
        has(&v, "Arm64/Testing/UnitTests.lean", "layering"),
        "{v:#?}"
    );
}


#[test]
fn arm64_testing_is_decoupled_from_examples_and_case_studies() {
    let v = check(&[
        ("Arm64.lean", "def Base := Nat\n"),
        ("ProofLib/Lemmas.lean", "import Arm64\n"),
        ("VerifiedLibraries/Alpha/Spec.lean", "import Arm64\n"),
        ("CaseStudies/Alpha/Spec.lean", "import Arm64\n"),
        (
            "Arm64/Testing/Good.lean",
            "import Arm64\nimport ProofLib.Lemmas\n-- VerifiedLibraries/ and CaseStudies/ in comments are fine\ndef p := \"Arm64/Testing/Regression/fixtures/echo_stdin.elf\"\n",
        ),
        (
            "Arm64/Testing/BadImport.lean",
            "import VerifiedLibraries.Alpha.Spec\nimport CaseStudies.Alpha.Spec\n",
        ),
        (
            "Arm64/Testing/BadPath.lean",
            "import Arm64\ndef elf := file_bytes% \"Examples/Fixtures/cp/cp.elf\"\ndef cfg := \"CaseStudies/Alpha/Implementation/translation.toml\"\n",
        ),
        (
            "Arm64/Testing/BadLibPath.lean",
            "import Arm64\ndef elf := file_bytes% \"../VerifiedLibraries/Alpha/fixture.elf\"\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/BadImportArm64Testing.lean",
            "import Arm64.Testing.Good\n",
        ),
    ]);
    assert!(
        !v.iter().any(|x| x.path == "Arm64/Testing/Good.lean"),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "Arm64/Testing/BadImport.lean",
            "layering: `Arm64.Testing.BadImport` (Arm64Testing) may not import `VerifiedLibraries.Alpha.Spec` (VerifiedLibraries)"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "Arm64/Testing/BadImport.lean",
            "layering: `Arm64.Testing.BadImport` (Arm64Testing) may not import `CaseStudies.Alpha.Spec` (Examples)"
        ),
        "{v:#?}"
    );
    assert!(
        v.iter().any(|x| x.path == "Arm64/Testing/BadPath.lean"
            && x.rule == ARM64_TESTING_DECOUPLING_RULE
            && x.text.contains("references `Examples/`")),
        "{v:#?}"
    );
    assert!(
        v.iter().any(|x| x.path == "Arm64/Testing/BadPath.lean"
            && x.rule == ARM64_TESTING_DECOUPLING_RULE
            && x.text.contains("references `Implementation/`")),
        "{v:#?}"
    );
    assert!(
        v.iter().any(|x| x.path == "Arm64/Testing/BadLibPath.lean"
            && x.rule == ARM64_TESTING_DECOUPLING_RULE
            && x.text.contains("references `VerifiedLibraries/`")),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Proofs/BadImportArm64Testing.lean",
            "layering: `CaseStudies.Alpha.Proofs.BadImportArm64Testing` (Examples) may not import `Arm64.Testing.Good` (Arm64Testing)"
        ),
        "{v:#?}"
    );
}


#[test]
fn colocated_testing_subtrees() {
    let v = check(&[
        ("Arm64.lean", "import Arm64.Trusted\n"),
        ("Arm64/Trusted.lean", "import Arm64.Trusted.ISA.Decode\n"),
        ("Arm64/Trusted/ISA/Decode.lean", "def decode := 1\n"),
        ("Arm64/Trusted/Bad.lean", "import Arm64.Testing.UnitTests\n"),
        (
            "Arm64/Trusted/Surface/Abi.lean",
            "import Arm64\ndef abi := 1\n",
        ),
        (
            "Arm64/Trusted/Spec/Bad.lean",
            "import ProofLib.Testing.SpecAudit\n",
        ),
        ("ProofLib/Bad.lean", "import ProofLib.Testing.SpecAudit\n"),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Arm64.Trusted.Surface.Abi\ndef g := 1\n",
        ),
        (
            "CaseStudies/Alpha.lean",
            "import CaseStudies.Alpha.Spec\nimport CaseStudies.Beta.Testing.SpecAudit\n",
        ),
        (
            "CaseStudies/Beta/Spec.lean",
            "import CaseStudies.Beta.Spec.Inflate\nimport CaseStudies.Beta.Testing.SpecAudit\n",
        ),
        (
            "CaseStudies/Beta/Spec/Inflate.lean",
            "import CaseStudies.Beta.Generated.BetaPlacedObj\nimport CaseStudies.Beta.Generated.BetaElfObj\ndef i := 1\n",
        ),
        (
            "CaseStudies/Beta/Spec/LegacyBad.lean",
            "import CaseStudies.Beta.Generated.BetaObj\n",
        ),
        (
            "CaseStudies/Beta/Proofs/Inflate.lean",
            "import CaseStudies.Beta.Spec\ntheorem t : True := trivial\n",
        ),
        (
            "CaseStudies/Beta.lean",
            "import CaseStudies.Beta.Spec\nimport CaseStudies.Beta.Proofs.Inflate\n",
        ),
        ("CaseStudies/Beta/Generated.lean", ""),
        (
            "Arm64/Testing/UnitTests.lean",
            "import Arm64.Trusted.ISA.Decode\nimport ProofLib.Bad\ntheorem u : True := trivial\n",
        ),
        (
            "ProofLib/Testing/SpecAudit.lean",
            "import Arm64.Trusted.Surface.Abi\nimport Arm64.Testing.UnitTests\ntheorem s : True := trivial\n\
             def k (ax : Name) : Bool := ax == ``Lean.ofReduceBool\n",
        ),
        (
            "CaseStudies/Beta/Testing/SpecAudit.lean",
            "import CaseStudies.Beta.Spec\nimport CaseStudies.Beta.Proofs.Inflate\n\
             theorem a (x : BitVec 8) : x = x := by bv_decide\n",
        ),
        ("CaseStudies/Beta/Testing/Spec.lean", "theorem z : True := trivial\n"),
        ("CaseStudies/Beta/Testing/Bad.lean", "import CaseStudies.Beta.Theorems\n"),
        ("CaseStudies/Beta/Theorems.lean", "import CaseStudies.Beta.Spec\nimport CaseStudies.Beta\n"),
    ]);
    for bad in [
        "Arm64/Trusted/Bad.lean",
        "Arm64/Trusted/Spec/Bad.lean",
        "ProofLib/Bad.lean",
        "CaseStudies/Alpha.lean",
        "CaseStudies/Beta/Spec.lean",
        "CaseStudies/Beta/Testing/Bad.lean",
    ] {
        assert!(has(&v, bad, "layering"), "{bad}: {v:#?}");
    }
    assert!(
        has(&v, "CaseStudies/Beta/Spec.lean", "may only import Spec modules"),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Beta/Spec/LegacyBad.lean",
            "may only import Spec modules"
        ),
        "{v:#?}"
    );
    for ok in [
        "Arm64/Testing/UnitTests.lean",
        "ProofLib/Testing/SpecAudit.lean",
        "CaseStudies/Beta/Testing/SpecAudit.lean",
        "CaseStudies/Beta/Testing/Spec.lean",
        "CaseStudies/Beta/Spec/Inflate.lean",
        "CaseStudies/Beta/Proofs/Inflate.lean",
        "CaseStudies/Beta.lean",
        "CaseStudies/Beta/Generated.lean",
        "CaseStudies/Beta/Theorems.lean",
    ] {
        assert!(!v.iter().any(|x| x.path == ok), "{ok}: {v:#?}");
    }
}


#[test]
fn unresolved_and_unknown_imports() {
    let v = check(&[(
        "CaseStudies/Alpha/Proofs/A.lean",
        "import Lean\nimport ProofLib.Missing\nimport UnknownPkg.Foo\nimport CaseStudies.Alpha.Generated.AlphaObj\n",
    )]);
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Proofs/A.lean",
            "unresolved import `ProofLib.Missing`"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Proofs/A.lean",
            "unknown library `UnknownPkg.Foo`"
        ),
        "{v:#?}"
    );
    assert!(
        !has(
            &v,
            "CaseStudies/Alpha/Proofs/A.lean",
            "unresolved import `CaseStudies.Alpha.Generated"
        ),
        "{v:#?}"
    );
}


#[test]
fn tour_only_imported_by_arm64_testing_umbrella() {
    let v = check(&[
        ("Arm64/Testing/Tours/SepLogicLawsTour.lean", "def x := 1\n"),
        (
            "Arm64/Testing.lean",
            "import Arm64.Testing.Tours.SepLogicLawsTour\n",
        ),
        (
            "Arm64/Testing/Proofs/SpecAdequacyKit.lean",
            "import Arm64.Testing.Tours.SepLogicLawsTour\n",
        ),
        (
            "CaseStudies/Alpha/Testing/DemoAdequacy.lean",
            "import Arm64.Testing.Tours.SepLogicLawsTour\n",
        ),
    ]);
    assert!(
        !v.iter().any(|x| x.path == "Arm64/Testing.lean"),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "Arm64/Testing/Proofs/SpecAdequacyKit.lean",
            "tour `Arm64.Testing.Tours.SepLogicLawsTour` may only be imported by `Arm64.Testing`"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Testing/DemoAdequacy.lean",
            "tour `Arm64.Testing.Tours.SepLogicLawsTour` may only be imported by `Arm64.Testing`"
        ),
        "{v:#?}"
    );
}


#[test]
fn fixture_modules() {
    assert_eq!(
        classify("ProofLib.Testing.AxiomAudit.Fixtures").map(|c| c.role),
        Some(Role::Fixture)
    );
    assert_eq!(
        classify("ProofLib.Testing.Fixtures").map(|c| c.role),
        Some(Role::Test)
    );
    assert_eq!(classify("Testing.A.Fixtures"), None);
    let v = check(&[
        (
            "ProofLib/Testing/AxiomAudit/Fixtures.lean",
            "axiom ax : False\ntheorem s : False := sorry\ntheorem n : True := by native_decide\n",
        ),
        (
            "ProofLib/Testing/AxiomAudit.lean",
            "import ProofLib.Testing.AxiomAudit.Fixtures\n",
        ),
        (
            "ProofLib/Testing/Other.lean",
            "import ProofLib.Testing.AxiomAudit.Fixtures\n",
        ),
        (
            "ProofLib/Testing/Other/Fixtures.lean",
            "unsafe def u : Nat := 0\n",
        ),
    ]);
    assert!(
        !v.iter()
            .any(|x| x.path == "ProofLib/Testing/AxiomAudit/Fixtures.lean"
                || x.path == "ProofLib/Testing/AxiomAudit.lean"),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "ProofLib/Testing/Other.lean",
            "may only be imported by `ProofLib.Testing.AxiomAudit`"
        ),
        "{v:#?}"
    );
    assert!(
        has(&v, "ProofLib/Testing/Other/Fixtures.lean", "unsafe"),
        "{v:#?}"
    );
}


fn isolation_paths(v: &[Violation]) -> BTreeSet<String> {
    v.iter()
        .filter(|x| x.rule.starts_with("package-isolation:"))
        .map(|x| format!("{}:{}", x.path, x.line))
        .collect()
}


#[test]
fn sibling_case_studies_forbidden_and_verified_libraries_layered() {
    let sources = [
        ("Arm64.lean", "def a := 1\n"),
        (
            "VerifiedLibraries/Gamma.lean",
            "import VerifiedLibraries.Gamma.Spec\ndef gu := 1\n",
        ),
        ("VerifiedLibraries/Gamma/Spec.lean", "import Arm64\ndef gs := 1\n"),
        (
            "VerifiedLibraries/Gamma/Proofs/Core.lean",
            "import Arm64\ntheorem gp : True := trivial\n",
        ),
        (
            "VerifiedLibraries/Common/Spec/Math.lean",
            "import Arm64\ndef cm := 1\n",
        ),
        ("CaseStudies/Beta.lean", "import CaseStudies.Beta.Spec\ndef bu := 1\n"),
        ("CaseStudies/Beta/Spec.lean", "import Arm64\ndef b := 1\n"),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import VerifiedLibraries.Gamma.Spec\nimport VerifiedLibraries.Common.Spec.Math\nimport CaseStudies.Beta.Spec\ndef aspec := b\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/Core.lean",
            "import CaseStudies.Alpha.Spec\nimport VerifiedLibraries.Gamma\nimport VerifiedLibraries.Gamma.Proofs.Core\nimport CaseStudies.Beta\ntheorem at1 : True := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Testing/Smoke.lean",
            "import VerifiedLibraries.Gamma\nimport CaseStudies.Beta.Spec\ndef t := b\n",
        ),
    ];

    // VerifiedLibraries (including VerifiedLibraries.Common.Spec.*) imports pass cleanly, while
    // all sibling `CaseStudies.Beta*` imports fail `package-isolation`.
    let v = Workspace::from_sources(sources).unwrap().check_imports();
    assert_eq!(
        isolation_paths(&v),
        BTreeSet::from([
            "CaseStudies/Alpha/Proofs/Core.lean:4".to_string(),
            "CaseStudies/Alpha/Spec.lean:3".to_string(),
            "CaseStudies/Alpha/Testing/Smoke.lean:2".to_string(),
        ]),
        "{v:#?}"
    );

    // Even a hypothetical `CaseStudies/Common/Spec/Math.lean` has zero sibling exception:
    // `CaseStudies` packages are strictly pairwise independent.
    let no_common_exception = Workspace::from_sources([
        ("Arm64.lean", "def a := 1\n"),
        ("CaseStudies/Common/Spec/Math.lean", "import Arm64\ndef cm := 1\n"),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import CaseStudies.Common.Spec.Math\ndef aspec := cm\n",
        ),
    ])
    .unwrap()
    .check_imports();
    assert_eq!(
        isolation_paths(&no_common_exception),
        BTreeSet::from(["CaseStudies/Alpha/Spec.lean:1".to_string()]),
        "{no_common_exception:#?}"
    );

    // VerifiedLibraries may never import CaseStudies, and CaseStudies Spec may never import
    // VerifiedLibraries Proof.
    let bad_layering = Workspace::from_sources([
        ("Arm64.lean", "def a := 1\n"),
        ("CaseStudies/Alpha/Spec.lean", "import VerifiedLibraries.Gamma\ndef s := 1\n"),
        (
            "VerifiedLibraries/Gamma.lean",
            "import VerifiedLibraries.Gamma.Spec\nimport CaseStudies.Alpha.Spec\ndef g := 1\n",
        ),
        ("VerifiedLibraries/Gamma/Spec.lean", "import Arm64\ndef gs := 1\n"),
    ])
    .unwrap()
    .check_imports();
    assert!(
        bad_layering
            .iter()
            .any(|x| x.path == "CaseStudies/Alpha/Spec.lean" && x.rule.contains("may only import Spec")),
        "{bad_layering:#?}"
    );
    assert!(
        bad_layering
            .iter()
            .any(|x| x.path == "VerifiedLibraries/Gamma.lean" && x.rule.starts_with("layering:")),
        "{bad_layering:#?}"
    );
}


#[test]
fn core_tcb_closure_rejects_lean_std_and_surface_macro_imports() {
    let v = check(&[
        ("Arm64/Trusted/ISA/Syntax.lean", "import Init.Data.BitVec\ndef x := 0\n"),
        (
            "Arm64/Trusted/ISA/Semantics.lean",
            "import Arm64.Trusted.ISA.Syntax\nimport Lean.Elab.Term\n",
        ),
        (
            "Arm64/Trusted/Object/Placed.lean",
            "import Std.Tactic.BVDecide\ndef y := 0\n",
        ),
        (
            "Arm64/Trusted/Process/Semantics.lean",
            "import Arm64.Trusted.Process\ndef p := 0\n",
        ),
        (
            "Arm64/Trusted/Spec/Hoare.lean",
            "import Arm64.Trusted.Surface.HexCode\ndef z := 0\n",
        ),
        (
            "Arm64/Trusted/Surface/HexCode.lean",
            "import Lean.Elab.Term\nimport Arm64.Trusted.ISA.Syntax\n",
        ),
    ]);
    assert!(!v.iter().any(|x| x.path == "Arm64/Trusted/ISA/Syntax.lean"), "{v:#?}");
    assert!(!v.iter().any(|x| x.path == "Arm64/Trusted/Surface/HexCode.lean"), "{v:#?}");
    assert!(
        has(&v, "Arm64/Trusted/ISA/Semantics.lean", "core-tcb-init-only"),
        "{v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/Object/Placed.lean", "core-tcb-init-only"),
        "{v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/Process/Semantics.lean", "core-tcb-init-only"),
        "{v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/Spec/Hoare.lean", "core-tcb-init-only"),
        "{v:#?}"
    );
}


#[test]
fn specs_codec_modules_and_layering() {
    use crate::policy::{Scope, TrustCategory, classify_path, is_case_study_path};
    assert_eq!(Lib::SpecsCore.as_str(), "SpecsCore");
    assert_eq!(Lib::Specs.as_str(), "Specs");
    assert!(Lib::Arm64 < Lib::Specs && Lib::Specs < Lib::ProofLib);
    for module in [
        "Specs.Codec.Codec",
        "Specs.Codec.Enc",
        "Specs.Codec.Wire",
        "Specs.Codec.CmdCli",
        "Specs.Codec.Adler32",
        "Specs.Codec.Inflate",
        "Specs.Codec.Zlib",
    ] {
        assert_eq!(
            classify(module),
            Some(ModuleClass {
                lib: Lib::SpecsCore,
                role: Role::Spec,
            }),
            "{module}"
        );
    }
    assert!(Lib::SpecsCore.may_import(Lib::AsmCore));
    assert!(Lib::SpecsCore.may_import(Lib::SpecsCore));
    assert!(!Lib::SpecsCore.may_import(Lib::Arm64));
    assert!(!Lib::SpecsCore.may_import(Lib::X86));
    assert!(!Lib::Arm64.may_import(Lib::SpecsCore));
    assert!(!Lib::X86.may_import(Lib::SpecsCore));
    assert!(Lib::Specs.may_import(Lib::SpecsCore));
    assert!(Lib::SpecsX86.may_import(Lib::SpecsCore));
    assert!(Lib::ProofLibX86.may_import(Lib::SpecsCore));
    for module in [
        "Specs.Codec",
        "Specs.Codec.Cli",
        "Specs.Dsl",
        "Specs.Dsl.SepLogic",
        "Specs.Dsl.Core",
        "Specs.Dsl.Ct",
        "Specs.Dsl.Linux",
        "Specs.Dsl.RustAbi",
        "Specs.Dsl.RustLayout",
        "Specs.Dsl.RustContainers",
        "Specs.Dsl.Types",
        "Specs.Dsl.Abi",
    ] {
        assert_eq!(
            classify(module),
            Some(ModuleClass {
                lib: Lib::Specs,
                role: Role::Spec,
            }),
            "{module}"
        );
    }
    for unknown in ["Specs", "Specs.Abi", "Specs.Abi.Aapcs"] {
        assert_eq!(classify(unknown), None, "{unknown}");
    }
    assert_eq!(
        classify_path("Specs/Codec.lean"),
        Some(TrustCategory::CaseStudiesTcb)
    );
    assert_eq!(
        classify_path("Specs/Codec/Cli.lean"),
        Some(TrustCategory::CaseStudiesTcb)
    );
    assert_eq!(
        classify_path("Specs/Dsl.lean"),
        Some(TrustCategory::CaseStudiesTcb)
    );
    assert_eq!(
        classify_path("Specs/Dsl/Core.lean"),
        Some(TrustCategory::CaseStudiesTcb)
    );
    assert_eq!(
        classify_path("Specs/Dsl/Linux.lean"),
        Some(TrustCategory::CaseStudiesTcb)
    );
    assert_eq!(classify_path("Specs/Codec/README.md"), Some(TrustCategory::Doc));
    assert_eq!(classify_path("Specs/Dsl/README.md"), Some(TrustCategory::Doc));
    assert_eq!(classify_path("Specs/Abi.lean"), None);
    assert_eq!(classify_path("Specs/stray.txt"), None);
    assert!(discovery::is_spec_path("Specs/Codec.lean"));
    assert!(discovery::is_spec_path("Specs/Codec/Cli.lean"));
    assert!(discovery::is_spec_path("Specs/Dsl.lean"));
    assert!(discovery::is_spec_path("Specs/Dsl/Core.lean"));
    assert!(discovery::is_spec_path("Specs/Dsl/Linux.lean"));
    assert!(is_case_study_path("Specs/Codec.lean"));
    assert!(is_case_study_path("Specs/Codec/Cli.lean"));
    assert!(is_case_study_path("Specs/Dsl.lean"));
    assert!(is_case_study_path("Specs/Dsl/Core.lean"));
    assert!(is_case_study_path("Specs/Dsl/Linux.lean"));
    assert!(Scope::Examples.applies(ModuleClass {
        lib: Lib::Specs,
        role: Role::Spec,
    }));
    assert!(!Lib::Arm64.may_import(Lib::Specs));
    assert!(Lib::Specs.may_import(Lib::Arm64));
    assert!(Lib::Specs.may_import(Lib::Specs));
    assert!(!Lib::Specs.may_import(Lib::ProofLib));
    for importer in [
        Lib::ProofLib,
        Lib::Equivalence,
        Lib::Arm64Testing,
        Lib::VerifiedLibraries,
        Lib::Examples,
        Lib::Testing,
        Lib::Theorems,
    ] {
        assert!(importer.may_import(Lib::Specs), "{importer:?}");
    }

    let v = check(&[
        ("AsmCore.lean", "def ac := 1\n"),
        ("Arm64.lean", "def a := 1\n"),
        (
            "Arm64/Trusted/BadSpecsImport.lean",
            "import Specs.Codec.Codec\ndef bad := 1\n",
        ),
        ("Specs/Codec/Codec.lean", "import AsmCore\ndef c := 1\n"),
        ("Specs/Codec/Cli.lean", "import Arm64\nimport Specs.Codec.Codec\ndef cli := 1\n"),
        ("Specs/Codec/BadArm64Import.lean", "import Arm64\ndef bad2 := 1\n"),
        (
            "Specs/Codec/BadTheorem.lean",
            "theorem not_allowed : True := trivial\n",
        ),
        ("ProofLib/Core.lean", "import Specs.Codec.Codec\ntheorem p : True := trivial\n"),
        ("CaseStudies/Alpha/Spec.lean", "import Specs.Codec.Codec\ndef s := 1\n"),
        (
            "CaseStudies/Alpha/Theorems.lean",
            "import Specs.Codec.Codec\nimport CaseStudies.Alpha.Spec\ntheorem t : True := trivial\n",
        ),
    ]);
    for ok in [
        "Specs/Codec/Codec.lean",
        "Specs/Codec/Cli.lean",
        "ProofLib/Core.lean",
        "CaseStudies/Alpha/Spec.lean",
        "CaseStudies/Alpha/Theorems.lean",
    ] {
        assert!(!v.iter().any(|x| x.path == ok), "{ok}: {v:#?}");
    }
    assert!(has(&v, "Arm64/Trusted/BadSpecsImport.lean", "layering"));
    assert!(has(&v, "Specs/Codec/BadArm64Import.lean", "layering"));
    assert!(has(&v, "Specs/Codec/BadTheorem.lean", "theorem"));
}


#[test]
fn specs_x86_modules_and_layering() {
    use crate::policy::{Scope, TrustCategory, classify_path, is_case_study_path};
    assert_eq!(Lib::SpecsX86.as_str(), "SpecsX86");
    assert!(Lib::X86 < Lib::SpecsX86 && Lib::SpecsX86 < Lib::ProofLib);
    for module in [
        "SpecsX86",
        "SpecsX86.SepLogic",
        "SpecsX86.Core",
        "SpecsX86.Linux",
        "SpecsX86.Ct",
    ] {
        assert_eq!(
            classify(module),
            Some(ModuleClass {
                lib: Lib::SpecsX86,
                role: Role::Spec,
            }),
            "{module}"
        );
    }
    for path in [
        "SpecsX86.lean",
        "SpecsX86/SepLogic.lean",
        "SpecsX86/Core.lean",
        "SpecsX86/Linux.lean",
        "SpecsX86/Ct.lean",
    ] {
        assert_eq!(classify_path(path), Some(TrustCategory::CaseStudiesTcb), "{path}");
        assert!(discovery::is_spec_path(path), "{path}");
        assert!(is_case_study_path(path), "{path}");
    }
    assert_eq!(classify_path("SpecsX86/README.md"), Some(TrustCategory::Doc));
    assert_eq!(classify_path("SpecsX86/stray.txt"), None);
    assert!(Scope::Examples.applies(ModuleClass {
        lib: Lib::SpecsX86,
        role: Role::Spec,
    }));

    assert!(Lib::SpecsX86.may_import(Lib::AsmCore));
    assert!(Lib::SpecsX86.may_import(Lib::X86));
    assert!(Lib::SpecsX86.may_import(Lib::SpecsX86));
    assert!(!Lib::SpecsX86.may_import(Lib::Arm64));
    assert!(!Lib::SpecsX86.may_import(Lib::Specs));
    assert!(!Lib::SpecsX86.may_import(Lib::ProofLib));
    assert!(!Lib::SpecsX86.may_import(Lib::ProofLibX86));

    for forbidden_importer in [
        Lib::AsmCore,
        Lib::Arm64,
        Lib::X86,
        Lib::Specs,
        Lib::ProofLib,
        Lib::Equivalence,
        Lib::Arm64Testing,
    ] {
        assert!(
            !forbidden_importer.may_import(Lib::SpecsX86),
            "{forbidden_importer:?} must not import SpecsX86"
        );
    }
    for allowed_importer in [
        Lib::ProofLibX86,
        Lib::X86Testing,
        Lib::VerifiedLibraries,
        Lib::Examples,
        Lib::Testing,
        Lib::Theorems,
    ] {
        assert!(
            allowed_importer.may_import(Lib::SpecsX86),
            "{allowed_importer:?} must be allowed to import SpecsX86"
        );
    }
    assert!(!Lib::ProofLibX86.may_import(Lib::Arm64));
    assert!(!Lib::ProofLibX86.may_import(Lib::Specs));

    let v = check(&[
        ("X86/Trusted/ISA/State.lean", "def x := 1\n"),
        (
            "X86/Trusted/BadSpecsX86Import.lean",
            "import SpecsX86.Ct\ndef bad := 1\n",
        ),
        (
            "SpecsX86/SepLogic.lean",
            "import X86.Trusted.ISA.State\nscoped infix:60 \" ⊕ \" => Nat.add\n",
        ),
        (
            "SpecsX86/Ct.lean",
            "import SpecsX86.SepLogic\ndef ct := 1\n",
        ),
        (
            "SpecsX86/BadTheorem.lean",
            "theorem not_allowed : True := trivial\n",
        ),
        (
            "SpecsX86/BadNotation.lean",
            "scoped infix:60 \" ⊗ \" => Nat.mul\n",
        ),
        (
            "ProofLib/X86/CtBridge.lean",
            "import SpecsX86.Ct\ntheorem ok : True := trivial\n",
        ),
        (
            "X86/Testing/SpecsX86Test.lean",
            "import SpecsX86.Ct\ntheorem t : True := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import SpecsX86.Ct\ndef s := 1\n",
        ),
        (
            "CaseStudies/Alpha/Theorems.lean",
            "import SpecsX86.Ct\nimport CaseStudies.Alpha.Spec\ntheorem t : True := trivial\n",
        ),
    ]);
    for ok in [
        "SpecsX86/SepLogic.lean",
        "SpecsX86/Ct.lean",
        "ProofLib/X86/CtBridge.lean",
        "X86/Testing/SpecsX86Test.lean",
        "CaseStudies/Alpha/Spec.lean",
        "CaseStudies/Alpha/Theorems.lean",
    ] {
        assert!(!v.iter().any(|x| x.path == ok), "{ok}: {v:#?}");
    }
    assert!(has(&v, "X86/Trusted/BadSpecsX86Import.lean", "layering"));
    assert!(has(&v, "SpecsX86/BadTheorem.lean", "theorem"));
    assert!(has(&v, "SpecsX86/BadNotation.lean", "infix"));

    // `--no-case-studies` drops `SpecsX86/` (`is_case_study_path`), so engine-side `X86Testing`
    // importing `SpecsX86.*` must not report an unresolved import under `--no-case-studies`.
    let mut ws = Workspace::from_sources([(
        "X86/Testing/SpecsX86Test.lean",
        "import SpecsX86.Ct\ntheorem t : True := trivial\n",
    )])
    .unwrap();
    ws.no_case_studies = true;
    let filtered = ws.check_all();
    assert!(
        !has(&filtered, "X86/Testing/SpecsX86Test.lean", "unresolved import"),
        "{filtered:#?}"
    );
}


#[test]
fn equivalence_package_layering() {
    let v = check(&[
        ("Arm64.lean", "def a := 1\n"),
        ("ProofLib/Core.lean", "import Arm64\ntheorem p : True := trivial\n"),
        (
            "Equivalence/Spec/Basic.lean",
            "import Arm64\ndef equivSpec := 1\n",
        ),
        (
            "Equivalence/Spec/BadProofImport.lean",
            "import Equivalence.Proofs.Core\ndef bad := 1\n",
        ),
        (
            "Equivalence/Proofs/Core.lean",
            "import Equivalence.Spec.Basic\nimport ProofLib.Core\ntheorem e : True := trivial\n",
        ),
        (
            "Equivalence/Proofs/BadUp.lean",
            "import VerifiedLibraries.Gamma.Spec\nimport CaseStudies.Alpha.Spec\ntheorem e2 : True := trivial\n",
        ),
        ("VerifiedLibraries/Gamma/Spec.lean", "import Arm64\ndef gs := 1\n"),
        (
            "VerifiedLibraries/Gamma/Proofs/Core.lean",
            "import Equivalence.Spec.Basic\ntheorem gp : True := trivial\n",
        ),
        (
            "Arm64/Testing/EquivTest.lean",
            "import Equivalence.Spec.Basic\ntheorem at1 : True := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Equivalence.Spec.Basic\ndef aspec := 1\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/Core.lean",
            "import Equivalence.Proofs.Core\ntheorem ap : True := trivial\n",
        ),
    ]);
    // Case studies may import both halves of `Equivalence`; `Equivalence.Proofs` may import its
    // own spec and `ProofLib`.
    for ok in [
        "Equivalence/Spec/Basic.lean",
        "Equivalence/Proofs/Core.lean",
        "CaseStudies/Alpha/Spec.lean",
        "CaseStudies/Alpha/Proofs/Core.lean",
    ] {
        assert!(!v.iter().any(|x| x.path == ok), "{ok}: {v:#?}");
    }
    assert!(has(
        &v,
        "Equivalence/Spec/BadProofImport.lean",
        "may only import Spec modules"
    ));
    assert_eq!(
        v.iter()
            .filter(|x| x.path == "Equivalence/Proofs/BadUp.lean" && x.rule.contains("layering"))
            .count(),
        2,
        "{v:#?}"
    );
    assert!(has(&v, "VerifiedLibraries/Gamma/Proofs/Core.lean", "layering"));
    assert!(has(&v, "Arm64/Testing/EquivTest.lean", "layering"));
}


#[test]
fn no_case_studies_exempts_filtered_equivalence_imports_from_unresolved() {
    // `--no-case-studies` drops `Equivalence/` from the workspace (`is_case_study_path`), so an
    // engine-side `Testing` module importing `Equivalence.*` must not report the (filtered-out)
    // target as unresolved. Without the filter the missing module still fails closed.
    let sources = [(
        "ProofLib/Testing/WidgetEquiv.lean",
        "import Equivalence.Proofs.Basic\n",
    )];
    let path = "ProofLib/Testing/WidgetEquiv.lean";
    let needle = "unresolved import `Equivalence.Proofs.Basic`";

    let full = check(&sources);
    assert!(has(&full, path, needle), "{full:#?}");

    let mut ws = Workspace::from_sources(sources.iter().copied()).unwrap();
    ws.no_case_studies = true;
    let filtered = ws.check_all();
    assert!(!has(&filtered, path, needle), "{filtered:#?}");
    assert!(
        !filtered
            .iter()
            .any(|v| v.path == path && v.rule.contains("layering")),
        "{filtered:#?}"
    );

    // An unrelated missing engine import is still reported under `--no-case-studies`.
    let mut ws = Workspace::from_sources([(path, "import ProofLib.Missing\n")]).unwrap();
    ws.no_case_studies = true;
    let filtered = ws.check_all();
    assert!(
        has(&filtered, path, "unresolved import `ProofLib.Missing`"),
        "{filtered:#?}"
    );
}


/// Engine fixture for `whole-process-no-library-specs`: a `Process` barrel over the loader plus
/// the relocatable-object modules `Object.Labels -> Object.Placed`.
fn whole_process_engine(barrel_reexports_placed: bool) -> Vec<(&'static str, &'static str)> {
    vec![
        ("Arm64/Trusted/Process/Loader.lean", "def load := 0\n"),
        ("Arm64/Trusted/Object/Placed.lean", "def placed := 0\n"),
        (
            "Arm64/Trusted/Object/Labels.lean",
            "import Arm64.Trusted.Object.Placed\ndef lbls := 0\n",
        ),
        (
            "Arm64/Trusted/Process.lean",
            if barrel_reexports_placed {
                "import Arm64.Trusted.Process.Loader\nimport Arm64.Trusted.Object.Labels\n"
            } else {
                "import Arm64.Trusted.Process.Loader\n"
            },
        ),
        ("ProofLib/Hoare.lean", "import Arm64.Trusted.Object.Placed\n"),
    ]
}


fn whole_process_violations(sources: &[(&str, &str)]) -> Vec<Violation> {
    Workspace::from_sources(sources.iter().copied())
        .unwrap()
        .check_whole_process_no_library_specs()
}


#[test]
fn whole_process_no_library_specs_accepts_process_barrel() {
    let mut sources = whole_process_engine(false);
    sources.extend([
        ("CaseStudies/UbpfJit/Spec.lean", "import Arm64.Trusted.Process\n"),
        // `Theorems` imports `Proof` privately: that edge is not trusted and is not followed.
        (
            "CaseStudies/UbpfJit/Theorems.lean",
            "module\npublic import CaseStudies.UbpfJit.Spec\nimport ProofLib.Hoare\n",
        ),
        // Generated `*ElfObj` modules are followed through their emitted header.
        (
            "CaseStudies/Hashbrown/Spec.lean",
            "import CaseStudies.Hashbrown.Generated.HashbrownElfObj\n",
        ),
    ]);
    let v = whole_process_violations(&sources);
    assert!(v.is_empty(), "{v:#?}");
    let ws = Workspace::from_sources(sources.iter().copied()).unwrap();
    let ubpf_closure = ws.whole_process_trusted_closure("UbpfJit");
    assert!(
        ubpf_closure.contains_key("Arm64.Trusted.Process.Loader"),
        "{ubpf_closure:#?}"
    );
    assert!(
        !ubpf_closure.contains_key("ProofLib.Hoare"),
        "{ubpf_closure:#?}"
    );
    let closure = ws.whole_process_trusted_closure("Hashbrown");
    assert!(closure.contains_key("Arm64.Trusted.Process.Loader"), "{closure:#?}");
    assert!(!closure.contains_key("ProofLib.Hoare"), "{closure:#?}");
    assert_eq!(ws.engine_closure_lines(closure.keys()), (2, 2));
}


#[test]
fn whole_process_no_library_specs_blocks_dsl_and_list_sync() {
    assert_eq!(
        policy::LIBRARY_SPEC_MODULES,
        &[
            "Specs.Dsl",
            "Specs.Dsl.Abi",
            "Specs.Dsl.Core",
            "Specs.Dsl.Ct",
            "Specs.Dsl.Linux",
            "Specs.Dsl.RustAbi",
            "Specs.Dsl.RustContainers",
            "Specs.Dsl.RustDemangle",
            "Specs.Dsl.RustLayout",
            "Specs.Dsl.SepLogic",
            "Specs.Dsl.Types",
            "SpecsX86",
            "SpecsX86.Core",
            "SpecsX86.Ct",
            "SpecsX86.Linux",
            "SpecsX86.SepLogic",
        ]
    );
    assert_eq!(
        policy::generated_spec_imports("CaseStudies.Alpha.Generated.AlphaElfObj"),
        Some(&["Arm64.Trusted.Process"][..])
    );
    assert_eq!(
        policy::generated_spec_imports("CaseStudies.Alpha.Generated.AlphaPlacedWitness"),
        None
    );

    let ws = Workspace::from_sources([
        ("Arm64.lean", "def a := 1\n"),
        ("Specs/Dsl/SepLogic.lean", "import Arm64\ndef d := 1\n"),
        ("Specs/Dsl.lean", "import Specs.Dsl.SepLogic\n"),
        (
            "CaseStudies/Hashbrown/Spec/Top.lean",
            "import Specs.Dsl\ndef bad := 1\n",
        ),
        (
            "CaseStudies/Ryu/Spec/Top.lean",
            "import Specs.Dsl.SepLogic\ndef bad := 1\n",
        ),
        (
            "CaseStudies/Alpha/Spec/Top.lean",
            "import Specs.Dsl\ndef ok := 1\n",
        ),
    ])
    .unwrap();
    let v = ws.check_whole_process_no_library_specs();
    assert!(
        has(&v, "CaseStudies/Hashbrown/Spec/Top.lean", policy::WHOLE_PROCESS_NO_LIBRARY_SPECS_RULE),
        "expected whole-process violation for Hashbrown: {v:#?}"
    );
    assert!(
        has(&v, "CaseStudies/Ryu/Spec/Top.lean", policy::WHOLE_PROCESS_NO_LIBRARY_SPECS_RULE),
        "expected whole-process violation for Ryu: {v:#?}"
    );
    assert!(
        !v.iter().any(|x| x.path == "CaseStudies/Alpha/Spec/Top.lean"),
        "non-whole-process package should be allowed to import Specs.Dsl: {v:#?}"
    );
}

