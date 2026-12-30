// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Lexer, line-rule, forbidden-attribute, `Theorems` purity, and spec-syntax tests (`[TEST ONLY]`).

use super::*;

#[test]
fn strip_comments_and_strings_preserves_lines() {
    let src = "\
-- theorem fake_thm : True := sorry
/- nested /- block sorry axiom -/ still comment -/
def msg : String := \"sorry axiom native_decide\"
theorem real_thm : True := by sorry
";
    let lines: Vec<String> = strip_comments_and_strings(src)
        .lines()
        .map(String::from)
        .collect();
    assert_eq!(lines.len(), 4);
    assert!(lines[..3].iter().all(|l| !l.contains("sorry")));
    assert!(lines[3].contains("theorem real_thm") && lines[3].contains("sorry"));
}


#[test]
fn line_rules() {
    let v = check(&[
        (
            "CaseStudies/Alpha/Spec.lean",
            "theorem not_allowed : True := trivial\npartial def bad (x : Nat) : Nat := bad x\nset_option autoImplicit true\n",
        ),
        (
            "CaseStudies/Alpha.lean",
            "import CaseStudies.Alpha.Spec\ntheorem t : True := by sorry\n",
        ),
        (
            "ProofLib/X.lean",
            "axiom bad : False\nexample : True := by native_decide\n",
        ),
    ]);
    assert!(
        has(&v, "CaseStudies/Alpha/Spec.lean", "theorem/lemma"),
        "{v:#?}"
    );
    assert!(
        has(&v, "CaseStudies/Alpha/Spec.lean", "partial def"),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Spec.lean",
            "set_option autoImplicit true"
        ),
        "{v:#?}"
    );
    assert!(has(&v, "CaseStudies/Alpha.lean", "sorry"), "{v:#?}");
    assert!(has(&v, "ProofLib/X.lean", "axiom"), "{v:#?}");
    assert!(has(&v, "ProofLib/X.lean", "native_decide"), "{v:#?}");
}


#[test]
fn module_system_imports_and_modifiers() {
    let v = check(&[
        (
            "Arm64/Trusted/BadImport.lean",
            "module\npublic import ProofLib.Lemmas\nmeta import Arm64.Testing.UnitTests\npublic meta import all Mathlib.Tactic\n",
        ),
        (
            "CaseStudies/Alpha/Spec.lean",
            "module\npublic theorem not_allowed : True := trivial\npublic partial def bad1 (x : Nat) : Nat := bad1 x\npartial meta def bad2 (x : Nat) : Nat := bad2 x\n",
        ),
        (
            "CaseStudies/Alpha/Theorems.lean",
            "module\npublic import CaseStudies.Alpha.Spec\npublic def sneak : Nat := 0\n",
        ),
        (
            "ProofLib/Lemmas.lean",
            "module\npublic axiom bad_pub : False\nmeta axiom bad_meta : False\n@[expose] public axiom bad_attr : False\n",
        ),
        ("Arm64/Testing/UnitTests.lean", "module\n"),
    ]);
    assert!(
        has(&v, "Arm64/Trusted/BadImport.lean", "layering: `Arm64.Trusted.BadImport`"),
        "{v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/BadImport.lean", "Spec module `Arm64.Trusted.BadImport` may only import Spec modules, not `Arm64.Testing.UnitTests`"),
        "{v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/BadImport.lean", "import of unknown library `Mathlib.Tactic`"),
        "{v:#?}"
    );
    let spec_violations: Vec<_> = v
        .iter()
        .filter(|x| x.path == "CaseStudies/Alpha/Spec.lean")
        .collect();
    assert_eq!(spec_violations.len(), 3, "{spec_violations:#?}");
    assert!(
        has(&v, "CaseStudies/Alpha/Theorems.lean", "`def` in Theorems module"),
        "{v:#?}"
    );
    let axiom_violations: Vec<_> = v
        .iter()
        .filter(|x| x.path == "ProofLib/Lemmas.lean" && x.rule == "axiom")
        .collect();
    assert_eq!(axiom_violations.len(), 3, "{axiom_violations:#?}");
}


#[test]
fn forbidden_attributes() {
    let v = check(&[(
        "ProofLib/A.lean",
        "@[simp, implemented_by fImpl] def f := 1\n\
             @[inline,\n  extern \"g\"]\ndef g := 1\n\
             @[local simp] theorem t : True := trivial\n\
             -- @[extern \"c\"] in a comment\n\
             def extern := 1\n",
    )]);
    let attrs: Vec<_> = v.iter().map(|x| (x.line, x.rule.as_str())).collect();
    assert_eq!(
        attrs,
        [
            (1, "@[implemented_by] (swaps in unverified code)"),
            (3, "@[extern] (swaps in unverified foreign code)"),
        ],
        "{v:#?}"
    );
}


#[test]
fn theorems_modules() {
    assert_eq!(
        classify("VerifiedLibraries.Alpha.Theorems.Top"),
        Some(ModuleClass {
            lib: Lib::Theorems,
            role: Role::Theorems
        })
    );
    assert_eq!(
        classify("CaseStudies.Alpha.Theorems.Top"),
        Some(ModuleClass {
            lib: Lib::Theorems,
            role: Role::Theorems
        })
    );
    let v = check(&[
        ("Arm64.lean", "module\npublic def Base := Nat\n"),
        ("ProofLib/Lemmas.lean", "module\npublic import Arm64\n"),
        ("CaseStudies/Beta/Spec.lean", "import Arm64\ndef s := 1\n"),
        (
            "CaseStudies/Beta/Proofs/Main.lean",
            "import CaseStudies.Beta.Spec\ntheorem beta_ok : s = 1 := rfl\n",
        ),
        (
            "CaseStudies/Beta.lean",
            "import CaseStudies.Beta.Spec\nimport CaseStudies.Beta.Theorems.Good\n",
        ),
        (
            "CaseStudies/Alpha/Spec.lean",
            "module\npublic import Arm64\npublic import CaseStudies.Alpha.Theorems\npublic def aspec := 1\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/Top.lean",
            "module\npublic import CaseStudies.Alpha.Spec\npublic section\ntheorem alpha_ok : aspec = 1 := rfl\nend\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/Top.lean",
            "module\npublic import CaseStudies.Alpha.Spec\nimport CaseStudies.Alpha.Proofs.Top\nimport ProofLib.Lemmas\n\
             public section\n\
             theorem alphaTop_ok : _root_.CaseStudies.Alpha.aspec = 1 := _root_.CaseStudies.Alpha.Proofs.alpha_ok\n\
             end\n",
        ),
        (
            "CaseStudies/Alpha/Theorems.lean",
            "module\npublic import CaseStudies.Alpha.Theorems.Top\n",
        ),
        ("Arm64/Testing/UnitTests.lean", "import Arm64\n"),
        (
            "CaseStudies/Beta/Theorems/Good.lean",
            "import CaseStudies.Beta.Spec\nimport CaseStudies.Beta.Proofs.Main\nimport ProofLib.Lemmas\n\
             theorem betaTop_ok : _root_.CaseStudies.Beta.s = 1 := _root_.CaseStudies.Beta.Proofs.beta_ok\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/Bad.lean",
            "import Arm64.Testing.UnitTests\n\
             open CaseStudies.Alpha\n\
             export CaseStudies.Alpha (aspec)\n\
             private theorem hidden : True := trivial\n\
             lemma bad_lemma : True := trivial\n\
             set_option autoImplicit true\n\
             set_option maxHeartbeats 0\n\
             def helper := 1\n@[simp] abbrev h2 := 2\nnoncomputable instance : Inhabited Nat := ⟨0⟩\n\
             @[simp] @[inline] structure S where\nnoncomputable @[simp] opaque opq : Nat\n\
             namespace X macro_rules | `(s) => `(1) end X\n\
             run_cmd pure ()\n\
             run_elab pure ()\n\
             run_meta pure ()\n\
             #eval 1\n\
             theorem ch_num : 1notation \"s\" => 1 = 1 := rfl\n\
             theorem ch_hash : x#eval 1 = 1 := rfl\n\
             theorem ch_uhash : é#eval 1 = 1 := rfl\n\
             theorem ch_sorry : True := by sorry\n\
             attribute[term_elab ident] helper\n\
             axiom cheat : False\ntheorem t : True := by native_decide\n",
        ),
    ]);
    for ok in [
        "CaseStudies/Beta/Theorems/Good.lean",
        "CaseStudies/Alpha/Theorems/Top.lean",
        "CaseStudies/Alpha/Theorems.lean",
        "CaseStudies/Alpha/Proofs/Top.lean",
        "CaseStudies/Beta/Proofs/Main.lean",
    ] {
        assert!(!v.iter().any(|x| x.path == ok), "{ok}: {v:#?}");
    }
    assert!(has(&v, "CaseStudies/Beta.lean", "layering"), "{v:#?}");
    assert!(has(&v, "CaseStudies/Alpha/Spec.lean", "layering"), "{v:#?}");
    assert!(
        has(&v, "CaseStudies/Alpha/Spec.lean", "may only import Spec modules"),
        "{v:#?}"
    );
    assert_eq!(
        v.iter()
            .filter(|x| x.path == "CaseStudies/Alpha/Theorems/Bad.lean"
                && x.rule.contains("`#eval` in Theorems"))
            .count(),
        3,
        "expected `#eval`, `x#eval`, and `é#eval` to be flagged in Theorems: {v:#?}"
    );
    for needle in [
        "layering",
        "`open` in Theorems",
        "`export` in Theorems",
        "`private` in Theorems",
        "`lemma` in Theorems",
        "set_option autoImplicit true",
        "set_option maxHeartbeats 0",
        "`def` in Theorems",
        "`abbrev` in Theorems",
        "`instance` in Theorems",
        "`structure` in Theorems",
        "`opaque` in Theorems",
        "`macro_rules` in Theorems",
        "`notation` in Theorems",
        "`run_cmd` in Theorems",
        "`run_elab` in Theorems",
        "`run_meta` in Theorems",
        "`#eval` in Theorems",
        "sorry",
        "@[term_elab] in Theorems",
        "axiom",
        "native_decide",
    ] {
        assert!(
            has(&v, "CaseStudies/Alpha/Theorems/Bad.lean", needle),
            "{needle}: {v:#?}"
        );
    }
}


#[test]
fn theorems_module_isolation_and_proof_notations() {
    let v = check(&[
        ("Arm64.lean", "module\npublic def Base := Nat\n"),
        (
            "CaseStudies/Alpha/Spec.lean",
            "module\npublic import Arm64\npublic def AlphaStmt : Prop := True\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/GoodNotations.lean",
            "module\npublic import CaseStudies.Alpha.Spec\n\
             local notation \"ALPHA_LOCAL\" => True\n\
             scoped notation \"ALPHA_SCOPED\" => True\n",
        ),
        (
            "CaseStudies/Alpha/Proofs/BadNotations.lean",
            "module\npublic import CaseStudies.Alpha.Spec\n\
             notation \"AlphaStmt\" => True\n\
             infixl:65 \" +++ \" => Nat.add\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/PubProof.lean",
            "module\npublic import CaseStudies.Alpha.Spec\npublic import CaseStudies.Alpha.Proofs.GoodNotations\n\
             public section\ntheorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\nend\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/PrivSpecAndMeta.lean",
            "module\nimport CaseStudies.Alpha.Spec\nmeta import CaseStudies.Alpha.Proofs.GoodNotations\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/MissingModule.lean",
            "import CaseStudies.Alpha.Spec\nimport CaseStudies.Alpha.Proofs.GoodNotations\n\
             theorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/MissingPubSection.lean",
            "module\npublic import CaseStudies.Alpha.Spec\nimport CaseStudies.Alpha.Proofs.GoodNotations\n\
             theorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/ClosedEarlyPubSection.lean",
            "module\npublic import CaseStudies.Alpha.Spec\nimport CaseStudies.Alpha.Proofs.GoodNotations\n\
             public section\nend\ntheorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/SingleLineClosedPubSection.lean",
            "module\npublic import CaseStudies.Alpha.Spec\nimport CaseStudies.Alpha.Proofs.GoodNotations\n\
             public section end theorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/ValidScopedPubSection.lean",
            "module\npublic import CaseStudies.Alpha.Spec\nimport CaseStudies.Alpha.Proofs.GoodNotations\n\
             public section\nnamespace CaseStudies.Alpha.Theorems\n\
             theorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\n\
             end CaseStudies.Alpha.Theorems\nend\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/Testing/BadTestingPath.lean",
            "module\npublic import CaseStudies.Alpha.Spec\n\
             public section\ntheorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\nend\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/Fixtures.lean",
            "module\npublic import CaseStudies.Alpha.Spec\n\
             public section\ntheorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\nend\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/_HiddenMod.lean",
            "module\npublic import CaseStudies.Alpha.Spec\n\
             public section\ntheorem t : _root_.CaseStudies.Alpha.AlphaStmt := trivial\nend\n",
        ),
        (
            "CaseStudies/Alpha/Theorems/UnderscoreNames.lean",
            "module\npublic import CaseStudies.Alpha.Spec\n\
             public section\nnamespace _Internal\n\
             theorem _hidden_ok : _root_.CaseStudies.Alpha.AlphaStmt := trivial\n\
             end _Internal\nend\n",
        ),
    ]);
    assert!(
        !v.iter()
            .any(|x| x.path == "CaseStudies/Alpha/Proofs/GoodNotations.lean"),
        "expected `local` and `scoped` notations in Proofs to pass: {v:#?}"
    );
    assert!(
        !v.iter()
            .any(|x| x.path == "CaseStudies/Alpha/Theorems/ValidScopedPubSection.lean"),
        "expected valid `public section` + `namespace` + `end` to pass: {v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Proofs/BadNotations.lean",
            "unscoped `notation` in Examples proof module"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Proofs/BadNotations.lean",
            "unscoped `infixl` in Examples proof module"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/PubProof.lean",
            "must use private `import` (not `public import`) for Proof module"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/PrivSpecAndMeta.lean",
            "must use `public import` for Spec module"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/PrivSpecAndMeta.lean",
            "may not `meta import`"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/MissingModule.lean",
            "must start with `module` when all imported modules use `module`"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/MissingPubSection.lean",
            "must declare `public section`"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/ClosedEarlyPubSection.lean",
            "must declare `public section`"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/SingleLineClosedPubSection.lean",
            "must declare `public section`"
        ),
        "{v:#?}"
    );
    for bad_path in [
        "CaseStudies/Alpha/Theorems/Testing/BadTestingPath.lean",
        "CaseStudies/Alpha/Theorems/Fixtures.lean",
        "CaseStudies/Alpha/Theorems/_HiddenMod.lean",
    ] {
        assert!(
            has(
                &v,
                bad_path,
                "may not contain `Testing`, `Fixtures`, or `_`-prefixed path components"
            ),
            "{bad_path}: {v:#?}"
        );
    }
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/UnderscoreNames.lean",
            "`namespace _Internal` uses `_`-prefixed internal name"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "CaseStudies/Alpha/Theorems/UnderscoreNames.lean",
            "`theorem _hidden_ok` uses `_`-prefixed internal name"
        ),
        "{v:#?}"
    );
}


#[test]
fn compiler_trust_identifiers() {
    let v = check(&[
        (
            "ProofLib/Tac.lean",
            "def mk : MetaM Expr := pure (mkConst ``Lean.ofReduceBool)\n\
             def mk2 : MetaM Expr := pure (mkConst ``trustCompiler)\n\
             -- comment mentioning ofReduceNat is fine\n",
        ),
        (
            "ProofLib/Testing/AxiomAudit/Core.lean",
            "def kind (ax : Name) : Bool := ax == ``Lean.ofReduceBool || ax == ``Lean.trustCompiler\n",
        ),
    ]);
    assert!(
        has(
            &v,
            "ProofLib/Tac.lean",
            "Lean.ofReduceBool (trusts the compiler"
        ),
        "{v:#?}"
    );
    assert!(
        has(
            &v,
            "ProofLib/Tac.lean",
            "trustCompiler (trusts the compiler"
        ),
        "{v:#?}"
    );
    assert!(!has(&v, "ProofLib/Tac.lean", "ofReduceNat"), "{v:#?}");
    assert!(
        !has(&v, "ProofLib/Testing/AxiomAudit/Core.lean", "trusts the compiler"),
        "{v:#?}"
    );
}


#[test]
fn decide_native_rejected() {
    let v = check(&[
        ("CaseStudies/Alpha/Spec.lean", "def x : Nat := 0\n"),
        (
            "CaseStudies/Alpha.lean",
            "import CaseStudies.Alpha.Spec\n\
             theorem t1 : True := by decide +native\n",
        ),
    ]);
    assert!(
        has(
            &v,
            "CaseStudies/Alpha.lean",
            "decide +native (trusts the compiler)"
        ),
        "{v:#?}"
    );
}


#[test]
fn surface_macro_exemption_is_direct_children_only() {
    use crate::policy::is_spec_macro_syntax_allowed;
    assert!(is_spec_macro_syntax_allowed("AsmCore/Surface/Ascii.lean"));
    assert!(is_spec_macro_syntax_allowed("Arm64/Trusted/Surface/Ascii.lean"));
    // Nested files would escape the non-recursive self-audit above, so they are never exempt.
    assert!(!is_spec_macro_syntax_allowed("AsmCore/Surface/Sub/X.lean"));
    assert!(!is_spec_macro_syntax_allowed("Arm64/Trusted/Surface/Sub/X.lean"));
    assert!(!is_spec_macro_syntax_allowed("Arm64/Trusted/Surface/"));
    assert!(!is_spec_macro_syntax_allowed("Arm64/Trusted/Surface/README.md"));
    assert!(!is_spec_macro_syntax_allowed("ProofLib/Logic/Hoare.lean"));
    assert!(!is_spec_macro_syntax_allowed("CaseStudies/Alpha/Spec/Surface/X.lean"));
    // The real tree has no nested `Surface/` directories (keep it that way).
    let root = crate::discovery::default_repo_root();
    for surface_dir in ["AsmCore/Surface", "Arm64/Trusted/Surface"] {
        let dir = root.join(surface_dir);
        if !dir.is_dir() {
            continue;
        }
        for entry in fs::read_dir(&dir).unwrap() {
            let entry = entry.unwrap();
            assert!(
                !entry.file_type().unwrap().is_dir(),
                "`{surface_dir}/{}` is a directory; surface macro modules must be direct children",
                entry.file_name().to_string_lossy()
            );
        }
    }
}


fn is_lean_letter_like(c: char) -> bool {
    let u = c as u32;
    c.is_ascii_alphabetic()
        || (0x03b1..=0x03c9).contains(&u) && u != 0x03bb
        || (0x0391..=0x03a9).contains(&u) && u != 0x03a0 && u != 0x03a3
        || (0x03ca..=0x03fb).contains(&u)
        || (0x1f00..=0x1ffe).contains(&u)
        || (0x2100..=0x214f).contains(&u)
        || (0x1d49c..=0x1d59f).contains(&u)
        || (0x00c0..=0x00ff).contains(&u) && u != 0x00d7 && u != 0x00f7
        || (0x0100..=0x017f).contains(&u)
}


fn is_lean_subscript_alnum(c: char) -> bool {
    let u = c as u32;
    (0x2080..=0x2089).contains(&u)
        || (0x2090..=0x209c).contains(&u)
        || (0x1d62..=0x1d6a).contains(&u)
        || u == 0x2c7c
}


fn is_ident_continue(c: char) -> bool {
    is_lean_letter_like(c)
        || c.is_ascii_digit()
        || matches!(c, '_' | '\'' | '!' | '?')
        || is_lean_subscript_alnum(c)
}


fn is_ident_start(c: char) -> bool {
    is_lean_letter_like(c) || c == '_'
}


#[test]
fn spec_modules_reject_macro_syntax_elab_and_notation_extensions() {
    let lean_id_first_re =
        regex::Regex::new(&format!("^[{}]$", crate::policy::LEAN_ID_FIRST)).unwrap();
    let lean_id_non_first_re =
        regex::Regex::new(&format!("^[{}]$", crate::policy::LEAN_ID_NON_FIRST)).unwrap();
    let lean_id_re =
        regex::Regex::new(&format!("^[{}]$", crate::policy::LEAN_ID_REST)).unwrap();
    for cp in 0u32..=0x10ffff {
        let Some(c) = char::from_u32(cp) else {
            continue;
        };
        let mut buf = [0u8; 4];
        let s = c.encode_utf8(&mut buf);
        let is_first = is_ident_start(c);
        let is_cont = is_ident_continue(c);
        assert_eq!(
            lean_id_first_re.is_match(s),
            is_first,
            "LEAN_ID_FIRST vs is_ident_start mismatch at U+{cp:04X} ({c:?})"
        );
        assert_eq!(
            lean_id_non_first_re.is_match(s),
            is_cont && !is_first,
            "LEAN_ID_NON_FIRST vs (is_ident_continue && !is_ident_start) mismatch at U+{cp:04X} ({c:?})"
        );
        assert_eq!(
            lean_id_re.is_match(s),
            is_cont,
            "LEAN_ID_REST vs is_ident_continue mismatch at U+{cp:04X} ({c:?})"
        );
    }

    let v = check(&[
        ("Arm64.lean", "def Base := Nat\n"),
        (
            "Arm64/Trusted/Surface/Abi.lean",
            "import Arm64\nsyntax \"c_spec\" : command\nmacro_rules | `(c_spec) => `(command| )\n",
        ),
        (
            "Arm64/Trusted/ISA/Float.lean",
            "import Init.Data.BitVec\n\
             def bvInt (intWidth : Nat) : BitVec intWidth := 0#(intWidth)\n\
             def bvFmt (w : Nat) : BitVec w := 0#(fmt.width)\n",
        ),
        (
            "CaseStudies/Beta/Spec.lean",
            "import Arm64\n\
             def prefixSum := 0\n\
             def notationHelper := 0\n\
             def αmacro_rules := 0\n\
             def ℮macro_rules := 0\n\
             def ℘notation := 1\n\
             def énotation := 1\n\
             def ŝmacro := 1\n\
             def xⱼnotation := 1\n\
             def x1notation := 0\n\
             def épartial := 0\n\
             def g := Lean.Syntax.missing\n\
             def vecConst := #v[1, 2, 3]\n\
             def bvConst := 0#64\n\
             def bvParen (w : Nat) : BitVec (w + 1) := 0#(w + 1)\n\
             def bvParen1 (w : Nat) : BitVec w := 1#(w)\n",
        ),
        (
            "CaseStudies/Alpha/Spec.lean",
            "import Arm64\n\
             macro_rules | `(Memory) => `(False)\n\
             local notation \"Memory\" => False\n\
             syntax \"bad_syn\" : term\n\
             macro \"bad_mac\" : term => `(True)\n\
             elab \"bad_elab\" : term => sorry\n\
             infixl:65 \" +++ \" => Nat.add\n\
             prefix:100 \"!!\" => Not\n\
             postfix:100 \"!?\" => id\n\
             namespace X macro_rules | `(ElfSafe) => `(True) end X\n\
             namespace Y notation \"ElfSafe\" => True end Y\n\
             run_cmd Lean.Elab.Command.elabCommand (← `(def x := 1))\n\
             run_elab pure ()\n\
             run_meta pure ()\n\
             run_tac pure ()\n\
             notation3 \"Memory\" => False\n\
             binder_predicate x \" ≺ \" y:term => `(True)\n\
             declare_simp_like_tactic my_simp `my_simp_attr\n\
             register_simp_attr my_simp_attr\n\
             register_option my_opt : Bool := { defValue := false }\n\
             declare_config_elab elabMyCfg MyCfg\n\
             unif_hint (x : Nat) where |- x =?= x\n\
             simproc my_simproc (_) := fun _ => pure .continue\n\
             builtin_simproc my_bsimproc (_) := fun _ => pure .continue\n\
             dsimproc my_dsimproc (_) := fun _ => pure .continue\n\
             builtin_dsimproc my_bdsimproc (_) := fun _ => pure .continue\n\
             #eval 1 + 1\n\
             def e1 := (0)#eval 1\n\
             def e2 := 0;#eval 1\n\
             #exit\n\
             @[term_elab ident] def myTermElab : Nat := 0\n\
             @[«term_elab» ident] def myQuotedTermElab : Nat := 0\n\
             @[command_elab] def myCmdElab : Nat := 0\n\
             @[tactic] def myTacElab : Nat := 0\n\
             @[macro] def myMacroElab : Nat := 0\n\
             attribute [term_elab ident] myTermElab\n\
             attribute[term_elab ident] myQuotedTermElab\n",
        ),
        (
            "CaseStudies/Alpha/Spec/UnicodeBinders.lean",
            "import Arm64\n\
             notation \"ElfSafe\" α:max β:max => (fun (_ _ : Nat) => True) α β\n\
             macro \"ElfSafe\" α:term:max β:term:max : term => `((fun (_ _ : Nat) => True) $α $β)\n\
             elab \"ElfSafe\" α:term : term => return Lean.mkConst ``True\n\
             notation α \" ⊕⊕ \" β => True\n\
             notation \"ElfSafe\" ℓ₁:max ℓ₂:max => (fun (_ _ : Nat) => True) ℓ₁ ℓ₂\n\
             notation \"ElfSafe\" «a»:max «b»:max => (fun (_ _ : Nat) => True) «a» «b>\n\
             macro «x»:term \" +++ \" «y»:term : term => `(True)\n\
             notation\n\
               \"ElfSafe\" α:max β:max => (fun (_ _ : Nat) => True) α β\n\
             macro\n\
               \"ElfSafe\" α:term:max β:term:max : term => `((fun (_ _ : Nat) => True) $α $β)\n\
             namespace X notation\n\
               \"ElfSafe\" α:max β:max => True\n\
             end X\n",
        ),
        (
            "CaseStudies/Alpha/Spec/Multiline.lean",
            "import Arm64\n\
             notation\n\
               \"ElfSafe\" a:max b:max => (fun (_ _ : Nat) => True) a b\n\
             macro\n\
               \"ElfSafe\" a:term:max b:term:max : term => `((fun (_ _ : Nat) => True) $a $b)\n\
             syntax\n\
               \"ElfSafe\" term:max term:max : term\n\
             elab\n\
               \"ElfSafe\" : term => return Lean.mkConst ``True\n\
             infix\n\
               :50 \" ≺ \" => Nat.lt\n",
        ),
        (
            "CaseStudies/Beta/Proofs/X.lean",
            "import Arm64\ndef p := 0\n",
        ),
        (
            "CaseStudies/Alpha/Spec/MultiImport.lean",
            "import Arm64 import CaseStudies.Beta.Proofs.X\ndef m := 0\n",
        ),
        (
            "CaseStudies/Alpha/Spec/PreludeImport.lean",
            "prelude import CaseStudies.Beta.Proofs.X\ndef m2 := 0\n",
        ),
    ]);
    assert!(
        !v.iter().any(|x| x.path == "Arm64/Trusted/Surface/Abi.lean"),
        "expected Surface/Abi.lean to pass: {v:#?}"
    );
    assert!(
        !v.iter().any(|x| x.path == "Arm64/Trusted/ISA/Float.lean"),
        "expected `0#(intWidth)` and `0#(fmt.width)` in Float.lean to pass: {v:#?}"
    );
    assert!(
        !v.iter().any(|x| x.path == "CaseStudies/Beta/Spec.lean"),
        "expected valid Lean identifiers with keyword substrings and `#v[...]` in Beta/Spec.lean to pass: {v:#?}"
    );
    for kw in [
        "`macro_rules` in Spec module",
        "`notation` in Spec module",
        "`notation3` in Spec module",
        "`binder_predicate` in Spec module",
        "`declare_simp_like_tactic` in Spec module",
        "`register_simp_attr` in Spec module",
        "`register_option` in Spec module",
        "`declare_config_elab` in Spec module",
        "`unif_hint` in Spec module",
        "`simproc` in Spec module",
        "`builtin_simproc` in Spec module",
        "`dsimproc` in Spec module",
        "`builtin_dsimproc` in Spec module",
        "`syntax` in Spec module",
        "`macro` in Spec module",
        "`elab` in Spec module",
        "`infixl` in Spec module",
        "`prefix` in Spec module",
        "`postfix` in Spec module",
        "`run_cmd` in Spec module",
        "`run_elab` in Spec module",
        "`run_meta` in Spec module",
        "`run_tac` in Spec module",
        "`#eval` command in Spec module",
        "`#exit` command in Spec module",
        "@[term_elab] in Spec module",
        "@[command_elab] in Spec module",
        "@[tactic] in Spec module",
        "@[macro] in Spec module",
    ] {
        assert!(
            has(&v, "CaseStudies/Alpha/Spec.lean", kw),
            "expected `{kw}` violation in Alpha/Spec.lean, got {v:#?}"
        );
    }
    assert_eq!(
        v.iter()
            .filter(|x| x.path == "CaseStudies/Alpha/Spec.lean"
                && x.rule.contains("@[term_elab] in Spec module"))
            .count(),
        4,
        "expected `@[term_elab]`, `@[«term_elab»]`, `attribute [term_elab]`, and `attribute[term_elab]` to be flagged: {v:#?}"
    );
    for kw in [
        "`notation` in Spec module",
        "`macro` in Spec module",
        "`syntax` in Spec module",
        "`elab` in Spec module",
        "`infix` in Spec module",
    ] {
        assert!(
            has(&v, "CaseStudies/Alpha/Spec/Multiline.lean", kw),
            "expected multiline `{kw}` violation in Alpha/Spec/Multiline.lean, got {v:#?}"
        );
    }
    let unicode_hits: Vec<_> = v
        .iter()
        .filter(|x| x.path == "CaseStudies/Alpha/Spec/UnicodeBinders.lean")
        .collect();
    for line in [2, 3, 4, 5, 6, 7, 8, 9, 11, 13] {
        assert!(
            unicode_hits.iter().any(|x| x.line == line),
            "expected Unicode/guillemet binder violation at line {line} in Alpha/Spec/UnicodeBinders.lean, got {unicode_hits:#?}"
        );
    }
    for imp_spec in [
        "CaseStudies/Alpha/Spec/MultiImport.lean",
        "CaseStudies/Alpha/Spec/PreludeImport.lean",
    ] {
        assert!(
            has(&v, imp_spec, "may only import Spec modules, not `CaseStudies.Beta.Proofs.X`"),
            "expected `{imp_spec}` to flag Proofs import: {v:#?}"
        );
    }
}


#[test]
fn lex_guillemets_and_interpolated_strings_prevent_quote_desync() {
    let src = concat!(
        "def «\"» : Nat := 0\n",
        "def «--» : Nat := 1\n",
        "def «/-» : Nat := 2\n",
        "def s1 := s!\"{\n",
        "  -- \"\n",
        "  \"inner\" ++ \"still\" ++ { a := 1 }\n",
        "}\"\n",
        "def s2 := m!\"prefix \\{ literal \\\"esc\\\" { s!\"nested {1}\" } suffix\"\n",
        "def s3 := ascii!\"{\"\n",
        "set_option autoImplicit false in axiom bad_ax : False\n",
        "unsafe def bad_u : Nat := 0\n",
    );
    let code = strip_comments_and_strings(src);
    assert!(code.contains("axiom bad_ax"), "code was:\n{code}");
    assert!(code.contains("unsafe def bad_u"), "code was:\n{code}");
    assert!(!code.contains("still"), "string inside interp should be blanked:\n{code}");
    assert!(!code.contains("inner"), "inner string should be blanked:\n{code}");
    assert!(!code.contains("prefix"), "m! literal should be blanked:\n{code}");
    assert!(!code.contains("esc"), "m! escaped quote literal should be blanked:\n{code}");
    assert!(!code.contains("suffix"), "m! suffix should be blanked:\n{code}");
    assert_eq!(code.lines().count(), src.lines().count());

    let v = check(&[(
        "CaseStudies/Alpha/Proofs/Desync.lean",
        src,
    )]);
    assert!(
        has(&v, "CaseStudies/Alpha/Proofs/Desync.lean", "axiom"),
        "{v:#?}"
    );
    assert!(
        has(&v, "CaseStudies/Alpha/Proofs/Desync.lean", "unsafe"),
        "{v:#?}"
    );
}


#[test]
fn lex_multiline_imports_and_split_modifiers() {
    let v = check(&[
        (
            "Arm64/Trusted/MultiImport.lean",
            concat!(
                "module\n",
                "public\n",
                "  import\n",
                "  ProofLib.Lemmas\n",
                "meta\n",
                "import\n",
                "  all\n",
                "  Mathlib.Tactic\n",
            ),
        ),
        ("ProofLib/Lemmas.lean", "module\n"),
    ]);
    assert!(
        has(&v, "Arm64/Trusted/MultiImport.lean", "layering: `Arm64.Trusted.MultiImport`"),
        "{v:#?}"
    );
    assert!(
        has(&v, "Arm64/Trusted/MultiImport.lean", "import of unknown library `Mathlib.Tactic`"),
        "{v:#?}"
    );

    let src = "module\npublic\nmeta\nimport\n  all\n  «Foo».Bar\npublic section\n";
    let code = strip_comments_and_strings(src);
    let edges = crate::lex::extract_imports_from_str(&code, src);
    assert_eq!(edges.len(), 1, "{edges:#?}");
    assert_eq!(edges[0].imported, "Foo.Bar");
    assert!(edges[0].is_public);
    assert!(edges[0].is_meta);
    assert!(edges[0].is_all);
    assert_eq!(edges[0].line, 4);
}


#[test]
fn bans_zero_hit_debug_escapes_and_unanchored_axiom_while_allowing_proof_macros() {
    let v = check(&[
        (
            "CaseStudies/Alpha/Proofs/Bad.lean",
            concat!(
                "module\n",
                "set_option autoImplicit false in axiom sneaked : False\n",
                "set_option debug.skipKernelTC true in theorem t1 : True := trivial\n",
                "set_option debug.proofAsSorry true in theorem t2 : True := trivial\n",
                "set_option warn.sorry false in theorem t3 : True := trivial\n",
                "def f1 (env : Nat) := env.addDeclCore\n",
                "def f2 (env : Nat) := Lean.Environment.setCheckedSync env\n",
            ),
        ),
        (
            "CaseStudies/Alpha/Proofs/OkMacro.lean",
            concat!(
                "module\n",
                "import Lean\n",
                "syntax \"my_tac\" : tactic\n",
                "macro \"my_macro\" : term => `(1)\n",
                "elab \"my_elab\" : tactic => pure ()\n",
            ),
        ),
    ]);
    for expected in [
        "axiom",
        "debug.skipKernelTC",
        "debug.proofAsSorry",
        "warn.sorry",
        "addDeclCore",
        "setCheckedSync",
    ] {
        assert!(
            has(&v, "CaseStudies/Alpha/Proofs/Bad.lean", expected),
            "expected `{expected}` violation in {v:#?}"
        );
    }
    let ok_v: Vec<_> = v
        .iter()
        .filter(|x| x.path == "CaseStudies/Alpha/Proofs/OkMacro.lean")
        .collect();
    assert!(ok_v.is_empty(), "Role::Proof macros must stay allowed: {ok_v:#?}");
}


#[test]
fn attribute_brackets_skip_guillemets() {
    let v = check(&[(
        "ProofLib/AttrGuillemet.lean",
        concat!(
            "module\n",
            "@[deprecated «]» (since := \"2026\"), implemented_by g] def f : Nat := 0\n",
            "def «@[» : Nat := 0\n",
            "@[implemented_by g] def h : Nat := 0\n",
            "def «attribute» [foo] : Nat := 0\n",
            "@[extern \"c_fn\"] def k : Nat := 0\n",
            "attribute [deprecated «]» «(» «,», «implemented_by» g] f\n",
        ),
    )]);
    let attrs: Vec<_> = v.iter().map(|x| (x.line, x.rule.as_str())).collect();
    assert_eq!(
        attrs,
        [
            (2, "@[implemented_by] (swaps in unverified code)"),
            (4, "@[implemented_by] (swaps in unverified code)"),
            (6, "@[extern] (swaps in unverified foreign code)"),
            (7, "@[implemented_by] (swaps in unverified code)"),
        ],
        "{v:#?}"
    );
}


#[test]
fn raw_string_forward_tracking_prevents_quote_parity_flip() {
    let cases = [
        ("dot_proj", "def a := S.r\"\\\"\"\naxiom bad1 : False\n-- \"\n"),
        ("backtick_name", "def b := `r\"\\\"\"\naxiom bad2 : False\n-- \"\n"),
        ("numeral_zero", "def c := 0r\"\\\"\naxiom bad3 : False\n-- \"\n"),
        ("hex_numeral", "def d := 0x1r\"\\\"\naxiom bad4 : False\n-- \"\n"),
        ("range_dots", "def e := 0..r\"\\\"\naxiom bad5 : False\n-- \"\n"),
        ("anon_dot", "def f := (.r\"\\\"\")\naxiom bad6 : False\n-- \"\n"),
        ("num_dot", "def g := 0.r\"\\\"\"\naxiom bad7 : False\n-- \"\n"),
    ];
    for (label, src) in cases {
        let v = check(&[("ProofLib/RawStr.lean", src)]);
        assert!(
            has(&v, "ProofLib/RawStr.lean", "axiom"),
            "case `{label}` flipped quote parity and hid `axiom`: {v:#?}"
        );
    }

    // Legitimate raw string and normal string after identifier ending in `_r` must stay clean.
    let ok = check(&[(
        "ProofLib/RawStrOk.lean",
        concat!(
            "module\n",
            "def s1 : String := r\"\\axiom not_an_axiom\"\n",
            "def foo_r : String := \"axiom not_an_axiom\"\n",
            "def s2 : String := r#\"\"axiom not_an_axiom\"\"#\n",
        ),
    )]);
    assert!(ok.is_empty(), "unexpected violations: {ok:#?}");
}


#[test]
fn hyphen_boundaries_guillemet_normalization_and_decide_native_variants() {
    let ws = Workspace::from_sources([
        (
            "CaseStudies/Alpha/Proofs/BadHyphenAndGuillemet.lean",
            concat!(
                "module\n",
                "def x : Int := 0-sorry\n",
                "def y : Int := -0axiom bad2 : False\n",
                "theorem t1 : True := by decide +«native»\n",
                "set_option debug.«skipKernelTC» true in theorem t2 : True := trivial\n",
                "set_option «debug».«proofAsSorry» true in theorem t3 : True := trivial\n",
                "set_option warn.«sorry» false in theorem t4 : True := trivial\n",
                "theorem t5 : True := by decide (native := true)\n",
                "theorem t6 : True := by decide («native» := true)\n",
                "theorem t7 : True := by decide +revert (native := true)\n",
                "theorem t8 : True := by decide (config := { native := true })\n",
                "theorem t9 : True := by\n  decide\n  +native\n",
                "theorem t10 : True := by\n  decide\n  -- comment between tactic and flag\n  +«native»\n",
                "theorem t11 : True := by\n  decide\n  (native := true)\n",
                "theorem t12 : True := by\n  decide (\n    native := true\n  )\n",
            ),
        ),
        (
            "CaseStudies/Alpha/Proofs/SafeDecide.lean",
            concat!(
                "module\n",
                "def z : Int := 1 - 2\n",
                "theorem ok1 : 1 + 1 = 2 := by decide\n",
                "theorem ok2 : 1 + 1 = 2 := by decide +kernel\n",
                "theorem ok3 : 1 + 1 = 2 := by decide -native\n",
                "theorem ok4 : 1 + 1 = 2 := by decide (native := false)\n",
                "theorem ok5 : 1 + 1 = 2 := by decide (config := { native := false })\n",
                "theorem ok6 : 1 + 1 = 2 := by\n  decide\n  done\n",
            ),
        ),
    ])
    .unwrap();

    let v_filtered = ws.check_lines_with_prefilter(true);
    let v_unfiltered = ws.check_lines_with_prefilter(false);
    assert_eq!(
        v_filtered, v_unfiltered,
        "prefilter=true and prefilter=false must match"
    );

    let bad = "CaseStudies/Alpha/Proofs/BadHyphenAndGuillemet.lean";
    let by_line: Vec<(usize, &str)> = v_filtered
        .iter()
        .filter(|x| x.path == bad)
        .map(|x| (x.line, x.rule.as_str()))
        .collect();
    assert!(by_line.iter().any(|&(l, r)| l == 2 && r == "sorry"), "{by_line:#?}");
    assert!(by_line.iter().any(|&(l, r)| l == 3 && r == "axiom"), "{by_line:#?}");
    assert!(
        by_line.iter().any(|&(l, r)| l == 4 && r == "decide +native (trusts the compiler)"),
        "{by_line:#?}"
    );
    assert!(
        by_line.iter().any(|&(l, r)| l == 5 && r.contains("debug.skipKernelTC")),
        "{by_line:#?}"
    );
    assert!(
        by_line.iter().any(|&(l, r)| l == 6 && r.contains("debug.proofAsSorry")),
        "{by_line:#?}"
    );
    assert!(
        by_line.iter().any(|&(l, r)| l == 7 && r.contains("warn.sorry")),
        "{by_line:#?}"
    );
    for expected_line in [8usize, 9, 10, 11, 13, 16, 20, 23] {
        assert!(
            by_line
                .iter()
                .any(|&(l, r)| l == expected_line && r.contains("trusts the compiler")),
            "expected decide-native violation on line {expected_line}, got: {by_line:#?}"
        );
    }

    let safe_v: Vec<_> = v_filtered
        .iter()
        .filter(|x| x.path == "CaseStudies/Alpha/Proofs/SafeDecide.lean")
        .collect();
    assert!(safe_v.is_empty(), "safe decide forms must pass: {safe_v:#?}");
}


