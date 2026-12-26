/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base
public import CaseStudies.Hashbrown.Proofs.Pure.CliModel

import CaseStudies.Hashbrown.Generated.X86.HbCliLeafCerts
import ProofLib.X86.Program.Link
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Core.V5.MidProg.Tactics

/-!
# ProofLib V5 Proof of `hashbrown_cli::print_bool` (`CaseStudies.Hashbrown.Proofs.X86.CliPrintBool`)

Proves the 8-instruction `print_bool(b : bool)` CLI helper: tests `edi`, loads the compact
Rust `fmt::Arguments` pair `(templatePtr, (len << 1) | 1)` for `"true\n"` (`len = 5`, `0xb`) or
`"false\n"` (`len = 6`, `0xd`), and tail-calls `std::io::stdio::__print`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded ObjDataAtom)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbCliLeafCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

public section

/-- Read-only `"true\n"` literal atom referenced by `print_bool`. -/
abbrev cliTrueStrDataAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_2Atom

/-- Read-only `"false\n"` literal atom referenced by `print_bool`. -/
abbrev cliFalseStrDataAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_1Atom

/-- Generic V4 contract for `std::io::stdio::__print(templatePtr, templateTag)` taking the
    compact Rust literal-only `fmt::Arguments` pair `(ptr, (n << 1) | 1)` where `ptr` points to
    read-only bytes `bs` of length `n`. -/
@[expose] def rustPrintLitV4Spec (templatePtr : BitVec 64) (bs : List (BitVec 8))
    (P Q : X86.SepProp) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 tag, _, _, _, _] =>
      ⌜p = templatePtr ∧ tag = BitVec.ofNat 64 (2 * bs.length + 1)⌝ ∗ P
    | _ => ⌜False⌝
  post := fun _ rets => ⌜∃ v, rets = [v]⌝ ∗ Q

/-- V4 contract for `hashbrown_cli::print_bool(b)`. -/
@[expose] def cliPrintBoolV4Spec (b : Bool) (P Q : X86.SepProp) : V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 v, _, _, _, _, _] => ⌜v.truncate 32 = (if b then 1#32 else 0#32)⌝ ∗ P
    | _ => ⌜False⌝
  post := fun _ rets => ⌜∃ v, rets = [v]⌝ ∗ Q

/-- ABI `FnSpec` for `hashbrown_cli::print_bool`. -/
@[expose] def cliPrintBoolFnSpec (b : Bool) (P Q : X86.SepProp)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 2048
  tls := tls
  spec := cliPrintBoolV4Spec b P Q

/-- Whole-atom ProofLib V5 proof of `hashbrown_cli::print_bool`. -/
theorem cliPrintBool_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (b : Bool) (P Q : X86.SepProp) (printStackNeed : Nat) (hStack : printStackNeed ≤ 2048)
    (hCode : ctx ⊢ CodeAtomLoaded printBoolAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hTrueDef : pl.isUndefWeakTarget (.atom cliTrueStrDataAtom.id 0) = false)
    (hFalseDef : pl.isUndefWeakTarget (.atom cliFalseStrDataAtom.id 0) = false)
    (hPrintDef : pl.isUndefWeakTarget (.sym printSym false) = false)
    (hPrint : FnSpecAt runCfg (pl.symAddr printSym) ctx
      { cc := sysv6Cc
        stackNeed := printStackNeed
        tls := tls
        spec := rustPrintLitV4Spec
          (if b then pl.atomAddr cliTrueStrDataAtom.id else pl.atomAddr cliFalseStrDataAtom.id)
          (formatBoolOut b) P Q }) :
    FnSpecAt runCfg (pl.atomAddr printBoolAtom.id) ctx (cliPrintBoolFnSpec b P Q tls) := by
  let truePtr := pl.atomAddr cliTrueStrDataAtom.id
  let falsePtr := pl.atomAddr cliFalseStrDataAtom.id
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr printBoolAtom.id
        else if s = 1 then truePtr
        else if s = 2 then pl.symAddr printSym
        else falsePtr
      calls := fun s cId sp =>
        s = 2 ∧ cId = ccSysv6 ∧
        sp = rustPrintLitV4Spec (if b then truePtr else falsePtr) (formatBoolOut b) P Q
      callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun s => if s = 0 then 2048 else printStackNeed
      tls := tls }
  let Prog : MidProg := MidProg.empty.add 0 rNvCsbrTBXTtLVdp_13hashbrown_cli10print_boolCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased Prog env := by
    refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_sysv6Cc
      (fun envCtx hSym _ hCal => ?_)
    · rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [show env.callConvs = x86CallConvTable from rfl, lookup_sysv6Cc] at hLk; cases hLk
      exact hPrint
    · exact rNvCsbrTBXTtLVdp_13hashbrown_cli10print_boolLowerCert (calleeStack := env.stackOf)
        { codeLoaded := hCode, noExtern := hNoExt
          calleeAddrs := fun c hc => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli10print_boolCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> exact ⟨hPrintDef, by rw [hSym]; simp [env]; rfl⟩
          calleeSound := fun c _ cc' sp hLk hCall => by
            rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
          calleeStacks := fun c hc => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli10print_boolCert,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;>
              simpa [env, rNvCsbrTBXTtLVdp_13hashbrown_cli10print_boolCert] using hStack
          dataRefAddrs := fun d hd => by
            simp only [rNvCsbrTBXTtLVdp_13hashbrown_cli10print_boolCert,
              List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl
            · exact ⟨hTrueDef, by
                rw [hSym]
                simp only [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase,
                  cliTrueStrDataAtom, truePtr, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
                rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]; rfl⟩
            · exact ⟨hFalseDef, by
                rw [hSym]
                simp only [env, X86DataRefSite.effAddend, X86.ObjLink.LinkPlacement.targetBase,
                  cliFalseStrDataAtom, falsePtr, show (3 : Nat) ≠ 0 by decide,
                  show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
                rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]; rfl⟩ }
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [cliPrintBoolV4Spec]; split
  · rename_i v a1 a2 a3 a4 a5
    refine X86.pure_sepConj_elim_left fun hv => ?_
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    cases b
    · -- `b = false`: `v.truncate 32 = 0#32`, takes `je` to false branch (`falsePtr`, `0xd`)
      simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
      rw [show BitVec.truncate W.w32.bits v = 0#32 from hv]
      simp only [BitVec.and_self, beq_self_eq_true, ↓reduceIte]
      prog_steps
      refine wpProgTerm_tailCall_ext (A := x86V4Arch) (P := Prog) (ext := env.toV4) (sym := 2) (cc := ccSysv6)
        (spec := rustPrintLitV4Spec falsePtr (formatBoolOut false) P Q) (F := X86.emp)
        (by simp [Prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, rfl⟩ ?_ (fun _ => X86.sepConj_elim_left _ _)
      change _ ⊢ (_ ∗ X86.emp)
      rw [X86.sepConj_emp]
      dsimp only [rustPrintLitV4Spec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact X86.pure_sepConj_intro_left ⟨rfl, by decide⟩ X86.Entails.rfl
    · -- `b = true`: `v.truncate 32 = 1#32`, falls through to true branch (`truePtr`, `0xb`)
      simp only [↓reduceIte] at hv ⊢
      rw [show BitVec.truncate W.w32.bits v = 1#32 from hv]
      simp only [BitVec.and_self, show (1#32 == 0#32) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      refine wpProgTerm_tailCall_ext (A := x86V4Arch) (P := Prog) (ext := env.toV4) (sym := 2) (cc := ccSysv6)
        (spec := rustPrintLitV4Spec truePtr (formatBoolOut true) P Q) (F := X86.emp)
        (by simp [Prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
        ⟨rfl, rfl, rfl⟩ ?_ (fun _ => X86.sepConj_elim_left _ _)
      change _ ⊢ (_ ∗ X86.emp)
      rw [X86.sepConj_emp]
      dsimp only [rustPrintLitV4Spec, envGetList, envGet]
      simp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact X86.pure_sepConj_intro_left ⟨rfl, by decide⟩ X86.Entails.rfl
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
