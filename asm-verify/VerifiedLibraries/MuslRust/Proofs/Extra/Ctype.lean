/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Proofs.Extra.CtypeAtoms
public import VerifiedLibraries.MuslRust.Proofs.Pure.Ctype
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.ExtraIsspaceDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsspaceLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsdigitDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsdigitLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsalphaDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsalphaLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsalnumDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsalnumLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsxdigitDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsxdigitLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsblankDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraIsblankLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraTolowerDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraTolowerLDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraToupperDecomp
import VerifiedLibraries.MuslRust.Generated.ExtraToupperLDecomp

/-!
# ProofLib V5 `<ctype.h>` Proofs (`VerifiedLibraries.MuslRust.Proofs.Extra.Ctype`)

Canonical ProofLib V5 proofs for stock Rust 1.98.1 `self-contained/libc.a` `<ctype.h>` functions:
- 8 zero-relocation primary leaves (`isspace`, `isdigit`, `isalpha`, `isalnum`, `isxdigit`,
  `isblank`, `tolower`, `toupper`) proved via Tier 1 (`BufReaches` + `Mem2RegPlan.empty`).
- 8 one-instruction `__*_l` / `*_l` tail-call wrappers proved via Tier 0 (`MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.Generated.ExtraIsspaceDecomp VerifiedLibraries.MuslRust.Generated.ExtraIsspaceLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraIsdigitDecomp VerifiedLibraries.MuslRust.Generated.ExtraIsdigitLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraIsalphaDecomp VerifiedLibraries.MuslRust.Generated.ExtraIsalphaLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraIsalnumDecomp VerifiedLibraries.MuslRust.Generated.ExtraIsalnumLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraIsxdigitDecomp VerifiedLibraries.MuslRust.Generated.ExtraIsxdigitLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraIsblankDecomp VerifiedLibraries.MuslRust.Generated.ExtraIsblankLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraTolowerDecomp VerifiedLibraries.MuslRust.Generated.ExtraTolowerLDecomp
open VerifiedLibraries.MuslRust.Generated.ExtraToupperDecomp VerifiedLibraries.MuslRust.Generated.ExtraToupperLDecomp

/-! ## 1. Public Specifications -/

public section

@[expose] def isspaceSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsSpace32 (rb.x0.truncate 32))⌝ }
@[expose] def isdigitSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsDigit32 (rb.x0.truncate 32))⌝ }
@[expose] def isalphaSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsAlpha32 (rb.x0.truncate 32))⌝ }
@[expose] def isalnumSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsAlnum32 (rb.x0.truncate 32))⌝ }
@[expose] def isxdigitSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsXdigit32 (rb.x0.truncate 32))⌝ }
@[expose] def isblankSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsBlank32 (rb.x0.truncate 32))⌝ }
@[expose] def tolowerSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = (asciiToLower32 (rb.x0.truncate 32)).zeroExtend 64⌝ }
@[expose] def toupperSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = (asciiToUpper32 (rb.x0.truncate 32)).zeroExtend 64⌝ }
@[expose] def isspaceLSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsSpace32 (rb.x0.truncate 32))⌝ }
@[expose] def isdigitLSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsDigit32 (rb.x0.truncate 32))⌝ }
@[expose] def isalphaLSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsAlpha32 (rb.x0.truncate 32))⌝ }
@[expose] def isalnumLSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsAlnum32 (rb.x0.truncate 32))⌝ }
@[expose] def isxdigitLSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsXdigit32 (rb.x0.truncate 32))⌝ }
@[expose] def isblankLSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = boolToBV64 (asciiIsBlank32 (rb.x0.truncate 32))⌝ }
@[expose] def tolowerLSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = (asciiToLower32 (rb.x0.truncate 32)).zeroExtend 64⌝ }
@[expose] def toupperLSpec : AbiSpec := { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = (asciiToUpper32 (rb.x0.truncate 32)).zeroExtend 64⌝ }

#derive_abi_frames isspaceSpec
#derive_abi_frames isdigitSpec
#derive_abi_frames isalphaSpec
#derive_abi_frames isalnumSpec
#derive_abi_frames isxdigitSpec
#derive_abi_frames isblankSpec
#derive_abi_frames tolowerSpec
#derive_abi_frames toupperSpec
#derive_abi_frames isspaceLSpec
#derive_abi_frames isdigitLSpec
#derive_abi_frames isalphaLSpec
#derive_abi_frames isalnumLSpec
#derive_abi_frames isxdigitLSpec
#derive_abi_frames isblankLSpec
#derive_abi_frames tolowerLSpec
#derive_abi_frames toupperLSpec

end

/-! ## 2. Generic Tier-1 Primary & Tier-0 Tail-Call Wrapper Combinators -/

private theorem primary_codeAtom_ok_of_match {onExit : ProcessOutcome → Prop}
    {canon atom : CodeAtom} {pl : LinkPlacement} {fn : V4Fn}
    {retFn : BitVec 32 → BitVec 64} {spec : AbiSpec}
    (hCanonAlign : canon.align = 4) (hCanonRelocs : canon.relocs = [])
    (hMatch : matchesNoRelocAtom canon atom = true)
    (hStack : 0 ≤ spec.stackNeed)
    (hPre : ∀ rb : MachineRegs, spec.pre rb ⊢ emp)
    (hPost : ∀ rb rb' : MachineRegs, ⌜rb'.x0 = retFn (rb.x0.truncate 32)⌝ ⊢ spec.post rb rb')
    (hCanonLower : ∀ (pl' : LinkPlacement) (ctx : SepProp) [SepPersistent ctx],
      (ctx ⊢ CodeAtomLoaded canon pl') → (ctx ⊢ AtomVeneersLoaded canon pl') →
      Arm64AbiLowerSoundTermNoTpidr onExit (pl'.atomAddr canon.id) ctx
        (Arm64EnvCtx.empty (fun _ => 0#64)) (aapcs64CallConv 1 1 0 0 false) 0 .sysv fn)
    (hReach : ∀ symAddr ab (x0 : BitVec 64),
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab 0#64
        (fun out m' => (∃ nrs, out = .ret [.int .w64 (retFn (x0.truncate 32))] nrs) ∧ m' = [])
        fn.entry [.int .w64 x0] (initRegs Mem2RegPlan.empty) []) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) spec := by
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (Arm64EnvCtx.empty (fun _ => 0#64)) (aapcs64CallConv 1 1 0 0 false) 0 .sysv fn :=
    hCanonLower (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl)
      (codeAtomLoaded_of_matchesNoRelocAtom hCanonAlign hCanonRelocs hMatch)
      (Entails.trans (by sep_perm) (atomVeneersLoaded_of_noRelocs hCanonRelocs))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty fn) rfl hStack hLower (fun _ => emp)
    (fun xs rs => match xs, rs with | [x0], [r0] => ⌜r0 = retFn (x0.truncate 32)⌝ | _, _ => ⌜False⌝)
    (fun rb => hPre rb) (fun rb rb' => by dsimp only [aapcs64GprVals]; exact hPost rb rb')
    (fun xs ab hLen => ?_)
  match xs, hLen with
  | [x0], _ =>
    refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) (hReach _ ab x0)
      (by simp only [interpBufMem_arm64_nil]; sep_perm) ?_
    simp only [interpBufMem_arm64_nil, matchGprList]
    exact Entails.trans (by sep_perm) (pure_intro trivial)

private theorem wrapperL_codeAtom_ok_of_match {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {idMap : AtomId → AtomId} {canon atom : CodeAtom}
    {ccTable : CallConvTable Arm64Loc} {hints : Arm64AtomHints} {fn : V4Fn}
    {primarySym : String} {retFn : BitVec 32 → BitVec 64}
    {primarySpec wrapperSpec : AbiSpec}
    (hCc0 : ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false))
    (hCc1 : ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false))
    (hRelocs : ∀ r ∈ canon.relocs, r.offset = 0)
    (hCallees : hints.callees = [{ sym := 0, target := .sym primarySym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }])
    (hMatch : matchesCodeAtomTemplate idMap canon atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimaryStack : primarySpec.stackNeed ≤ 0) (hWrapperStack : 0 ≤ wrapperSpec.stackNeed)
    (hPrimaryPre : ∀ rb : MachineRegs, emp ⊢ primarySpec.pre rb)
    (hPrimaryPost : ∀ rb rb' : MachineRegs, primarySpec.post rb rb' ⊢ ⌜rb'.x0 = retFn (rb.x0.truncate 32)⌝)
    (hWrapperPre : ∀ rb : MachineRegs, wrapperSpec.pre rb ⊢ emp)
    (hWrapperPost : ∀ rb rb' : MachineRegs, ⌜rb'.x0 = retFn (rb.x0.truncate 32)⌝ ⊢ wrapperSpec.post rb rb')
    (hPrimary : AbiCallOk onExit (pl.symAddr primarySym) ctx primarySpec)
    (hCanonLower : ∀ (pl' : LinkPlacement) (envCtx : Arm64EnvCtx),
      (ctx ⊢ CodeAtomLoaded canon pl') → (ctx ⊢ AtomVeneersLoaded canon pl') →
      (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        desc ∈ hints.callees → ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl'.isUndefWeakTarget desc.target = false ∧
          ctx ⊢ FnSpecAt onExit (pl'.resolveTarget desc.target desc.addend) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (pl'.atomAddr canon.id) ctx envCtx
        (aapcs64CallConv 2 1 0 0 false) 0 .sysv fn)
    (hTail : ∀ (ext : Arm64EnvCtx) (x0 x1 : BitVec 64),
      ext.calls 0 1 (mkV4GprSpec 1 1 1 (fun _ => emp)
        (fun xs rs => match xs, rs with | [a0], [r0] => ⌜r0 = retFn (a0.truncate 32)⌝ | _, _ => ⌜False⌝)) →
      (ctx ∗ emp) ⊢ wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 1 { cc := 0, fn := fn, abPred := fun _ => True })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 [.int .w64 x0, .int .w64 x1]
        (fun rets => matchGprList 1 rets
          (fun rs => match rs with | [r0] => ⌜r0 = retFn (x0.truncate 32)⌝ | _ => ⌜False⌝))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx wrapperSpec := by
  let symAddrFn : SymId → BitVec 64 :=
    fun s => if s = 0 then pl.symAddr primarySym else pl.atomAddr atom.id
  let baseExt : Arm64EnvCtx := Arm64EnvCtx.empty symAddrFn ccTable
  let ext : Arm64EnvCtx :=
    ProofLib.Arm64.V5.Arm64EnvCtx.withCall baseExt 0 1 (mkV4GprSpec 1 1 1 (fun _ => emp)
      (fun xs rs => match xs, rs with | [a0], [r0] => ⌜r0 = retFn (a0.truncate 32)⌝ | _, _ => ⌜False⌝))
  have hExtSound : Arm64ExtSound onExit ctx ext (fun _ => 0) .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddrFn ccTable (fun _ => 0))
      hCc1 hPrimaryStack (fun rb => hPrimaryPre rb)
      (fun rb rb' => by dsimp only [aapcs64GprVals]; exact hPrimaryPost rb rb') hPrimary
  have hVen' : emp ⊢ AtomVeneersLoaded canon (remapAtomPlacement idMap pl) := by
    refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
    rw [hRelocs r hr, remapAtomPlacement_veneerAt hMatch 0]; exact hven
  let P : MidProg := MidProg.add MidProg.empty 1 { cc := 0, fn := fn, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext (fun _ => 0) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) hCc0 fun envCtx hSym _ _ hCalls => by
      refine arm64NoTpidr_to_with ?_
      change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx _ 0 .sysv fn
      rw [← remapAtomPlacement_atomAddr (pl := pl) hMatch]
      refine hCanonLower (remapAtomPlacement idMap pl) envCtx
        (Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch))
        (Entails.trans (by sep_perm) hVen')
        (fun desc calleeCc sig spec hMem hCc hSig hCall => ?_)
      rw [hCallees] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      refine ⟨rfl, ?_⟩
      have h := hCalls 0 1 calleeCc sig spec hCc hSig hCall
      simpa [ext, baseExt, symAddrFn, Arm64EnvCtx.empty, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, remapAtomPlacement] using h
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0)
    (nArgs := 2) (nRets := 1) (abiSpec := wrapperSpec)
    hLinked hCc0 hWrapperStack (fun _ => emp)
    (fun xs rs => match xs with
      | [x0, _] => match rs with | [r0] => ⌜r0 = retFn (x0.truncate 32)⌝ | _ => ⌜False⌝
      | _ => ⌜False⌝)
    (fun rb => hWrapperPre rb) (fun rb rb' => by dsimp only [aapcs64GprVals]; exact hWrapperPost rb rb')
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only [List.map]
        exact hTail ext x0 x1 (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self baseExt 0 1 _))

/-! ## 3. Primary Leaf Proofs (Tier 1 `BufReaches` + `Mem2RegPlan.empty`) -/

private theorem zeroExtend64_ite_lt (c : BitVec 32) (k : Nat) (hk : k < 2^32) :
    (if (BitVec.ofNat 32 k).ult c = true then 0#32 else 1#32).zeroExtend 64 =
      boolToBV64 (decide (c.toNat ≤ k)) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, boolToBV64]
  by_cases h : c.toNat ≤ k
  · have hlt : ¬(k < c.toNat) := by omega
    simp [h, hlt]
  · have hlt : k < c.toNat := by omega
    simp [h, hlt]

private theorem isspace_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x0 : BitVec 64) :
    BufReaches (promoteFn extraIsspace_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (boolToBV64 (asciiIsSpace32 (x0.truncate 32)))] nrs) ∧ m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
  generalize x0.truncate 32 = c
  by_cases h1 : c = 32#32
  · simp [asciiIsSpace32, boolToBV64, h1]
  · by_cases h2 : (c - 9#32).toNat ≤ 4
    · by_cases h3 : c - 9#32 = 4#32
      · simp [asciiIsSpace32, boolToBV64, h1, h3]
      · have hne : (c - 9#32).toNat ≠ 4 := fun h => h3 (BitVec.eq_of_toNat_eq h)
        have hgt : ¬(4 ≤ (c - 9#32).toNat) := by omega
        simp [-BitVec.toNat_sub, asciiIsSpace32, boolToBV64, BitVec.ule, h1, h2, hgt]
    · have hge : 4 ≤ (c - 9#32).toNat := by omega
      have hne : c - 9#32 ≠ 4#32 := by intro h; rw [h] at h2; simp at h2
      simp [-BitVec.toNat_sub, asciiIsSpace32, boolToBV64, BitVec.ule, h1, h2, hge, hne]

private theorem isdigit_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x0 : BitVec 64) :
    BufReaches (promoteFn extraIsdigit_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (boolToBV64 (asciiIsDigit32 (x0.truncate 32)))] nrs) ∧ m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
  exact zeroExtend64_ite_lt (x0.truncate 32 - 48#32) 9 (by omega)

private theorem isalpha_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x0 : BitVec 64) :
    BufReaches (promoteFn extraIsalpha_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (boolToBV64 (asciiIsAlpha32 (x0.truncate 32)))] nrs) ∧ m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
  exact zeroExtend64_ite_lt ((x0.truncate 32 ||| 32#32) - 97#32) 25 (by omega)

private theorem isalnum_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x0 : BitVec 64) :
    BufReaches (promoteFn extraIsalnum_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (boolToBV64 (asciiIsAlnum32 (x0.truncate 32)))] nrs) ∧ m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_steps; split
  · buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
    simp_all [boolToBV64, asciiIsAlnum32, asciiIsAlpha32, BitVec.ule]
  · buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
    rename_i h
    have hna : asciiIsAlpha32 (x0.truncate 32) = false := by simpa [asciiIsAlpha32, BitVec.ule] using h
    rw [asciiIsAlnum32, hna, Bool.false_or]
    exact zeroExtend64_ite_lt (x0.truncate 32 - 48#32) 9 (by omega)

private theorem isxdigit_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x0 : BitVec 64) :
    BufReaches (promoteFn extraIsxdigit_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (boolToBV64 (asciiIsXdigit32 (x0.truncate 32)))] nrs) ∧ m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_steps; split
  · buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
    simp_all [boolToBV64, asciiIsXdigit32, asciiIsDigit32, BitVec.ule]
  · buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
    rename_i h
    have hnd : asciiIsDigit32 (x0.truncate 32) = false := by simpa [asciiIsDigit32, BitVec.ule] using h
    rw [asciiIsXdigit32, hnd, Bool.false_or]
    exact zeroExtend64_ite_lt ((x0.truncate 32 ||| 32#32) - 97#32) 5 (by omega)

private theorem isblank_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x0 : BitVec 64) :
    BufReaches (promoteFn extraIsblank_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (boolToBV64 (asciiIsBlank32 (x0.truncate 32)))] nrs) ∧ m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
  by_cases h1 : x0.truncate 32 = 32#32 <;> by_cases h2 : x0.truncate 32 = 9#32 <;>
    simp [boolToBV64, asciiIsBlank32, h1, h2]

private theorem tolower_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x0 : BitVec 64) :
    BufReaches (promoteFn extraTolower_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 ((asciiToLower32 (x0.truncate 32)).zeroExtend 64)] nrs) ∧ m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
  simp only [asciiToLower32, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]

private theorem toupper_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (x0 : BitVec 64) :
    BufReaches (promoteFn extraToupper_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 ((asciiToUpper32 (x0.truncate 32)).zeroExtend 64)] nrs) ∧ m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter; buf_steps; refine ⟨⟨[], ?_⟩, rfl⟩; congr 3
  simp only [asciiToUpper32, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]

public section

theorem isspace_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom isspaceCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) isspaceSpec :=
  primary_codeAtom_ok_of_match (retFn := fun c => boolToBV64 (asciiIsSpace32 c)) rfl rfl hMatch
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun pl' ctx _ hC hV => extraIsspace_lowerSound onExit pl' ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hC hV) isspace_bufReaches
theorem isspace_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (isspaceAtomOf id) pl) isspaceSpec :=
  isspace_codeAtom_ok onExit (isspaceAtomOf id) pl (by simp [matchesNoRelocAtom, isspaceAtomOf, isspaceCanonAtom])
theorem isspace_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "isspace" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom isspaceCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "isspace") ctx isspaceSpec :=
  hsym ▸ (isspace_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode
theorem isspace_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "isspace" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (isspaceAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "isspace") ctx isspaceSpec :=
  hsym ▸ (isspace_atom_ok onExit pl id).mono_ctx hcode

theorem isdigit_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom isdigitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) isdigitSpec :=
  primary_codeAtom_ok_of_match (retFn := fun c => boolToBV64 (asciiIsDigit32 c)) rfl rfl hMatch
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun pl' ctx _ hC hV => extraIsdigit_lowerSound onExit pl' ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hC hV) isdigit_bufReaches
theorem isdigit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (isdigitAtomOf id) pl) isdigitSpec :=
  isdigit_codeAtom_ok onExit (isdigitAtomOf id) pl (by simp [matchesNoRelocAtom, isdigitAtomOf, isdigitCanonAtom])
theorem isdigit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "isdigit" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom isdigitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "isdigit") ctx isdigitSpec :=
  hsym ▸ (isdigit_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode
theorem isdigit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "isdigit" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (isdigitAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "isdigit") ctx isdigitSpec :=
  hsym ▸ (isdigit_atom_ok onExit pl id).mono_ctx hcode

theorem isalpha_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom isalphaCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) isalphaSpec :=
  primary_codeAtom_ok_of_match (retFn := fun c => boolToBV64 (asciiIsAlpha32 c)) rfl rfl hMatch
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun pl' ctx _ hC hV => extraIsalpha_lowerSound onExit pl' ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hC hV) isalpha_bufReaches
theorem isalpha_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (isalphaAtomOf id) pl) isalphaSpec :=
  isalpha_codeAtom_ok onExit (isalphaAtomOf id) pl (by simp [matchesNoRelocAtom, isalphaAtomOf, isalphaCanonAtom])
theorem isalpha_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "isalpha" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom isalphaCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "isalpha") ctx isalphaSpec :=
  hsym ▸ (isalpha_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode
theorem isalpha_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "isalpha" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (isalphaAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "isalpha") ctx isalphaSpec :=
  hsym ▸ (isalpha_atom_ok onExit pl id).mono_ctx hcode

theorem isalnum_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom isalnumCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) isalnumSpec :=
  primary_codeAtom_ok_of_match (retFn := fun c => boolToBV64 (asciiIsAlnum32 c)) rfl rfl hMatch
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun pl' ctx _ hC hV => extraIsalnum_lowerSound onExit pl' ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hC hV) isalnum_bufReaches
theorem isalnum_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (isalnumAtomOf id) pl) isalnumSpec :=
  isalnum_codeAtom_ok onExit (isalnumAtomOf id) pl (by simp [matchesNoRelocAtom, isalnumAtomOf, isalnumCanonAtom])
theorem isalnum_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "isalnum" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom isalnumCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "isalnum") ctx isalnumSpec :=
  hsym ▸ (isalnum_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode
theorem isalnum_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "isalnum" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (isalnumAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "isalnum") ctx isalnumSpec :=
  hsym ▸ (isalnum_atom_ok onExit pl id).mono_ctx hcode

theorem isxdigit_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom isxdigitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) isxdigitSpec :=
  primary_codeAtom_ok_of_match (retFn := fun c => boolToBV64 (asciiIsXdigit32 c)) rfl rfl hMatch
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun pl' ctx _ hC hV => extraIsxdigit_lowerSound onExit pl' ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hC hV) isxdigit_bufReaches
theorem isxdigit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (isxdigitAtomOf id) pl) isxdigitSpec :=
  isxdigit_codeAtom_ok onExit (isxdigitAtomOf id) pl (by simp [matchesNoRelocAtom, isxdigitAtomOf, isxdigitCanonAtom])
theorem isxdigit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "isxdigit" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom isxdigitCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "isxdigit") ctx isxdigitSpec :=
  hsym ▸ (isxdigit_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode
theorem isxdigit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "isxdigit" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (isxdigitAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "isxdigit") ctx isxdigitSpec :=
  hsym ▸ (isxdigit_atom_ok onExit pl id).mono_ctx hcode

theorem isblank_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom isblankCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) isblankSpec :=
  primary_codeAtom_ok_of_match (retFn := fun c => boolToBV64 (asciiIsBlank32 c)) rfl rfl hMatch
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun pl' ctx _ hC hV => extraIsblank_lowerSound onExit pl' ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hC hV) isblank_bufReaches
theorem isblank_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (isblankAtomOf id) pl) isblankSpec :=
  isblank_codeAtom_ok onExit (isblankAtomOf id) pl (by simp [matchesNoRelocAtom, isblankAtomOf, isblankCanonAtom])
theorem isblank_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "isblank" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom isblankCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "isblank") ctx isblankSpec :=
  hsym ▸ (isblank_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode
theorem isblank_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "isblank" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (isblankAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "isblank") ctx isblankSpec :=
  hsym ▸ (isblank_atom_ok onExit pl id).mono_ctx hcode

theorem tolower_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom tolowerCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) tolowerSpec :=
  primary_codeAtom_ok_of_match (retFn := fun c => (asciiToLower32 c).zeroExtend 64) rfl rfl hMatch
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun pl' ctx _ hC hV => extraTolower_lowerSound onExit pl' ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hC hV) tolower_bufReaches
theorem tolower_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (tolowerAtomOf id) pl) tolowerSpec :=
  tolower_codeAtom_ok onExit (tolowerAtomOf id) pl (by simp [matchesNoRelocAtom, tolowerAtomOf, tolowerCanonAtom])
theorem tolower_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "tolower" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom tolowerCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "tolower") ctx tolowerSpec :=
  hsym ▸ (tolower_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode
theorem tolower_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "tolower" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (tolowerAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "tolower") ctx tolowerSpec :=
  hsym ▸ (tolower_atom_ok onExit pl id).mono_ctx hcode

theorem toupper_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom toupperCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) toupperSpec :=
  primary_codeAtom_ok_of_match (retFn := fun c => (asciiToUpper32 c).zeroExtend 64) rfl rfl hMatch
    (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun pl' ctx _ hC hV => extraToupper_lowerSound onExit pl' ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hC hV) toupper_bufReaches
theorem toupper_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (toupperAtomOf id) pl) toupperSpec :=
  toupper_codeAtom_ok onExit (toupperAtomOf id) pl (by simp [matchesNoRelocAtom, toupperAtomOf, toupperCanonAtom])
theorem toupper_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "toupper" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom toupperCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "toupper") ctx toupperSpec :=
  hsym ▸ (toupper_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode
theorem toupper_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "toupper" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (toupperAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "toupper") ctx toupperSpec :=
  hsym ▸ (toupper_atom_ok onExit pl id).mono_ctx hcode

/-! ## 4. `__*_l` / `*_l` Tail-Call Wrapper Proofs (Tier 0 `MidProg`) -/

theorem isspace_l_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isspace") ctx isspaceSpec)
    (hMatch : matchesCodeAtomTemplate idMap isspaceLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx isspaceLSpec :=
  wrapperL_codeAtom_ok_of_match (ccTable := extraIsspaceL_ccTable) (hints := extraIsspaceL_hints) (fn := extraIsspaceL_l2)
    (primarySym := "isspace") (retFn := fun c => boolToBV64 (asciiIsSpace32 c)) (by decide) (by decide) (by decide) rfl
    hMatch hcode hven (Nat.le_refl 0) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hPrimary
    (fun pl' env hC hV hK => extraIsspaceL_lowerSound onExit pl' ctx env hC hV hK)
    (fun ext x0 x1 hCall => by prog_inline; intro ab _; prog_steps; refine wpProgTerm_tailCall_ext_gpr1 (xs := [x0]) rfl hCall rfl rfl (by sep_perm) fun r0 => ?_; simp only [matchGprList]; sep_perm)
theorem isspace_l_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isspace") ctx isspaceSpec)
    (hMatch : matchesCodeAtomTemplate idMap isspaceLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx isspaceLSpec := hsym ▸ isspace_l_codeAtom_ok hcode hven hPrimary hMatch

theorem isdigit_l_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isdigit") ctx isdigitSpec)
    (hMatch : matchesCodeAtomTemplate idMap isdigitLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx isdigitLSpec :=
  wrapperL_codeAtom_ok_of_match (ccTable := extraIsdigitL_ccTable) (hints := extraIsdigitL_hints) (fn := extraIsdigitL_l2)
    (primarySym := "isdigit") (retFn := fun c => boolToBV64 (asciiIsDigit32 c)) (by decide) (by decide) (by decide) rfl
    hMatch hcode hven (Nat.le_refl 0) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hPrimary
    (fun pl' env hC hV hK => extraIsdigitL_lowerSound onExit pl' ctx env hC hV hK)
    (fun ext x0 x1 hCall => by prog_inline; intro ab _; prog_steps; refine wpProgTerm_tailCall_ext_gpr1 (xs := [x0]) rfl hCall rfl rfl (by sep_perm) fun r0 => ?_; simp only [matchGprList]; sep_perm)
theorem isdigit_l_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isdigit") ctx isdigitSpec)
    (hMatch : matchesCodeAtomTemplate idMap isdigitLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx isdigitLSpec := hsym ▸ isdigit_l_codeAtom_ok hcode hven hPrimary hMatch

theorem isalpha_l_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isalpha") ctx isalphaSpec)
    (hMatch : matchesCodeAtomTemplate idMap isalphaLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx isalphaLSpec :=
  wrapperL_codeAtom_ok_of_match (ccTable := extraIsalphaL_ccTable) (hints := extraIsalphaL_hints) (fn := extraIsalphaL_l2)
    (primarySym := "isalpha") (retFn := fun c => boolToBV64 (asciiIsAlpha32 c)) (by decide) (by decide) (by decide) rfl
    hMatch hcode hven (Nat.le_refl 0) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hPrimary
    (fun pl' env hC hV hK => extraIsalphaL_lowerSound onExit pl' ctx env hC hV hK)
    (fun ext x0 x1 hCall => by prog_inline; intro ab _; prog_steps; refine wpProgTerm_tailCall_ext_gpr1 (xs := [x0]) rfl hCall rfl rfl (by sep_perm) fun r0 => ?_; simp only [matchGprList]; sep_perm)
theorem isalpha_l_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isalpha") ctx isalphaSpec)
    (hMatch : matchesCodeAtomTemplate idMap isalphaLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx isalphaLSpec := hsym ▸ isalpha_l_codeAtom_ok hcode hven hPrimary hMatch

theorem isalnum_l_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isalnum") ctx isalnumSpec)
    (hMatch : matchesCodeAtomTemplate idMap isalnumLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx isalnumLSpec :=
  wrapperL_codeAtom_ok_of_match (ccTable := extraIsalnumL_ccTable) (hints := extraIsalnumL_hints) (fn := extraIsalnumL_l2)
    (primarySym := "isalnum") (retFn := fun c => boolToBV64 (asciiIsAlnum32 c)) (by decide) (by decide) (by decide) rfl
    hMatch hcode hven (Nat.le_refl 0) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hPrimary
    (fun pl' env hC hV hK => extraIsalnumL_lowerSound onExit pl' ctx env hC hV hK)
    (fun ext x0 x1 hCall => by prog_inline; intro ab _; prog_steps; refine wpProgTerm_tailCall_ext_gpr1 (xs := [x0]) rfl hCall rfl rfl (by sep_perm) fun r0 => ?_; simp only [matchGprList]; sep_perm)
theorem isalnum_l_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isalnum") ctx isalnumSpec)
    (hMatch : matchesCodeAtomTemplate idMap isalnumLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx isalnumLSpec := hsym ▸ isalnum_l_codeAtom_ok hcode hven hPrimary hMatch

theorem isxdigit_l_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isxdigit") ctx isxdigitSpec)
    (hMatch : matchesCodeAtomTemplate idMap isxdigitLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx isxdigitLSpec :=
  wrapperL_codeAtom_ok_of_match (ccTable := extraIsxdigitL_ccTable) (hints := extraIsxdigitL_hints) (fn := extraIsxdigitL_l2)
    (primarySym := "isxdigit") (retFn := fun c => boolToBV64 (asciiIsXdigit32 c)) (by decide) (by decide) (by decide) rfl
    hMatch hcode hven (Nat.le_refl 0) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hPrimary
    (fun pl' env hC hV hK => extraIsxdigitL_lowerSound onExit pl' ctx env hC hV hK)
    (fun ext x0 x1 hCall => by prog_inline; intro ab _; prog_steps; refine wpProgTerm_tailCall_ext_gpr1 (xs := [x0]) rfl hCall rfl rfl (by sep_perm) fun r0 => ?_; simp only [matchGprList]; sep_perm)
theorem isxdigit_l_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isxdigit") ctx isxdigitSpec)
    (hMatch : matchesCodeAtomTemplate idMap isxdigitLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx isxdigitLSpec := hsym ▸ isxdigit_l_codeAtom_ok hcode hven hPrimary hMatch

theorem isblank_l_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isblank") ctx isblankSpec)
    (hMatch : matchesCodeAtomTemplate idMap isblankLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx isblankLSpec :=
  wrapperL_codeAtom_ok_of_match (ccTable := extraIsblankL_ccTable) (hints := extraIsblankL_hints) (fn := extraIsblankL_l2)
    (primarySym := "isblank") (retFn := fun c => boolToBV64 (asciiIsBlank32 c)) (by decide) (by decide) (by decide) rfl
    hMatch hcode hven (Nat.le_refl 0) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hPrimary
    (fun pl' env hC hV hK => extraIsblankL_lowerSound onExit pl' ctx env hC hV hK)
    (fun ext x0 x1 hCall => by prog_inline; intro ab _; prog_steps; refine wpProgTerm_tailCall_ext_gpr1 (xs := [x0]) rfl hCall rfl rfl (by sep_perm) fun r0 => ?_; simp only [matchGprList]; sep_perm)
theorem isblank_l_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "isblank") ctx isblankSpec)
    (hMatch : matchesCodeAtomTemplate idMap isblankLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx isblankLSpec := hsym ▸ isblank_l_codeAtom_ok hcode hven hPrimary hMatch

theorem tolower_l_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "tolower") ctx tolowerSpec)
    (hMatch : matchesCodeAtomTemplate idMap tolowerLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx tolowerLSpec :=
  wrapperL_codeAtom_ok_of_match (ccTable := extraTolowerL_ccTable) (hints := extraTolowerL_hints) (fn := extraTolowerL_l2)
    (primarySym := "tolower") (retFn := fun c => (asciiToLower32 c).zeroExtend 64) (by decide) (by decide) (by decide) rfl
    hMatch hcode hven (Nat.le_refl 0) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hPrimary
    (fun pl' env hC hV hK => extraTolowerL_lowerSound onExit pl' ctx env hC hV hK)
    (fun ext x0 x1 hCall => by prog_inline; intro ab _; prog_steps; refine wpProgTerm_tailCall_ext_gpr1 (xs := [x0]) rfl hCall rfl rfl (by sep_perm) fun r0 => ?_; simp only [matchGprList]; sep_perm)
theorem tolower_l_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "tolower") ctx tolowerSpec)
    (hMatch : matchesCodeAtomTemplate idMap tolowerLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx tolowerLSpec := hsym ▸ tolower_l_codeAtom_ok hcode hven hPrimary hMatch

theorem toupper_l_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "toupper") ctx toupperSpec)
    (hMatch : matchesCodeAtomTemplate idMap toupperLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx toupperLSpec :=
  wrapperL_codeAtom_ok_of_match (ccTable := extraToupperL_ccTable) (hints := extraToupperL_hints) (fn := extraToupperL_l2)
    (primarySym := "toupper") (retFn := fun c => (asciiToUpper32 c).zeroExtend 64) (by decide) (by decide) (by decide) rfl
    hMatch hcode hven (Nat.le_refl 0) (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hPrimary
    (fun pl' env hC hV hK => extraToupperL_lowerSound onExit pl' ctx env hC hV hK)
    (fun ext x0 x1 hCall => by prog_inline; intro ab _; prog_steps; refine wpProgTerm_tailCall_ext_gpr1 (xs := [x0]) rfl hCall rfl rfl (by sep_perm) fun r0 => ?_; simp only [matchGprList]; sep_perm)
theorem toupper_l_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {idMap : AtomId → AtomId} {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id 0 = none)
    (hPrimary : AbiCallOk onExit (pl.symAddr "toupper") ctx toupperSpec)
    (hMatch : matchesCodeAtomTemplate idMap toupperLCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx toupperLSpec := hsym ▸ toupper_l_codeAtom_ok hcode hven hPrimary hMatch

end

end VerifiedLibraries.MuslRust.Extra
