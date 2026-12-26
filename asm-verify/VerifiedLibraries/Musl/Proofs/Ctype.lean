/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Ctype
public import VerifiedLibraries.Musl.Proofs.CtypeAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.TolowerV4
import VerifiedLibraries.Musl.Generated.ToupperV4
import VerifiedLibraries.Musl.Generated.IsalnumV4

/-!
# ProofLib V5 `<ctype.h>` Proofs (`VerifiedLibraries.Musl.Proofs.Ctype`)

Canonical zero-relocation ProofLib V5 (Tier 1 `BufReaches` + `Mem2RegPlan.empty`) proofs for stock
Zig 0.17.1 / musl `<ctype.h>` leaves (`stackNeed = 16`, `0` relocations) backed by out-of-source
generated `NoTpidr` V4/V5 certificates (`Generated/{TolowerV4,ToupperV4,IsalnumV4}`):
1. `tolower` (`10` insns): `tolowerSpec`, `tolower_{codeAtom,atom,codeAtom_sym,sym}_ok`
2. `toupper` (`10` insns): `toupperSpec`, `toupper_{codeAtom,atom,codeAtom_sym,sym}_ok`
3. `isalnum` (`12` insns): `isalnumSpec`, `isalnum_{codeAtom,atom,codeAtom_sym,sym}_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.TolowerV4
open VerifiedLibraries.Musl.Generated.ToupperV4
open VerifiedLibraries.Musl.Generated.IsalnumV4

/-! ## 1. Template-Matching Helpers & Bit-Twiddling Lemmas -/

private theorem matches_tolowerAtomOf (id : AtomId) :
    matchesNoRelocAtom tolowerCanonAtom (tolowerAtomOf id) = true := by
  simp [matchesNoRelocAtom, tolowerAtomOf, tolowerCanonAtom]

private theorem matches_toupperAtomOf (id : AtomId) :
    matchesNoRelocAtom toupperCanonAtom (toupperAtomOf id) = true := by
  simp [matchesNoRelocAtom, toupperAtomOf, toupperCanonAtom]

private theorem matches_isalnumAtomOf (id : AtomId) :
    matchesNoRelocAtom isalnumCanonAtom (isalnumAtomOf id) = true := by
  simp [matchesNoRelocAtom, isalnumAtomOf, isalnumCanonAtom]

private theorem trunc32_and_255 (x : BitVec 64) :
    x.truncate 32 &&& 255#32 = (x.truncate 8).zeroExtend 32 := by
  have hm : ∀ k : Fin 32, (255#32)[k.val] = decide (k.val < 8) := by decide
  ext i hi
  have h255 := hm ⟨i, hi⟩
  by_cases h8 : i < 8 <;> simp [BitVec.truncate, BitVec.zeroExtend, h8, h255]

private theorem trunc32_and_223 (x : BitVec 64) :
    x.truncate 32 &&& 223#32 = ((x.truncate 8) &&& 0xdf#8).zeroExtend 32 := by
  have hm : ∀ k : Fin 32, ¬ k.val < 8 → (223#32)[k.val] = false := by decide
  have hm8 : ∀ k : Fin 8, (223#32)[k.val] = (0xdf#8)[k.val] := by decide
  ext i hi
  by_cases h8 : i < 8
  · simp [BitVec.truncate, BitVec.zeroExtend, h8, hm8 ⟨i, h8⟩]
  · simp [BitVec.truncate, BitVec.zeroExtend, h8, hm ⟨i, hi⟩ h8]

/-! ## 2. `tolower` (`10` insns, `stackNeed = 16`, `0` relocs) -/

public section

/-- `tolower(c)` contract matching Zig 0.17.1 / musl POSIX C-locale byte folding
    (`'A'..'Z'` → `'a'..'z'`, other low bytes unchanged, zero-extended to `w0`/`x0`). -/
@[expose] def tolowerSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (asciiLower (rb.x0.truncate 8)).zeroExtend 64⌝

#derive_abi_frames tolowerSpec

end

private theorem tolower_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (x0 : BitVec 64) :
    BufReaches (promoteFn tolower_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((asciiLower (x0.truncate 8)).zeroExtend 64)] nrs) ∧
        m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter
  buf_pure
  refine ⟨⟨[], ?_⟩, rfl⟩
  congr 3
  simp only [BitVec.truncate_eq_setWidth]
  have h1 : BitVec.setWidth 32 x0 &&& 255#32 = BitVec.setWidth 32 (BitVec.setWidth 8 x0) := by
    simpa [BitVec.truncate, BitVec.zeroExtend] using trunc32_and_255 x0
  rw [h1]
  generalize BitVec.setWidth 8 x0 = b
  revert b; decide

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `tolower`. -/
theorem tolower_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom tolowerCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) tolowerSpec := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) tolower_ccTable
  have hLower := tolower_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 1) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun _ => emp)
    (fun xs rs => match xs, rs with
      | [x0], [r0] => ⌜r0 = (asciiLower (x0.truncate 8)).zeroExtend 64⌝
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0], _ =>
    refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp)
      (rets := [.int .w64 ((asciiLower (x0.truncate 8)).zeroExtend 64)])
      (tolower_bufReaches envCtx.symAddr ab x0)
      (by rw [interpBufMem_arm64_nil]; sep_perm)
      (by rw [interpBufMem_arm64_nil]; exact pure_intro rfl)

/-- `AtomId`-parametric ProofLib V5 proof for `tolower` over `tolowerAtomOf id`. -/
theorem tolower_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (tolowerAtomOf id) pl) tolowerSpec :=
  tolower_codeAtom_ok onExit (tolowerAtomOf id) pl (matches_tolowerAtomOf id)

/-- Symbol-address ProofLib V5 proof for `tolower` over any matching `CodeAtom`. -/
theorem tolower_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "tolower" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom tolowerCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "tolower") ctx tolowerSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (tolower_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `tolower` over `tolowerAtomOf id`. -/
theorem tolower_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "tolower" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (tolowerAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "tolower") ctx tolowerSpec :=
  tolower_codeAtom_sym_ok hsym hcode (matches_tolowerAtomOf id)

/-! ## 3. `toupper` (`10` insns, `stackNeed = 16`, `0` relocs) -/

/-- `toupper(c)` contract matching Zig 0.17.1 / musl POSIX C-locale byte folding
    (`'a'..'z'` → `'A'..'Z'`, other low bytes unchanged, zero-extended to `w0`/`x0`). -/
@[expose] def toupperSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (asciiUpper (rb.x0.truncate 8)).zeroExtend 64⌝

#derive_abi_frames toupperSpec

end

private theorem toupper_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (x0 : BitVec 64) :
    BufReaches (promoteFn toupper_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((asciiUpper (x0.truncate 8)).zeroExtend 64)] nrs) ∧
        m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter
  buf_pure
  refine ⟨⟨[], ?_⟩, rfl⟩
  congr 3
  simp only [BitVec.truncate_eq_setWidth]
  have h1 : BitVec.setWidth 32 x0 &&& 255#32 = BitVec.setWidth 32 (BitVec.setWidth 8 x0) := by
    simpa [BitVec.truncate, BitVec.zeroExtend] using trunc32_and_255 x0
  rw [h1]
  generalize BitVec.setWidth 8 x0 = b
  revert b; decide

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `toupper`. -/
theorem toupper_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom toupperCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) toupperSpec := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) toupper_ccTable
  have hLower := toupper_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 1) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun _ => emp)
    (fun xs rs => match xs, rs with
      | [x0], [r0] => ⌜r0 = (asciiUpper (x0.truncate 8)).zeroExtend 64⌝
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0], _ =>
    refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp)
      (rets := [.int .w64 ((asciiUpper (x0.truncate 8)).zeroExtend 64)])
      (toupper_bufReaches envCtx.symAddr ab x0)
      (by rw [interpBufMem_arm64_nil]; sep_perm)
      (by rw [interpBufMem_arm64_nil]; exact pure_intro rfl)

/-- `AtomId`-parametric ProofLib V5 proof for `toupper` over `toupperAtomOf id`. -/
theorem toupper_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (toupperAtomOf id) pl) toupperSpec :=
  toupper_codeAtom_ok onExit (toupperAtomOf id) pl (matches_toupperAtomOf id)

/-- Symbol-address ProofLib V5 proof for `toupper` over any matching `CodeAtom`. -/
theorem toupper_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "toupper" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom toupperCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "toupper") ctx toupperSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (toupper_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `toupper` over `toupperAtomOf id`. -/
theorem toupper_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "toupper" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (toupperAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "toupper") ctx toupperSpec :=
  toupper_codeAtom_sym_ok hsym hcode (matches_toupperAtomOf id)

/-! ## 4. `isalnum` (`12` insns, `stackNeed = 16`, `0` relocs) -/

/-- `isalnum(c)` contract matching Zig 0.17.1 / musl POSIX C-locale classification
    (returns `1` for ASCII digits/letters, `0` otherwise, based on low byte `c & 0xff`). -/
@[expose] def isalnumSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = if asciiIsAlnum (rb.x0.truncate 8) then 1#64 else 0#64⌝

#derive_abi_frames isalnumSpec

end

private theorem isalnum_bv_eq (b : BitVec 8) :
    BitVec.setWidth 64
      (if (if (10#32).ule (BitVec.setWidth 32 b - 48#32) = true then
            (26#32).ule (BitVec.setWidth 32 (b &&& 223#8) - 65#32)
          else false) = true then 0#32 else 1#32) =
      if asciiIsAlnum b = true then 1#64 else 0#64 := by
  revert b; decide

private theorem isalnum_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (x0 : BitVec 64) :
    BufReaches (promoteFn isalnum_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (if asciiIsAlnum (x0.truncate 8) then 1#64 else 0#64)] nrs) ∧
        m' = [])
      0 [.int .w64 x0] (initRegs Mem2RegPlan.empty) [] := by
  buf_enter
  buf_pure
  refine ⟨⟨[], ?_⟩, rfl⟩
  congr 3
  simp only [BitVec.truncate_eq_setWidth]
  have h1 : BitVec.setWidth 32 x0 &&& 255#32 = BitVec.setWidth 32 (BitVec.setWidth 8 x0) := by
    simpa [BitVec.truncate, BitVec.zeroExtend] using trunc32_and_255 x0
  have h2 : BitVec.setWidth 32 x0 &&& 223#32 =
      BitVec.setWidth 32 (BitVec.setWidth 8 x0 &&& 0xdf#8) := by
    simpa [BitVec.truncate, BitVec.zeroExtend] using trunc32_and_223 x0
  rw [h1, h2]
  exact isalnum_bv_eq (BitVec.setWidth 8 x0)

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `isalnum`. -/
theorem isalnum_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom isalnumCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) isalnumSpec := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) isalnum_ccTable
  have hLower := isalnum_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 1) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun _ => emp)
    (fun xs rs => match xs, rs with
      | [x0], [r0] => ⌜r0 = if asciiIsAlnum (x0.truncate 8) then 1#64 else 0#64⌝
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0], _ =>
    refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp)
      (rets := [.int .w64 (if asciiIsAlnum (x0.truncate 8) then 1#64 else 0#64)])
      (isalnum_bufReaches envCtx.symAddr ab x0)
      (by rw [interpBufMem_arm64_nil]; sep_perm)
      (by rw [interpBufMem_arm64_nil]; exact pure_intro rfl)

/-- `AtomId`-parametric ProofLib V5 proof for `isalnum` over `isalnumAtomOf id`. -/
theorem isalnum_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (isalnumAtomOf id) pl) isalnumSpec :=
  isalnum_codeAtom_ok onExit (isalnumAtomOf id) pl (matches_isalnumAtomOf id)

/-- Symbol-address ProofLib V5 proof for `isalnum` over any matching `CodeAtom`. -/
theorem isalnum_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "isalnum" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom isalnumCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "isalnum") ctx isalnumSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (isalnum_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `isalnum` over `isalnumAtomOf id`. -/
theorem isalnum_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "isalnum" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (isalnumAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "isalnum") ctx isalnumSpec :=
  isalnum_codeAtom_sym_ok hsym hcode (matches_isalnumAtomOf id)

end

end VerifiedLibraries.Musl
