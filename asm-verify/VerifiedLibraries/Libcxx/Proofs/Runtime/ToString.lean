/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Pure.DecimalFormat
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.Base10U32Decomp
import VerifiedLibraries.Libcxx.Generated.ToStringIntDecomp
import VerifiedLibraries.Libcxx.Generated.ToStringSizeDecomp
import VerifiedLibraries.Libcxx.Proofs.V4.ToStringBase10Wp
import VerifiedLibraries.Libcxx.Proofs.V4.ToStringWp

/-!
# LLVM `libc++` `std::to_string` Runtime Machine-Code Proofs

Placement-generic ProofLib V5 machine-code contracts (`AbiCallOk`, `FnSpecAt`, and
`@[fn_spec]` exports) for LLVM `22.1.8` `libc++` decimal formatting in `string.cpp`:
1. `std::__1::__itoa::__base_10_u32(char*, uint32_t)` (`std_1_itoa_base_10_u32Atom`, 237 insns,
   leaf, `stackNeed = 0`, `.rodata` table `std_1_itoa_digits_base_10Atom`, Tier 1 `BufReaches`).
2. `std::__1::to_string(int)` (`std_1_to_stringAtom`, 65 insns, `sret` in `x8`, `stackNeed = 64`,
   Tier 0 `MidProg`), constructing an SSO `LibcxxStringSsoAt` (`1..11` bytes) with zero heap
   allocation.
3. `std::__1::to_string(unsigned long)` (`string_std_1_to_string_s137Atom`, 105 insns, `sret`
   in `x8`, `stackNeed = 80`, Tier 0 `MidProg`), constructing an SSO `LibcxxStringSsoAt` (`1..20`
   bytes) with zero heap allocation.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.Base10U32Decomp
open VerifiedLibraries.Libcxx.Generated.ToStringIntDecomp
open VerifiedLibraries.Libcxx.Generated.ToStringSizeDecomp

/-! ## 1. Public Specifications -/

public section

/-- AAPCS64 `AbiSpec` for `std::__1::__itoa::__base_10_u32(char* dst, uint32_t val)`
    (`stackNeed := 0`). Writes `bs := decimalBytesNat val.toNat` (`1 ≤ bs.length ≤ 10`) into
    `ptsToUninit dst 10`, leaving `ptsToUninit (dst + bs.length) (10 - bs.length)`, and returns
    `dst + bs.length`. -/
@[expose] def base10U32Spec (val : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.truncate 32 = val ∧ rb.x0.toNat + 10 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 10
  post := fun rb rb' =>
    let bs := decimalBytesNat val.toNat
    ⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (10 - bs.length)

#derive_abi_frames base10U32Spec

/-- V2 `CallSpec` for `std::__1::to_string(int)` (`std_1_to_stringAtom`, `stackNeed := 64`,
    indirect `sret` return in `x8`). Always constructs an SSO `LibcxxStringSsoAt` (`1..11` bytes)
    with zero heap allocation. -/
@[expose] def toStringIntSpec (val : BitVec 32) : CallSpec :=
  .sret1 (stackNeed := 64)
    (pre := fun sretPtr x0 =>
      ⌜x0.truncate 32 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 24)
    (post := fun sretPtr _ =>
      LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))

/-- V2 `CallSpec` for `std::__1::to_string(unsigned long)` (`string_std_1_to_string_s137Atom`,
    `stackNeed := 80`, indirect `sret` return in `x8`). Always constructs an SSO
    `LibcxxStringSsoAt` (`1..20` bytes) with zero heap allocation. -/
@[expose] def toStringSizeSpec (val : BitVec 64) : CallSpec :=
  .sret1 (stackNeed := 80)
    (pre := fun sretPtr x0 =>
      ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 24)
    (post := fun sretPtr _ =>
      LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))

end -- public section

/-! ## 2. Private Bridge & Relocation Helpers -/

private theorem abiCallOk_intro_ctx_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => P ∗ spec.pre rb
        post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have hdup : ctx ⊢ ctx ∗ P :=
    Entails.trans (by rw [← pers_dup ctx]; exact Entails.refl _) (sepConj_mono_right _ hP)
  refine Reaches.conseq ?_ (fun _ => Entails.refl _) (hok rb cap hsp hcap)
  exact Entails.trans (sepConj_mono_left _ hdup) (by dsimp only [AbiSpec.pre]; sep_perm)

private theorem digits_rodata_pts {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl) :
    ctx ⊢ ptsTo (pl.atomAddr std_1_itoa_digits_base_10Atom.id) .discarded
        std_1_itoa_digits_base_10Atom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := std_1_itoa_digits_base_10Atom) (pl := pl)
    (off := 0) (len := 200) (by decide) (by decide +kernel) (by decide)
  have heq : (std_1_itoa_digits_base_10Atom.bytes.drop 0).take 200 =
      std_1_itoa_digits_base_10Atom.bytes := by
    simp [List.take_of_length_le (show std_1_itoa_digits_base_10Atom.bytes.length ≤ 200 by
      rw [digits_base_10_bytes_len]; decide)]
  rw [heq, BitVec.add_zero] at h
  exact Entails.trans hro h

private theorem toStringIntAtom_live_relocs :
    ∀ r ∈ std_1_to_stringAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset toStringInt_hints r.offset →
      r.offset = 0x84 ∨ r.offset = 0xe4 := by
  unfold isLiveAtomOffset
  decide

private theorem toStringSizeAtom_live_relocs :
    ∀ r ∈ string_std_1_to_string_s137Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset toStringSize_hints r.offset →
      r.offset = 0x2c ∨ r.offset = 0x68 ∨ r.offset = 0x184 := by
  unfold isLiveAtomOffset
  decide

/-! ## 3. `std::__1::__itoa::__base_10_u32` (`std_1_itoa_base_10_u32Atom`) -/

public section

/-- `AbiCallOk` contract for `std::__1::__itoa::__base_10_u32` (`std_1_itoa_base_10_u32Atom`,
    `stackNeed := 0`). Handles all 10 loop-free decimal digit-count branches (`0 ≤ val < 2^32`),
    proved on ProofLib V5 Tier 1 (`BufReaches`). -/
theorem base10U32_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr std_1_itoa_base_10_u32Atom.id) ctx (base10U32Spec val) := by
  let tblAddr := pl.atomAddr std_1_itoa_digits_base_10Atom.id
  refine abiCallOk_intro_ctx_pre (digits_rodata_pts hro) ?_
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => tblAddr) base10U32_ccTable
  have hrel : ∀ r ∈ std_1_itoa_base_10_u32Atom.relocs, r.kind ≠ .call26 ∧ r.kind ≠ .jump26 := by
    decide
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded std_1_itoa_base_10_u32Atom base10U32_hints pl :=
    Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hk _ => by
        have ⟨h1, h2⟩ := hrel r hr
        rcases hk with hk | hk
        · exact absurd hk h1
        · exact absurd hk h2)
  have hLower := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit std_1_itoa_base_10_u32Atom pl ctx base10U32_ccTable base10U32_cc
    base10U32_hints base10U32_l1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) (by decide) hcode hVenLive
    ((Bool.and_eq_true _ _).mp base10U32_atom_no_tpidr_ok).1
    (fun _ _ => Nat.le_refl 0)
    (fun _ _ _ _ hMem => by simp [base10U32_hints] at hMem)
    (hSyms := by
      intro d hd; simp only [base10U32_hints, List.mem_singleton] at hd; subst hd
      simp [envCtx, Arm64EnvCtx.empty, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        hsym_tbl, tblAddr])).forget
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec 0 2 1
      (fun xs => match xs with
        | [dst, x1] =>
            ⌜x1.truncate 32 = val ∧ dst.toNat + 10 ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst 10 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [dst, _], [ret0] =>
            ⌜ret0 = dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length⌝ ∗
            ptsTo dst .full (decimalBytesNat val.toNat) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
              (10 - (decimalBytesNat val.toNat).length)
        | _, _ => ⌜False⌝)
  have hV4Ok := abiCallOk_of_funcIR_promoted_noKept_noTpidr
    (plan := Mem2RegPlan.empty) (checkMem2Reg_empty base10U32_l1) rfl hLower v4Spec
    (fun args ab _ => by
      refine Entails.trans (by sep_perm : v4Spec.pre args ⊢ v4Spec.pre args ∗ emp) ?_
      refine matchGprList_sep_elim2
        (Q := fun vs => arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit base10U32_l1
          Mem2RegPlan.empty (v4Spec.post vs) (v4Spec.post vs) base10U32_l1.entry vs
          (initRegs Mem2RegPlan.empty)) fun dst x1 => ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine pure_sepConj_elim_left fun ⟨hval, _⟩ => ?_
      exact base10U32_promoted_wp rfl hval (by
        dsimp only [v4Spec, mkV4GprSpec, matchGprList]
        exact pure_sepConj_intro_left rfl Entails.rfl))
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun rb => ?_) (fun rb rb' => ?_) hV4Ok
  · change (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
        ⌜rb.x1.truncate 32 = val ∧ rb.x0.toNat + 10 ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 10) ⊢
      (⌜rb.x1.truncate 32 = val ∧ rb.x0.toNat + 10 ≤ 2 ^ 64⌝ ∗
        ptsToUninit rb.x0 10 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes)
    sep_perm
  · change (⌜rb'.x0 = rb.x0 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length⌝ ∗
        ptsTo rb.x0 .full (decimalBytesNat val.toNat) ∗
        ptsToUninit (rb.x0 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
          (10 - (decimalBytesNat val.toNat).length)) ⊢ _
    exact Entails.rfl

/-- V2 `FnSpecAt` contract for `std::__1::__itoa::__base_10_u32` (`std_1_itoa_base_10_u32Atom`,
    `stackNeed := 0`). -/
theorem base10U32_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_itoa_base_10_u32Atom.id)
      (CallSpec.ofAbiSpec (.c 2 1 0) (base10U32Spec val)) :=
  fnSpecAt_of_abiCallOk_c 2 1 (base10U32_abi_ok hcode hro hsym_tbl val)

/-- Symbol-addressed `@[fn_spec]` contract for
    `_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj`. -/
@[fn_spec "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj"]
theorem libcxx_base10_u32_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj") ctx (base10U32Spec val) :=
  hsym ▸ base10U32_abi_ok hcode hro hsym_tbl val

/-! ## 4. `std::to_string(int)` (`std_1_to_stringAtom`) -/

/-- `AbiCallOk` contract for `std::__1::to_string(int)` (`std_1_to_stringAtom`,
    `stackNeed := 64`), proved on ProofLib V5 Tier 0 (`MidProg`). -/
theorem toStringInt_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_to_stringAtom pl)
    (hven_b10 : pl.veneerAt std_1_to_stringAtom.id 0x84 = none)
    (hven_mc : pl.veneerAt std_1_to_stringAtom.id 0xe4 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesInt32 val))) :
    AbiCallOk onExit (pl.atomAddr std_1_to_stringAtom.id) ctx (toStringIntSpec val).toAbiSpec := by
  let u : BitVec 32 := if val.msb then 0#32 - val else val
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 10 then pl.atomAddr std_1_to_stringAtom.id
    else if s = 0 then pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj"
    else if s = 1 then pl.symAddr "memcpy"
    else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 64 else 0
  let ext0 : Arm64EnvCtx := Arm64EnvCtx.empty symAddr toStringInt_ccTable
  let ext1 : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall ext0 0 1 (toStringBase10V4Spec u)
  let ext : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall ext1 1 2
    (toStringMemcpyV4Spec (decimalBytesInt32 val))
  have hb10 : AbiCallOk onExit (pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj") ctx
      (base10U32Spec u) := by
    rw [hsym_b10]
    exact base10U32_abi_ok hcode_b10 hro_tbl hsym_tbl u
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr toStringInt_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt0 rfl (Nat.le_refl 0)
      (fun rb => by dsimp only [base10U32Spec, toStringBase10V4Spec, mkV4GprSpec, matchGprList, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [base10U32Spec, toStringBase10V4Spec, mkV4GprSpec, matchGprList, aapcs64GprVals]; exact Entails.rfl)
      hb10
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 rfl (Nat.le_refl 0)
      (fun rb => by dsimp only [memcpyUninitSpec, toStringMemcpyV4Spec, mkV4GprSpec, matchGprList, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by
        change (ptsTo rb.x0 .full _ ∗ ptsTo rb.x1 .full _ ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
          (⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full _ ∗ ptsTo rb.x1 .full _)
        sep_perm)
      hmc
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded std_1_to_stringAtom toStringInt_hints pl := by
    refine Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    rcases toStringIntAtom_live_relocs r hr hkind hlive with h | h <;> rw [h]
    · exact hven_b10
    · exact hven_mc
  have hLinked : Arm64ProgLinked onExit ctx toStringIntProg ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl ?_
    intro envCtx _ _ _ hEnv
    exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit std_1_to_stringAtom pl ctx toStringInt_ccTable toStringInt_cc
      toStringInt_hints toStringInt_l1 envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) (by decide) hcode hVenLive
      ((Bool.and_eq_true _ _).mp toStringInt_atom_no_tpidr_ok).1
      (fun _ _ => Nat.le_refl 0)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [toStringInt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨by simp [LinkPlacement.isUndefWeakTarget, hnonweak_b10], ?_⟩
          have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr] using hFn
        · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
          have hFn := hEnv 1 2 calleeCc sig spec hLk hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr] using hFn)
  have hExtBase : ext.calls 0 1 (toStringBase10V4Spec u) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hExtMc : ext.calls 1 2 (toStringMemcpyV4Spec (decimalBytesInt32 val)) := Or.inl ⟨rfl, rfl, rfl⟩
  exact abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1)
    (abiSpec := (toStringIntSpec val).toAbiSpec)
    hLinked rfl (Nat.le_refl 64)
    (fun sretPtr xs => match xs with
      | [x0] => ⌜x0.truncate 32 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 24
      | _ => ⌜False⌝)
    (fun sretPtr _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))
    (fun rb => by dsimp only [toStringIntSpec, CallSpec.sret1, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.sret, RegLoc.read, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [toStringIntSpec, CallSpec.sret1, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets, CallSig.sret, RegLoc.read, aapcs64GprVals]; exact Entails.rfl)
    (fun sretPtr xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hsret⟩ => ?_
        exact toStringInt_wp hExtBase hExtMc sretPtr x0 hx0 hsret)

/-- V2 `FnSpecAt` contract for `std::__1::to_string(int)` (`std_1_to_stringAtom`,
    `stackNeed := 64`). -/
theorem toStringInt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_1_to_stringAtom pl)
    (hven_b10 : pl.veneerAt std_1_to_stringAtom.id 0x84 = none)
    (hven_mc : pl.veneerAt std_1_to_stringAtom.id 0xe4 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesInt32 val))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_to_stringAtom.id) (toStringIntSpec val) :=
  fnSpecAt_of_abiCallOk
    (toStringInt_abi_ok hcode hven_b10 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc)

/-- Symbol-addressed `@[fn_spec]` contract for `_ZNSt3__19to_stringEi`. -/
@[fn_spec "_ZNSt3__19to_stringEi"]
theorem libcxx_to_string_int_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__19to_stringEi" = pl.atomAddr std_1_to_stringAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_to_stringAtom pl)
    (hven_b10 : pl.veneerAt std_1_to_stringAtom.id 0x84 = none)
    (hven_mc : pl.veneerAt std_1_to_stringAtom.id 0xe4 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 32)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesInt32 val))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEi") ctx (toStringIntSpec val).toAbiSpec :=
  hsym ▸ toStringInt_abi_ok hcode hven_b10 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc

/-! ## 5. `std::to_string(unsigned long)` (`string_std_1_to_string_s137Atom`) -/

/-- `AbiCallOk` contract for `std::__1::to_string(unsigned long)`
    (`string_std_1_to_string_s137Atom`, `stackNeed := 80`), proved on ProofLib V5 Tier 0
    (`MidProg`). -/
theorem toStringSize_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s137Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s137Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_to_string_s137Atom.id) ctx (toStringSizeSpec val).toAbiSpec := by
  let tblAddr := pl.atomAddr std_1_itoa_digits_base_10Atom.id
  let u : BitVec 32 :=
    if val.toNat < 2 ^ 32 then val.truncate 32 else BitVec.ofNat 32 (val.toNat / 10000000000)
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 10 then pl.atomAddr string_std_1_to_string_s137Atom.id
    else if s = 0 then pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj"
    else if s = 1 then tblAddr
    else if s = 2 then pl.symAddr "memcpy"
    else 0#64
  let stackOf : SymId → Nat := fun s => if s = 10 then 80 else 0
  let ext0 : Arm64EnvCtx := Arm64EnvCtx.empty symAddr toStringSize_ccTable
  let ext1 : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall ext0 0 1 (toStringBase10V4Spec u)
  let ext : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall ext1 2 2
    (toStringMemcpyV4Spec (decimalBytesNat val.toNat))
  have hb10 : AbiCallOk onExit (pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj") ctx
      (base10U32Spec u) := by
    rw [hsym_b10]
    exact base10U32_abi_ok hcode_b10 hro_tbl hsym_tbl u
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr toStringSize_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt0 rfl (Nat.le_refl 0)
      (fun rb => by dsimp only [base10U32Spec, toStringBase10V4Spec, mkV4GprSpec, matchGprList, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by dsimp only [base10U32Spec, toStringBase10V4Spec, mkV4GprSpec, matchGprList, aapcs64GprVals]; exact Entails.rfl)
      hb10
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 rfl (Nat.le_refl 0)
      (fun rb => by dsimp only [memcpyUninitSpec, toStringMemcpyV4Spec, mkV4GprSpec, matchGprList, aapcs64GprVals]; exact Entails.rfl)
      (fun rb rb' => by
        change (ptsTo rb.x0 .full _ ∗ ptsTo rb.x1 .full _ ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
          (⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full _ ∗ ptsTo rb.x1 .full _)
        sep_perm)
      hmc
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded string_std_1_to_string_s137Atom toStringSize_hints pl := by
    refine Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
    rcases toStringSizeAtom_live_relocs r hr hkind hlive with h | h | h <;> rw [h]
    · exact hven_b10_1
    · exact hven_b10_2
    · exact hven_mc
  have hLinked : Arm64ProgLinked onExit ctx toStringSizeProg ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl ?_
    intro envCtx hSym _ _ hEnv
    exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit string_std_1_to_string_s137Atom pl ctx toStringSize_ccTable toStringSize_cc
      toStringSize_hints toStringSize_l1 envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) (by decide) hcode hVenLive
      ((Bool.and_eq_true _ _).mp toStringSize_atom_no_tpidr_ok).1
      (fun _ _ => Nat.le_refl 0)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [toStringSize_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨by simp [LinkPlacement.isUndefWeakTarget, hnonweak_b10], ?_⟩
          have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr] using hFn
        · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
          have hFn := hEnv 2 2 calleeCc sig spec hLk hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, ext1, ext0,
            ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr] using hFn)
      (hSyms := by
        intro d hd; simp only [toStringSize_hints, List.mem_singleton] at hd; subst hd
        rw [hSym]
        simp [ext, ext1, ext0, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty, symAddr,
          tblAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase, hsym_tbl])
  have hExtBase : ext.calls 0 1 (toStringBase10V4Spec u) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hExtMc : ext.calls 2 2 (toStringMemcpyV4Spec (decimalBytesNat val.toNat)) := Or.inl ⟨rfl, rfl, rfl⟩
  have hSym1 : ext.symAddr 1 = tblAddr := rfl
  exact abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1)
    (abiSpec := (toStringSizeSpec val).toAbiSpec)
    hLinked rfl (Nat.le_refl 80)
    (fun sretPtr xs => match xs with
      | [x0] => ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 24
      | _ => ⌜False⌝)
    (fun sretPtr _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))
    (fun rb => by dsimp only [toStringSizeSpec, CallSpec.sret1, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.sret, RegLoc.read, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [toStringSizeSpec, CallSpec.sret1, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets, CallSig.sret, RegLoc.read, aapcs64GprVals]; exact Entails.rfl)
    (fun sretPtr xs hLen => by
      match xs, hLen with
      | [x0], _ =>
        dsimp only
        refine Entails.trans (sepConj_mono_left _ (digits_rodata_pts hro_tbl)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜x0 = val ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
          (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗ ptsToUninit sretPtr 24)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hsret⟩ => ?_
        subst hx0
        exact toStringSize_wp hSym1 hExtBase hExtMc hsret)

/-- V2 `FnSpecAt` contract for `std::__1::to_string(unsigned long)`
    (`string_std_1_to_string_s137Atom`, `stackNeed := 80`). -/
theorem toStringSize_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s137Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s137Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_to_string_s137Atom.id) (toStringSizeSpec val) :=
  fnSpecAt_of_abiCallOk
    (toStringSize_abi_ok hcode hven_b10_1 hven_b10_2 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc)

/-- Symbol-addressed `@[fn_spec]` contract for `_ZNSt3__19to_stringEm`. -/
@[fn_spec "_ZNSt3__19to_stringEm"]
theorem libcxx_to_string_size_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt3__19to_stringEm" = pl.atomAddr string_std_1_to_string_s137Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_to_string_s137Atom pl)
    (hven_b10_1 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x2c = none)
    (hven_b10_2 : pl.veneerAt string_std_1_to_string_s137Atom.id 0x68 = none)
    (hven_mc : pl.veneerAt string_std_1_to_string_s137Atom.id 0x184 = none)
    (hnonweak_b10 : pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false)
    (hsym_b10 : pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
      pl.atomAddr std_1_itoa_base_10_u32Atom.id)
    (hcode_b10 : ctx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl)
    (hro_tbl : ctx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl)
    (hsym_tbl : pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" =
      pl.atomAddr std_1_itoa_digits_base_10Atom.id)
    (val : BitVec 64)
    (hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesNat val.toNat))) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEm") ctx (toStringSizeSpec val).toAbiSpec :=
  hsym ▸ toStringSize_abi_ok hcode hven_b10_1 hven_b10_2 hven_mc hnonweak_b10 hsym_b10 hcode_b10 hro_tbl hsym_tbl val hmc

end -- public section

end VerifiedLibraries.Libcxx
