/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1Sync.GF16Laws

/-!
# SPQR v1.6.0 `Once` Invariant & NEON `PMULL` Leaf (`LibsignalBinary.Proofs.Spqr.Gf16Accel`)

Defines the reusable `SpqrOnceStorageInv pl` hardware-feature dispatch invariant under
`AT_HWCAP = 0x2319fb#64` (`accelFlagByte 0x2319fb#64 = 1#8`), proves `spqr_once_call_unpacked_sym_ok`
and `gf16_mul2_unreduced_atom_ok` (`accelerated::mul2_unreduced`, NEON `PMULL v0.1q, v1.1d, v0.1d`),
and provides bit-extraction and `polyReduce` commutativity lemmas for `Gf16` and `Poly` callers in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Gf16Accel

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU32 ptsToU64 regsOwn StackBelow Reaches ReachesAt
  sepExists_intro sepExists_sepConj_left
  sepConj_elim_left sepConj_elim_right sepConj_mono_right
  pure_sepConj_intro_left pers_dup roDataAtomLoaded_extract_abs64
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16)
open CryptoVerification.LibsignalSpqrV1.reduce (polyReduce reduceByteEntry)
open CryptoVerification.LibsignalSpqrV1.unaccelerated (polyMulLoop)
open CryptoVerification.SpqrV1Sync.GF16Field (mul_comm')
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.CpuCheck (
  onceCallSym storageAtom initAtom forceClosureAtom forceVtableAtom accelFlagByte
  SpqrCpuStorageReadyAt SpqrCpuInitDeps storage_add16_align4
  onceCallStateIncompleteSpec once_call_incomplete_state_sym_ok call_once_force_atom_ok
)
open LibsignalBinary.Generated.Spqr (
  rNvNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf11accelerated14mul2_unreducedAtom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_2Atom
)

abbrev gf16Mul2UnreducedAtom :=
  rNvNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf11accelerated14mul2_unreducedAtom
abbrev oncePanicLocAtom := lanon_ee2a7c9dd87421076c4efda6f1cccc03_2Atom

/-! ## 1. `SpqrOnceStorageInv` & Unpacked `Once::call` Helper (`AT_HWCAP = 0x2319fb#64`) -/

/-- Initialized state of `use_accelerated::STORAGE` under `AT_HWCAP = 0x2319fb#64` (`flag = 1#8`,
`ONCE_COMPLETE = 0#32`). -/
abbrev SpqrCpuStorageHwReady (pl : LinkPlacement) : SepProp :=
  SpqrCpuStorageReadyAt pl 1#8

theorem spqrCpuStorageReadyAt_hw (pl : LinkPlacement) :
    SpqrCpuStorageReadyAt pl (accelFlagByte 0x2319fb#64) = SpqrCpuStorageHwReady pl := rfl

/-- Indexed state of `use_accelerated::STORAGE` (`false` = uninitialized `SpqrWritableInit pl`,
`true` = initialized `SpqrCpuStorageHwReady pl` with `flag = 1#8`). -/
@[expose] def SpqrOnceStorageAt (pl : LinkPlacement) : Bool → SepProp
  | false => SpqrWritableInit pl
  | true => SpqrCpuStorageHwReady pl

/-- Reusable invariant for `use_accelerated::STORAGE` under `AT_HWCAP = 0x2319fb#64`: either
uninitialized (`SpqrWritableInit pl`) or initialized (`SpqrCpuStorageHwReady pl`). -/
@[expose] def SpqrOnceStorageInv (pl : LinkPlacement) : SepProp :=
  ∃ₛ init : Bool, SpqrOnceStorageAt pl init

theorem spqrOnceStorageInv_of_init (pl : LinkPlacement) :
    SpqrWritableInit pl ⊢ SpqrOnceStorageInv pl :=
  sepExists_intro (SpqrOnceStorageAt pl) false

theorem spqrOnceStorageInv_of_ready (pl : LinkPlacement) :
    SpqrCpuStorageHwReady pl ⊢ SpqrOnceStorageInv pl :=
  sepExists_intro (SpqrOnceStorageAt pl) true

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  refine Reaches.mono_pre ?_ (Reaches.pure_left hk)
  sep_perm

private theorem callee_saved_regs_eq {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    post = { post with
      x19 := pre.x19, x20 := pre.x20, x21 := pre.x21, x22 := pre.x22,
      x23 := pre.x23, x24 := pre.x24, x25 := pre.x25, x26 := pre.x26,
      x27 := pre.x27, x28 := pre.x28, x29 := pre.x29, sp := pre.sp } := by
  cases post; cases h; subst_vars; rfl

theorem exec_abi_call_norm {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P_rest R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (cap : Nat) (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hpre : P_rest ⊢ (StackBelow rb.sp cap ∗ spec.pre rb) ∗ R)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } →
      Reaches onExit rb.x30
        (ctx ∗
          regsOwn { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
          StackBelow rb.sp cap ∗
          spec.post rb { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗ R)
        post) :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ P_rest) post := by
  have hmono :
      (ctx ∗ regsOwn rb ∗ P_rest) ⊢
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ∗ (ctx ∗ R)) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpre)) ?_
    conv => lhs; rw [pers_dup ctx]
    sep_perm
  refine Reaches.mono_pre hmono ?_
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) (hok rb cap hsp hcap)) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb' => ?_
  have hpure_front :
      ((⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') ∗
          (ctx ∗ R)) ⊢
        (⌜CalleeSavedPreserved rb rb'⌝ ∗
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)) := by
    sep_perm
  refine Reaches.mono_pre hpure_front ?_
  refine Reaches.pure_left fun hcs => ?_
  have hnorm_eq := callee_saved_regs_eq hcs
  have hcs_norm : CalleeSavedPreserved rb { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } := by
    rw [← hnorm_eq]; exact hcs
  have hgoal_eq :
      (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) =
      (ctx ∗ regsOwn { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
        StackBelow rb.sp cap ∗ spec.post rb { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗ R) := by
    rw [← hnorm_eq]
  rw [hgoal_eq]
  exact hcont rb' hcs_norm

/-- Unpacked `Once::call` contract transitioning unpacked `SpqrWritableInit pl` fields to
`SpqrCpuStorageReadyAt pl (accelFlagByte hwcapVal)` after `ldar w8` has observed `ONCE_INCOMPLETE`. -/
@[expose] def spqrOnceCallUnpackedSpec (pl : LinkPlacement)
    (closurePtr optSlotPtr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := 128 + hwcapStackNeed
  pre := fun rb =>
    let base := pl.atomAddr storageAtom.id
    ⌜rb.x0 = base + 16#64 ∧
      rb.x2 = closurePtr ∧
      rb.x3 = pl.atomAddr forceVtableAtom.id ∧
      base.toNat % 8 = 0 ∧ base.toNat + 24 ≤ 2 ^ 48⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 closurePtr .full optSlotPtr ∗
    ptsToU64 optSlotPtr .full (base + 8#64) ∗
    ptsToU8 base .full 0xff#8 ∗
    ptsTo (base + 1#64) .full (List.replicate 7 0#8) ∗
    ptsToU64 (base + 8#64) .full (pl.atomAddr initAtom.id) ∗
    ptsToU32 (base + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
    ptsTo (base + 20#64) .full (List.replicate 4 0#8) ∗
    hwcapPre
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 closurePtr .full optSlotPtr ∗
    ptsToU64 optSlotPtr .full 0#64 ∗
    SpqrCpuStorageReadyAt pl (accelFlagByte hwcapVal) ∗
    hwcapPost

theorem spqrOnceCallUnpackedSpec_frameX16 (pl : LinkPlacement)
    (closurePtr optSlotPtr lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp) :
    (spqrOnceCallUnpackedSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
      hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqrOnceCallUnpackedSpec_frameX30 (pl : LinkPlacement)
    (closurePtr optSlotPtr lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp) :
    (spqrOnceCallUnpackedSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
      hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[fn_spec "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"]
theorem spqr_once_call_unpacked_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (closurePtr optSlotPtr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp)
    (hdeps : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag
      hwcapVal hwcapStackNeed hwcapPre hwcapPost) :
    AbiCallOk onExit (pl.symAddr onceCallSym) ctx
      (spqrOnceCallUnpackedSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
        hwcapVal hwcapStackNeed hwcapPre hwcapPost) := by
  have hcode_init : ctx ⊢ CodeAtomLoaded initAtom pl :=
    Entails.trans hdeps.code_cpu (sepConj_elim_left _ _)
  have hcode_force : ctx ⊢ CodeAtomLoaded forceClosureAtom pl :=
    Entails.trans hdeps.code_cpu
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hro_vtab : ctx ⊢ RODataAtomLoaded forceVtableAtom pl :=
    Entails.trans hdeps.code_cpu
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  have hvtab_slot :
      ctx ⊢ ptsToU64 (pl.atomAddr forceVtableAtom.id + 0x20#64) .discarded
        (pl.atomAddr forceClosureAtom.id) := by
    simpa using Entails.trans hro_vtab
      (roDataAtomLoaded_extract_abs64 forceVtableAtom pl 0x20 (.atom forceClosureAtom.id 0) 0)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [spqrOnceCallUnpackedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx2, hx3, halign, hbnd⟩ => ?_
  have hctx_vtab :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (128 + hwcapStackNeed) ∗
        (ptsToU8 lseAddr dqLse lseFlag ∗
          ptsToU64 closurePtr .full optSlotPtr ∗
          ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
          ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
          ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
          ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full
            VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
          ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
          hwcapPre)) ⊢
      (ctx ∗ regsOwn rb ∗
        (StackBelow rb.sp (128 + hwcapStackNeed) ∗
          ptsToU64 (pl.atomAddr forceVtableAtom.id + 0x20#64) .discarded
            (pl.atomAddr forceClosureAtom.id) ∗
          ptsToU8 lseAddr dqLse lseFlag ∗
          ptsToU64 closurePtr .full optSlotPtr ∗
          ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
          ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
          ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
          ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full
            VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
          ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
          hwcapPre)) := by
    have hv : ctx ⊢ ctx ∗ ptsToU64 (pl.atomAddr forceVtableAtom.id + 0x20#64) .discarded
        (pl.atomAddr forceClosureAtom.id) := by
      conv => lhs; rw [pers_dup ctx]
      exact sepConj_mono_right _ hvtab_slot
    sep_rw [hv]
    sep_perm
  refine Reaches.mono_pre hctx_vtab ?_
  have halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 :=
    storage_add16_align4 halign hbnd
  have hforce_ok :=
    call_once_force_atom_ok closurePtr optSlotPtr hwcapVal hwcapStackNeed hwcapPre hwcapPost
      hbnd hcode_force hcode_init hdeps.ven_init hdeps.hwcap_ok
  have honce_ok :=
    once_call_incomplete_state_sym_ok
      lseAddr (pl.atomAddr storageAtom.id + 16#64) closurePtr
      (pl.atomAddr forceVtableAtom.id) (pl.atomAddr forceClosureAtom.id)
      dqLse .discarded lseFlag (32 + hwcapStackNeed)
      (ptsToU64 closurePtr .full optSlotPtr ∗
        ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
        hwcapPre)
      (ptsToU64 closurePtr .full optSlotPtr ∗
        ptsToU64 optSlotPtr .full 0#64 ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU8 (pl.atomAddr storageAtom.id) .full (accelFlagByte hwcapVal) ∗
        hwcapPost)
      hdeps.sym_once hdeps.code_once hdeps.ven_cas1 hdeps.ven_cas2 hdeps.ven_swp
      hdeps.cas_ok hdeps.swp_ok hforce_ok
  apply exec_abi_call_norm (128 + hwcapStackNeed) honce_ok hsp
    (by change 96 + (32 + hwcapStackNeed) ≤ 128 + hwcapStackNeed; omega)
  · dsimp only [onceCallStateIncompleteSpec]
    have hpure_in :
        rb.x0 = pl.atomAddr storageAtom.id + 16#64 ∧
          (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 ∧
          rb.x2 = closurePtr ∧
          rb.x3 = pl.atomAddr forceVtableAtom.id :=
      ⟨hx0, halign4, hx2, hx3⟩
    sep_cancel
    exact pure_sepConj_intro_left hpure_in Entails.rfl
  · intro rb' hcs
    dsimp only [onceCallStateIncompleteSpec, SpqrCpuStorageReadyAt]
    refine Reaches.mono_pre ?_ (Reaches.refl (onExit := onExit) (pc := rb.x30) _)
    let rbNorm : MachineRegs := { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }
    refine Entails.trans ?_
      (sepExists_intro
        (fun r =>
          ⌜CalleeSavedPreserved rb r⌝ ∗ regsOwn r ∗ StackBelow rb.sp (128 + hwcapStackNeed) ∗
            (ptsToU8 lseAddr dqLse lseFlag ∗
              ptsToU64 closurePtr .full optSlotPtr ∗
              ptsToU64 optSlotPtr .full 0#64 ∗
              (⌜(pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
                (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48⌝ ∗
                ptsToU8 (pl.atomAddr storageAtom.id) .full (accelFlagByte hwcapVal) ∗
                ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
                ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
                ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full
                  VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
                ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8)) ∗
              hwcapPost))
        rbNorm)
    refine pure_sepConj_intro_left hcs ?_
    have hpure_out :
        (pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
          (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 := ⟨halign, hbnd⟩
    sep_cancel

/-! ## 2. Accelerated NEON `PMULL` Leaf: `accelerated::mul2_unreduced` -/

/-- Packed 64-bit output of `accelerated::mul2_unreduced(a, b1, b2)`:
high 32 bits = `polyMul b1 a`, low 32 bits = `polyMul b2 a` (upper 64 bits `x1 = 0`). -/
@[expose] def mul2UnreducedOut (a b1 b2 : BitVec 16) : BitVec 64 :=
  ((CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a).zeroExtend 64 <<< 32) |||
    (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a).zeroExtend 64

/-- AAPCS64 contract for `spqr::encoding::gf::accelerated::mul2_unreduced(a, b1, b2) -> u128`. -/
@[expose] def gf16Mul2UnreducedSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => ⌜True⌝
  post := fun rb rb' =>
    ⌜rb'.x0 = mul2UnreducedOut (rb.x0.truncate 16) (rb.x1.truncate 16) (rb.x2.truncate 16) ∧
      rb'.x1 = 0#64⌝

theorem gf16Mul2UnreducedSpec_frameX16 : gf16Mul2UnreducedSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem gf16Mul2UnreducedSpec_frameX30 : gf16Mul2UnreducedSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def clFold32 (a : BitVec 16) (me : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 =>
    let prev := clFold32 a me k
    if a.getLsbD k then prev ^^^ (me <<< k) else prev

private theorem mask16_bne_eq (a : BitVec 16) {s : Nat} (hs : s < 16) :
    (0#16 != (a &&& (1#16 <<< s))) = a.getLsbD s := by
  cases has : a.getLsbD s
  · suffices h : (a &&& (1#16 <<< s)) = 0#16 by simp [h]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases hlt : k < s
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
    · by_cases heq : k = s
      · subst heq; rw [has]; simp
      · simp only [hlt, BitVec.getLsbD_one, show k - s ≠ 0 by omega, hk, decide_true,
          decide_false, Bool.not_false, Bool.true_and, Bool.and_false]
  · suffices hne : 0#16 ≠ a &&& (1#16 <<< s) by exact bne_iff_ne.mpr hne
    intro heq
    have h := congrArg (fun u : BitVec 16 => u.getLsbD s) heq
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, has] at h
    simp [hs] at h

private theorem polyMulLoop_eq_clFold32 (me : BitVec 32) (a : BitVec 16) :
    ∀ rem k, k + rem ≤ 16 →
      polyMulLoop me a rem k (clFold32 a me k) = clFold32 a me (k + rem)
  | 0, k, _ => by simp [polyMulLoop]
  | rem + 1, k, hle => by
    dsimp only [polyMulLoop]
    rw [mask16_bne_eq a (by omega)]
    have hstep :
        (if a.getLsbD k = true then clFold32 a me k ^^^ me <<< k else clFold32 a me k) =
          clFold32 a me (k + 1) := rfl
    rw [hstep, polyMulLoop_eq_clFold32 me a rem (k + 1) (by omega)]
    congr 1; omega

private theorem polyMul_eq_clFold32 (b a : BitVec 16) :
    CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b a = clFold32 a (b.zeroExtend 32) 16 :=
  polyMulLoop_eq_clFold32 (b.zeroExtend 32) a 16 0 (by omega)

private theorem polyMul128_fold_truncate (a : BitVec 16) (ext2 : BitVec 128) :
    ∀ n, 16 ≤ n →
      (List.range n).foldl (fun res i =>
        if (a.zeroExtend 64).getLsbD i then res ^^^ (ext2 <<< i) else res) 0#128 =
      (List.range 16).foldl (fun res i =>
        if (a.zeroExtend 64).getLsbD i then res ^^^ (ext2 <<< i) else res) 0#128
  | 0, h => by omega
  | n + 1, h => by
    by_cases h16 : n = 15
    · subst h16; rfl
    · have hge : 16 ≤ n := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ha : (a.zeroExtend 64).getLsbD n = false := by
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
        simp [BitVec.getLsbD_of_ge a n hge]
      rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact polyMul128_fold_truncate a ext2 n hge

private theorem xor4_128 (p q r s : BitVec 128) :
    (p ^^^ q) ^^^ (r ^^^ s) = (p ^^^ r) ^^^ (q ^^^ s) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases p.getLsbD i <;> cases q.getLsbD i <;> cases r.getLsbD i <;> cases s.getLsbD i <;> rfl

private theorem polyMul128_fold_xor (a : BitVec 16) (u v : BitVec 128) :
    ∀ k,
      (List.range k).foldl (fun res i =>
        if (a.zeroExtend 64).getLsbD i then res ^^^ ((u ^^^ v) <<< i) else res) 0#128 =
      ((List.range k).foldl (fun res i =>
        if (a.zeroExtend 64).getLsbD i then res ^^^ (u <<< i) else res) 0#128) ^^^
      ((List.range k).foldl (fun res i =>
        if (a.zeroExtend 64).getLsbD i then res ^^^ (v <<< i) else res) 0#128)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, polyMul128_fold_xor a u v k]
    cases (a.zeroExtend 64).getLsbD k
    · simp
    · simp only [↓reduceIte, BitVec.shiftLeft_xor_distrib, xor4_128]

private theorem zext128_shift16_eq (b : BitVec 16) {k : Nat} (hk : k < 16) :
    (b.zeroExtend 32 <<< k).zeroExtend 128 = b.zeroExtend 128 <<< k := by
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    hm, decide_true, Bool.true_and]
  by_cases hlt : m < k
  · simp [hlt]
  · by_cases hm32 : m < 32
    · simp [hlt, hm32, show m - k < 32 by omega, show m - k < 128 by omega]
    · simp [hlt, hm32, BitVec.getLsbD_of_ge b (m - k) (by omega)]

private theorem polyMul128_fold_single (a b : BitVec 16) (sh : Nat) :
    ∀ k, k ≤ 16 →
      (List.range k).foldl (fun res i =>
        if (a.zeroExtend 64).getLsbD i then res ^^^ ((b.zeroExtend 128 <<< sh) <<< i) else res) 0#128 =
      ((clFold32 a (b.zeroExtend 32) k).zeroExtend 128) <<< sh
  | 0, _ => by simp [clFold32]
  | k + 1, hle => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        polyMul128_fold_single a b sh k (by omega)]
    have hak : (a.zeroExtend 64).getLsbD k = a.getLsbD k := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
      simp [show k < 64 by omega]
    rw [hak]
    dsimp only [clFold32]
    cases a.getLsbD k
    · rfl
    · simp only [↓reduceIte, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_xor,
        BitVec.shiftLeft_xor_distrib]
      congr 1
      change (b.zeroExtend 128 <<< sh) <<< k = ((b.zeroExtend 32 <<< k).zeroExtend 128) <<< sh
      rw [zext128_shift16_eq b (by omega), ← BitVec.shiftLeft_add, ← BitVec.shiftLeft_add,
          Nat.add_comm]

private theorem polyMul64_packed_eq (a b1 b2 : BitVec 16) :
    Arm64.polyMul 64 (a.zeroExtend 64) ((b1.zeroExtend 64 <<< 32) ||| b2.zeroExtend 64) =
      (mul2UnreducedOut a b1 b2).zeroExtend 128 := by
  unfold Arm64.polyMul
  dsimp only
  have hext2 :
      (((b1.zeroExtend 64 <<< 32) ||| b2.zeroExtend 64).zeroExtend 128) =
        (b1.zeroExtend 128 <<< 32) ^^^ b2.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
    by_cases hj64 : j < 64
    · by_cases hj32 : j < 32
      · simp [hj64, hj32]
      · have hb2 : b2.getLsbD j = false := BitVec.getLsbD_of_ge b2 j (by omega)
        simp [hj64, hj32, hb2, show j - 32 < 64 by omega, show j - 32 < 128 by omega]
    · have hb2 : b2.getLsbD j = false := BitVec.getLsbD_of_ge b2 j (by omega)
      have hb1 : b1.getLsbD (j - 32) = false := BitVec.getLsbD_of_ge b1 (j - 32) (by omega)
      simp [hj64, hb1, hb2]
  rw [hext2, polyMul128_fold_truncate a _ 64 (by decide), polyMul128_fold_xor,
      polyMul128_fold_single a b1 32 16 (by decide),
      show b2.zeroExtend 128 = b2.zeroExtend 128 <<< 0 by simp,
      polyMul128_fold_single a b2 0 16 (by decide),
      ← polyMul_eq_clFold32 b1 a, ← polyMul_eq_clFold32 b2 a]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [mul2UnreducedOut, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_xor,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hj, decide_true,
    Bool.true_and, Nat.sub_zero, Nat.not_lt_zero, decide_false, Bool.not_false]
  by_cases hj64 : j < 64
  · by_cases hj32 : j < 32
    · simp [hj64, hj32]
    · have hp2 : (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a).getLsbD j = false :=
        BitVec.getLsbD_of_ge _ j (by omega)
      simp [hj64, hj32, hp2, show j - 32 < 64 by omega, show j - 32 < 128 by omega]
  · have hp2 : (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a).getLsbD j = false :=
      BitVec.getLsbD_of_ge _ j (by omega)
    have hp1 : (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a).getLsbD (j - 32) = false :=
      BitVec.getLsbD_of_ge _ (j - 32) (by omega)
    simp [hj64, hp1, hp2]

/-- Atom-level `AbiCallOk` for `spqr::encoding::gf::accelerated::mul2_unreduced` (`0-sorry`). -/
theorem gf16_mul2_unreduced_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl) :
    AbiCallOk onExit (pl.atomAddr gf16Mul2UnreducedAtom.id) ctx gf16Mul2UnreducedSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [gf16Mul2UnreducedSpec]
  sym_steps
  sym_ret
  have hop1 :
      BitVec.truncate 64 (BitVec.setWidth 128 rb.x0 &&& 65535#128) =
        (rb.x0.setWidth 16).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hc : (65535#128).getLsbD k = decide (k < 16) := by
      have hall : ∀ i : Fin 64, (65535#128).getLsbD i.val = decide (i.val < 16) := by decide
      exact hall ⟨k, hk⟩
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_and, hc, hk, show k < 128 by omega, decide_true, Bool.true_and]
    cases rb.x0.getLsbD k <;> cases decide (k < 16) <;> rfl
  have hop2 :
      BitVec.truncate 64
          ((BitVec.setWidth 128 rb.x2 &&& 65535#128) |||
            BitVec.setWidth 128 ((BitVec.setWidth 64 (BitVec.setWidth 32 rb.x1) &&& 65535#64) <<< 32)) =
        ((rb.x1.setWidth 16).zeroExtend 64 <<< 32) ||| (rb.x2.setWidth 16).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hc128 : (65535#128).getLsbD k = decide (k < 16) := by
      have hall : ∀ i : Fin 64, (65535#128).getLsbD i.val = decide (i.val < 16) := by decide
      exact hall ⟨k, hk⟩
    have hc64 : ∀ m (hm : m < 64), (65535#64).getLsbD m = decide (m < 16) := by
      have hall : ∀ i : Fin 64, (65535#64).getLsbD i.val = decide (i.val < 16) := by decide
      exact fun m hm => hall ⟨m, hm⟩
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, show k < 128 by omega,
      decide_true, Bool.true_and, hc128]
    by_cases hk32 : k < 32
    · simp only [hk32, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.false_or]
      cases rb.x2.getLsbD k <;> cases decide (k < 16) <;> rfl
    · have hksub64 : k - 32 < 64 := by omega
      have hksub32 : k - 32 < 32 := by omega
      simp only [hk32, hksub64, hksub32, hc64 (k - 32) hksub64, show ¬ (k < 16) by omega,
        decide_false, decide_true, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_or]
      cases rb.x1.getLsbD (k - 32) <;> cases decide (k - 32 < 16) <;> rfl
  unfold Arm64.evalPmull
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hop1, hop2, polyMul64_packed_eq]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hk, show k < 128 by omega,
      decide_true, Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hoob :
        (mul2UnreducedOut (rb.x0.setWidth 16) (rb.x1.setWidth 16) (rb.x2.setWidth 16)).getLsbD
          (64 + k) = false :=
      BitVec.getLsbD_of_ge _ (64 + k) (by omega)
    simp only [Arm64.getSimdLane, Nat.one_mul, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      hk, show 64 + k < 128 by omega, hoob, decide_true, Bool.true_and, Bool.false_and,
      BitVec.getLsbD_zero]

/-! ## 3. Reusable Bit-Extraction & `polyReduce` Lemmas for `mul2UnreducedOut` Callers -/

theorem polyReduce_polyMul_comm (a b : BitVec 16) :
    polyReduce (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b a) =
      CryptoVerification.LibsignalSpqrV1.unaccelerated.mul a b :=
  congrArg GF16.value (mul_comm' ⟨b⟩ ⟨a⟩)

theorem lsr56_unred_eq (a b1 b2 : BitVec 16) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
      mul2UnreducedOut a b1 b2 >>> 56
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide True) = true then
      (mul2UnreducedOut a b1 b2).sshiftRight 56
     else
      mul2UnreducedOut a b1 b2 >>> 56 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) =
      BitVec.zeroExtend 64
        (((CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a) >>> 24).truncate 8) := by
  change mul2UnreducedOut a b1 b2 >>> 56 = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [mul2UnreducedOut, BitVec.truncate_eq_setWidth, 
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  by_cases hk8 : k < 8
  · have h56k : 56 + k < 64 := by omega
    have hp2 : (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a).getLsbD (56 + k) = false :=
      BitVec.getLsbD_of_ge _ (56 + k) (by omega)
    simp only [hk8, h56k, hp2, show ¬ (56 + k < 32) by omega, show 56 + k - 32 = 24 + k by omega,
      show 24 + k < 64 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Bool.or_false]
  · simp only [hk8, show ¬ (56 + k < 64) by omega, decide_false, Bool.false_and, Bool.or_false]

theorem lsr32_unred_eq (a b1 b2 : BitVec 16) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
      mul2UnreducedOut a b1 b2 >>> 32
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide True) = true then
      (mul2UnreducedOut a b1 b2).sshiftRight 32
     else
      mul2UnreducedOut a b1 b2 >>> 32 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      BitVec.zeroExtend 64 (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a) := by
  change mul2UnreducedOut a b1 b2 >>> 32 = _
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [mul2UnreducedOut, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, decide_true,
    Bool.true_and]
  by_cases hk32 : k < 32
  · have hp2 : (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a).getLsbD (32 + k) = false :=
      BitVec.getLsbD_of_ge _ (32 + k) (by omega)
    simp only [show 32 + k < 64 by omega, hp2, show ¬ (32 + k < 32) by omega,
      Nat.add_sub_cancel_left, hk, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Bool.or_false]
  · simp only [show ¬ (32 + k < 64) by omega, decide_false, Bool.false_and, Bool.false_or,
      BitVec.getLsbD_of_ge (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a) k (by omega)]

theorem trunc32_unred_eq (a b1 b2 : BitVec 16) :
    BitVec.truncate 32 (mul2UnreducedOut a b1 b2) =
      CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [mul2UnreducedOut, BitVec.truncate_eq_setWidth, 
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hk,
    show k < 64 by omega, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or]

theorem eor_reduce_step1_eq (p : BitVec 32) (r1 : BitVec 16) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 p ^^^
          (BitVec.zeroExtend 64 r1 <<< 8 &&& 4294967295#64))) =
      BitVec.zeroExtend 64 (p ^^^ (r1.zeroExtend 32 <<< 8)) := by
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm : (4294967295#64).getLsbD k = true := by
    have hall : ∀ i : Fin 32, (4294967295#64).getLsbD i.val = true := by decide
    exact hall ⟨k, hk⟩
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, show k < 64 by omega,
    show k - 8 < 64 by omega, show k - 8 < 32 by omega, hm, decide_true, Bool.true_and,
    Bool.and_true]

theorem eor_reduce_final_eq (p : BitVec 32) :
    let i1 := (p >>> 24).truncate 8
    let v1 := p ^^^ ((reduceByteEntry i1).zeroExtend 32 <<< 8)
    let i2 := (v1 >>> 16).truncate 8
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (reduceByteEntry i2) ^^^ BitVec.zeroExtend 64 v1))).truncate 16 =
      polyReduce p := by
  dsimp only [polyReduce]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_xor, hk, show k < 32 by omega, show k < 64 by omega, decide_true, Bool.true_and]
  exact Bool.xor_comm _ _

end LibsignalBinary.Proofs.Spqr.Gf16Accel
