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
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Unaccel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Aux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `GF(2^16)` Arithmetic (`LibsignalBinary.Proofs.Spqr.Gf16`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for `GF16::div_impl` on
`SpqrCpuStorageHwReady pl`, `SpqrWritableInit pl`, and `SpqrOnceStorageInv pl` under
`AT_HWCAP = 0x2319fb#64` (`accelFlagByte 0x2319fb#64 = 1#8`), and re-exports `Gf16Aux` (`mul2_u16`),
`Gf16Accel`, `Gf16Reduce`, `Gf16Unaccel`, `RawVecBase`, and `RawVec` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Gf16

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 regsOwn StackBelow Reaches
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16 mul2U16)
open CryptoVerification.LibsignalSpqrV1.reduce (reduceByteEntry)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.CpuCheck (
  storageAtom forceVtableAtom
  SpqrCpuStorageReadyAt SpqrCpuInitDeps
  spqrWritableInit_unpack storage_add16_align4
)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (
  reduceBytesAtom dup_roData_reduceBytes ubfx16_x9_eq zext64_trunc32_xor
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  gf16Mul2UnreducedAtom
  SpqrCpuStorageHwReady SpqrOnceStorageAt SpqrOnceStorageInv
  spqrCpuStorageReadyAt_hw reaches_pure_4th exec_abi_call_norm spqr_once_call_unpacked_sym_ok
  gf16_mul2_unreduced_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Gf16Aux (
  gf16Mul2Atom gf16DivImplAtom Gf16Placement Gf16CodeCtx instSepPersistentGf16CodeCtx
  gf16Mul2ReadySpec gf16Mul2ReadySpec_frameX16 gf16Mul2ReadySpec_frameX30
  gf16Mul2InitSpec gf16Mul2InitSpec_frameX16 gf16Mul2InitSpec_frameX30
  gf16Mul2OnceInvSpec gf16Mul2OnceInvSpec_frameX16 gf16Mul2OnceInvSpec_frameX30
  resolveTarget_atom_16 resolveTarget_atom_8 reaches_pure_6th reaches_pure_mid6
  pack_storage_hw_ready perm_init_div drop_ro_u16_at perm_front1 reaches_exists_mid7
  lsr56_unred_eq' lsr32_unred_eq'
  gf16_mul2_u16_ready_atom_ok gf16_mul2_u16_init_atom_ok gf16_mul2_u16_atom_ok
)

export LibsignalBinary.Proofs.Spqr.Gf16Aux (
  gf16Mul2Atom gf16DivImplAtom Gf16Placement Gf16CodeCtx instSepPersistentGf16CodeCtx
)
export LibsignalBinary.Proofs.Spqr.Gf16Aux (
  gf16Mul2ReadySpec gf16Mul2ReadySpec_frameX16 gf16Mul2ReadySpec_frameX30
  gf16Mul2InitSpec gf16Mul2InitSpec_frameX16
)
export LibsignalBinary.Proofs.Spqr.Gf16Aux (
  gf16Mul2InitSpec_frameX30 gf16Mul2OnceInvSpec gf16Mul2OnceInvSpec_frameX16
  gf16Mul2OnceInvSpec_frameX30 gf16_mul2_u16_ready_atom_ok
)
export LibsignalBinary.Proofs.Spqr.Gf16Aux (
  gf16_mul2_u16_init_atom_ok gf16_mul2_u16_atom_ok
)

/-! ## 1. `GF16::div_impl` (`gf16DivImplAtom`) -/

/-- Fast-path AAPCS64 contract for `GF16::div_impl(self: &GF16, other: &GF16) -> GF16` when
`STORAGE` is `SpqrCpuStorageHwReady pl` (`flag = 1#8`). -/
@[expose] def gf16DivImplReadySpec (pl : LinkPlacement)
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = otherPtr⌝ ∗
    ptsToU16 selfPtr dqSelf self.value ∗
    ptsToU16 otherPtr dqOther other.value ∗
    SpqrCpuStorageHwReady pl
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 16 = (GF16.divImpl self other).value⌝ ∗
    ptsToU16 selfPtr dqSelf self.value ∗
    ptsToU16 otherPtr dqOther other.value ∗
    SpqrCpuStorageHwReady pl

theorem gf16DivImplReadySpec_frameX16 (pl : LinkPlacement)
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16) :
    (gf16DivImplReadySpec pl selfPtr otherPtr dqSelf dqOther self other).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem gf16DivImplReadySpec_frameX30 (pl : LinkPlacement)
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16) :
    (gf16DivImplReadySpec pl selfPtr otherPtr dqSelf dqOther self other).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- First-use AAPCS64 contract for `GF16::div_impl` transitioning `SpqrWritableInit pl` to
`SpqrCpuStorageHwReady pl` under `AT_HWCAP = 0x2319fb#64`. -/
@[expose] def gf16DivImplInitSpec (pl : LinkPlacement)
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := 176 + hwcapStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = otherPtr⌝ ∗
    ptsToU16 selfPtr dqSelf self.value ∗
    ptsToU16 otherPtr dqOther other.value ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    SpqrWritableInit pl ∗
    hwcapPre
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 16 = (GF16.divImpl self other).value⌝ ∗
    ptsToU16 selfPtr dqSelf self.value ∗
    ptsToU16 otherPtr dqOther other.value ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    SpqrCpuStorageHwReady pl ∗
    hwcapPost

/-- Unified AAPCS64 contract for `GF16::div_impl` on `SpqrOnceStorageInv pl` under
`AT_HWCAP = 0x2319fb#64`. -/
@[expose] def gf16DivImplOnceInvSpec (pl : LinkPlacement)
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 176 + hwcapStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = otherPtr⌝ ∗
    ptsToU16 selfPtr dqSelf self.value ∗
    ptsToU16 otherPtr dqOther other.value ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    SpqrOnceStorageInv pl ∗
    hwcapInv
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 16 = (GF16.divImpl self other).value⌝ ∗
    ptsToU16 selfPtr dqSelf self.value ∗
    ptsToU16 otherPtr dqOther other.value ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    SpqrCpuStorageHwReady pl ∗
    hwcapInv

theorem gf16DivImplOnceInvSpec_frameX16 (pl : LinkPlacement)
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (gf16DivImplOnceInvSpec pl selfPtr otherPtr dqSelf dqOther self other
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem gf16DivImplOnceInvSpec_frameX30 (pl : LinkPlacement)
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (gf16DivImplOnceInvSpec pl selfPtr otherPtr dqSelf dqOther self other
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem zext32_trunc16_eq (v : BitVec 16) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v))).truncate 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]

private theorem orr_wzr_zero16_eq :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))).truncate 16 = 0#16 := rfl

private theorem setWidth16_orr_wzr (x : BitVec 64) :
    BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 32 0#64) |||
      BitVec.setWidth 64 (BitVec.setWidth 32 x)) = BitVec.setWidth 16 x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk, show k < 64 by omega]

private theorem setWidth16_zext16 (v : BitVec 16) :
    BitVec.setWidth 16 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk]

private theorem setWidth16_zext32 (x : BitVec 64) :
    BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) = BitVec.setWidth 16 x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk, show k < 64 by omega]

private theorem setWidth16_pSq (p : BitVec 32) :
    let i1 := BitVec.setWidth 8 (p >>> 24)
    let v1 := p ^^^ (BitVec.setWidth 32 (reduceByteEntry i1) <<< 8)
    let i2 := BitVec.setWidth 8 (v1 >>> 16)
    BitVec.setWidth 16 (BitVec.setWidth 64 (reduceByteEntry i2) ^^^ BitVec.setWidth 64 v1) =
      CryptoVerification.LibsignalSpqrV1.reduce.polyReduce p := by
  dsimp only [CryptoVerification.LibsignalSpqrV1.reduce.polyReduce,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hk, show k < 32 by omega,
    show k < 64 by omega, decide_true, Bool.true_and]
  exact Bool.xor_comm _ _

private theorem divImplLoop_succ {n : Nat} {sq out s' o' : BitVec 16}
    (hs : s' = (mul2U16 sq sq out).1) (ho : o' = (mul2U16 sq sq out).2) :
    GF16.divImplLoop (n + 1) sq out = GF16.divImplLoop n s' o' := by
  dsimp only [GF16.divImplLoop]; rw [← hs, ← ho]

set_option maxHeartbeats 400000 in
theorem gf16_div_impl_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (hpl : Gf16Placement pl)
    (hctx : ctx ⊢ Gf16CodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr gf16DivImplAtom.id) ctx
      (gf16DivImplReadySpec pl selfPtr otherPtr dqSelf dqOther self other) := by
  have hcode : ctx ⊢ CodeAtomLoaded gf16DivImplAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hven_accel := hpl.ven_div_accel
  have hv0 := hpl.ven_div_0; have hv1 := hpl.ven_div_1; have hv2 := hpl.ven_div_2
  have hv3 := hpl.ven_div_3; have hv4 := hpl.ven_div_4; have hv5 := hpl.ven_div_5
  have hv6 := hpl.ven_div_6; have hv7 := hpl.ven_div_7; have hv8 := hpl.ven_div_8
  have hv9 := hpl.ven_div_9; have hv10 := hpl.ven_div_10; have hv11 := hpl.ven_div_11
  have hv12 := hpl.ven_div_12; have hv13 := hpl.ven_div_13; have hv14 := hpl.ven_div_14
  have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred
  have hmul2_ok := gf16_mul2_u16_ready_atom_ok (onExit := onExit) hpl hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [gf16DivImplReadySpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_
  subst hx0 hx1
  conv => arg 3; dsimp only [SpqrCpuStorageHwReady, SpqrCpuStorageReadyAt,
    VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
  refine reaches_pure_6th fun ⟨halign, hbnd⟩ => ?_
  have halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 :=
    storage_add16_align4 halign hbnd
  conv => arg 3; dsimp only [storageAtom, Carbon.ObjLink.ObjDataAtom.id]
  dsimp only [storageAtom, Carbon.ObjLink.ObjDataAtom.id] at halign4
  let pSq := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul other.value other.value
  sym_stack_alloc 48
  sym_steps to 0x1c
  rw [resolveTarget_atom_16]
  sym_steps to 0x44
  sym_call hunred_ok
  refine reaches_pure_4th fun ⟨hx0_u, _hx1_u⟩ => ?_
  rw [zext32_trunc16_eq other.value, orr_wzr_zero16_eq] at hx0_u
  rw [hx0_u]
  sym_steps to 0x58
  rw [lsr56_unred_eq' other.value other.value 0#16, lsr32_unred_eq' other.value other.value 0#16]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((pSq >>> 24).truncate 8)) ?_
  sym_steps to 0x60
  refine Reaches.mono_pre drop_ro_u16_at ?_
  rw [zext64_trunc32_xor pSq ((reduceByteEntry ((pSq >>> 24).truncate 8)).zeroExtend 32 <<< 8)]
  sym_steps to 0x64
  rw [ubfx16_x9_eq]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
    (((pSq ^^^ ((reduceByteEntry ((pSq >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
  sym_steps to 0x68
  refine Reaches.mono_pre drop_ro_u16_at ?_
  sym_steps to 0xc4
  sep_rw [pack_storage_hw_ready pl halign hbnd]
  refine Reaches.mono_pre perm_front1 ?_
  sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_0, hr1_0⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_1, hr1_1⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_2, hr1_2⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_3, hr1_3⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_4, hr1_4⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_5, hr1_5⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_6, hr1_6⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_7, hr1_7⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_8, hr1_8⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_9, hr1_9⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_10, hr1_10⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_11, hr1_11⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_12, hr1_12⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_13, hr1_13⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_14, hr1_14⟩ => ?_
  sym_steps
  sym_stack_free
  sym_ret
  simp only [BitVec.truncate_eq_setWidth, setWidth16_orr_wzr, setWidth16_zext16,
    setWidth16_zext32] at hr0_0 hr1_0 hr0_1 hr1_1 hr0_2 hr1_2 hr0_3 hr1_3
  simp only [BitVec.truncate_eq_setWidth, setWidth16_orr_wzr,
    setWidth16_zext32] at hr0_4 hr1_4 hr0_5 hr1_5 hr0_6 hr1_6 hr0_7 hr1_7
  simp only [BitVec.truncate_eq_setWidth, setWidth16_orr_wzr,
    setWidth16_zext32] at hr0_8 hr1_8 hr0_9 hr1_9 hr0_10 hr1_10 hr0_11 hr1_11
  simp only [BitVec.truncate_eq_setWidth, setWidth16_orr_wzr,
    setWidth16_zext32] at hr0_12 hr1_12 hr0_13 hr1_13 hr0_14 hr1_14 ⊢
  rw [setWidth16_pSq pSq] at hr0_0 hr1_0
  dsimp only [GF16.divImpl, GF16.mul, CryptoVerification.LibsignalSpqrV1.unaccelerated.mul]
  rw [divImplLoop_succ hr0_0 hr1_0, divImplLoop_succ hr0_1 hr1_1, divImplLoop_succ hr0_2 hr1_2,
      divImplLoop_succ hr0_3 hr1_3, divImplLoop_succ hr0_4 hr1_4, divImplLoop_succ hr0_5 hr1_5,
      divImplLoop_succ hr0_6 hr1_6, divImplLoop_succ hr0_7 hr1_7, divImplLoop_succ hr0_8 hr1_8,
      divImplLoop_succ hr0_9 hr1_9, divImplLoop_succ hr0_10 hr1_10, divImplLoop_succ hr0_11 hr1_11,
      divImplLoop_succ hr0_12 hr1_12, divImplLoop_succ hr0_13 hr1_13, divImplLoop_succ hr0_14 hr1_14]
  rfl

set_option maxHeartbeats 400000 in
theorem gf16_div_impl_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp)
    (hpl : Gf16Placement pl)
    (hctx : ctx ⊢ Gf16CodeCtx pl)
    (hdeps : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag
      0x2319fb#64 hwcapStackNeed hwcapPre hwcapPost) :
    AbiCallOk onExit (pl.atomAddr gf16DivImplAtom.id) ctx
      (gf16DivImplInitSpec pl selfPtr otherPtr dqSelf dqOther self other
        lseAddr dqLse lseFlag hwcapStackNeed hwcapPre hwcapPost) := by
  have hcode : ctx ⊢ CodeAtomLoaded gf16DivImplAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hven_accel := hpl.ven_div_accel
  have hven_once := hpl.ven_div_once
  have hv0 := hpl.ven_div_0; have hv1 := hpl.ven_div_1; have hv2 := hpl.ven_div_2
  have hv3 := hpl.ven_div_3; have hv4 := hpl.ven_div_4; have hv5 := hpl.ven_div_5
  have hv6 := hpl.ven_div_6; have hv7 := hpl.ven_div_7; have hv8 := hpl.ven_div_8
  have hv9 := hpl.ven_div_9; have hv10 := hpl.ven_div_10; have hv11 := hpl.ven_div_11
  have hv12 := hpl.ven_div_12; have hv13 := hpl.ven_div_13; have hv14 := hpl.ven_div_14
  have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred
  have hmul2_ok := gf16_mul2_u16_ready_atom_ok (onExit := onExit) hpl hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [gf16DivImplInitSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_
  subst hx0 hx1
  have hunpack := spqrWritableInit_unpack pl hpl.storage_align
  dsimp only at hunpack
  sep_rw [hunpack]
  refine Reaches.pure_left fun ⟨halign, hbnd⟩ => ?_
  refine Reaches.mono_pre perm_init_div ?_
  have halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 :=
    storage_add16_align4 halign hbnd
  conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE, storageAtom,
    Carbon.ObjLink.ObjDataAtom.id]
  dsimp only [storageAtom, Carbon.ObjLink.ObjDataAtom.id] at halign4
  let pSq := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul other.value other.value
  sym_stack_alloc 48
  sym_steps to 0x1c
  rw [resolveTarget_atom_16]
  sym_steps to 0x78
  rw [resolveTarget_atom_8]
  sym_steps to 0x9c
  have hx0_once : (pl.atomAddr storageAtom.id + 8#64) + 8#64 = pl.atomAddr storageAtom.id + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have honce_call := spqr_once_call_unpacked_sym_ok
    ((rb.sp - 48#64) + 8#64) (rb.sp - 48#64) lseAddr dqLse lseFlag
    0x2319fb#64 hwcapStackNeed hwcapPre hwcapPost hdeps
  have hpure_once :
      ((pl.atomAddr storageAtom.id + 8#64) + 8#64) = pl.atomAddr storageAtom.id + 16#64 ∧
        ((rb.sp - 48#64) + 8#64) = (rb.sp - 48#64) + 8#64 ∧
        pl.atomAddr forceVtableAtom.id = pl.atomAddr forceVtableAtom.id ∧
        (pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 :=
    ⟨hx0_once, rfl, rfl, halign, hbnd⟩
  have hstp_pair :
      ptsTo (rb.sp - 48#64) .full
        (leBytes64 (pl.atomAddr storageAtom.id + 8#64) ++ leBytes64 (rb.sp - 48#64)) =
      (ptsToU64 (rb.sp - 48#64) .full (pl.atomAddr storageAtom.id + 8#64) ∗
        ptsToU64 ((rb.sp - 48#64) + 8#64) .full (rb.sp - 48#64)) :=
    (LibsignalBinary.Proofs.Spqr.RawVecBase.ptsToU64_pair_eq _ _ _).symm
  sep_rw [Entails.of_eq hstp_pair]
  sym_call honce_call
  rw [spqrCpuStorageReadyAt_hw]
  conv => arg 3; dsimp only [SpqrCpuStorageHwReady, SpqrCpuStorageReadyAt,
    VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
  refine reaches_pure_mid6 fun ⟨_halign', _hbnd'⟩ => ?_
  sym_steps to 0x44
  sym_call hunred_ok
  refine reaches_pure_4th fun ⟨hx0_u, _hx1_u⟩ => ?_
  rw [zext32_trunc16_eq other.value, orr_wzr_zero16_eq] at hx0_u
  rw [hx0_u]
  sym_steps to 0x58
  rw [lsr56_unred_eq' other.value other.value 0#16, lsr32_unred_eq' other.value other.value 0#16]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((pSq >>> 24).truncate 8)) ?_
  sym_steps to 0x60
  refine Reaches.mono_pre drop_ro_u16_at ?_
  rw [zext64_trunc32_xor pSq ((reduceByteEntry ((pSq >>> 24).truncate 8)).zeroExtend 32 <<< 8)]
  sym_steps to 0x64
  rw [ubfx16_x9_eq]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
    (((pSq ^^^ ((reduceByteEntry ((pSq >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
  sym_steps to 0x68
  refine Reaches.mono_pre drop_ro_u16_at ?_
  sym_steps to 0xc4
  sep_rw [pack_storage_hw_ready pl halign hbnd]
  refine Reaches.mono_pre perm_front1 ?_
  sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_0, hr1_0⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_1, hr1_1⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_2, hr1_2⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_3, hr1_3⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_4, hr1_4⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_5, hr1_5⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_6, hr1_6⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_7, hr1_7⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_8, hr1_8⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_9, hr1_9⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_10, hr1_10⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_11, hr1_11⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_12, hr1_12⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_13, hr1_13⟩ => ?_
  sym_steps; sym_call hmul2_ok; refine reaches_pure_4th fun ⟨hr0_14, hr1_14⟩ => ?_
  sym_steps
  sep_rw [Entails.of_eq (LibsignalBinary.Proofs.Spqr.RawVecBase.ptsToU64_pair_eq (rb.sp - 48#64) 0#64 (rb.sp - 48#64))]
  refine Reaches.mono_pre perm_front1 ?_
  sym_stack_free
  sym_ret
  simp only [BitVec.truncate_eq_setWidth, setWidth16_orr_wzr, setWidth16_zext16,
    setWidth16_zext32] at hr0_0 hr1_0 hr0_1 hr1_1 hr0_2 hr1_2 hr0_3 hr1_3
  simp only [BitVec.truncate_eq_setWidth, setWidth16_orr_wzr,
    setWidth16_zext32] at hr0_4 hr1_4 hr0_5 hr1_5 hr0_6 hr1_6 hr0_7 hr1_7
  simp only [BitVec.truncate_eq_setWidth, setWidth16_orr_wzr,
    setWidth16_zext32] at hr0_8 hr1_8 hr0_9 hr1_9 hr0_10 hr1_10 hr0_11 hr1_11
  simp only [BitVec.truncate_eq_setWidth, setWidth16_orr_wzr,
    setWidth16_zext32] at hr0_12 hr1_12 hr0_13 hr1_13 hr0_14 hr1_14 ⊢
  rw [setWidth16_pSq pSq] at hr0_0 hr1_0
  dsimp only [GF16.divImpl, GF16.mul, CryptoVerification.LibsignalSpqrV1.unaccelerated.mul]
  rw [divImplLoop_succ hr0_0 hr1_0, divImplLoop_succ hr0_1 hr1_1, divImplLoop_succ hr0_2 hr1_2,
      divImplLoop_succ hr0_3 hr1_3, divImplLoop_succ hr0_4 hr1_4, divImplLoop_succ hr0_5 hr1_5,
      divImplLoop_succ hr0_6 hr1_6, divImplLoop_succ hr0_7 hr1_7, divImplLoop_succ hr0_8 hr1_8,
      divImplLoop_succ hr0_9 hr1_9, divImplLoop_succ hr0_10 hr1_10, divImplLoop_succ hr0_11 hr1_11,
      divImplLoop_succ hr0_12 hr1_12, divImplLoop_succ hr0_13 hr1_13, divImplLoop_succ hr0_14 hr1_14]
  rfl

theorem gf16_div_impl_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : Gf16Placement pl)
    (hctx : ctx ⊢ Gf16CodeCtx pl)
    (hdeps : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag
      0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.atomAddr gf16DivImplAtom.id) ctx
      (gf16DivImplOnceInvSpec pl selfPtr otherPtr dqSelf dqOther self other
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  have hinit := gf16_div_impl_init_atom_ok selfPtr otherPtr dqSelf dqOther self other
    lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hwcapInv hpl hctx hdeps
  have hready := gf16_div_impl_ready_atom_ok (onExit := onExit) selfPtr otherPtr dqSelf dqOther
    self other hpl hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [gf16DivImplOnceInvSpec, SpqrOnceStorageInv]
  refine reaches_exists_mid7 fun init => ?_
  cases init
  · dsimp only [SpqrOnceStorageAt]
    apply exec_abi_call_norm (R := ⌜True⌝) (176 + hwcapStackNeed) hinit hsp (Nat.le_refl _)
    · dsimp only [gf16DivImplInitSpec]; sep_frame
    · intro rb' hcs
      let rb_out : MachineRegs := { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }
      refine Reaches.mono_pre ?_ (Reaches.refl (onExit := onExit) (pc := rb.x30) _)
      refine Entails.trans ?_ (sepExists_intro _ rb_out)
      refine pure_sepConj_intro_left hcs ?_
      dsimp only [gf16DivImplInitSpec]; sep_frame
  · dsimp only [SpqrOnceStorageAt]
    apply exec_abi_call_norm (R := ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv)
      (176 + hwcapStackNeed) hready hsp (by dsimp [gf16DivImplReadySpec]; omega)
    · dsimp only [gf16DivImplReadySpec]; sep_perm
    · intro rb' hcs
      let rb_out : MachineRegs := { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }
      refine Reaches.mono_pre ?_ (Reaches.refl (onExit := onExit) (pc := rb.x30) _)
      refine Entails.trans ?_ (sepExists_intro _ rb_out)
      refine pure_sepConj_intro_left hcs ?_
      dsimp only [gf16DivImplReadySpec]; sep_perm

end LibsignalBinary.Proofs.Spqr.Gf16
