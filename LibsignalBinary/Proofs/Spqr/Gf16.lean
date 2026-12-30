/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Core.Pure
public import ProofLib.Arm64.Core.ObjUnit
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Aux -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Spqr.Gf16Reduce
import GeneratedLean.VDec.SpqrV5Gf16DivImplDecomp

/-!
# SPQR v1.6.0 `GF(2^16)` Arithmetic (`LibsignalBinary.Proofs.Spqr.Gf16`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for `GF16::div_impl` via ProofLib V5
(`SpqrV5Gf16DivImplDecomp`) on `SpqrCpuStorageHwReady pl`, `SpqrWritableInit pl`, and
`SpqrOnceStorageInv pl` under `AT_HWCAP = 0x2319fb#64` (`accelFlagByte 0x2319fb#64 = 1#8`),
and re-exports `Gf16Aux` (`mul2_u16`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Gf16

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 regsOwn StackBelow Reaches
  sepExists_intro pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right
  sepConj_assoc sepConj_comm pure_sepConj_elim_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16 mul2U16)
open CryptoVerification.LibsignalSpqrV1.reduce (reduceByteEntry polyReduce)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.CpuCheck (
  onceCallSym storageAtom initAtom forceVtableAtom
  SpqrCpuStorageReadyAt SpqrCpuInitDeps
  spqrWritableInit_unpack storage_add16_align4
)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (
  reduceBytesAtom roData_reduceBytes_entry uxtw1_idx_offset
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  gf16Mul2UnreducedAtom oncePanicLocAtom
  SpqrCpuStorageHwReady SpqrOnceStorageAt SpqrOnceStorageInv
  spqrCpuStorageReadyAt_hw exec_abi_call_norm
  spqrOnceCallUnpackedSpec spqr_once_call_unpacked_sym_ok
  mul2UnreducedOut gf16Mul2UnreducedSpec gf16_mul2_unreduced_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Gf16Aux (
  gf16Mul2Atom gf16DivImplAtom Gf16Placement Gf16CodeCtx instSepPersistentGf16CodeCtx
  gf16Mul2ReadySpec gf16Mul2ReadySpec_frameX16 gf16Mul2ReadySpec_frameX30
  gf16Mul2InitSpec gf16Mul2InitSpec_frameX16 gf16Mul2InitSpec_frameX30
  gf16Mul2OnceInvSpec gf16Mul2OnceInvSpec_frameX16 gf16Mul2OnceInvSpec_frameX30
  pack_storage_hw_ready reaches_exists_mid7 lsr56_unred_eq' lsr32_unred_eq'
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

/-! ## 1. `GF16::div_impl` (`gf16DivImplAtom`) Public Specifications -/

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
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (gf16DivImplOnceInvSpec pl selfPtr otherPtr dqSelf dqOther self other
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem gf16DivImplOnceInvSpec_frameX30 (pl : LinkPlacement)
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (gf16DivImplOnceInvSpec pl selfPtr otherPtr dqSelf dqOther self other
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Private ProofLib V5 Certificate & Helpers -/

section V5Proof

open ProofLib.V4 (CallConvId SymId V4CallSpec V4Fn Val wpOps wpBlockTerm)
open ProofLib.V4.Tactics (wpOps_assert_erased)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64AtomHints Arm64Loc Arm64AbiLowerSoundTermNoTpidrWith
  FrameChunksAbLayout AtomLiveVeneersLoaded arm64V4Arch checkArm64Atom fnUsesTlsBase
  atomLiveVeneersLoaded_of_relocs arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (
  aapcs64GprVals matchGprList Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_gpr arm64NoTpidrWith_mono_stackNeed
)
open GeneratedLean.VDec.SpqrV5Gf16DivImplDecomp (
  spqrGf16DivImpl_cc spqrGf16DivImpl_ccTable spqrGf16DivImpl_hints spqrGf16DivImpl_l1
)

/-- Dead-block-4 variant of `spqrGf16DivImpl_hints` (block 4 at `+0xb8` is the unaccelerated
    fallback never entered under `AT_HWCAP = 0x2319fb#64`, so `Gf16Placement` omits its veneer). -/
private def divHintsLive : Arm64AtomHints :=
  { spqrGf16DivImpl_hints with
    blocks := spqrGf16DivImpl_hints.blocks.map fun b =>
      if b.off == 0xb8 then { b with dead := true } else b }

/-- Dead-block-4 variant of `spqrGf16DivImpl_l1`. -/
private def divL1Live : V4Fn :=
  { spqrGf16DivImpl_l1 with
    blocks := spqrGf16DivImpl_l1.blocks.set 4
      { params := [(.int .w64), (.int .w64), (.int .w64)], ops := [], term := .unreachable } }

/-- Raised L2 `V4Fn` for `divL1Live`. -/
private def divL2Live : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased divL1Live ProofLib.V4.L2.L2Hints.default

private theorem div_atom_live_ok :
    checkArm64Atom gf16DivImplAtom spqrGf16DivImpl_ccTable divHintsLive divL1Live = true := by
  decide +kernel

private theorem div_noTls : fnUsesTlsBase divL1Live = false := by
  decide +kernel

private def divLiveCallOffs : List Nat :=
  [0x44, 0x9c, 0xc4, 0xd0, 0xdc, 0xe8, 0xf4, 0x100, 0x10c, 0x118, 0x124, 0x130, 0x13c, 0x148,
   0x154, 0x160, 0x16c]

private theorem div_relocs_live_mem :
    (gf16DivImplAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !(divHintsLive.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) ||
      divLiveCallOffs.contains r.offset) = true := by
  decide +kernel

private theorem div_live_veneers_loaded {pl : LinkPlacement} (hpl : Gf16Placement pl) :
    emp ⊢ AtomLiveVeneersLoaded gf16DivImplAtom divHintsLive pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hall := List.all_eq_true.mp div_relocs_live_mem r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  have hl : (divHintsLive.blocks.any fun b =>
      !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hl, Bool.not_true, Bool.false_or] at hall
  have hmem : r.offset ∈ divLiveCallOffs := List.contains_iff_mem.mp hall
  simp only [divLiveCallOffs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_div_accel
  · exact hpl.ven_div_once
  · exact hpl.ven_div_0
  · exact hpl.ven_div_1
  · exact hpl.ven_div_2
  · exact hpl.ven_div_3
  · exact hpl.ven_div_4
  · exact hpl.ven_div_5
  · exact hpl.ven_div_6
  · exact hpl.ven_div_7
  · exact hpl.ven_div_8
  · exact hpl.ven_div_9
  · exact hpl.ven_div_10
  · exact hpl.ven_div_11
  · exact hpl.ven_div_12
  · exact hpl.ven_div_13
  · exact hpl.ven_div_14

private def divSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr storageAtom.id + 16#64
  | 1 => pl.atomAddr storageAtom.id
  | 2 => pl.atomAddr gf16Mul2UnreducedAtom.id
  | 3 => pl.atomAddr reduceBytesAtom.id
  | 4 => pl.atomAddr storageAtom.id + 8#64
  | 5 => pl.atomAddr forceVtableAtom.id
  | 6 => pl.atomAddr oncePanicLocAtom.id
  | 7 => pl.symAddr onceCallSym
  | 8 => pl.atomAddr LibsignalBinary.Generated.Spqr.rNvNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf13unaccelerated3mulAtomId
  | 9 => pl.atomAddr gf16Mul2Atom.id
  | 10 => pl.atomAddr gf16DivImplAtom.id
  | _ => 0#64

private def divProg : MidProg :=
  MidProg.add MidProg.empty 10 {
    cc := 0
    fn := divL2Live
    abPred := FrameChunksAbLayout divHintsLive.frameSize divHintsLive.chunks
  }

private def unredV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 2 (fun _ => emp) fun xs rs =>
    match xs, rs with
    | [a, b1, b2], [r0, r1] =>
      ⌜r0 = mul2UnreducedOut (a.truncate 16) (b1.truncate 16) (b2.truncate 16) ∧ r1 = 0#64⌝
    | _, _ => ⌜False⌝

private def mul2V4Spec (pl : LinkPlacement) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 2 (fun _ => SpqrCpuStorageHwReady pl) fun xs rs =>
    match xs, rs with
    | [a, b1, b2], [r0, r1] =>
      let res := mul2U16 (a.truncate 16) (b1.truncate 16) (b2.truncate 16)
      ⌜r0.truncate 16 = res.1 ∧ r1.truncate 16 = res.2⌝ ∗ SpqrCpuStorageHwReady pl
    | _, _ => ⌜False⌝

private def onceCallV4Spec (pl : LinkPlacement) (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (hwcapPre hwcapPost : SepProp) (optSlotPtr : BitVec 64) :
    V4CallSpec SepProp :=
  mkV4GprSpec 2 5 0
    (fun xs =>
      match xs with
      | [x0, _, x2, x3, _] =>
        let base := pl.atomAddr storageAtom.id
        ⌜x0 = base + 16#64 ∧ x2 = optSlotPtr + 8#64 ∧ x3 = pl.atomAddr forceVtableAtom.id ∧
          base.toNat % 8 = 0 ∧ base.toNat + 24 ≤ 2 ^ 48⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗
        ptsToU64 (optSlotPtr + 8#64) .full optSlotPtr ∗
        ptsToU64 optSlotPtr .full (base + 8#64) ∗
        ptsToU8 base .full 0xff#8 ∗
        ptsTo (base + 1#64) .full (List.replicate 7 0#8) ∗
        ptsToU64 (base + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (base + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
        ptsTo (base + 20#64) .full (List.replicate 4 0#8) ∗
        hwcapPre
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 (optSlotPtr + 8#64) .full optSlotPtr ∗
      ptsToU64 optSlotPtr .full 0#64 ∗
      SpqrCpuStorageHwReady pl ∗
      hwcapPost)

private def divBaseExt (pl : LinkPlacement) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (divSymAddr pl) spqrGf16DivImpl_ccTable
  (e0.withCall 2 1 unredV4Spec).withCall 9 1 (mul2V4Spec pl)

private def divInitExt (pl : LinkPlacement) (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (hwcapPre hwcapPost : SepProp) : Arm64EnvCtx :=
  (divBaseExt pl).withCallFam 7 2 (onceCallV4Spec pl lseAddr dqLse lseFlag hwcapPre hwcapPost)

private theorem entails_pure_2nd {P : Prop} {A B C : SepProp}
    (h : P → (A ∗ B) ⊢ C) : (A ∗ ⌜P⌝ ∗ B) ⊢ C := by
  rw [← sepConj_assoc, sepConj_comm A ⌜P⌝, sepConj_assoc]
  exact pure_sepConj_elim_left h

private theorem entails_pure_4th {P : Prop} {A B C D E : SepProp}
    (h : P → (A ∗ B ∗ C ∗ D) ⊢ E) : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ D) ⊢ E := by
  refine Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ D) ⊢ (⌜P⌝ ∗ A ∗ B ∗ C ∗ D))
    (pure_sepConj_elim_left h)

private theorem div_align4_and3 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    (a &&& 3#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change a.toNat &&& 3 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod a.toNat 2]
  exact h

private theorem setWidth16_zext32 (x : BitVec 64) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = x.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]

private theorem setWidth16_zext16 (v : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

private theorem trunc32_zext64_32 (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

private theorem div_reduce_idx2_eq (p : BitVec 32) :
    let i1 := (p >>> 24).truncate 8
    let v1 := p ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1) <<< 8)
    BitVec.zeroExtend 64 ((v1 >>> 16) &&& 255#32) =
      BitVec.zeroExtend 64 ((v1 >>> 16).truncate 8) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have h255 : 255 % 2 ^ 32 = 255 := by decide
  rw [h255, Nat.and_two_pow_sub_one_eq_mod _ 8]

private theorem div_reduce_final_eq (p : BitVec 32) :
    let i1 := (p >>> 24).truncate 8
    let v1 := p ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1) <<< 8)
    let i2 := (v1 >>> 16).truncate 8
    BitVec.truncate 16 (BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 (reduceByteEntry i2) ^^^ v1)) = polyReduce p := by
  dsimp only [polyReduce, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hk, show k < 32 by omega,
    show k < 64 by omega, decide_true, Bool.true_and]
  exact Bool.xor_comm _ _

private theorem divImplLoop_succ {n : Nat} {sq out s' o' : BitVec 16}
    (hs : s' = (mul2U16 sq sq out).1) (ho : o' = (mul2U16 sq sq out).2) :
    GF16.divImplLoop (n + 1) sq out = GF16.divImplLoop n s' o' := by
  dsimp only [GF16.divImplLoop]; rw [← hs, ← ho]

private theorem div_lowerSound_aux {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    {ext : Arm64EnvCtx} (stackOf : SymId → Nat) (maxCalleeStack : Nat)
    (hpl : Gf16Placement pl)
    (hcode : ctx ⊢ CodeAtomLoaded gf16DivImplAtom pl)
    (hExtSym : ext.symAddr = divSymAddr pl)
    (hStackLe : ∀ d ∈ divHintsLive.callees, stackOf d.sym ≤ maxCalleeStack)
    (hSound : ∀ (s : SymId) (cId : CallConvId) (c : ProofLib.V4.CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (sp : V4CallSpec SepProp),
      spqrGf16DivImpl_ccTable.lookup cId = some c →
      ProofLib.Arm64.V4.callConvToCallSig? c (stackOf s) .sysv = some sig →
      ext.calls s cId sp →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (divSymAddr pl s)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr gf16DivImplAtom.id) ctx ext
      spqrGf16DivImpl_cc (divHintsLive.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout divHintsLive.frameSize divHintsLive.chunks) divL2Live := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded gf16DivImplAtom divHintsLive pl := by
    have hv := div_live_veneers_loaded hpl; sep_apply hv; sep_cancel
  refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := divL2Live) (fnLo := divL1Live)
    (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers divL1Live
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)) ?_
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit gf16DivImplAtom pl ctx
    spqrGf16DivImpl_ccTable spqrGf16DivImpl_cc divHintsLive divL1Live ext maxCalleeStack
    (fun d => stackOf d.sym) rfl (fun _ h => h) div_noTls hcode hVen div_atom_live_ok hStackLe
    ?_ (hDataRefs := ?_) (hSyms := ?_)
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    have hTarget : pl.isUndefWeakTarget desc.target = false ∧
        pl.resolveTarget desc.target desc.addend = divSymAddr pl desc.sym ∧ desc.flavor = .sysv := by
      simp only [divHintsLive, spqrGf16DivImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨rfl, by simp [divSymAddr, LinkPlacement.resolveTarget, gf16Mul2UnreducedAtom]; rfl, rfl⟩
      · exact ⟨rfl, by simp [divSymAddr, LinkPlacement.resolveTarget, onceCallSym], rfl⟩
      · exact ⟨rfl, by simp [divSymAddr, LinkPlacement.resolveTarget], rfl⟩
      · exact ⟨rfl, by simp [divSymAddr, LinkPlacement.resolveTarget, gf16Mul2Atom]; rfl, rfl⟩
    refine ⟨hTarget.1, ?_⟩
    rw [hTarget.2.1]; rw [hTarget.2.2] at hsig
    exact hSound desc.sym desc.ccId calleeCc sig spec hcc hsig hcall
  · intro desc hmem
    simp only [divHintsLive, spqrGf16DivImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simp [hExtSym, divSymAddr, LinkPlacement.resolveTarget, storageAtom]; rfl
  · intro desc hmem
    simp only [divHintsLive, spqrGf16DivImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · simp [hExtSym, divSymAddr, LinkPlacement.resolveTarget, storageAtom]; rfl
    · simp [hExtSym, divSymAddr, LinkPlacement.resolveTarget, reduceBytesAtom]; rfl
    · simp [hExtSym, divSymAddr, LinkPlacement.resolveTarget, storageAtom]; rfl
    · simp [hExtSym, divSymAddr, LinkPlacement.resolveTarget, forceVtableAtom]; rfl
    · simp [hExtSym, divSymAddr, LinkPlacement.resolveTarget, oncePanicLocAtom]; rfl

private theorem divBaseExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (stackOf : SymId → Nat) (hpl : Gf16Placement pl) (hctx : ctx ⊢ Gf16CodeCtx pl)
    (hpmull : ctx ⊢ AtomSep.cpuPmull)
    (hSt9 : 64 ≤ stackOf 9) :
    Arm64ExtSound onExit ctx (divBaseExt pl) stackOf .sysv := by
  have hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred hpmull
  have hmul2_ok := gf16_mul2_u16_ready_atom_ok (onExit := onExit) hpl hctx
  unfold divBaseExt
  refine arm64ExtSound_withCall_abiCallOk_gpr
    (arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty (divSymAddr pl) spqrGf16DivImpl_ccTable stackOf)
      (nArgs := 3) (nRets := 2) rfl (Nat.zero_le _)
      (fun _ => by dsimp only [gf16Mul2UnreducedSpec]; sep_cancel)
      (fun _ _ => by dsimp only [gf16Mul2UnreducedSpec, aapcs64GprVals]; exact Entails.refl _)
      hunred_ok)
    (nArgs := 3) (nRets := 2) rfl hSt9
    (fun _ => by dsimp only [gf16Mul2ReadySpec]; exact Entails.refl _)
    (fun _ _ => by dsimp only [gf16Mul2ReadySpec, aapcs64GprVals]; exact Entails.refl _)
    hmul2_ok

private theorem step_mul2_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {a b1 b2 : BitVec 64} {F : SepProp}
    (hCall : arm64V4Arch.hasCall ext 9 1 (mul2V4Spec pl))
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 a, .int .w64 b1, .int .w64 b2])
    (hCont : ∀ s' o' : BitVec 64,
      s'.truncate 16 = (mul2U16 (a.truncate 16) (b1.truncate 16) (b2.truncate 16)).1 →
      o'.truncate 16 = (mul2U16 (a.truncate 16) (b1.truncate 16) (b2.truncate 16)).2 →
      (F ∗ SpqrCpuStorageHwReady pl) ⊢
        wpOps (progArch arm64V4Arch .erased divProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.int .w64 o' :: .int .w64 s' :: env) k) :
    (F ∗ SpqrCpuStorageHwReady pl) ⊢
      wpOps (progArch arm64V4Arch .erased divProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 9 1 argVars :: rest) env k := by
  refine ProofLib.Core.V5.wpProgOps_call_ext (P := divProg) rfl hCall (F := F) (by
    rw [hArgs]
    change (F ∗ SpqrCpuStorageHwReady pl) ⊢ (SpqrCpuStorageHwReady pl ∗ F)
    exact Entails.of_eq (sepConj_comm _ _)) ?_
  intro rets; rw [hArgs]
  rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
  · change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
  · cases r0 with
    | int w _ => cases w <;> (change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim)
    | _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
  · cases r0 with
    | int w0 s' =>
      cases w0 <;> try (change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim)
      cases r1 with
      | int w1 o' =>
        cases w1 <;> try (change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim)
        change ((⌜s'.truncate 16 = (mul2U16 (a.truncate 16) (b1.truncate 16) (b2.truncate 16)).1 ∧
            o'.truncate 16 = (mul2U16 (a.truncate 16) (b1.truncate 16) (b2.truncate 16)).2⌝ ∗
          SpqrCpuStorageHwReady pl) ∗ F) ⊢ _
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hs, ho⟩ => ?_
        rw [sepConj_comm]; exact hCont s' o' hs ho
      | _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
    | _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
  · cases r0 with
    | int w0 _ =>
      cases w0 <;> try (change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim)
      cases r1 with
      | int w1 _ => cases w1 <;> (change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim)
      | _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
    | _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim

private theorem step_once_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp}
    {lseAddr optSlotPtr x0 x1 x2 x3 x4 : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8}
    {hwcapPre hwcapPost Pre F : SepProp}
    (hCall : arm64V4Arch.hasCall ext 7 2
      (onceCallV4Spec pl lseAddr dqLse lseFlag hwcapPre hwcapPost optSlotPtr))
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4])
    (hPure :
      let base := pl.atomAddr storageAtom.id
      x0 = base + 16#64 ∧ x2 = optSlotPtr + 8#64 ∧ x3 = pl.atomAddr forceVtableAtom.id ∧
        base.toNat % 8 = 0 ∧ base.toNat + 24 ≤ 2 ^ 48)
    (hPre : Pre ⊢
      (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (optSlotPtr + 8#64) .full optSlotPtr ∗
        ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
        ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
        ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full
          VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
        ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
        hwcapPre) ∗ F)
    (hCont :
      (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 (optSlotPtr + 8#64) .full optSlotPtr ∗
        ptsToU64 optSlotPtr .full 0#64 ∗ SpqrCpuStorageHwReady pl ∗ hwcapPost) ∗ F ⊢
        wpOps (progArch arm64V4Arch .erased divProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢
      wpOps (progArch arm64V4Arch .erased divProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 7 2 argVars :: rest) env k := by
  refine ProofLib.Core.V5.wpProgOps_call_ext (P := divProg) rfl hCall (F := F) (by
    rw [hArgs]
    change Pre ⊢ ((⌜_⌝ ∗ _) ∗ F)
    exact Entails.trans hPre (sepConj_mono_left _ (pure_sepConj_intro_left hPure (Entails.refl _)))) ?_
  intro rets; rw [hArgs]
  rcases rets with _ | ⟨_, _⟩
  · exact hCont
  · change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim

/-- Shared Block 2 → Block 5 → Return V5 proof (reused by both `ready` and `init`). -/
private theorem div_block2_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {selfPtr otherPtr v0 v1 : BitVec 64} {dqSelf dqOther : Dfrac} {self other : GF16}
    {R : SepProp} {post tailPost : List Val → SepProp}
    (hv0 : v0.truncate 16 = other.value)
    (hv1 : v1.truncate 16 = other.value)
    (hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl)
    (hSym3 : ext.symAddr 3 = pl.atomAddr reduceBytesAtom.id)
    (hCallUnred : arm64V4Arch.hasCall ext 2 1 unredV4Spec)
    (hCallMul2 : arm64V4Arch.hasCall ext 9 1 (mul2V4Spec pl))
    (hPost : ∀ r0 : BitVec 64, r0.truncate 16 = (GF16.divImpl self other).value →
      (ctx ∗ ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗
        SpqrCpuStorageHwReady pl ∗ R) ⊢ post [.int .w64 r0]) :
    (ctx ∗ ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗
      SpqrCpuStorageHwReady pl ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased divProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } divL2Live ab post tailPost (fun o _ => onExit o) 2
        [.int .w64 v0, .int .w64 v1, .int .w64 selfPtr] := by
  let pSq := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul other.value other.value
  let i1 := (pSq >>> 24).truncate 8
  let v1p := pSq ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1) <<< 8)
  let i2 := (v1p >>> 16).truncate 8
  have hlu1 : ctx ⊢ ptsToU16 (pl.atomAddr reduceBytesAtom.id + (BitVec.zeroExtend 64 i1 <<< 1))
      .discarded (reduceByteEntry i1) := by
    rw [← uxtw1_idx_offset i1]; exact Entails.trans hroRed (roData_reduceBytes_entry pl i1)
  have hlu2 : ctx ⊢ ptsToU16 (pl.atomAddr reduceBytesAtom.id + (BitVec.zeroExtend 64 i2 <<< 1))
      .discarded (reduceByteEntry i2) := by
    rw [← uxtw1_idx_offset i2]; exact Entails.trans hroRed (roData_reduceBytes_entry pl i2)
  have hdup : (ctx ∗ ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗
      SpqrCpuStorageHwReady pl ∗ R) ⊢
      (ctx ∗
        ptsToU16 (pl.atomAddr reduceBytesAtom.id + (BitVec.zeroExtend 64 i1 <<< 1))
          .discarded (reduceByteEntry i1) ∗
        ptsToU16 (pl.atomAddr reduceBytesAtom.id + (BitVec.zeroExtend 64 i2 <<< 1))
          .discarded (reduceByteEntry i2) ∗
        ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗
        SpqrCpuStorageHwReady pl ∗ R) := by
    have h1 : ctx ⊢ (ctx ∗
        ptsToU16 (pl.atomAddr reduceBytesAtom.id + (BitVec.zeroExtend 64 i1 <<< 1))
          .discarded (reduceByteEntry i1) ∗
        ptsToU16 (pl.atomAddr reduceBytesAtom.id + (BitVec.zeroExtend 64 i2 <<< 1))
          .discarded (reduceByteEntry i2)) :=
      Entails.trans (by sep_cancel : ctx ⊢ (ctx ∗ ctx ∗ ctx))
        (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hlu1) (sepConj_mono_right _ hlu2)))
    sep_apply h1; sep_perm
  refine Entails.trans hdup ?_
  prog_enter
  prog_steps_block
  prog_ext_call! hCallUnred => (r0, r1)
  refine pure_sepConj_elim_left fun ⟨hr0, _⟩ => ?_
  rw [hv0, hv1, show BitVec.truncate 16 0#64 = 0#16 from rfl] at hr0
  subst hr0
  prog_steps_block
  have hSym3' : (progArch arm64V4Arch .erased divProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext 3 =
      pl.atomAddr reduceBytesAtom.id := hSym3
  rw [hSym3', lsr56_unred_eq' other.value other.value 0#16]
  prog_load
  prog_steps_block
  rw [lsr32_unred_eq' other.value other.value 0#16, trunc32_zext64_32 pSq, div_reduce_idx2_eq pSq]
  prog_load
  prog_steps_block
  refine Entails.trans (by sep_cancel : _ ⊢
    ((ctx ∗ ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗ R) ∗
      SpqrCpuStorageHwReady pl)) ?_
  prog_enter
  prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s0 o0 hs0 ho0 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s1 o1 hs1 ho1 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s2 o2 hs2 ho2 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s3 o3 hs3 ho3 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s4 o4 hs4 ho4 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s5 o5 hs5 ho5 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s6 o6 hs6 ho6 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s7 o7 hs7 ho7 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s8 o8 hs8 ho8 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s9 o9 hs9 ho9 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s10 o10 hs10 ho10 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s11 o11 hs11 ho11 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s12 o12 hs12 ho12 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s13 o13 hs13 ho13 => ?_; prog_steps_block
  refine step_mul2_call hCallMul2 rfl fun s14 o14 hs14 ho14 => ?_; prog_steps_block
  have hres : (BitVec.zeroExtend 64 (BitVec.truncate 32 o14)).truncate 16 =
      (GF16.divImpl self other).value := by
    dsimp only [i1, v1p, i2] at hs0 ho0
    rw [div_reduce_final_eq pSq, setWidth16_zext16] at hs0 ho0
    dsimp only [pSq] at hs0 ho0
    simp only [setWidth16_zext32] at hs1 ho1 hs2 ho2 hs3 ho3 hs4 ho4 hs5 ho5 hs6 ho6 hs7 ho7 hs8 ho8 hs9 ho9 hs10 ho10 hs11 ho11 hs12 ho12 hs13 ho13 hs14 ho14 ⊢
    dsimp only [GF16.divImpl, GF16.mul, CryptoVerification.LibsignalSpqrV1.unaccelerated.mul]
    rw [divImplLoop_succ hs0 ho0, divImplLoop_succ hs1 ho1, divImplLoop_succ hs2 ho2,
        divImplLoop_succ hs3 ho3, divImplLoop_succ hs4 ho4, divImplLoop_succ hs5 ho5,
        divImplLoop_succ hs6 ho6, divImplLoop_succ hs7 ho7, divImplLoop_succ hs8 ho8,
        divImplLoop_succ hs9 ho9, divImplLoop_succ hs10 ho10, divImplLoop_succ hs11 ho11,
        divImplLoop_succ hs12 ho12, divImplLoop_succ hs13 ho13, divImplLoop_succ hs14 ho14]
    rfl
  refine Entails.trans ?_ (hPost _ hres)
  sep_perm

/-! ## 3. Exported `AbiCallOk` Theorems -/

theorem gf16_div_impl_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac) (self other : GF16)
    (hpl : Gf16Placement pl)
    (hctx : ctx ⊢ Gf16CodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr gf16DivImplAtom.id) ctx
      (gf16DivImplReadySpec pl selfPtr otherPtr dqSelf dqOther self other) := by
  let ctx' : SepProp := ctx ∗ AtomSep.cpuPmull
  have hctx' : ctx' ⊢ Gf16CodeCtx pl :=
    Entails.trans (AtomSep.sepConj_elim_left _ _) hctx
  have hpmull' : ctx' ⊢ AtomSep.cpuPmull := AtomSep.sepConj_elim_right _ _
  have h_ctx' : AbiCallOk onExit (pl.atomAddr gf16DivImplAtom.id) ctx'
      (gf16DivImplReadySpec pl selfPtr otherPtr dqSelf dqOther self other) := by
    have hcode : ctx' ⊢ CodeAtomLoaded gf16DivImplAtom pl :=
      Entails.trans hctx' (by unfold Gf16CodeCtx; sep_cancel)
    have hroRed : ctx' ⊢ RODataAtomLoaded reduceBytesAtom pl :=
      Entails.trans hctx' (by unfold Gf16CodeCtx; sep_cancel)
    let stackOf : SymId → Nat := fun s => if s == 10 then 112 else if s == 9 then 64 else 0
    have hExtSound := divBaseExt_sound (onExit := onExit) stackOf hpl hctx' hpmull' (by decide)
    have hLinked : Arm64ProgLinked onExit ctx' divProg (divBaseExt pl) stackOf .sysv :=
      (arm64ProgLinked_empty hExtSound).add (cc := spqrGf16DivImpl_cc) rfl fun envCtx hSym _ _ hCalls =>
        div_lowerSound_aux stackOf 64 hpl hcode hSym
          (by intro d hd; simp [divHintsLive, spqrGf16DivImpl_hints] at hd; rcases hd with rfl | rfl | rfl | rfl <;> decide)
          hCalls
    refine abiCallOk_of_wpProgCall_gpr hLinked (tp := 0#64) (sym := 10) (ccId := 0)
      (nArgs := 2) (nRets := 1) rfl (Nat.le_refl 112)
      (fun xs => match xs with
        | [a0, a1] =>
          ⌜a0 = selfPtr ∧ a1 = otherPtr⌝ ∗ ptsToU16 selfPtr dqSelf self.value ∗
          ptsToU16 otherPtr dqOther other.value ∗ SpqrCpuStorageHwReady pl
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] =>
          ⌜r0.truncate 16 = (GF16.divImpl self other).value⌝ ∗ ptsToU16 selfPtr dqSelf self.value ∗
          ptsToU16 otherPtr dqOther other.value ∗ SpqrCpuStorageHwReady pl
        | _ => ⌜False⌝)
      (fun _ => by dsimp only [gf16DivImplReadySpec, aapcs64GprVals]; exact Entails.refl _)
      (fun _ _ => by dsimp only [gf16DivImplReadySpec, aapcs64GprVals]; exact Entails.refl _) ?_
    intro xs hlen
    match xs with
    | [a0, a1] =>
      dsimp only
      refine entails_pure_2nd fun ⟨h0, h1⟩ => ?_
      subst a0; subst a1
      rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
        CpuCheck.spqrCpuStorageReadyAt_one_eq]
      dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
      refine entails_pure_4th fun ⟨halign, hbnd⟩ => ?_
      have halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 :=
        storage_add16_align4 halign hbnd
      prog_inline; intro ab _
      prog_enter; prog_pure_n 1; prog_load; prog_pure_n 5
      refine wpOps_assert_erased (A := progArch arm64V4Arch .erased divProg (divBaseExt pl)
        { tlsBase := 0#64 } (fun o _ => onExit o)) ?_ ?_
      · change ((divSymAddr pl 0 &&& 3#64) == 0#64) = true
        simp [divSymAddr, div_align4_and3 halign4]
      prog_steps_block; prog_enter; prog_steps_block
      have hpack := pack_storage_hw_ready pl halign hbnd
      refine Entails.trans (by sep_apply hpack; sep_perm :
        _ ⊢ (ctx' ∗ ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗
          SpqrCpuStorageHwReady pl ∗
          ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep divL2Live.allocas ab)) ?_
      refine div_block2_to_ret
        (selfPtr := selfPtr) (otherPtr := otherPtr) (dqSelf := dqSelf) (dqOther := dqOther)
        (self := self) (other := other)
        (by rw [setWidth16_zext32, setWidth16_zext16])
        (by rw [setWidth16_zext32, setWidth16_zext16])
        hroRed rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl, rfl⟩) fun r0 hr0 => ?_
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [matchGprList]
      change _ ⊢ (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep divL2Live.allocas ab ∗
        (⌜r0.truncate 16 = (GF16.divImpl self other).value⌝ ∗
          ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗
          SpqrCpuStorageHwReady pl))
      sep_cancel
  intro rb cap hsp hcap
  refine Reaches.mono_pre (P' := ctx' ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (gf16DivImplReadySpec pl selfPtr otherPtr dqSelf dqOther self other).pre rb) ?_
    (h_ctx' rb cap hsp hcap)
  dsimp only [ctx', gf16DivImplReadySpec]
  have hpm := CpuCheck.spqrCpuStorageReadyAt_one_pmull pl
  sep_apply hpm
  sep_perm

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
  have hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  let stackOf : SymId → Nat := fun s =>
    if s == 10 then 176 + hwcapStackNeed
    else if s == 7 then 128 + hwcapStackNeed
    else if s == 9 then 64 else 0
  have hBaseSound := divBaseExt_sound (onExit := onExit) stackOf hpl hctx (hdeps.pmull_ok rfl)
    (by dsimp [stackOf]; omega)
  have hExtSound : Arm64ExtSound onExit ctx
      (divInitExt pl lseAddr dqLse lseFlag hwcapPre hwcapPost) stackOf .sysv := by
    unfold divInitExt
    refine arm64ExtSound_withCallFam_abiCallOk_gpr hBaseSound
      (nArgs := 5) (nRets := 0) rfl (fun _ => Nat.le_refl _)
      (fun _ _ => by dsimp only [spqrOnceCallUnpackedSpec, aapcs64GprVals]; exact Entails.refl _)
      (fun _ _ _ => by
        dsimp only [spqrOnceCallUnpackedSpec, aapcs64GprVals]
        rw [spqrCpuStorageReadyAt_hw]; exact Entails.refl _)
      (fun optSlotPtr => spqr_once_call_unpacked_sym_ok (optSlotPtr + 8#64) optSlotPtr
        lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapPre hwcapPost hdeps)
  have hLinked : Arm64ProgLinked onExit ctx divProg
      (divInitExt pl lseAddr dqLse lseFlag hwcapPre hwcapPost) stackOf .sysv :=
    (arm64ProgLinked_empty hExtSound).add (cc := spqrGf16DivImpl_cc) rfl fun envCtx hSym _ _ hCalls =>
      arm64NoTpidrWith_mono_stackNeed
        (by change 48 + (128 + hwcapStackNeed) ≤ 176 + hwcapStackNeed; omega)
        (div_lowerSound_aux stackOf (128 + hwcapStackNeed) hpl hcode hSym
          (by intro d hd; simp [divHintsLive, spqrGf16DivImpl_hints] at hd; rcases hd with rfl | rfl | rfl | rfl <;> (dsimp [stackOf]; omega))
          hCalls)
  refine abiCallOk_of_wpProgCall_gpr hLinked (tp := 0#64) (sym := 10) (ccId := 0)
    (nArgs := 2) (nRets := 1) rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = selfPtr ∧ a1 = otherPtr⌝ ∗ ptsToU16 selfPtr dqSelf self.value ∗
        ptsToU16 otherPtr dqOther other.value ∗ ptsToU8 lseAddr dqLse lseFlag ∗
        SpqrWritableInit pl ∗ hwcapPre
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ⌜r0.truncate 16 = (GF16.divImpl self other).value⌝ ∗ ptsToU16 selfPtr dqSelf self.value ∗
        ptsToU16 otherPtr dqOther other.value ∗ ptsToU8 lseAddr dqLse lseFlag ∗
        SpqrCpuStorageHwReady pl ∗ hwcapPost
      | _ => ⌜False⌝)
    (fun _ => by dsimp only [gf16DivImplInitSpec, aapcs64GprVals]; exact Entails.refl _)
    (fun _ _ => by dsimp only [gf16DivImplInitSpec, aapcs64GprVals]; exact Entails.refl _) ?_
  intro xs hlen
  match xs with
  | [a0, a1] =>
    dsimp only
    refine entails_pure_2nd fun ⟨h0, h1⟩ => ?_
    subst a0; subst a1
    have hunpack := spqrWritableInit_unpack pl hpl.storage_align
    dsimp only at hunpack
    refine Entails.trans (by sep_apply hunpack; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨halign, hbnd⟩ => ?_
    have halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 :=
      storage_add16_align4 halign hbnd
    prog_inline; intro ab _
    prog_alloca_split (ab 0) into [8, 8]
    prog_enter; prog_pure_n 1; prog_load; prog_pure_n 5
    refine wpOps_assert_erased (A := progArch arm64V4Arch .erased divProg
      (divInitExt pl lseAddr dqLse lseFlag hwcapPre hwcapPost)
      { tlsBase := 0#64 } (fun o _ => onExit o)) ?_ ?_
    · change ((divSymAddr pl 0 &&& 3#64) == 0#64) = true
      simp [divSymAddr, div_align4_and3 halign4]
    prog_steps_block
    rw [show (VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE != 0#32) = true from rfl, ite_eq_left rfl]
    prog_enter; prog_steps_block
    have hOnceCall : arm64V4Arch.hasCall
        (divInitExt pl lseAddr dqLse lseFlag hwcapPre hwcapPost) 7 2
        (onceCallV4Spec pl lseAddr dqLse lseFlag hwcapPre hwcapPost (ab 0)) :=
      Or.inl ⟨rfl, rfl, ⟨ab 0, rfl⟩⟩
    refine step_once_call hOnceCall rfl ?_ (F :=
      ctx ∗ ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗
        ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp) (by
          dsimp only [ptsToU64]
          have hS4 : (progArch arm64V4Arch .erased divProg
              (divInitExt pl lseAddr dqLse lseFlag hwcapPre hwcapPost) { tlsBase := 0#64 }
              (fun o _ => onExit o)).symAddr
              (divInitExt pl lseAddr dqLse lseFlag hwcapPre hwcapPost) 4 =
              pl.atomAddr storageAtom.id + 8#64 := rfl
          rw [hS4]; sep_perm) ?_
    · refine ⟨?_, rfl, rfl, halign, hbnd⟩
      change (pl.atomAddr storageAtom.id + 8#64) + 8#64 = pl.atomAddr storageAtom.id + 16#64
      rw [BitVec.add_assoc]; rfl
    rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
      CpuCheck.spqrCpuStorageReadyAt_one_eq]
    dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
    simp only [sepConj_assoc]
    refine entails_pure_4th fun ⟨_, _⟩ => ?_
    prog_steps_block
    have hpack := pack_storage_hw_ready pl halign hbnd
    refine Entails.trans (by sep_apply hpack; sep_perm :
      _ ⊢ (ctx ∗ ptsToU16 selfPtr dqSelf self.value ∗ ptsToU16 otherPtr dqOther other.value ∗
        SpqrCpuStorageHwReady pl ∗
        (ptsToU8 lseAddr dqLse lseFlag ∗ hwcapPost ∗
          ptsToU64 (ab 0 + 8#64) .full (ab 0) ∗ ptsToU64 (ab 0) .full 0#64 ∗
          ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp))) ?_
    refine div_block2_to_ret
      (selfPtr := selfPtr) (otherPtr := otherPtr) (dqSelf := dqSelf) (dqOther := dqOther)
      (self := self) (other := other)
      (by rw [setWidth16_zext32, setWidth16_zext16])
      (by rw [setWidth16_zext32, setWidth16_zext16])
      hroRed rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      fun r0 hr0 => ?_
    dsimp only [matchGprList]
    prog_reclaim
    rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
      CpuCheck.spqrCpuStorageReadyAt_one_eq]
    dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
    sep_cancel

end V5Proof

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
