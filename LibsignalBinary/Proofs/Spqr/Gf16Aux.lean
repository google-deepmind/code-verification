/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Unaccel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::encoding::gf::mul2_u16` & Shared `GF16` Helpers (`LibsignalBinary.Proofs.Spqr.Gf16Aux`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for `spqr::encoding::gf::mul2_u16` on
`SpqrCpuStorageHwReady pl`, `SpqrWritableInit pl`, and `SpqrOnceStorageInv pl` under
`AT_HWCAP = 0x2319fb#64`, plus shared placement/context bundles for `Gf16` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Gf16Aux

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 regsOwn StackBelow Reaches
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (mul2U16)
open CryptoVerification.LibsignalSpqrV1.reduce (reduceByteEntry)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.CpuCheck (
  storageAtom initAtom forceVtableAtom
  SpqrCpuCodeCtx SpqrCpuStorageReadyAt SpqrCpuInitDeps
  spqrWritableInit_unpack storage_add16_align4
)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (
  reduceBytesAtom dup_roData_reduceBytes ubfx16_x9_eq zext64_trunc32_xor
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  gf16Mul2UnreducedAtom oncePanicLocAtom
  SpqrCpuStorageHwReady SpqrOnceStorageAt SpqrOnceStorageInv
  spqrCpuStorageReadyAt_hw reaches_pure_4th exec_abi_call_norm spqr_once_call_unpacked_sym_ok
  mul2UnreducedOut gf16_mul2_unreduced_atom_ok
  polyReduce_polyMul_comm lsr56_unred_eq lsr32_unred_eq trunc32_unred_eq
)
open LibsignalBinary.Generated.Spqr (
  rNvNtNtCs9vWyNfiRYgx_4spqr8encoding2gf8mul2_u16Atom
  rNvMNtNtCs9vWyNfiRYgx_4spqr8encoding2gfNtB2_4GF168div_implAtom
)

/-! ## 1. Atoms, Placement, & Persistent Code/ROData Bundle -/

abbrev gf16Mul2Atom := rNvNtNtCs9vWyNfiRYgx_4spqr8encoding2gf8mul2_u16Atom
abbrev gf16DivImplAtom := rNvMNtNtCs9vWyNfiRYgx_4spqr8encoding2gfNtB2_4GF168div_implAtom

/-- Placement obligations for `Gf16` (all `by decide` on `LibsignalCliBinPlacement`). -/
structure Gf16Placement (pl : LinkPlacement) : Prop where
  storage_align : (pl.atomAddr storageAtom.id).toNat % 8 = 0 := by decide
  ven_mul2_accel : pl.veneerAt gf16Mul2Atom.id 0x34 = none := by decide
  ven_mul2_once : pl.veneerAt gf16Mul2Atom.id 0xc4 = none := by decide
  ven_div_accel : pl.veneerAt gf16DivImplAtom.id 0x44 = none := by decide
  ven_div_once : pl.veneerAt gf16DivImplAtom.id 0x9c = none := by decide
  ven_div_0 : pl.veneerAt gf16DivImplAtom.id 0xc4 = none := by decide
  ven_div_1 : pl.veneerAt gf16DivImplAtom.id 0xd0 = none := by decide
  ven_div_2 : pl.veneerAt gf16DivImplAtom.id 0xdc = none := by decide
  ven_div_3 : pl.veneerAt gf16DivImplAtom.id 0xe8 = none := by decide
  ven_div_4 : pl.veneerAt gf16DivImplAtom.id 0xf4 = none := by decide
  ven_div_5 : pl.veneerAt gf16DivImplAtom.id 0x100 = none := by decide
  ven_div_6 : pl.veneerAt gf16DivImplAtom.id 0x10c = none := by decide
  ven_div_7 : pl.veneerAt gf16DivImplAtom.id 0x118 = none := by decide
  ven_div_8 : pl.veneerAt gf16DivImplAtom.id 0x124 = none := by decide
  ven_div_9 : pl.veneerAt gf16DivImplAtom.id 0x130 = none := by decide
  ven_div_10 : pl.veneerAt gf16DivImplAtom.id 0x13c = none := by decide
  ven_div_11 : pl.veneerAt gf16DivImplAtom.id 0x148 = none := by decide
  ven_div_12 : pl.veneerAt gf16DivImplAtom.id 0x154 = none := by decide
  ven_div_13 : pl.veneerAt gf16DivImplAtom.id 0x160 = none := by decide
  ven_div_14 : pl.veneerAt gf16DivImplAtom.id 0x16c = none := by decide

/-- Persistent `.text` + `.rodata` bundle for `Gf16` accelerated & `Once` operations. -/
@[expose] def Gf16CodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded gf16Mul2UnreducedAtom pl ∗
  CodeAtomLoaded gf16Mul2Atom pl ∗
  CodeAtomLoaded gf16DivImplAtom pl ∗
  RODataAtomLoaded reduceBytesAtom pl ∗
  RODataAtomLoaded oncePanicLocAtom pl ∗
  SpqrCpuCodeCtx pl

instance instSepPersistentGf16CodeCtx (pl : LinkPlacement) :
    SepPersistent (Gf16CodeCtx pl) := by
  unfold Gf16CodeCtx
  infer_instance

/-! ## 2. `spqr::encoding::gf::mul2_u16` (`gf16Mul2Atom`) -/

/-- Fast-path AAPCS64 contract for `mul2_u16(a, b1, b2) -> (u16, u16)` when `STORAGE` is
`SpqrCpuStorageHwReady pl` (`flag = 1#8`). -/
@[expose] def gf16Mul2ReadySpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 64
  pre := fun _ => SpqrCpuStorageHwReady pl
  post := fun rb rb' =>
    let res := mul2U16 (rb.x0.truncate 16) (rb.x1.truncate 16) (rb.x2.truncate 16)
    ⌜rb'.x0.truncate 16 = res.1 ∧ rb'.x1.truncate 16 = res.2⌝ ∗
    SpqrCpuStorageHwReady pl

#derive_abi_frames gf16Mul2ReadySpec

/-- First-use AAPCS64 contract for `mul2_u16` transitioning `SpqrWritableInit pl` to
`SpqrCpuStorageHwReady pl` under `AT_HWCAP = 0x2319fb#64`. -/
@[expose] def gf16Mul2InitSpec (pl : LinkPlacement)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := 192 + hwcapStackNeed
  pre := fun _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrWritableInit pl ∗ hwcapPre
  post := fun rb rb' =>
    let res := mul2U16 (rb.x0.truncate 16) (rb.x1.truncate 16) (rb.x2.truncate 16)
    ⌜rb'.x0.truncate 16 = res.1 ∧ rb'.x1.truncate 16 = res.2⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapPost

#derive_abi_frames gf16Mul2InitSpec

/-- Unified AAPCS64 contract for `mul2_u16` on `SpqrOnceStorageInv pl` under `AT_HWCAP = 0x2319fb#64`,
leaving `STORAGE` in `SpqrCpuStorageHwReady pl` (which also entails `SpqrOnceStorageInv pl`). -/
@[expose] def gf16Mul2OnceInvSpec (pl : LinkPlacement) (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 192 + hwcapStackNeed
  pre := fun _ => ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv
  post := fun rb rb' =>
    let res := mul2U16 (rb.x0.truncate 16) (rb.x1.truncate 16) (rb.x2.truncate 16)
    ⌜rb'.x0.truncate 16 = res.1 ∧ rb'.x1.truncate 16 = res.2⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv

#derive_abi_frames gf16Mul2OnceInvSpec

theorem resolveTarget_atom_16 (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 16 = pl.atomAddr id + 16#64 := by
  change (pl.atomAddr id + 0#64) + 16#64 = _; rw [BitVec.add_zero]

theorem resolveTarget_atom_8 (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 8 = pl.atomAddr id + 8#64 := by
  change (pl.atomAddr id + 0#64) + 8#64 = _; rw [BitVec.add_zero]

theorem reaches_pure_6th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_pure_mid6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E F mid tail : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ mid ∗ tail) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ (⌜P⌝ ∗ mid) ∗ tail) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem setWidth_reduce_final_eq (p : BitVec 32) :
    let i1 := BitVec.setWidth 8 (p >>> 24)
    let v1 := p ^^^ (BitVec.setWidth 32 (reduceByteEntry i1) <<< 8)
    let i2 := BitVec.setWidth 8 (v1 >>> 16)
    reduceByteEntry i2 ^^^ (BitVec.setWidth 16 p ^^^ (reduceByteEntry i1 <<< 8)) =
      CryptoVerification.LibsignalSpqrV1.reduce.polyReduce p := by
  dsimp only [CryptoVerification.LibsignalSpqrV1.reduce.polyReduce,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    hk, show k < 32 by omega, show k - 8 < 32 by omega, decide_true, Bool.true_and]
  exact Bool.xor_comm _ _

private theorem orr_wzr_trunc16_eq (x : BitVec 64) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 x)))).truncate 16 = x.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]

private theorem trunc16_orr_wzr_eq (x : BitVec 64) :
    BitVec.truncate 16
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 x)) = x.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]

theorem pack_storage_hw_ready (pl : LinkPlacement)
    (halign : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hbnd : (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48) :
    (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
      ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
      ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
      ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full 0#32 ∗
      ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
      AtomSep.cpuPmull) ⊢
      SpqrCpuStorageHwReady pl := by
  rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
    CpuCheck.spqrCpuStorageReadyAt_one_eq]
  dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
  exact pure_sepConj_intro_left ⟨halign, hbnd⟩ Entails.rfl

theorem ctx_dup_pmull {ctx : SepProp} [SepPersistent ctx]
    (hpmull : ctx ⊢ AtomSep.cpuPmull) :
    ctx ⊢ ctx ∗ AtomSep.cpuPmull := by
  conv => lhs; rw [AtomSep.pers_dup ctx]
  exact AtomSep.sepConj_mono_right _ hpmull

theorem unpack_storage_hw_ready_drop_pmull (pl : LinkPlacement) :
    SpqrCpuStorageHwReady pl ⊢
      ⌜(pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48⌝ ∗
      ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
      ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
      ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
      ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
      ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) := by
  rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
    CpuCheck.spqrCpuStorageReadyAt_one_eq]
  sep_cancel

private theorem perm_init_mul2 {U1 U2 U3 U4 U5 ctx regs stk lse hw : SepProp} :
    (U1 ∗ U2 ∗ U3 ∗ U4 ∗ U5 ∗ ctx ∗ regs ∗ stk ∗ lse ∗ hw) ⊢
      (ctx ∗ regs ∗ stk ∗ lse ∗ U1 ∗ U2 ∗ U3 ∗ U4 ∗ U5 ∗ hw) := by sep_perm

theorem perm_init_div {U1 U2 U3 U4 U5 ctx regs stk p0 p1 lse hw : SepProp} :
    (U1 ∗ U2 ∗ U3 ∗ U4 ∗ U5 ∗ ctx ∗ regs ∗ stk ∗ p0 ∗ p1 ∗ lse ∗ hw) ⊢
      (ctx ∗ regs ∗ stk ∗ p0 ∗ p1 ∗ lse ∗ U1 ∗ U2 ∗ U3 ∗ U4 ∗ U5 ∗ hw) := by sep_perm

theorem drop_ro_u16_at {ctx regs : SepProp} {a : BitVec 64} {v : BitVec 16} {rest : SepProp} :
    (ctx ∗ regs ∗ ptsToU16 a .discarded v ∗ rest) ⊢ (ctx ∗ regs ∗ rest) := by
  refine AtomSep.sepConj_mono_right ctx (AtomSep.sepConj_mono_right regs ?_)
  exact AtomSep.sepConj_elim_right _ _

theorem perm_front1 {S ctx regs rest : SepProp} :
    (S ∗ ctx ∗ regs ∗ rest) ⊢ (ctx ∗ regs ∗ S ∗ rest) := by sep_perm

private theorem reaches_exists_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {α : Type} {A B C D tail : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ Φ x ∗ tail) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (∃ₛ x : α, Φ x) ∗ tail) post := by
  have hpre :
      (A ∗ B ∗ C ∗ D ∗ (∃ₛ x : α, Φ x) ∗ tail) ⊢
        (∃ₛ x : α, Φ x ∗ (A ∗ B ∗ C ∗ D ∗ tail)) := by
    refine Entails.trans ?_ (Entails.of_eq (AtomSep.sepExists_sepConj_left Φ (A ∗ B ∗ C ∗ D ∗ tail)))
    sep_perm
  refine Reaches.mono_pre hpre ?_
  apply Reaches.exists_left
  intro x
  exact Reaches.mono_pre (by sep_perm) (hk x)

theorem reaches_exists_mid7 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {α : Type} {A B C D E F G tail : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x : α, Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ Φ x ∗ tail) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ (∃ₛ x : α, Φ x) ∗ tail) post := by
  have hpre :
      (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ (∃ₛ x : α, Φ x) ∗ tail) ⊢
        (∃ₛ x : α, Φ x ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ tail)) := by
    refine Entails.trans ?_
      (Entails.of_eq (AtomSep.sepExists_sepConj_left Φ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ tail)))
    sep_perm
  refine Reaches.mono_pre hpre ?_
  apply Reaches.exists_left
  intro x
  exact Reaches.mono_pre (by sep_perm) (hk x)

theorem lsr56_unred_eq' (a b1 b2 : BitVec 16) :
    mul2UnreducedOut a b1 b2 >>> 56 =
      BitVec.zeroExtend 64
        (((CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a) >>> 24).truncate 8) :=
  lsr56_unred_eq a b1 b2

theorem lsr32_unred_eq' (a b1 b2 : BitVec 16) :
    mul2UnreducedOut a b1 b2 >>> 32 =
      BitVec.zeroExtend 64 (CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a) :=
  lsr32_unred_eq a b1 b2

private theorem lsr24_x10_eq (p : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 p >>> 24)) =
      BitVec.zeroExtend 64 ((p >>> 24).truncate 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hk32 : k < 32
  · by_cases hk8 : k < 8
    · simp [hk, hk32, hk8, show 24 + k < 64 by omega]
    · rw [BitVec.getLsbD_of_ge p (24 + k) (by omega)]
      simp [hk, hk32, hk8, show 24 + k < 64 by omega]
  · simp [hk, hk32, show ¬ (k < 8) by omega]

set_option maxHeartbeats 400000 in
theorem gf16_mul2_u16_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Gf16Placement pl)
    (hctx : ctx ⊢ Gf16CodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr gf16Mul2Atom.id) ctx (gf16Mul2ReadySpec pl) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [gf16Mul2ReadySpec]
  conv => arg 3; rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl,
    CpuCheck.spqrCpuStorageReadyAt_one_eq]
  conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
  refine reaches_pure_4th fun ⟨halign, hbnd⟩ => ?_
  let ctx' : SepProp := ctx ∗ AtomSep.cpuPmull
  have hcode : ctx' ⊢ CodeAtomLoaded gf16Mul2Atom pl :=
    Entails.trans (AtomSep.sepConj_elim_left _ _)
      (Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel))
  have hcode_unred : ctx' ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans (AtomSep.sepConj_elim_left _ _)
      (Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel))
  have hroRed : ctx' ⊢ RODataAtomLoaded reduceBytesAtom pl :=
    Entails.trans (AtomSep.sepConj_elim_left _ _)
      (Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel))
  have hpmull : ctx' ⊢ AtomSep.cpuPmull := AtomSep.sepConj_elim_right _ _
  have hven_accel := hpl.ven_mul2_accel
  have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred hpmull
  refine Reaches.mono_pre (P' := ctx' ∗ regsOwn rb ∗ StackBelow rb.sp 64 ∗
      (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
        ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full 0#32 ∗
        ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8))) ?_ ?_
  · dsimp only [ctx']; sep_perm
  have halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 :=
    storage_add16_align4 halign hbnd
  conv => arg 3; dsimp only [storageAtom, AtomSep.ObjLink.ObjDataAtom.id]
  dsimp only [storageAtom, AtomSep.ObjLink.ObjDataAtom.id] at halign4
  let a := rb.x0.truncate 16
  let b1 := rb.x1.truncate 16
  let b2 := rb.x2.truncate 16
  let p1 := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a
  let p2 := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a
  sym_stack_alloc 64
  sym_steps to 0x1c
  rw [resolveTarget_atom_16]
  sym_steps
  sym_call hunred_ok
  refine reaches_pure_4th fun ⟨hx0_u, _hx1_u⟩ => ?_
  rw [hx0_u]
  sym_steps to 0x4c
  rw [lsr56_unred_eq' a b1 b2, lsr32_unred_eq' a b1 b2, trunc32_unred_eq a b1 b2, lsr24_x10_eq p2]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p1 >>> 24).truncate 8)) ?_
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p2 >>> 24).truncate 8)) ?_
  sym_steps to 0x5c
  rw [zext64_trunc32_xor p1 ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8),
      show BitVec.zeroExtend 64 (BitVec.truncate 32 (mul2UnreducedOut a b1 b2)) =
        BitVec.zeroExtend 64 p2 by rw [trunc32_unred_eq],
      zext64_trunc32_xor p2 ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)]
  sym_steps to 0x64
  rw [ubfx16_x9_eq, ubfx16_x9_eq]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
    (((p1 ^^^ ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
    (((p2 ^^^ ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
  sym_steps
  sym_stack_free
  sep_rw [ctx_dup_pmull hpmull]
  sep_rw [pack_storage_hw_ready pl halign hbnd]
  refine Reaches.mono_pre perm_front1 ?_
  sym_ret
  exact ⟨(setWidth_reduce_final_eq p1).trans (polyReduce_polyMul_comm a b1),
    (setWidth_reduce_final_eq p2).trans (polyReduce_polyMul_comm a b2)⟩

set_option maxHeartbeats 400000 in
theorem gf16_mul2_u16_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp)
    (hpl : Gf16Placement pl)
    (hctx : ctx ⊢ Gf16CodeCtx pl)
    (hdeps : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag
      0x2319fb#64 hwcapStackNeed hwcapPre hwcapPost) :
    AbiCallOk onExit (pl.atomAddr gf16Mul2Atom.id) ctx
      (gf16Mul2InitSpec pl lseAddr dqLse lseFlag hwcapStackNeed hwcapPre hwcapPost) := by
  have hcode : ctx ⊢ CodeAtomLoaded gf16Mul2Atom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hcode_unred : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hroRed : ctx ⊢ RODataAtomLoaded reduceBytesAtom pl :=
    Entails.trans hctx (by unfold Gf16CodeCtx; sep_cancel)
  have hven_accel := hpl.ven_mul2_accel
  have hven_once := hpl.ven_mul2_once
  have hunred_ok := gf16_mul2_unreduced_atom_ok (onExit := onExit) hcode_unred (hdeps.pmull_ok rfl)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [gf16Mul2InitSpec]
  have hunpack := spqrWritableInit_unpack pl hpl.storage_align
  dsimp only at hunpack
  sep_rw [hunpack]
  refine Reaches.pure_left fun ⟨halign, hbnd⟩ => ?_
  refine Reaches.mono_pre perm_init_mul2 ?_
  have halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 :=
    storage_add16_align4 halign hbnd
  conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE, storageAtom,
    AtomSep.ObjLink.ObjDataAtom.id]
  dsimp only [storageAtom, AtomSep.ObjLink.ObjDataAtom.id] at halign4
  let a := rb.x0.truncate 16
  let b1 := rb.x1.truncate 16
  let b2 := rb.x2.truncate 16
  let p1 := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b1 a
  let p2 := CryptoVerification.LibsignalSpqrV1.unaccelerated.polyMul b2 a
  sym_stack_alloc 64
  sym_steps to 0x1c
  rw [resolveTarget_atom_16]
  sym_steps to 0x90
  rw [resolveTarget_atom_8]
  sym_steps to 0xc4
  have hx0_once : (pl.atomAddr storageAtom.id + 8#64) + 8#64 = pl.atomAddr storageAtom.id + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have hx2_once : ((rb.sp - 64#64) + 16#64) + 24#64 = (rb.sp - 64#64) + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  have hx40 : ((rb.sp - 64#64) + 32#64) + 8#64 = (rb.sp - 64#64) + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  have honce_call := spqr_once_call_unpacked_sym_ok
    ((rb.sp - 64#64) + 40#64) ((rb.sp - 64#64) + 8#64) lseAddr dqLse lseFlag
    0x2319fb#64 hwcapStackNeed hwcapPre hwcapPost hdeps
  have hpure_once :
      ((pl.atomAddr storageAtom.id + 8#64) + 8#64) = pl.atomAddr storageAtom.id + 16#64 ∧
        (((rb.sp - 64#64) + 16#64) + 24#64) = (rb.sp - 64#64) + 40#64 ∧
        pl.atomAddr forceVtableAtom.id = pl.atomAddr forceVtableAtom.id ∧
        (pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 :=
    ⟨hx0_once, hx2_once, rfl, halign, hbnd⟩
  rw [hx40]
  sym_call honce_call
  rw [spqrCpuStorageReadyAt_hw]
  sep_rw [unpack_storage_hw_ready_drop_pmull pl]
  conv => arg 3; dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
  refine AtomSep.Reaches.pure_left fun ⟨_halign', _hbnd'⟩ => ?_
  refine Reaches.mono_pre perm_init_mul2 ?_
  sym_steps to 0x34
  sym_call hunred_ok
  refine reaches_pure_4th fun ⟨hx0_u, _hx1_u⟩ => ?_
  simp only [orr_wzr_trunc16_eq, trunc16_orr_wzr_eq] at hx0_u
  rw [hx0_u]
  sym_steps to 0x4c
  rw [lsr56_unred_eq' a b1 b2, lsr32_unred_eq' a b1 b2, trunc32_unred_eq a b1 b2, lsr24_x10_eq p2]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p1 >>> 24).truncate 8)) ?_
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((p2 >>> 24).truncate 8)) ?_
  sym_steps to 0x5c
  rw [zext64_trunc32_xor p1 ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8),
      show BitVec.zeroExtend 64 (BitVec.truncate 32 (mul2UnreducedOut a b1 b2)) =
        BitVec.zeroExtend 64 p2 by rw [trunc32_unred_eq],
      zext64_trunc32_xor p2 ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)]
  sym_steps to 0x64
  rw [ubfx16_x9_eq, ubfx16_x9_eq]
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
    (((p1 ^^^ ((reduceByteEntry ((p1 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
  refine Reaches.mono_pre (dup_roData_reduceBytes hroRed
    (((p2 ^^^ ((reduceByteEntry ((p2 >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8)) ?_
  sym_steps
  rw [← hx40]
  sym_stack_free
  sep_rw [ctx_dup_pmull (hdeps.pmull_ok rfl)]
  sep_rw [pack_storage_hw_ready pl halign hbnd]
  refine Reaches.mono_pre perm_front1 ?_
  sym_ret
  exact ⟨(setWidth_reduce_final_eq p1).trans (polyReduce_polyMul_comm a b1),
    (setWidth_reduce_final_eq p2).trans (polyReduce_polyMul_comm a b2)⟩

theorem gf16_mul2_u16_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : Gf16Placement pl)
    (hctx : ctx ⊢ Gf16CodeCtx pl)
    (hdeps : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag
      0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.atomAddr gf16Mul2Atom.id) ctx
      (gf16Mul2OnceInvSpec pl lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  have hinit := gf16_mul2_u16_init_atom_ok lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hwcapInv
    hpl hctx hdeps
  have hready := gf16_mul2_u16_ready_atom_ok (onExit := onExit) hpl hctx
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [gf16Mul2OnceInvSpec, SpqrOnceStorageInv]
  refine reaches_exists_mid fun init => ?_
  cases init
  · dsimp only [SpqrOnceStorageAt]
    apply exec_abi_call_norm (R := ⌜True⌝) (192 + hwcapStackNeed) hinit hsp (Nat.le_refl _)
    · dsimp only [gf16Mul2InitSpec]; sep_frame
    · intro rb' hcs
      let rb_out : MachineRegs := { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }
      refine Reaches.mono_pre ?_ (Reaches.refl (onExit := onExit) (pc := rb.x30) _)
      refine Entails.trans ?_ (sepExists_intro _ rb_out)
      refine pure_sepConj_intro_left hcs ?_
      dsimp only [gf16Mul2InitSpec]; sep_frame
  · dsimp only [SpqrOnceStorageAt]
    apply exec_abi_call_norm (R := ptsToU8 lseAddr dqLse lseFlag ∗ hwcapInv)
      (192 + hwcapStackNeed) hready hsp (by dsimp [gf16Mul2ReadySpec]; omega)
    · dsimp only [gf16Mul2ReadySpec]; sep_perm
    · intro rb' hcs
      let rb_out : MachineRegs := { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }
      refine Reaches.mono_pre ?_ (Reaches.refl (onExit := onExit) (pc := rb.x30) _)
      refine Entails.trans ?_ (sepExists_intro _ rb_out)
      refine pure_sepConj_intro_left hcs ?_
      dsimp only [gf16Mul2ReadySpec]; sep_perm

end LibsignalBinary.Proofs.Spqr.Gf16Aux
