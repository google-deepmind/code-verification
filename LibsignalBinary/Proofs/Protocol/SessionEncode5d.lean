/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5c -- proof-setup: allow-public-import

/-!
# `SessionRecord::serialize` `sret` Write & Drop Cleanup Stage (`Protocol.SessionEncode5d`, `P060`)

Proves `sr_prev_drop_stage` (`+0x2dc..+0x32c`) and `sr_sret_and_drop_stage` (`+0x2b4..+0x32c`) of
`P060` `SessionRecord::serialize` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiCallOk MachineRegs Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word
  RustVecU8Own RustVecU8SliceOwn
  ProtoSessionData OptSessionStructureOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.DropGlue (drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_v8_15 simdCsEq_step
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeAtom
  sub_one_ofNat64 mul24_shift_eq
  dealloc_no_refund_ok reaches_forget_vecHdr24 reaches_forget_vec_data
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5c (VecVecU8Open VecVecU8OpenRest)

/-! ## 1. `16`-Byte Pair Helper -/

theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
    ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : (leBytes64 v0).length = 8 := by simp [leBytes64]
  have h1 : (leBytes64 v1).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by rw [h0, h1]; decide)
  rw [h0] at happ
  exact happ.symm

/-! ## 2. Cloned `Vec<Vec<u8>>` Drop Stage (`+0x2dc..+0x32c`) -/

private theorem sr_prev_drop_elems {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF x19v : BitVec 64) (rb0 : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0)
    (hst : m.freeStackNeed ≤ stRem) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64)
      (_h24 : 24 * (v :: vs).length < 2 ^ 63)
      (_hbnd : elemPtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64)
      (rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp),
      rb.sp = spF → rb.x29 = spF + 0x2c0#64 →
      rb.x19 = x19v →
      rb.x20 = BitVec.ofNat 64 (v :: vs).length →
      rb.x21 = elemPtr + 8#64 →
      SimdCsEq rb0 rb →
      (∀ rbEnd : MachineRegs,
        rbEnd.sp = spF → rbEnd.x29 = spF + 0x2c0#64 → rbEnd.x19 = x19v →
        SimdCsEq rb0 rbEnd →
        Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x310#64)
          (ctx ∗ regsOwn rbEnd ∗ StackBelow spF stRem ∗
           ptsToUninit elemPtr (24 * (v :: vs).length) ∗ m.Heap pa sa ∗ Frame) finalPost) →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x2f8#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
         RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗ m.Heap pa sa ∗ Frame) finalPost
  | vs, v, elemPtr, h24, hbnd, rb, Frame, finalPost,
      hsp, h29, h19, h20, h21, hsimd, hk => by
    have hv_da := hpl.no_veneers sessionRecordSerializeAtom.id 0x308
    have hsp_cur : rb.sp.toNat % 16 = 0 := hsp ▸ hsp_al
    have hlen64 : (v :: vs).length < 2 ^ 64 := by simp only [List.length_cons] at h24 ⊢; omega
    dsimp only [RustVecU8SliceOwn]
    suffices hk2ec : ∀ rbStep : MachineRegs,
        rbStep.sp = spF → rbStep.x29 = spF + 0x2c0#64 →
        rbStep.x19 = x19v →
        rbStep.x20 = BitVec.ofNat 64 (v :: vs).length →
        rbStep.x21 = elemPtr + 8#64 →
        SimdCsEq rb0 rbStep →
        Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x2ec#64)
          (ctx ∗ regsOwn rbStep ∗ StackBelow spF stRem ∗
           ptsToUninit elemPtr 24 ∗
           RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗
           m.Heap pa sa ∗ Frame) finalPost by
      conv => arg 3; pattern (RustVecU8Own m.Block elemPtr .full v); dsimp only [RustVecU8Own]
      refine Reaches.mono_pre
        (P' := (∃ₛ vCap : Nat, ∃ₛ vBuf : BitVec 64,
          ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧
            vBuf ≠ 0#64 ∧ vBuf.toNat + vCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗
          ptsToU64 (elemPtr + 8#64) .full vBuf ∗
          ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
          (if vCap = 0 then emp
           else ptsTo vBuf .full v ∗
             if Dfrac.full = .full then
               ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length) ∗
               m.Block vBuf vCap
             else emp)) ∗
          (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
           RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗ m.Heap pa sa ∗ Frame))
        (by sep_perm) ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun vCap => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun vBuf => ?_
      refine Reaches.mono_pre
        (P' := ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧
          vBuf ≠ 0#64 ∧ vBuf.toNat + vCap ≤ 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
           ptsToU64 elemPtr .full (BitVec.ofNat 64 vCap) ∗
           ptsToU64 (elemPtr + 8#64) .full vBuf ∗
           ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
           (if vCap = 0 then emp
            else ptsTo vBuf .full v ∗
              ptsToUninit (vBuf + BitVec.ofNat 64 v.length) (vCap - v.length) ∗
              m.Block vBuf vCap) ∗
           RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗ m.Heap pa sa ∗ Frame))
        (by simp only [↓reduceIte]; sep_perm)
        (Reaches.pure_left fun ⟨_, hvLe, hv63, hvNe, hvBnd⟩ => ?_)
      have hrb : rb =
          { rb with
            sp := spF, x29 := spF + 0x2c0#64, x19 := x19v,
            x20 := BitVec.ofNat 64 (v :: vs).length, x21 := elemPtr + 8#64 } := by
        cases rb; dsimp only at *; rw [hsp, h29, h19, h20, h21]
      have hldur : (elemPtr + 8#64) + BitVec.signExtend 64 (-8#9) = elemPtr := by
        rw [show BitVec.signExtend 64 (-8#9) = -8#64 from rfl]; bv_omega
      rw [hrb]; sym_steps; sym_branch hcap0
      · have hc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbStep
        exact Reaches.mono_pre (by sep_frame)
          (hk2ec rbStep rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl))
      · have hc_ne : vCap ≠ 0 := fun hz => by subst hz; simp at hcap0
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data vBuf vCap v hvLe (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        have hpure_da : vBuf = vBuf ∧ vBuf ≠ 0#64 := ⟨rfl, hvNe⟩
        sym_call (dealloc_no_refund_ok m vBuf vCap pa sa hpl hrt hm)
        have hsimd1 := simdCsEq_step hsimd ‹CalleeSavedPreserved _ _›
        sym_steps to 0x2ec
        refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbStep
        exact Reaches.mono_pre (by sep_frame)
          (hk2ec rbStep rfl rfl rfl rfl rfl (simdCsEq_upd hsimd1 rfl))
    intro rbStep hspS h29S h19S h20S h21S hsimdS
    have hrbS : rbStep =
        { rbStep with
          sp := spF, x29 := spF + 0x2c0#64, x19 := x19v,
          x20 := BitVec.ofNat 64 (v :: vs).length, x21 := elemPtr + 8#64 } := by
      cases rbStep; dsimp only at *; rw [hspS, h29S, h19S, h20S, h21S]
    rw [hrbS]
    cases vs with
    | nil =>
      simp only [List.length_singleton, Nat.mul_one, RustVecU8SliceOwn] at hk ⊢
      sym_steps to 0x310; sym_bind_regs rbEnd
      exact Reaches.mono_pre (by sep_frame)
        (hk rbEnd rfl rfl rfl (simdCsEq_upd hsimdS rfl))
    | cons v1 vsRest =>
      have hsub : BitVec.ofNat 64 (vsRest.length + 1 + 1) - 1#64 =
          BitVec.ofNat 64 (v1 :: vsRest).length :=
        sub_one_ofNat64 (k := (v1 :: vsRest).length) (by simpa [List.length_cons] using hlen64)
      sym_steps; rw [hsub]
      sym_branch hbeq
      · exfalso
        rw [beq_iff_eq] at hbeq
        have ht := congrArg BitVec.toNat hbeq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hlen64; omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl] at ht
        omega
      · sym_bind_regs rbNext
        have hx21' : rbNext.x21 = (elemPtr + 24#64) + 8#64 := by dsimp only [rbNext]; bv_omega
        have hbnd' : (elemPtr + 24#64).toNat + 24 * (v1 :: vsRest).length ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
          simp only [List.length_cons] at hbnd ⊢; omega
        refine Reaches.mono_pre (by sep_frame) <|
          sr_prev_drop_elems m pa sa stRem hpl hcode hrt hm spF x19v rb0 hsp_al hst
            vsRest v1 (elemPtr + 24#64)
            (by simp only [List.length_cons] at h24 ⊢; omega) hbnd'
            rbNext (ptsToUninit elemPtr 24 ∗ Frame) finalPost
            rfl rfl rfl rfl hx21' (simdCsEq_upd hsimdS rfl)
            fun rbEnd hspE h29E h19E hsimdE => ?_
        refine SessionClone0.reaches_merge_uninit elemPtr 24 (24 * (v1 :: vsRest).length)
          (by simp only [List.length_cons] at hbnd ⊢; omega)
          (by sep_frame; exact Entails.rfl) ?_
        rw [show 24 + 24 * (v1 :: vsRest).length = 24 * (v :: v1 :: vsRest).length by
          simp only [List.length_cons]; omega]
        exact Reaches.mono_pre (by sep_frame) (hk rbEnd hspE h29E h19E hsimdE)

theorem sr_prev_drop_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF pBuf : BitVec 64) (pCap : Nat) (prev : List (List (BitVec 8)))
    (hsp_al : spF.toNat % 16 = 0)
    (hst : m.freeStackNeed ≤ stRem)
    (rb0 rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hsp : rb.sp = spF) (h29 : rb.x29 = spF + 0x2c0#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rbEnd : MachineRegs,
      rbEnd.sp = spF → rbEnd.x29 = spF + 0x2c0#64 → SimdCsEq rb0 rbEnd →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x32c#64)
        (ctx ∗ regsOwn rbEnd ∗ StackBelow spF stRem ∗
         ptsToUninit spF 24 ∗ m.Heap pa sa ∗ Frame) finalPost) :
    Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x2dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       VecVecU8Open m.Block spF pBuf pCap prev ∗ m.Heap pa sa ∗ Frame) finalPost := by
  have hv_buf := hpl.no_veneers sessionRecordSerializeAtom.id 0x328
  have hsp_cur : rb.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  dsimp only [VecVecU8Open, VecVecU8OpenRest]
  refine Reaches.mono_pre
    (P' := ⌜spF.toNat + 24 ≤ 2 ^ 64 ∧ prev.length ≤ pCap ∧ pCap < 2 ^ 63 ∧ 24 * pCap < 2 ^ 63 ∧
      pBuf ≠ 0#64 ∧ pBuf.toNat % 8 = 0 ∧ pBuf.toNat + 24 * pCap ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       ptsToU64 spF .full (BitVec.ofNat 64 pCap) ∗
       ptsToU64 (spF + 8#64) .full pBuf ∗
       ptsToU64 (spF + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
       RustVecU8SliceOwn m.Block pBuf .full prev ∗
       (if pCap = 0 then emp
        else ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
          m.Block pBuf (24 * pCap)) ∗
       m.Heap pa sa ∗ Frame))
    (by sep_perm)
    (Reaches.pure_left fun ⟨_, hpLe, hp63, hp24_63, hpNe, _, hpBnd⟩ => ?_)
  suffices hk310 : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x2c0#64 → rb1.x19 = pBuf → SimdCsEq rb0 rb1 →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x310#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spF stRem ∗
         ptsToU64 spF .full (BitVec.ofNat 64 pCap) ∗
         ptsToU64 (spF + 8#64) .full pBuf ∗
         ptsToU64 (spF + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
         (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
         m.Heap pa sa ∗ Frame) finalPost by
    have hrb : rb = { rb with sp := spF, x29 := spF + 0x2c0#64 } := by
      cases rb; dsimp only at *; rw [hsp, h29]
    rw [hrb]
    cases prev with
    | nil =>
      simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero,
        Nat.sub_zero, RustVecU8SliceOwn]
      sym_steps to 0x310; sym_bind_regs rb1
      exact Reaches.mono_pre (by sep_frame)
        (hk310 rb1 rfl rfl rfl (simdCsEq_upd hsimd rfl))
    | cons v vs =>
      have hpCap_ne : pCap ≠ 0 := by simp at hpLe; omega
      simp only [hpCap_ne, ↓reduceIte] at hk310 ⊢
      sym_steps; sym_branch hcbz
      · exfalso
        have hz := (ofNat64_eq_zero_iff (by simp at hpLe; omega)).mp hcbz
        simp at hz
      · sym_steps to 0x2f8
        sym_bind_regs rbLoop
        refine Reaches.mono_pre (by sep_frame) <|
          sr_prev_drop_elems m pa sa stRem hpl hcode hrt hm spF pBuf rb0 hsp_al hst
            vs v pBuf (by omega) (by omega) rbLoop
            (ptsToU64 spF .full (BitVec.ofNat 64 pCap) ∗
             ptsToU64 (spF + 8#64) .full pBuf ∗
             ptsToU64 (spF + 16#64) .full (BitVec.ofNat 64 (v :: vs).length) ∗
             ptsToUninit (pBuf + BitVec.ofNat 64 (24 * (v :: vs).length))
               (24 * (pCap - (v :: vs).length)) ∗
             m.Block pBuf (24 * pCap) ∗ Frame) finalPost
            rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl)
            fun rb1 hsp1 h291 h191 hsimd1 => ?_
        refine SessionClone0.reaches_merge_uninit pBuf
          (24 * (v :: vs).length) (24 * (pCap - (v :: vs).length))
          (by omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 24 * (v :: vs).length + 24 * (pCap - (v :: vs).length) = 24 * pCap by
          rw [← Nat.mul_add, Nat.add_sub_of_le hpLe]]
        exact Reaches.mono_pre (by sep_frame) (hk310 rb1 hsp1 h291 h191 hsimd1)
  intro rb1 hsp1 h291 h191 hsimd1
  have hrb1 : rb1 = { rb1 with sp := spF, x29 := spF + 0x2c0#64, x19 := pBuf } := by
    cases rb1; dsimp only at *; rw [hsp1, h291, h191]
  rw [hrb1]; sym_steps; sym_branch hcap0
  · have hc0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 spF _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbEnd
    exact Reaches.mono_pre (by sep_frame)
      (hk rbEnd rfl rfl (simdCsEq_upd hsimd1 rfl))
  · have hc_ne : pCap ≠ 0 := fun hz => by subst hz; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    sym_steps
    rw [mul24_shift_eq (by omega : 24 * pCap < 2 ^ 64)]
    have hpure_da : pBuf = pBuf ∧ pBuf ≠ 0#64 := ⟨rfl, hpNe⟩
    sym_call (dealloc_no_refund_ok m pBuf (24 * pCap) pa sa hpl hrt hm)
    have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›
    refine reaches_forget_vecHdr24 spF _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbEnd
    exact Reaches.mono_pre (by sep_frame)
      (hk rbEnd rfl rfl (simdCsEq_upd hsimd2 rfl))

/-! ## 3. Stage 4: `sret` Write & `curr` + `prev` Drop (`+0x2b4..+0x32c`) -/

set_option maxHeartbeats 350000 in
theorem sr_sret_and_drop_stage {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa stRem : Nat) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF sretPtr pBuf x23v : BitVec 64) (pCap : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (_hsp_bnd : spF.toNat + 704 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0)
    (hst : 128 + m.freeStackNeed ≤ stRem)
    (rb0 rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hsp : rb.sp = spF) (h29 : rb.x29 = spF + 0x2c0#64)
    (h19 : rb.x19 = sretPtr) (h23 : rb.x23 = x23v) (h24 : rb.x24 = spF)
    (hx23_opt : (x23v + 1#64 == 0#64) = curr.isNone) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rbEnd : MachineRegs,
      rbEnd.sp = spF → rbEnd.x29 = spF + 0x2c0#64 → SimdCsEq rb0 rbEnd →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x32c#64)
        (ctx ∗ regsOwn rbEnd ∗ StackBelow spF stRem ∗
         ptsToUninit spF 704 ∗
         ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
         m.Heap pa sa ∗ Frame) finalPost) :
    Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x2b4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       ptsToUninit sretPtr 48 ∗
       RustVecU8Own m.Block (spF + 0x170#64) .full (encodeRecordStructure prev curr) ∗
       ptsToUninit (spF + 0x188#64) 312 ∗
       VecVecU8Open m.Block spF pBuf pCap prev ∗
       OptSessionStructureOwn m.Block (spF + 0x18#64) .full curr ∗
       m.Heap pa sa ∗ Frame) finalPost := by
  have hv_dg := hpl.no_veneers sessionRecordSerializeAtom.id 0x2d8
  have hsp_cur : rb.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  let outBs := encodeRecordStructure prev curr
  -- Unpack `RustVecU8Own` at `spF + 368` (`0x170`)
  conv => arg 3; pattern (RustVecU8Own m.Block (spF + 368#64) .full outBs)
          dsimp only [RustVecU8Own]
  refine Reaches.mono_pre
    (P' := (∃ₛ oCap : Nat, ∃ₛ oBuf : BitVec 64,
      ⌜(spF + 368#64).toNat + 24 ≤ 2 ^ 64 ∧ outBs.length ≤ oCap ∧ oCap < 2 ^ 63 ∧
        oBuf ≠ 0#64 ∧ oBuf.toNat + oCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToU64 ((spF + 368#64) + 8#64) .full oBuf ∗
      ptsToU64 ((spF + 368#64) + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗
      (if oCap = 0 then emp
       else ptsTo oBuf .full outBs ∗
         if Dfrac.full = .full then
           ptsToUninit (oBuf + BitVec.ofNat 64 outBs.length) (oCap - outBs.length) ∗
           m.Block oBuf oCap
         else emp)) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       ptsToUninit sretPtr 48 ∗ ptsToUninit (spF + 392#64) 312 ∗
       VecVecU8Open m.Block spF pBuf pCap prev ∗
       OptSessionStructureOwn m.Block (spF + 24#64) .full curr ∗
       m.Heap pa sa ∗ Frame))
    (by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun oCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun oBuf => ?_
  refine Reaches.mono_pre
    (P' := ⌜(spF + 368#64).toNat + 24 ≤ 2 ^ 64 ∧ outBs.length ≤ oCap ∧ oCap < 2 ^ 63 ∧
      oBuf ≠ 0#64 ∧ oBuf.toNat + oCap ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
       ptsToUninit sretPtr 48 ∗
       (ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 oCap) ∗
        ptsToU64 ((spF + 368#64) + 8#64) .full oBuf) ∗
       ptsToU64 (spF + 384#64) .full (BitVec.ofNat 64 outBs.length) ∗
       (if oCap = 0 then emp
        else ptsTo oBuf .full outBs ∗
          ptsToUninit (oBuf + BitVec.ofNat 64 outBs.length) (oCap - outBs.length) ∗
          m.Block oBuf oCap) ∗
       ptsToUninit (spF + 392#64) 312 ∗
       VecVecU8Open m.Block spF pBuf pCap prev ∗
       OptSessionStructureOwn m.Block (spF + 24#64) .full curr ∗
       m.Heap pa sa ∗ Frame))
    (by simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Reaches.pure_left fun ⟨_, hoLe, ho63, hoNe, hoBnd⟩ => ?_)
  -- Carve `ptsToUninit sretPtr 48` into `8 + 16 + 8 + 16`
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := (sretPtr + 8#64) + 16#64) (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpair_src := ptsToU64_pair_eq (spF + 368#64) (BitVec.ofNat 64 oCap) oBuf
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_src
  rw [hpair_src]
  have hrb : rb =
      { rb with
        sp := spF, x29 := spF + 0x2c0#64,
        x19 := sretPtr, x23 := x23v, x24 := spF } := by
    cases rb; dsimp only at *; rw [hsp, h29, h19, h23, h24]
  rw [hrb]; sym_steps
  rw [← hpair_src, Carbon.Pure.leBytes128_append,
      ← ptsToU64_pair_eq (sretPtr + 8#64) (BitVec.ofNat 64 oCap) oBuf]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Materialize `sretPtr + 32` `16` B pad and pack `ResultNeg2AnyErrOwn`
  refine SessionClone0.reaches_mat_uninit (sretPtr + 32#64) 16
    (by sep_frame; exact Entails.rfl) fun sretPad hsretPad => ?_
  have hsret24_bnd : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hpackRes :
      (ptsToU64 sretPtr .full resultOkNeg2Word ∗
       ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 oCap) ∗
       ptsToU64 (sretPtr + 16#64) .full oBuf ∗
       ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗
       (if oCap = 0 then emp
        else ptsTo oBuf .full outBs ∗
          ptsToUninit (oBuf + BitVec.ofNat 64 outBs.length) (oCap - outBs.length) ∗
          m.Block oBuf oCap) ∗
       ptsTo (sretPtr + 32#64) .full sretPad) ⊢
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) := by
    dsimp only [sessEnc, ResultNeg2AnyErrOwn]
    refine Entails.trans ?_ (sepExists_intro _ sretPad)
    refine pure_sepConj_intro_left ⟨hsret48, by decide, hsretPad⟩ ?_
    have hpackVec :
        (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 oCap) ∗
         ptsToU64 (sretPtr + 16#64) .full oBuf ∗
         ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 outBs.length) ∗
         (if oCap = 0 then emp
          else ptsTo oBuf .full outBs ∗
            ptsToUninit (oBuf + BitVec.ofNat 64 outBs.length) (oCap - outBs.length) ∗
            m.Block oBuf oCap)) ⊢
        RustVecU8Own m.Block (sretPtr + 8#64) .full outBs := by
      dsimp only [RustVecU8Own]
      simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) oCap)
      refine Entails.trans ?_ (sepExists_intro _ oBuf)
      exact pure_sepConj_intro_left ⟨hsret24_bnd, hoLe, ho63, hoNe, hoBnd⟩ Entails.rfl
    sep_rw [hpackVec]
    sep_perm
  sep_rw [hpackRes]
  -- Forget `spF + 368 .. + 392` (`24` B) and merge with `312` B -> `ptsToUninit (spF + 368) 336`
  refine reaches_forget_vecHdr24 (spF + 368#64)
    (BitVec.ofNat 64 oCap) oBuf (BitVec.ofNat 64 outBs.length)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine SessionClone0.reaches_merge_uninit (spF + 368#64) 24 312 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (24 + 312 : Nat) = 336 from rfl]
  -- Join point at `+0x2dc` after dropping `OptSessionStructureOwn` at `spF + 24` (`344` B)
  suffices hk2dc : ∀ rbD : MachineRegs,
      rbD.sp = spF → rbD.x29 = spF + 0x2c0#64 → SimdCsEq rb0 rbD →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x2dc#64)
        (ctx ∗ regsOwn rbD ∗ StackBelow spF stRem ∗
         ptsToUninit (spF + 24#64) 344 ∗ ptsToUninit (spF + 368#64) 336 ∗
         VecVecU8Open m.Block spF pBuf pCap prev ∗
         ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
         m.Heap pa sa ∗ Frame) finalPost by
    cases curr with
    | none =>
      dsimp only [Option.isNone] at hx23_opt
      dsimp only [OptSessionStructureOwn]
      sym_branch _hbeq
      refine Reaches.mono_pre
        (P' := (∃ₛ cTail : List (BitVec 8),
          ⌜(spF + 24#64).toNat + 344 ≤ 2 ^ 64 ∧ cTail.length = 336⌝ ∗
          ptsToU64 (spF + 24#64) .full vecNoneNicheWord ∗
          ptsTo ((spF + 24#64) + 8#64) .full cTail) ∗ _)
        (by sep_frame; exact Entails.rfl) ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cTail => ?_
      refine Reaches.mono_pre
        (P' := ⌜(spF + 24#64).toNat + 344 ≤ 2 ^ 64 ∧ cTail.length = 336⌝ ∗ _)
        (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨_, hct336⟩ => ?_)
      have hm344 :
          (ptsToU64 (spF + 24#64) .full vecNoneNicheWord ∗
           ptsTo ((spF + 24#64) + 8#64) .full cTail) =
          ptsTo (spF + 24#64) .full (leBytes64 vecNoneNicheWord ++ cTail) := by
        have h := ptsTo_append (addr := spF + 24#64) (dq := .full)
          (bs1 := leBytes64 vecNoneNicheWord) (bs2 := cTail) (by simp [hct336])
        rw [show (leBytes64 vecNoneNicheWord).length = 8 by simp] at h
        exact h.symm
      sep_rw [Entails.of_eq hm344]
      refine SessionClone0.reaches_forget_ptsTo (spF + 24#64) 344
        (by sep_frame; exact Entails.rfl) (by simp [hct336]) ?_
      sym_bind_regs rbD
      exact Reaches.mono_pre (by sep_frame)
        (hk2dc rbD rfl rfl (simdCsEq_v8_15 hsimd))
    | some sd =>
      dsimp only [Option.isNone] at hx23_opt
      dsimp only [OptSessionStructureOwn]
      sym_branch _hbeq
      sym_steps; sym_bind_regs rbPreDg
      have hsimdPre : SimdCsEq rb0 rbPreDg := simdCsEq_v8_15 hsimd
      sym_call (drop_glue_session_structure_atom_ok m (spF + 24#64) sd pa sa hpl halloc hrt hm)
      have hsimd1 := simdCsEq_step hsimdPre ‹CalleeSavedPreserved _ _›
      sym_bind_regs rbD
      exact Reaches.mono_pre (by sep_frame)
        (hk2dc rbD rfl rfl (simdCsEq_upd hsimd1 rfl))
  intro rbD hspD h29D hsimdD
  refine Reaches.mono_pre (by sep_frame) <|
    sr_prev_drop_stage m pa sa stRem hpl hcode hrt hm spF pBuf pCap prev hsp_al
      (by omega) rb0 rbD
      (ptsToUninit (spF + 24#64) 344 ∗ ptsToUninit (spF + 368#64) 336 ∗
       ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (sessEnc prev curr) ∗
       Frame) finalPost hspD h29D hsimdD
      fun rbEnd hspE h29E hsimdE => ?_
  refine SessionClone0.reaches_merge_uninit (spF + 24#64) 344 336 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [show (344 + 336 : Nat) = 680 from rfl]
  refine SessionClone0.reaches_merge_uninit spF 24 680 (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (24 + 680 : Nat) = 704 from rfl]
  exact Reaches.mono_pre (by sep_frame) (hk rbEnd hspE h29E hsimdE)

end LibsignalBinary.Proofs.Protocol.SessionEncode5d
