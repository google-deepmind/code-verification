/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2c

/-!
# `SessionRecord::deserialize` Error Cleanup & `DecodeError::push` Joins (`P055`, `Protocol.SessionRecord6b`)

Proves the `previous_sessions` deallocation loop (`+0x478..+0x490`), `+0x430` error
cleanup, and shared `DecodeError::push` error join points (`+0x3ec`, `+0x3cc`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded
  ptsTo_nil ptsTo_append ptsToUninit_add
  sepExists_intro sepImp_mp_symm
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc emp_sepConj
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProstStackEntry ProstDecodeErrorBoxOwn
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProstPushBudgetOk prostPushPhysAfter prostPushSlotsAfter
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
  drop_glue_session_structure_atom_ok drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  simdCsEq_upd simdCsEq_v8_15 pure_eq_emp pack_rustVecU8Src ofNat64_toNat ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_bind_framed reaches_forget_vec_data dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn prostDecodeErrLe_to_box4 prostPushBudget_of_errLe
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeSubStack
  reaches_materialize_any reaches_forget_any uninit_split ofNat64_eq_zero_iff
  prostDecodeErrLe_after_push
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordDeserializeAtom reloc_sessionRecordRaw
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (mul24_shl_eq)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  cst16_off260_extract cst16_off260_le128 pack_deser_err_result
  P055SavedRegs p055SavedRegs_upd p055SavedRegs_call
  P055SavedArea P055Post p055_sp_facts forget_p055_frame p055_epilogue_at_4d0
)
open LibsignalBinary.Generated.Protocol (
  cst16_off260Atom cst16_off260AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_164AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_165AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId
)

attribute [local simp]
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30

attribute [local irreducible] chainMergeSubStack sessDeserSubStack

theorem p055SavedRegs_sret (r' : MachineRegs) {rb0 r : MachineRegs} {sretPtr : BitVec 64}
    (hs : P055SavedRegs rb0 r) (hx8 : rb0.x8 = sretPtr)
    (hsp : r'.sp = rb0.sp - 1904#64 := by rfl)
    (hx29 : r'.x29 = (rb0.sp - 1904#64) + 1808#64 := by rfl)
    (hx19 : r'.x19 = sretPtr := by rfl)
    (hsimd : r.simd = r'.simd := by rfl) :
    P055SavedRegs rb0 r' :=
  ⟨hsp, hx29, hx19.trans hx8.symm, simdCsEq_upd hs.2.2.2 hsimd⟩

private theorem reachesAt_reg {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P_in : SepProp} (r : MachineRegs) {P : MachineRegs → Prop} {Q : SepProp}
    (hp : P r) (hent : P_in ⊢ ctx ∗ regsOwn r ∗ Q) :
    Reaches onExit pc P_in
      (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r1 : MachineRegs, ⌜P r1⌝ ∗ ctx ∗ regsOwn r1 ∗ Q) := by
  refine Reaches.mono_pre hent (Reaches.mono_post (fun _ => ?_) (Reaches.refl onExit pc _))
  refine Carbon.sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro (fun r1 => ⌜P r1⌝ ∗ ctx ∗ regsOwn r1 ∗ Q) r)
  exact pure_sepConj_intro_left hp Entails.rfl

/-! ## 1. `+0x478` Inner-Buffer Deallocation Loop & `+0x430` Error Cleanup -/

set_option maxHeartbeats 400000 in
/-- Inductive inner-buffer deallocation loop at `+0x478..+0x490` (`previous_sessions` drop). -/
theorem p055_dealloc_prev_loop_at_478 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (paCur saCur : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : (rb0.sp - 1904#64).toNat % 16 = 0)
    (hst_free : m.freeStackNeed ≤ sessDeserSubStack m) :
    ∀ (vs : List (List (BitVec 8))) (elemPtr : BitVec 64) (r0 : MachineRegs),
      vs ≠ [] →
      24 * vs.length < 2 ^ 63 →
      elemPtr.toNat + 24 * vs.length ≤ 2 ^ 64 →
      P055SavedRegs rb0 r0 →
      r0.x22 = BitVec.ofNat 64 vs.length →
      r0.x23 = elemPtr + 8#64 →
      ReachesAt onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x478#64)
        (pl.atomAddr sessionRecordDeserializeAtom.id + 0x490#64)
        (ctx ∗ regsOwn r0 ∗ StackBelow (rb0.sp - 1904#64) (sessDeserSubStack m) ∗
          RustVecU8SliceOwn m.Block elemPtr .full vs ∗ m.Heap paCur saCur)
        (∃ₛ r1 : MachineRegs,
          ⌜P055SavedRegs rb0 r1 ∧ r1.x20 = r0.x20 ∧ r1.x21 = r0.x21⌝ ∗
          ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 1904#64) (sessDeserSubStack m) ∗
          ptsToUninit elemPtr (24 * vs.length) ∗ m.Heap paCur saCur)
  | [], _, _, hne => absurd rfl hne
  | v :: vs', elemPtr, r0, _ => by
    intro h24lt hbnd hs hx22 hx23
    unfold ReachesAt
    have hv488 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x488
    dsimp only [RustVecU8SliceOwn, RustVecU8Own]
    sym_open_inv as ⟨eCap, eBuf, _, heLe, he63, heNe, heBnd⟩
    have ho_24 : elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 := by clear *- ; bv_omega
    have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
    have hr0_eq : r0 = { r0 with
        x19 := rb0.x8, x22 := BitVec.ofNat 64 (v :: vs').length, x23 := elemPtr + 8#64,
        x29 := (rb0.sp - 1904#64) + 1808#64, sp := rb0.sp - 1904#64 } := by
      cases r0; dsimp only at hsp_r hx29_r hx19_r hx22 hx23
      subst hsp_r hx29_r hx19_r hx22 hx23; rfl
    conv in (regsOwn r0) => rw [hr0_eq]
    have hjoin_46c : ∀ (rC : MachineRegs), P055SavedRegs rb0 rC →
        rC.x20 = r0.x20 → rC.x21 = r0.x21 →
        rC.x22 = BitVec.ofNat 64 (v :: vs').length → rC.x23 = elemPtr + 8#64 →
        Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x46c#64)
          (ctx ∗ regsOwn rC ∗ StackBelow (rb0.sp - 1904#64) (sessDeserSubStack m) ∗
            ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) ∗
            ptsToU64 (elemPtr + 8#64) .full eBuf ∗
            ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
            RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs' ∗
            m.Heap paCur saCur)
          (fun pc' => ⌜pc' = pl.atomAddr sessionRecordDeserializeAtom.id + 0x490#64⌝ ∗
            ∃ₛ r1 : MachineRegs,
              ⌜P055SavedRegs rb0 r1 ∧ r1.x20 = r0.x20 ∧ r1.x21 = r0.x21⌝ ∗
              ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 1904#64) (sessDeserSubStack m) ∗
              ptsToUninit elemPtr (24 * (v :: vs').length) ∗ m.Heap paCur saCur) := by
      intro rC hsC h20C h21C h22C h23C
      have hspC := hsC.1; have hx29C := hsC.2.1; have hx19C := hsC.2.2.1
      have hrC_eq : rC = { rC with
          x19 := rb0.x8, x22 := BitVec.ofNat 64 (v :: vs').length, x23 := elemPtr + 8#64,
          x29 := (rb0.sp - 1904#64) + 1808#64, sp := rb0.sp - 1904#64 } := by
        cases rC; dsimp only at hspC hx29C hx19C h22C h23C
        subst hspC hx29C hx19C h22C h23C; rfl
      conv in (regsOwn rC) => rw [hrC_eq]
      have hhdr_join : (ptsToU64 elemPtr .full (BitVec.ofNat 64 eCap) ∗
          ptsToU64 (elemPtr + 8#64) .full eBuf ∗
          ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 v.length)) =
          ptsTo elemPtr .full (leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++
            leBytes64 (BitVec.ofNat 64 v.length)) := by
        dsimp only [ptsToU64]
        rw [ptsTo_append (addr := elemPtr) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf)
              (bs2 := leBytes64 (BitVec.ofNat 64 v.length)) (by simp),
            ptsTo_append (addr := elemPtr) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 eCap)) (bs2 := leBytes64 eBuf) (by simp)]
        simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd, sepConj_assoc]
      sep_rw [Entails.of_eq hhdr_join]
      refine reaches_forget_any elemPtr
        (leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++ leBytes64 (BitVec.ofNat 64 v.length))
        24 (by simp) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x474
      rcases vs' with _ | ⟨v2, vs''⟩
      · sym_branch
        dsimp only [RustVecU8SliceOwn, List.length_cons, List.length_nil, Nat.mul_one]
        sym_bind_regs rOut
        exact reachesAt_reg rOut ⟨p055SavedRegs_upd rOut hsC (hx19 := hx19C.symm), h20C, h21C⟩
          (by sep_frame)
      · have hne' : v2 :: vs'' ≠ [] := List.cons_ne_nil _ _
        have hsub : BitVec.ofNat 64 (v :: v2 :: vs'').length - 1#64 =
            BitVec.ofNat 64 (v2 :: vs'').length :=
          ofNat64_sub_one (by simp) (by simp at h24lt ⊢; omega)
        sym_branch hbeq
        · exfalso
          rw [beq_iff_eq] at hbeq
          have hbeq' : BitVec.ofNat 64 (v :: v2 :: vs'').length - 1#64 = 0#64 := by
            clear *- hbeq; simp only [List.length_cons] at hbeq ⊢; bv_omega
          have ht := congrArg BitVec.toNat hbeq'
          rw [hsub, ofNat64_toNat (by simp at h24lt ⊢; omega)] at ht
          simp at ht
        · sym_bind_regs rNext
          have hbnd' : (elemPtr + 24#64).toNat + 24 * (v2 :: vs'').length ≤ 2 ^ 64 := by
            simp only [List.length_cons] at hbnd ⊢
            rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
          have hih := p055_dealloc_prev_loop_at_478 m rb0 paCur saCur hpl hcode hrt hm hsp_al hst_free
            (v2 :: vs'') (elemPtr + 24#64) rNext hne' (by simp at h24lt ⊢; omega) hbnd'
            (p055SavedRegs_upd rNext hsC (hx19 := hx19C.symm))
            (by dsimp only [rNext]; simp only [List.length_cons] at hsub ⊢; exact hsub)
            (by dsimp only [rNext]; exact ho_24)
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
          sym_open_inv as ⟨r1, hs1, h20_1, h21_1⟩
          have hu_merge : (ptsToUninit elemPtr 24 ∗
              ptsToUninit (elemPtr + 24#64) (24 * (v2 :: vs'').length)) =
              ptsToUninit elemPtr (24 * (v :: v2 :: vs'').length) := by
            have hadd := (ptsToUninit_add (addr := elemPtr) (m := 24)
              (n := 24 * (v2 :: vs'').length) (by simp only [List.length_cons] at hbnd ⊢; omega)).symm
            rwa [show 24 + 24 * (v2 :: vs'').length = 24 * (v :: v2 :: vs'').length
              by simp [List.length_cons]; omega] at hadd
          sep_rw [Entails.of_eq hu_merge]
          exact reachesAt_reg r1 ⟨hs1, h20_1.trans h20C, h21_1.trans h21C⟩ (by sep_frame)
    sym_steps to 0x47c
    sym_branch hcbz_e
    · have he0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_e
      subst he0; simp only [↓reduceIte]
      sym_bind_regs rC
      exact Reaches.mono_pre (by sep_frame)
        (hjoin_46c rC (p055SavedRegs_upd rC hs (hx19 := hx19_r.symm)) rfl rfl rfl rfl)
    · have he_ne0 : eCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_e
      simp only [he_ne0, ↓reduceIte]
      refine reaches_forget_vec_data eBuf eCap v heLe (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x488
      sym_call (dealloc_no_refund_in_runtime_ctx m eBuf eCap paCur saCur hpl hrt hm)
      have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _›
      sym_steps to 0x46c
      sym_bind_regs rC
      exact Reaches.mono_pre (by sep_frame)
        (hjoin_46c rC (p055SavedRegs_upd rC hs1 (hx19 := rfl)) rfl rfl rfl rfl)

set_option maxHeartbeats 400000 in
/-- Error cleanup at `+0x430..+0x4ec`: relocates `SessionRecordRawOwn` to `sp0 + 1408`, drops
`curr`, drops all `previous_sessions` buffers + outer array, drops `DecodeError`, writes `Err`
into `sretPtr`, and runs `p055_epilogue_at_4d0`. -/
theorem p055_err_at_430 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr slicePtr errPtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8)) (w1776 : BitVec 64)
    (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hq0 : q0Bs.length = 16) (hres : optRes = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx20 : r.x20 = errPtr) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x430#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗
        ptsToUninit (sp0 + 16#64) 1008 ∗
        ptsToUninit (sp0 + 1024#64) 16 ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ptsToU64 (sp0 + 1776#64) .full w1776 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗
        ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        m.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1
  have hst_mc := hbounds.2.1
  have hst_ss := hbounds.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst_de := hbounds.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst_free := hbounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  have hv440 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x440
  have hv454 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x454
  have hv4a8 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x4a8
  have hv4b0 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x4b0
  have hb1040 : (sp0 + 1040#64).toNat + 368 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1040#64 : BitVec 64).toNat = 1040 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hb1408 : (sp0 + 1408#64).toNat + 368 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1408#64 : BitVec 64).toNat = 1408 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have ho1416 : (sp0 + 1408#64) + 8#64 = sp0 + 1416#64 := by rw [BitVec.add_assoc]; rfl
  have ho1424 : (sp0 + 1408#64) + 16#64 = sp0 + 1424#64 := by rw [BitVec.add_assoc]; rfl
  have ho1432 : (sp0 + 1408#64) + 24#64 = sp0 + 1432#64 := by rw [BitVec.add_assoc]; rfl
  have ho1432x : (sp0 + 1408#64) + 0x18#64 = sp0 + 1432#64 := by rw [BitVec.add_assoc]; rfl
  have ho1440 : (sp0 + 1432#64) + 8#64 = sp0 + 1440#64 := by rw [BitVec.add_assoc]; rfl
  have hrel := reloc_sessionRecordRaw m.Block .full prev curr (sp0 + 1040#64) (sp0 + 1408#64) hb1408
  dsimp only at hrel; sep_rw [hrel]
  sym_open_inv as ⟨raw368, hraw368⟩
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full raw368) :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok .full raw368 hpl.runtime.sym_memcpy)
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x19 := sretPtr, x20 := errPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx20 ⊢
    subst hsp_r hx29_r hx20; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  sym_steps to 0x440
  have hpure_mc : raw368.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 368#64)).toNat ∧
      (sp0 + 1408#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 368#64)).toNat ≤ 2 ^ 64 ∧
      (sp0 + 1040#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 368#64)).toNat ≤ 2 ^ 64 := by
    change raw368.length = 368 ∧ (sp0 + 1408#64).toNat + 368 ≤ 2 ^ 64 ∧ (sp0 + 1040#64).toNat + 368 ≤ 2 ^ 64
    exact ⟨hraw368, hb1408, hb1040⟩
  sym_call hmemcpy
  have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
  refine reaches_forget_any (sp0 + 1040#64) raw368 368 hraw368 (by sep_frame; exact Entails.rfl) ?_
  have hwand : (ptsTo (sp0 + 1408#64) .full raw368 ∗
      (ptsTo (sp0 + 1408#64) .full raw368 -∗
        SessionRecordRawOwn m.Block (sp0 + 1408#64) .full prev curr)) ⊢
      (RustVecVecU8Own m.Block (sp0 + 1408#64) .full prev ∗
        OptSessionStructureOwn m.Block (sp0 + 1432#64) .full curr) := by
    refine Entails.trans (sepImp_mp_symm _ _) ?_
    dsimp only [SessionRecordRawOwn]; rw [ho1432x]
    exact pure_sepConj_elim_left fun _ => Entails.rfl
  sep_rw [hwand]
  have hjoin_458 : ∀ (r58 : MachineRegs), P055SavedRegs rb0 r58 →
      r58.x20 = errPtr →
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x458#64)
        (ctx ∗ regsOwn r58 ∗ StackBelow sp0 (sessDeserSubStack m) ∗
          ptsTo (sp0 + 1808#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp0 + 1824#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
          ptsTo (sp0 + 1840#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (sp0 + 1856#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (sp0 + 1872#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (sp0 + 1888#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsTo sp0 .full q0Bs ∗
          ptsToUninit (sp0 + 16#64) 1008 ∗
          ptsToUninit (sp0 + 1024#64) 16 ∗
          ptsToUninit (sp0 + 1040#64) 368 ∗
          RustVecVecU8Own m.Block (sp0 + 1408#64) .full prev ∗
          ptsToUninit (sp0 + 1432#64) 344 ∗
          ptsToU64 (sp0 + 1776#64) .full w1776 ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗
          ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗
          ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
          m.Heap paCur saCur)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
    intro r58 hs58 h20_58
    sym_open_inv [RustVecVecU8Own] as ⟨pCap, pBuf, _, hpLe, hp63, hp24c, hpNe, _, hpBnd⟩
    rw [ho1416, ho1424]
    have hjoin_4ac : ∀ (rAc : MachineRegs), P055SavedRegs rb0 rAc →
        rAc.x20 = errPtr →
        Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x4ac#64)
          (ctx ∗ regsOwn rAc ∗ StackBelow sp0 (sessDeserSubStack m) ∗
            ptsTo (sp0 + 1808#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp0 + 1824#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
            ptsTo (sp0 + 1840#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
            ptsTo (sp0 + 1856#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
            ptsTo (sp0 + 1872#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
            ptsTo (sp0 + 1888#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            ptsTo sp0 .full q0Bs ∗
            ptsToUninit (sp0 + 16#64) 1008 ∗
            ptsToUninit (sp0 + 1024#64) 16 ∗
            ptsToUninit (sp0 + 1040#64) 368 ∗
            ptsToU64 (sp0 + 1408#64) .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 (sp0 + 1416#64) .full pBuf ∗
            ptsToU64 (sp0 + 1424#64) .full (BitVec.ofNat 64 prev.length) ∗
            ptsToUninit (sp0 + 1432#64) 344 ∗
            ptsToU64 (sp0 + 1776#64) .full w1776 ∗
            ptsToUninit (sp0 + 1784#64) 24 ∗
            ptsToUninit sretPtr 368 ∗
            ptsTo slicePtr dqSlice bs ∗
            ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
            m.Heap paCur saCur)
          (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
      intro rAc hsAc h20Ac
      have hspAc := hsAc.1; have hx29Ac := hsAc.2.1; have hx19Ac := hsAc.2.2.1
      have hrAc_eq : rAc = { rAc with
          x19 := sretPtr, x20 := errPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
        cases rAc; dsimp only [sp0] at hspAc hx29Ac hx19Ac hx8_rb0 h20Ac ⊢
        subst hspAc hx29Ac h20Ac; rw [hx19Ac, hx8_rb0]
      rw [hrAc_eq]
      sym_steps to 0x4b0
      sym_call (drop_glue_decode_error_box_atom_ok m errPtr 4 paCur saCur hpl halloc hrt hm)
      have hsAc1 := p055SavedRegs_call hsAc ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
      have hex260 : ctx ⊢ ptsTo (pl.atomAddr cst16_off260AtomId) .discarded cst16_off260Atom.bytes :=
        Entails.trans hro (cst16_off260_extract hpl)
      have hdup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_off260AtomId) .discarded cst16_off260Atom.bytes :=
        Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
          (Carbon.sepConj_mono_right ctx hex260)
      sep_rw [hdup]
      rw [show ptsToUninit sretPtr 368 =
            ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
            ptsToUninit (sretPtr + 32#64) 24 ∗ ptsToUninit (sretPtr + 56#64) 312 by
          rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 352) (by omega),
              uninit_split sretPtr 16 16 368 (by decide) (by omega),
              uninit_split sretPtr 32 24 368 (by decide) (by omega)]]
      refine reaches_materialize_any (sretPtr + 32#64) 24 (by sep_frame; exact Entails.rfl)
        fun u24 hu24 => ?_
      refine reaches_materialize_any (sretPtr + 56#64) 312 (by sep_frame; exact Entails.rfl)
        fun tail312 ht312 => ?_
      sym_steps to 0x4d0
      rw [cst16_off260_le128]
      sym_bind_regs rEnd
      have hhdr1408 : (ptsToU64 (sp0 + 1408#64) .full (BitVec.ofNat 64 pCap) ∗
          ptsToU64 (sp0 + 1416#64) .full pBuf ∗
          ptsToU64 (sp0 + 1424#64) .full (BitVec.ofNat 64 prev.length)) =
          ptsTo (sp0 + 1408#64) .full
            (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf ++
              leBytes64 (BitVec.ofNat 64 prev.length)) := by
        dsimp only [ptsToU64]
        rw [← ho1416, ← ho1424,
            ptsTo_append (addr := sp0 + 1408#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf)
              (bs2 := leBytes64 (BitVec.ofNat 64 prev.length)) (by simp),
            ptsTo_append (addr := sp0 + 1408#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 pCap)) (bs2 := leBytes64 pBuf) (by simp)]
        simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd, sepConj_assoc]
      sep_rw [Entails.of_eq hhdr1408]
      refine reaches_forget_any (sp0 + 1408#64)
        (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf ++ leBytes64 (BitVec.ofNat 64 prev.length))
        24 (by simp) (by sep_frame; exact Entails.rfl) ?_
      have hu368 : (ptsToUninit (sp0 + 1408#64) 24 ∗ ptsToUninit (sp0 + 1432#64) 344) =
          ptsToUninit (sp0 + 1408#64) 368 :=
        (show ptsToUninit (sp0 + 1408#64) 368 =
            ptsToUninit (sp0 + 1408#64) 24 ∗ ptsToUninit (sp0 + 1432#64) 344 from
          uninit_split sp0 1408 24 1776 (by decide) (by omega)).symm
      sep_rw [Entails.of_eq hu368]
      refine forget_p055_frame sp0 q0Bs w1776 (by omega) hq0 (by sep_frame; exact Entails.rfl) ?_
      subst hres
      have hpack_err := pack_deser_err_result m.Block sretPtr
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId)
        u24 tail312 hsret368 hu24 ht312
      sep_rw [hpack_err]
      exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
        (p055_epilogue_at_4d0 (r := rEnd) m rb0 sretPtr slicePtr dqSlice bs none
          paCur saCur physOut slotsOut hsp0 hsp_sn hpa_out hsa_out hcode
          ⟨rfl, rfl, hx8_rb0.symm, simdCsEq_v8_15 hsAc1.2.2.2⟩)
    have hjoin_490 : ∀ (r90 : MachineRegs), P055SavedRegs rb0 r90 →
        r90.x20 = errPtr → r90.x21 = pBuf →
        Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x490#64)
          (ctx ∗ regsOwn r90 ∗ StackBelow sp0 (sessDeserSubStack m) ∗
            ptsTo (sp0 + 1808#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp0 + 1824#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
            ptsTo (sp0 + 1840#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
            ptsTo (sp0 + 1856#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
            ptsTo (sp0 + 1872#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
            ptsTo (sp0 + 1888#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            ptsTo sp0 .full q0Bs ∗
            ptsToUninit (sp0 + 16#64) 1008 ∗
            ptsToUninit (sp0 + 1024#64) 16 ∗
            ptsToUninit (sp0 + 1040#64) 368 ∗
            ptsToU64 (sp0 + 1408#64) .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 (sp0 + 1416#64) .full pBuf ∗
            ptsToU64 (sp0 + 1424#64) .full (BitVec.ofNat 64 prev.length) ∗
            (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
            ptsToUninit (sp0 + 1432#64) 344 ∗
            ptsToU64 (sp0 + 1776#64) .full w1776 ∗
            ptsToUninit (sp0 + 1784#64) 24 ∗
            ptsToUninit sretPtr 368 ∗
            ptsTo slicePtr dqSlice bs ∗
            ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
            m.Heap paCur saCur)
          (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
      intro r90 hs90 h20_90 h21_90
      have hsp90 := hs90.1; have hx29_90 := hs90.2.1; have hx19_90 := hs90.2.2.1
      have hr90_eq : r90 = { r90 with
          x19 := sretPtr, x20 := errPtr, x21 := pBuf, x29 := sp0 + 1808#64, sp := sp0 } := by
        cases r90; dsimp only [sp0] at hsp90 hx29_90 hx19_90 hx8_rb0 h20_90 h21_90 ⊢
        subst hsp90 hx29_90 h20_90 h21_90; rw [hx19_90, hx8_rb0]
      rw [hr90_eq]
      sym_steps to 0x494; sym_branch hcbz_p
      · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_p
        subst hp0; simp only [↓reduceIte]
        sym_bind_regs rAc
        exact Reaches.mono_pre (by sep_frame)
          (hjoin_4ac rAc (p055SavedRegs_sret rAc hs90 hx8_rb0) rfl)
      · have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hcbz_p
        simp only [hp_ne0, ↓reduceIte]
        sym_steps to 0x4a8
        have h24_eq := mul24_shl_eq hp24c
        have hdealloc := dealloc_no_refund_in_runtime_ctx m pBuf (24 * pCap) paCur saCur hpl hrt hm
        have hpure_dl : pBuf = pBuf ∧ pBuf ≠ 0#64 ∧
            ((BitVec.ofNat 64 pCap + (BitVec.ofNat 64 pCap <<< 1)) <<< 3).toNat = 24 * pCap :=
          ⟨rfl, hpNe, h24_eq⟩
        sym_call hdealloc
        have hs91 := p055SavedRegs_call hs90 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
        sym_bind_regs rAc
        exact Reaches.mono_pre (by sep_frame)
          (hjoin_4ac rAc (p055SavedRegs_sret rAc hs91 hx8_rb0) rfl)
    have hsp58 := hs58.1; have hx29_58 := hs58.2.1; have hx19_58 := hs58.2.2.1
    have hr58_eq : r58 = { r58 with
        x19 := sretPtr, x20 := errPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
      cases r58; dsimp only [sp0] at hsp58 hx29_58 hx19_58 hx8_rb0 h20_58 ⊢
      subst hsp58 hx29_58 h20_58; rw [hx19_58, hx8_rb0]
    rw [hr58_eq]
    rcases prev with _ | ⟨v0, vs'⟩
    · sym_steps to 0x490
      sym_bind_regs r90
      have hsl_nil : (if pCap = 0 then emp
          else RustVecU8SliceOwn m.Block pBuf .full [] ∗
            if Dfrac.full = .full then
              ptsToUninit (pBuf + BitVec.ofNat 64 (24 * ([] : List (List (BitVec 8))).length))
                (24 * (pCap - ([] : List (List (BitVec 8))).length)) ∗
              m.Block pBuf (24 * pCap)
            else emp) =
          (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) := by
        by_cases hc0 : pCap = 0 <;> simp [hc0, RustVecU8SliceOwn]
      rw [hsl_nil]
      exact Reaches.mono_pre (by sep_frame)
        (hjoin_490 r90 (p055SavedRegs_sret r90 hs58 hx8_rb0) rfl rfl)
    · have hp_ne0 : pCap ≠ 0 := by simp at hpLe; omega
      simp only [hp_ne0, ↓reduceIte]
      sym_steps to 0x460; sym_branch hcbz_len
      · exfalso
        have hz := (ofNat64_eq_zero_iff (by clear *- hpLe hp24c; simp at hpLe ⊢; omega)).mp hcbz_len
        simp at hz
      · sym_steps to 0x478
        sym_bind_regs rLp
        have hih := p055_dealloc_prev_loop_at_478 m rb0 paCur saCur hpl hcode hrt hm hsp_al hst_free
          (v0 :: vs') pBuf rLp (List.cons_ne_nil _ _)
          (by clear *- hpLe hp24c; omega) (by clear *- hpLe hpBnd; omega)
          (p055SavedRegs_sret rLp hs58 hx8_rb0) rfl rfl
        refine reaches_bind_framed (by dsimp only [sp0]; sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨r90, hs90, h20_90, h21_90⟩
        have hu_p : (ptsToUninit pBuf (24 * (v0 :: vs').length) ∗
            ptsToUninit (pBuf + BitVec.ofNat 64 (24 * (v0 :: vs').length))
              (24 * (pCap - (v0 :: vs').length))) =
            ptsToUninit pBuf (24 * pCap) := by
          have hadd := (ptsToUninit_add (addr := pBuf) (m := 24 * (v0 :: vs').length)
            (n := 24 * (pCap - (v0 :: vs').length)) (by clear *- hpLe hpBnd; omega)).symm
          rwa [show 24 * (v0 :: vs').length + 24 * (pCap - (v0 :: vs').length) = 24 * pCap
            by clear *- hpLe; omega] at hadd
        sep_rw [Entails.of_eq hu_p]
        have hp_if : (ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) =
            (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) := by
          simp [hp_ne0]
        sep_rw [Entails.of_eq hp_if]
        exact Reaches.mono_pre (by dsimp only [sp0]; sep_frame)
          (hjoin_490 r90 hs90 h20_90 h21_90)
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]
    sym_open_inv as ⟨tail336, _, htail336⟩
    rw [ho1440]
    sym_steps to 0x458
    sym_bind_regs r58
    refine reaches_forget_any (sp0 + 1432#64) (leBytes64 vecNoneNicheWord) 8 (by simp [leBytes64])
      (by (try dsimp [ptsToU64]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (sp0 + 1440#64) tail336 336 htail336 (by sep_frame; exact Entails.rfl) ?_
    have hu344 : (ptsToUninit (sp0 + 1432#64) 8 ∗ ptsToUninit (sp0 + 1440#64) 336) =
        ptsToUninit (sp0 + 1432#64) 344 :=
      (show ptsToUninit (sp0 + 1432#64) 344 =
          ptsToUninit (sp0 + 1432#64) 8 ∗ ptsToUninit (sp0 + 1440#64) 336 from
        uninit_split sp0 1432 8 1776 (by decide) (by omega)).symm
    sep_rw [Entails.of_eq hu344]
    exact Reaches.mono_pre (by sep_frame)
      (hjoin_458 r58 (p055SavedRegs_sret r58 hs1 hx8_rb0) rfl)
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    rw [sessionStructure_eq_head_tail320 m.Block (sp0 + 1432#64) .full sd]
    sym_open_inv [RustVecU8Own] as ⟨cCap, cBuf, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩
    simp only [↓reduceIte]
    sym_steps to 0x44c; sym_branch hcmn
    · exfalso; rw [ofNat64_add_one_ne_zero hs63] at hcmn; cases hcmn
    · have hp_li := pack_rustVecU8Src (block := m.Block) (ptr := sp0 + 1432#64)
        (bufPtr := cBuf) (dq := .full) (cap := cCap) (bs := sd.localIdentityPublic)
        ⟨hs24, hsLe, hs63, hsNe, hsBnd⟩
      simp only [↓reduceIte] at hp_li ⊢
      sep_rw [hp_li]
      have hp_ss : (RustVecU8Own m.Block (sp0 + 1432#64) .full sd.localIdentityPublic ∗
          SessionTail320Own m.Block ((sp0 + 1432#64) + 0x18#64) .full sd) ⊢
          SessionStructureOwn m.Block (sp0 + 1432#64) .full sd := by
        rw [sessionStructure_eq_head_tail320 m.Block (sp0 + 1432#64) .full sd,
            pure_eq_emp hs344, emp_sepConj]
        exact Entails.rfl
      sep_rw [hp_ss]
      sym_steps to 0x454
      sym_call (drop_glue_session_structure_atom_ok m (sp0 + 1432#64) sd paCur saCur hpl halloc hrt hm)
      have hs2 := p055SavedRegs_call hs1 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
      sym_bind_regs r58
      exact Reaches.mono_pre (by sep_frame)
        (hjoin_458 r58 (p055SavedRegs_sret r58 hs2 hx8_rb0) rfl)

/-! ## 2. `DecodeError::from` & `DecodeError::push` Join Lemmas (`+0x3ec`, `+0x3cc`, `+0x59c`, `+0x3c0`, `+0x420`) -/

set_option maxHeartbeats 400000 in
/-- `+0x3ec..+0x3f4 -> +0x430`: calls `DecodeError::push` on `ProstDecodeErrLeOwn m.Block 3`
(spending `≤ malloc 128`) and jumps to `p055_err_at_430`. -/
theorem p055_err_push_at_3ec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (hext : ProtocolMergeExtDeps onExit pl ctx m) (rb0 : MachineRegs)
    (sretPtr slicePtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8)) (w1776 : BitVec 64)
    (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hq0 : q0Bs.length = 16) (hres : optRes = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa_out : physOut ≤ paCur - mallocPhysCost 128)
    (hsa_out : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx0 : r.x0 = rb0.sp - 1904#64 + 1408#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x3ec#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗
        ptsToUninit (sp0 + 16#64) 1008 ∗
        ptsToUninit (sp0 + 1024#64) 16 ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
        ptsToU64 (sp0 + 1408#64) .full errPtr ∗
        ptsToUninit (sp0 + 1416#64) 360 ∗
        ptsToU64 (sp0 + 1776#64) .full w1776 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗
        ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗
        ProstDecodeErrLeOwn m.Block 3 errPtr ∗
        m.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1
  have hst_push := hbounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  have hv3ec := hpl.no_veneers sessionRecordDeserializeAtom.id 0x3ec
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x0 := sp0 + 1408#64, x1 := msgPtr, x2 := msgLen, x3 := fieldPtr, x4 := fieldLen,
      x19 := sretPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx0 hx1 hx2 hx3 hx4 ⊢
    subst hsp_r hx29_r hx0 hx1 hx2 hx3 hx4; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  sym_open_inv [ProstDecodeErrLeOwn] as ⟨kindBytes, cap, es, hno, hlen3, hc0, hc4⟩
  have hc0' : es.length = 0 → cap = 0 := fun hz => hc0 (List.eq_nil_of_length_eq_zero hz)
  have hc4' : es.length ≠ 0 → cap = 4 := fun hnz => hc4 (fun hnil => hnz (by simp [hnil]))
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe
    hlen3 hc0' hc4' (by split <;> omega) (by split <;> omega)
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hpure : sp0 + 1408#64 = sp0 + 1408#64 ∧
      msgPtr = entry.msgPtr ∧ msgLen = entry.msgLen ∧
      fieldPtr = entry.fieldPtr ∧ fieldLen = entry.fieldLen ∧
      ProstPushBudgetOk cap es.length paCur saCur :=
    ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  sym_call (hext.prost_err_push_ok (sp0 + 1408#64) .full errPtr kindBytes cap es entry paCur saCur)
  have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
  sym_steps to 0x430; sym_bind_regs r430
  sep_rw [prostDecodeErrLe_after_push m.Block 4 errPtr kindBytes cap es entry hno (by omega) hcap4]
  sep_rw [prostDecodeErrLe_to_box4 m.Block 4 errPtr]
  refine reaches_forget_any (sp0 + 1408#64) (leBytes64 errPtr) 8 (by simp [leBytes64])
    (by (try dsimp [ptsToU64]); sep_frame; exact Entails.rfl) ?_
  have hu368 : (ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 360) =
      ptsToUninit (sp0 + 1408#64) 368 :=
    (show ptsToUninit (sp0 + 1408#64) 368 =
        ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 360 from
      uninit_split sp0 1408 8 1776 (by decide) (by omega)).symm
  sep_rw [Entails.of_eq hu368]
  exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
    (p055_err_at_430 (r := r430) m rb0 sretPtr slicePtr errPtr dqSlice bs prev curr optRes
      q0Bs w1776 (prostPushPhysAfter cap es.length paCur) (prostPushSlotsAfter cap es.length saCur)
      physOut slotsOut hsp0 hsp_sn hsret368 hq0 hres
      (by split at hpa_post <;> omega) (by split at hsa_post <;> omega)
      hpl hcode halloc hro hrt hm (p055SavedRegs_upd r430 hs1) hx8_rb0 rfl)

set_option maxHeartbeats 400000 in
/-- `+0x3cc..+0x3f4`: pushes `("RecordStructure", "current_session")` onto `ProstDecodeErrLeOwn 3`. -/
theorem p055_err_push_curr_at_3cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (hext : ProtocolMergeExtDeps onExit pl ctx m) (rb0 : MachineRegs)
    (sretPtr slicePtr errPtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8)) (w1776 : BitVec 64)
    (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hq0 : q0Bs.length = 16) (hres : optRes = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa_out : physOut ≤ paCur - mallocPhysCost 128)
    (hsa_out : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr) (hx0 : r.x0 = errPtr) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x3cc#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗
        ptsToUninit (sp0 + 16#64) 1008 ∗
        ptsToUninit (sp0 + 1024#64) 16 ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ptsToU64 (sp0 + 1776#64) .full w1776 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗
        ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗
        ProstDecodeErrLeOwn m.Block 3 errPtr ∗
        m.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have h1904_eq := (sessDeserSubStack_bounds m).1
  obtain ⟨_, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with x0 := errPtr, x19 := sretPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx0 ⊢
    subst hsp_r hx29_r hx0; rw [hx19_r, hx8_rb0]
  rw [hr_eq, show ptsToUninit (sp0 + 1408#64) 368 =
        ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 360 from
      uninit_split sp0 1408 8 1776 (by decide) (by omega)]
  sym_steps to 0x3ec; sym_bind_regs r3ec
  exact Reaches.mono_pre (by dsimp only [sp0]; sep_frame)
    (p055_err_push_at_3ec (r := r3ec) m hext rb0 sretPtr slicePtr errPtr
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_164AtomId) 15#64
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_165AtomId) 15#64
      dqSlice bs prev curr optRes q0Bs w1776 paCur saCur physOut slotsOut
      hsp0 hsp_sn hsret368 hq0 hres hpa128 hsa128 hpa_out hsa_out
      hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3ec hs hx8_rb0) hx8_rb0
      rfl rfl (by dsimp only [r3ec]; rfl) rfl (by dsimp only [r3ec]; rfl))

end LibsignalBinary.Proofs.Protocol.SessionRecord6b
