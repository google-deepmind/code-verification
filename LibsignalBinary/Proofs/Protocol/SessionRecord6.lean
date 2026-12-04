/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord4
import LibsignalBinary.Proofs.Protocol.SessionRecord6c
import LibsignalBinary.Proofs.Protocol.SessionRecord6i
import GeneratedLean.ProtocolAtoms

/-!
# `SessionRecord::deserialize` Top-Level Proofs (`P055`, `Protocol.SessionRecord6`)

Completes the `0-sorry` proof of `SessionRecord::deserialize` (`P055`, `378` insns):
- `session_record_deserialize_gen_atom_ok` & `session_record_deserialize_gen_sym_ok`:
  parameterized over `RecordDeserCodecs` so both unpooled `ProtocolSessionRecordCodecs` and
  `PoolAlloc`'s pooled `mkCodecPoolIface` codecs instantiate with zero proof duplication;
- `session_record_deserialize_atom_ok` & `session_record_deserialize_sym_ok`:
  stateless specialization for `ProtocolSessionRecordCodecs` with `AbiSpec` `100%` `rfl`-identical
  to `Cli.StoresSpecs.sessionRecordDeserializeSpec`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded ptsToUninit_add
  pure_sepConj_intro_left sepExists_intro sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProtoSessionData RustVecVecU8Own OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_pure_4th)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP
  varintErrPhys varintErrSlots bytesFieldPhys bytesFieldSlots
  ssMergeFieldPhys ssMergeFieldSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  reaches_materialize_any reaches_forget_any uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_pair64_split)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionRecordDeserializeSym sessionRecordDeserializeAtom
  sessDec grow24Phys grow24Slots recordFieldPhys recordFieldSlots
  recordDecodePhys recordDecodeSlots ProtocolSessionRecordCodecs)
open LibsignalBinary.Proofs.Protocol.SessionRecord4 (stackBelow_peek)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessionRecordDeserializeSpec sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  RecordDeserCodecs recordFieldGenPhys recordFieldGenSlots recordDecodeGenPhys recordDecodeGenSlots
  cst16_off250_extract cst16_off250_le128
  P055SavedRegs P055SavedArea p055_sp_facts)
open LibsignalBinary.Proofs.Protocol.SessionRecord6c (p055_empty_at_344)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  optSsMaxVecLen sp0_add1040_props RecordDeserEnv
  ofCodecs_Heap ofCodecs_floorP ofCodecs_floorS
  ofCodecs_recordDecodeP_eq ofCodecs_recordDecodeS_eq)
open LibsignalBinary.Proofs.Protocol.SessionRecord6i (p055_outer_loop_at_078)
open LibsignalBinary.Generated.Protocol (cst16_off250Atom cst16_off250AtomId)

attribute [local irreducible] sessDeserSubStack

/-! ## 1. Unified `RecordDeserEnv` Entry & Generalized `RecordDeserCodecs` Contract -/

set_option maxHeartbeats 400000 in
/-- Unified `0-sorry` atom contract for `P055` `SessionRecord::deserialize`, parameterized by an
entry transition `hEnter` from `m.Heap physAvail slotsAvail` into any `RecordDeserEnv` (both
stateless `RecordDeserCodecs` and `.gib2` pooled `DeserHeap0` / `DeserErr`). -/
theorem session_record_deserialize_unified_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hEnter : ∀ (b0 : BitVec 8) (rest : List (BitVec 8)) (pc : BitVec 64) (P F : SepProp)
        (post : BitVec 64 → SepProp),
      bs = b0 :: rest → bs.length ≤ FILE_CAP →
      codecPhys ≤ physAvail → codecSlots ≤ slotsAvail →
      (P ⊢ m.Heap physAvail slotsAvail ∗ F) →
      (∀ (R : RecordDeserEnv onExit pl ctx m (physAvail - codecPhys) (slotsAvail - codecSlots))
         (pa0 sa0 : Nat),
        R.recordDecodeP bs ≤ pa0 → R.recordDecodeS bs ≤ sa0 →
        R.floorP ≤ pa0 - R.recordDecodeP bs → R.floorS ≤ sa0 - R.recordDecodeS bs →
        Reaches onExit pc (R.Heap pa0 sa0 ∗ F) post) →
      Reaches onExit pc P post)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [sessionRecordDeserializeSpec]
  refine reaches_pure_4th
    fun ⟨hx8, hx0, hx1, hsret368, hbnd, hbs_fc, hpa_in, hsa_in⟩ => ?_
  change Reaches onExit _
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (sessDeserStackNeed m) ∗ _)
    (SessionRecord6a.P055Post m rb0 sretPtr slicePtr dqSlice bs (sessDec bs)
      (physAvail - codecPhys) (slotsAvail - codecSlots))
  sep_rw [stackBelow_peek rb0.sp (sessDeserStackNeed m)]
  sym_open_inv as ⟨hsp_sn⟩
  have h1904_eq := (sessDeserSubStack_bounds m).1
  have h1904_le : 1904 ≤ sessDeserStackNeed m := by omega
  sym_stack_alloc 1904
  rw [show sessDeserStackNeed m - 1904 = sessDeserSubStack m by omega]
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  let sp0 : BitVec 64 := rb0.sp - 1904#64
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp96 : rb0.sp - 96#64 = sp0 + 1808#64 := by dsimp only [sp0]; clear *- ; bv_omega
  sym_steps to 0x020
  rw [hx8, hx0, hx1]
  simp only [hsp96, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← hsp0_def]
  have hex250 : ctx ⊢ ptsTo (pl.atomAddr cst16_off250AtomId) .discarded cst16_off250Atom.bytes :=
    Entails.trans hro (cst16_off250_extract hpl)
  have hdup250 : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_off250AtomId) .discarded cst16_off250Atom.bytes :=
    Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
      (Carbon.sepConj_mono_right ctx hex250)
  sep_rw [hdup250]
  rw [show ptsToUninit sp0 1808 =
        ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗
        ptsToUninit (sp0 + 16#64) 1008 ∗
        ptsToUninit (sp0 + 1024#64) 8 ∗ ptsToUninit (sp0 + 1032#64) 8 ∗
        ptsToUninit (sp0 + 1040#64) 8 ∗ ptsToUninit (sp0 + 1048#64) 8 ∗
        ptsToUninit (sp0 + 1056#64) 16 ∗ ptsToUninit (sp0 + 1072#64) 336 ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ptsToUninit (sp0 + 1776#64) 8 ∗ ptsToUninit (sp0 + 1784#64) 24 by
      rw [ptsToUninit_add (addr := sp0) (m := 8) (n := 1800) (by omega),
          uninit_split sp0 8 8 1808 (by decide) (by omega),
          uninit_split sp0 16 1008 1808 (by decide) (by omega),
          uninit_split sp0 1024 8 1808 (by decide) (by omega),
          uninit_split sp0 1032 8 1808 (by decide) (by omega),
          uninit_split sp0 1040 8 1808 (by decide) (by omega),
          uninit_split sp0 1048 8 1808 (by decide) (by omega),
          uninit_split sp0 1056 16 1808 (by decide) (by omega),
          uninit_split sp0 1072 336 1808 (by decide) (by omega),
          uninit_split sp0 1408 368 1808 (by decide) (by omega),
          uninit_split sp0 1776 8 1808 (by decide) (by omega)]]
  sym_steps to 0x038
  refine reaches_forget_any sp0 (leBytes64 0#64) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  have hu16 : (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8) = ptsToUninit sp0 16 :=
    (ptsToUninit_add (addr := sp0) (m := 8) (n := 8) (by omega)).symm
  sep_rw [Entails.of_eq hu16]
  sym_steps to 0x054
  have h250_id : leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0) =
      cst16_off250Atom.bytes := by decide
  have hsp0_q0 : ptsTo sp0 .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) =
      ptsTo sp0 .full cst16_off250Atom.bytes := by rw [h250_id]
  sep_rw [Entails.of_eq hsp0_q0]
  rcases bs with _ | ⟨b0, rest⟩
  · -- `bs = []` -> `+0x054: cbz x1, #0x344`:
    sym_branch
    sym_bind_regs r344
    refine reaches_forget_any (sp0 + 1024#64) (leBytes64 slicePtr) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (sp0 + 1032#64) (leBytes64 0#64) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (sp0 + 1040#64) (leBytes64 0#64) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (sp0 + 1048#64)
      (leBytes64 (BitVec.zeroExtend 64 8#32)) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (sp0 + 1056#64)
      (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) 16 (by simp [leBytes128])
      (by sep_frame; exact Entails.rfl) ?_
    have hu1024 : (ptsToUninit (sp0 + 1024#64) 8 ∗ ptsToUninit (sp0 + 1032#64) 8) =
        ptsToUninit (sp0 + 1024#64) 16 :=
      (show ptsToUninit (sp0 + 1024#64) 16 =
          ptsToUninit (sp0 + 1024#64) 8 ∗ ptsToUninit (sp0 + 1032#64) 8 from
        uninit_split sp0 1024 8 1040 (by decide) (by omega)).symm
    have hu1040 : (ptsToUninit (sp0 + 1040#64) 8 ∗ ptsToUninit (sp0 + 1048#64) 8 ∗
        ptsToUninit (sp0 + 1056#64) 16 ∗ ptsToUninit (sp0 + 1072#64) 336) =
        ptsToUninit (sp0 + 1040#64) 368 := by
      symm
      rw [uninit_split sp0 1040 8 1408 (by decide) (by omega),
          uninit_split sp0 1048 8 1408 (by decide) (by omega),
          uninit_split sp0 1056 16 1408 (by decide) (by omega)]
    sep_rw [Entails.of_eq hu1024]; sep_rw [Entails.of_eq hu1040]
    have hs344 : P055SavedRegs rb0 r344 :=
      ⟨rfl, rfl, hx8.symm, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
      (p055_empty_at_344 (r := r344) m rb0 sretPtr slicePtr dqSlice
        cst16_off250Atom.bytes (sp0 + 1024#64)
        physAvail slotsAvail (physAvail - codecPhys) (slotsAvail - codecSlots)
        hsp0 hsp_sn hsret368 (by decide) (Nat.sub_le _ _) (Nat.sub_le _ _)
        hpl hcode hrt hs344 hx8)
  · -- `bs = b0 :: rest` -> `+0x058..+0x074 -> +0x078` (`p055_outer_loop_at_078`):
    have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
    have hbs_lt64 : (b0 :: rest).length < 2 ^ 64 := by unfold FILE_CAP at hbs_fc; omega
    sym_branch hcbz1
    · exfalso
      simp only [beq_iff_eq] at hcbz1
      have ht := congrArg BitVec.toNat hcbz1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hbs_lt64)] at ht; simp at ht
    · refine reaches_materialize_any (sp0 + 1072#64) 336 (by sep_frame; exact Entails.rfl)
        fun tail336 ht336 => ?_
      sym_steps to 0x078; sym_bind_regs r78
      obtain ⟨_, _, _, _, h1040_368⟩ := sp0_add1040_props hsp_al hf1904
      have h1056_eq : ptsTo (sp0 + 1056#64) .full
          (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) =
          (ptsToU64 (sp0 + 1056#64) .full 0#64 ∗
            ptsToU64 (sp0 + 1064#64) .full vecNoneNicheWord) := by
        rw [cst16_off250_le128,
            ptsTo_pair64_split (sp0 + 1056#64) 0#64 vecNoneNicheWord
              (by rw [BitVec.toNat_add, show (1056#64 : BitVec 64).toNat = 1056 from rfl,
                      Nat.mod_eq_of_lt (by omega)]; omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq h1056_eq]
      have hpack_rec :
          (ptsToU64 (sp0 + 1040#64) .full 0#64 ∗
            ptsToU64 (sp0 + 1048#64) .full (BitVec.zeroExtend 64 8#32) ∗
            ptsToU64 (sp0 + 1056#64) .full 0#64 ∗
            ptsToU64 (sp0 + 1064#64) .full vecNoneNicheWord ∗
            ptsTo (sp0 + 1072#64) .full tail336) ⊢
          SessionRecordRawOwn m.Block (sp0 + 1040#64) .full [] none := by
        dsimp only [SessionRecordRawOwn, RustVecVecU8Own, OptSessionStructureOwn]
        rw [pure_eq_emp h1040_368, emp_sepConj]
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) 0))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ 8#64))
        simp only [↓reduceIte, List.length_nil, sepConj_emp]
        have h1040_24 : (sp0 + 1040#64).toNat + 24 ≤ 2 ^ 64 := by omega
        have h1064_344 : ((sp0 + 1040#64) + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by
          rw [BitVec.add_assoc]; change (sp0 + 1064#64).toNat + 344 ≤ 2 ^ 64
          rw [BitVec.toNat_add, show (1064#64 : BitVec 64).toNat = 1064 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
        rw [pure_eq_emp ⟨h1040_24, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩,
            emp_sepConj]
        refine Entails.trans ?_ (Carbon.sepConj_mono_right _ (sepExists_intro _ tail336))
        rw [pure_eq_emp ⟨h1064_344, ht336⟩, emp_sepConj]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hz8 : BitVec.zeroExtend 64 8#32 = (8#64 : BitVec 64) := rfl
        rw [hz8]; sep_frame
      sep_rw [hpack_rec]
      have h1024_16 : (sp0 + 1024#64).toNat + 16 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (1024#64 : BitVec 64).toNat = 1024 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have h1776_8 : (sp0 + 1776#64).toNat + 8 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (1776#64 : BitVec 64).toNat = 1776 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hpack_cur :
          (ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
            ptsToU64 (sp0 + 1024#64) .full slicePtr ∗
            ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 (b0 :: rest).length)) ⊢
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 ((b0 :: rest).length - (b0 :: rest).length))
            (b0 :: rest) := by
        simp only [Nat.sub_self, BitVec.add_zero]
        have ho1032 : (sp0 + 1024#64) + 8#64 = sp0 + 1032#64 := by rw [BitVec.add_assoc]; rfl
        unfold ProstBufCursorOwn; rw [ho1032]
        exact pure_sepConj_intro_left ⟨h1776_8, h1024_16, hbnd⟩ (by sep_frame)
      sep_rw [hpack_cur]
      refine hEnter b0 rest _ _ _ _ rfl hbs_fc hpa_in hsa_in (by sep_frame; exact Entails.rfl)
        fun R pa0 sa0 hpa0 hsa0 hfl0P hfl0S => ?_
      have hs78 : P055SavedRegs rb0 r78 :=
        ⟨rfl, rfl, hx8.symm, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
        (p055_outer_loop_at_078 m R rb0 sretPtr slicePtr dqSlice (b0 :: rest)
          (sessDec (b0 :: rest)) hsp0 hsp_sn hsret368 hbs_fc hbnd hpl hcode halloc hro hrt hm hx8
          ((b0 :: rest).length + 1) (r := r78) [] none (b0 :: rest) pa0 sa0
          hne (Nat.lt_succ_self _) (Nat.le_refl _) (by simp)
          (by simpa using hbs_fc) (by simpa [optSsMaxVecLen] using hbs_fc) rfl
          hpa0 hsa0 hfl0P hfl0S
          hs78 rfl rfl rfl rfl rfl rfl rfl rfl)

/-- Generalized `0-sorry` atom contract for `P055` `SessionRecord::deserialize`, parameterized over
`RecordDeserCodecs` via `session_record_deserialize_unified_atom_ok`. -/
theorem session_record_deserialize_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat}
    {bPhys : Nat → Nat} {bSlots : Nat} {gPhys gSlots : Nat → Nat}
    (rc : RecordDeserCodecs onExit pl ctx m ssPhys ssSlots bPhys bSlots gPhys gSlots)
    (hb72_p : ∀ n, mallocPhysCost 72 ≤ bPhys n)
    (hb72_s : mallocSlotsCost 72 ≤ bSlots)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hcp : recordDecodeGenPhys ssPhys bPhys gPhys bs ≤ codecPhys)
    (hcs : recordDecodeGenSlots ssSlots bSlots gSlots bs ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) :=
  session_record_deserialize_unified_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots
    (fun _ _ _ _ _ _ _ _ hpa_in hsa_in hex hk =>
      let R := RecordDeserEnv.ofCodecs m rc hb72_p hb72_s
        (physAvail - codecPhys) (slotsAvail - codecSlots)
      have hH := ofCodecs_Heap m rc hb72_p hb72_s (physAvail - codecPhys) (slotsAvail - codecSlots)
      have hfp := ofCodecs_floorP m rc hb72_p hb72_s (physAvail - codecPhys) (slotsAvail - codecSlots)
      have hfs := ofCodecs_floorS m rc hb72_p hb72_s (physAvail - codecPhys) (slotsAvail - codecSlots)
      have hdp := ofCodecs_recordDecodeP_eq m rc hb72_p hb72_s
        (physAvail - codecPhys) (slotsAvail - codecSlots) bs
      have hds := ofCodecs_recordDecodeS_eq m rc hb72_p hb72_s
        (physAvail - codecPhys) (slotsAvail - codecSlots) bs
      Reaches.mono_pre (by rw [hH]; exact hex)
        (hk R physAvail slotsAvail
          (by rw [hdp]; exact Nat.le_trans hcp hpa_in)
          (by rw [hds]; exact Nat.le_trans hcs hsa_in)
          (by rw [hfp, hdp]; exact Nat.sub_le_sub_left hcp physAvail)
          (by rw [hfs, hds]; exact Nat.sub_le_sub_left hcs slotsAvail)))
    hpl halloc hsess hro hrt hm

/-- Symbol-addressed generalized `RecordDeserCodecs` contract for `P055`. -/
theorem session_record_deserialize_gen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat}
    {bPhys : Nat → Nat} {bSlots : Nat} {gPhys gSlots : Nat → Nat}
    (rc : RecordDeserCodecs onExit pl ctx m ssPhys ssSlots bPhys bSlots gPhys gSlots)
    (hb72_p : ∀ n, mallocPhysCost 72 ≤ bPhys n)
    (hb72_s : mallocSlotsCost 72 ≤ bSlots)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hcp : recordDecodeGenPhys ssPhys bPhys gPhys bs ≤ codecPhys)
    (hcs : recordDecodeGenSlots ssSlots bSlots gSlots bs ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_gen_atom_ok m rc hb72_p hb72_s sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots hcp hcs hpl halloc hsess hro hrt hm

/-! ## 2. Stateless `ProtocolSessionRecordCodecs` Specialization (`Cli.StoresSpecs`-Aligned) -/

theorem recordDecodeGenPhys_stateless_eq (bs : List (BitVec 8)) :
    recordDecodeGenPhys (ssMergeFieldPhys 99) bytesFieldPhys grow24Phys bs =
      recordDecodePhys bs := by
  have hf : recordFieldGenPhys (ssMergeFieldPhys 99) bytesFieldPhys grow24Phys =
      recordFieldPhys := by funext st tag wt b; rfl
  unfold recordDecodeGenPhys recordDecodePhys; rw [hf]

theorem recordDecodeGenSlots_stateless_eq (bs : List (BitVec 8)) :
    recordDecodeGenSlots (ssMergeFieldSlots 99) bytesFieldSlots grow24Slots bs =
      recordDecodeSlots bs := by
  have hf : recordFieldGenSlots (ssMergeFieldSlots 99) bytesFieldSlots grow24Slots =
      recordFieldSlots := by funext st tag wt b; rfl
  unfold recordDecodeGenSlots recordDecodeSlots; rw [hf]

/-- Stateless `0-sorry` atom contract for `P055` `SessionRecord::deserialize`. -/
theorem session_record_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hcp : recordDecodePhys bs ≤ codecPhys)
    (hcs : recordDecodeSlots bs ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) :=
  session_record_deserialize_gen_atom_ok m
    (RecordDeserCodecs.ofStateless codecs hpl.runtime hrt hm)
    (fun n => by unfold bytesFieldPhys varintErrPhys; omega)
    (by unfold bytesFieldSlots varintErrSlots; omega)
    sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots
    (by rwa [recordDecodeGenPhys_stateless_eq])
    (by rwa [recordDecodeGenSlots_stateless_eq])
    hpl halloc hsess hro hrt hm

/-- Stateless symbol-addressed `0-sorry` contract for `P055` (`pl.symAddr sessionRecordDeserializeSym`),
with `AbiSpec` `100%` `rfl`-identical to `Cli.StoresSpecs.sessionRecordDeserializeSpec`. -/
theorem session_record_deserialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hcp : recordDecodePhys bs ≤ codecPhys)
    (hcs : recordDecodeSlots bs ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_atom_ok m codecs sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots hcp hcs hpl halloc hsess hro hrt hm

end LibsignalBinary.Proofs.Protocol.SessionRecord6
