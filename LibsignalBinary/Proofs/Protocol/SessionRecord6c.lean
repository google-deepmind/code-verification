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
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord6b

/-!
# `SessionRecord::deserialize` Error Kind Wrappers & Success Epilogues (`P055`, `Protocol.SessionRecord6c`)

Proves `p055_err_push_prev_at_59c`, `p055_err_kind_curr_at_3c0`, `p055_err_kind_at_420`, and the
empty (`+0x344`) and outer-EOF (`+0x4f8`) success copy-out epilogues (`+0x354..+0x394 -> +0x4d0`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded ptsTo_append ptsToUninit_add
  sepExists_intro sepImp_mp_symm sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord ProstKindNonOwning
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own ProtoSessionData OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp pack_rustVecU8Src ptsToU64_pair_eq
  ofNat64_add_one_ne_zero reloc_ptsTo reloc_pair)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn prostDecodeErrLe_to_box4)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps chainMergeSubStack
  reaches_materialize_any reaches_forget_any uninit_split prostDecodeErrLe_of_inner0)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_pair64_split)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordDeserializeAtom SessionRecordDeserResultOwn sessDec)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  P055SavedRegs p055SavedRegs_upd p055SavedRegs_call
  P055SavedArea P055Post p055_sp_facts forget_p055_frame p055_epilogue_at_4d0)
open LibsignalBinary.Proofs.Protocol.SessionRecord6b (
  p055SavedRegs_sret p055_err_at_430 p055_err_push_at_3ec p055_err_push_curr_at_3cc)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_164AtomId lanon_c518ed943afc4d1f65a73b0e5cb56628_166AtomId)

attribute [local simp] prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
attribute [local irreducible] chainMergeSubStack sessDeserSubStack

/-! ## 1. `DecodeError::from` & `previous_sessions` Error Joins (`+0x59c`, `+0x3c0`, `+0x420`) -/

set_option maxHeartbeats 400000 in
/-- `+0x59c..+0x5bc -> +0x3ec`: pushes `("RecordStructure", "previous_sessions")`. -/
theorem p055_err_push_prev_at_59c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x59c#64)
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
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_166AtomId) 17#64
      dqSlice bs prev curr optRes q0Bs w1776 paCur saCur physOut slotsOut
      hsp0 hsp_sn hsret368 hq0 hres hpa128 hsa128 hpa_out hsa_out
      hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3ec hs hx8_rb0) hx8_rb0
      rfl rfl (by dsimp only [r3ec]; rfl) rfl (by dsimp only [r3ec]; rfl))

set_option maxHeartbeats 400000 in
/-- `+0x3c0..+0x3c8 -> +0x3cc`: calls `DecodeError::from` on `[sp0 + 1408 .. +1456)` (`malloc 72`),
then pushes `("RecordStructure", "current_session")` (`malloc 128`). -/
theorem p055_err_kind_curr_at_3c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (hext : ProtocolMergeExtDeps onExit pl ctx m) (rb0 : MachineRegs)
    (sretPtr slicePtr kindWord : BitVec 64) (dqSlice : Dfrac)
    (tail40 bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8)) (w1776 : BitVec 64)
    (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hq0 : q0Bs.length = 16) (ht40 : tail40.length = 40)
    (hno : ProstKindNonOwning (leBytes64 kindWord ++ tail40))
    (hres : optRes = none)
    (hpa_in : mallocPhysCost 72 + mallocPhysCost 128 ≤ paCur)
    (hsa_in : mallocSlotsCost 72 + mallocSlotsCost 128 ≤ saCur)
    (hpa_out : physOut ≤ paCur - (mallocPhysCost 72 + mallocPhysCost 128))
    (hsa_out : slotsOut ≤ saCur - (mallocSlotsCost 72 + mallocSlotsCost 128))
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr) (hx8 : r.x8 = kindWord) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x3c0#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗
        ptsToUninit (sp0 + 16#64) 1008 ∗
        ptsToUninit (sp0 + 1024#64) 16 ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
        ptsToUninit (sp0 + 1408#64) 8 ∗
        ptsTo (sp0 + 1416#64) .full tail40 ∗
        ptsToUninit (sp0 + 1456#64) 320 ∗
        ptsToU64 (sp0 + 1776#64) .full w1776 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗
        ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1
  have hst_from := hbounds.2.2.2.2.2.2.2.2.1
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  have hv3c8 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x3c8
  have hb48 : (sp0 + 1408#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1408#64 : BitVec 64).toNat = 1408 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have ho1416 : (sp0 + 1408#64) + 8#64 = sp0 + 1416#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with x8 := kindWord, x19 := sretPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx8 ⊢
    subst hsp_r hx29_r hx8; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  sym_steps to 0x3c8
  have hjoin48 : (ptsTo (sp0 + 1408#64) .full (leBytes64 kindWord) ∗
      ptsTo (sp0 + 1416#64) .full tail40) =
      ptsTo (sp0 + 1408#64) .full (leBytes64 kindWord ++ tail40) := by
    symm; rw [ptsTo_append (bs1 := leBytes64 kindWord) (bs2 := tail40) (by simp [ht40])]
    simp only [Carbon.length_leBytes64]; rw [show BitVec.ofNat 64 8 = (8#64 : BitVec 64) from rfl, ho1416]
  sep_rw [Entails.of_eq hjoin48]
  have hpure_fr : sp0 + 1408#64 = sp0 + 1408#64 ∧ (sp0 + 1408#64).toNat + 48 ≤ 2 ^ 64 ∧
      (leBytes64 kindWord ++ tail40).length = 48 ∧
      mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨rfl, hb48, by simp [ht40], by omega, by omega⟩
  sym_call (hext.prost_err_from_ok (sp0 + 1408#64) .full (leBytes64 kindWord ++ tail40) paCur saCur)
  have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
  sym_bind_regs r3cc
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 3 r3cc.x0 (leBytes64 kindWord ++ tail40) hno]
  refine reaches_forget_any (sp0 + 1408#64) (leBytes64 kindWord ++ tail40) 48 (by simp [ht40])
    (by sep_frame; exact Entails.rfl) ?_
  have hu368 : (ptsToUninit (sp0 + 1408#64) 48 ∗ ptsToUninit (sp0 + 1456#64) 320) =
      ptsToUninit (sp0 + 1408#64) 368 :=
    (show ptsToUninit (sp0 + 1408#64) 368 =
        ptsToUninit (sp0 + 1408#64) 48 ∗ ptsToUninit (sp0 + 1456#64) 320 from
      uninit_split sp0 1408 48 1776 (by decide) (by omega)).symm
  sep_rw [Entails.of_eq hu368]
  exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
    (p055_err_push_curr_at_3cc (r := r3cc) m hext rb0 sretPtr slicePtr r3cc.x0 dqSlice bs
      prev curr optRes q0Bs w1776 (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
      physOut slotsOut hsp0 hsp_sn hsret368 hq0 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode halloc hro hrt hm (p055SavedRegs_upd r3cc hs1) hx8_rb0 rfl)

set_option maxHeartbeats 400000 in
/-- `+0x420..+0x42c -> +0x430`: calls `DecodeError::from` (`malloc 72`) and enters `p055_err_at_430`. -/
theorem p055_err_kind_at_420 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (hext : ProtocolMergeExtDeps onExit pl ctx m) (rb0 : MachineRegs)
    (sretPtr slicePtr kindWord : BitVec 64) (dqSlice : Dfrac)
    (tail40 bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8)) (w1776 : BitVec 64)
    (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hq0 : q0Bs.length = 16) (ht40 : tail40.length = 40)
    (hno : ProstKindNonOwning (leBytes64 kindWord ++ tail40))
    (hres : optRes = none)
    (hpa_in : mallocPhysCost 72 ≤ paCur) (hsa_in : mallocSlotsCost 72 ≤ saCur)
    (hpa_out : physOut ≤ paCur - mallocPhysCost 72)
    (hsa_out : slotsOut ≤ saCur - mallocSlotsCost 72)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr) (hx8 : r.x8 = kindWord) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x420#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗
        ptsToUninit (sp0 + 16#64) 1008 ∗
        ptsToUninit (sp0 + 1024#64) 16 ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
        ptsToUninit (sp0 + 1408#64) 8 ∗
        ptsTo (sp0 + 1416#64) .full tail40 ∗
        ptsToUninit (sp0 + 1456#64) 320 ∗
        ptsToU64 (sp0 + 1776#64) .full w1776 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗
        ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1
  have hst_from := hbounds.2.2.2.2.2.2.2.2.1
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  have hv428 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x428
  have hb48 : (sp0 + 1408#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1408#64 : BitVec 64).toNat = 1408 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have ho1416 : (sp0 + 1408#64) + 8#64 = sp0 + 1416#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with x8 := kindWord, x19 := sretPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx8 ⊢
    subst hsp_r hx29_r hx8; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  sym_steps to 0x428
  have hjoin48 : (ptsTo (sp0 + 1408#64) .full (leBytes64 kindWord) ∗
      ptsTo (sp0 + 1416#64) .full tail40) =
      ptsTo (sp0 + 1408#64) .full (leBytes64 kindWord ++ tail40) := by
    symm; rw [ptsTo_append (bs1 := leBytes64 kindWord) (bs2 := tail40) (by simp [ht40])]
    simp only [Carbon.length_leBytes64]; rw [show BitVec.ofNat 64 8 = (8#64 : BitVec 64) from rfl, ho1416]
  sep_rw [Entails.of_eq hjoin48]
  have hpure_fr : sp0 + 1408#64 = sp0 + 1408#64 ∧ (sp0 + 1408#64).toNat + 48 ≤ 2 ^ 64 ∧
      (leBytes64 kindWord ++ tail40).length = 48 ∧
      mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨rfl, hb48, by simp [ht40], hpa_in, hsa_in⟩
  sym_call (hext.prost_err_from_ok (sp0 + 1408#64) .full (leBytes64 kindWord ++ tail40) paCur saCur)
  have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
  sym_steps to 0x430; sym_bind_regs r430
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 4 r430.x20 (leBytes64 kindWord ++ tail40) hno]
  sep_rw [prostDecodeErrLe_to_box4 m.Block 4 r430.x20]
  refine reaches_forget_any (sp0 + 1408#64) (leBytes64 kindWord ++ tail40) 48 (by simp [ht40])
    (by sep_frame; exact Entails.rfl) ?_
  have hu368 : (ptsToUninit (sp0 + 1408#64) 48 ∗ ptsToUninit (sp0 + 1456#64) 320) =
      ptsToUninit (sp0 + 1408#64) 368 :=
    (show ptsToUninit (sp0 + 1408#64) 368 =
        ptsToUninit (sp0 + 1408#64) 48 ∗ ptsToUninit (sp0 + 1456#64) 320 from
      uninit_split sp0 1408 48 1776 (by decide) (by omega)).symm
  sep_rw [Entails.of_eq hu368]
  exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
    (p055_err_at_430 (r := r430) m rb0 sretPtr slicePtr r430.x20 dqSlice bs
      prev curr optRes q0Bs w1776 (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
      physOut slotsOut hsp0 hsp_sn hsret368 hq0 hres hpa_out hsa_out
      hpl hcode halloc hro hrt hm (p055SavedRegs_upd r430 hs1) hx8_rb0 rfl)

/-! ## 2. Empty (`+0x344`) & Outer-EOF (`+0x4f8`) Success Epilogues -/

set_option maxHeartbeats 400000 in
/-- Empty-slice fast path at `+0x344..+0x394 -> +0x4d0` (`bs = []`, `sessDec [] = some ([], none)`). -/
theorem p055_empty_at_344 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (q0Bs : List (BitVec 8)) (w1776 : BitVec 64)
    (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hq0 : q0Bs.length = 16)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x344#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full q0Bs ∗
        ptsToUninit (sp0 + 16#64) 1008 ∗
        ptsToUninit (sp0 + 1024#64) 16 ∗
        ptsToUninit (sp0 + 1040#64) 368 ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ptsToU64 (sp0 + 1776#64) .full w1776 ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗
        ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice [] ∗
        m.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice [] (sessDec []) physOut slotsOut) := by
  intro sp0
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1; have hst_mc := hbounds.2.1
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  have hv360 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x360
  have hv390 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x390
  have hb16 : (sp0 + 16#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb352 : (sp0 + 352#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (352#64 : BitVec 64).toNat = 352 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb688 : (sp0 + 688#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (688#64 : BitVec 64).toNat = 688 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsret32 : (sretPtr + 32#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [show ptsToUninit (sp0 + 16#64) 1008 =
        ptsToUninit (sp0 + 16#64) 336 ∗ ptsToUninit (sp0 + 352#64) 336 ∗
        ptsToUninit (sp0 + 688#64) 336 by
        rw [uninit_split sp0 16 336 1024 (by decide) (by omega),
            uninit_split sp0 352 336 1024 (by decide) (by omega)],
      show ptsToUninit sretPtr 368 =
        ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
        ptsToUninit (sretPtr + 32#64) 336 by
        rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 352) (by omega),
            uninit_split sretPtr 16 16 368 (by decide) (by omega)]]
  refine reaches_materialize_any (sp0 + 16#64) 336 (by sep_frame; exact Entails.rfl)
    fun uA huA => ?_
  refine reaches_materialize_any (sp0 + 352#64) 336 (by sep_frame; exact Entails.rfl)
    fun uB huB => ?_
  have hmcA : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full uA) :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok .full uA hpl.runtime.sym_memcpy)
  have hmcB : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full uB) :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok .full uB hpl.runtime.sym_memcpy)
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with x19 := sretPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 ⊢
    subst hsp_r hx29_r; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  sym_steps to 0x360
  have hpA : uA.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
      (sp0 + 688#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
      (sp0 + 16#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
    ⟨huA, hb688, hb16⟩
  sym_call hmcA
  have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
  sym_steps to 0x390
  have hpB : uB.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
      (sretPtr + 32#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
      (sp0 + 352#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
    ⟨huB, hsret32, hb352⟩
  sym_call hmcB
  have hs2 := p055SavedRegs_call hs1 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
  sym_steps to 0x4d0; sym_bind_regs rEnd
  refine reaches_forget_any (sp0 + 16#64) uA 336 huA (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 352#64) uB 336 huB (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 688#64) uA 336 huA (by sep_frame; exact Entails.rfl) ?_
  have hu1008 : (ptsToUninit (sp0 + 16#64) 336 ∗ ptsToUninit (sp0 + 352#64) 336 ∗
      ptsToUninit (sp0 + 688#64) 336) = ptsToUninit (sp0 + 16#64) 1008 := by
    symm
    rw [uninit_split sp0 16 336 1024 (by decide) (by omega),
        uninit_split sp0 352 336 1024 (by decide) (by omega)]
  sep_rw [Entails.of_eq hu1008]
  refine forget_p055_frame sp0 q0Bs w1776 (by omega) hq0 (by sep_frame; exact Entails.rfl) ?_
  have hdec_nil : sessDec [] = some ([], none) := rfl
  have hpack_ok : (ptsTo sretPtr .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 32#64) .full uB) ⊢
      SessionRecordDeserResultOwn m.Block sretPtr (sessDec []) := by
    rw [hdec_nil, ptsTo_pair64_split sretPtr 0#64 8#64 (by omega),
        ptsTo_pair64_split (sretPtr + 16#64) 0#64 vecNoneNicheWord
          (by rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [SessionRecordDeserResultOwn, SessionRecordRawOwn, RustVecVecU8Own, OptSessionStructureOwn]
    rw [pure_eq_emp hsret368, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) 0))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ 8#64))
    simp only [↓reduceIte, List.length_nil, sepConj_emp]
    rw [pure_eq_emp ⟨by omega, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩,
        emp_sepConj]
    refine Entails.trans ?_ (Carbon.sepConj_mono_right _ (sepExists_intro _ uB))
    have h344 : (sretPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    rw [pure_eq_emp ⟨h344, huB⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  sep_rw [hpack_ok]
  exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
    (p055_epilogue_at_4d0 (r := rEnd) m rb0 sretPtr slicePtr dqSlice [] (sessDec [])
      paCur saCur physOut slotsOut hsp0 hsp_sn hpa_out hsa_out hcode
      (p055SavedRegs_upd rEnd hs2))

set_option maxHeartbeats 400000 in
/-- Outer-loop EOF at `+0x4f8..+0x520 -> +0x354..+0x394 -> +0x4d0`: copies `SessionRecordRawOwn`
from `sp0 + 1040` into `sretPtr` and returns `some (prev, curr)`. -/
theorem p055_eof_at_4f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8)) (w1776 : BitVec 64)
    (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hq0 : q0Bs.length = 16) (hres : optRes = some (prev, curr))
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x4f8#64)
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
        m.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1; have hst_mc := hbounds.2.1
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hsp_al' : sp0.toNat % 16 = 0 := hsp_al
  have hv518 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x518
  have hv360 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x360
  have hv378 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x378
  have hv390 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x390
  have hb16 : (sp0 + 16#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb352 : (sp0 + 352#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (352#64 : BitVec 64).toNat = 352 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb688 : (sp0 + 688#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (688#64 : BitVec 64).toNat = 688 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb1072 : (sp0 + 1072#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1072#64 : BitVec 64).toNat = 1072 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsret32 : (sretPtr + 32#64).toNat + 336 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have ho1048 : (sp0 + 1040#64) + 8#64 = sp0 + 1048#64 := by rw [BitVec.add_assoc]; rfl
  have ho1056 : (sp0 + 1040#64) + 16#64 = sp0 + 1056#64 := by rw [BitVec.add_assoc]; rfl
  have ho1064x : (sp0 + 1040#64) + 0x18#64 = sp0 + 1064#64 := by rw [BitVec.add_assoc]; rfl
  have ho1072 : (sp0 + 1064#64) + 8#64 = sp0 + 1072#64 := by rw [BitVec.add_assoc]; rfl
  rw [show ptsToUninit (sp0 + 16#64) 1008 =
        ptsToUninit (sp0 + 16#64) 336 ∗ ptsToUninit (sp0 + 352#64) 336 ∗
        ptsToUninit (sp0 + 688#64) 336 by
        rw [uninit_split sp0 16 336 1024 (by decide) (by omega),
            uninit_split sp0 352 336 1024 (by decide) (by omega)],
      show ptsToUninit sretPtr 368 =
        ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
        ptsToUninit (sretPtr + 32#64) 336 by
        rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 352) (by omega),
            uninit_split sretPtr 16 16 368 (by decide) (by omega)]]
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own]
  sym_open_inv as ⟨pCap, pBuf, _, _, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
  simp only [↓reduceIte]; rw [ho1048, ho1056, ho1064x]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with x19 := sretPtr, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 ⊢
    subst hsp_r hx29_r; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
  have hpack_prev : (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf) ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
      (if pCap = 0 then emp
       else RustVecU8SliceOwn m.Block pBuf .full prev ∗
         ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
           m.Block pBuf (24 * pCap))) ⊢
      RustVecVecU8Own m.Block sretPtr .full prev := by
    rw [ptsTo_pair64_split sretPtr (BitVec.ofNat 64 pCap) pBuf (by omega)]
    dsimp only [RustVecVecU8Own]
    refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) pCap)
    refine Entails.trans ?_ (sepExists_intro _ pBuf)
    simp only [↓reduceIte]
    rw [pure_eq_emp ⟨by omega, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩, emp_sepConj]; sep_frame
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]
    sym_open_inv as ⟨tail336, _, htail336⟩
    rw [ho1072]
    refine reaches_materialize_any (sp0 + 352#64) 336 (by sep_frame; exact Entails.rfl)
      fun uB huB => ?_
    have hmcT : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full tail336) :=
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok .full tail336 hpl.runtime.sym_memcpy)
    have hmcB : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full uB) :=
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok .full uB hpl.runtime.sym_memcpy)
    sym_steps to 0x518
    have hp1 : tail336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
        (sp0 + 16#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
        (sp0 + 1072#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
      ⟨htail336, hb16, hb1072⟩
    sym_call hmcT
    have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
    sym_steps to 0x520; sym_branch hcmn_p
    · sym_steps to 0x360
      have hp2 : tail336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
          (sp0 + 688#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
          (sp0 + 16#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
        ⟨htail336, hb688, hb16⟩
      sym_call hmcT
      have hs2 := p055SavedRegs_call hs1 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
      sym_steps to 0x390
      have hp3 : uB.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
          (sretPtr + 32#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
          (sp0 + 352#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
        ⟨huB, hsret32, hb352⟩
      sym_call hmcB
      have hs3 := p055SavedRegs_call hs2 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
      sym_steps to 0x4d0; sym_bind_regs rEnd
      refine reaches_forget_any (sp0 + 16#64) tail336 336 htail336 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 352#64) uB 336 huB (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 688#64) tail336 336 htail336 (by sep_frame; exact Entails.rfl) ?_
      have hhdr32 : (ptsToU64 (sp0 + 1040#64) .full (BitVec.ofNat 64 pCap) ∗
          ptsToU64 (sp0 + 1048#64) .full pBuf ∗
          ptsToU64 (sp0 + 1056#64) .full (BitVec.ofNat 64 prev.length) ∗
          ptsToU64 (sp0 + 1064#64) .full vecNoneNicheWord) =
          ptsTo (sp0 + 1040#64) .full
            (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf ++
              leBytes64 (BitVec.ofNat 64 prev.length) ++ leBytes64 vecNoneNicheWord) := by
        dsimp only [ptsToU64]
        rw [← ho1048, ← ho1056, ← ho1064x,
            ptsTo_append (addr := sp0 + 1040#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf ++
                leBytes64 (BitVec.ofNat 64 prev.length))
              (bs2 := leBytes64 vecNoneNicheWord) (by simp),
            ptsTo_append (addr := sp0 + 1040#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf)
              (bs2 := leBytes64 (BitVec.ofNat 64 prev.length)) (by simp),
            ptsTo_append (addr := sp0 + 1040#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 pCap)) (bs2 := leBytes64 pBuf) (by simp)]
        simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd, sepConj_assoc]
      sep_rw [Entails.of_eq hhdr32]
      refine reaches_forget_any (sp0 + 1040#64)
        (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf ++
          leBytes64 (BitVec.ofNat 64 prev.length) ++ leBytes64 vecNoneNicheWord)
        32 (by simp) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (sp0 + 1072#64) tail336 336 htail336 (by sep_frame; exact Entails.rfl) ?_
      have hu1008 : (ptsToUninit (sp0 + 16#64) 336 ∗ ptsToUninit (sp0 + 352#64) 336 ∗
          ptsToUninit (sp0 + 688#64) 336) = ptsToUninit (sp0 + 16#64) 1008 := by
        symm
        rw [uninit_split sp0 16 336 1024 (by decide) (by omega),
            uninit_split sp0 352 336 1024 (by decide) (by omega)]
      have hu368 : (ptsToUninit (sp0 + 1040#64) 32 ∗ ptsToUninit (sp0 + 1072#64) 336) =
          ptsToUninit (sp0 + 1040#64) 368 :=
        (show ptsToUninit (sp0 + 1040#64) 368 =
            ptsToUninit (sp0 + 1040#64) 32 ∗ ptsToUninit (sp0 + 1072#64) 336 from
          uninit_split sp0 1040 32 1408 (by decide) (by omega)).symm
      sep_rw [Entails.of_eq hu1008]; sep_rw [Entails.of_eq hu368]
      refine forget_p055_frame sp0 q0Bs w1776 (by omega) hq0 (by sep_frame; exact Entails.rfl) ?_
      subst hres
      rw [ptsTo_pair64_split (sretPtr + 16#64) (BitVec.ofNat 64 prev.length) vecNoneNicheWord
            (by rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [hpack_prev]
      have hpack_none : (ptsToU64 (sretPtr + 24#64) .full vecNoneNicheWord ∗
          ptsTo (sretPtr + 32#64) .full uB) ⊢
          OptSessionStructureOwn m.Block (sretPtr + 0x18#64) .full none := by
        dsimp only [OptSessionStructureOwn]
        refine Entails.trans ?_ (sepExists_intro _ uB)
        have h344 : (sretPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
        rw [pure_eq_emp ⟨h344, huB⟩, emp_sepConj]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      sep_rw [hpack_none]
      have hpack_rec : (RustVecVecU8Own m.Block sretPtr .full prev ∗
          OptSessionStructureOwn m.Block (sretPtr + 0x18#64) .full none) ⊢
          SessionRecordDeserResultOwn m.Block sretPtr (some (prev, none)) := by
        dsimp only [SessionRecordDeserResultOwn, SessionRecordRawOwn]
        rw [pure_eq_emp hsret368, emp_sepConj]; exact Entails.rfl
      sep_rw [hpack_rec]
      exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
        (p055_epilogue_at_4d0 (r := rEnd) m rb0 sretPtr slicePtr dqSlice bs (some (prev, none))
          paCur saCur physOut slotsOut hsp0 hsp_sn hpa_out hsa_out hcode
          (p055SavedRegs_upd rEnd hs3))
    · exfalso
      have hne := ofNat64_add_one_ne_zero hp63
      simp only [bne_eq_false_iff_eq] at hcmn_p
      rw [hcmn_p] at hne; simp at hne
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    rw [sessionStructure_eq_head_tail320 m.Block (sp0 + 1064#64) .full sd]
    sym_open_inv [RustVecU8Own] as ⟨sCap, sBuf, _, _, hsLe, hs63, hsNe, hsBnd⟩
    simp only [↓reduceIte]
    have hrel336 := reloc_pair
      (reloc_ptsTo .full (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)))
      (reloc_sessionTail320 m.Block .full sd) (sp0 + 1072#64) (sretPtr + 32#64)
      (by simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd]; exact hsret32)
    dsimp only at hrel336
    simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd] at hrel336
    rw [show BitVec.ofNat 64 16 = (16#64 : BitVec 64) from rfl,
        show (sp0 + 1072#64) + 16#64 = (sp0 + 1064#64) + 0x18#64 by clear *- ; bv_omega,
        show (sretPtr + 32#64) + 16#64 = sretPtr + 48#64 by clear *- ; bv_omega] at hrel336
    have hp1072 : (ptsToU64 ((sp0 + 1064#64) + 8#64) .full sBuf ∗
        ptsToU64 ((sp0 + 1064#64) + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) =
        ptsTo (sp0 + 1072#64) .full
          (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) := by
      rw [ho1072, show (sp0 + 1064#64) + 16#64 = (sp0 + 1072#64) + 8#64 by clear *- ; bv_omega]
      exact ptsToU64_pair_eq _ _ _
    sep_rw [Entails.of_eq hp1072]; sep_rw [hrel336]
    sym_open_inv as ⟨raw336, hraw336⟩
    have hmcR : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full raw336) :=
      AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
        (memcpy_uninit_sym_ok .full raw336 hpl.runtime.sym_memcpy)
    sym_steps to 0x518
    have hp1 : raw336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
        (sp0 + 16#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
        (sp0 + 1072#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
      ⟨hraw336, hb16, hb1072⟩
    sym_call hmcR
    have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
    sym_steps to 0x520; sym_branch hcmn_p
    · sym_steps to 0x360
      have hp2 : raw336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
          (sp0 + 688#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
          (sp0 + 16#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
        ⟨hraw336, hb688, hb16⟩
      sym_call hmcR
      have hs2 := p055SavedRegs_call hs1 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
      sym_steps to 0x368; sym_branch hcmn_s
      · exfalso; rw [ofNat64_add_one_ne_zero hs63] at hcmn_s; cases hcmn_s
      · sym_steps to 0x378
        have hp3 : raw336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
            (sp0 + 352#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
            (sp0 + 688#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
          ⟨hraw336, hb352, hb688⟩
        sym_call hmcR
        have hs3 := p055SavedRegs_call hs2 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
        sym_steps to 0x390
        have hp4 : raw336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
            (sretPtr + 32#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
            (sp0 + 352#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 :=
          ⟨hraw336, hsret32, hb352⟩
        sym_call hmcR
        have hs4 := p055SavedRegs_call hs3 ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
        sym_steps to 0x4d0; sym_bind_regs rEnd
        refine reaches_forget_any (sp0 + 16#64) raw336 336 hraw336 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_any (sp0 + 352#64) raw336 336 hraw336 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_any (sp0 + 688#64) raw336 336 hraw336 (by sep_frame; exact Entails.rfl) ?_
        have hhdr32 : (ptsToU64 (sp0 + 1040#64) .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 (sp0 + 1048#64) .full pBuf ∗
            ptsToU64 (sp0 + 1056#64) .full (BitVec.ofNat 64 prev.length) ∗
            ptsToU64 (sp0 + 1064#64) .full (BitVec.ofNat 64 sCap)) =
            ptsTo (sp0 + 1040#64) .full
              (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf ++
                leBytes64 (BitVec.ofNat 64 prev.length) ++ leBytes64 (BitVec.ofNat 64 sCap)) := by
          dsimp only [ptsToU64]
          rw [← ho1048, ← ho1056, ← ho1064x,
              ptsTo_append (addr := sp0 + 1040#64) (dq := .full)
                (bs1 := leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf ++
                  leBytes64 (BitVec.ofNat 64 prev.length))
                (bs2 := leBytes64 (BitVec.ofNat 64 sCap)) (by simp),
              ptsTo_append (addr := sp0 + 1040#64) (dq := .full)
                (bs1 := leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf)
                (bs2 := leBytes64 (BitVec.ofNat 64 prev.length)) (by simp),
              ptsTo_append (addr := sp0 + 1040#64) (dq := .full)
                (bs1 := leBytes64 (BitVec.ofNat 64 pCap)) (bs2 := leBytes64 pBuf) (by simp)]
          simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd, sepConj_assoc]
        sep_rw [Entails.of_eq hhdr32]
        refine reaches_forget_any (sp0 + 1040#64)
          (leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pBuf ++
            leBytes64 (BitVec.ofNat 64 prev.length) ++ leBytes64 (BitVec.ofNat 64 sCap))
          32 (by simp) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_any (sp0 + 1072#64) raw336 336 hraw336 (by sep_frame; exact Entails.rfl) ?_
        have hu1008 : (ptsToUninit (sp0 + 16#64) 336 ∗ ptsToUninit (sp0 + 352#64) 336 ∗
            ptsToUninit (sp0 + 688#64) 336) = ptsToUninit (sp0 + 16#64) 1008 := by
          symm
          rw [uninit_split sp0 16 336 1024 (by decide) (by omega),
              uninit_split sp0 352 336 1024 (by decide) (by omega)]
        have hu368 : (ptsToUninit (sp0 + 1040#64) 32 ∗ ptsToUninit (sp0 + 1072#64) 336) =
            ptsToUninit (sp0 + 1040#64) 368 :=
          (show ptsToUninit (sp0 + 1040#64) 368 =
              ptsToUninit (sp0 + 1040#64) 32 ∗ ptsToUninit (sp0 + 1072#64) 336 from
            uninit_split sp0 1040 32 1408 (by decide) (by omega)).symm
        sep_rw [Entails.of_eq hu1008]; sep_rw [Entails.of_eq hu368]
        refine forget_p055_frame sp0 q0Bs w1776 (by omega) hq0 (by sep_frame; exact Entails.rfl) ?_
        subst hres
        rw [ptsTo_pair64_split (sretPtr + 16#64) (BitVec.ofNat 64 prev.length)
              (BitVec.ofNat 64 sCap)
              (by rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
                      Nat.mod_eq_of_lt (by omega)]; omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_rw [hpack_prev]
        have hwand : (ptsTo (sretPtr + 32#64) .full raw336 ∗
            (ptsTo (sretPtr + 32#64) .full raw336 -∗
              (ptsTo (sretPtr + 32#64) .full
                  (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
                SessionTail320Own m.Block (sretPtr + 48#64) .full sd))) ⊢
            (ptsToU64 ((sretPtr + 0x18#64) + 8#64) .full sBuf ∗
              ptsToU64 ((sretPtr + 0x18#64) + 16#64) .full
                (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
              SessionTail320Own m.Block ((sretPtr + 0x18#64) + 0x18#64) .full sd) := by
          refine Entails.trans (sepImp_mp_symm _ _) ?_
          rw [← ptsToU64_pair_eq]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; exact Entails.rfl
        sep_rw [hwand]
        have h344 : (sretPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
        have hp_li := pack_rustVecU8Src (block := m.Block) (ptr := sretPtr + 0x18#64)
          (bufPtr := sBuf) (dq := .full) (cap := sCap) (bs := sd.localIdentityPublic)
          ⟨by omega, hsLe, hs63, hsNe, hsBnd⟩
        simp only [↓reduceIte] at hp_li ⊢
        rw [show sretPtr + 24#64 = sretPtr + 0x18#64 from rfl]
        sep_rw [hp_li]
        have hpack_rec : (RustVecVecU8Own m.Block sretPtr .full prev ∗
            RustVecU8Own m.Block (sretPtr + 0x18#64) .full sd.localIdentityPublic ∗
            SessionTail320Own m.Block ((sretPtr + 0x18#64) + 0x18#64) .full sd) ⊢
            SessionRecordDeserResultOwn m.Block sretPtr (some (prev, some sd)) := by
          dsimp only [SessionRecordDeserResultOwn, SessionRecordRawOwn, OptSessionStructureOwn]
          rw [sessionStructure_eq_head_tail320 m.Block (sretPtr + 0x18#64) .full sd,
              pure_eq_emp hsret368, emp_sepConj, pure_eq_emp h344, emp_sepConj]; sep_frame
        sep_rw [hpack_rec]
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (p055_epilogue_at_4d0 (r := rEnd) m rb0 sretPtr slicePtr dqSlice bs
            (some (prev, some sd)) paCur saCur physOut slotsOut hsp0 hsp_sn hpa_out hsa_out hcode
            (p055SavedRegs_upd rEnd hs4))
    · exfalso
      have hne := ofNat64_add_one_ne_zero hp63
      simp only [bne_eq_false_iff_eq] at hcmn_p
      rw [hcmn_p] at hne; simp at hne

end LibsignalBinary.Proofs.Protocol.SessionRecord6c
