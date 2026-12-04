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
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord6b
import LibsignalBinary.Proofs.Protocol.SessionRecord6c
import LibsignalBinary.Proofs.Protocol.SessionRecord6e
import LibsignalBinary.Proofs.Protocol.SessionRecord6h

/-!
# `SessionRecord::deserialize` Outer Key Varint & Message Loop (`P055`, `Protocol.SessionRecord6i`)

Proves `p055_outer_key_varint_at_078` (`+0x078..+0x0d8`, `+0x314..+0x324`, `+0x528`) and the
inductive outer message loop `p055_outer_loop_at_078` (`+0x078..+0x1fc`, `+0x4f8`) parameterized
over `RecordDeserEnv` for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6i

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches
  regsOwn ptsTo ptsToU64 ptsToUninit CodeAtomLoaded pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP decodeSubmessageLoop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (decodeVarint_fast1)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeSubStack uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionRecordDeserializeAtom mergeRecordField)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  P055SavedRegs p055SavedRegs_call P055SavedArea P055Post p055_sp_facts)
open LibsignalBinary.Proofs.Protocol.SessionRecord6b (p055SavedRegs_sret p055_err_at_430)
open LibsignalBinary.Proofs.Protocol.SessionRecord6c (p055_eof_at_4f8)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  optSsMaxVecLen mergeRecordField_some_drop RecordDeserEnv
  reaches_exit_ok reaches_exit_err_tier)
open LibsignalBinary.Proofs.Protocol.SessionRecord6e (forget_sret24_at_1408)
open LibsignalBinary.Proofs.Protocol.SessionRecord6h (err0_to_box4 p055_outer_key_validate_at_0d8)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30)
open LibsignalBinary.Generated.Protocol (cst16_off250Atom)

attribute [local simp]
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
attribute [local irreducible] chainMergeSubStack sessDeserSubStack

set_option maxHeartbeats 400000 in
private theorem p055_outer_key_varint_at_078 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (rb0 : MachineRegs) (fuel : Nat)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs cur : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (paCur saCur : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hbs_fc : bs.length ≤ FILE_CAP) (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hprev_cap : prev.length + cur.length ≤ FILE_CAP)
    (hcurr_cap : optSsMaxVecLen curr + cur.length ≤ FILE_CAP)
    (hne_cur : cur ≠ [])
    (hpa_in : genLoopCost mergeRecordField R.recordFieldP R.errP
        0 (fuel + 1) (prev, curr) cur ≤ paCur)
    (hsa_in : genLoopCost mergeRecordField R.recordFieldS R.errS
        0 (fuel + 1) (prev, curr) cur ≤ saCur)
    (herr_none : decodeSubmessageLoop mergeRecordField 0 (fuel + 1) (prev, curr) cur = none →
      optRes = none)
    (herr_pa : decodeSubmessageLoop mergeRecordField 0 (fuel + 1) (prev, curr) cur = none →
      R.floorP ≤ paCur - genLoopCost mergeRecordField R.recordFieldP R.errP
        0 (fuel + 1) (prev, curr) cur)
    (herr_sa : decodeSubmessageLoop mergeRecordField 0 (fuel + 1) (prev, curr) cur = none →
      R.floorS ≤ saCur - genLoopCost mergeRecordField R.recordFieldS R.errS
        0 (fuel + 1) (prev, curr) cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx2 : r.x2 = BitVec.ofNat 64 cur.length)
    (hx21 : r.x21 = rb0.sp - 1904#64 + 1040#64)
    (hx22 : r.x22 = 1#64) (hx23 : r.x23 = 24#64) (hx24 : r.x24 = 8#64) (hx25 : r.x25 = vecNoneNicheWord)
    (hx26 : r.x26 = rb0.sp - 1904#64 + 1032#64)
    (hx27 : r.x27 = rb0.sp - 1904#64 + 1024#64)
    (hk_step : ∀ (rOk : MachineRegs) (prev' : List (List (BitVec 8)))
        (curr' : Option ProtoSessionData) (bs1 bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeRecordField (prev, curr) tag wt bs1 = some ((prev', curr'), bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) →
      P055SavedRegs rb0 rOk → rOk.x21 = rb0.sp - 1904#64 + 1040#64 →
      rOk.x22 = 1#64 → rOk.x23 = 24#64 → rOk.x24 = 8#64 → rOk.x25 = vecNoneNicheWord →
      paCur - R.recordFieldP (prev, curr) tag wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) tag wt bs1 ≤ saNext →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x1ec#64)
        (ctx ∗ regsOwn rOk ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
          SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev' curr' ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗ R.Heap paNext saNext)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x078#64)
      (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
        ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
        ptsToUninit (sp0 + 1408#64) 368 ∗
        ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
        ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
        ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
      (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
  intro sp0
  have hbs_cap : bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
  have hbounds := sessDeserSubStack_bounds m
  have h1904_eq := hbounds.1; have hst_sl := hbounds.2.2.2.2.2.1; have hst_slow := hbounds.2.2.2.2.2.2.1
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have hv0a8 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x0a8
  have hv318 := hpl.no_veneers sessionRecordDeserializeAtom.id 0x318
  have ho1032 : (sp0 + 1024#64) + 8#64 = sp0 + 1032#64 := by rw [BitVec.add_assoc]; rfl
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hcur_pos : 0 < cur.length := List.length_pos_iff.mpr hne_cur
  have hnle0 : ¬ cur.length ≤ 0 := by omega
  have hpa_ve : R.errP ≤ paCur := by
    simp only [genLoopCost, hnle0, ↓reduceIte] at hpa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hpa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hpa_in; omega
  have hsa_ve : R.errS ≤ saCur := by
    simp only [genLoopCost, hnle0, ↓reduceIte] at hsa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hsa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hsa_in; omega
  sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩
  rcases cur with _ | ⟨b0, rest⟩
  · exact absurd rfl hne_cur
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := sretPtr, x21 := sp0 + 1040#64,
      x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
      x26 := sp0 + 1032#64, x27 := sp0 + 1024#64, x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx2 hx21 hx22 hx23 hx24 hx25 hx26 hx27 ⊢
    subst hsp_r hx29_r hx2 hx21 hx22 hx23 hx24 hx25 hx26 hx27; rw [hx19_r, hx8_rb0]
  rw [hr_eq]; dsimp only [P055SavedArea, SliceRefOwn]; rw [← hsp0_def, ho1032]
  have hcons_bs := ptsTo_sub_cons_u8 (dq := dqSlice) hbs_cap hbnd hcur_le hdrop
  dsimp only at hcons_bs; rw [hcons_bs]
  sym_steps to 0x080; sym_branch htbnz63
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have hslice_path : ∀ (rS : MachineRegs), P055SavedRegs rb0 rS →
        rS.x1 = slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
        rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
        rS.x21 = sp0 + 1040#64 → rS.x22 = 1#64 → rS.x23 = 24#64 →
        rS.x24 = 8#64 → rS.x25 = vecNoneNicheWord →
        rS.x26 = sp0 + 1032#64 → rS.x27 = sp0 + 1024#64 →
        (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne_cur).getLsbD 7 = false) →
        Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x0a4#64)
          (ctx ∗ regsOwn rS ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
            ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
            ptsToU64 (sp0 + 1024#64) .full
              (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
            ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
            SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
            ptsToUninit (sp0 + 1408#64) 368 ∗
            ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
            ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
            ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
          (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut) := by
      intro rS hsS hx1S hx2S h21S h22S h23S h24S h25S h26S h27S hcond
      have hspS := hsS.1; have hx29S := hsS.2.1; have hx19S := hsS.2.2.1
      have hrS_eq : rS = { rS with
          x1 := slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
          x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := sretPtr,
          x21 := sp0 + 1040#64, x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
          x26 := sp0 + 1032#64, x27 := sp0 + 1024#64, x29 := sp0 + 1808#64, sp := sp0 } := by
        cases rS
        dsimp only [sp0] at hspS hx29S hx19S hx8_rb0 hx1S hx2S h21S h22S h23S h24S h25S h26S h27S ⊢
        subst hspS hx29S hx1S hx2S h21S h22S h23S h24S h25S h26S h27S; rw [hx19S, hx8_rb0]
      rw [hrS_eq]; dsimp only [P055SavedArea]; rw [← hsp0_def]
      rw [show ptsToUninit (sp0 + 1408#64) 368 =
            ptsToUninit (sp0 + 1408#64) 24 ∗ ptsToUninit (sp0 + 1432#64) 344 from
          uninit_split sp0 1408 24 1776 (by decide) (by omega)]
      sym_steps to 0x0a8
      have hsret24 : (sp0 + 1408#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (1408#64 : BitVec 64).toNat = 1408 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hex : ∃ (hne' : b0 :: rest ≠ []),
          10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
        ⟨hne_cur, by simpa using hcond⟩
      sym_call (R.sub_decode_varint_slice_ok (sp0 + 1408#64) slicePtr dqSlice
        bs (b0 :: rest) paCur saCur)
      have hsS1 := p055SavedRegs_call hsS ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
      cases hdv : decodeVarint (b0 :: rest) with
      | some p =>
        rcases p with ⟨key, bs1⟩; dsimp only
        obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ :=
          slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
        sym_steps to 0x0c0; sym_branch hblo
        · exact absurd (by simpa using hblo) hnlt
        · sym_steps to 0x0d8; sym_bind_regs rVal
          rw [← ho1032]
          have h24 : ptsToU64 (sp0 + 1424#64) .full
              (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
              ptsTo (sp0 + 1424#64) .full
                (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
          refine forget_sret24_at_1408 sp0 0#64 key
            (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
            hf1904 (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre
            (by dsimp only [P055SavedArea, sp0]; sep_rw [hcur_adv]; sep_frame)
            (p055_outer_key_validate_at_0d8 (r := rVal) m R rb0 fuel
              sretPtr slicePtr key dqSlice bs (b0 :: rest) bs1 prev curr optRes
              paCur saCur hsp0 hsp_sn hsret368 hbs_fc hbnd
              hbs1_le hbs1_drop hprev_cap hcurr_cap hne_cur hdv
              hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode halloc hro hrt hm
              (p055SavedRegs_sret rVal hsS1 hx8_rb0) hx8_rb0 rfl rfl rfl rfl rfl rfl
              (fun rOk prev' curr' bs2 tag wt paN saN hdk hm_ok =>
                hk_step rOk prev' curr' bs1 bs2 tag wt paN saN hdk hm_ok))
      | none =>
        dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, genLoopCost,
          hnle0, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        refine reaches_exit_err_tier R
          (by sep_frame; exact Entails.rfl) (by decide)
          (by clear *- hsumP hpa_in herr_pa; omega) (by clear *- hsumS hsa_in herr_sa; omega)
          fun paE saE hpaE hsaE => ?_
        rw [← ho1032]
        sym_steps to 0x430; sym_bind_regs r430
        refine reaches_forget_sliceRef (sp0 + 1024#64) _ _
          (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
        refine forget_sret24_at_1408 sp0 1#64 boxPtr pad8 hf1904 hpad8
          (by sep_frame; exact Entails.rfl) ?_
        sep_rw [err0_to_box4 m.Block boxPtr]
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (p055_err_at_430 (r := r430) m rb0 sretPtr slicePtr boxPtr dqSlice bs
            prev curr optRes cst16_off250Atom.bytes (sp0 + 1024#64)
            paE saE physOut slotsOut hsp0 hsp_sn hsret368 (by decide) herr_none
            (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            hpl hcode halloc hro hrt hm (p055SavedRegs_sret r430 hsS1 hx8_rb0) hx8_rb0 rfl)
    sym_steps to 0x094; sym_branch hbhi10
    · have h11 : 11 ≤ (b0 :: rest).length := by
        have hlt10 : 10#64 < BitVec.ofNat 64 (rest.length + 1) := by simpa using hbhi10
        rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hcur_lt64)] at hlt10
        simp; omega
      sym_bind_regs rS
      exact Reaches.mono_pre
        (by dsimp only [P055SavedArea, sp0]; simp only [List.length_cons]; sep_frame)
        (hslice_path rS (p055SavedRegs_sret rS hs hx8_rb0)
          (by dsimp only [rS]; simp only [List.length_cons])
          (by dsimp only [rS]; simp only [List.length_cons])
          rfl rfl rfl rfl rfl rfl rfl (Or.inl h11))
    · have hlast_bs := ptsTo_sub_last_u8 (dq := dqSlice) hne_cur hbs_cap hbnd hcur_le hdrop
      dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]
      sym_steps to 0x0a0; sym_branch hlast31
      · sep_rw [Entails.of_eq hlast_bs.symm]
        sym_steps to 0x318
        have hcur_pack :
            (ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
              ptsToU64 (sp0 + 1024#64) .full
                (slicePtr + BitVec.ofNat 64 (bs.length - (rest.length + 1))) ∗
              ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 (rest.length + 1))) ⊢
            ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
              (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) (b0 :: rest) := by
          rw [← ho1032]; simp only [List.length_cons]
          exact pure_sepConj_intro_left ⟨hbp8, hsl16, by simpa using hcur_bd⟩ (by sep_frame)
        sep_rw [hcur_pack]
        have ho1776 : (sp0 + 1808#64) - 32#64 = sp0 + 1776#64 := by clear *- ; bv_omega
        have hpure_sl : (sp0 + 1808#64) - 32#64 = sp0 + 1776#64 ∧
            (b0 :: rest).length ≤ bs.length ∧
            b0 :: rest = bs.drop (bs.length - (b0 :: rest).length) ∧
            bs.length ≤ PROTO_LEN_CAP ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
            R.errP ≤ paCur ∧ R.errS ≤ saCur :=
          ⟨ho1776, hcur_le, hdrop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
        sym_call (R.sub_decode_varint_slow_ok (sp0 + 1776#64) (sp0 + 1024#64) slicePtr
          dqSlice bs (b0 :: rest) paCur saCur)
        have hs1 := p055SavedRegs_call hs ‹CalleeSavedPreserved _ _› (hx19 := hx8_rb0.symm)
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨key, bs1⟩; dsimp only
          sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
          rw [hx0_0, hx1_k]; sym_steps to 0x0d8; sym_bind_regs rVal
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (p055_outer_key_validate_at_0d8 (r := rVal) m R rb0 fuel
              sretPtr slicePtr key dqSlice bs (b0 :: rest) bs1 prev curr optRes
              paCur saCur hsp0 hsp_sn hsret368 hbs_fc hbnd
              hbs1_le hbs1_drop hprev_cap hcurr_cap hne_cur hdv
              hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode halloc hro hrt hm
              (p055SavedRegs_sret rVal hs1 hx8_rb0) hx8_rb0 rfl rfl rfl rfl rfl rfl
              (fun rOk prev' curr' bs2 tag wt paN saN hdk hm_ok =>
                hk_step rOk prev' curr' bs1 bs2 tag wt paN saN hdk hm_ok))
        | none =>
          dsimp only; sym_open_inv as ⟨hx0_1, _⟩
          have hdk_n := decodeKey_none_of_varint_none hdv
          simp only [decodeSubmessageLoop, genLoopCost,
            hnle0, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
          refine reaches_exit_err_tier R
            (by sep_frame; exact Entails.rfl) (by decide)
            (by clear *- hsumP hpa_in herr_pa; omega) (by clear *- hsumS hsa_in herr_sa; omega)
            fun paE saE hpaE hsaE => ?_
          rw [hx0_1]; sym_steps to 0x430; sym_bind_regs r430
          refine reaches_forget_sliceRef (sp0 + 1024#64) _ _ (by sep_frame; exact Entails.rfl) ?_
          sep_rw [err0_to_box4 m.Block rb_ret.x1]
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (p055_err_at_430 (r := r430) m rb0 sretPtr slicePtr rb_ret.x1 dqSlice bs
              prev curr optRes cst16_off250Atom.bytes (sp0 + 1024#64)
              paE saE physOut slotsOut hsp0 hsp_sn hsret368 (by decide) herr_none
              (by clear *- hpaE; omega) (by clear *- hsaE; omega)
              hpl hcode halloc hro hrt hm (p055SavedRegs_sret r430 hs1 hx8_rb0) hx8_rb0 rfl)
      · sep_rw [Entails.of_eq hlast_bs.symm]
        have hb7 : ((b0 :: rest).getLast hne_cur).getLsbD 7 = false := by
          clear *- hlast31; simp at hlast31 ⊢; bv_omega
        sym_bind_regs rS
        exact Reaches.mono_pre
          (by dsimp only [P055SavedArea, sp0]; simp only [List.length_cons]; sep_frame)
          (hslice_path rS (p055SavedRegs_sret rS hs hx8_rb0)
            (by dsimp only [rS]; simp only [List.length_cons])
            (by dsimp only [rS]; simp only [List.length_cons])
            rfl rfl rfl rfl rfl rfl rfl (Or.inr hb7))
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have htbnz63' : (b0.signExtend 64).getLsbD 63 = false := by
      rw [signExtend64_lsb63_eq]; simpa using htbnz63
    have hdv := decodeVarint_fast1 (rest := rest) htbnz63'
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ :=
      fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
    sym_steps to 0x0d8; sym_bind_regs rVal
    rw [← ho1032]
    exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_rw [hcur_adv]; sep_frame)
      (p055_outer_key_validate_at_0d8 (r := rVal) m R rb0 fuel
        sretPtr slicePtr (b0.signExtend 64) dqSlice bs (b0 :: rest) rest prev curr optRes
        paCur saCur hsp0 hsp_sn hsret368 hbs_fc hbnd
        hr_le hr_drop hprev_cap hcurr_cap hne_cur hdv
        hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode halloc hro hrt hm
        (p055SavedRegs_sret rVal hs hx8_rb0) hx8_rb0 rfl rfl rfl rfl rfl rfl
        (fun rOk prev' curr' bs2 tag wt paN saN hdk hm_ok =>
          hk_step rOk prev' curr' rest bs2 tag wt paN saN hdk hm_ok))

set_option maxHeartbeats 400000 in
/-- Unified inductive outer `SessionRecord` message loop at `+0x078..+0x1fc` parameterized over
`RecordDeserEnv`. -/
theorem p055_outer_loop_at_078 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (rb0 : MachineRegs) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64)
    (hbs_fc : bs.length ≤ FILE_CAP) (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hx8_rb0 : rb0.x8 = sretPtr) :
    ∀ (fuel : Nat) {r : MachineRegs}
      (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (cur : List (BitVec 8))
      (paCur saCur : Nat),
      cur ≠ [] → cur.length < fuel →
      cur.length ≤ bs.length → cur = bs.drop (bs.length - cur.length) →
      prev.length + cur.length ≤ FILE_CAP →
      optSsMaxVecLen curr + cur.length ≤ FILE_CAP →
      optRes = (decodeSubmessageLoop mergeRecordField 0 fuel (prev, curr) cur).map Prod.fst →
      genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev, curr) cur ≤ paCur →
      genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev, curr) cur ≤ saCur →
      R.floorP ≤ paCur - genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev, curr) cur →
      R.floorS ≤ saCur - genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev, curr) cur →
      P055SavedRegs rb0 r →
      r.x2 = BitVec.ofNat 64 cur.length →
      r.x21 = rb0.sp - 1904#64 + 1040#64 →
      r.x22 = 1#64 → r.x23 = 24#64 → r.x24 = 8#64 → r.x25 = vecNoneNicheWord →
      r.x26 = rb0.sp - 1904#64 + 1032#64 → r.x27 = rb0.sp - 1904#64 + 1024#64 →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x078#64)
        (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full cst16_off250Atom.bytes ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
          SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)
  | 0, _, _, _, _, _, _, _, hfuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, r, prev, curr, cur, paCur, saCur, hne_cur, hfuel, hcur_le, hdrop,
      hprev_cap, hcurr_cap, hres_eq, hpa_in, hsa_in, hpa_out, hsa_out,
      hs, hx2, hx21, hx22, hx23, hx24, hx25, hx26, hx27 =>
    p055_outer_key_varint_at_078 m R rb0 fuel sretPtr slicePtr dqSlice bs cur
      prev curr optRes paCur saCur hsp0 hsp_sn hsret368 hbs_fc hbnd
      hcur_le hdrop hprev_cap hcurr_cap hne_cur hpa_in hsa_in
      (fun hn => by rw [hres_eq, hn]; rfl)
      (fun _ => hpa_out) (fun _ => hsa_out)
      hpl hcode halloc hro hrt hm hs hx8_rb0 hx2 hx21 hx22 hx23 hx24 hx25 hx26 hx27
      fun rOk prev' curr' bs1 bs2 tag wt paN saN hdk hm_ok hbs2_le hbs2_drop
          hsOk h21Ok h22Ok h23Ok h24Ok h25Ok hpaN hsaN => by
        intro sp0
        have hbs_cap : bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
        have hcur_pos : 0 < cur.length := List.length_pos_iff.mpr hne_cur
        have hnle0 : ¬ cur.length ≤ 0 := by omega
        obtain ⟨hbs2_lt, _, _, hprev_step, hcurr_step⟩ :=
          mergeRecordField_some_drop hcur_le hdrop hdk hm_ok
        have hres_step : optRes =
            (decodeSubmessageLoop mergeRecordField 0 fuel (prev', curr') bs2).map Prod.fst := by
          rw [hres_eq]; simp [decodeSubmessageLoop, hnle0, hdk, hm_ok]
        simp only [genLoopCost, hnle0, ↓reduceIte, hdk, hm_ok]
          at hpa_in hsa_in hpa_out hsa_out
        have ho1032 : (sp0 + 1024#64) + 8#64 = sp0 + 1032#64 := by rw [BitVec.add_assoc]; rfl
        have hbs_lt64 := proto_cap_lt64 hbs_cap
        have hbs2_lt64 : bs2.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbs2_le hbs_lt64
        sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hbs2_bd⟩
        have hspOk := hsOk.1; have hx29Ok := hsOk.2.1; have hx19Ok := hsOk.2.2.1
        have hrOk_eq : rOk = { rOk with
            x19 := sretPtr, x21 := sp0 + 1040#64, x22 := 1#64, x23 := 24#64,
            x24 := 8#64, x25 := vecNoneNicheWord, x29 := sp0 + 1808#64, sp := sp0 } := by
          cases rOk
          dsimp only [sp0] at hspOk hx29Ok hx19Ok hx8_rb0 h21Ok h22Ok h23Ok h24Ok h25Ok ⊢
          subst hspOk hx29Ok h21Ok h22Ok h23Ok h24Ok h25Ok; rw [hx19Ok, hx8_rb0]
        rw [hrOk_eq]; dsimp only [P055SavedArea, SliceRefOwn]; rw [ho1032]
        rcases bs2 with _ | ⟨bNext, rsNext⟩
        · have hf_pos : 1 ≤ fuel := by omega
          obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
          simp only [decodeSubmessageLoop, List.length_nil, Nat.le_refl, ↓reduceIte,
            Option.map_some] at hres_step
          simp only [genLoopCost, List.length_nil, Nat.le_refl,
            ↓reduceIte, Nat.add_zero] at hpa_in hsa_in hpa_out hsa_out
          refine reaches_exit_ok R
            (by sep_frame; exact Entails.rfl)
            (by clear *- hpa_in hpa_out hpaN; omega) (by clear *- hsa_in hsa_out hsaN; omega)
            fun paE saE hpaE hsaE => ?_
          sym_steps to 0x4f8; sym_bind_regs r4f8
          rw [← ho1032]
          refine reaches_forget_sliceRef (sp0 + 1024#64) _ _
            (by unfold SliceRefOwn; simp only [List.length_nil]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
            (p055_eof_at_4f8 (r := r4f8) m rb0 sretPtr slicePtr dqSlice bs prev' curr' optRes
              cst16_off250Atom.bytes (sp0 + 1024#64) paE saE physOut slotsOut
              hsp0 hsp_sn hsret368 (by decide) hres_step hpaE hsaE
              hpl hcode hrt (p055SavedRegs_sret r4f8 hsOk hx8_rb0) hx8_rb0)
        · have hne2 : bNext :: rsNext ≠ [] := List.cons_ne_nil _ _
          have hc_nz : (BitVec.ofNat 64 (bNext :: rsNext).length != 0#64) = true := by
            rw [bne_iff_ne]; intro hz
            have ht := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs2_lt64] at ht; simp at ht
          sym_steps to 0x1f8; sym_branch hcbnz2
          · sym_bind_regs rNext
            have hcur_pack :
                (ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
                  ptsToU64 (sp0 + 1024#64) .full
                    (slicePtr + BitVec.ofNat 64 (bs.length - (bNext :: rsNext).length)) ∗
                  ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 (bNext :: rsNext).length)) ⊢
                ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
                  (slicePtr + BitVec.ofNat 64 (bs.length - (bNext :: rsNext).length))
                  (bNext :: rsNext) := by
              rw [← ho1032]; exact pure_sepConj_intro_left ⟨hbp8, hsl16, hbs2_bd⟩ (by sep_frame)
            sep_rw [hcur_pack]
            exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
              (p055_outer_loop_at_078 m R rb0 sretPtr slicePtr dqSlice bs optRes
                hsp0 hsp_sn hsret368 hbs_fc hbnd hpl hcode halloc hro hrt hm hx8_rb0
                fuel (r := rNext) prev' curr' (bNext :: rsNext) paN saN
                hne2 (by omega) hbs2_le hbs2_drop (by omega) (by omega) hres_step
                (by clear *- hpa_in hpaN; omega) (by clear *- hsa_in hsaN; omega)
                (by clear *- hpa_in hpa_out hpaN; omega) (by clear *- hsa_in hsa_out hsaN; omega)
                (p055SavedRegs_sret rNext hsOk hx8_rb0)
                (by dsimp only [rNext]; rfl) rfl rfl rfl rfl rfl rfl rfl)
          · simp only [List.length_cons] at hc_nz; rw [hc_nz] at hcbnz2; cases hcbnz2

end LibsignalBinary.Proofs.Protocol.SessionRecord6i
