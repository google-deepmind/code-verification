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
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.SessionRecord6b
import LibsignalBinary.Proofs.Protocol.SessionRecord6c
import LibsignalBinary.Proofs.Protocol.SessionRecord6e

/-!
# `SessionRecord::deserialize` Submessage Loop & `curr` Lazy Init (`P055`, `Protocol.SessionRecord6f`)

Proves the inductive `SessionStructure` submessage loop `p055_inner_loop_at_254` (`+0x254..+0x310`)
and the lazy `emptySessionData` stack initialization `p055_lazy_init_curr_at_104` (`+0x104..+0x154`)
parameterized over `RecordDeserEnv` for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6f

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit CodeAtomLoaded pure_sepConj_intro_left emp_sepConj)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord
  RustVecU8Own RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  simdCsEq_v8_15 pure_eq_emp pack_rustVecU8Src ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptySessionData
  decodeSubmessageLoop mergeSessionStructureField decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen mergeSessionStructureField_some_drop
  prostKindNonOwning_of_word suffix_of_drop_k drop_chain)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  reaches_materialize_any reaches_forget_any uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ule64_ofNat_iff ptsTo_pair64_split)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP sessionRecordDeserializeAtom)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own sessionStructure_eq_head_tail320)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (pack_empty_session_structure)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  cst16_off250_le128
  P055SavedRegs P055SavedArea P055Post p055_sp_facts)
open LibsignalBinary.Proofs.Protocol.SessionRecord6b (p055SavedRegs_sret)
open LibsignalBinary.Proofs.Protocol.SessionRecord6c (p055_err_kind_curr_at_3c0)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  sp0_add1040_props RecordDeserEnv reaches_exit_err_heap)
open LibsignalBinary.Proofs.Protocol.SessionRecord6e (
  pack_curr_record p055_inner_key_varint_at_264)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genLoopCost)
open LibsignalBinary.Generated.Protocol (cst16_off250Atom)

attribute [local irreducible] sessDeserSubStack

/-! ## 1. Inductive `SessionStructure` Submessage Loop (`+0x254..+0x310`) -/

set_option maxHeartbeats 400000 in
/-- Unified inductive `SessionStructure` submessage loop at `+0x254..+0x310` parameterized over
`RecordDeserEnv`. -/
theorem p055_inner_loop_at_254 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) {physOut slotsOut : Nat}
    (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)
    (rb0 : MachineRegs) (targetRem : Nat)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (prev : List (List (BitVec 8)))
    (optRes : Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (q0Bs : List (BitVec 8))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64) (hq0 : q0Bs.length = 16)
    (hbs_fc : bs.length ≤ FILE_CAP) (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hrem_le : targetRem ≤ bs.length)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hx8_rb0 : rb0.x8 = sretPtr) :
    ∀ (fuel : Nat) {r : MachineRegs} (sd : ProtoSessionData) (cur : List (BitVec 8))
      (paCur saCur : Nat),
      cur.length - targetRem < fuel →
      cur.length ≤ bs.length → cur = bs.drop (bs.length - cur.length) →
      ssMaxVecLen sd + cur.length ≤ FILE_CAP →
      genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur +
        R.errPushP ≤ paCur →
      genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur +
        R.errPushS ≤ saCur →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = none →
        optRes = none) →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = none →
        R.floorP ≤ paCur -
          (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur +
            R.errPushP)) →
      (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = none →
        R.floorS ≤ saCur -
          (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur +
            R.errPushS)) →
      P055SavedRegs rb0 r → r.x20 = BitVec.ofNat 64 targetRem →
      r.x21 = rb0.sp - 1904#64 + 1040#64 →
      r.x22 = 1#64 → r.x23 = 24#64 → r.x24 = 8#64 → r.x25 = vecNoneNicheWord →
      (∀ (rOk : MachineRegs) (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
        decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur =
          some (sd', bs2) →
        bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) →
        P055SavedRegs rb0 rOk → rOk.x21 = rb0.sp - 1904#64 + 1040#64 →
        rOk.x22 = 1#64 → rOk.x23 = 24#64 → rOk.x24 = 8#64 → rOk.x25 = vecNoneNicheWord →
        paCur - genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur ≤
          paNext →
        saCur - genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur ≤
          saNext →
        let sp0 := rb0.sp - 1904#64
        Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x1ec#64)
          (ctx ∗ regsOwn rOk ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
            ptsTo sp0 .full q0Bs ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
            SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev (some sd') ∗
            ptsToUninit (sp0 + 1408#64) 368 ∗
            ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
              (slicePtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
            ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
            ptsTo slicePtr dqSlice bs ∗ R.Heap paNext saNext)
          (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)) →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x254#64)
        (ctx ∗ regsOwn r ∗ P055SavedArea rb0 (sessDeserSubStack m) ∗
          ptsTo sp0 .full q0Bs ∗ ptsToUninit (sp0 + 16#64) 1008 ∗
          RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
          SessionStructureOwn m.Block (sp0 + 1064#64) .full sd ∗
          ptsToUninit (sp0 + 1408#64) 368 ∗
          ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsToUninit (sp0 + 1784#64) 24 ∗ ptsToUninit sretPtr 368 ∗
          ptsTo slicePtr dqSlice bs ∗ R.Heap paCur saCur)
        (P055Post m rb0 sretPtr slicePtr dqSlice bs optRes physOut slotsOut)
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, r, sd, cur, paCur, saCur, hfuel, hcur_le, hdrop, hss_vec,
      hpa_in, hsa_in, herr_none, herr_pa, herr_sa,
      hs, hx20, hx21, hx22, hx23, hx24, hx25, hk_ok => by
    intro sp0
    have hbs_cap : bs.length ≤ PROTO_LEN_CAP := by unfold FILE_CAP at hbs_fc; unfold PROTO_LEN_CAP; omega
    have h1904_eq := (sessDeserSubStack_bounds m).1
    obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
    have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
    have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
    obtain ⟨_, _, _, _, h1040_368⟩ := sp0_add1040_props hsp_al hf1904
    have ho1032 : (sp0 + 1024#64) + 8#64 = sp0 + 1032#64 := by rw [BitVec.add_assoc]; rfl
    have hbs_lt64 := proto_cap_lt64 hbs_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
    have hrem_lt64 : targetRem < 2 ^ 64 := Nat.lt_of_le_of_lt hrem_le hbs_lt64
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩
    have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
    have hr_eq : r = { r with
        x19 := sretPtr, x20 := BitVec.ofNat 64 targetRem, x21 := sp0 + 1040#64,
        x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
        x29 := sp0 + 1808#64, sp := sp0 } := by
      cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx20 hx21 hx22 hx23 hx24 hx25 ⊢
      subst hsp_r hx29_r hx20 hx21 hx22 hx23 hx24 hx25; rw [hx19_r, hx8_rb0]
    rw [hr_eq]; dsimp only [P055SavedArea, SliceRefOwn]; rw [← hsp0_def, ho1032]
    sym_steps to 0x260; sym_branch hls
    · have hle_rem : cur.length ≤ targetRem :=
        (ule64_ofNat_iff hcur_lt64 hrem_lt64).mp (by simpa using hls)
      sym_branch heq_rem
      · have heq : cur.length = targetRem := by
          simp only [beq_iff_eq] at heq_rem
          have ht := congrArg BitVec.toNat heq_rem
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
               Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hrem_lt64] at ht
        have hloop_ok : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem
            (fuel + 1) sd cur = some (sd, cur) := by simp [decodeSubmessageLoop, heq]
        have hphys_0 : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem
            (fuel + 1) sd cur = 0 := by simp [genLoopCost, heq]
        have hslots_0 : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem
            (fuel + 1) sd cur = 0 := by simp [genLoopCost, heq]
        sym_bind_regs rOk
        have hcur_pack :
            (ptsToU64 (sp0 + 1776#64) .full (sp0 + 1024#64) ∗
              ptsToU64 (sp0 + 1024#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
              ptsToU64 (sp0 + 1032#64) .full (BitVec.ofNat 64 cur.length)) ⊢
            ProstBufCursorOwn (sp0 + 1776#64) (sp0 + 1024#64)
              (slicePtr + BitVec.ofNat 64 (bs.length - cur.length)) cur := by
          rw [← ho1032]; exact pure_sepConj_intro_left ⟨hbp8, hsl16, hcur_bd⟩ (by sep_frame)
        sep_rw [hcur_pack]; sep_rw [pack_curr_record sp0 prev sd h1040_368]
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (hk_ok rOk sd cur paCur saCur hloop_ok hcur_le hdrop
            (p055SavedRegs_sret rOk hs hx8_rb0) rfl rfl rfl rfl rfl
            (by rw [hphys_0, Nat.sub_zero]) (by rw [hslots_0, Nat.sub_zero]))
      · have hne : cur.length ≠ targetRem := fun heq => by subst heq; simp at heq_rem
        simp only [decodeSubmessageLoop, genLoopCost,
          hle_rem, hne, ↓reduceIte, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        refine reaches_exit_err_heap R
          (by sep_frame; exact Entails.rfl)
          (by clear *- hpa_in herr_pa; omega) (by clear *- hsa_in herr_sa; omega)
          fun paE saE hpaE hsaE => ?_
        rw [← ho1032]
        refine reaches_forget_sliceRef (sp0 + 1024#64) _ _
          (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        rw [show ptsToUninit (sp0 + 1408#64) 368 =
              ptsToUninit (sp0 + 1408#64) 8 ∗ ptsToUninit (sp0 + 1416#64) 40 ∗
              ptsToUninit (sp0 + 1456#64) 320 by
            rw [uninit_split sp0 1408 8 1776 (by decide) (by omega),
                uninit_split sp0 1416 40 1776 (by decide) (by omega)]]
        refine reaches_materialize_any (sp0 + 1416#64) 40 (by sep_frame; exact Entails.rfl)
          fun tail40 ht40 => ?_
        sym_steps to 0x3c0; sym_bind_regs r3c0
        sep_rw [pack_curr_record sp0 prev sd h1040_368]
        exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
          (p055_err_kind_curr_at_3c0 (r := r3c0) m R.hext_m rb0 sretPtr slicePtr
            0x8000000000000008#64 dqSlice tail40 bs prev (some sd) optRes q0Bs (sp0 + 1024#64)
            paE saE physOut slotsOut hsp0 hsp_sn hsret368 hq0 ht40
            (prostKindNonOwning_of_word tail40 ht40 (k := 8) (by decide) rfl)
            herr_none (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            (by clear *- hpaE; omega) (by clear *- hsaE; omega)
            hpl hcode halloc hro hrt hm (p055SavedRegs_sret r3c0 hs hx8_rb0) hx8_rb0 rfl)
    · have hgt_rem : targetRem < cur.length := by
        have hnot : ¬ (BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem) := by simpa using hls
        rw [ule64_ofNat_iff hcur_lt64 hrem_lt64] at hnot; omega
      sym_bind_regs rKey
      exact Reaches.mono_pre (by dsimp only [P055SavedArea, sp0]; sep_frame)
        (p055_inner_key_varint_at_264 (r := rKey) m R rb0 targetRem fuel
          sretPtr slicePtr dqSlice bs cur prev sd optRes q0Bs paCur saCur
          hsp0 hsp_sn hsret368 hq0 hbs_fc hbnd hbp8 hsl16 hcur_le hdrop hss_vec hgt_rem
          hpa_in hsa_in herr_none herr_pa herr_sa
          hpl hcode halloc hro hrt hm (p055SavedRegs_sret rKey hs hx8_rb0) hx8_rb0
          rfl rfl rfl rfl rfl rfl rfl rfl
          (fun rNext sd' bs1 bs2 tag wt paN saN hdk hm_ok hsN
              h20N h21N h22N h23N h24N h25N hpaN hsaN => by
            have hnle : ¬ cur.length ≤ targetRem := by omega
            simp only [decodeSubmessageLoop, genLoopCost,
              hnle, ↓reduceIte, hdk, hm_ok] at hpa_in hsa_in herr_none herr_pa herr_sa
            obtain ⟨k1, hk1_pos, hk1_le, hbs1_eq, _, _⟩ := decodeKey_some_drop hdk
            obtain ⟨hbs1_cur_le, hbs1_cur_drop⟩ := suffix_of_drop_k hk1_le hbs1_eq
            obtain ⟨hbs1_le, hbs1_drop⟩ := drop_chain hcur_le hdrop hbs1_cur_le hbs1_cur_drop
            obtain ⟨⟨k2, hk2_le, hbs2_eq⟩, hss_step⟩ := mergeSessionStructureField_some_drop hm_ok
            obtain ⟨hbs2_le1, hbs2_drop1⟩ := suffix_of_drop_k hk2_le hbs2_eq
            obtain ⟨hbs2_le, hbs2_drop⟩ := drop_chain hbs1_le hbs1_drop hbs2_le1 hbs2_drop1
            have hbs2_lt : bs2.length < cur.length := by
              rw [hbs2_eq, hbs1_eq, List.length_drop, List.length_drop]; omega
            exact p055_inner_loop_at_254 m R rb0 targetRem sretPtr slicePtr dqSlice bs prev
              optRes q0Bs hsp0 hsp_sn hsret368 hq0 hbs_fc hbnd hrem_le
              hpl hcode halloc hro hrt hm hx8_rb0
              fuel (r := rNext) sd' bs2 paN saN
              (by omega) hbs2_le hbs2_drop (by omega)
              (by clear *- hpa_in hpaN; omega) (by clear *- hsa_in hsaN; omega)
              herr_none
              (fun hn => by have hp := herr_pa hn; clear *- hpa_in hpaN hp; omega)
              (fun hn => by have hs0 := herr_sa hn; clear *- hsa_in hsaN hs0; omega)
              hsN h20N h21N h22N h23N h24N h25N
              (fun rOk sd'' bs3 paF saF hloop_ok hbs3_le hbs3_drop hsOk
                  h21Ok h22Ok h23Ok h24Ok h25Ok hpaF hsaF => by
                have hloop_full : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem
                    (fuel + 1) sd cur = some (sd'', bs3) := by
                  simp [decodeSubmessageLoop, hnle, hdk, hm_ok, hloop_ok]
                have hphys_full : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP
                    targetRem (fuel + 1) sd cur = R.errP + R.ssP sd tag wt bs1 +
                    genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem
                      fuel sd' bs2 := by simp [genLoopCost, hnle, hdk, hm_ok]
                have hslots_full : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS
                    targetRem (fuel + 1) sd cur = R.errS + R.ssS sd tag wt bs1 +
                    genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem
                      fuel sd' bs2 := by simp [genLoopCost, hnle, hdk, hm_ok]
                exact hk_ok rOk sd'' bs3 paF saF hloop_full hbs3_le hbs3_drop hsOk
                  h21Ok h22Ok h23Ok h24Ok h25Ok
                  (by rw [hphys_full]; clear *- hpa_in hpaN hpaF; omega)
                  (by rw [hslots_full]; clear *- hsa_in hsaN hsaF; omega))))

/-! ## 2. Lazy `emptySessionData` Stack Initialization (`+0x104..+0x154`) -/

set_option maxHeartbeats 400000 in
/-- Lazy `emptySessionData` stack initialization at `+0x104..+0x154`: if `curr = none`
(`[sp0 + 1064] == -1`), materializes `emptySessionData` at `sp0 + 1064` using `cst16_off250Atom.bytes`
at `[sp0]`; if `curr = some sd0`, branches straight to `+0x154`. -/
theorem p055_lazy_init_curr_at_104 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs} {F : SepProp}
    {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (sretPtr : BitVec 64)
    (wt : WireType) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_sn : sessDeserStackNeed m ≤ rb0.sp.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl)
    (hs : P055SavedRegs rb0 r) (hx8_rb0 : rb0.x8 = sretPtr)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat)
    (hx21 : r.x21 = rb0.sp - 1904#64 + 1040#64)
    (hx22 : r.x22 = 1#64) (hx23 : r.x23 = 24#64)
    (hx24 : r.x24 = 8#64) (hx25 : r.x25 = vecNoneNicheWord)
    (hk_154 : ∀ (r1 : MachineRegs),
      P055SavedRegs rb0 r1 →
      r1.x0 = BitVec.ofNat 64 wt.toNat →
      r1.x21 = rb0.sp - 1904#64 + 1040#64 →
      r1.x22 = 1#64 → r1.x23 = 24#64 → r1.x24 = 8#64 → r1.x25 = vecNoneNicheWord →
      let sp0 := rb0.sp - 1904#64
      Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x154#64)
        (ctx ∗ regsOwn r1 ∗
          ptsTo sp0 .full cst16_off250Atom.bytes ∗
          RustVecVecU8Own m.Block (sp0 + 1040#64) .full prev ∗
          SessionStructureOwn m.Block (sp0 + 1064#64) .full (curr.getD emptySessionData) ∗ F)
        post) :
    let sp0 := rb0.sp - 1904#64
    Reaches onExit (pl.atomAddr sessionRecordDeserializeAtom.id + 0x104#64)
      (ctx ∗ regsOwn r ∗
        ptsTo sp0 .full cst16_off250Atom.bytes ∗
        SessionRecordRawOwn m.Block (sp0 + 1040#64) .full prev curr ∗ F)
      post := by
  intro sp0
  have h1904_eq := (sessDeserSubStack_bounds m).1
  obtain ⟨hsp_al, hf1904⟩ := p055_sp_facts (subStack := sessDeserSubStack m) hsp0 (by omega)
  have hsp0_def : sp0 = rb0.sp - 1904#64 := rfl
  have hsp0_nat : sp0.toNat = (rb0.sp - 1904#64).toNat := rfl
  have ho1064 : (sp0 + 1040#64) + 0x18#64 = sp0 + 1064#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := sretPtr, x21 := sp0 + 1040#64,
      x22 := 1#64, x23 := 24#64, x24 := 8#64, x25 := vecNoneNicheWord,
      x29 := sp0 + 1808#64, sp := sp0 } := by
    cases r; dsimp only [sp0] at hsp_r hx29_r hx19_r hx8_rb0 hx0 hx21 hx22 hx23 hx24 hx25 ⊢
    subst hsp_r hx29_r hx0 hx21 hx22 hx23 hx24 hx25; rw [hx19_r, hx8_rb0]
  rw [hr_eq]
  dsimp only [SessionRecordRawOwn]; rw [ho1064]
  sym_open_inv as ⟨_⟩
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, Option.getD]
    sym_open_inv as ⟨tail336, hp344, ht336⟩
    have ho1072 : (sp0 + 1064#64) + 8#64 = sp0 + 1072#64 := by rw [BitVec.add_assoc]; rfl
    rw [ho1072]
    refine reaches_forget_any (sp0 + 1072#64) tail336 336 ht336 (by sep_frame; exact Entails.rfl) ?_
    rw [show ptsToUninit (sp0 + 1072#64) 336 =
          ptsToUninit (sp0 + 1072#64) 8 ∗ ptsToUninit (sp0 + 1080#64) 16 ∗
          ptsToUninit (sp0 + 1096#64) 8 ∗ ptsToUninit (sp0 + 1104#64) 16 ∗
          ptsToUninit (sp0 + 1120#64) 8 ∗ ptsToUninit (sp0 + 1128#64) 16 ∗
          ptsToUninit (sp0 + 1144#64) 8 ∗ ptsToUninit (sp0 + 1152#64) 16 ∗
          ptsToUninit (sp0 + 1168#64) 8 ∗ ptsToUninit (sp0 + 1176#64) 16 ∗
          ptsToUninit (sp0 + 1192#64) 8 ∗ ptsToUninit (sp0 + 1200#64) 16 ∗
          ptsToUninit (sp0 + 1216#64) 96 ∗ ptsToUninit (sp0 + 1312#64) 8 ∗
          ptsToUninit (sp0 + 1320#64) 40 ∗ ptsToUninit (sp0 + 1360#64) 8 ∗
          ptsToUninit (sp0 + 1368#64) 24 ∗ ptsToUninit (sp0 + 1392#64) 16 by
        rw [uninit_split sp0 1072 8 1408 (by decide) (by omega),
            uninit_split sp0 1080 16 1408 (by decide) (by omega),
            uninit_split sp0 1096 8 1408 (by decide) (by omega),
            uninit_split sp0 1104 16 1408 (by decide) (by omega),
            uninit_split sp0 1120 8 1408 (by decide) (by omega),
            uninit_split sp0 1128 16 1408 (by decide) (by omega),
            uninit_split sp0 1144 8 1408 (by decide) (by omega),
            uninit_split sp0 1152 16 1408 (by decide) (by omega),
            uninit_split sp0 1168 8 1408 (by decide) (by omega),
            uninit_split sp0 1176 16 1408 (by decide) (by omega),
            uninit_split sp0 1192 8 1408 (by decide) (by omega),
            uninit_split sp0 1200 16 1408 (by decide) (by omega),
            uninit_split sp0 1216 96 1408 (by decide) (by omega),
            uninit_split sp0 1312 8 1408 (by decide) (by omega),
            uninit_split sp0 1320 40 1408 (by decide) (by omega),
            uninit_split sp0 1360 8 1408 (by decide) (by omega),
            uninit_split sp0 1368 24 1408 (by decide) (by omega)]]
    refine reaches_materialize_any (sp0 + 1216#64) 96 (by sep_frame; exact Entails.rfl)
      fun tail96 ht96 => ?_
    refine reaches_materialize_any (sp0 + 1320#64) 40 (by sep_frame; exact Entails.rfl)
      fun tail40 ht40 => ?_
    refine reaches_materialize_any (sp0 + 1368#64) 24 (by sep_frame; exact Entails.rfl)
      fun tail24 ht24 => ?_
    sym_steps to 0x154; sym_bind_regs r1
    simp only [cst16_off250_le128]
    have hb_sp : ∀ k : Nat, k ≤ 1392 → (sp0 + BitVec.ofNat 64 k).toNat + 16 ≤ 2 ^ 64 := fun k hk => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsTo_pair64_split (sp0 + 1080#64) 0#64 0#64 (hb_sp 1080 (by decide)),
        ptsTo_pair64_split (sp0 + 1104#64) 0#64 0#64 (hb_sp 1104 (by decide)),
        ptsTo_pair64_split (sp0 + 1128#64) 0#64 0#64 (hb_sp 1128 (by decide)),
        ptsTo_pair64_split (sp0 + 1152#64) 0#64 0#64 (hb_sp 1152 (by decide)),
        ptsTo_pair64_split (sp0 + 1176#64) 0#64 0#64 (hb_sp 1176 (by decide)),
        ptsTo_pair64_split (sp0 + 1200#64) 0#64 vecNoneNicheWord (hb_sp 1200 (by decide)),
        ptsTo_pair64_split (sp0 + 1392#64) 0#64 0#64 (hb_sp 1392 (by decide))]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpack_ss := pack_empty_session_structure m.Block (sp0 + 1064#64)
      tail96 tail40 tail24 hp344 ht96 ht40 ht24
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
    sep_rw [hpack_ss]
    exact Reaches.mono_pre (by dsimp only [sp0]; sep_frame)
      (hk_154 r1 ⟨rfl, rfl, hx8_rb0.symm, simdCsEq_v8_15 hs.2.2.2⟩
        rfl rfl rfl rfl rfl rfl)
  | some sd0 =>
    dsimp only [OptSessionStructureOwn, Option.getD]
    rw [sessionStructure_eq_head_tail320 m.Block (sp0 + 1064#64) .full sd0]
    sym_open_inv [RustVecU8Own] as ⟨sCap, sBuf, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩
    sym_steps to 0x10c; sym_branch hcmn1
    · sym_bind_regs r1
      have hrepack_sd0 :
          (ptsToU64 (sp0 + 1064#64) .full (BitVec.ofNat 64 sCap) ∗
            ptsToU64 ((sp0 + 1064#64) + 8#64) .full sBuf ∗
            ptsToU64 ((sp0 + 1064#64) + 16#64) .full
              (BitVec.ofNat 64 sd0.localIdentityPublic.length) ∗
            (if sCap = 0 then emp
             else ptsTo sBuf .full sd0.localIdentityPublic ∗
               if Dfrac.full = .full then
                 ptsToUninit (sBuf + BitVec.ofNat 64 sd0.localIdentityPublic.length)
                   (sCap - sd0.localIdentityPublic.length) ∗ m.Block sBuf sCap
               else emp) ∗
            SessionTail320Own m.Block ((sp0 + 1064#64) + 0x18#64) .full sd0) ⊢
          SessionStructureOwn m.Block (sp0 + 1064#64) .full sd0 := by
        rw [sessionStructure_eq_head_tail320 m.Block (sp0 + 1064#64) .full sd0]
        have hp_li := pack_rustVecU8Src (block := m.Block) (ptr := sp0 + 1064#64)
          (bufPtr := sBuf) (dq := .full) (cap := sCap) (bs := sd0.localIdentityPublic)
          ⟨hs24, hsLe, hs63, hsNe, hsBnd⟩
        simp only [↓reduceIte] at hp_li ⊢
        sep_rw [hp_li]; rw [pure_eq_emp hs344, emp_sepConj]; sep_frame
      sep_rw [hrepack_sd0]
      exact Reaches.mono_pre (by dsimp only [sp0]; sep_frame)
        (hk_154 r1 (p055SavedRegs_sret r1 hs hx8_rb0) rfl rfl rfl rfl rfl rfl)
    · exfalso
      have hfalse := ofNat64_add_one_ne_zero hs63
      simp only [bne_eq_false_iff_eq] at hcmn1
      rw [hcmn1] at hfalse; simp at hfalse

end LibsignalBinary.Proofs.Protocol.SessionRecord6f
