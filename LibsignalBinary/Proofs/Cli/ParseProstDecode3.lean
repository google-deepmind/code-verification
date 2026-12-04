/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode1a -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.ParseProstVarint
import LibsignalBinary.Proofs.Cli.ParseProstSkip1
import LibsignalBinary.Proofs.Cli.ParseProstDecode1
import LibsignalBinary.Proofs.Cli.ParseProstDecode2a
import LibsignalBinary.Proofs.Cli.ParseProstDecode2
import LibsignalBinary.Proofs.Cli.StoresDefs

/-!
# `SignedPreKeyRecordStructure::decode` Loop & Entrypoint (`Cli.ParseProstDecode3`)

Proves the strong-induction field loop at `+0x068` and the `0-sorry` `AbiCallOk` contract
`signed_pre_key_decode_atom_ok` for `<SignedPreKeyRecordStructure as prost::Message>::decode`
(`206i`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepExists_intro pure_sepConj_intro_left ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeKey
)
open CryptoVerification.RecordCodecs (
  decodeFieldsLoop SignedPreKeyRecordStructure
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstBufCursorOwn cliProstDecodeErr0Own_peek_nz
  cliProstDecodeVarintSpec_frameX16 cliProstDecodeVarintSpec_frameX30
  ptsToU64_pair_eq reaches_perm_from_2nd decodeVarintAux_suffix
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint (cli_prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstSkip1 (
  drop_chain suffix_of_drop_k ptsTo_split_at_drop
  wireType_ofNat_of_lt6 wireType_ofNat_of_ge6 key_and7_toNat key_hi32_iff lsr_w_3_toNat
)
open LibsignalBinary.Proofs.Cli.StoresDefs (spkDecodeSteps)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1a (
  cliSignedPreKeyDecodeAtom spkDecodeSubStack spkDecodeSubStack_bounds
  spkLoopPhys spkLoopSlots signedPreKeyDecodeSpec
  spk_decodeLoop_step_key_none spk_decodeLoop_step_merge_none spk_decodeLoop_step_ok
  spk_decodeSteps_pos spk_decodeSteps_step_ok
  prostDecodeErrorBox4_of_err0
  SpkSavedRegs spkSavedRegs_step spkSavedRegs_after_call
  SpkSavedArea SpkFieldsStackOwn SpkDecodePost
  spk_sub224_bound spk_off_eq spk_uninit_split spk_reaches_materialize_any
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1 (
  spk_epilogue_err_at_290 spk_from_err_at_174
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode2a (
  SpkLoopIH uninit48_split_8_40 uninit56_of_8_48
  reaches_forget_any spk_step1_budget forget_cursor_and_slice
  spk_branch_tag3_at_4c spk_branch_tag2_at_ec spk_branch_tag4_at_100
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode2 (
  reaches_push_front reaches_push_front2 reaches_push_front5
  spk_branch_tag1_at_114 spk_branch_tag5_at_b0 spk_branch_skip_at_12c
)

attribute [local simp]
  cliProstDecodeVarintSpec_frameX16 cliProstDecodeVarintSpec_frameX30

attribute [local irreducible] spkDecodeSubStack

/-! ## 1. Bit-Vector Helpers & `+0x068` Field-Decode Loop -/

private theorem ubfm3_lsr3_eq {key : BitVec 64} (hlt : key.toNat < 2 ^ 32) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3))
    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
      BitVec.zeroExtend 64 ((key.truncate 32).sshiftRight 3)
    else BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (key.truncate 32) >>> 3 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)))) =
      BitVec.ofNat 64 (key.toNat / 8) := by
  change BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3)) =
    BitVec.ofNat 64 (key.toNat / 8)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem uninit48_split_8_8_32 (sp0 : BitVec 64) (hbd : sp0.toNat + 224 ≤ 2 ^ 64) :
    ptsToUninit (sp0 + 112#64) 48 =
      (ptsToUninit (sp0 + 112#64) 8 ∗
       ptsToUninit (sp0 + 120#64) 8 ∗
       ptsToUninit (sp0 + 128#64) 32) := by
  have h1 := uninit48_split_8_40 sp0 hbd
  have h2 := ptsToUninit_add (addr := sp0 + 120#64) (m := 8) (n := 32) (by decide)
  rw [show (sp0 + 120#64) + 8#64 = sp0 + 128#64 by bv_omega] at h2
  rw [h1, h2]

private theorem rustVecU8Own_nil (block : BitVec 64 → Nat → SepProp) (vp : BitVec 64)
    (hbd : vp.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vp .full 0#64 ∗ ptsToU64 (vp + 8#64) .full 1#64 ∗ ptsToU64 (vp + 16#64) .full 0#64) ⊢
      RustVecU8Own block vp .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte, Carbon.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbd, Nat.le_refl 0, by decide, by decide, by decide⟩ Entails.rfl

private theorem spk_tag_gt5_conds {tag : Nat} (hge6 : 6 ≤ tag) (hlt29 : tag < 2 ^ 29) :
    let w := BitVec.ofNat 32 tag
    w.sle 2#32 = false ∧ (w == 3#32) = false ∧ (w == 4#32) = false ∧ (w != 5#32) = true := by
  intro w
  have hw_toNat : w.toNat = tag := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_toInt : w.toInt = (tag : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hw_toNat]
    simp only [show 2 * tag < 2 ^ 32 by omega, ↓reduceIte]
  have h1 : w.sle 2#32 = false := by
    rw [BitVec.sle_eq_decide, Bool.eq_false_iff]; intro h
    have hi := of_decide_eq_true h
    rw [hw_toInt, show (2#32 : BitVec 32).toInt = 2 by decide] at hi; omega
  have hne : ∀ k < 6, (w == BitVec.ofNat 32 k) = false := fun k hk => by
    rw [Bool.eq_false_iff]; intro h
    have he := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rw [hw_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at he; omega
  refine ⟨h1, hne 3 (by omega), hne 4 (by omega), ?_⟩
  rw [bne_iff_ne]; intro he
  have h5 := hne 5 (by omega); rw [he] at h5; simp at h5

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
private theorem spk_loop_body_at_68 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs curBs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_cur : spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur)
    (hsa_cur : spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs))
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs))
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curBs.length physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hsp0_224 := spk_sub224_bound hsp224
  have hv6c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x6c
  have hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by
    have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  rcases spk_off_eq (rb.sp - 224#64) with
    ⟨hoff56, hoff48, hoff40, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨hpa_2, hsa_2, hpa_r2, hsa_r2, hpa72, hsa72, hpa_p1, hsa_p1, _, _, hpa_e, hsa_e, _⟩
  have hpa_from : IO_STEP_PHYS ≤ paCur := by omega
  have hsa_from : IO_STEP_SLOTS ≤ saCur := by omega
  have hpa_frem : physOut ≤ paCur - IO_STEP_PHYS := by omega
  have hsa_frem : slotsOut ≤ saCur - IO_STEP_SLOTS := by omega
  have hcur_ne : curBs ≠ [] := by intro h; rw [h] at hcur_pos; simp at hcur_pos
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hcur_le hcur_drop
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r
    subst hsp_r hx29_r hx19_r hx24_r; rfl]
  rw [hsplit_bs]
  sym_steps to 0x6c
  have hcur64 : curBs.length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
  sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) dqSlice curBs paCur saCur hcur64
    hpl hctx hext)
  have hcs_dv : CalleeSavedPreserved _ _ := ‹_›
  have hs_dv := spkSavedRegs_after_call hs hcs_dv
  cases hdv : decodeVarint curBs with
  | none =>
    sym_bind_regs rDv
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    have hdk_none : decodeKey curBs = none := by simp [decodeKey, hdv]
    have hopt_none : opt = none := hopt.trans (spk_decodeLoop_step_key_none hcur_ne hdk_none)
    sym_open_inv as ⟨hx0_1⟩
    have hpeek := cliProstDecodeErr0Own_peek_nz m.Block rDv.x1
    refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch htbz
    · have hbox := prostDecodeErrorBox4_of_err0 m.Block rDv.x1
      sep_rw [hbox]
      refine reaches_forget_any (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8
        (by simp [leBytes64]) (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
      rw [hopt_none]
      refine Reaches.mono_pre ?_
        (spk_epilogue_err_at_290 (r := rDv) m rDv.x1 slicePtr rec dqSlice bs
          (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut
          rb hsp hsp224 hsret_bd herr_nz hpa_e hsa_e hpl hcode hext (spkSavedRegs_step hs_dv) rfl)
      unfold SpkSavedArea
      rw [← uninit56_of_8_48 (rb.sp - 224#64)]; sep_frame
    · exfalso; rw [hx0_1] at htbz; cases htbz
  | some p =>
    rcases p with ⟨key, rest⟩
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    obtain ⟨kd, hkd1, hkd_le, hrest_drop0⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdv
    have hsuf_c := suffix_of_drop_k hkd_le hrest_drop0
    obtain ⟨hrest_le, hrest_drop⟩ := drop_chain hcur_le hcur_drop hsuf_c.1 hsuf_c.2
    have hrest_lt : rest.length < curBs.length := by rw [hrest_drop0, List.length_drop]; omega
    sym_open_inv as ⟨hx0_0, hx1_key⟩
    rw [hx1_key, show bs.length - curBs.length + (curBs.length - rest.length) = bs.length - rest.length by omega]
    sym_branch htbz
    · exfalso; rw [hx0_0] at htbz; cases htbz
    · sym_steps; sym_branch hkey_hi
      · have hge32 : 2 ^ 32 ≤ key.toNat := key_hi32_iff.mp hkey_hi
        have hdk_none : decodeKey curBs = none := by simp only [decodeKey, hdv, hge32, ↓reduceIte]
        have hopt_none : opt = none := hopt.trans (spk_decodeLoop_step_key_none hcur_ne hdk_none)
        sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
        refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
        rw [uninit48_split_8_8_32 (rb.sp - 224#64) hsp0_224]
        sym_steps to 0x174
        refine spk_reaches_materialize_any (rb.sp - 224#64 + 128#64) 32 (by sep_frame; exact Entails.rfl)
          fun pad32 hpad32 => ?_
        have hcomb : (ptsTo (rb.sp - 224#64 + 120#64) .full (leBytes64 key) ∗
            ptsTo (rb.sp - 224#64 + 128#64) .full pad32) =
            ptsTo (rb.sp - 224#64 + 120#64) .full (leBytes64 key ++ pad32) := by
          have h := ptsTo_append (addr := rb.sp - 224#64 + 120#64) (dq := .full)
            (bs1 := leBytes64 key) (bs2 := pad32) (by simp [leBytes64, hpad32])
          rw [show (leBytes64 key).length = 8 by simp,
            show (rb.sp - 224#64 + 120#64) + 8#64 = rb.sp - 224#64 + 128#64 by bv_omega] at h
          exact h.symm
        sep_rw [Entails.of_eq hcomb]
        apply reaches_push_front; apply reaches_perm_from_2nd
        · exact spk_from_err_at_174 m 0x8000000000000004#64 slicePtr 4 (leBytes64 key ++ pad32)
            rec opt dqSlice bs paCur saCur physOut slotsOut rb hsp hsp224 hsret_bd hopt_none
            (by decide) rfl (by simp [leBytes64, hpad32]) hpa_from hsa_from hpa_frem hsa_frem
            hpl hcode hext (spkSavedRegs_step hs_dv) rfl
        · unfold SpkSavedArea; sep_frame
      · have hlt32 : key.toNat < 2 ^ 32 := by
          by_contra hge
          exact Bool.false_ne_true (hkey_hi.symm.trans (key_hi32_iff.mpr (by omega)))
        have hnot_ge32 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
        sym_steps; sym_branch hwt_ge6
        · have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
            rw [← key_and7_toNat]; exact wireType_ofNat_of_ge6 (of_decide_eq_true hwt_ge6)
          have hdk_none : decodeKey curBs = none := by
            simp only [decodeKey, hdv, hnot_ge32, ↓reduceIte, hwt_none]
          have hopt_none : opt = none := hopt.trans (spk_decodeLoop_step_key_none hcur_ne hdk_none)
          sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
          refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
          rw [uninit48_split_8_8_32 (rb.sp - 224#64) hsp0_224]
          sym_steps to 0x174
          refine spk_reaches_materialize_any (rb.sp - 224#64 + 128#64) 32 (by sep_frame; exact Entails.rfl)
            fun pad32 hpad32 => ?_
          have hcomb : (ptsTo (rb.sp - 224#64 + 120#64) .full (leBytes64 (key &&& 7#64)) ∗
              ptsTo (rb.sp - 224#64 + 128#64) .full pad32) =
              ptsTo (rb.sp - 224#64 + 120#64) .full (leBytes64 (key &&& 7#64) ++ pad32) := by
            have h := ptsTo_append (addr := rb.sp - 224#64 + 120#64) (dq := .full)
              (bs1 := leBytes64 (key &&& 7#64)) (bs2 := pad32) (by simp [leBytes64, hpad32])
            rw [show (leBytes64 (key &&& 7#64)).length = 8 by simp,
              show (rb.sp - 224#64 + 120#64) + 8#64 = rb.sp - 224#64 + 128#64 by bv_omega] at h
            exact h.symm
          sep_rw [Entails.of_eq hcomb]
          apply reaches_push_front; apply reaches_perm_from_2nd
          · exact spk_from_err_at_174 m 0x8000000000000003#64 slicePtr 3
              (leBytes64 (key &&& 7#64) ++ pad32)
              rec opt dqSlice bs paCur saCur physOut slotsOut rb hsp hsp224 hsret_bd hopt_none
              (by decide) rfl (by simp [leBytes64, hpad32]) hpa_from hsa_from hpa_frem hsa_frem
              hpl hcode hext (spkSavedRegs_step hs_dv) rfl
          · unfold SpkSavedArea; sep_frame
        · have hlt6 : key &&& 0x7#64 < 6#64 := by
            by_contra hge; exact (of_decide_eq_false hwt_ge6) (BitVec.not_lt.mp hge)
          obtain ⟨wt, hwt_some0, hwt_val⟩ := wireType_ofNat_of_lt6 hlt6
          have hwt_some : WireType.ofNat? (key.toNat % 8) = some wt := by rwa [← key_and7_toNat]
          sym_steps
          rw [ubfm3_lsr3_eq hlt32, hwt_val]
          sym_branch htag0
          · have htag_z : key.toNat / 8 = 0 := by
              have h := congrArg BitVec.toNat (beq_iff_eq.mp htag0)
              rwa [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32)] at h
            have hdiv_lt1 : key.toNat / 8 < 1 := by omega
            have hdk_none : decodeKey curBs = none := by
              simp only [decodeKey, hdv, hnot_ge32, ↓reduceIte, hwt_some, hdiv_lt1]
            have hopt_none : opt = none := hopt.trans (spk_decodeLoop_step_key_none hcur_ne hdk_none)
            sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
            refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
            rw [uninit48_split_8_40 (rb.sp - 224#64) hsp0_224]
            sym_steps to 0x174
            refine spk_reaches_materialize_any (rb.sp - 224#64 + 120#64) 40
              (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
            apply reaches_perm_from_2nd
            · exact spk_from_err_at_174 m 0x8000000000000005#64 slicePtr 5 pad40
                rec opt dqSlice bs paCur saCur physOut slotsOut rb hsp hsp224 hsret_bd hopt_none
                (by decide) rfl hpad40 hpa_from hsa_from hpa_frem hsa_frem
                hpl hcode hext (spkSavedRegs_step hs_dv) rfl
            · unfold SpkSavedArea; sep_frame
          · have htag_pos : 1 ≤ key.toNat / 8 := by
              by_contra h0
              have hz : key.toNat / 8 = 0 := by omega
              rw [hz] at htag0; simp at htag0
            have hdiv_ge1 : ¬ (key.toNat / 8 < 1) := by omega
            have htag_lt29 : key.toNat / 8 < 2 ^ 29 := by omega
            have hdk_ok : decodeKey curBs = some ((key.toNat / 8, wt), rest) := by
              simp only [decodeKey, hdv, hnot_ge32, ↓reduceIte, hwt_some, hdiv_ge1]
            generalize key.toNat / 8 = tag at htag_pos htag_lt29 hdk_ok ⊢
            have hsteps_pos : 1 ≤ spkDecodeSteps curBs.length rec curBs :=
              spk_decodeSteps_pos rec hcur_ne
            have hopt_step : match SignedPreKeyRecordStructure.mergeField rec tag wt rest with
                | none => opt = none
                | some (rec', nextBs) =>
                  opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
                    spkDecodeSteps nextBs.length rec' nextBs + 1 ≤
                      spkDecodeSteps curBs.length rec curBs := by
              cases hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest with
              | none => exact hopt.trans (spk_decodeLoop_step_merge_none hcur_ne hdk_ok hm)
              | some q =>
                refine ⟨hopt.trans (spk_decodeLoop_step_ok hcur_ne hdk_ok hm), ?_⟩
                have hs := spk_decodeSteps_step_ok hcur_ne hdk_ok hm
                omega
            have hx0_wt8 : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by
              cases wt <;> decide
            match tag with
            | 0 => omega
            | 1 =>
              sym_steps to 0x114
              apply reaches_perm_from_2nd
              · exact spk_branch_tag1_at_114 m wt slicePtr rec opt dqSlice bs rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur physOut slotsOut
                  rb hsp hsp224 hsret_bd hslice_bd hbs_cap
                  hrest_lt hrest_le hrest_drop hopt_step hpa_cur hsa_cur hpa_rem hsa_rem
                  hpl hctx hext ih (spkSavedRegs_step hs_dv) rfl
              · unfold SpkSavedArea; sep_frame
            | 2 =>
              sym_steps to 0xec
              apply reaches_perm_from_2nd
              · exact spk_branch_tag2_at_ec m wt slicePtr rec opt dqSlice bs rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur physOut slotsOut
                  rb hsp hsp224 hsret_bd hslice_bd hbs_cap hsteps_pos
                  hrest_lt hrest_le hrest_drop hopt_step hpa_cur hsa_cur hpa_rem hsa_rem
                  hpl hctx hext ih (spkSavedRegs_step hs_dv) hx0_wt8
              · unfold SpkSavedArea; sep_frame
            | 3 =>
              sym_steps to 0x4c
              apply reaches_perm_from_2nd
              · exact spk_branch_tag3_at_4c m wt slicePtr rec opt dqSlice bs rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur physOut slotsOut
                  rb hsp hsp224 hsret_bd hslice_bd hbs_cap hsteps_pos
                  hrest_lt hrest_le hrest_drop hopt_step hpa_cur hsa_cur hpa_rem hsa_rem
                  hpl hctx hext ih (spkSavedRegs_step hs_dv) hx0_wt8
              · unfold SpkSavedArea; sep_frame
            | 4 =>
              sym_steps to 0x100
              apply reaches_perm_from_2nd
              · exact spk_branch_tag4_at_100 m wt slicePtr rec opt dqSlice bs rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur physOut slotsOut
                  rb hsp hsp224 hsret_bd hslice_bd hbs_cap hsteps_pos
                  hrest_lt hrest_le hrest_drop hopt_step hpa_cur hsa_cur hpa_rem hsa_rem
                  hpl hctx hext ih (spkSavedRegs_step hs_dv) hx0_wt8
              · unfold SpkSavedArea; sep_frame
            | 5 =>
              sym_steps to 0xb0
              apply reaches_perm_from_2nd
              · exact spk_branch_tag5_at_b0 m wt slicePtr rec opt dqSlice bs rest
                  curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur physOut slotsOut
                  rb hsp hsp224 hsret_bd hslice_bd hbs_cap
                  hrest_lt hrest_le hrest_drop hopt_step hpa_cur hsa_cur hpa_rem hsa_rem
                  hpl hctx hext ih (spkSavedRegs_step hs_dv) rfl
              · unfold SpkSavedArea; sep_frame
            | tag6 + 6 =>
              dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
              have htr32 : (BitVec.ofNat 64 (tag6 + 6)).truncate 32 = BitVec.ofNat 32 (tag6 + 6) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              obtain ⟨hc_le2, hc_eq3, hc_eq4, hc_ne5⟩ := spk_tag_gt5_conds (tag := tag6 + 6) (by omega) htag_lt29
              sym_steps; sym_branch hle2
              · exfalso
                have hle_bv : ((BitVec.ofNat 64 (tag6 + 6)).truncate 32).sle 2#32 = true := by
                  simpa [BitVec.sle] using hle2
                rw [htr32, hc_le2] at hle_bv; cases hle_bv
              · sym_steps; sym_branch heq3
                · exfalso
                  change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) == 3#32) = true at heq3
                  rw [htr32, hc_eq3] at heq3; cases heq3
                · sym_steps; sym_branch heq4
                  · exfalso
                    change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) == 4#32) = true at heq4
                    rw [htr32, hc_eq4] at heq4; cases heq4
                  · sym_steps; sym_branch hne5
                    · apply reaches_perm_from_2nd
                      · exact spk_branch_skip_at_12c m wt (tag6 + 6) slicePtr rec opt dqSlice bs rest
                          curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur physOut slotsOut
                          rb hsp hsp224 hsret_bd hslice_bd hbs_cap
                          (by omega) hrest_lt hrest_le hrest_drop hopt_step hpa_cur hsa_cur hpa_rem hsa_rem
                          hpl hctx hext ih (spkSavedRegs_step hs_dv) hx0_wt8
                          (by dsimp only; rw [htr32]; apply BitVec.eq_of_toNat_eq; simp)
                      · unfold SpkSavedArea; sep_frame
                    · exfalso
                      change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) != 5#32) = false at hne5
                      rw [htr32, hc_ne5] at hne5; cases hne5

private theorem spk_loop_at_68 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    ∀ (n : Nat) (curBs : List (BitVec 8)) (rec : SignedPreKeyRecordStructure) (paCur saCur : Nat),
      curBs.length = n →
      1 ≤ curBs.length →
      curBs.length ≤ bs.length →
      curBs = bs.drop (bs.length - curBs.length) →
      opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs →
      spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur →
      spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur →
      physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs) →
      slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs) →
      ∀ (r : MachineRegs), SpkSavedRegs rb r →
        Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
          (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
            SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
            CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
              (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
            ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
            ptsToUninit rb.x0 88 ∗
            ptsTo slicePtr dqSlice bs ∗
            m.Heap paCur saCur)
          (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curBs rec paCur saCur hn hpos hle hdrop hopt hpa hsa hpr hsr r hs
    subst hn
    exact spk_loop_body_at_68 m slicePtr rec opt dqSlice bs curBs paCur saCur physOut slotsOut
      rb hsp hsp224 hsret_bd hslice_bd hbs_cap hpos hle hdrop hopt hpa hsa hpr hsr hpl hctx hext
      (fun nextBs rec' paNext saNext hlt => ih nextBs.length hlt nextBs rec' paNext saNext rfl)
      hs

/-! ## 2. `signed_pre_key_decode_atom_ok` -/

private theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    Carbon.StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ Carbon.StackBelow sp cap := by
  unfold Carbon.StackBelow
  exact Carbon.pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
theorem signed_pre_key_decode_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id) ctx
      (signedPreKeyDecodeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hv6c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x6c
  have hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by
    have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [signedPreKeyDecodeSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret_bd, hslice_bd, hbs_cap, hpa, hsa⟩
  subst hx0
  refine Reaches.mono_pre
    (by sep_rw [stackBelow_dup_bound rb.sp (224 + spkDecodeSubStack m)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hsp224⟩
  have hsp224_le : 224 ≤ 224 + spkDecodeSubStack m := by omega
  sym_stack_alloc 224
  apply reaches_push_front2
  have hsp0_224 := spk_sub224_bound hsp224
  rcases spk_off_eq (rb.sp - 224#64) with
    ⟨hoff56, _, _, _, _, _, _, _, h16_8, h16_16, h40_8, h40_16, h64_8, h64_16⟩
  have hsplit224 : ptsToUninit (rb.sp - 224#64) 224 =
      (ptsToUninit (rb.sp - 224#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 16#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 32#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 48#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 64#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 80#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 96#64) 4 ∗
       ptsToUninit (rb.sp - 224#64 + 100#64) 4 ∗
       ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
       ptsToUninit (rb.sp - 224#64 + 160#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 176#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 192#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 208#64) 16) := by
    have h0 : ptsToUninit (rb.sp - 224#64) 224 = ptsToUninit ((rb.sp - 224#64) + 0#64) (224 - 0) := by
      rw [BitVec.add_zero]
    rw [h0,
      spk_uninit_split (rb.sp - 224#64) 0 16 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 16 16 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 32 16 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 48 16 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 64 16 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 80 16 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 96 4 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 100 4 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 104 8 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 112 48 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 160 16 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 176 16 224 (by omega) hsp0_224,
      spk_uninit_split (rb.sp - 224#64) 192 16 224 (by omega) hsp0_224,
      BitVec.add_zero]
  rw [hsplit224]
  sym_steps to 0x68
  rw [hx1, hx2]
  sym_bind_regs rInit
  have hs_init : SpkSavedRegs rb rInit := ⟨rfl, rfl, rfl, rfl, {}⟩
  have hp0 := ptsToU64_pair_eq (rb.sp - 224#64) slicePtr (BitVec.ofNat 64 bs.length)
  have hp16 := ptsToU64_pair_eq (rb.sp - 224#64 + 16#64) 0#64 1#64
  have hp32 := ptsToU64_pair_eq (rb.sp - 224#64 + 32#64) 0#64 0#64
  have hp48 := ptsToU64_pair_eq (rb.sp - 224#64 + 48#64) 1#64 0#64
  have hp64 := ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) 0#64 1#64
  have hp80 := ptsToU64_pair_eq (rb.sp - 224#64 + 80#64) 0#64 0#64
  rw [h16_8] at hp16
  rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega] at hp32
  rw [show (rb.sp - 224#64 + 48#64) + 8#64 = rb.sp - 224#64 + 56#64 by bv_omega] at hp48
  rw [h64_8] at hp64
  rw [show (rb.sp - 224#64 + 80#64) + 8#64 = rb.sp - 224#64 + 88#64 by bv_omega] at hp80
  sep_rw [Entails.of_eq hp0]; sep_rw [Entails.of_eq hp16]; sep_rw [Entails.of_eq hp32]
  sep_rw [Entails.of_eq hp48]; sep_rw [Entails.of_eq hp64]; sep_rw [Entails.of_eq hp80]
  have hb_sp16 : (rb.sp - 224#64 + 16#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 16 < 2 ^ 64)]; omega
  have hb_sp40 : (rb.sp - 224#64 + 40#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 40 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 40 < 2 ^ 64)]; omega
  have hb_sp64 : (rb.sp - 224#64 + 64#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 64 < 2 ^ 64)]; omega
  have hb_sp104 : (rb.sp - 224#64 + 104#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 104 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 104 < 2 ^ 64)]; omega
  have hv1 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 16#64) hb_sp16
  have hv2 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 40#64) hb_sp40
  have hv3 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 64#64) hb_sp64
  rw [h16_8, h16_16] at hv1; rw [h40_8, h40_16] at hv2; rw [h64_8, h64_16] at hv3
  sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]
  have hcur_init :
      (ptsTo (rb.sp - 224#64 + 104#64) .full (leBytes64 (rb.sp - 224#64)) ∗
       ptsToU64 (rb.sp - 224#64) .full slicePtr ∗
       ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64) slicePtr bs :=
    pure_sepConj_intro_left ⟨hb_sp104, by omega, hslice_bd⟩ Entails.rfl
  change Reaches _ _ _ (SpkDecodePost m rb.x0 slicePtr dqSlice bs
    (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs)
    (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
    (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs)) rb)
  cases bs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil, spkDecodeSteps] at hcur_init hslice_bd hpa hsa ⊢
    sep_rw [hcur_init]
    apply reaches_push_front5
    rcases spk_step1_budget hpa hsa (Nat.le_refl _) (Nat.le_refl _) with
      ⟨_, _, _, _, hpa72, hsa72, _, _, _, _, hpa_e, hsa_e, _⟩
    sym_steps to 0x6c
    sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      slicePtr dqSlice [] physAvail slotsAvail (by decide) hpl hctx hext)
    have hcs_dv : CalleeSavedPreserved _ _ := ‹_›
    have hs_dv := spkSavedRegs_after_call hs_init hcs_dv
    rw [show decodeVarint [] = none from rfl]
    dsimp only []
    sym_bind_regs rDv
    sym_open_inv as ⟨hx0_1⟩
    have hpeek := cliProstDecodeErr0Own_peek_nz m.Block rDv.x1
    refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch htbz
    · have hbox := prostDecodeErrorBox4_of_err0 m.Block rDv.x1
      sep_rw [hbox]
      refine reaches_forget_any (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8
        (by simp [leBytes64]) (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre ?_
        (spk_epilogue_err_at_290 (r := rDv) m rDv.x1 slicePtr SignedPreKeyRecordStructure.empty dqSlice []
          (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)
          (physAvail - spkLoopPhys 0) (slotsAvail - spkLoopSlots 0)
          rb hsp hsp224 hsret_bd herr_nz hpa_e hsa_e hpl hcode hext (spkSavedRegs_step hs_dv) rfl)
      unfold SpkSavedArea SpkFieldsStackOwn SignedPreKeyRecordStructure.empty ptsToU32 ptsToU64
      rw [← uninit56_of_8_48 (rb.sp - 224#64)]; sep_frame
    · exfalso; rw [hx0_1] at htbz; cases htbz
  | cons b0 bs0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine Reaches.mono_pre ?_
      (spk_loop_at_68 m slicePtr (SignedPreKeyRecordStructure.decode (b0 :: bs0)) dqSlice (b0 :: bs0)
        (physAvail - spkLoopPhys (spkDecodeSteps (b0 :: bs0).length .empty (b0 :: bs0)))
        (slotsAvail - spkLoopSlots (spkDecodeSteps (b0 :: bs0).length .empty (b0 :: bs0)))
        rb hsp hsp224 hsret_bd hslice_bd hbs_cap hpl hctx hext
        (b0 :: bs0).length (b0 :: bs0) SignedPreKeyRecordStructure.empty physAvail slotsAvail
        rfl (by simp) (Nat.le_refl _) (by simp) rfl hpa hsa (Nat.le_refl _) (Nat.le_refl _)
        rInit hs_init)
    simp only [Nat.sub_self, BitVec.add_zero]
    sep_rw [hcur_init]
    unfold SpkSavedArea SpkFieldsStackOwn SignedPreKeyRecordStructure.empty ptsToU32 ptsToU64
    sep_frame

end LibsignalBinary.Proofs.Cli.ParseProstDecode3
