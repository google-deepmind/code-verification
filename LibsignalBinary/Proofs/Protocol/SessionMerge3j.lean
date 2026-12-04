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
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2b
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge3g
import LibsignalBinary.Proofs.Protocol.SessionMerge3i
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Unified `P031` (`Chain::merge`) Outer Key Validation & Key Varint (`Protocol.SessionMerge3j`)

Proves unified `outer_key_validate_at_18c` (`+0x18c..+0x1a8`, `+0x680..+0x6a8`) and
`outer_key_varint_at_130` (`+0x130..+0x18c`, `+0x0a4..+0x0a8`, `+0x628..+0x63c`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3j

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp SepPersistent Dfrac Entails ptsTo ptsToU64 ptsToUninit
  regsOwn Reaches ptsTo_append pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord ProtoChainData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP decodeSubmessageLoop
  mergeChainField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (decodeVarint_fast1 prostDecodeErrLe_of_err0
  prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeAtom
  reaches_materialize_any reaches_forget_any
  uninit_split decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0
  decodeKey_some_of_valid ChainSavedRegs ChainSavedArea chain_sub256_bound)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (chain_sp0_aligned chainSavedRegs_upd
  chainSavedRegs_of_call chain_err_ret_at_0f0 chain_err_from_at_0e8 chain_err_word_at_0e4)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound
  reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq reaches_forget_cursor
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.SessionMerge3g (forget_sret24_at_8)
open LibsignalBinary.Proofs.Protocol.SessionMerge3i (chain_outer_field_at_1a8)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost ChainCapMode ProtoChainModeOwn protoChainModeOwn_to_own
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  ProtoMergeEnv ChainMergeUnifiedPost
  reaches_chain_err72_from_heap reaches_chain_err_no_alloc
)

private theorem ubfm_self : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
private theorem ubfm_self_and :
    (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true := rfl
attribute [local simp] ubfm_self ubfm_self_and
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30

/-! ## 1. Outer Key Validation (`+0x18c`) & Key Varint (`+0x130`) -/

set_option maxHeartbeats 400000 in
private theorem outer_key_validate_at_18c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem fuel : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr key : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs cur bs1 : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb rInit : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hgt_rem : targetRem < cur.length) (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hdv : decodeVarint cur = some (key, bs1))
    (hpa_in : genLoopCost (mergeChainField depth) (E.chainFieldP mode depth) E.errP targetRem
        (fuel + 1) ch cur ≤ paCur)
    (hsa_in : genLoopCost (mergeChainField depth) (E.chainFieldS mode depth) E.errS targetRem
        (fuel + 1) ch cur ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergeChainField depth) targetRem (fuel + 1) ch cur = none →
      res = none)
    (herr_pa : decodeSubmessageLoop (mergeChainField depth) targetRem (fuel + 1) ch cur = none →
      physOut ≤ paCur - genLoopCost (mergeChainField depth) (E.chainFieldP mode depth) E.errP
        targetRem (fuel + 1) ch cur)
    (herr_sa : decodeSubmessageLoop (mergeChainField depth) targetRem (fuel + 1) ch cur = none →
      slotsOut ≤ saCur - genLoopCost (mergeChainField depth) (E.chainFieldS mode depth) E.errS
        targetRem (fuel + 1) ch cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r)
    (hx0 : r.x0 = key) (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21_eq : r.x21 = rInit.x21) (hx21 : r.x21.truncate 32 = BitVec.ofNat 32 (depth - 1))
    (hx22_eq : r.x22 = rInit.x22) (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx24 : r.x24 = BitVec.ofNat 64 targetRem)
    (hx25 : r.x25 = rb.sp - 256#64 + 8#64) (hx26 : r.x26 = 1#64)
    (hk_step : ∀ (rNext : MachineRegs) (ch' : ProtoChainData) (bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeChainField depth ch tag wt bs1 = some (ch', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr →
      rNext.x21 = rInit.x21 → rNext.x22 = rInit.x22 →
      rNext.x24 = BitVec.ofNat 64 targetRem →
      rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = 1#64 →
      paCur - E.chainFieldP mode depth ch tag wt bs1 ≤ paNext →
      saCur - E.chainFieldS mode depth ch tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x120#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x18c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hnle : ¬ cur.length ≤ targetRem := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := key, x19 := bufPtrPtr, x20 := chainPtr, x24 := BitVec.ofNat 64 targetRem,
      x25 := rb.sp - 256#64 + 8#64, x26 := 1#64,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx19 hx20 hx24 hx25 hx26
    subst hsp_r hx29_r hx0 hx19 hx20 hx24 hx25 hx26; rfl
  rw [hr_eq]; dsimp only [ChainSavedArea]
  sym_steps; sym_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte,
      hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
    have hsum := E.err_sum_eq
    have hu160 : ptsToUninit (rb.sp - 256#64) 160 =
        (ptsToUninit (rb.sp - 256#64) 16 ∗ ptsToUninit (rb.sp - 256#64 + 16#64) 8 ∗
         ptsToUninit (rb.sp - 256#64 + 24#64) 136) := by
      have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
        rw [BitVec.add_zero]
      rw [h0, uninit_split (rb.sp - 256#64) 0 16 160 (by omega) (by omega),
          uninit_split (rb.sp - 256#64) 16 8 160 (by omega) (by omega), BitVec.add_zero]
    rw [hu160]; sym_steps to 0x0e4; sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (rb.sp - 256#64 + 16#64) (leBytes64 key) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
    refine reaches_chain_err72_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
      paCur saCur physOut slotsOut rb herr_none (by omega) (by omega)
      (by sep_frame; exact Entails.rfl)
      fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
    refine Reaches.mono_pre ?_
      (chain_err_word_at_0e4 (r := rErr) mErr depth 4 chainPtr bufPtrPtr slicePtr dataPtr
        (speTagBaseWord + BitVec.ofNat 64 4) dq ch bs res paE saE paFloorE saFloorE rb
        hsp (by rw [hSub]; exact hsp256) hd2 herr_none (by decide) rfl
        (by omega) (by omega) (by omega) (by omega)
        hpl hcode hext (chainSavedRegs_upd rErr hs) rfl)
    dsimp only [ChainSavedArea]; rw [hu160, hSub, hBlk]; sep_rw [hch_own]; sep_frame
  · have hhi32' : (key >>> 32 != 0#64) = false := by clear *- hhi32; simp at hhi32; rw [hhi32]; rfl
    sym_steps; sym_branch hge6
    · have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32' (by simpa using hge6)
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte,
        hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
      have hsum := E.err_sum_eq
      have hu160 : ptsToUninit (rb.sp - 256#64) 160 =
          (ptsToUninit (rb.sp - 256#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 8#64) 16 ∗
           ptsToUninit (rb.sp - 256#64 + 24#64) 32 ∗ ptsToUninit (rb.sp - 256#64 + 56#64) 104) := by
        have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
          rw [BitVec.add_zero]
        rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
            uninit_split (rb.sp - 256#64) 8 16 160 (by omega) (by omega),
            uninit_split (rb.sp - 256#64) 24 32 160 (by omega) (by omega), BitVec.add_zero]
      rw [hu160]; sym_steps to 0x0e8; sym_bind_regs rErr
      refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_materialize_any (rb.sp - 256#64 + 24#64) 32 (by sep_frame; exact Entails.rfl)
        fun tail32 htail32 => ?_
      let kw := 0x8000000000000003#64
      let tail40 := leBytes64 (key &&& 0x7#64) ++ tail32
      have hcomb : (ptsTo (rb.sp - 256#64 + 8#64) .full (leBytes64 kw ++ leBytes64 (key &&& 0x7#64)) ∗
          ptsTo (rb.sp - 256#64 + 24#64) .full tail32) =
          ptsTo (rb.sp - 256#64 + 8#64) .full (leBytes64 kw ++ tail40) := by
        have h := (ptsTo_append (addr := rb.sp - 256#64 + 8#64) (dq := .full)
          (bs1 := leBytes64 kw ++ leBytes64 (key &&& 0x7#64)) (bs2 := tail32)
          (by simp [leBytes64, htail32])).symm
        rw [show (leBytes64 kw ++ leBytes64 (key &&& 0x7#64)).length = 16 by simp [leBytes64],
            show (rb.sp - 256#64 + 8#64) + 16#64 = rb.sp - 256#64 + 24#64 by bv_omega] at h
        simpa [tail40, List.append_assoc] using h
      have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
      refine reaches_chain_err72_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
        paCur saCur physOut slotsOut rb herr_none (by omega) (by omega)
        (by sep_frame; exact Entails.rfl)
        fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
      refine Reaches.mono_pre ?_
        (chain_err_from_at_0e8 (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq
          (leBytes64 kw ++ tail40) ch bs res paE saE paFloorE saFloorE rb
          hsp (by rw [hSub]; exact hsp256) hd2 herr_none
          (prostKindNonOwning_of_word tail40 (by simp [tail40, leBytes64, htail32]) (k := 3) (by decide) rfl)
          (by omega) (by omega) (by omega) (by omega) hpl hcode hext (chainSavedRegs_upd rErr hs))
      dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [Entails.of_eq hcomb]; sep_rw [hch_own]; sep_frame
    · have hlt6 : key &&& 0x7#64 < 6#64 := by clear *- hge6; simp at hge6; exact hge6
      sym_steps; sym_branch htag0
      · have htag0' : (key.truncate 32 >>> 3 == 0#32) = true := by clear *- htag0; simp at htag0 ⊢; bv_omega
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32' hlt6 htag0'
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte,
          hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        have hsum := E.err_sum_eq
        sym_steps to 0x0e4; sym_bind_regs rErr
        refine reaches_forget_cursor bufPtrPtr slicePtr _ bs1 (by sep_frame; exact Entails.rfl) ?_
        have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
        refine reaches_chain_err72_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
          paCur saCur physOut slotsOut rb herr_none (by omega) (by omega)
          (by sep_frame; exact Entails.rfl)
          fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
        refine Reaches.mono_pre ?_
          (chain_err_word_at_0e4 (r := rErr) mErr depth 5 chainPtr bufPtrPtr slicePtr dataPtr
            (speTagBaseWord + BitVec.ofNat 64 5) dq ch bs res paE saE paFloorE saFloorE rb
            hsp (by rw [hSub]; exact hsp256) hd2 herr_none (by decide) rfl
            (by omega) (by omega) (by omega) (by omega)
            hpl hcode hext (chainSavedRegs_upd rErr hs) rfl)
        dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame
      · have htag_nz : (key.truncate 32 >>> 3 == 0#32) = false := by clear *- htag0; simp at htag0 ⊢; bv_omega
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ :=
          decodeKey_some_of_valid hdv hhi32' hlt6 htag_nz
        simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk_s]
          at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_bind_regs rFld
        refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_outer_field_at_1a8 (r := rFld) E mode depth (key.toNat / 8) wt
            chainPtr bufPtrPtr slicePtr dataPtr dq ch bs bs1 res paCur saCur physOut slotsOut rb
            hsp hsp256 hd2 hd32 htag1 htag29 hbs_cap hbnd hbs1_le hbs1_drop hlen_cap
            (by omega) (by omega)
            (fun hm_n => herr_none (by rw [hm_n]))
            (fun hm_n => by have hp := herr_pa (by rw [hm_n]); rw [hm_n] at hp; dsimp at hp; omega)
            (fun hm_n => by have hs0 := herr_sa (by rw [hm_n]); rw [hm_n] at hs0; dsimp at hs0; omega)
            hpl hcode hrt (chainSavedRegs_upd rFld hs)
            hwt_eq (by dsimp only [rFld]; clear *- htag_eq; simp [← htag_eq]; bv_omega)
            rfl rfl hx21 hx22 rfl rfl
            (fun rNext ch' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN
                h19N h20N h21N h22N h24N h25N h26N hpaN hsaN =>
              hk_step rNext ch' bs2 (key.toNat / 8) wt paN saN hdk_s hm_ok hbs2_le hbs2_drop hsN
                h19N h20N (h21N.trans hx21_eq) (h22N.trans hx22_eq) h24N h25N h26N hpaN hsaN))

set_option maxHeartbeats 400000 in
theorem outer_key_varint_at_130 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem fuel : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs cur : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb rInit : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hgt_rem : targetRem < cur.length) (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : genLoopCost (mergeChainField depth) (E.chainFieldP mode depth) E.errP targetRem
        (fuel + 1) ch cur ≤ paCur)
    (hsa_in : genLoopCost (mergeChainField depth) (E.chainFieldS mode depth) E.errS targetRem
        (fuel + 1) ch cur ≤ saCur)
    (herr_none : decodeSubmessageLoop (mergeChainField depth) targetRem (fuel + 1) ch cur = none →
      res = none)
    (herr_pa : decodeSubmessageLoop (mergeChainField depth) targetRem (fuel + 1) ch cur = none →
      physOut ≤ paCur - genLoopCost (mergeChainField depth) (E.chainFieldP mode depth) E.errP
        targetRem (fuel + 1) ch cur)
    (herr_sa : decodeSubmessageLoop (mergeChainField depth) targetRem (fuel + 1) ch cur = none →
      slotsOut ≤ saCur - genLoopCost (mergeChainField depth) (E.chainFieldS mode depth) E.errS
        targetRem (fuel + 1) ch cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r)
    (hx2 : r.x2 = BitVec.ofNat 64 cur.length) (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21_eq : r.x21 = rInit.x21) (hx21 : r.x21.truncate 32 = BitVec.ofNat 32 (depth - 1))
    (hx22_eq : r.x22 = rInit.x22) (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx23 : r.x23 = slicePtr) (hx24 : r.x24 = BitVec.ofNat 64 targetRem)
    (hx25 : r.x25 = rb.sp - 256#64 + 8#64) (hx26 : r.x26 = 1#64)
    (hk_step : ∀ (rNext : MachineRegs) (ch' : ProtoChainData) (bs1 bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeChainField depth ch tag wt bs1 = some (ch', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr →
      rNext.x21 = rInit.x21 → rNext.x22 = rInit.x22 →
      rNext.x24 = BitVec.ofNat 64 targetRem →
      rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = 1#64 →
      paCur - E.chainFieldP mode depth ch tag wt bs1 ≤ paNext →
      saCur - E.chainFieldS mode depth ch tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x120#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x130#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_sl := hst_bnds.1; have hst_slow := hst_bnds.2.1
  have hv160 := hpl.no_veneers chainMergeAtom.id 0x160
  have hv62c := hpl.no_veneers chainMergeAtom.id 0x62c
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hcur_bd := sub_ptr_bound hbs_lt64 hbnd hcur_le
  have hnle : ¬ cur.length ≤ targetRem := by omega
  have hpa_ve : E.errP ≤ paCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hpa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hpa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by
    simp only [genLoopCost, hnle, ↓reduceIte] at hsa_in
    cases hd : decodeKey cur with
    | none => simp only [hd] at hsa_in; omega
    | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hsa_in; omega
  rcases cur with _ | ⟨b0, rest⟩
  · simp at hgt_rem
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := bufPtrPtr, x20 := chainPtr,
      x23 := slicePtr, x24 := BitVec.ofNat 64 targetRem,
      x25 := rb.sp - 256#64 + 8#64, x26 := 1#64,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx2 hx19 hx20 hx23 hx24 hx25 hx26
    subst hsp_r hx29_r hx2 hx19 hx20 hx23 hx24 hx25 hx26; rfl
  rw [hr_eq]
  have hcons_bs := ptsTo_sub_cons_u8 (dq := dq) hbs_cap hbnd hcur_le hdrop
  dsimp only at hcons_bs; rw [hcons_bs]; dsimp only [ChainSavedArea]
  sym_steps; sym_branch htbnz63
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
    have hslice_path : ∀ (rS : MachineRegs), ChainSavedRegs rb rS →
        rS.x1 = dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
        rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
        rS.x19 = bufPtrPtr → rS.x20 = chainPtr →
        rS.x21 = rInit.x21 → rS.x22 = rInit.x22 → rS.x23 = slicePtr →
        rS.x24 = BitVec.ofNat 64 targetRem →
        rS.x25 = rb.sp - 256#64 + 8#64 → rS.x26 = 1#64 →
        (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
        Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x15c#64)
          (ctx ∗ regsOwn rS ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
            ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
            ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
          (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
      intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hx23S hx24S hx25S hx26S hcond
      have hspS := hsS.1; have hx29S := hsS.2.1
      have hrS_eq : rS = { rS with
          x1 := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
          x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := bufPtrPtr, x20 := chainPtr,
          x23 := slicePtr, x24 := BitVec.ofNat 64 targetRem,
          x25 := rb.sp - 256#64 + 8#64, x26 := 1#64,
          x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
        cases rS; dsimp at hspS hx29S hx1S hx2S hx19S hx20S hx23S hx24S hx25S hx26S
        subst hspS hx29S hx1S hx2S hx19S hx20S hx23S hx24S hx25S hx26S; rfl
      rw [hrS_eq]; dsimp only [ChainSavedArea]
      have hu160 : ptsToUninit (rb.sp - 256#64) 160 =
          (ptsToUninit (rb.sp - 256#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 8#64) 24 ∗
           ptsToUninit (rb.sp - 256#64 + 32#64) 128) := by
        have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
          rw [BitVec.add_zero]
        rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
            uninit_split (rb.sp - 256#64) 8 24 160 (by omega) (by omega), BitVec.add_zero]
      rw [hu160]; sym_steps
      have hsret24 : (rb.sp - 256#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hcond' : 10 ≤ rest.length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false :=
        hcond.imp (fun h => by simp at h; omega) id
      have hex : ∃ (hne' : b0 :: rest ≠ []),
          10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false := ⟨hne, hcond'⟩
      sym_call (E.sub_decode_varint_slice_ok (rb.sp - 256#64 + 8#64) dataPtr dq
        bs (b0 :: rest) paCur saCur)
      have hs_sl := chainSavedRegs_of_call hsS ‹_›
      cases hdv : decodeVarint (b0 :: rest) with
      | some p =>
        rcases p with ⟨key, bs1⟩; dsimp only
        obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ :=
          slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
        sym_steps; sym_branch hblo
        · exact absurd (by simpa using hblo) hnlt
        · sym_steps to 0x18c; sym_bind_regs rVal
          have h24 : ptsToU64 (rb.sp - 256#64 + 24#64) .full
              (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
              ptsTo (rb.sp - 256#64 + 24#64) .full
                (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
          refine forget_sret24_at_8 (rb.sp - 256#64) 0#64 key
            (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
            hsp0_bd (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
          refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
            (outer_key_validate_at_18c (r := rVal) E mode depth targetRem fuel
              chainPtr bufPtrPtr slicePtr dataPtr key dq ch bs (b0 :: rest) bs1 res
              paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hlen_cap hdv hpa_in hsa_in herr_none herr_pa herr_sa
              hpl hcode hrt (chainSavedRegs_upd rVal hs_sl) rfl rfl rfl
              hx21S (by dsimp only [rVal]; rw [hx21S, ← hx21_eq, hx21])
              hx22S (by dsimp only [rVal]; rw [hx22S, ← hx22_eq, hx22])
              rfl rfl rfl
              (fun rNext ch' bs2 tag wt paN saN hdk hm_ok =>
                hk_step rNext ch' bs1 bs2 tag wt paN saN hdk hm_ok))
      | none =>
        dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, genLoopCost,
          hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        have hsum := E.err_sum_eq
        sym_steps to 0x0f0; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _
          (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
        refine forget_sret24_at_8 (rb.sp - 256#64) 1#64 boxPtr pad8
          hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
        have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
        refine reaches_chain_err_no_alloc E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
          (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb herr_none
          (by omega) (by omega) (by sep_frame; exact Entails.rfl)
          fun mErr paE saE paFloorE saFloorE hBlk hSub _ _ hpaE hsaE => ?_
        sep_rw [prostDecodeErrLe_of_err0 E.Block 2 boxPtr]
        refine Reaches.mono_pre ?_
          (chain_err_ret_at_0f0 (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr boxPtr
            dq ch bs res paE saE paFloorE saFloorE rb
            hsp (by rw [hSub]; exact hsp256) herr_none hpaE hsaE hcode
            (chainSavedRegs_upd rErr hs_sl) rfl)
        dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame
    sym_steps; sym_branch hbhi10
    · have h11 : 11 ≤ (b0 :: rest).length := by
        have hlt10 : 10#64 < BitVec.ofNat 64 (rest.length + 1) := by simpa using hbhi10
        rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hcur_lt64)] at hlt10
        simp; omega
      sym_bind_regs rS
      refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
        (hslice_path rS (chainSavedRegs_upd rS hs)
          (by dsimp only [rS]; simp only [List.length_cons])
          (by dsimp only [rS]; simp only [List.length_cons])
          rfl rfl hx21_eq hx22_eq rfl rfl rfl rfl (Or.inl h11))
    · have hlast_bs := ptsTo_sub_last_u8 (dq := dq) hne hbs_cap hbnd hcur_le hdrop
      dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]
      sym_steps; sym_branch hlast31
      · sep_rw [Entails.of_eq hlast_bs.symm]; sym_steps
        have hcur_pack :
            (ptsToU64 bufPtrPtr .full slicePtr ∗
             ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (rest.length + 1))) ∗
             ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1))) ⊢
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) (b0 :: rest) := by
          simp only [List.length_cons]
          exact pure_sepConj_intro_left ⟨hbp8, hsl16, by simpa using hcur_bd⟩ (by sep_frame)
        sep_rw [hcur_pack]
        sym_call (E.sub_decode_varint_slow_ok bufPtrPtr slicePtr dataPtr dq bs (b0 :: rest) paCur saCur)
        have hs_sw := chainSavedRegs_of_call hs ‹_›
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨key, bs1⟩; dsimp only
          sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
          rw [hx0_0, hx1_k]; sym_steps to 0x18c; sym_bind_regs rVal
          refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
            (outer_key_validate_at_18c (r := rVal) E mode depth targetRem fuel
              chainPtr bufPtrPtr slicePtr dataPtr key dq ch bs (b0 :: rest) bs1 res
              paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hgt_rem hlen_cap hdv hpa_in hsa_in herr_none herr_pa herr_sa
              hpl hcode hrt (chainSavedRegs_upd rVal hs_sw) rfl rfl rfl
              hx21_eq (by dsimp only [rVal]; exact hx21)
              hx22_eq (by dsimp only [rVal]; exact hx22) rfl rfl rfl
              (fun rNext ch' bs2 tag wt paN saN hdk hm_ok =>
                hk_step rNext ch' bs1 bs2 tag wt paN saN hdk hm_ok))
        | none =>
          dsimp only; sym_open_inv as ⟨hx0_1, _⟩
          have hdk_n := decodeKey_none_of_varint_none hdv
          simp only [decodeSubmessageLoop, genLoopCost,
            hnle, ↓reduceIte, hdk_n, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
          have hsum := E.err_sum_eq
          rw [hx0_1]; sym_steps to 0x0f0; sym_bind_regs rErr
          refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
          have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
          refine reaches_chain_err_no_alloc E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
            (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb herr_none
            (by omega) (by omega) (by sep_frame; exact Entails.rfl)
            fun mErr paE saE paFloorE saFloorE hBlk hSub _ _ hpaE hsaE => ?_
          sep_rw [prostDecodeErrLe_of_err0 E.Block 2 rb_ret.x1]
          refine Reaches.mono_pre ?_
            (chain_err_ret_at_0f0 (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr
              rb_ret.x1 dq ch bs res paE saE paFloorE saFloorE rb
              hsp (by rw [hSub]; exact hsp256) herr_none hpaE hsaE hcode
              (chainSavedRegs_upd rErr hs_sw) rfl)
          dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame
      · sep_rw [Entails.of_eq hlast_bs.symm]
        have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by
          clear *- hlast31; simp at hlast31 ⊢; bv_omega
        sym_bind_regs rS
        refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
          (hslice_path rS (chainSavedRegs_upd rS hs)
            (by dsimp only [rS]; simp only [List.length_cons])
            (by dsimp only [rS]; simp only [List.length_cons])
            rfl rfl hx21_eq hx22_eq rfl rfl rfl rfl (Or.inr hb7))
  · sep_rw [Entails.of_eq hcons_bs.symm]
    have htbnz63' : (b0.signExtend 64).getLsbD 63 = false := by
      rw [signExtend64_lsb63_eq]; simpa using htbnz63
    have hdv := decodeVarint_fast1 (rest := rest) htbnz63'
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ :=
      fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
    sym_steps to 0x18c; sym_bind_regs rVal
    refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
      (outer_key_validate_at_18c (r := rVal) E mode depth targetRem fuel
        chainPtr bufPtrPtr slicePtr dataPtr (b0.signExtend 64) dq ch bs (b0 :: rest) rest res
        paCur saCur physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd
        hr_le hr_drop hgt_rem hlen_cap hdv hpa_in hsa_in herr_none herr_pa herr_sa
        hpl hcode hrt (chainSavedRegs_upd rVal hs) rfl rfl rfl
        hx21_eq (by dsimp only [rVal]; exact hx21)
        hx22_eq (by dsimp only [rVal]; exact hx22) rfl rfl rfl
        (fun rNext ch' bs2 tag wt paN saN hdk hm_ok =>
          hk_step rNext ch' rest bs2 tag wt paN saN hdk hm_ok))

end LibsignalBinary.Proofs.Protocol.SessionMerge3j
