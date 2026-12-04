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
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2b
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge3g
import LibsignalBinary.Proofs.Protocol.SessionMerge3i
import LibsignalBinary.Proofs.Protocol.SessionMerge3j
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Unified `P031` (`Chain::merge`) Outer Loop, Entry & `AbiCallOk` (`Protocol.SessionMerge3`)

Completes `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`), proving
unified `chain_merge_unified_ok` over `ProtoMergeEnv` and `ChainCapMode`, and instantiating
legacy `chain_merge_plus128_ok` and `chain_merge_atom_ok` via `ProtoMergeEnv.ofMallocng`, for
[LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk StackBelow MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches pure_sepConj_intro_left
  pure_sepConj_elim_left sepExists_intro sepExists_mono sepExists_sepConj_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP decodeSubmessageLoop
  mergeLengthDelimited mergeChainField mergeChain chainMergePhys chainMergeSlots decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn mergeChainField_some_drop
  decodeVarint_fast1 prostDecodeErrLe_of_err0 prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps chainMergeAtom
  chainMergeSubStack chainMergeSpec reaches_materialize_any uninit_split ofNat64_eq_zero_iff
  ChainSavedRegs ChainSavedArea chain_sub256_bound)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (chain_sp0_aligned chainSavedRegs_upd
  chainSavedRegs_of_call chain_err_ret_at_0f0 chain_err_from_at_0e8 chain_err_word_at_0e4)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq reaches_forget_cursor
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  ule64_ofNat_iff uninit160_8_24_128 uninit160_8_8_1_1_38_104 ptsTo_join_wt_tail38
  sub_bv_of_ge len_ge11_of_hbhi10 pack_cursor_u64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3g (forget_sret24_at_8)
open LibsignalBinary.Proofs.Protocol.SessionMerge3i (chain_ok_ret_at_0f0)
open LibsignalBinary.Proofs.Protocol.SessionMerge3j (outer_key_varint_at_130)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost ChainCapMode ProtoChainModeOwn protoChainModeOwn_to_own
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  ProtoMergeEnv ChainMergeUnifiedPost reaches_chain_err72_from_heap reaches_chain_err_no_alloc
  ofMallocng_chainMergeP_eq ofMallocng_chainMergeS_eq uChainMergeSpec
)

attribute [local irreducible] chainMergeSubStack

private theorem mov_w_trunc32 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 v)))).truncate 32 = v.truncate 32 := by ext i; simp
attribute [local simp] mov_w_trunc32
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30

theorem stackBelow_peek (sp : BitVec 64) (n : Nat) :
    StackBelow sp n ⊢ ⌜n ≤ sp.toNat⌝ ∗ StackBelow sp n := by
  have h := Carbon.stackBelow_split_bottom (sp := sp) (cap := n) (need := n) (Nat.le_refl n)
  rw [Nat.sub_self, Carbon.ptsToUninit_zero] at h
  conv_lhs => rw [h]
  sep_frame

private theorem sub_w32_ofNat {v : BitVec 64} {d k : Nat}
    (hv : v.truncate 32 = BitVec.ofNat 32 d) (hle : k ≤ d) (hd32 : d < 2 ^ 32) :
    (BitVec.zeroExtend 64 (v.truncate 32 - BitVec.ofNat 32 k)).truncate 32 = BitVec.ofNat 32 (d - k) := by
  rw [show ∀ x : BitVec 32, (BitVec.zeroExtend 64 x).truncate 32 = x from fun x => by ext i; simp, hv]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hd32]; exact hle),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem and_ff_eq_two_iff {x0 : BitVec 64} {wt : WireType}
    (hx0 : x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    ((x0.truncate 32 &&& 0xff#32) != 2#32) = !(wt == .lengthDelimited) := by
  have h32 : x0.truncate 32 &&& 0xff#32 = BitVec.zeroExtend 32 (x0.truncate 8) := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_setWidth]
    by_cases h8 : i < 8
    · have hff : (0xff#32)[i] = true := by revert i; decide
      simp [h8, hff]
    · have hff : (0xff#32)[i] = false := by revert i hi h8; decide
      simp [h8, hff]
  rw [h32, hx0]; cases wt <;> decide

private theorem outer_err_word_u_at_0e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth k : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hk11 : k < 11)
    (hpa : physOut + E.err72P ≤ paCur) (hsa : slotsOut + E.err72S ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hs : ChainSavedRegs rb r) (hx8 : r.x8 = speTagBaseWord + BitVec.ofNat 64 k) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x0e4#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full ch ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
  refine reaches_chain_err72_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
    paCur saCur physOut slotsOut rb hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
  exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame)
    (chain_err_word_at_0e4 (r := r) mErr depth k chainPtr bufPtrPtr slicePtr dataPtr
      (speTagBaseWord + BitVec.ofNat 64 k) dq ch bs res paE saE paFloorE saFloorE rb
      hsp (by rw [hSub]; exact hsp256) hd2 hres hk11 rfl (by omega) (by omega) (by omega) (by omega) hpl hcode hext hs hx8)

private theorem outer_err_ret_u_at_0f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hres : res = none) (hpa : physOut ≤ errPIn) (hsa : slotsOut ≤ errSIn)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hs : ChainSavedRegs rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x0f0#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full ch ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
  refine reaches_chain_err_no_alloc E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb hres hpa hsa (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hSub _ _ hpaE hsaE => ?_
  exact Reaches.mono_pre
    (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [prostDecodeErrLe_of_err0 E.Block 2 errPtr]; sep_rw [hch_own]; sep_frame)
    (chain_err_ret_at_0f0 (r := r) mErr depth chainPtr bufPtrPtr slicePtr dataPtr errPtr dq ch bs res
      paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hres hpaE hsaE hcode hs hx0)

/-! ## 1. Outer Loop (`+0x120`) & Top-Level `chain_merge_unified_ok` (`+0x000..+0x11c`) -/

set_option maxHeartbeats 400000 in
private theorem chain_outer_loop_at_120 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
    (physOut slotsOut : Nat) (rb rInit : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hrem_le : targetRem ≤ bs.length) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    ∀ (fuel : Nat) {r : MachineRegs} (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - targetRem < fuel → cur.length ≤ bs.length → cur = bs.drop (bs.length - cur.length) →
      ch.messageKeys.length + cur.length ≤ E.lenCap →
      genLoopCost (mergeChainField depth) (E.chainFieldP mode depth) E.errP targetRem fuel ch cur ≤ paCur →
      genLoopCost (mergeChainField depth) (E.chainFieldS mode depth) E.errS targetRem fuel ch cur ≤ saCur →
      res = decodeSubmessageLoop (mergeChainField depth) targetRem fuel ch cur →
      physOut ≤ paCur - genLoopCost (mergeChainField depth) (E.chainFieldP mode depth) E.errP targetRem fuel ch cur →
      slotsOut ≤ saCur - genLoopCost (mergeChainField depth) (E.chainFieldS mode depth) E.errS targetRem fuel ch cur →
      ChainSavedRegs rb r → r.x19 = bufPtrPtr → r.x20 = chainPtr →
      r.x21 = rInit.x21 → r.x21.truncate 32 = BitVec.ofNat 32 (depth - 1) →
      r.x22 = rInit.x22 → r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2) →
      r.x24 = BitVec.ofNat 64 targetRem → r.x25 = rb.sp - 256#64 + 8#64 → r.x26 = 1#64 →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x120#64)
        (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
          ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, r, ch, cur, paCur, saCur, hfuel, hcur_le, hdrop, hmk_cap, hpa_in, hsa_in,
      hres_eq, hpa_out, hsa_out, hs, hx19, hx20, hx21_eq, hx21, hx22_eq, hx22, hx24, hx25, hx26 => by
    have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
    have hbs_lt64 := proto_cap_lt64 hbs_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
    have hrem_lt64 : targetRem < 2 ^ 64 := Nat.lt_of_le_of_lt hrem_le hbs_lt64
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x24 := BitVec.ofNat 64 targetRem,
        x25 := rb.sp - 256#64 + 8#64, x26 := 1#64, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx24 hx25 hx26; subst hsp_r hx29_r hx19 hx20 hx24 hx25 hx26; rfl
    rw [hr_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hls
    · have hle_rem : cur.length ≤ targetRem := (ule64_ofNat_iff hcur_lt64 hrem_lt64).mp (by simpa using hls)
      sym_branch hne_rem
      · have hne : cur.length ≠ targetRem := by intro heq; subst heq; simp at hne_rem
        simp only [decodeSubmessageLoop, genLoopCost, hle_rem, hne, ↓reduceIte] at hpa_in hsa_in hres_eq hpa_out hsa_out
        have hsum := E.err_sum_eq; sym_steps to 0x0e4; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (outer_err_word_u_at_0e4 E mode depth 8 chainPtr bufPtrPtr slicePtr dataPtr dq ch bs res
            paCur saCur physOut slotsOut rb hsp hsp256 hd2 hres_eq (by decide) (by omega) (by omega)
            hpl hcode (chainSavedRegs_upd rErr hs) rfl)
      · have heq_rem : cur.length = targetRem := by
          simp only [bne_eq_false_iff_eq] at hne_rem
          have ht := congrArg BitVec.toNat hne_rem
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hrem_lt64] at ht
        simp only [decodeSubmessageLoop, genLoopCost, heq_rem, le_refl, ↓reduceIte, Nat.sub_zero] at hres_eq hpa_out hsa_out
        sym_steps to 0x0f0; sym_bind_regs rDone
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [pack_cursor_u64 hbp8 hsl16 hcur_bd]; sep_frame)
          (chain_ok_ret_at_0f0 (r := rDone) E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq
            ch bs cur res paCur saCur physOut slotsOut rb hsp hsp256 hres_eq hpa_out hsa_out hcode (chainSavedRegs_upd rDone hs) rfl)
    · have hgt_rem : targetRem < cur.length := by
        have hnot : ¬ (BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem) := by simpa using hls
        rw [ule64_ofNat_iff hcur_lt64 hrem_lt64] at hnot; omega
      sym_bind_regs rKey
      refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
        (outer_key_varint_at_130 (r := rKey) E mode depth targetRem fuel
          chainPtr bufPtrPtr slicePtr dataPtr dq ch bs cur res paCur saCur physOut slotsOut
          rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd hbp8 hsl16 hcur_le hdrop hgt_rem (by omega)
          hpa_in hsa_in (fun hn => hres_eq.trans hn) (fun _ => hpa_out) (fun _ => hsa_out)
          hpl hcode hrt (chainSavedRegs_upd rKey hs) rfl rfl rfl
          hx21_eq (by dsimp only [rKey]; exact hx21) hx22_eq (by dsimp only [rKey]; exact hx22) rfl rfl rfl rfl ?_)
      intro rNext ch' bs1 bs2 tag wt paN saN hdk hm_ok hbs2_le hbs2_drop hsN h19N h20N h21N h22N h24N h25N h26N hpaN hsaN
      have hnle : ¬ cur.length ≤ targetRem := by omega
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk, hm_ok] at hpa_in hsa_in hres_eq hpa_out hsa_out
      obtain ⟨k1, hk1, _, hbs1_eq, _, _⟩ := decodeKey_some_drop hdk
      obtain ⟨⟨_, _, hbs2_eq⟩, hmk_step⟩ := mergeChainField_some_drop hm_ok
      have hbs1_lt : bs1.length < cur.length := by rw [hbs1_eq, List.length_drop]; omega
      have hbs2_lt : bs2.length < cur.length := by rw [hbs2_eq, List.length_drop]; omega
      exact chain_outer_loop_at_120 E mode depth targetRem chainPtr bufPtrPtr slicePtr dataPtr dq
        bs res physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd hrem_le
        hpl hcode hrt fuel ch' bs2 paN saN (by omega) hbs2_le hbs2_drop (by omega) (by omega) (by omega)
        hres_eq (by omega) (by omega) hsN h19N h20N h21N (by rw [h21N, ← hx21_eq, hx21])
        h22N (by rw [h22N, ← hx22_eq, hx22]) h24N h25N h26N

/-- Strengthened `Chain::merge` `AbiSpec` retaining the unused outer `mallocPhysCost 128` /
`mallocSlotsCost 128` slack so `P029` `tag = 6` (`sender_chain`) can push `"SessionStructure"`
within `ssMergeFieldPhys = chainMergePhys`. -/
@[expose] def chainMergePlus128Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 256 + chainMergeSubStack depth m
  pre := (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail).pre
  post := fun _ rb' =>
    match mergeChain depth wt ch bs with
    | some (ch', bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧
          (physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
          (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full ch' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa
    | none =>
      ∃ₛ chErr : ProtoChainData, ∃ₛ pa sa : Nat,
        ⌜(physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
          (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full chErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 2 rb'.x0 ∗
        m.Heap pa sa

@[simp] theorem chainMergePlus128Spec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeChain depth wt ch bs <;> rfl⟩

@[simp] theorem chainMergePlus128Spec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeChain depth wt ch bs <;> rfl⟩

set_option maxHeartbeats 400000 in
private theorem chain_merge_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8))
    (physAvail slotsAvail physOut slotsOut : Nat) (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hpa_out : physOut ≤ (physAvail - E.chainMergeP mode depth wt ch bs) + E.errPushP)
    (hsa_out : slotsOut ≤ (slotsAvail - E.chainMergeS mode depth wt ch bs) + E.errPushS)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + E.chainSubStack depth) ∗
        (uChainMergeSpec E mode wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail).pre rb)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeChain depth wt ch bs) physOut slotsOut rb) := by
  dsimp only [uChainMergeSpec]
  sym_open_inv as ⟨hx0_wt, hx1_ch, hx2_bp, hx3_d, hd2, hd32, hbs_cap, hmk_cap, hpa_in, hsa_in⟩
  let res := mergeChain depth wt ch bs
  change Reaches onExit (pl.atomAddr chainMergeAtom.id) _
    (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
  have hres_eq : res = mergeChain depth wt ch bs := rfl
  unfold mergeChain at hres_eq
  unfold ProtoMergeEnv.chainMergeP at hpa_in hpa_out; unfold ProtoMergeEnv.chainMergeS at hsa_in hsa_out
  have hsum := E.err_sum_eq; have hbs_cap' : bs.length ≤ PROTO_LEN_CAP := Nat.le_trans hbs_cap E.lenCap_le
  sep_rw [stackBelow_peek rb.sp (256 + E.chainSubStack depth)]
  refine Reaches.pure_left fun hsp256 => ?_
  sym_stack_alloc 256; rw [show 256 + E.chainSubStack depth - 256 = E.chainSubStack depth by omega]
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_sl := hst_bnds.1; have hst_slow := hst_bnds.2.1
  have hv098 := hpl.no_veneers chainMergeAtom.id 0x098; have hv9d0 := hpl.no_veneers chainMergeAtom.id 0x9d0
  have hbs_lt64 := proto_cap_lt64 hbs_cap'
  have hu256 : ptsToUninit (rb.sp - 256#64) 256 =
      (ptsToUninit (rb.sp - 256#64) 160 ∗
       ptsToUninit (rb.sp - 256#64 + 160#64) 16 ∗ ptsToUninit (rb.sp - 256#64 + 176#64) 16 ∗
       ptsToUninit (rb.sp - 256#64 + 192#64) 16 ∗ ptsToUninit (rb.sp - 256#64 + 208#64) 16 ∗
       ptsToUninit (rb.sp - 256#64 + 224#64) 16 ∗ ptsToUninit (rb.sp - 256#64 + 240#64) 16) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 256 = ptsToUninit ((rb.sp - 256#64) + 0#64) (256 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split _ 0 160 256 (by omega) (by omega), uninit_split _ 160 16 256 (by omega) (by omega),
        uninit_split _ 176 16 256 (by omega) (by omega), uninit_split _ 192 16 256 (by omega) (by omega),
        uninit_split _ 208 16 256 (by omega) (by omega), uninit_split _ 224 16 256 (by omega) (by omega), BitVec.add_zero]
  rw [hu256]; sym_steps; sym_branch hne_ld
  · have hwt_ne : (wt == .lengthDelimited) = false := by
      have h := and_ff_eq_two_iff hx0_wt
      have hne' : ((rb.x0.truncate 32 &&& 0xff#32) != 2#32) = true := by simpa using hne_ld
      rw [hne'] at h; revert h; cases (wt == .lengthDelimited) <;> decide
    simp only [mergeLengthDelimited, genDelimitedCost, hwt_ne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpa_in hsa_in hres_eq hpa_out hsa_out
    rw [uninit160_8_8_1_1_38_104 (rb.sp - 256#64) (by omega)]; sym_steps to 0x0e8; sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_materialize_any (rb.sp - 256#64 + 18#64) 38 (by sep_frame; exact Entails.rfl) fun tail38 htail38 => ?_
    let kw := 9223372036854775814#64
    let b_wt := rb.x0.truncate 8; let b2 := BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64))
    let tail40 := [b_wt, b2] ++ tail38
    have hcomb := ptsTo_join_wt_tail38 (rb.sp - 256#64 + 8#64) kw b_wt b2 tail38 htail38
    simp only [show (rb.sp - 256#64 + 8#64) + 8#64 = rb.sp - 256#64 + 16#64 by bv_omega,
      show (rb.sp - 256#64 + 8#64) + 9#64 = rb.sp - 256#64 + 17#64 by bv_omega,
      show (rb.sp - 256#64 + 8#64) + 10#64 = rb.sp - 256#64 + 18#64 by bv_omega] at hcomb
    have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
    refine reaches_chain_err72_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
      physAvail slotsAvail physOut slotsOut rb hres_eq (by omega) (by omega) (by sep_frame; exact Entails.rfl)
      fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
    exact Reaches.mono_pre (by dsimp only [ChainSavedArea, kw, b_wt, b2]; rw [hSub, hBlk]; sep_rw [Entails.of_eq hcomb]; sep_rw [hch_own]; sep_frame)
      (chain_err_from_at_0e8 (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq
        (leBytes64 kw ++ tail40) ch bs res paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hd2 hres_eq
        (prostKindNonOwning_of_word tail40 (by simp [tail40, htail38]) (k := 6) (by decide) rfl)
        (by omega) (by omega) (by omega) (by omega) hpl hcode hext ⟨rfl, rfl, {}⟩)
  · have hwt_eq : wt = .lengthDelimited := by
      have h := and_ff_eq_two_iff hx0_wt
      have hne' : ((rb.x0.truncate 32 &&& 0xff#32) != 2#32) = false := by simpa using hne_ld
      rw [hne'] at h; revert h; cases wt <;> decide
    subst hwt_eq
    simp only [mergeLengthDelimited, genDelimitedCost, beq_self_eq_true, ↓reduceIte] at hpa_in hsa_in hres_eq hpa_out hsa_out
    sym_open_inv [ProstBufCursorOwn, SliceRefOwn] as ⟨hbp8, hsl16, hbnd⟩
    sym_bind_regs r1; have hs1 : ChainSavedRegs rb r1 := ⟨rfl, rfl, {}⟩
    have hafter_sublen : ∀ (r2 : MachineRegs) (subLen : BitVec 64) (bs1 : List (BitVec 8)),
        decodeVarint bs = some (subLen, bs1) → bs1.length ≤ bs.length → bs1 = bs.drop (bs.length - bs1.length) →
        ChainSavedRegs rb r2 → r2.x0 = subLen → r2.x3.truncate 32 = BitVec.ofNat 32 depth →
        r2.x19 = bufPtrPtr → r2.x20 = chainPtr →
        Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x0d0#64)
          (ctx ∗ regsOwn r2 ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
            ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
            ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
            ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail)
          (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
      intro r2 subLen bs1 hdv hbs1_le hbs1_drop hs2 hx0_2 hx3_2 h19_2 h20_2
      simp only [hdv] at hpa_in hsa_in hres_eq hpa_out hsa_out
      have hbs1_lt64 : bs1.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbs1_le hbs_lt64
      sym_open_inv [ProstBufCursorOwn, SliceRefOwn] as ⟨hbp8', hsl16', hbs1_bd⟩
      have hsp2 := hs2.1; have hx29_2 := hs2.2.1
      have hr2_eq : r2 = { r2 with
          x0 := subLen, x19 := bufPtrPtr, x20 := chainPtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
        cases r2; dsimp at hsp2 hx29_2 hx0_2 h19_2 h20_2; subst hsp2 hx29_2 hx0_2 h19_2 h20_2; rfl
      rw [hr2_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hge_sub
      · have hge_nat : ¬ bs1.length < subLen.toNat := fun hlt_n =>
          (BitVec.not_lt.mpr (by simpa using hge_sub))
            (by rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64]; exact hlt_n)
        simp only [hge_nat, ↓reduceIte] at hpa_in hsa_in hres_eq hpa_out hsa_out
        have hsub_bv := sub_bv_of_ge hbs1_lt64 hge_nat
        sym_steps to 0x120; sym_bind_regs rLoop
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [pack_cursor_u64 hbp8' hsl16' hbs1_bd]; sep_frame)
          (chain_outer_loop_at_120 E mode depth (bs1.length - subLen.toNat)
            chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb rLoop
            hsp hsp256 hd2 hd32 hbs_cap' hbnd (by omega) hpl hcode hrt
            (bs1.length + 1) (r := rLoop) ch bs1 physAvail slotsAvail
            (by omega) hbs1_le hbs1_drop (by omega) (by omega) (by omega)
            (by simpa [Nat.add_assoc] using hres_eq) (by omega) (by omega)
            (chainSavedRegs_upd rLoop hs2) rfl rfl rfl (by dsimp only [rLoop]; exact sub_w32_ofNat hx3_2 (by simp; omega) hd32)
            rfl (by dsimp only [rLoop]; exact sub_w32_ofNat hx3_2 (by simp; omega) hd32) (by dsimp only [rLoop]; exact hsub_bv) rfl rfl)
      · have hlt_nat : bs1.length < subLen.toNat := by
          have hlt_bv : BitVec.ofNat 64 bs1.length < subLen := BitVec.not_le.mp (by simpa using hge_sub)
          rwa [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64] at hlt_bv
        simp only [hlt_nat, ↓reduceIte, Nat.add_zero] at hpa_in hsa_in hres_eq hpa_out hsa_out
        sym_steps to 0x0e4; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (outer_err_word_u_at_0e4 E mode depth 7 chainPtr bufPtrPtr slicePtr dataPtr dq ch bs res
            physAvail slotsAvail physOut slotsOut rb hsp hsp256 hd2 hres_eq (by decide) (by omega) (by omega)
            hpl hcode (chainSavedRegs_upd rErr hs2) rfl)
    dsimp only [r1]; subst hx1_ch hx2_bp; sym_steps; sym_branch hcbz_bs
    · have hnil := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hbs_lt64).mp hcbz_bs); subst hnil
      simp only [decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux, Nat.add_zero] at hpa_in hsa_in hres_eq hpa_out hsa_out
      sym_steps to 0x0e4; sym_bind_regs rErr
      refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
        (outer_err_word_u_at_0e4 E mode depth 1 rb.x1 rb.x2 slicePtr dataPtr dq ch [] res
          physAvail slotsAvail physOut slotsOut rb hsp hsp256 hd2 hres_eq (by decide) (by omega) (by omega)
          hpl hcode (chainSavedRegs_upd rErr hs1) rfl)
    · rcases bs with _ | ⟨b0, rest⟩; · simp at hcbz_bs
      have hpa_72 : E.err72P ≤ physAvail := by omega
      have hsa_72 : E.err72S ≤ slotsAvail := by omega
      have hcur_le : (b0 :: rest).length ≤ (b0 :: rest).length := Nat.le_refl _
      have hdrop : b0 :: rest = (b0 :: rest).drop ((b0 :: rest).length - (b0 :: rest).length) := by simp
      have hcons_bs := ptsTo_sub_cons_u8 (dq := dq) hbs_cap' hbnd hcur_le hdrop
      dsimp only at hcons_bs; simp only [List.length_cons, Nat.sub_self, BitVec.add_zero] at hcons_bs
      rw [hcons_bs]; sym_steps; sym_branch htbnz63
      · sep_rw [Entails.of_eq hcons_bs.symm]; have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
        have hslice_sub : ∀ (rS : MachineRegs), ChainSavedRegs rb rS →
            rS.x1 = dataPtr → rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
            rS.x19 = rb.x2 → rS.x20 = rb.x1 → rS.x21 = slicePtr →
            rS.x22.truncate 32 = BitVec.ofNat 32 depth →
            (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
            Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x094#64)
              (ctx ∗ regsOwn rS ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
                ProtoChainModeOwn mode E.Block rb.x1 .full ch ∗ ptsToU64 rb.x2 .full slicePtr ∗
                ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
                ptsTo dataPtr dq (b0 :: rest) ∗ E.Heap physAvail slotsAvail)
              (ChainMergeUnifiedPost E mode depth rb.x1 rb.x2 slicePtr dataPtr dq (b0 :: rest) res physOut slotsOut rb) := by
          intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hcond
          have hspS := hsS.1; have hx29S := hsS.2.1
          have hx1S' : rS.x1 = dataPtr + BitVec.ofNat 64 ((b0 :: rest).length - (b0 :: rest).length) := by simp [hx1S]
          have hrS_eq : rS = { rS with
              x1 := dataPtr + BitVec.ofNat 64 ((b0 :: rest).length - (b0 :: rest).length),
              x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := rb.x2, x20 := rb.x1, x21 := slicePtr,
              x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
            cases rS; dsimp at hspS hx29S hx1S' hx2S hx19S hx20S hx21S; subst hspS hx29S hx1S' hx2S hx19S hx20S hx21S; rfl
          rw [hrS_eq, uninit160_8_24_128 (rb.sp - 256#64) (by omega)]; dsimp only [ChainSavedArea]; sym_steps
          have hsret24 : (rb.sp - 256#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
          have hex : ∃ (hne' : b0 :: rest ≠ []), 10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
            ⟨hne, hcond.imp (fun h => by simp at h; omega) id⟩
          sym_call (E.sub_decode_varint_slice_ok (rb.sp - 256#64 + 8#64) dataPtr dq (b0 :: rest) (b0 :: rest) physAvail slotsAvail)
          have hs_sl := chainSavedRegs_of_call hsS ‹_›
          cases hdv : decodeVarint (b0 :: rest) with
          | some p =>
            rcases p with ⟨subLen, bs1⟩; dsimp only
            obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap' hbp8 hsl16 hbnd hcur_le hdrop hdv
            simp only [List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
            sym_steps; sym_branch hblo
            · exact absurd (by simpa using hblo) hnlt
            · sym_steps to 0x0d0; sym_bind_regs r2
              have h24 : ptsToU64 (rb.sp - 256#64 + 24#64) .full (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
                  ptsTo (rb.sp - 256#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
              refine forget_sret24_at_8 (rb.sp - 256#64) 0#64 subLen (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
                hsp0_bd (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
              exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
                (hafter_sublen r2 subLen bs1 hdv hbs1_le hbs1_drop (chainSavedRegs_upd r2 hs_sl) rfl
                  (by dsimp only [r2]; rw [mov_w_trunc32]; exact hx22S) rfl rfl)
          | none =>
            dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
            simp only [hdv, Nat.add_zero] at hpa_in hsa_in hres_eq hpa_out hsa_out
            sym_steps to 0x0f0; sym_bind_regs rErr
            refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
            refine forget_sret24_at_8 (rb.sp - 256#64) 1#64 boxPtr pad8 hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
              (outer_err_ret_u_at_0f0 E mode depth rb.x1 rb.x2 slicePtr dataPtr boxPtr dq ch (b0 :: rest) res
                (physAvail - E.err72P) (slotsAvail - E.err72S) physOut slotsOut rb hsp hsp256 hres_eq
                (by omega) (by omega) hcode (chainSavedRegs_upd rErr hs_sl) rfl)
        sym_steps; sym_branch hbhi10
        · have h11 := len_ge11_of_hbhi10 hbs_lt64 (by simpa using hbhi10)
          sym_bind_regs rS
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
            (hslice_sub rS (chainSavedRegs_upd rS hs1) rfl (by dsimp only [rS]; simp only [List.length_cons])
              rfl rfl rfl (by dsimp only [rS]; rw [mov_w_trunc32]; exact hx3_d) (Or.inl h11))
        · have hlast_bs := ptsTo_sub_last_u8 (dq := dq) hne hbs_cap' hbnd hcur_le hdrop
          dsimp only at hlast_bs; simp only [List.length_cons, Nat.sub_self, Nat.zero_add] at hlast_bs
          rw [hlast_bs]; sym_steps; sym_branch hlast31
          · sep_rw [Entails.of_eq hlast_bs.symm]; sym_steps
            have hcur_pack := pack_cursor_u64 (bufPtrPtr := rb.x2) (slicePtr := slicePtr) (dPtr := dataPtr) (cur := b0 :: rest) hbp8 hsl16 hbnd
            simp only [List.length_cons] at hcur_pack
            sep_rw [show (ptsToU64 rb.x2 .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1))) ⊢
                ProstBufCursorOwn rb.x2 slicePtr (dataPtr + BitVec.ofNat 64 (rest.length - rest.length)) (b0 :: rest) by
              simp only [Nat.sub_self, BitVec.add_zero]; exact hcur_pack]
            sym_call (E.sub_decode_varint_slow_ok rb.x2 slicePtr dataPtr dq (b0 :: rest) (b0 :: rest) physAvail slotsAvail)
            have hs_sw := chainSavedRegs_of_call hs1 ‹_›
            cases hdv : decodeVarint (b0 :: rest) with
            | some p =>
              rcases p with ⟨subLen, bs1⟩; dsimp only; sym_open_inv as ⟨hx0_0, hx1_s, hbs1_le, hbs1_drop⟩
              rw [hx0_0, hx1_s]; sym_steps to 0x0d0; sym_bind_regs r2
              exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
                (hafter_sublen r2 subLen bs1 hdv hbs1_le hbs1_drop (chainSavedRegs_upd r2 hs_sw) rfl
                  (by dsimp only [r2]; ext i; simp [← hx3_d]) rfl rfl)
            | none =>
              dsimp only; sym_open_inv as ⟨hx0_1, _⟩
              simp only [hdv, Nat.add_zero] at hpa_in hsa_in hres_eq hpa_out hsa_out
              rw [hx0_1]; sym_steps to 0x0f0; sym_bind_regs rErr
              refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
              exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
                (outer_err_ret_u_at_0f0 E mode depth rb.x1 rb.x2 slicePtr dataPtr rb_ret.x1 dq ch (b0 :: rest) res
                  (physAvail - E.err72P) (slotsAvail - E.err72S) physOut slotsOut rb hsp hsp256 hres_eq
                  (by omega) (by omega) hcode (chainSavedRegs_upd rErr hs_sw) rfl)
          · sep_rw [Entails.of_eq hlast_bs.symm]
            have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by clear *- hlast31; simp at hlast31 ⊢; bv_omega
            sym_bind_regs rS
            exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
              (hslice_sub rS (chainSavedRegs_upd rS hs1) rfl (by dsimp only [rS]; simp only [List.length_cons])
                rfl rfl rfl (by dsimp only [rS]; rw [mov_w_trunc32]; exact hx3_d) (Or.inr hb7))
      · sep_rw [Entails.of_eq hcons_bs.symm]
        have hdv := decodeVarint_fast1 (rest := rest) (by rw [signExtend64_lsb63_eq]; simpa using htbnz63)
        obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap' hbp8 hsl16 hbnd hcur_le hdrop
        simp only [List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
        sym_steps to 0x0d0; sym_bind_regs r2
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
          (hafter_sublen r2 (b0.signExtend 64) rest hdv hr_le hr_drop (chainSavedRegs_upd r2 hs1) rfl
            (by dsimp only [r2]; exact hx3_d) rfl rfl)

/-- Unified `AbiCallOk` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`)
parameterized by `ProtoMergeEnv` and `ChainCapMode`. -/
theorem chain_merge_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (uChainMergeSpec E mode wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  exact chain_merge_core E mode wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs
    physAvail slotsAvail ((physAvail - E.chainMergeP mode depth wt ch bs) + E.errPushP)
    ((slotsAvail - E.chainMergeS mode depth wt ch bs) + E.errPushS) rb hsp (Nat.le_refl _) (Nat.le_refl _) hpl hcode hrt

theorem chain_merge_plus128_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  let E := ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm
  have hP := ofMallocng_chainMergeP_eq m hext hpl halloc hrt hm .any depth wt ch bs
  have hS := ofMallocng_chainMergeS_eq m hext hpl halloc hrt hm .any depth wt ch bs
  have hStk := E.chainSubStack_eq_of_stacks m depth rfl rfl rfl
  refine AbiCallOk.conseq
    (spec := uChainMergeSpec E .any wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail)
    (by dsimp only [uChainMergeSpec, chainMergePlus128Spec]; omega) (fun rb => ?_) (fun _ rb' => ?_)
    (chain_merge_unified_ok E .any wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail hpl hcode hrt)
  · dsimp only [chainMergePlus128Spec, chainMergeSpec, uChainMergeSpec, E]; rw [hP, hS]; exact Entails.rfl
  · dsimp only [uChainMergeSpec, chainMergePlus128Spec, E]; rw [hP, hS]
    cases mergeChain depth wt ch bs with
    | some p =>
      rcases p with ⟨ch', bs'⟩; dsimp only; refine pure_sepConj_elim_left fun hr0 => ?_
      refine Entails.trans ?_ (sepExists_intro _ ((physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128))
      refine Entails.trans ?_ (sepExists_intro _ ((slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128))
      exact pure_sepConj_intro_left ⟨hr0, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
    | none =>
      dsimp only [ProtoMergeEnv.ofMallocng]; refine sepExists_mono fun chErr => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ((∃ₛ pa sa : Nat, ⌜(physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
            (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗ m.Heap pa sa) ∗
         (ProtoChainOwn m.Block chainPtr .full chErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 rb'.x0))) ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun pa => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun sa => ?_; sep_perm

/-- Top-level `AbiCallOk` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`). -/
theorem chain_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  refine AbiCallOk.conseq
    (spec := chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (chain_merge_plus128_ok m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail hpl hcode halloc hrt hm hext)
  dsimp only [chainMergePlus128Spec, chainMergeSpec]
  cases mergeChain depth wt ch bs with
  | some _ =>
    exact sepExists_mono fun _ => sepExists_mono fun _ =>
      pure_sepConj_elim_left fun ⟨hr0, hp, hs⟩ => pure_sepConj_intro_left ⟨hr0, by omega, by omega⟩ Entails.rfl
  | none =>
    exact sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

end LibsignalBinary.Proofs.Protocol.SessionMerge3
