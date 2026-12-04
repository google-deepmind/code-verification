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
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2b
import LibsignalBinary.Proofs.Protocol.SessionMerge2
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3c
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-! # Unified `P031` (`Chain::merge`) `MessageKey` Loop & Tag 4 Entry (`Protocol.SessionMerge3f`)

Proves unified `chain_mk_loop_at_300` (`+0x300..+0x624` -> `+0x120`) and `chain_tag4_at_1e8` for
[LibsignalBinary](../../../README.md) Phase 2. -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3f

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstKindNonOwning RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptyMessageKey decodeSubmessageLoop mergeLengthDelimited mergeMessageKeyField
  varintErrPhys varintErrSlots decodeKey_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  mergeMessageKeyField_some_drop decodeVarint_fast1 prostKindNonOwning_of_word
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSubStack_bounds
  prostDecodeErrLe_of_inner0 reaches_materialize_any reaches_forget_any uninit_split
  ofNat64_eq_zero_iff ChainSavedRegs ChainSavedArea ChainMergePost chain_sub256_bound
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (
  chain_sp0_aligned chainSavedRegs_upd chainSavedRegs_of_call chain_err_push_at_7ac
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3c (chain_mk_push_at_5b8)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  signExtend64_lsb63_eq reaches_forget_cursor ptsTo_sub_cons_u8 ptsTo_sub_last_u8
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64 ule64_ofNat_iff
  pack_empty_vec_u8 ptsTo_pair64_split forget_sret24_at_112 MkLoopCont mk_loop_key_varint_at_310
  ptsTo_join_wt_tail38 sub_bv_of_ge len_ge11_of_hbhi10 pack_cursor_u64
  chain_err_mk_word_u_at_72c chain_err_mk_drop_u_at_73c
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost ChainCapMode ProtoChainModeOwn protoChainModeOwn_to_own
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  ProtoMergeEnv ChainMergeUnifiedPost reaches_chain_err_from_heap
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_51Atom
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
attribute [local irreducible] chainMergeSubStack

set_option maxHeartbeats 400000 in
private theorem chain_mk_loop_at_300 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
    (physOut slotsOut : Nat) (rb rInit : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hrem_le : targetRem ≤ bs.length) (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    ∀ (fuel : Nat) {r : MachineRegs} (mk : ProtoMessageKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - targetRem < fuel → cur.length ≤ bs.length → cur = bs.drop (bs.length - cur.length) →
      genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP targetRem fuel mk cur +
        E.grow104P mode ch.messageKeys.length ≤ paCur →
      genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS targetRem fuel mk cur +
        E.grow104S mode ch.messageKeys.length ≤ saCur →
      (decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem fuel mk cur = none → res = none) →
      (decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem fuel mk cur = none →
        physOut ≤ paCur - (genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP
          targetRem fuel mk cur + E.grow104P mode ch.messageKeys.length)) →
      (decodeSubmessageLoop (mergeMessageKeyField (depth - 2)) targetRem fuel mk cur = none →
        slotsOut ≤ saCur - (genLoopCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS
          targetRem fuel mk cur + E.grow104S mode ch.messageKeys.length)) →
      ChainSavedRegs rb r → r.x19 = bufPtrPtr → r.x20 = chainPtr →
      r.x21 = rInit.x21 → r.x22 = rInit.x22 → r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2) →
      r.x24 = rInit.x24 → r.x25 = rb.sp - 256#64 + 8#64 → r.x26 = rInit.x26 → r.x28 = BitVec.ofNat 64 targetRem →
      MkLoopCont E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs cur targetRem fuel
        res paCur saCur physOut slotsOut rb rInit →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x300#64)
        (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
          ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, r, mk, cur, paCur, saCur, hfuel, hcur_le, hdrop, hpa_in, hsa_in,
      herr_none, herr_pa, herr_sa, hs, hx19, hx20, hx21, hx22_eq, hx22, hx24, hx25, hx26, hx28, hk => by
    have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
    have hbs_lt64 := proto_cap_lt64 hbs_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
    have hrem_lt64 : targetRem < 2 ^ 64 := Nat.lt_of_le_of_lt hrem_le hbs_lt64
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x25 := rb.sp - 256#64 + 8#64,
        x28 := BitVec.ofNat 64 targetRem, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx25 hx28; subst hsp_r hx29_r hx19 hx20 hx25 hx28; rfl
    rw [hr_eq]; dsimp only [ChainSavedArea]
    sym_steps; sym_branch hls
    · have hle_rem : cur.length ≤ targetRem := (ule64_ofNat_iff hcur_lt64 hrem_lt64).mp (by simpa using hls)
      sym_branch hne_rem
      · have hne : cur.length ≠ targetRem := by intro heq; subst heq; simp at hne_rem
        simp only [decodeSubmessageLoop, genLoopCost, hle_rem, hne, ↓reduceIte, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x72c; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_err_mk_word_u_at_72c E mode depth 8 chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res
            paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
            hpl hcode hrt (chainSavedRegs_upd rErr hs) rfl)
      · have heq_rem : cur.length = targetRem := by
          simp only [bne_eq_false_iff_eq] at hne_rem
          have ht := congrArg BitVec.toNat hne_rem
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hrem_lt64] at ht
        dsimp only [MkLoopCont] at hk
        simp only [decodeSubmessageLoop, genLoopCost, heq_rem, le_refl, ↓reduceIte, Nat.zero_add] at hpa_in hsa_in hk
        sym_bind_regs rPush
        have hcur_pack := pack_cursor_u64 hbp8 hsl16 hcur_bd
        refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_pack]; sep_frame)
          (chain_mk_push_at_5b8 (r := rPush) E mode depth chainPtr mk ch paCur saCur rb
            (ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗ ptsTo dataPtr dq bs)
            (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
            hsp hsp256 hd2 hlen_cap hpa_in hsa_in hpl hcode (chainSavedRegs_upd rPush hs) rfl ?_)
        intro rNext paN saN hsN hx0N h19N h20N h21N h22N h24N h25N h26N hpaN hsaN
        have hrN : rNext = { rNext with x0 := 0#64 } := by cases rNext; dsimp at hx0N; subst hx0N; rfl
        rw [hrN]; dsimp only [ChainSavedArea]; sym_steps to 0x120; sym_bind_regs rDone
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (hk rDone mk cur paN saN rfl hcur_le hdrop (chainSavedRegs_upd rDone hsN hsN.1 hsN.2.1)
            h19N h20N (h21N.trans hx21) (h22N.trans hx22_eq) (h24N.trans hx24) h25N (h26N.trans hx26) hpaN hsaN)
    · have hgt_rem : targetRem < cur.length := by
        have hnot : ¬ (BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem) := by simpa using hls
        rw [ule64_ofNat_iff hcur_lt64 hrem_lt64] at hnot; omega
      sym_bind_regs rKey
      refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
        (mk_loop_key_varint_at_310 (r := rKey) E mode depth targetRem fuel
          chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs cur res paCur saCur physOut slotsOut
          rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd hbp8 hsl16 hcur_le hdrop hgt_rem
          hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode hrt
          (chainSavedRegs_upd rKey hs) rfl rfl rfl hx21 hx22_eq (by dsimp only [rKey]; exact hx22) hx24 rfl hx26 rfl rfl ?_)
      intro rNext mk' bs1 bs2 tag wt paN saN hdk hm_ok hbs2_le hbs2_drop hsN h19N h20N h21N h22N h24N h25N h26N h28N hpaN hsaN
      dsimp only [MkLoopCont] at hk
      have hnle : ¬ cur.length ≤ targetRem := by omega
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk, hm_ok] at hpa_in hsa_in herr_none herr_pa herr_sa hk
      obtain ⟨k1, hk1, _, hbs1_eq, _, _⟩ := decodeKey_some_drop hdk
      obtain ⟨_, _, hbs2_eq⟩ := mergeMessageKeyField_some_drop hm_ok
      have hbs2_lt : bs2.length < cur.length := by rw [hbs2_eq, hbs1_eq, List.length_drop, List.length_drop]; omega
      exact chain_mk_loop_at_300 E mode depth targetRem chainPtr bufPtrPtr slicePtr dataPtr dq
        ch bs res physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd hrem_le hlen_cap
        hpl hcode hrt fuel mk' bs2 paN saN (by omega) hbs2_le hbs2_drop (by omega) (by omega)
        herr_none (fun hn => by have := herr_pa hn; omega) (fun hn => by have := herr_sa hn; omega)
        hsN h19N h20N h21N h22N (by rw [h22N, ← hx22_eq, hx22]) h24N h25N h26N h28N
        (fun rDone mkF curF paF saF hloop hcF_le hcF_drop hsF h19F h20F h21F h22F h24F h25F h26F hpaF hsaF =>
          hk rDone mkF curF paF saF hloop hcF_le hcF_drop hsF h19F h20F h21F h22F h24F h25F h26F (by omega) (by omega))

private theorem init_empty_mk_at_1f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (bufPtrPtr slicePtr : BitVec 64) (rb : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hs : ChainSavedRegs rb r)
    (hx19 : r.x19 = bufPtrPtr) (hx25 : r.x25 = rb.sp - 256#64 + 8#64) (hx26 : r.x26 = 1#64)
    (hk : ∀ r1 : MachineRegs, ChainSavedRegs rb r1 →
      r1.x19 = bufPtrPtr → r1.x20 = r.x20 → r1.x21 = r.x21 → r1.x22 = r.x22 →
      r1.x24 = r.x24 → r1.x25 = rb.sp - 256#64 + 8#64 → r1.x26 = 1#64 → r1.x28 = slicePtr →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x214#64)
        (ctx ∗ regsOwn r1 ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full emptyMessageKey ∗
          ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ Frame) post) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x1f0#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ Frame) post := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  let sp0 := rb.sp - 256#64
  have hu160 : ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 16 ∗ ptsToUninit (sp0 + 24#64) 16 ∗
       ptsToUninit (sp0 + 40#64) 8 ∗ ptsToUninit (sp0 + 48#64) 16 ∗ ptsToUninit (sp0 + 64#64) 8 ∗
       ptsToUninit (sp0 + 72#64) 16 ∗ ptsToUninit (sp0 + 88#64) 16 ∗ ptsToUninit (sp0 + 104#64) 4 ∗
       ptsToUninit (sp0 + 108#64) 4 ∗ ptsToUninit (sp0 + 112#64) 48) := by
    dsimp only [sp0]
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split _ 0 8 160 (by omega) (by omega), uninit_split _ 8 16 160 (by omega) (by omega),
        uninit_split _ 24 16 160 (by omega) (by omega), uninit_split _ 40 8 160 (by omega) (by omega),
        uninit_split _ 48 16 160 (by omega) (by omega), uninit_split _ 64 8 160 (by omega) (by omega),
        uninit_split _ 72 16 160 (by omega) (by omega), uninit_split _ 88 16 160 (by omega) (by omega),
        uninit_split _ 104 4 160 (by omega) (by omega), uninit_split _ 108 4 160 (by omega) (by omega), BitVec.add_zero]
  rw [hu160]; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x19 := bufPtrPtr, x25 := sp0 + 8#64, x26 := 1#64, x29 := sp0 + 160#64, sp := sp0 } := by
    dsimp only [sp0] at *; cases r; dsimp at hsp_r hx29_r hx19 hx25 hx26; subst hsp_r hx29_r hx19 hx25 hx26; rfl
  rw [hr_eq]; dsimp only [ChainSavedArea]; sym_steps to 0x214; sym_bind_regs r1
  refine reaches_materialize_any (sp0 + 108#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  have hb_off : ∀ k : Nat, k ≤ 152 → (sp0 + BitVec.ofNat 64 k).toNat = sp0.toNat + k := fun k hk => by
    dsimp only [sp0]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsp0_bd' : sp0.toNat + 256 ≤ 2 ^ 64 := hsp0_bd
  have hb8 : (sp0 + 8#64).toNat + 104 ≤ 2 ^ 64 := by have := hb_off 8 (by omega); omega
  rw [ptsTo_pair64_split (sp0 + 8#64) 0#64 1#64 (by omega),
      ptsTo_pair64_split (sp0 + 24#64) 0#64 0#64 (by have := hb_off 24 (by omega); omega),
      ptsTo_pair64_split (sp0 + 48#64) 0#64 0#64 (by have := hb_off 48 (by omega); omega),
      ptsTo_pair64_split (sp0 + 72#64) 0#64 0#64 (by have := hb_off 72 (by omega); omega),
      ptsTo_pair64_split (sp0 + 88#64) 1#64 0#64 (by have := hb_off 88 (by omega); omega)]
  simp only [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by bv_omega, show (sp0 + 24#64) + 8#64 = sp0 + 32#64 by bv_omega,
    show (sp0 + 48#64) + 8#64 = sp0 + 56#64 by bv_omega, show (sp0 + 72#64) + 8#64 = sp0 + 80#64 by bv_omega,
    show (sp0 + 88#64) + 8#64 = sp0 + 96#64 by bv_omega]
  have hv1 := pack_empty_vec_u8 E.Block (sp0 + 8#64) (by omega)
  have hv2 := pack_empty_vec_u8 E.Block (sp0 + 32#64) (by have := hb_off 32 (by omega); omega)
  have hv3 := pack_empty_vec_u8 E.Block (sp0 + 56#64) (by have := hb_off 56 (by omega); omega)
  have hv4 := pack_empty_vec_u8 E.Block (sp0 + 80#64) (by have := hb_off 80 (by omega); omega)
  simp only [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by bv_omega, show (sp0 + 8#64) + 16#64 = sp0 + 24#64 by bv_omega] at hv1
  simp only [show (sp0 + 32#64) + 8#64 = sp0 + 40#64 by bv_omega, show (sp0 + 32#64) + 16#64 = sp0 + 48#64 by bv_omega] at hv2
  simp only [show (sp0 + 56#64) + 8#64 = sp0 + 64#64 by bv_omega, show (sp0 + 56#64) + 16#64 = sp0 + 72#64 by bv_omega] at hv3
  simp only [show (sp0 + 80#64) + 8#64 = sp0 + 88#64 by bv_omega, show (sp0 + 80#64) + 16#64 = sp0 + 96#64 by bv_omega] at hv4
  have hpack_mk :
      (RustVecU8Own E.Block (sp0 + 8#64) .full [] ∗ RustVecU8Own E.Block (sp0 + 32#64) .full [] ∗
       RustVecU8Own E.Block (sp0 + 56#64) .full [] ∗ RustVecU8Own E.Block (sp0 + 80#64) .full [] ∗
       ptsTo (sp0 + 104#64) .full (leBytes32 0#32) ∗ ptsTo (sp0 + 108#64) .full pad4) ⊢
      ProtoMessageKeyOwn E.Block (sp0 + 8#64) .full emptyMessageKey := by
    unfold ProtoMessageKeyOwn emptyMessageKey
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    dsimp only [ptsToU32]
    simp only [show (sp0 + 8#64) + 24#64 = sp0 + 32#64 by bv_omega, show (sp0 + 8#64) + 48#64 = sp0 + 56#64 by bv_omega,
      show (sp0 + 8#64) + 72#64 = sp0 + 80#64 by bv_omega, show (sp0 + 8#64) + 96#64 = sp0 + 104#64 by bv_omega,
      show (sp0 + 8#64) + 100#64 = sp0 + 108#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hb8, hpad4⟩ (by sep_frame)
  refine Reaches.mono_pre ?_ (hk r1 (chainSavedRegs_upd r1 hs) rfl rfl rfl rfl rfl rfl rfl rfl)
  dsimp only [ChainSavedArea, ptsToU64]
  sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_rw [hv4]; sep_rw [hpack_mk]; sep_frame

private theorem tag4_wt_err_at_88c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : ChainSavedRegs rb r) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x88c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainOwn m.Block chainPtr .full ch ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hfrom_st := (chainMergeSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.1
  have hv8ac := hpl.no_veneers chainMergeAtom.id 0x8ac
  let sp0 := rb.sp - 256#64
  have hu160 : ptsToUninit sp0 160 =
      (ptsToUninit sp0 112 ∗ ptsToUninit (sp0 + 112#64) 8 ∗ ptsToUninit (sp0 + 120#64) 1 ∗
       ptsToUninit (sp0 + 121#64) 1 ∗ ptsToUninit (sp0 + 122#64) 38) := by
    dsimp only [sp0]
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split _ 0 112 160 (by omega) (by omega), uninit_split _ 112 8 160 (by omega) (by omega),
        uninit_split _ 120 1 160 (by omega) (by omega), uninit_split _ 121 1 160 (by omega) (by omega), BitVec.add_zero]
  rw [hu160]; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with x29 := sp0 + 160#64, sp := sp0 } := by
    dsimp only [sp0] at *; cases r; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [ChainSavedArea]; sym_steps
  simp only [show (sp0 + 160#64) - 48#64 = sp0 + 112#64 by bv_omega]
  refine reaches_materialize_any (sp0 + 122#64) 38 (by sep_frame; exact Entails.rfl) fun tail38 htail38 => ?_
  let kindWord := 0x8000000000000006#64
  let tail40 := [r.x8.truncate 8, 2#8] ++ tail38
  have hcomb := ptsTo_join_wt_tail38 (sp0 + 112#64) kindWord (r.x8.truncate 8) 2#8 tail38 htail38
  simp only [show (sp0 + 112#64) + 8#64 = sp0 + 120#64 by bv_omega,
    show (sp0 + 112#64) + 9#64 = sp0 + 121#64 by bv_omega,
    show (sp0 + 112#64) + 10#64 = sp0 + 122#64 by bv_omega] at hcomb
  sep_rw [Entails.of_eq hcomb]
  have hno : ProstKindNonOwning (leBytes64 kindWord ++ tail40) :=
    prostKindNonOwning_of_word tail40 (by simp [tail40, htail38]) (k := 6) (by decide) rfl
  unfold varintErrPhys at hpa_in hpa; unfold varintErrSlots at hsa_in hsa
  have h112_bd : (rb.sp - 256#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (112#64 : BitVec 64).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hlen48 : 8 + tail40.length = 48 := by simp [tail40, htail38]
  dsimp only [sp0] at *
  sym_call (hext.prost_err_from_ok (rb.sp - 256#64 + 112#64) .full (leBytes64 kindWord ++ tail40) paCur saCur)
  have hs_call := chainSavedRegs_of_call hs ‹_›; let errPtr := rb_ret.x0
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 1 errPtr (leBytes64 kindWord ++ tail40) hno]
  refine reaches_forget_any (rb.sp - 256#64 + 112#64) (leBytes64 kindWord ++ tail40) 48 hno.1
    (by sep_frame; exact Entails.rfl) ?_
  have hu_8_144 : (ptsToUninit (rb.sp - 256#64) 112 ∗ ptsToUninit (rb.sp - 256#64 + 112#64) 48) =
      (ptsToUninit (rb.sp - 256#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 16#64) 144) := by
    have h1 := uninit_split (rb.sp - 256#64) 0 112 160 (by omega) (by omega)
    have h2 := uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega)
    rw [uninit_split (rb.sp - 256#64) 8 8 160 (by omega) (by omega)] at h2
    simp only [BitVec.add_zero] at h1 h2; exact h1.symm.trans h2
  sep_rw [Entails.of_eq hu_8_144]; sym_steps to 0x7ac; sym_bind_regs rPush
  exact Reaches.mono_pre (by dsimp only [ChainSavedArea, ptsToU64]; sep_frame)
    (chain_err_push_at_7ac (r := rPush) m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom.id) 5#64
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_51Atom.id) 12#64
      dq ch bs res (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut rb
      hsp hsp256 hd2 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext (chainSavedRegs_upd rPush hs_call) rfl rfl rfl rfl rfl)

set_option maxHeartbeats 400000 in
/-- `+0x1e8..+0x2fc`: Unified Tag 4 (`message_keys`) entry of `P031`, running `chain_mk_loop_at_300`. -/
theorem chain_tag4_at_1e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat) (wt : WireType)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs cur : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : genDelimitedCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP wt
        emptyMessageKey cur + E.grow104P mode ch.messageKeys.length ≤ paCur)
    (hsa_in : genDelimitedCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS wt
        emptyMessageKey cur + E.grow104S mode ch.messageKeys.length ≤ saCur)
    (herr_none : mergeLengthDelimited (mergeMessageKeyField (depth - 2)) wt emptyMessageKey cur = none → res = none)
    (herr_pa : mergeLengthDelimited (mergeMessageKeyField (depth - 2)) wt emptyMessageKey cur = none →
      physOut ≤ paCur - (genDelimitedCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP wt
        emptyMessageKey cur + E.grow104P mode ch.messageKeys.length))
    (herr_sa : mergeLengthDelimited (mergeMessageKeyField (depth - 2)) wt emptyMessageKey cur = none →
      slotsOut ≤ saCur - (genDelimitedCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS wt
        emptyMessageKey cur + E.grow104S mode ch.messageKeys.length))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat) (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx25 : r.x25 = rb.sp - 256#64 + 8#64) (hx26 : r.x26 = 1#64)
    (hk_ok : ∀ (rNext : MachineRegs) (mk' : ProtoMessageKeyData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
      mergeLengthDelimited (mergeMessageKeyField (depth - 2)) wt emptyMessageKey cur = some (mk', cur') →
      cur'.length ≤ bs.length → cur' = bs.drop (bs.length - cur'.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = r.x21 → rNext.x22 = r.x22 →
      rNext.x24 = r.x24 → rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = 1#64 →
      paCur - (genDelimitedCost (mergeMessageKeyField (depth - 2)) E.mkFieldP E.errP wt
        emptyMessageKey cur + E.grow104P mode ch.messageKeys.length) ≤ paNext →
      saCur - (genDelimitedCost (mergeMessageKeyField (depth - 2)) E.mkFieldS E.errS wt
        emptyMessageKey cur + E.grow104S mode ch.messageKeys.length) ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x120#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 160 ∗
          ProtoChainModeOwn mode E.Block chainPtr .full { ch with messageKeys := ch.messageKeys ++ [mk'] } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x1e8#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_sl := hst_bnds.1; have hst_slow := hst_bnds.2.1
  have hv2c4 := hpl.no_veneers chainMergeAtom.id 0x2c4; have hv644 := hpl.no_veneers chainMergeAtom.id 0x644
  have hbs_lt64 := proto_cap_lt64 hbs_cap; have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x8 := BitVec.ofNat 64 wt.toNat, x19 := bufPtrPtr, x20 := chainPtr,
      x25 := rb.sp - 256#64 + 8#64, x26 := 1#64, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx8 hx19 hx20 hx25 hx26; subst hsp_r hx29_r hx8 hx19 hx20 hx25 hx26; rfl
  rw [hr_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hne_ld
  · have hwt_ne : (wt == .lengthDelimited) = false := by cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    simp only [mergeLengthDelimited, genDelimitedCost, hwt_ne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
    sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
    have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
    refine reaches_chain_err_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
      paCur saCur physOut slotsOut rb herr_none (by omega) (by omega) (by sep_frame; exact Entails.rfl)
      fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
    exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame)
      (tag4_wt_err_at_88c (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs res
        paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hd2 herr_none
        (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
        (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega) hpl hcode hext (chainSavedRegs_upd rErr hs))
  · have hwt_eq : wt = .lengthDelimited := by cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    subst hwt_eq
    simp only [mergeLengthDelimited, genDelimitedCost, beq_self_eq_true, ↓reduceIte] at hpa_in hsa_in herr_none herr_pa herr_sa hk_ok
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩; sym_bind_regs rInitMk
    refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
      (init_empty_mk_at_1f0 (r := rInitMk) E depth bufPtrPtr slicePtr rb
        (ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
         ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
         ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
        hsp hsp256 hcode (chainSavedRegs_upd rInitMk hs) rfl rfl rfl
        (fun r1 hs1 h19_1 h20_1 h21_1 h22_1 h24_1 h25_1 h26_1 h28_1 => ?_))
    have hafter_sublen : ∀ (r2 : MachineRegs) (subLen : BitVec 64) (bs1 : List (BitVec 8)),
        decodeVarint cur = some (subLen, bs1) → bs1.length ≤ bs.length → bs1 = bs.drop (bs.length - bs1.length) →
        ChainSavedRegs rb r2 → r2.x19 = bufPtrPtr → r2.x20 = chainPtr → r2.x21 = r.x21 → r2.x22 = r.x22 →
        r2.x23 = subLen → r2.x24 = r.x24 → r2.x25 = rb.sp - 256#64 + 8#64 → r2.x26 = 1#64 →
        Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x2f0#64)
          (ctx ∗ regsOwn r2 ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
            ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full emptyMessageKey ∗
            ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
            ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
            ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
          (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
      intro r2 subLen bs1 hdv hbs1_le hbs1_drop hs2 h19_2 h20_2 h21_2 h22_2 h23_2 h24_2 h25_2 h26_2
      simp only [hdv] at hpa_in hsa_in herr_none herr_pa herr_sa hk_ok
      have hbs1_lt64 : bs1.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbs1_le hbs_lt64
      sym_open_inv [ProstBufCursorOwn] as ⟨hbp8', hsl16', hbs1_bd⟩
      have hsp2 := hs2.1; have hx29_2 := hs2.2.1
      have hr2_eq : r2 = { r2 with
          x19 := bufPtrPtr, x20 := chainPtr, x23 := subLen,
          x25 := rb.sp - 256#64 + 8#64, x26 := 1#64, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
        cases r2; dsimp at hsp2 hx29_2 h19_2 h20_2 h23_2 h25_2 h26_2; subst hsp2 hx29_2 h19_2 h20_2 h23_2 h25_2 h26_2; rfl
      rw [hr2_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hlt_sub
      · have hlt_nat : bs1.length < subLen.toNat := by
          have hlt_bv : BitVec.ofNat 64 bs1.length < subLen := by simpa using hlt_sub
          rwa [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64] at hlt_bv
        simp only [hlt_nat, ↓reduceIte, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x72c; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_err_mk_word_u_at_72c E mode depth 7 chainPtr bufPtrPtr slicePtr dataPtr dq emptyMessageKey ch bs res
            paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
            hpl hcode hrt (chainSavedRegs_upd rErr hs2) rfl)
      · have hge_nat : ¬ bs1.length < subLen.toNat := fun hlt_n =>
          (by simpa using hlt_sub : ¬ BitVec.ofNat 64 bs1.length < subLen)
            (by rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64]; exact hlt_n)
        simp only [hge_nat, ↓reduceIte] at hpa_in hsa_in herr_none herr_pa herr_sa hk_ok
        have hsub_bv := sub_bv_of_ge hbs1_lt64 hge_nat
        sym_bind_regs rLoop
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [pack_cursor_u64 hbp8' hsl16' hbs1_bd]; sep_frame)
          (chain_mk_loop_at_300 E mode depth (bs1.length - subLen.toNat)
            chainPtr bufPtrPtr slicePtr dataPtr dq ch bs res physOut slotsOut rb r
            hsp hsp256 hd2 hd32 hbs_cap hbnd (by omega) hlen_cap hpl hcode hrt
            (bs1.length + 1) (r := rLoop) emptyMessageKey bs1 paCur saCur
            (by omega) hbs1_le hbs1_drop (by omega) (by omega)
            herr_none (fun hn => by have := herr_pa hn; omega) (fun hn => by have := herr_sa hn; omega)
            (chainSavedRegs_upd rLoop hs2) rfl rfl h21_2 h22_2 (by dsimp only [rLoop]; rw [h22_2]; exact hx22)
            h24_2 rfl hx26.symm (by dsimp only [rLoop]; exact hsub_bv)
            (fun rDone mkF curF paF saF hloop hcF_le hcF_drop hsF h19F h20F h21F h22F h24F h25F h26F hpaF hsaF =>
              hk_ok rDone mkF curF paF saF hloop hcF_le hcF_drop hsF h19F h20F h21F h22F h24F h25F (h26F.trans hx26) (by omega) (by omega)))
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with
        x19 := bufPtrPtr, x20 := chainPtr, x25 := rb.sp - 256#64 + 8#64, x26 := 1#64,
        x28 := slicePtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
      dsimp only [rInitMk] at h20_1; cases r1; dsimp at hsp1 hx29_1 h19_1 h20_1 h25_1 h26_1 h28_1
      subst hsp1 hx29_1 h19_1 h20_1 h25_1 h26_1 h28_1; rfl
    rw [hr1_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hcbz_cur
    · have hnil := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hcur_lt64).mp hcbz_cur); subst hnil
      simp only [decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
      sym_steps to 0x72c; sym_bind_regs rErr
      refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
        (chain_err_mk_word_u_at_72c E mode depth 1 chainPtr bufPtrPtr slicePtr dataPtr dq emptyMessageKey ch bs res
          paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
          hpl hcode hrt (chainSavedRegs_upd rErr hs1) rfl)
    · rcases cur with _ | ⟨b0, rest⟩; · simp at hcbz_cur
      have hpa_ve : E.errP ≤ paCur := by omega
      have hsa_ve : E.errS ≤ saCur := by omega
      have hcons_bs := ptsTo_sub_cons_u8 (dq := dq) hbs_cap hbnd hcur_le hdrop
      dsimp only at hcons_bs; rw [hcons_bs]; sym_steps; sym_branch htbnz63
      · sep_rw [Entails.of_eq hcons_bs.symm]; have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
        have hslice_sub : ∀ (rS : MachineRegs), ChainSavedRegs rb rS →
            rS.x1 = dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) →
            rS.x2 = BitVec.ofNat 64 (b0 :: rest).length →
            rS.x19 = bufPtrPtr → rS.x20 = chainPtr → rS.x21 = r.x21 → rS.x22 = r.x22 →
            rS.x24 = r.x24 → rS.x25 = rb.sp - 256#64 + 8#64 → rS.x26 = 1#64 → rS.x28 = slicePtr →
            (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
            Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x2c0#64)
              (ctx ∗ regsOwn rS ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
                ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full emptyMessageKey ∗
                ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
                ptsToU64 bufPtrPtr .full slicePtr ∗
                ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗
                ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
              (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
          intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hx24S hx25S hx26S hx28S hcond
          have hspS := hsS.1; have hx29S := hsS.2.1
          have hrS_eq : rS = { rS with
              x1 := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
              x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := bufPtrPtr, x20 := chainPtr,
              x25 := rb.sp - 256#64 + 8#64, x26 := 1#64, x28 := slicePtr,
              x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
            cases rS; dsimp at hspS hx29S hx1S hx2S hx19S hx20S hx25S hx26S hx28S
            subst hspS hx29S hx1S hx2S hx19S hx20S hx25S hx26S hx28S; rfl
          rw [hrS_eq]; dsimp only [ChainSavedArea]
          rw [uninit_split (rb.sp - 256#64) 112 24 160 (by omega) (by omega)]; sym_steps
          simp only [show (rb.sp - 256#64 + 160#64) - 48#64 = rb.sp - 256#64 + 112#64 by bv_omega]
          have hsret24 : (rb.sp - 256#64 + 112#64).toNat + 24 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (112#64 : BitVec 64).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
          have hex : ∃ (hne' : b0 :: rest ≠ []), 10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
            ⟨hne, hcond.imp (fun h => by simp at h; omega) id⟩
          sym_call (E.sub_decode_varint_slice_ok (rb.sp - 256#64 + 112#64) dataPtr dq bs (b0 :: rest) paCur saCur)
          have hs_sl := chainSavedRegs_of_call hsS ‹_›
          cases hdv : decodeVarint (b0 :: rest) with
          | some p =>
            rcases p with ⟨subLen, bs1⟩; dsimp only
            obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
            sym_steps; sym_branch hblo
            · exact absurd (by simpa using hblo) hnlt
            · sym_steps to 0x2f0; sym_bind_regs r2
              have h128 : ptsToU64 (rb.sp - 256#64 + 128#64) .full (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
                  ptsTo (rb.sp - 256#64 + 128#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
              refine forget_sret24_at_112 (rb.sp - 256#64) 0#64 subLen (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
                hsp0_bd (by simp [leBytes64]) (by rw [h128]; sep_frame; exact Entails.rfl) ?_
              exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
                (hafter_sublen r2 subLen bs1 hdv hbs1_le hbs1_drop (chainSavedRegs_upd r2 hs_sl) rfl rfl hx21S hx22S rfl hx24S rfl rfl)
          | none =>
            dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
            simp only [hdv, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
            have hsum := E.err_sum_eq; sym_steps to 0x73c; sym_bind_regs rErr
            refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
            refine forget_sret24_at_112 (rb.sp - 256#64) 1#64 boxPtr pad8 hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
              (chain_err_mk_drop_u_at_73c E mode depth chainPtr bufPtrPtr slicePtr dataPtr boxPtr dq emptyMessageKey ch bs res
                (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp256 hd2 herr_none
                (by omega) (by omega) hpl hcode hrt (chainSavedRegs_upd rErr hs_sl) rfl)
        sym_steps; sym_branch hbhi10
        · have h11 := len_ge11_of_hbhi10 hcur_lt64 (by simpa using hbhi10)
          sym_bind_regs rS
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
            (hslice_sub rS (chainSavedRegs_upd rS hs1) (by dsimp only [rS]; simp only [List.length_cons])
              (by dsimp only [rS]; simp only [List.length_cons]) rfl rfl h21_1 h22_1 h24_1 rfl rfl rfl (Or.inl h11))
        · have hlast_bs := ptsTo_sub_last_u8 (dq := dq) hne hbs_cap hbnd hcur_le hdrop
          dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]
          sym_steps; sym_branch hlast31
          · sep_rw [Entails.of_eq hlast_bs.symm]; sym_steps
            have hcur_pack := pack_cursor_u64 (cur := b0 :: rest) hbp8 hsl16 hcur_bd
            simp only [List.length_cons] at hcur_pack; sep_rw [hcur_pack]
            sym_call (E.sub_decode_varint_slow_ok bufPtrPtr slicePtr dataPtr dq bs (b0 :: rest) paCur saCur)
            have hs_sw := chainSavedRegs_of_call hs1 ‹_›
            cases hdv : decodeVarint (b0 :: rest) with
            | some p =>
              rcases p with ⟨subLen, bs1⟩; dsimp only; sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
              rw [hx0_0, hx1_k]; sym_steps to 0x2f0; sym_bind_regs r2
              exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
                (hafter_sublen r2 subLen bs1 hdv hbs1_le hbs1_drop (chainSavedRegs_upd r2 hs_sw) rfl rfl h21_1 h22_1 rfl h24_1 rfl rfl)
            | none =>
              dsimp only; sym_open_inv as ⟨hx0_1, herr_nz⟩
              simp only [hdv, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
              have hsum := E.err_sum_eq; rw [hx0_1]; sym_steps; sym_branch hcbz_err
              · exfalso; simp only [beq_iff_eq] at hcbz_err; exact herr_nz hcbz_err
              · sym_steps to 0x73c; sym_bind_regs rErr
                refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
                exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
                  (chain_err_mk_drop_u_at_73c E mode depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x1 dq emptyMessageKey ch bs res
                    (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hsp hsp256 hd2 herr_none
                    (by omega) (by omega) hpl hcode hrt (chainSavedRegs_upd rErr hs_sw) rfl)
          · sep_rw [Entails.of_eq hlast_bs.symm]
            have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by clear *- hlast31; simp at hlast31 ⊢; bv_omega
            sym_bind_regs rS
            exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
              (hslice_sub rS (chainSavedRegs_upd rS hs1) (by dsimp only [rS]; simp only [List.length_cons])
                (by dsimp only [rS]; simp only [List.length_cons]) rfl rfl h21_1 h22_1 h24_1 rfl rfl rfl (Or.inr hb7))
      · sep_rw [Entails.of_eq hcons_bs.symm]
        have hdv := decodeVarint_fast1 (rest := rest) (by rw [signExtend64_lsb63_eq]; simpa using htbnz63)
        obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
        sym_steps to 0x2f0; sym_bind_regs r2
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
          (hafter_sublen r2 (b0.signExtend 64) rest hdv hr_le hr_drop (chainSavedRegs_upd r2 hs1) rfl rfl h21_1 h22_1 rfl h24_1 rfl rfl)

end LibsignalBinary.Proofs.Protocol.SessionMerge3f
