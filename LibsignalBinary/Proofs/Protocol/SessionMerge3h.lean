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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2b
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge3g
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Unified `P031` (`Chain::merge`) `ChainKey` Loop & Tag 3 Entry (`Protocol.SessionMerge3h`)

Proves `reaches_peek_vecU8_cap` and unified `chain_ck_loop_at_4c8` and `chain_tag3_at_268` for
[LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3h

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp SepPersistent Dfrac Entails ptsTo ptsToU32 ptsToU64 ptsToUninit
  regsOwn Reaches ptsTo_append pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyChainKey
  decodeSubmessageLoop mergeLengthDelimited mergeChainKeyField varintErrPhys varintErrSlots decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (mergeChainKeyField_some_drop decodeVarint_fast1
  prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps chainMergeAtom
  chainMergeSubStack reaches_materialize_any reaches_forget_any
  uninit_split ofNat64_eq_zero_iff ChainSavedRegs ChainSavedArea ChainMergePost chain_sub256_bound)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (chain_sp0_aligned chainSavedRegs_upd
  chainSavedRegs_of_call chain_err_ck_from_at_6f4)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 reaches_forget_sliceRef)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq reaches_forget_cursor
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  ule64_ofNat_iff pack_empty_vec_u8 ptsTo_pair64_split uninit160_8_24_128 uninit160_8_8_1_1_38_104
  ptsTo_join_wt_tail38 sub_bv_of_ge len_ge11_of_hbhi10 pack_cursor_u64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3g (forget_sret24_at_8 ck_loop_key_varint_at_4d8
  chain_err_ck_word_u_at_6f0 chain_err_ck_push_u_at_6fc)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost ChainCapMode ProtoChainModeOwn
  protoChainModeOwn_eq protoChainModeOwn_to_own pack_chain_mode_with_ck
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
  ProtoMergeEnv ChainMergeUnifiedPost reaches_chain_err_from_heap
)

attribute [local simp]
  uSubDecodeVarintSliceSpec_frameX16 uSubDecodeVarintSliceSpec_frameX30
  uSubDecodeVarintSlowSpec_frameX16 uSubDecodeVarintSlowSpec_frameX30
attribute [local irreducible] chainMergeSubStack

/-! ## 1. `Option<ChainKey>` Niche Init (`+0x268`) & WireType Error (`+0x84c`) -/

private theorem cap_add1_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 != 0#64) = true := by
  rw [bne_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at ht
  omega

theorem reaches_peek_vecU8_cap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P F : SepProp} (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ RustVecU8Own block hdrPtr .full bs ∗ F)
    (hk : ∀ (cap : Nat) (ptr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 → ptr ≠ 0#64 → ptr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full ptr ∗
         ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
         (if cap = 0 then Carbon.emp else ptsTo ptr .full bs ∗
           ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap) ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  unfold RustVecU8Own; simp only [↓reduceIte]
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun ptr => ?_
  simp only [Carbon.sepConj_assoc]
  exact Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => hk cap ptr h1 h2 h3 h4 h5

private theorem init_opt_ck_at_268 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr : BitVec 64) (ch : ProtoChainData) (rb : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hs : ChainSavedRegs rb r)
    (hx20 : r.x20 = chainPtr) (hx26 : r.x26 = 1#64)
    (hk : ∀ r1 : MachineRegs, ChainSavedRegs rb r1 →
      r1.x8 = r.x8 → r1.x19 = r.x19 → r1.x20 = chainPtr →
      r1.x21 = r.x21 → r1.x22 = r.x22 → r1.x24 = r.x24 → r1.x25 = r.x25 → r1.x26 = 1#64 →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x280#64)
        (ctx ∗ regsOwn r1 ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ProtoChainModeOwn mode E.Block chainPtr .full
            { ch with chainKey := some (ch.chainKey.getD emptyChainKey) } ∗ Frame) post) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x268#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ProtoChainModeOwn mode E.Block chainPtr .full ch ∗ Frame) post := by
  have _hsp0_bd := chain_sub256_bound hsp256; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x20 := chainPtr, x26 := 1#64, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx20 hx26; subst hsp_r hx29_r hx20 hx26; rfl
  rw [hr_eq, protoChainModeOwn_eq]; sym_open_inv as ⟨hch104⟩; dsimp only [ChainSavedArea]
  cases hck : ch.chainKey with
  | none =>
    simp only [hck, Option.getD_none] at hk ⊢
    dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨tail, h72_32, htail24⟩
    have hl20 : (tail.take 20).length = 20 := List.length_take_of_le (by omega)
    have hl4 : (tail.drop 20).length = 4 := by simp [htail24]
    have hsplit_t : ptsTo (chainPtr + 80#64) .full tail =
        (ptsTo (chainPtr + 80#64) .full (tail.take 20) ∗ ptsTo (chainPtr + 100#64) .full (tail.drop 20)) := by
      conv_lhs => rw [(List.take_append_drop 20 tail).symm]
      have ha := ptsTo_append (addr := chainPtr + 80#64) (dq := .full) (bs1 := tail.take 20) (bs2 := tail.drop 20) (by simp [hl20, hl4])
      rwa [hl20, show (chainPtr + 80#64) + 20#64 = chainPtr + 100#64 by bv_omega] at ha
    simp only [show (chainPtr + 72#64) + 8#64 = chainPtr + 80#64 by bv_omega]
    rw [hsplit_t]; sym_steps to 0x274
    have hcomb28 : (ptsToU64 (chainPtr + 72#64) .full vecNoneNicheWord ∗ ptsTo (chainPtr + 80#64) .full (tail.take 20)) =
        ptsTo (chainPtr + 72#64) .full (leBytes64 vecNoneNicheWord ++ tail.take 20) := by
      have h := (ptsTo_append (addr := chainPtr + 72#64) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord)
        (bs2 := tail.take 20) (by simp [leBytes64, hl20])).symm
      rwa [show (leBytes64 vecNoneNicheWord).length = 8 by simp, show (chainPtr + 72#64) + 8#64 = chainPtr + 80#64 by bv_omega] at h
    sep_rw [Entails.of_eq hcomb28]
    refine reaches_forget_any (chainPtr + 72#64) (leBytes64 vecNoneNicheWord ++ tail.take 20) 28
      (by simp [leBytes64, hl20]) (by sep_frame; exact Entails.rfl) ?_
    have hu28 : ptsToUninit (chainPtr + 72#64) 28 =
        (ptsToUninit (chainPtr + 72#64) 16 ∗ ptsToUninit (chainPtr + 88#64) 8 ∗ ptsToUninit (chainPtr + 96#64) 4) := by
      have h0 : ptsToUninit (chainPtr + 72#64) 28 = ptsToUninit ((chainPtr + 72#64) + 0#64) (28 - 0) := by rw [BitVec.add_zero]
      rw [h0, uninit_split _ 0 16 28 (by omega) (by omega), uninit_split _ 16 8 28 (by omega) (by omega), BitVec.add_zero]
      simp only [show (chainPtr + 72#64) + 16#64 = chainPtr + 88#64 by bv_omega, show (chainPtr + 72#64) + 24#64 = chainPtr + 96#64 by bv_omega]
    rw [hu28]; sym_steps to 0x280; sym_bind_regs r1
    rw [ptsTo_pair64_split (chainPtr + 72#64) 0#64 1#64 (by omega)]
    simp only [show (chainPtr + 72#64) + 8#64 = chainPtr + 80#64 by bv_omega]
    have hv := pack_empty_vec_u8 E.Block (chainPtr + 72#64) (by omega)
    simp only [show (chainPtr + 72#64) + 8#64 = chainPtr + 80#64 by bv_omega, show (chainPtr + 72#64) + 16#64 = chainPtr + 88#64 by bv_omega] at hv
    have hpack := pack_chain_mode_with_ck mode E.Block chainPtr ch emptyChainKey (tail.drop 20) hch104 h72_32 hl4
    exact Reaches.mono_pre (by dsimp only [ChainSavedArea, ptsToU64, ptsToU32]; sep_rw [hv]; sep_rw [hpack]; sep_frame)
      (hk r1 (chainSavedRegs_upd r1 hs) rfl rfl rfl rfl rfl rfl rfl rfl)
  | some ck =>
    simp only [hck, Option.getD_some] at hk ⊢
    dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨pad, h72_32, hpad4⟩
    refine reaches_peek_vecU8_cap (chainPtr + 72#64) ck.key (by sep_frame; exact Entails.rfl)
      fun cap ptr h72_24 hle_c hc63 hp_ne hbd_c => ?_
    sym_steps; sym_branch hne_niche
    · sym_bind_regs r1
      have hv : (ptsToU64 (chainPtr + 72#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((chainPtr + 72#64) + 8#64) .full ptr ∗
          ptsToU64 ((chainPtr + 72#64) + 16#64) .full (BitVec.ofNat 64 ck.key.length) ∗
          (if cap = 0 then Carbon.emp else ptsTo ptr .full ck.key ∗
            ptsToUninit (ptr + BitVec.ofNat 64 ck.key.length) (cap - ck.key.length) ∗ E.Block ptr cap)) ⊢
          RustVecU8Own E.Block (chainPtr + 72#64) .full ck.key := by
        unfold RustVecU8Own; simp only [↓reduceIte]
        refine Entails.trans ?_ (Carbon.sepExists_intro _ cap)
        refine Entails.trans ?_ (Carbon.sepExists_intro _ ptr)
        exact pure_sepConj_intro_left ⟨h72_24, hle_c, hc63, hp_ne, hbd_c⟩ Entails.rfl
      simp only [show (chainPtr + 72#64) + 24#64 = chainPtr + 96#64 by bv_omega, show (chainPtr + 72#64) + 28#64 = chainPtr + 100#64 by bv_omega]
      have hpack := pack_chain_mode_with_ck mode E.Block chainPtr ch ck pad hch104 h72_32 hpad4
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hv]; sep_rw [hpack]; sep_frame)
        (hk r1 (chainSavedRegs_upd r1 hs) rfl rfl rfl rfl rfl rfl rfl rfl)
    · exfalso; have hne_t := cap_add1_ne_zero hc63; simp only [bne_eq_false_iff_eq] at hne_niche; rw [hne_niche] at hne_t; simp at hne_t

private theorem ck_wt_err_at_84c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : ChainSavedRegs rb r) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x84c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  let sp0 := rb.sp - 256#64
  rw [uninit160_8_8_1_1_38_104 sp0 (by dsimp only [sp0]; omega)]; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with x29 := sp0 + 160#64, sp := sp0 } := by
    dsimp only [sp0] at *; cases r; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [ChainSavedArea]; sym_steps to 0x6f4; sym_bind_regs rErr
  refine reaches_materialize_any (sp0 + 18#64) 38 (by sep_frame; exact Entails.rfl) fun tail38 htail38 => ?_
  let kw := 0x8000000000000006#64; let tail40 := [r.x8.truncate 8, 2#8] ++ tail38
  have hcomb := ptsTo_join_wt_tail38 (sp0 + 8#64) kw (r.x8.truncate 8) 2#8 tail38 htail38
  simp only [show (sp0 + 8#64) + 8#64 = sp0 + 16#64 by bv_omega,
    show (sp0 + 8#64) + 9#64 = sp0 + 17#64 by bv_omega, show (sp0 + 8#64) + 10#64 = sp0 + 18#64 by bv_omega] at hcomb
  dsimp only [sp0] at *
  exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [Entails.of_eq hcomb]; sep_frame)
    (chain_err_ck_from_at_6f4 (r := rErr) m depth chainPtr bufPtrPtr slicePtr dataPtr dq
      (leBytes64 kw ++ tail40) chCur bs res paCur saCur physOut slotsOut rb hsp hsp256 hd2 hres
      (prostKindNonOwning_of_word tail40 (by simp [tail40, htail38]) (k := 6) (by decide) rfl)
      hpa_in hsa_in hpa hsa hpl hcode hext (chainSavedRegs_upd rErr hs))

/-! ## 2. `ChainKey` Inner Loop (`chain_ck_loop_at_4c8`) & Tag 3 Entry (`chain_tag3_at_268`) -/

private def CkLoopCont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (ckInit : ProtoChainKeyData) (bs curInit : List (BitVec 8))
    (targetRem fuelInit : Nat) (res : Option (ProtoChainData × List (BitVec 8)))
    (paInit saInit physOut slotsOut : Nat) (rb rInit : MachineRegs) : Prop :=
  ∀ (rNext : MachineRegs) (ck' : ProtoChainKeyData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
    decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem fuelInit ckInit curInit = some (ck', cur') →
    cur'.length ≤ bs.length → cur' = bs.drop (bs.length - cur'.length) → ChainSavedRegs rb rNext →
    rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = rInit.x21 → rNext.x22 = rInit.x22 →
    rNext.x24 = rInit.x24 → rNext.x25 = rInit.x25 → rNext.x26 = rInit.x26 →
    paInit - genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP targetRem fuelInit ckInit curInit ≤ paNext →
    saInit - genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS targetRem fuelInit ckInit curInit ≤ saNext →
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x120#64)
      (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck' } ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
        ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)

set_option maxHeartbeats 400000 in
private theorem chain_ck_loop_at_4c8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth targetRem : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
    (physOut slotsOut : Nat) (rb rInit : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hrem_le : targetRem ≤ bs.length) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) :
    ∀ (fuel : Nat) {r : MachineRegs} (ck : ProtoChainKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - targetRem < fuel → cur.length ≤ bs.length → cur = bs.drop (bs.length - cur.length) →
      genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP targetRem fuel ck cur ≤ paCur →
      genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS targetRem fuel ck cur ≤ saCur →
      (decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem fuel ck cur = none → res = none) →
      (decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem fuel ck cur = none →
        physOut ≤ paCur - genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP targetRem fuel ck cur) →
      (decodeSubmessageLoop (mergeChainKeyField (depth - 2)) targetRem fuel ck cur = none →
        slotsOut ≤ saCur - genLoopCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS targetRem fuel ck cur) →
      ChainSavedRegs rb r → r.x19 = bufPtrPtr → r.x20 = chainPtr →
      r.x21 = rInit.x21 → r.x22 = rInit.x22 → r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2) →
      r.x23 = BitVec.ofNat 64 targetRem → r.x24 = rInit.x24 → r.x25 = rInit.x25 → r.x26 = rInit.x26 →
      CkLoopCont E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq ch ck bs cur targetRem fuel
        res paCur saCur physOut slotsOut rb rInit →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x4c8#64)
        (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
          ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
  | 0, _, _, _, _, _, hfuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, r, ck, cur, paCur, saCur, hfuel, hcur_le, hdrop, hpa_in, hsa_in,
      herr_none, herr_pa, herr_sa, hs, hx19, hx20, hx21, hx22_eq, hx22, hx23, hx24, hx25, hx26, hk => by
    have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
    have hbs_lt64 := proto_cap_lt64 hbs_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
    have hrem_lt64 : targetRem < 2 ^ 64 := Nat.lt_of_le_of_lt hrem_le hbs_lt64
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩
    have hsp_r := hs.1; have hx29_r := hs.2.1
    have hr_eq : r = { r with
        x19 := bufPtrPtr, x20 := chainPtr, x23 := BitVec.ofNat 64 targetRem,
        x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
      cases r; dsimp at hsp_r hx29_r hx19 hx20 hx23; subst hsp_r hx29_r hx19 hx20 hx23; rfl
    rw [hr_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hls
    · have hle_rem : cur.length ≤ targetRem := (ule64_ofNat_iff hcur_lt64 hrem_lt64).mp (by simpa using hls)
      sym_branch hne_rem
      · have hne : cur.length ≠ targetRem := by intro heq; subst heq; simp at hne_rem
        simp only [decodeSubmessageLoop, genLoopCost, hle_rem, hne, ↓reduceIte, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x6f0; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_err_ck_word_u_at_6f0 E mode depth 8 chainPtr bufPtrPtr slicePtr dataPtr dq { ch with chainKey := some ck } bs res
            paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
            hpl hcode (chainSavedRegs_upd rErr hs) rfl)
      · have heq_rem : cur.length = targetRem := by
          simp only [bne_eq_false_iff_eq] at hne_rem
          have ht := congrArg BitVec.toNat hne_rem
          rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hrem_lt64] at ht
        dsimp only [CkLoopCont] at hk
        simp only [decodeSubmessageLoop, genLoopCost, heq_rem, le_refl, ↓reduceIte, Nat.sub_zero] at hk
        sym_steps to 0x120; sym_bind_regs rDone
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [pack_cursor_u64 hbp8 hsl16 hcur_bd]; sep_frame)
          (hk rDone ck cur paCur saCur rfl hcur_le hdrop (chainSavedRegs_upd rDone hs)
            rfl rfl hx21 hx22_eq hx24 hx25 hx26 (Nat.le_refl _) (Nat.le_refl _))
    · have hgt_rem : targetRem < cur.length := by
        have hnot : ¬ (BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem) := by simpa using hls
        rw [ule64_ofNat_iff hcur_lt64 hrem_lt64] at hnot; omega
      sym_bind_regs rKey
      refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
        (ck_loop_key_varint_at_4d8 (r := rKey) E mode depth targetRem fuel
          chainPtr bufPtrPtr slicePtr dataPtr dq ch ck bs cur res paCur saCur physOut slotsOut
          rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd hbp8 hsl16 hcur_le hdrop hgt_rem
          hpa_in hsa_in herr_none herr_pa herr_sa hpl hcode
          (chainSavedRegs_upd rKey hs) rfl rfl rfl hx21 hx22_eq (by dsimp only [rKey]; exact hx22) rfl hx24 hx25 hx26 rfl ?_)
      intro rNext ck' bs1 bs2 tag wt paN saN hdk hm_ok hbs2_le hbs2_drop hsN h19N h20N h21N h22N h23N h24N h25N h26N hpaN hsaN
      dsimp only [CkLoopCont] at hk; have hnle : ¬ cur.length ≤ targetRem := by omega
      simp only [decodeSubmessageLoop, genLoopCost, hnle, ↓reduceIte, hdk, hm_ok] at hpa_in hsa_in herr_none herr_pa herr_sa hk
      obtain ⟨k1, hk1, _, hbs1_eq, _, _⟩ := decodeKey_some_drop hdk
      obtain ⟨_, _, hbs2_eq⟩ := mergeChainKeyField_some_drop hm_ok
      have hbs2_lt : bs2.length < cur.length := by rw [hbs2_eq, hbs1_eq, List.length_drop, List.length_drop]; omega
      exact chain_ck_loop_at_4c8 E mode depth targetRem chainPtr bufPtrPtr slicePtr dataPtr dq
        ch bs res physOut slotsOut rb rInit hsp hsp256 hd2 hd32 hbs_cap hbnd hrem_le
        hpl hcode fuel ck' bs2 paN saN (by omega) hbs2_le hbs2_drop (by omega) (by omega)
        herr_none (fun hn => by have := herr_pa hn; omega) (fun hn => by have := herr_sa hn; omega)
        hsN h19N h20N h21N h22N (by rw [h22N, ← hx22_eq, hx22]) h23N h24N h25N h26N
        (fun rDone ckF curF paF saF hloop hcF_le hcF_drop hsF h19F h20F h21F h22F h24F h25F h26F hpaF hsaF =>
          hk rDone ckF curF paF saF hloop hcF_le hcF_drop hsF h19F h20F h21F h22F h24F h25F h26F (by omega) (by omega))

set_option maxHeartbeats 400000 in
/-- `+0x268..+0x2a8`, `+0x45c..+0x4b0`: Unified Tag 3 (`chain_key`) entry of `P031`, running
`chain_ck_loop_at_4c8`. -/
theorem chain_tag3_at_268 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat) (wt : WireType)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs cur : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hpa_in : genDelimitedCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP wt (ch.chainKey.getD emptyChainKey) cur ≤ paCur)
    (hsa_in : genDelimitedCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS wt (ch.chainKey.getD emptyChainKey) cur ≤ saCur)
    (herr_none : mergeLengthDelimited (mergeChainKeyField (depth - 2)) wt (ch.chainKey.getD emptyChainKey) cur = none → res = none)
    (herr_pa : mergeLengthDelimited (mergeChainKeyField (depth - 2)) wt (ch.chainKey.getD emptyChainKey) cur = none →
      physOut ≤ paCur - genDelimitedCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP wt (ch.chainKey.getD emptyChainKey) cur)
    (herr_sa : mergeLengthDelimited (mergeChainKeyField (depth - 2)) wt (ch.chainKey.getD emptyChainKey) cur = none →
      slotsOut ≤ saCur - genDelimitedCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS wt (ch.chainKey.getD emptyChainKey) cur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (hs : ChainSavedRegs rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat) (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx25 : r.x25 = rb.sp - 256#64 + 8#64) (hx26 : r.x26 = 1#64)
    (hk_ok : ∀ (rNext : MachineRegs) (ck' : ProtoChainKeyData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
      mergeLengthDelimited (mergeChainKeyField (depth - 2)) wt (ch.chainKey.getD emptyChainKey) cur = some (ck', cur') →
      cur'.length ≤ bs.length → cur' = bs.drop (bs.length - cur'.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = r.x21 → rNext.x22 = r.x22 →
      rNext.x24 = r.x24 → rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = 1#64 →
      paCur - genDelimitedCost (mergeChainKeyField (depth - 2)) E.ckFieldP E.errP wt (ch.chainKey.getD emptyChainKey) cur ≤ paNext →
      saCur - genDelimitedCost (mergeChainKeyField (depth - 2)) E.ckFieldS E.errS wt (ch.chainKey.getD emptyChainKey) cur ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x120#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
          ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck' } ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x268#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_sl := hst_bnds.1; have hst_slow := hst_bnds.2.1
  have hv474 := hpl.no_veneers chainMergeAtom.id 0x474; have hv65c := hpl.no_veneers chainMergeAtom.id 0x65c
  have hbs_lt64 := proto_cap_lt64 hbs_cap; have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  refine Reaches.mono_pre (by sep_frame)
    (init_opt_ck_at_268 E mode depth chainPtr ch rb
      (ptsToUninit (rb.sp - 256#64) 160 ∗
       ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
       ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)
      hsp256 hcode hs hx20 hx26
      (fun r1 hs1 hx8_1 h19_1 h20_1 h21_1 h22_1 h24_1 h25_1 h26_1 => ?_))
  let ck0 := ch.chainKey.getD emptyChainKey
  have hsp1 := hs1.1; have hx29_1 := hs1.2.1
  have hr1_eq : r1 = { r1 with
      x8 := BitVec.ofNat 64 wt.toNat, x19 := bufPtrPtr, x20 := chainPtr,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    rw [hx8] at hx8_1; rw [hx19] at h19_1
    cases r1; dsimp at hsp1 hx29_1 hx8_1 h19_1 h20_1; subst hsp1 hx29_1 hx8_1 h19_1 h20_1; rfl
  rw [hr1_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hne_ld
  · have hwt_ne : (wt == .lengthDelimited) = false := by cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    simp only [mergeLengthDelimited, genDelimitedCost, hwt_ne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
    sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
    have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full { ch with chainKey := some ck0 }
    refine reaches_chain_err_from_heap E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
      paCur saCur physOut slotsOut rb herr_none (by omega) (by omega) (by sep_frame; exact Entails.rfl)
      fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
    exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame)
      (ck_wt_err_at_84c (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr dq { ch with chainKey := some ck0 } bs res
        paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hd2 herr_none
        (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
        (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega) hpl hcode hext (chainSavedRegs_upd rErr hs1))
  · have hwt_eq : wt = .lengthDelimited := by cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    subst hwt_eq
    simp only [mergeLengthDelimited, genDelimitedCost, beq_self_eq_true, ↓reduceIte] at hpa_in hsa_in herr_none herr_pa herr_sa hk_ok
    have hafter_sublen : ∀ (r2 : MachineRegs) (subLen : BitVec 64) (bs1 : List (BitVec 8)),
        decodeVarint cur = some (subLen, bs1) → bs1.length ≤ bs.length → bs1 = bs.drop (bs.length - bs1.length) →
        ChainSavedRegs rb r2 → r2.x0 = subLen → r2.x19 = bufPtrPtr → r2.x20 = chainPtr →
        r2.x21 = r.x21 → r2.x22 = r.x22 → r2.x24 = r.x24 → r2.x25 = rb.sp - 256#64 + 8#64 → r2.x26 = 1#64 →
        Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x4a0#64)
          (ctx ∗ regsOwn r2 ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
            ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck0 } ∗
            ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
            ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
          (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
      intro r2 subLen bs1 hdv hbs1_le hbs1_drop hs2 hx0_2 h19_2 h20_2 h21_2 h22_2 h24_2 h25_2 h26_2
      simp only [hdv] at hpa_in hsa_in herr_none herr_pa herr_sa hk_ok
      have hbs1_lt64 : bs1.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbs1_le hbs_lt64
      sym_open_inv [ProstBufCursorOwn] as ⟨hbp8', hsl16', hbs1_bd⟩
      have hsp2 := hs2.1; have hx29_2 := hs2.2.1
      have hr2_eq : r2 = { r2 with
          x0 := subLen, x19 := bufPtrPtr, x20 := chainPtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
        cases r2; dsimp at hsp2 hx29_2 hx0_2 h19_2 h20_2; subst hsp2 hx29_2 hx0_2 h19_2 h20_2; rfl
      rw [hr2_eq]; dsimp only [ChainSavedArea]; sym_steps; sym_branch hge_sub
      · have hge_nat : ¬ bs1.length < subLen.toNat := fun hlt_n =>
          (BitVec.not_lt.mpr (by simpa using hge_sub))
            (by rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64]; exact hlt_n)
        simp only [hge_nat, ↓reduceIte] at hpa_in hsa_in herr_none herr_pa herr_sa hk_ok
        have hsub_bv := sub_bv_of_ge hbs1_lt64 hge_nat; sym_bind_regs rLoop
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [pack_cursor_u64 hbp8' hsl16' hbs1_bd]; sep_frame)
          (chain_ck_loop_at_4c8 E mode depth (bs1.length - subLen.toNat)
            chainPtr bufPtrPtr slicePtr dataPtr dq ch bs res physOut slotsOut rb r
            hsp hsp256 hd2 hd32 hbs_cap hbnd (by omega) hpl hcode (bs1.length + 1) (r := rLoop) ck0 bs1 paCur saCur
            (by omega) hbs1_le hbs1_drop (by dsimp only [ck0] at *; omega) (by dsimp only [ck0] at *; omega)
            herr_none (fun hn => by have := herr_pa hn; dsimp only [ck0] at *; omega)
            (fun hn => by have := herr_sa hn; dsimp only [ck0] at *; omega)
            (chainSavedRegs_upd rLoop hs2) rfl rfl h21_2 h22_2 (by dsimp only [rLoop]; rw [h22_2]; exact hx22)
            (by dsimp only [rLoop]; exact hsub_bv) h24_2 (h25_2.trans hx25.symm) (h26_2.trans hx26.symm)
            (fun rDone ckF curF paF saF hloop hcF_le hcF_drop hsF h19F h20F h21F h22F h24F h25F h26F hpaF hsaF =>
              hk_ok rDone ckF curF paF saF hloop hcF_le hcF_drop hsF h19F h20F h21F h22F h24F (h25F.trans hx25) (h26F.trans hx26)
                (by dsimp only [ck0] at *; omega) (by dsimp only [ck0] at *; omega)))
      · have hlt_nat : bs1.length < subLen.toNat := by
          have hlt_bv : BitVec.ofNat 64 bs1.length < subLen := BitVec.not_le.mp (by simpa using hge_sub)
          rwa [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt64] at hlt_bv
        simp only [hlt_nat, ↓reduceIte, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
        sym_steps to 0x6f0; sym_bind_regs rErr
        refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_err_ck_word_u_at_6f0 E mode depth 7 chainPtr bufPtrPtr slicePtr dataPtr dq { ch with chainKey := some ck0 } bs res
            paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
            hpl hcode (chainSavedRegs_upd rErr hs2) rfl)
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩; sym_steps; sym_branch hcbz_cur
    · have hnil := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hcur_lt64).mp hcbz_cur); subst hnil
      simp only [decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
      sym_steps to 0x6f0; sym_bind_regs rErr
      refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
        (chain_err_ck_word_u_at_6f0 E mode depth 1 chainPtr bufPtrPtr slicePtr dataPtr dq { ch with chainKey := some ck0 } bs res
          paCur saCur physOut slotsOut rb hsp hsp256 hd2 herr_none (by decide) (by omega) (by omega)
          hpl hcode (chainSavedRegs_upd rErr hs1) rfl)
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
            rS.x23 = slicePtr → rS.x24 = r.x24 → rS.x25 = rb.sp - 256#64 + 8#64 → rS.x26 = 1#64 →
            (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
            Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x470#64)
              (ctx ∗ regsOwn rS ∗ ChainSavedArea rb (E.chainSubStack depth) ∗ ptsToUninit (rb.sp - 256#64) 160 ∗
                ProtoChainModeOwn mode E.Block chainPtr .full { ch with chainKey := some ck0 } ∗
                ptsToU64 bufPtrPtr .full slicePtr ∗
                ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest).length) ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
              (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
          intro rS hsS hx1S hx2S hx19S hx20S hx21S hx22S hx23S hx24S hx25S hx26S hcond
          have hspS := hsS.1; have hx29S := hsS.2.1
          have hrS_eq : rS = { rS with
              x1 := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length),
              x2 := BitVec.ofNat 64 (b0 :: rest).length, x19 := bufPtrPtr, x20 := chainPtr,
              x23 := slicePtr, x25 := rb.sp - 256#64 + 8#64, x26 := 1#64, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
            cases rS; dsimp at hspS hx29S hx1S hx2S hx19S hx20S hx23S hx25S hx26S
            subst hspS hx29S hx1S hx2S hx19S hx20S hx23S hx25S hx26S; rfl
          rw [hrS_eq, uninit160_8_24_128 (rb.sp - 256#64) (by omega)]; dsimp only [ChainSavedArea]; sym_steps
          have hsret24 : (rb.sp - 256#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
          have hex : ∃ (hne' : b0 :: rest ≠ []), 10 ≤ rest.length ∨ ((b0 :: rest).getLast hne').getLsbD 7 = false :=
            ⟨hne, hcond.imp (fun h => by simp at h; omega) id⟩
          sym_call (E.sub_decode_varint_slice_ok (rb.sp - 256#64 + 8#64) dataPtr dq bs (b0 :: rest) paCur saCur)
          have hs_sl := chainSavedRegs_of_call hsS ‹_›
          cases hdv : decodeVarint (b0 :: rest) with
          | some p =>
            rcases p with ⟨subLen, bs1⟩; dsimp only
            obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ := slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
            sym_steps; sym_branch hblo
            · exact absurd (by simpa using hblo) hnlt
            · sym_steps to 0x4a0; sym_bind_regs r2
              have h24 : ptsToU64 (rb.sp - 256#64 + 24#64) .full (BitVec.ofNat 64 (rest.length + 1 - bs1.length)) =
                  ptsTo (rb.sp - 256#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length))) := rfl
              refine forget_sret24_at_8 (rb.sp - 256#64) 0#64 subLen (leBytes64 (BitVec.ofNat 64 (rest.length + 1 - bs1.length)))
                hsp0_bd (by simp [leBytes64]) (by rw [h24]; sep_frame; exact Entails.rfl) ?_
              exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
                (hafter_sublen r2 subLen bs1 hdv hbs1_le hbs1_drop (chainSavedRegs_upd r2 hs_sl) rfl rfl rfl hx21S hx22S hx24S rfl rfl)
          | none =>
            dsimp only; sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
            simp only [hdv, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
            have hsum := E.err_sum_eq; sym_steps to 0x6fc; sym_bind_regs rErr
            refine reaches_forget_sliceRef slicePtr _ _ (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
            refine forget_sret24_at_8 (rb.sp - 256#64) 1#64 boxPtr pad8 hsp0_bd hpad8 (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
              (chain_err_ck_push_u_at_6fc E mode depth chainPtr bufPtrPtr slicePtr dataPtr boxPtr dq
                { ch with chainKey := some ck0 } bs res (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb
                hsp hsp256 hd2 herr_none (by omega) (by omega) hpl hcode (chainSavedRegs_upd rErr hs_sl) rfl)
        sym_steps; sym_branch hbhi10
        · have h11 := len_ge11_of_hbhi10 hcur_lt64 (by simpa using hbhi10)
          sym_bind_regs rS
          exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
            (hslice_sub rS (chainSavedRegs_upd rS hs1) (by dsimp only [rS]; simp only [List.length_cons])
              (by dsimp only [rS]; simp only [List.length_cons]) rfl rfl h21_1 h22_1 rfl h24_1 (h25_1.trans hx25) h26_1 (Or.inl h11))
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
              rw [hx0_0, hx1_k]; sym_steps to 0x4a0; sym_bind_regs r2
              exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
                (hafter_sublen r2 subLen bs1 hdv hbs1_le hbs1_drop (chainSavedRegs_upd r2 hs_sw) rfl rfl rfl h21_1 h22_1 h24_1 (h25_1.trans hx25) h26_1)
            | none =>
              dsimp only; sym_open_inv as ⟨hx0_1, herr_nz⟩
              simp only [hdv, Nat.add_zero, forall_const] at hpa_in hsa_in herr_none herr_pa herr_sa
              have hsum := E.err_sum_eq; rw [hx0_1]; sym_steps; sym_branch hcbz_err
              · exfalso; simp only [beq_iff_eq] at hcbz_err; exact herr_nz hcbz_err
              · sym_steps to 0x6fc; sym_bind_regs rErr
                refine reaches_forget_sliceRef slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
                exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
                  (chain_err_ck_push_u_at_6fc E mode depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x1 dq
                    { ch with chainKey := some ck0 } bs res (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb
                    hsp hsp256 hd2 herr_none (by omega) (by omega) hpl hcode (chainSavedRegs_upd rErr hs_sw) rfl)
          · sep_rw [Entails.of_eq hlast_bs.symm]
            have hb7 : ((b0 :: rest).getLast hne).getLsbD 7 = false := by clear *- hlast31; simp at hlast31 ⊢; bv_omega
            sym_bind_regs rS
            exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; simp only [List.length_cons]; sep_frame)
              (hslice_sub rS (chainSavedRegs_upd rS hs1) (by dsimp only [rS]; simp only [List.length_cons])
                (by dsimp only [rS]; simp only [List.length_cons]) rfl rfl h21_1 h22_1 rfl h24_1 (h25_1.trans hx25) h26_1 (Or.inr hb7))
      · sep_rw [Entails.of_eq hcons_bs.symm]
        have hdv := decodeVarint_fast1 (rest := rest) (by rw [signExtend64_lsb63_eq]; simpa using htbnz63)
        obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
        sym_steps to 0x4a0; sym_bind_regs r2
        exact Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hcur_adv]; sep_frame)
          (hafter_sublen r2 (b0.signExtend 64) rest hdv hr_le hr_drop (chainSavedRegs_upd r2 hs1) rfl rfl rfl h21_1 h22_1 h24_1 (h25_1.trans hx25) h26_1)

end LibsignalBinary.Proofs.Protocol.SessionMerge3h
