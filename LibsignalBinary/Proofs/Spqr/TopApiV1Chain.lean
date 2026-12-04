/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiV1Finish -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.InitApiInner

/-!
# SPQR v1.6.0 `spqr::recv` V1 Chain Transition (`+0x74c .. +0x7bc`, `+0xa10 .. +0xa50`)

Verifies `spqr::recv` from `+0x74c` (`chain_from` return) through `chain_from` error cleanup
(`+0xa10..+0xa50`: `RecvResultOwn` write, `drop_states`, conditional `EpochSecret` dealloc, and
`RecvAta50`) and `chain_from` success (`+0x768..+0x7bc`: `ChainOwn` relocation to `x29 - 0x88`,
optional `Chain::add_epoch`, and handoff to `recv_at_7c0`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1Chain

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_comm sepConj_mono
)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Epoch EpochSecret Chain VersionNegotiationPB PqRatchetState V1State States Message
  MsgPreamble PqRatchetStatePB V1Recv
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  chainFrom recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ChainOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound ptsTo_56_split_add
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq sp_off_props)
open LibsignalBinary.Proofs.Spqr.InitApiInner (
  split_uninit_off simd_stepN reaches_unpack_budget_4th reaches_unpack_drop_4th
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  RecvFrameSavedOwn chainAddEpochSpec_frameX16 chainAddEpochSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvRelocFacts OptVnWordOwn PreSlotOwn
  recvV1Post RecvAt370 RecvAta50
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (chainOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (
  recvV1Post_chainFrom_err recvV1Post_addEpoch_ok
  OptEpochResidualOwn optEpochResidual_repack_some
  optEpochResidual_drop_hs optEpochResidual_prep_dealloc
  pack_recvResult_err_full
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Encode (
  reaches_entails_4th reaches_focus_4th reaches_exists_4th reaches_pure_head_4th
  reaches_reloc_at reaches_materialize_at
  reaches_bupd_4th reaches_forget_4th reaches_forget_u64_4th reaches_merge_uninit_4th
  RecvFrameRegsSaved spF_align16 not_decide_isPanic recvFrameSavedOwn_eq simd_of_eq sn_bounds
  ptsTo_24_split_16_8 ptsTo_24_split_16_8_ptr
  efp_sub_88_eq_spF recvFinishCost
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Finish (budget_step_need budget_step_rem recv_at_7c0)

attribute [local simp]
  chainAddEpochSpec_frameX16 chainAddEpochSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  word128OfBytesLE_leBytes128

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvResultOwn recv
  PreSlotOwn OptVnWordOwn StatesOwn ChainOwn EpochSecretOwn SpqrByteVecOwn

/-! ## 1. `80` B Byte-Chunk Split & Frame-Pointer Offset Helpers -/

theorem ptsTo_pair128 (ptr : BitVec 64) (a b : BitVec 128) :
    ptsTo ptr .full (leBytes128 a ++ leBytes128 b) =
      (ptsTo ptr .full (leBytes128 a) ∗ ptsTo (ptr + 16#64) .full (leBytes128 b)) := by
  rw [ptsTo_append (by simp [leBytes128]), (by simp [leBytes128] : (leBytes128 a).length = 16)]

theorem ptsTo_80_split_24_56 (b o o16 o24 o40 o56 o72 : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 80)
    (ho16 : o + 16#64 = o16 := by rfl) (ho24 : o + 24#64 = o24 := by rfl)
    (ho40 : o24 + 16#64 = o40 := by rfl) (ho56 : o24 + 32#64 = o56 := by rfl)
    (ho72 : o24 + 48#64 = o72 := by rfl) :
    ptsTo (b + o) .full bs =
      ((ptsTo (b + o) .full (leBytes128 (word128OfBytesLE (bs.take 24) 0)) ∗
        ptsTo (b + o16) .full (leBytes64 (word64OfBytesLE ((bs.take 24).drop 16) 0))) ∗
       (ptsTo (b + o24) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 0)) ∗
        ptsTo (b + o40) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 16)) ∗
        ptsTo (b + o56) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 32)) ∗
        ptsTo (b + o72) .full (leBytes64 (word64OfBytesLE (bs.drop 24) 48)))) := by
  subst ho40 ho56 ho72
  have ht24 : (bs.take 24).length = 24 := by simp [h]
  have hd24 : (bs.drop 24).length = 56 := by simp [h]
  have ha24 : (b + o) + 24#64 = b + o24 := by subst ho24; bv_omega
  conv_lhs => rw [← List.take_append_drop 24 bs]
  rw [ptsTo_append (by simp [ht24, hd24]), ht24, ha24,
      ptsTo_24_split_16_8 b o o16 ht24 ho16,
      ptsTo_56_split_add b o24 hd24]

theorem efp_sub_80_eq_spF {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    e.fp - 0x80#64 = (e.rb.sp - 0x1380#64) + 0x12a0#64 := by dsimp only [RecvEnv.fp]; bv_omega

theorem efp_sub_70_eq_spF {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    e.fp - 0x70#64 = (e.rb.sp - 0x1380#64) + 0x12b0#64 := by dsimp only [RecvEnv.fp]; bv_omega

theorem efp_sub_38_eq_spF {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    e.fp - 0x38#64 = (e.rb.sp - 0x1380#64) + 0x12e8#64 := by dsimp only [RecvEnv.fp]; bv_omega

theorem add_one_ne_zero_of_ne_niche {w : BitVec 64} (h : w ≠ vecNoneNicheWord) :
    w + 1#64 ≠ 0#64 := by
  dsimp only [vecNoneNicheWord] at h
  bv_omega

@[expose] def recvAfterChainFromCost {F : ShaCompress}
    (aeCost : Chain → EpochSecret → Nat)
    (rkCost : Chain → Epoch → BitVec 32 → Nat)
    (stPbCost : States spqrPolyApi (spqrAuthApi F) → Nat)
    (chPbCost : Chain → Nat)
    (encCost : PqRatchetState → Nat)
    (mp : MsgPreamble) (statePb : PqRatchetStatePB V1State)
    (rOut : V1Recv spqrPolyApi (spqrAuthApi F)) : Nat :=
  match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
  | .error _ => 0
  | .ok ch0 =>
    (match rOut.key with
      | none => 0
      | some es => aeCost ch0 es) +
    match (match rOut.key with
      | none => Except.ok ch0
      | some es => ch0.addEpoch (spqrHkdfWith F) es) with
    | .error _ => 0
    | .ok ch1 => recvFinishCost rkCost stPbCost chPbCost encCost mp rOut ch1

/-! ## 2. Machine-Code Verification of `+0x74c .. +0x7bc` & `+0xa10 .. +0xa50` (`recv_at_74c`) -/

set_option maxHeartbeats 400000 in
private theorem recv_at_74c_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (ha50 : ∀ cur dropPre preVn preInner stVn pa sa, RecvAta50 e cur dropPre preVn preInner stVn pa sa)
    (cur : MachineRegs) (x20Orig vnWord epW0 epW1 : BitVec 64) (epQ2 : BitVec 128)
    (dropPre : Bool) (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stVn : Option VersionNegotiationPB) (rOut : V1Recv spqrPolyApi (spqrAuthApi F))
    (err : CryptoVerification.LibsignalSpqrV1.Error) (pa sa : Nat)
    (hsp_cur : cur.sp = e.rb.sp - 0x1380#64) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx20 : cur.x20 = x20Orig) (hx23 : cur.x23 = vnWord)
    (hx24 : cur.x24 = epW0) (hx25 : cur.x25 = epW1)
    (hx27 : cur.x27 = (e.rb.sp - 0x1380#64) + 0x790#64)
    (hx28 : cur.x28 = (if dropPre then 1#64 else 0#64)) (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    let spF := e.rb.sp - 0x1380#64
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x74c#64)
      (ctx ∗ regsOwn cur ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVnWordOwn m.Block (spF + 0x160#64) vnWord stVn ∗
        ptsToUninit (spF + 0x190#64) 0x230 ∗ ptsTo (spF + 0x3c0#64) .full (leBytes128 epQ2) ∗
        OptEpochResidualOwn m.Block epW0 epW1 epQ2 rOut.key ∗
        StatesOwn m.Block (spF + 0x3d0#64) .full rOut.state ∗ ptsToUninit (spF + 0x770#64) 0x20 ∗
        ChainResultOwn m.Block (spF + 0x790#64) .full (.error err) ∗
        ptsToUninit (spF + 0x7e8#64) (0x1320 - 0x7e8) ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  intro spF
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hv_a2c := e.hpl.ven_0xa2c; have hv_a4c := e.hpl.ven_0xa4c
  obtain ⟨hsn_dealloc, _, hsn_dst, _⟩ := sn_bounds d
  dsimp only [spF] at *
  have hcur : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr, x20 := x20Orig,
      x23 := vnWord, x24 := epW0, x25 := epW1, x27 := (e.rb.sp - 0x1380#64) + 0x790#64,
      x28 := if dropPre then 1#64 else 0#64 } := by cases cur; simp_all
  conv in regsOwn _ => rw [hcur]
  obtain ⟨_, _, h790_bnd58⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x58 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h3d0_nz, h3d0_al, h3d0_bnd3a0⟩ := sp_off_props e.rb.sp 0x1380 0x3d0 0x3a0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine reaches_focus_4th
    (P := ChainResultOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) .full (.error err))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [ChainResultOwn]
  refine reaches_exists_4th fun tail56 => ?_
  simp only [sepConj_assoc]
  refine reaches_pure_head_4th fun ⟨_, htail56⟩ => ?_
  have h798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by bv_omega
  have h7b0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x20#64 = (e.rb.sp - 0x1380#64) + 0x7b0#64 := by bv_omega
  rw [h798, h7b0]
  have h798_bnd24 : ((e.rb.sp - 0x1380#64) + 0x798#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [← h798]; exact add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  refine reaches_reloc_at (by sep_frame; exact Entails.rfl)
    (hrel.reloc_err err) h798_bnd24 fun errBs Herr herr_len herr_rec => ?_
  rw [ptsTo_24_split_16_8 (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 herr_len,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x7e8#64 0xb50#64 (0xb50 - 0x7e8) (0x1320 - 0xb50) (0x1320 - 0x7e8),
      split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb68#64 24 (0x1320 - 0xb68) (0x1320 - 0xb50),
      split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 8 24]
  have hsret_split : ptsToUninit e.sretPtr 0x30 =
      (ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 16 ∗
       ptsToUninit (e.sretPtr + 0x18#64) 8 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16) := by
    have h1 := ptsToUninit_add (addr := e.sretPtr) (m := 8) (n := 40) (by decide)
    have h2 := ptsToUninit_add (addr := e.sretPtr + 8#64) (m := 16) (n := 24) (by decide)
    have h3 := ptsToUninit_add (addr := e.sretPtr + 0x18#64) (m := 8) (n := 16) (by decide)
    have ha1 : (e.sretPtr + 8#64) + 16#64 = e.sretPtr + 0x18#64 := by bv_omega
    have ha2 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by bv_omega
    rw [h1, h2, ha1, h3, ha2]
  rw [hsret_split, ← h798]
  simp only [sepConj_assoc]
  sym_steps
  rw [h798]
  refine reaches_materialize_at (e.sretPtr + 0x20#64) 16 (by sep_frame; exact Entails.rfl)
    fun tail16 htail16 => ?_
  have herr_pack :
      (ptsTo e.sretPtr .full (leBytes64 (-1#64)) ∗
        ptsTo (e.sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
        ptsTo (e.sretPtr + 0x18#64) .full (leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗
        Herr ∗ ptsTo (e.sretPtr + 0x20#64) .full tail16) ⊢
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) := by
    have hm1 : (-1#64 : BitVec 64) = vecNoneNicheWord := rfl
    rw [hm1, hrecv_err]
    have ha18 : e.sretPtr + 0x18#64 = (e.sretPtr + 8#64) + 16#64 := by bv_omega
    have hsret8_bnd24 : (e.sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 8) (n2 := 24) (by have := e.hsret_bnd; omega)
    rw [ha18]
    refine Entails.trans ?_ (pack_recvResult_err_full m.Block e.sretPtr err tail16 e.hsret_bnd htail16)
    have hfold24 := (ptsTo_24_split_16_8_ptr (e.sretPtr + 8#64) herr_len).symm
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono (herr_rec (e.sretPtr + 8#64) hsret8_bnd24) Entails.rfl))
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono (Entails.of_eq hfold24) Entails.rfl) Entails.rfl))
    dsimp only [ptsToU64, vecNoneNicheWord]
    sep_perm
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) herr_pack ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x3c0#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b0#64) 56 (by sep_frame; exact Entails.rfl) ?_ htail56
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb60#64) 8 (by sep_frame; exact Entails.rfl) ?_
  have hdst := d.drop_states_ok ((e.rb.sp - 0x1380#64) + 0x3d0#64) rOut.state pa sa
  sym_call hdst
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_unpack_drop_4th fun pa1 hpa1 => ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb68#64 24 (0x1320 - 0xb68) (0x1320 - 0xb50) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7e8#64 0xb50#64 (0xb50 - 0x7e8) (0x1320 - 0xb50) (0x1320 - 0x7e8) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 32 56 88 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7e8#64 88 (0x1320 - 0x7e8) (0x1320 - 0x790) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x790#64 0x20 (0x1320 - 0x790) (0x1320 - 0x770) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3d0#64 0x770#64 0x3a0 (0x1320 - 0x770) (0x1320 - 0x3d0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3c0#64 0x3d0#64 0x10 (0x1320 - 0x3d0) (0x1320 - 0x3c0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x190#64 0x3c0#64 0x230 (0x1320 - 0x3c0) (0x1320 - 0x190) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xa3c
  sym_branch hcmn
  · have hhs : 2 ^ 64 ≤ (epW0 - 1#64).toNat + 2 := Nat.add_le_add_right (of_decide_eq_true hcmn) 2
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (optEpochResidual_drop_hs m.Block epW0 epW1 epQ2 rOut.key hhs) ?_
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (ha50 rbCur dropPre preVn preInner stVn pa1 sa
        rfl (simd_of_eq hs1)
        (by dsimp +zetaDelta only; generalize dropPre = b; cases b <;> decide)
        (by omega) (by omega))
    dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm
  · have hlt : (epW0 - 1#64).toNat + 2 < 2 ^ 64 :=
      Nat.add_lt_add_right (Nat.lt_of_not_le (of_decide_eq_false hcmn)) 2
    refine reaches_bupd_4th (by sep_frame; exact Entails.rfl)
      (optEpochResidual_prep_dealloc m.Block epW0 epW1 epQ2 rOut.key hlt) ?_
    refine reaches_exists_4th fun epCap => ?_
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun ⟨_, _, _, hep1_nz⟩ => ?_
    sym_steps
    have hdealloc := dealloc_no_refund_ok m epW1 epCap pa1 sa d.deallocSN d.dealloc_ok
    sym_call hdealloc
    have hs2 := simd_stepN (by assumption) hs1
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (ha50 rbCur dropPre preVn preInner stVn pa1 sa
        rfl (simd_of_eq hs2)
        (by dsimp +zetaDelta only; generalize dropPre = b; cases b <;> decide)
        (by omega) (by omega))
    dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm

set_option maxHeartbeats 400000 in
theorem recv_at_74c {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (hrel : RecvRelocFacts F m.Block)
    (h370 : ∀ cur dropPre preVn preInner pa sa,
      RecvAt370 e cur dropPre preVn preInner pa sa)
    (ha50 : ∀ cur dropPre preVn preInner stVn pa sa,
      RecvAta50 e cur dropPre preVn preInner stVn pa sa)
    (cur : MachineRegs) (mp : MsgPreamble)
    (dropPre : Bool) (preVn : Option VersionNegotiationPB)
    (preInner : Option PqRatchetState.Inner)
    (statePb : PqRatchetStatePB V1State) (pb : V1State)
    (sckaMsg : Message spqrPolyApi)
    (st0 : States spqrPolyApi (spqrAuthApi F))
    (rOut : V1Recv spqrPolyApi (spqrAuthApi F))
    (epW0 epW1 : BitVec 64) (epQ2 : BitVec 128)
    (pa sa : Nat)
    (hsp_cur : cur.sp = e.spF)
    (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr)
    (hx27 : cur.x27 = e.spF + 0x790#64)
    (hx26 : cur.x26 = e.spF + 0xef8#64)
    (hx28 : cur.x28 = (if dropPre then 1#64 else 0#64))
    (hx22 : cur.x22 = mp.epoch)
    (hx21 : BitVec.truncate 32 cur.x21 = mp.index)
    (hx24 : cur.x24 = epW0)
    (hx25 : cur.x25 = epW1)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hep_iff : epW0 = vecNoneNicheWord ↔ rOut.key = none)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hpa_need : recvAfterChainFromCost d.chainAddEpochPhys d.chainRecvKeyPhys
      d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys mp statePb rOut ≤ pa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - recvAfterChainFromCost d.chainAddEpochPhys d.chainRecvKeyPhys
        d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys mp statePb rOut)
    (hsa_need : recvAfterChainFromCost d.chainAddEpochSlots d.chainRecvKeySlots
      d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots mp statePb rOut ≤ sa)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - recvAfterChainFromCost d.chainAddEpochSlots d.chainRecvKeySlots
        d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots mp statePb rOut)
    (hcost_max : recvAfterChainFromCost d.chainAddEpochPhys d.chainRecvKeyPhys
      d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys mp statePb rOut ≤ MAX_MALLOC_REQ) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x74c#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
        OptVnWordOwn m.Block (e.spF + 0x160#64) cur.x23 statePb.versionNegotiation ∗
        ptsToUninit (e.spF + 0x190#64) 0x230 ∗
        ptsTo (e.spF + 0x3c0#64) .full (leBytes128 epQ2) ∗
        OptEpochResidualOwn m.Block epW0 epW1 epQ2 rOut.key ∗
        StatesOwn m.Block (e.spF + 0x3d0#64) .full rOut.state ∗
        ptsToUninit (e.spF + 0x770#64) 0x20 ∗
        ChainResultOwn m.Block (e.spF + 0x790#64) .full
          (chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation) ∗
        ptsToUninit (e.spF + 0x7e8#64) (0x1320 - 0x7e8) ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hv_7bc := e.hpl.ven_0x7bc
  have hv_a2c := e.hpl.ven_0xa2c
  have hv_a4c := e.hpl.ven_0xa4c
  obtain ⟨hsn_dealloc, _, hsn_dst, _, _, _, _, _, _, hsn_ae, _⟩ := sn_bounds d
  have hnp_post : !(recvV1Post F K mp statePb).isPanic = true :=
    not_decide_isPanic (hrecv_eq ▸ e.hno_panic)
  let x20Orig := cur.x20
  let vnWord := cur.x23
  change Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x74c#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      PreSlotOwn m.Block e.spF x20Orig dropPre preVn preInner ∗
      OptVnWordOwn m.Block (e.spF + 0x160#64) vnWord statePb.versionNegotiation ∗
      ptsToUninit (e.spF + 0x190#64) 0x230 ∗
      ptsTo (e.spF + 0x3c0#64) .full (leBytes128 epQ2) ∗
      OptEpochResidualOwn m.Block epW0 epW1 epQ2 rOut.key ∗
      StatesOwn m.Block (e.spF + 0x3d0#64) .full rOut.state ∗
      ptsToUninit (e.spF + 0x770#64) 0x20 ∗
      ChainResultOwn m.Block (e.spF + 0x790#64) .full
        (chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation) ∗
      ptsToUninit (e.spF + 0x7e8#64) (0x1320 - 0x7e8) ∗
      ptsToUninit e.sretPtr 0x30 ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre) e.exitPost
  have hx20_0 : cur.x20 = x20Orig := rfl
  have hx23_0 : cur.x23 = vnWord := rfl
  have hcur_eq : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp,
      x19 := e.sretPtr, x20 := x20Orig, x23 := vnWord,
      x24 := epW0, x25 := epW1,
      x26 := (e.rb.sp - 0x1380#64) + 0xef8#64,
      x27 := (e.rb.sp - 0x1380#64) + 0x790#64,
      x28 := if dropPre then 1#64 else 0#64,
      x22 := mp.epoch } := by
    dsimp only [RecvEnv.spF] at hsp_cur hx26 hx27
    cases cur; simp_all
  conv in regsOwn _ => rw [hcur_eq]
  dsimp only [RecvEnv.spF] at *
  rw [recvFrameSavedOwn_eq]
  obtain ⟨h790_nz, h790_al, h790_bnd58⟩ :=
    sp_off_props e.rb.sp 0x1380 0x790 0x58 e.hsp e.hsp_bound
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h1298_nz, h1298_al, h1298_bnd58⟩ :=
    sp_off_props e.rb.sp 0x1380 0x1298 0x58 e.hsp e.hsp_bound
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, h3d0_bnd3a0⟩ :=
    sp_off_props e.rb.sp 0x1380 0x3d0 0x3a0 e.hsp e.hsp_bound
      (by decide) (by decide) (by decide) (by decide) (by decide)
  cases hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
  | error err =>
    dsimp only [recvAfterChainFromCost] at hpa_need hpa_rem hsa_need hsa_rem
    rw [hcf] at hpa_need hpa_rem hsa_need hsa_rem
    dsimp only at hpa_need hpa_rem hsa_need hsa_rem
    have hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err) := by
      rw [hrecv_eq]; exact recvV1Post_chainFrom_err F K hinner hdes hfp hsr hep hcf
    sym_bind_regs rbErr
    exact recv_at_74c_err m d e hrel ha50 rbErr x20Orig vnWord epW0 epW1 epQ2
      dropPre preVn preInner statePb.versionNegotiation rOut err pa sa
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (simd_of_eq hsimd) hrecv_err
      (by omega) (by omega)
  | ok ch0 =>
    dsimp only [recvAfterChainFromCost] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    rw [hcf] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    dsimp only at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    dsimp only [ChainResultOwn]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (chainOwn_unpack_word0 m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) ch0) ?_
    refine reaches_exists_4th fun chW0 => ?_
    refine reaches_exists_4th fun chTail80 => ?_
    refine reaches_exists_4th fun Hch => ?_
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun ⟨_, hchW0_ne, hch80_len, hch_rec⟩ => ?_
    have h798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by bv_omega
    have hx26_3c0 : ((e.rb.sp - 0x1380#64) + 0xef8#64) + 0x3c0#64 = (e.rb.sp - 0x1380#64) + 0x12b8#64 := by bv_omega
    have hx26_3e0 : ((e.rb.sp - 0x1380#64) + 0xef8#64) + 0x3e0#64 = (e.rb.sp - 0x1380#64) + 0x12d8#64 := by bv_omega
    rw [h798, ptsTo_80_split_24_56 (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 0x7b0#64 0x7c0#64 0x7d0#64 0x7e0#64 hch80_len,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x7e8#64 0xb50#64 (0xb50 - 0x7e8) (0x1320 - 0xb50) (0x1320 - 0x7e8),
        split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb68#64 24 (0x1320 - 0xb68) (0x1320 - 0xb50),
        split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 8 24,
        split_uninit_off (e.rb.sp - 0x1380#64) 0xb68#64 0x1298#64 (0x1298 - 0xb68) (0x1320 - 0x1298) (0x1320 - 0xb68),
        split_uninit_off (e.rb.sp - 0x1380#64) 0x1298#64 0x12f0#64 0x58 0x30 (0x1320 - 0x1298),
        split_uninit_off (e.rb.sp - 0x1380#64) 0x1298#64 0x12a0#64 8 80 0x58,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x12a0#64 0x12b0#64 16 64 80,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x12b0#64 0x12b8#64 8 56 64,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x12b8#64 0x12d8#64 32 24 56,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x12d8#64 0x12e8#64 16 8 24]
    rw [← h798, ← hx26_3c0, ← hx26_3e0,
        ← efp_sub_88_eq_spF e, ← efp_sub_80_eq_spF e,
        ← efp_sub_70_eq_spF e, ← efp_sub_38_eq_spF e]
    simp only [sepConj_assoc]
    sym_steps to 0x764
    sym_branch hbeq_ch
    · exfalso
      rw [beq_false_of_ne (add_one_ne_zero_of_ne_niche hchW0_ne)] at hbeq_ch; cases hbeq_ch
    · sym_steps to 0x7a0
      rw [h798, hx26_3c0, hx26_3e0,
          efp_sub_88_eq_spF e, efp_sub_80_eq_spF e,
          efp_sub_70_eq_spF e, efp_sub_38_eq_spF e]
      have hch_fold :
          (ptsTo ((e.rb.sp - 0x1380#64) + 0x1298#64) .full (leBytes64 chW0) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chTail80.take 24) 0)) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x12b0#64) .full
              (leBytes64 (word64OfBytesLE ((chTail80.take 24).drop 16) 0)) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x12b8#64) .full
              (leBytes128 (word128OfBytesLE (chTail80.drop 24) 0) ++
               leBytes128 (word128OfBytesLE (chTail80.drop 24) 16)) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x12d8#64) .full (leBytes128 (word128OfBytesLE (chTail80.drop 24) 32)) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x12e8#64) .full (leBytes64 (word64OfBytesLE (chTail80.drop 24) 48)) ∗
            Hch) ⊢
          ChainOwn m.Block ((e.rb.sp - 0x1380#64) + 0x1298#64) .full ch0 := by
        rw [ptsTo_pair128]
        have ha12c8 : ((e.rb.sp - 0x1380#64) + 0x12b8#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x12c8#64 := by bv_omega
        rw [ha12c8]
        have hsplit := ptsTo_80_split_24_56 (e.rb.sp - 0x1380#64) 0x12a0#64 0x12b0#64 0x12b8#64 0x12c8#64 0x12d8#64 0x12e8#64 hch80_len
        have ha_dst8 : ((e.rb.sp - 0x1380#64) + 0x1298#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x12a0#64 := by bv_omega
        refine Entails.trans ?_ (hch_rec ((e.rb.sp - 0x1380#64) + 0x1298#64) h1298_bnd58)
        dsimp only [ptsToU64]
        rw [ha_dst8, hsplit]
        sep_perm
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hch_fold ?_
      refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b0#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7c0#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7d0#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7e0#64) 8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb50#64) 16 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0xb60#64) 8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb60#64 16 8 24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0xb50#64 0xb68#64 24 (0x1298 - 0xb68) (0x1298 - 0xb50)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7e8#64 0xb50#64 (0xb50 - 0x7e8) (0x1298 - 0xb50) (0x1298 - 0x7e8)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7d0#64 0x7e0#64 16 8 24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7c0#64 0x7d0#64 16 24 40
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7b0#64 0x7c0#64 16 40 56
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x7a8#64 16 8 24
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 24 32
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 32 56 88
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7e8#64 88 (0x1298 - 0x7e8) (0x1298 - 0x790)
        (by sep_frame; exact Entails.rfl) ?_
      cases hkey : rOut.key with
      | none =>
        have hep_niche : epW0 = vecNoneNicheWord := hep_iff.mpr hkey
        subst hep_niche
        dsimp only [OptEpochResidualOwn]
        rw [hkey] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
        dsimp only at hpa_need hpa_rem hsa_need hsa_rem hcost_max
        simp only [Nat.zero_add] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
        refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x3c0#64) 16 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x190#64 0x3c0#64 0x230 0x10 0x240
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x790#64 0x20 (0x1298 - 0x790) (0x1298 - 0x770)
          (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x7c0
        sym_bind_regs rbCur
        refine Reaches.mono_pre ?_
          (recv_at_7c0 m d e hrel h370 ha50 rbCur mp dropPre preVn preInner statePb pb
            sckaMsg st0 rOut ch0 ch0 pa sa
            rfl rfl rfl rfl rfl (by simpa using hx21) (simd_of_eq hsimd)
            hinner hdes hfp hsr hep hcf (by simp [hkey]) hrecv_eq
            hpa_need hpa_rem hsa_need hsa_rem hcost_max)
        dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm
      | some es =>
        have hep_ne : epW0 ≠ vecNoneNicheWord := fun h => by
          rw [hep_iff] at h; rw [h] at hkey; cases hkey
        obtain ⟨ch1, hch1_ok⟩ := recvV1Post_addEpoch_ok F K hnp_post hinner hdes hfp hsr hep hcf hkey
        rw [hkey] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
        dsimp only at hpa_need hpa_rem hsa_need hsa_rem hcost_max
        rw [hch1_ok] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
        dsimp only at hpa_need hpa_rem hsa_need hsa_rem hcost_max
        rw [split_uninit_off (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 (0x1298 - 0x7b0) (0x1298 - 0x790)]
        simp only [sepConj_assoc]
        sym_branch hbeq_ep
        · exfalso
          rw [beq_false_of_ne (add_one_ne_zero_of_ne_niche hep_ne)] at hbeq_ep; cases hbeq_ep
        · sym_steps
          rw [efp_sub_88_eq_spF e]
          have h790_bnd20 : ((e.rb.sp - 0x1380#64) + 0x790#64).toNat + 0x20 ≤ 2 ^ 64 := by omega
          have ha798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by bv_omega
          have ha7a0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x7a0#64 := by bv_omega
          have hespack :
              (ptsTo ((e.rb.sp - 0x1380#64) + 0x790#64) .full (leBytes64 epW0) ∗
                ptsTo ((e.rb.sp - 0x1380#64) + 0x798#64) .full (leBytes64 epW1) ∗
                ptsTo ((e.rb.sp - 0x1380#64) + 0x7a0#64) .full (leBytes128 epQ2) ∗
                OptEpochResidualOwn m.Block epW0 epW1 epQ2 (some es)) ⊢
              EpochSecretOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) .full es := by
            rw [← ha798, ← ha7a0]
            exact optEpochResidual_repack_some m.Block ((e.rb.sp - 0x1380#64) + 0x790#64) epW0 epW1 epQ2 es h790_bnd20
          refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hespack ?_
          refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x3c0#64) 16 (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x190#64 0x3c0#64 0x230 0x10 0x240
            (by sep_frame; exact Entails.rfl) ?_
          have hae := d.chain_add_epoch_ok
            ((e.rb.sp - 0x1380#64) + 0x1298#64) ((e.rb.sp - 0x1380#64) + 0x790#64)
            ch0 ch1 es pa sa
          sym_call hae
          have hs_ae := simd_stepN (by assumption) hsimd
          refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
          refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 (0x1298 - 0x7b0) (0x1298 - 0x790)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x790#64 0x20 (0x1298 - 0x790) (0x1298 - 0x770)
            (by sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rbCur
          refine Reaches.mono_pre ?_
            (recv_at_7c0 m d e hrel h370 ha50 rbCur mp dropPre preVn preInner statePb pb
              sckaMsg st0 rOut ch0 ch1 pa1 sa1
              rfl rfl rfl rfl rfl (by simpa using hx21) (simd_of_eq hs_ae)
              hinner hdes hfp hsr hep hcf (by simp [hkey, hch1_ok]) hrecv_eq
              (budget_step_need hpa_need hpa1) (budget_step_rem hpa_rem hpa1)
              (budget_step_need hsa_need hsa1) (budget_step_rem hsa_rem hsa1)
              (Nat.le_trans (Nat.le_add_left _ _) hcost_max))
          dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiV1Chain
