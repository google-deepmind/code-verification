/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.TopApiV1States
import LibsignalBinary.Proofs.Spqr.InitApiInner

/-!
# SPQR v1.6.0 `spqr::recv` V1 Core Entry (`+0x604`, `TopApiV1`)

Proves `recv_at_604` (`RecvAt604`): verifies `Message::deserialize` at `+0x604..+0x618`, restores
`SpqrByteVecOwn` on `msgVecPtr`, verifies the `.error` cleanup path (`+0x814..+0x840` ->
`drop_pb_inner` -> `RecvAt9cc`) and the overlapping `48`-byte `MessageOwn` copy (`+0x628..+0x668`),
and hands off to `TopApiV1States.recv_at_66c` in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_comm sepConj_mono
)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem VersionNegotiationPB PqRatchetState V1State Message
  MsgPreamble PqRatchetStatePB
  spqrPolyApi spqrDeps spqrHkdfWith recv
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  MessageOwnCt1AckByte MessageDeserializeOutOwnCt1AckByte
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound bytes_split_16 bytes_eq_leBytes64
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq sp_off_props)
open LibsignalBinary.Proofs.Spqr.InitApiInner (
  split_uninit_off simd_stepN reaches_unpack_budget_4th reaches_unpack_drop_4th
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  RecvFrameSavedOwn MessageDeserializeOutOwn
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed recvV1CoreCost
  messageDeserializeCt1AckByteSpec_frameX16 messageDeserializeCt1AckByteSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvRelocFacts PreSlotOwn
  recvV1Post recvV1PhysNeed recvV1SlotsNeed
  RecvAt370 RecvAt9cc RecvAta50 RecvAt604
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (messageOwnCt1AckByte_unpack_tag_tail39)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (
  recvV1Post_msgDeser_err pack_recvResult_err_full
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Encode (
  reaches_entails_4th reaches_focus_4th reaches_exists_4th reaches_pure_head_4th
  reaches_reloc_at reaches_materialize_at
  reaches_forget_4th reaches_forget_u64_4th reaches_merge_uninit_4th
  RecvFrameRegsSaved spF_align16 recvFrameSavedOwn_eq simd_of_eq sn_bounds
  ptsTo_24_split_16_8 ptsTo_24_split_16_8_ptr
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Finish (budget_step_need budget_step_rem)
open LibsignalBinary.Proofs.Spqr.TopApiV1StatesRecv (recvAfterDeserCost)
open LibsignalBinary.Proofs.Spqr.TopApiV1States (recv_at_66c)

attribute [local simp]
  messageDeserializeCt1AckByteSpec_frameX16 messageDeserializeCt1AckByteSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  word128OfBytesLE_leBytes128

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvResultOwn recv
  PreSlotOwn OptVersionNegotiationPBOwn OptChainPBOwn
  V1StatePBOwn MessageOwnCt1AckByte SpqrByteVecOwn

/-! ## 1. Overlapping `39`-Byte `MessageOwn` Payload Decomposition Helpers -/

private theorem tag_cmp_ff_false {tag : BitVec 8} (hne : tag ≠ 0xff#8) :
    (BitVec.zeroExtend 32 tag == 0xff#32) = false := by
  apply beq_false_of_ne; revert hne; bv_omega

private theorem leBytes128_word128_eq {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have hs := bytes_split_16 (bs := bs) (by rw [h])
  have hnil : bs.drop 16 = [] := List.drop_eq_nil_of_le (by rw [h])
  rw [hnil, List.append_nil] at hs
  exact hs.symm

private theorem ptsTo_39_split_exists (b : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 39) :
    ∃ (b15a b1 b15b b8end : List (BitVec 8)),
      b15a.length = 15 ∧ b1.length = 1 ∧ b15b.length = 15 ∧ b8end.length = 8 ∧
      bs = b15a ++ ((b1 ++ b15b) ++ b8end) ∧
      ptsTo (b + 0x799#64) .full bs =
        (ptsTo (b + 0x799#64) .full b15a ∗
         ptsTo (b + 0x7a8#64) .full (b1 ++ b15b) ∗
         ptsTo (b + 0x7b8#64) .full b8end) := by
  let b15a := bs.take 15
  let b1 := (bs.drop 15).take 1
  let b15b := (bs.drop 16).take 15
  let b8end := bs.drop 31
  have hl15a : b15a.length = 15 := by simp [b15a, h]
  have hl1 : b1.length = 1 := by simp [b1, h]
  have hl15b : b15b.length = 15 := by simp [b15b, h]
  have hl8 : b8end.length = 8 := by simp [b8end, h]
  have hbs : bs = b15a ++ ((b1 ++ b15b) ++ b8end) := by
    dsimp only [b15a, b1, b15b, b8end]
    have hd16 : (bs.drop 15).drop 1 = bs.drop 16 := by rw [List.drop_drop]
    have hd31 : (bs.drop 16).drop 15 = bs.drop 31 := by rw [List.drop_drop]
    rw [List.append_assoc, ← hd31, List.take_append_drop 15 (bs.drop 16),
        ← hd16, List.take_append_drop 1 (bs.drop 15), List.take_append_drop 15 bs]
  refine ⟨b15a, b1, b15b, b8end, hl15a, hl1, hl15b, hl8, hbs, ?_⟩
  have ha1 : (b + 0x799#64) + 15#64 = b + 0x7a8#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : (b + 0x7a8#64) + 16#64 = b + 0x7b8#64 := by rw [BitVec.add_assoc]; rfl
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp [hl15a, hl1, hl15b, hl8]), hl15a, ha1,
      ptsTo_append (by simp [hl1, hl15b, hl8]),
      (by simp [hl1, hl15b] : (b1 ++ b15b).length = 16), ha2]

private theorem ptsTo_reassoc_15_1_15 (b o0 o15 o16 : BitVec 64)
    {b15a b1 b15b : List (BitVec 8)}
    (ha : b15a.length = 15) (h1 : b1.length = 1) (hb : b15b.length = 15)
    (ho15 : o0 + 15#64 = o15 := by rfl) (ho16 : o15 + 1#64 = o16 := by rfl) :
    (ptsTo (b + o0) .full b15a ∗ ptsTo (b + o15) .full (b1 ++ b15b)) =
      (ptsTo (b + o0) .full (b15a ++ b1) ∗ ptsTo (b + o16) .full b15b) := by
  have hp1 : (b + o15) + 1#64 = b + o16 := by subst ho16; rw [BitVec.add_assoc]
  have hp2 : (b + o0) + 15#64 = b + o15 := by subst ho15; rw [BitVec.add_assoc]
  rw [ptsTo_append (by simp [h1, hb]), h1, hp1, ← sepConj_assoc]
  conv_rhs => rw [ptsTo_append (by simp [ha, h1]), ha, hp2]

private theorem ptsTo_39_fold_dst (b : BitVec 64)
    {bs b15a b1 b15b b8end : List (BitVec 8)}
    (hbs_eq : bs = b15a ++ ((b1 ++ b15b) ++ b8end))
    (ha : b15a.length = 15) (h1 : b1.length = 1) (hb : b15b.length = 15) (h8 : b8end.length = 8) :
    (ptsTo (b + 0x379#64) .full b15a ∗
      ptsTo (b + 0x388#64) .full (b1 ++ b15b) ∗
      ptsTo (b + 0x398#64) .full b8end) =
    ptsTo (b + 0x379#64) .full bs := by
  have hp1 : (b + 0x379#64) + 15#64 = b + 0x388#64 := by rw [BitVec.add_assoc]; rfl
  have hp2 : (b + 0x388#64) + 16#64 = b + 0x398#64 := by rw [BitVec.add_assoc]; rfl
  conv_rhs =>
    rw [hbs_eq, ptsTo_append (by simp [ha, h1, hb, h8]), ha, hp1,
        ptsTo_append (by simp [h1, hb, h8]),
        (by simp [h1, hb] : (b1 ++ b15b).length = 16), hp2]

/-! ## 2. Machine-Code Verification of `+0x604` (`recv_at_604`) -/

set_option maxHeartbeats 400000 in
private theorem recv_at_604_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h9cc : ∀ cur dropPre preVn preInner stVn stChain pa sa,
      RecvAt9cc e cur dropPre preVn preInner stVn stChain pa sa)
    (cur : MachineRegs) (x20Orig : BitVec 64) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (statePb : PqRatchetStatePB V1State) (pb : V1State)
    (err : CryptoVerification.LibsignalSpqrV1.Error) (pa1 sa1 : Nat)
    (hsp_cur : cur.sp = e.rb.sp - 0x1380#64) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx20 : cur.x20 = x20Orig)
    (hx25 : cur.x25 = (e.rb.sp - 0x1380#64) + 0x160#64)
    (hx26 : cur.x26 = (if dropPre then 1#64 else 0#64)) (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa1)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa1) :
    let spF := e.rb.sp - 0x1380#64
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x61c#64)
      (ctx ∗ regsOwn cur ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVersionNegotiationPBOwn m.Block (spF + 0x160#64) .full statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (spF + 0x190#64) .full statePb.chain ∗
        V1StatePBOwn m.Block (spF + 0x1e0#64) .full pb ∗
        ptsToUninit (spF + 0x2c0#64) 0x4d0 ∗
        MessageDeserializeOutOwn (spF + 0x790#64) .full (.error err) ∗
        ptsToUninit (spF + 0x7c0#64) (0x1320 - 0x7c0) ∗
        ptsToUninit e.sretPtr 0x30 ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa1 sa1 ∗ e.extraPre)
      e.exitPost := by
  intro spF
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hv_83c := e.hpl.ven_0x83c
  obtain ⟨_, _, _, _, hsn_dpb, _⟩ := sn_bounds d
  dsimp only [spF] at *
  have hcur : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr, x20 := x20Orig,
      x25 := (e.rb.sp - 0x1380#64) + 0x160#64,
      x26 := if dropPre then 1#64 else 0#64 } := by cases cur; simp_all
  conv in regsOwn _ => rw [hcur]
  obtain ⟨_, _, h790_bnd30⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x30 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h1e0_nz, h1e0_al, h1e0_bnde0⟩ := sp_off_props e.rb.sp 0x1380 0x1e0 0xe0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine reaches_focus_4th
    (P := MessageDeserializeOutOwn ((e.rb.sp - 0x1380#64) + 0x790#64) .full (.error err))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [MessageDeserializeOutOwn]
  refine reaches_exists_4th fun p0 => ?_
  refine reaches_exists_4th fun p1 => ?_
  refine reaches_exists_4th fun p2 => ?_
  simp only [sepConj_assoc]
  refine reaches_pure_head_4th fun ⟨_, hp0, hp1, hp2⟩ => ?_
  have h798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
    rw [BitVec.add_assoc]; rfl
  have h799 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 9#64 = (e.rb.sp - 0x1380#64) + 0x799#64 := by
    rw [BitVec.add_assoc]; rfl
  have h7a0 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x10#64 = (e.rb.sp - 0x1380#64) + 0x7a0#64 := by
    rw [BitVec.add_assoc]; rfl
  have h7b8 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x28#64 = (e.rb.sp - 0x1380#64) + 0x7b8#64 := by
    rw [BitVec.add_assoc]; rfl
  have hx9_e7 : ((e.rb.sp - 0x1380#64) + 0x2c0#64) + 0xe7#64 = (e.rb.sp - 0x1380#64) + 0x3a7#64 := by
    rw [BitVec.add_assoc]; rfl
  have hx9_f7 : ((e.rb.sp - 0x1380#64) + 0x2c0#64) + 0xf7#64 = (e.rb.sp - 0x1380#64) + 0x3b7#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h798, h799, h7a0, h7b8]
  have h7a0_bnd24 : ((e.rb.sp - 0x1380#64) + 0x7a0#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [← h7a0]; exact add_ofNat_bound (n1 := 16) (n2 := 24) (by omega)
  refine reaches_reloc_at (by sep_frame; exact Entails.rfl)
    (hrel.reloc_err err) h7a0_bnd24 fun errBs Herr herr_len herr_rec => ?_
  rw [ptsTo_24_split_16_8 (e.rb.sp - 0x1380#64) 0x7a0#64 0x7b0#64 herr_len,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x2c0#64 0x3a7#64 0xe7 (0x790 - 0x3a7) 0x4d0,
      split_uninit_off (e.rb.sp - 0x1380#64) 0x3a7#64 0x3b7#64 16 (0x790 - 0x3b7) (0x790 - 0x3a7),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x3b7#64 0x3bf#64 8 (0x790 - 0x3bf) (0x790 - 0x3b7)]
  have hsret_split : ptsToUninit e.sretPtr 0x30 =
      (ptsToUninit e.sretPtr 8 ∗ ptsToUninit (e.sretPtr + 8#64) 16 ∗
       ptsToUninit (e.sretPtr + 0x18#64) 8 ∗ ptsToUninit (e.sretPtr + 0x20#64) 16) := by
    have h1 := ptsToUninit_add (addr := e.sretPtr) (m := 8) (n := 40) (by decide)
    have h2 := ptsToUninit_add (addr := e.sretPtr + 8#64) (m := 16) (n := 24) (by decide)
    have h3 := ptsToUninit_add (addr := e.sretPtr + 0x18#64) (m := 8) (n := 16) (by decide)
    have ha1 : (e.sretPtr + 8#64) + 16#64 = e.sretPtr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1, h2, ha1, h3, ha2]
  rw [hsret_split, ← hx9_e7, ← hx9_f7]
  simp only [sepConj_assoc]
  sym_steps
  rw [hx9_e7, hx9_f7]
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
    have ha18 : e.sretPtr + 0x18#64 = (e.sretPtr + 8#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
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
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x3a7#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x3b7#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x790#64) 8 (by sep_frame; exact Entails.rfl) ?_ hp0
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 1
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_ (by rfl)
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x799#64) 7 (by sep_frame; exact Entails.rfl) ?_ hp1
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a0#64) 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b0#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b8#64) 8 (by sep_frame; exact Entails.rfl) ?_ hp2
  have hdpb := d.drop_pb_inner_ok ((e.rb.sp - 0x1380#64) + 0x1e0#64) pb pa1 sa1
  sym_call hdpb
  have hs2 := simd_stepN (by assumption) hsimd
  refine reaches_unpack_drop_4th fun pa2 hpa2 => ?_
  simp only [sepConj_assoc]
  sym_steps to 0x9cc
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7b0#64 0x7b8#64 8 8 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7a0#64 0x7b0#64 16 16 32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x799#64 1 7 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 8 16 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7a0#64 16 32 0x30 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7c0#64 0x30 (0x1320 - 0x7c0) (0x1320 - 0x790) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3b7#64 0x3bf#64 8 (0x790 - 0x3bf) (0x790 - 0x3b7) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3a7#64 0x3b7#64 16 (0x790 - 0x3b7) (0x790 - 0x3a7) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x2c0#64 0x3a7#64 0xe7 (0x790 - 0x3a7) 0x4d0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x2c0#64 0x790#64 0x4d0 (0x1320 - 0x790) (0x1320 - 0x2c0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1e0#64 0x2c0#64 0xe0 (0x1320 - 0x2c0) (0x1320 - 0x1e0) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbCur
  refine Reaches.mono_pre ?_
    (h9cc rbCur dropPre preVn preInner statePb.versionNegotiation statePb.chain pa2 sa1
      rfl (simd_of_eq hs2) rfl (by omega) (by omega))
  dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm

set_option maxHeartbeats 400000 in
theorem recv_at_604 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d)
    (hrel : RecvRelocFacts F m.Block)
    (h370 : ∀ cur dropPre preVn preInner pa sa,
      RecvAt370 e cur dropPre preVn preInner pa sa)
    (h9cc : ∀ cur dropPre preVn preInner stVn stChain pa sa,
      RecvAt9cc e cur dropPre preVn preInner stVn stChain pa sa)
    (ha50 : ∀ cur dropPre preVn preInner stVn pa sa,
      RecvAta50 e cur dropPre preVn preInner stVn pa sa)
    (cur : MachineRegs) (mp : MsgPreamble) (remPtr : BitVec 64) (msgRest : SepProp)
    (dropPre : Bool) (preVn : Option VersionNegotiationPB)
    (preInner : Option PqRatchetState.Inner)
    (statePb : PqRatchetStatePB V1State) (pb : V1State)
    (pa sa : Nat) :
    RecvAt604 e cur mp remPtr msgRest dropPre preVn preInner statePb pb pa sa := by
  intro hsp_cur hx29 hx19 hx27 hx22 hx21 hx24 hx23 hx26 hsimd
    hrem_lt61 hrem_ptr hinner hrecv_eq
    hphys_need hphys_rem hslots_need hslots_rem hpa_max hrepack_msg
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hv_618 := e.hpl.ven_0x618; have hv_83c := e.hpl.ven_0x83c
  obtain ⟨_, _, _, _, hsn_dpb, _, _, _, _, _, _, _, _, hsn_md⟩ := sn_bounds d
  have hrem_lt63 : mp.remaining.length < 2 ^ 63 := by omega
  dsimp only [recvV1PhysNeed, recvV1SlotsNeed, recvV1CoreCost] at hphys_need hphys_rem hslots_need hslots_rem
  rw [hinner] at hphys_need hphys_rem hslots_need hslots_rem
  dsimp only at hphys_need hphys_rem hslots_need hslots_rem
  let x20Orig := cur.x20
  change Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x604#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      PreSlotOwn m.Block e.spF x20Orig dropPre preVn preInner ∗
      OptVersionNegotiationPBOwn m.Block (e.spF + 0x160#64) .full statePb.versionNegotiation ∗
      OptChainPBOwn m.Block (e.spF + 0x190#64) .full statePb.chain ∗
      V1StatePBOwn m.Block (e.spF + 0x1e0#64) .full pb ∗
      ptsToUninit (e.spF + 0x2c0#64) (0x1320 - 0x2c0) ∗
      ptsToUninit e.sretPtr 0x30 ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      ptsTo remPtr e.dqMsg mp.remaining ∗
      msgRest ∗
      m.Heap pa sa ∗ e.extraPre) e.exitPost
  have hx20_0 : cur.x20 = x20Orig := rfl
  have hcur_eq : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp,
      x19 := e.sretPtr, x20 := x20Orig,
      x22 := mp.epoch, x23 := BitVec.ofNat 64 mp.remaining.length,
      x24 := remPtr, x26 := if dropPre then 1#64 else 0#64,
      x27 := (e.rb.sp - 0x1380#64) + 0x790#64 } := by
    dsimp only [RecvEnv.spF] at hsp_cur hx27
    cases cur; simp_all
  conv in regsOwn _ => rw [hcur_eq]
  dsimp only [RecvEnv.spF] at *
  rw [recvFrameSavedOwn_eq]
  obtain ⟨h790_nz, h790_al, h790_bnd30⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x30 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h1e0_al, h1e0_bnde0⟩ := sp_off_props e.rb.sp 0x1380 0x1e0 0xe0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, h370_bnd30⟩ := sp_off_props e.rb.sp 0x1380 0x370 0x30 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [split_uninit_off (e.rb.sp - 0x1380#64) 0x2c0#64 0x790#64 0x4d0 (0x1320 - 0x790) (0x1320 - 0x2c0),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x790#64 0x7c0#64 0x30 (0x1320 - 0x7c0) (0x1320 - 0x790)]
  simp only [sepConj_assoc]
  sym_steps
  have hmd_call := d.msg_deserialize_ok
    ((e.rb.sp - 0x1380#64) + 0x790#64) remPtr e.dqMsg mp.epoch mp.remaining pa sa
  sym_call hmd_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hrepack_msg ?_
  cases hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining with
  | error err =>
    rw [hdes] at hphys_need hphys_rem hslots_need hslots_rem
    dsimp only at hphys_need hphys_rem hslots_need hslots_rem
    have hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err) := by
      rw [hrecv_eq]; exact recvV1Post_msgDeser_err F K hinner hdes
    sym_bind_regs rbErr
    refine Reaches.mono_pre ?_
      (recv_at_604_err m d e hrel h9cc rbErr x20Orig dropPre preVn preInner
        statePb pb err pa1 sa1 rfl rfl rfl rfl rfl rfl (simd_of_eq hs1) hrecv_err
        (by omega) (by omega))
    have hm_err :
        MessageDeserializeOutOwnCt1AckByte ((e.rb.sp - 0x1380#64) + 0x790#64) .full (.error err) =
        MessageDeserializeOutOwn ((e.rb.sp - 0x1380#64) + 0x790#64) .full (.error err) := rfl
    rw [hm_err]; sep_perm
  | ok sckaMsg =>
    rw [hdes] at hphys_need hphys_rem hslots_need hslots_rem
    dsimp only at hphys_need hphys_rem hslots_need hslots_rem
    have hcost_max : recvAfterDeserCost K d.statesFromPbPhys d.statesRecvPhys d.chainFromPhys
        d.chainAddEpochPhys d.chainRecvKeyPhys d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys
        mp statePb pb sckaMsg ≤ MAX_MALLOC_REQ :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hphys_need hpa_max)
    dsimp only [MessageDeserializeOutOwnCt1AckByte]
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (messageOwnCt1AckByte_unpack_tag_tail39 ((e.rb.sp - 0x1380#64) + 0x790#64) sckaMsg) ?_
    refine reaches_exists_4th fun msgTag => ?_
    refine reaches_exists_4th fun tail39 => ?_
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun ⟨_, htag_ne, htail39, hmsg_rec⟩ => ?_
    have h798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by
      rw [BitVec.add_assoc]; rfl
    have h799 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 9#64 = (e.rb.sp - 0x1380#64) + 0x799#64 := by
      rw [BitVec.add_assoc]; rfl
    have hx27_18 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 0x18#64 = (e.rb.sp - 0x1380#64) + 0x7a8#64 := by
      rw [BitVec.add_assoc]; rfl
    have hx10_ef : ((e.rb.sp - 0x1380#64) + 0x2c0#64) + 0xef#64 = (e.rb.sp - 0x1380#64) + 0x3af#64 := by
      rw [BitVec.add_assoc]; rfl
    have hx10_b9 : ((e.rb.sp - 0x1380#64) + 0x2c0#64) + 0xb9#64 = (e.rb.sp - 0x1380#64) + 0x379#64 := by
      rw [BitVec.add_assoc]; rfl
    have hx10_c8 : ((e.rb.sp - 0x1380#64) + 0x2c0#64) + 0xc8#64 = (e.rb.sp - 0x1380#64) + 0x388#64 := by
      rw [BitVec.add_assoc]; rfl
    obtain ⟨b15a, b1, b15b, b8end, hl15a, hl1, hl15b, hl8, htail_eq, h39_split⟩ :=
      ptsTo_39_split_exists (e.rb.sp - 0x1380#64) htail39
    rw [h798, h799, h39_split]
    have hl_q0 : (b1 ++ b15b).length = 16 := by simp [hl1, hl15b]
    have hl_q1 : (b15a ++ b1).length = 16 := by simp [hl15a, hl1]
    rw [split_uninit_off (e.rb.sp - 0x1380#64) 0x2c0#64 0x370#64 0xb0 (0x790 - 0x370) 0x4d0,
        split_uninit_off (e.rb.sp - 0x1380#64) 0x370#64 0x378#64 8 (0x790 - 0x378) (0x790 - 0x370),
        split_uninit_off (e.rb.sp - 0x1380#64) 0x378#64 0x379#64 1 (0x790 - 0x379) (0x790 - 0x378),
        split_uninit_off (e.rb.sp - 0x1380#64) 0x379#64 0x389#64 16 (0x790 - 0x389) (0x790 - 0x379),
        split_uninit_off (e.rb.sp - 0x1380#64) 0x389#64 0x398#64 15 (0x790 - 0x398) (0x790 - 0x389),
        split_uninit_off (e.rb.sp - 0x1380#64) 0x398#64 0x3a0#64 8 (0x790 - 0x3a0) (0x790 - 0x398),
        split_uninit_off (e.rb.sp - 0x1380#64) 0x3a0#64 0x3af#64 15 (0x790 - 0x3af) (0x790 - 0x3a0),
        split_uninit_off (e.rb.sp - 0x1380#64) 0x3af#64 0x3bf#64 16 (0x790 - 0x3bf) (0x790 - 0x3af)]
    simp only [sepConj_assoc]
    sym_steps to 0x624
    sym_branch hbeq_ff
    · exfalso
      change (BitVec.zeroExtend 32 msgTag == 0xff#32) = true at hbeq_ff
      rw [tag_cmp_ff_false htag_ne] at hbeq_ff; cases hbeq_ff
    · rw [← hx27_18]
      sym_steps to 0x62c
      rw [hx27_18]
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (Entails.of_eq (ptsTo_reassoc_15_1_15 (e.rb.sp - 0x1380#64) 0x799#64 0x7a8#64 0x7a9#64 hl15a hl1 hl15b)) ?_
      rw [← h799, ← hx10_ef]
      simp only [sepConj_assoc]
      sym_steps to 0x64c
      rw [h799, hx10_ef, leBytes128_word128_eq hl_q0]
      have h3af_split : ptsTo ((e.rb.sp - 0x1380#64) + 0x3af#64) .full (b1 ++ b15b) =
          (ptsTo ((e.rb.sp - 0x1380#64) + 0x3af#64) .full b1 ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0x3b0#64) .full b15b) := by
        have hp : ((e.rb.sp - 0x1380#64) + 0x3af#64) + 1#64 = (e.rb.sp - 0x1380#64) + 0x3b0#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [ptsTo_append (by simp [hl1, hl15b]), hl1, hp]
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq h3af_split) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x3af#64) 1 (by sep_frame; exact Entails.rfl) ?_ hl1
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3a0#64 0x3af#64 15 1 16
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x654
      rw [leBytes128_word128_eq hl_q1]
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
        (Entails.of_eq (ptsTo_reassoc_15_1_15 (e.rb.sp - 0x1380#64) 0x3a0#64 0x3af#64 0x3b0#64 hl15a hl1 hl15b).symm) ?_
      rw [← hx10_ef, ← hx10_b9]
      simp only [sepConj_assoc]
      sym_steps to 0x668
      rw [hx10_ef, hx10_b9, leBytes128_word128_eq hl_q1, ← bytes_eq_leBytes64 hl8]
      have h379_split : ptsTo ((e.rb.sp - 0x1380#64) + 0x379#64) .full (b15a ++ b1) =
          (ptsTo ((e.rb.sp - 0x1380#64) + 0x379#64) .full b15a ∗
           ptsTo ((e.rb.sp - 0x1380#64) + 0x388#64) .full b1) := by
        have hp : ((e.rb.sp - 0x1380#64) + 0x379#64) + 15#64 = (e.rb.sp - 0x1380#64) + 0x388#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [ptsTo_append (by simp [hl15a, hl1]), hl15a, hp]
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) (Entails.of_eq h379_split) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x388#64) 1 (by sep_frame; exact Entails.rfl) ?_ hl1
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x388#64 0x389#64 1 15 16
        (by sep_frame; exact Entails.rfl) ?_
      rw [← hx10_c8]
      sym_steps
      rw [hx10_c8, leBytes128_word128_eq hl_q0]
      have hmsg_fold :
          (ptsTo ((e.rb.sp - 0x1380#64) + 0x370#64) .full (leBytes64 sckaMsg.epoch) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x378#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 msgTag)] ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x379#64) .full b15a ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x388#64) .full (b1 ++ b15b) ∗
            ptsTo ((e.rb.sp - 0x1380#64) + 0x398#64) .full b8end) ⊢
          MessageOwnCt1AckByte ((e.rb.sp - 0x1380#64) + 0x370#64) .full sckaMsg := by
        have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 msgTag) = msgTag := by ext i hi; simp
        have ha378 : ((e.rb.sp - 0x1380#64) + 0x370#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x378#64 := by
          rw [BitVec.add_assoc]; rfl
        have ha379 : ((e.rb.sp - 0x1380#64) + 0x370#64) + 9#64 = (e.rb.sp - 0x1380#64) + 0x379#64 := by
          rw [BitVec.add_assoc]; rfl
        dsimp only [ptsToU64, ptsToU8] at hmsg_rec
        rw [htr8, ptsTo_39_fold_dst (e.rb.sp - 0x1380#64) htail_eq hl15a hl1 hl15b hl8, ← ha378, ← ha379]
        exact hmsg_rec ((e.rb.sp - 0x1380#64) + 0x370#64) h370_bnd30
      refine reaches_entails_4th (by sep_frame; exact Entails.rfl) hmsg_fold ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x3a0#64) 15 (by sep_frame; exact Entails.rfl) ?_ hl15a
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x3af#64) 16 (by sep_frame; exact Entails.rfl) ?_ hl_q0
      refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 1
        (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_ (by rfl)
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x799#64) 16 (by sep_frame; exact Entails.rfl) ?_ hl_q1
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a9#64) 15 (by sep_frame; exact Entails.rfl) ?_ hl15b
      refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7b8#64) 8 (by sep_frame; exact Entails.rfl) ?_ hl8
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7a9#64 0x7b8#64 15 8 23
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x799#64 0x7a9#64 16 23 39
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x798#64 0x799#64 1 39 40
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 40 0x30
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7c0#64 0x30 (0x1320 - 0x7c0) (0x1320 - 0x790)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3af#64 0x3bf#64 16 (0x790 - 0x3bf) (0x790 - 0x3af)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3a0#64 0x3af#64 15 (0x790 - 0x3af) (0x790 - 0x3a0)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3a0#64 0x790#64 (0x790 - 0x3a0) (0x1320 - 0x790) (0x1320 - 0x3a0)
        (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur
      refine Reaches.mono_pre ?_
        (recv_at_66c m d e hrel h370 h9cc ha50 rbCur x20Orig mp dropPre preVn preInner
          statePb pb sckaMsg pa1 sa1
          rfl rfl rfl rfl rfl rfl (by simpa using hx21) rfl rfl rfl rfl
          (simd_of_eq hs1) hinner hdes hrecv_eq
          (budget_step_need hphys_need hpa1) (budget_step_rem hphys_rem hpa1)
          (budget_step_need hslots_need hsa1) (budget_step_rem hslots_rem hsa1)
          hcost_max)
      sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiV1
