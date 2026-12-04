/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiV1Encode -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.InitApiInner

/-!
# SPQR v1.6.0 `spqr::recv` V1 `Chain::recv_key`, `into_pb`, & Error Cleanup (`+0x7c0 .. +0xa84`)

Verifies `spqr::recv` at `+0x7c0` and `+0xa70`: invokes `Chain::recv_key`, handles the error
branch (`+0x7f4..+0x810`: `RecvResultOwn` write, `drop_chain`, `drop_states`, and jump to
`RecvAta50`), runs `States::into_pb` + `Chain::into_pb` (`+0xa70..+0xa84`), and dispatches to
`TopApiV1Encode.recv_at_a88` in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1Finish

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs emp
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsToUninit_add sepConj_assoc sepConj_mono
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chain VersionNegotiationPB PqRatchetState V1State States Message
  MsgPreamble PqRatchetStatePB SpqrApiResult SpqrApiError V1Recv
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  pbToPqRatchetState chainFrom recv
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ByteVecResultOwn ChainOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30
  statesIntoPbSpec_frameX16 statesIntoPbSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrRecvAtom RecvResultOwn
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq sp_off_props)
open LibsignalBinary.Proofs.Spqr.InitApiInner (
  split_uninit_off simd_stepN reaches_unpack_budget_4th reaches_unpack_drop_4th
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  RecvFrameSavedOwn ChainRecvKeyPostOwn
  chainRecvKeySpec_frameX16 chainRecvKeySpec_frameX30
  chainIntoPbCallSpec_frameX16 chainIntoPbCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed opt_req_le_max_of_phys_avail
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv RecvRelocFacts OptVnWordOwn PreSlotOwn
  recvV1Post RecvAt370 RecvAta50
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (
  recvV1Post_recvKey_not_panic recvV1Post_recvKey_err recvV1Post_ok
  recvKey_ok_of_ofChainResult_ok pack_recvResult_err_full
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Encode (
  reaches_entails_4th reaches_focus_4th reaches_exists_4th reaches_pure_head_4th
  reaches_reloc_at reaches_materialize_at
  reaches_forget_4th reaches_forget_u64_4th reaches_merge_uninit_4th
  RecvFrameRegsSaved spF_align16 not_decide_isPanic recvFrameSavedOwn_eq simd_of_eq sn_bounds
  ptsTo_pair64 ptsTo_24_split_8_8_8_ptr ptsTo_24_split_8_8_8
  efp_sub_88_eq_spF recvFinishCost recv_at_a88
)

attribute [local simp]
  chainRecvKeySpec_frameX16 chainRecvKeySpec_frameX30
  chainIntoPbCallSpec_frameX16 chainIntoPbCallSpec_frameX30
  statesIntoPbSpec_frameX16 statesIntoPbSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

theorem budget_step_need {a b p p1 : Nat} (hneed : a + b ≤ p) (hp1 : p - a ≤ p1) : b ≤ p1 := by
  omega

theorem budget_step_rem {a b rem p p1 : Nat} (hrem : rem ≤ p - (a + b)) (hp1 : p - a ≤ p1) :
    rem ≤ p1 - b := by omega

theorem spqrByteVecOwn_full_unpack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      Carbon.sepExists fun cap => Carbon.sepExists fun bufPtr =>
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else
          ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap) := by
  unfold SpqrByteVecOwn; simp only [↓reduceIte]; exact Entails.rfl

attribute [local irreducible]
  recvPhysNeed recvSlotsNeed recvStackNeed RecvResultOwn recv encodeState
  PreSlotOwn OptVnWordOwn StatesOwn ChainOwn V1StatePBOwn ChainPBOwn SpqrByteVecOwn
  States.into_pb Chain.intoPb

set_option maxHeartbeats 400000 in
private theorem recv_at_a70 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (h370 : ∀ cur dropPre preVn preInner pa sa, RecvAt370 e cur dropPre preVn preInner pa sa)
    (cur : MachineRegs) (x20Orig vnWord : BitVec 64) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stVn : Option VersionNegotiationPB) (stNext : States spqrPolyApi (spqrAuthApi F))
    (ch2 : Chain) (rawKey : List (BitVec 8)) (keyCap : Nat) (keyBufPtr : BitVec 64) (pa1 sa1 : Nat)
    (hsp_cur : cur.sp = e.rb.sp - 0x1380#64) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx20 : cur.x20 = x20Orig)
    (hx21 : cur.x21 = BitVec.ofNat 64 keyCap) (hx22 : cur.x22 = keyBufPtr)
    (hx23 : cur.x23 = vnWord) (hx24 : cur.x24 = BitVec.ofNat 64 rawKey.length)
    (hx25 : cur.x25 = (e.rb.sp - 0x1380#64) + 0x790#64)
    (hx26 : cur.x26 = (if dropPre then 1#64 else 0#64)) (hsimd : SimdD8To15Eq e.rb cur)
    (hk_le : rawKey.length ≤ keyCap) (hk_cap63 : keyCap < 2 ^ 63)
    (hk_nz : keyBufPtr ≠ 0#64) (hk_bnd : keyBufPtr.toNat + keyCap ≤ 2 ^ 64)
    (hrecv_ok : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok {
      state := encodeState (pbToPqRatchetState {
        inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
      key := if rawKey.isEmpty then none else some rawKey })
    (hpa_need : d.statesIntoPbPhys stNext + d.chainIntoPbPhys ch2 +
      d.encPhys (pbToPqRatchetState {
        inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb }) ≤ pa1)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa1 - (d.statesIntoPbPhys stNext + d.chainIntoPbPhys ch2 +
        d.encPhys (pbToPqRatchetState {
          inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb })))
    (hsa_need : d.statesIntoPbSlots stNext + d.chainIntoPbSlots ch2 +
      d.encSlots (pbToPqRatchetState {
        inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb }) ≤ sa1)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa1 - (d.statesIntoPbSlots stNext + d.chainIntoPbSlots ch2 +
        d.encSlots (pbToPqRatchetState {
          inner := some stNext.into_pb, versionNegotiation := none, chain := some ch2.intoPb })))
    (hch_max : 112 * ch2.links.length ≤ MAX_MALLOC_REQ) :
    let spF := e.rb.sp - 0x1380#64
    let keyBufOwn : SepProp := if keyCap = 0 then emp else
      ptsTo keyBufPtr .full rawKey ∗
      ptsToUninit (keyBufPtr + BitVec.ofNat 64 rawKey.length) (keyCap - rawKey.length) ∗
      m.Block keyBufPtr keyCap
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xa70#64)
      (ctx ∗ regsOwn cur ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVnWordOwn m.Block (spF + 0x160#64) vnWord stVn ∗
        ptsToUninit (spF + 0x190#64) 0x240 ∗ StatesOwn m.Block (spF + 0x3d0#64) .full stNext ∗
        ptsToUninit (spF + 0x770#64) (0x1298 - 0x770) ∗
        ChainOwn m.Block (spF + 0x1298#64) .full ch2 ∗ ptsToUninit (spF + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗ keyBufOwn ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa1 sa1 ∗ e.extraPre)
      e.exitPost := by
  intro spF keyBufOwn
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hv_a78 := e.hpl.ven_0xa78; have hv_a84 := e.hpl.ven_0xa84
  obtain ⟨_, _, _, _, _, _, hsn_stpb, hsn_chpb, _⟩ := sn_bounds d
  dsimp only [spF] at *
  have hcur : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr,
      x20 := x20Orig, x21 := BitVec.ofNat 64 keyCap, x22 := keyBufPtr,
      x23 := vnWord, x24 := BitVec.ofNat 64 rawKey.length,
      x25 := (e.rb.sp - 0x1380#64) + 0x790#64,
      x26 := if dropPre then 1#64 else 0#64 } := by
    cases cur; simp_all
  conv in regsOwn _ => rw [hcur]
  obtain ⟨_, h3d0_al, h3d0_bnd3a0⟩ := sp_off_props e.rb.sp 0x1380 0x3d0 0x3a0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, hb50_al, hb50_bnde0⟩ := sp_off_props e.rb.sp 0x1380 0xb50 0xe0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h1298_al, h1298_bnd58⟩ := sp_off_props e.rb.sp 0x1380 0x1298 0x58 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, h7c0_al, h7c0_bnd50⟩ := sp_off_props e.rb.sp 0x1380 0x7c0 0x50 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [split_uninit_off (e.rb.sp - 0x1380#64) 0x770#64 0x790#64 0x20 (0x1298 - 0x790) (0x1298 - 0x770),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 0x08 (0x1298 - 0x798) (0x1298 - 0x790),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x798#64 0x7c0#64 0x28 (0x1298 - 0x7c0) (0x1298 - 0x798),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x7c0#64 0x810#64 0x50 (0x1298 - 0x810) (0x1298 - 0x7c0),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x810#64 0x8f0#64 0xe0 (0x1298 - 0x8f0) (0x1298 - 0x810),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x8f0#64 0xb50#64 0x260 (0x1298 - 0xb50) (0x1298 - 0x8f0),
      split_uninit_off (e.rb.sp - 0x1380#64) 0xb50#64 0xc30#64 0xe0 (0x1298 - 0xc30) (0x1298 - 0xb50)]
  simp only [sepConj_assoc]
  sym_steps
  have hst_pb := d.states_into_pb_ok
    ((e.rb.sp - 0x1380#64) + 0x3d0#64) ((e.rb.sp - 0x1380#64) + 0xb50#64)
    stNext pa1 sa1
  sym_call hst_pb
  have hs2 := simd_stepN (by assumption) hsimd
  refine reaches_unpack_budget_4th fun pa2 sa2 ⟨hpa2, hsa2⟩ => ?_
  simp only [sepConj_assoc]
  sym_steps
  rw [efp_sub_88_eq_spF e]
  have hch_pb := d.chain_into_pb_ok
    ((e.rb.sp - 0x1380#64) + 0x1298#64) ((e.rb.sp - 0x1380#64) + 0x7c0#64)
    ch2 pa2 sa2
  sym_call hch_pb
  have hs3 := simd_stepN (by assumption) hs2
  refine reaches_unpack_budget_4th fun pa3 sa3 ⟨hpa3, hsa3⟩ => ?_
  sym_bind_regs rbCur
  refine Reaches.mono_pre ?_
    (recv_at_a88 m d e hrel h370 rbCur x20Orig vnWord dropPre preVn stVn preInner
      stNext ch2 rawKey keyCap keyBufPtr pa3 sa3
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (simd_of_eq hs3)
      hk_le hk_cap63 hk_nz hk_bnd hrecv_ok (by omega) (by omega) (by omega) (by omega))
  dsimp only [keyBufOwn]; sep_perm

set_option maxHeartbeats 400000 in
private theorem recv_at_7c0_err {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (e : RecvEnv F K onExit pl ctx m d) (hrel : RecvRelocFacts F m.Block)
    (ha50 : ∀ cur dropPre preVn preInner stVn pa sa, RecvAta50 e cur dropPre preVn preInner stVn pa sa)
    (cur : MachineRegs) (x20Orig vnWord : BitVec 64) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stVn : Option VersionNegotiationPB) (stNext : States spqrPolyApi (spqrAuthApi F))
    (err : CryptoVerification.LibsignalSpqrV1.Error) (pa1 sa1 : Nat)
    (hsp_cur : cur.sp = e.rb.sp - 0x1380#64) (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr) (hx20 : cur.x20 = x20Orig) (hx23 : cur.x23 = vnWord)
    (hx28 : cur.x28 = (if dropPre then 1#64 else 0#64)) (hsimd : SimdD8To15Eq e.rb cur)
    (hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa1)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa1) :
    let spF := e.rb.sp - 0x1380#64
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x7d8#64)
      (ctx ∗ regsOwn cur ∗ StackBelow spF (recvStackNeed d - 0x1380) ∗ RecvFrameRegsSaved e.rb ∗
        PreSlotOwn m.Block spF x20Orig dropPre preVn preInner ∗
        OptVnWordOwn m.Block (spF + 0x160#64) vnWord stVn ∗
        ptsToUninit (spF + 0x190#64) 0x240 ∗ StatesOwn m.Block (spF + 0x3d0#64) .full stNext ∗
        ptsToUninit (spF + 0x770#64) 0x20 ∗
        ChainRecvKeyPostOwn m.Block (spF + 0x790#64) (spF + 0x1298#64) (.error (.err err)) ∗
        ptsToUninit (spF + 0x7b0#64) (0x1298 - 0x7b0) ∗ ptsToUninit (spF + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ m.Heap pa1 sa1 ∗ e.extraPre)
      e.exitPost := by
  intro spF
  have hcode := e.hcode; have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hv_804 := e.hpl.ven_0x804; have hv_80c := e.hpl.ven_0x80c
  obtain ⟨_, _, hsn_dst, hsn_dch, _⟩ := sn_bounds d
  dsimp only [spF] at *
  have hcur : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp, x19 := e.sretPtr, x20 := x20Orig,
      x23 := vnWord, x28 := if dropPre then 1#64 else 0#64 } := by cases cur; simp_all
  conv in regsOwn _ => rw [hcur]
  obtain ⟨_, _, h790_bnd160⟩ := sp_off_props e.rb.sp 0x1380 0x790 0x160 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h1298_nz, h1298_al, h1298_bnd58⟩ := sp_off_props e.rb.sp 0x1380 0x1298 0x58 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h3d0_nz, h3d0_al, h3d0_bnd3a0⟩ := sp_off_props e.rb.sp 0x1380 0x3d0 0x3a0 e.hsp e.hsp_bound
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine reaches_focus_4th
    (P := ChainRecvKeyPostOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64)
      ((e.rb.sp - 0x1380#64) + 0x1298#64) (.error (.err err)))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [ChainRecvKeyPostOwn, ByteVecResultOwn]
  refine reaches_exists_4th fun chErr => ?_
  simp only [sepConj_assoc]
  refine reaches_pure_head_4th fun _ => ?_
  have h798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by bv_omega
  rw [h798]
  have h798_bnd24 : ((e.rb.sp - 0x1380#64) + 0x798#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [← h798]; exact add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  refine reaches_reloc_at (by sep_frame; exact Entails.rfl)
    (hrel.reloc_err err) h798_bnd24 fun errBs Herr herr_len herr_rec => ?_
  rw [ptsTo_24_split_8_8_8 (e.rb.sp - 0x1380#64) 0x798#64 0x7a0#64 0x7a8#64 herr_len]
  have hsret_split : ptsToUninit e.sretPtr 0x30 =
      (ptsToUninit e.sretPtr 16 ∗ ptsToUninit (e.sretPtr + 0x10#64) 16 ∗
       ptsToUninit (e.sretPtr + 0x20#64) 16) := by
    have h1 := ptsToUninit_add (addr := e.sretPtr) (m := 16) (n := 32) (by decide)
    have h2 := ptsToUninit_add (addr := e.sretPtr + 0x10#64) (m := 16) (n := 16) (by decide)
    have ha : (e.sretPtr + 0x10#64) + 16#64 = e.sretPtr + 0x20#64 := by bv_omega
    simpa [ha, sepConj_assoc] using h1.trans (congrArg (ptsToUninit e.sretPtr 16 ∗ ·) h2)
  rw [hsret_split]
  simp only [sepConj_assoc]
  sym_steps
  rw [efp_sub_88_eq_spF e]
  refine reaches_materialize_at (e.sretPtr + 0x20#64) 16 (by sep_frame; exact Entails.rfl)
    fun tail16 htail16 => ?_
  have herr_pack :
      (ptsTo e.sretPtr .full
          (leBytes64 (-1#64) ++ leBytes64 (word64OfBytesLE (errBs.take 8) 0)) ∗
        ptsTo (e.sretPtr + 0x10#64) .full
          (leBytes64 (word64OfBytesLE ((errBs.drop 8).take 8) 0) ++
           leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗
        Herr ∗ ptsTo (e.sretPtr + 0x20#64) .full tail16) ⊢
      RecvResultOwn m.Block e.sretPtr .full
        (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) := by
    have hm1 : (-1#64 : BitVec 64) = vecNoneNicheWord := rfl
    rw [hm1, hrecv_err, ptsTo_pair64, ptsTo_pair64]
    have ha10 : (e.sretPtr + 8#64) + 8#64 = e.sretPtr + 0x10#64 := by bv_omega
    have ha18 : (e.sretPtr + 0x10#64) + 8#64 = (e.sretPtr + 8#64) + 16#64 := by bv_omega
    have hsret8_bnd24 : (e.sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 8) (n2 := 24) (by have := e.hsret_bnd; omega)
    rw [ha18, ← ha10]
    refine Entails.trans ?_ (pack_recvResult_err_full m.Block e.sretPtr err tail16 e.hsret_bnd htail16)
    have hfold24 := (ptsTo_24_split_8_8_8_ptr (e.sretPtr + 8#64) herr_len).symm
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono (herr_rec (e.sretPtr + 8#64) hsret8_bnd24) Entails.rfl))
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono (Entails.of_eq hfold24) Entails.rfl) Entails.rfl))
    dsimp only [ptsToU64, vecNoneNicheWord]
    sep_perm
  refine reaches_entails_4th (by sep_frame; exact Entails.rfl) herr_pack ?_
  refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x798#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a0#64) 8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) 8 (by sep_frame; exact Entails.rfl) ?_
  have hdch := d.drop_chain_ok ((e.rb.sp - 0x1380#64) + 0x1298#64) chErr pa1 sa1
  sym_call hdch
  have hsD1 := simd_stepN (by assumption) hsimd
  refine reaches_unpack_drop_4th fun pa2 hpa2 => ?_
  simp only [sepConj_assoc]
  sym_steps
  have hdst := d.drop_states_ok ((e.rb.sp - 0x1380#64) + 0x3d0#64) stNext pa2 sa1
  sym_call hdst
  have hsD2 := simd_stepN (by assumption) hsD1
  refine reaches_unpack_drop_4th fun pa3 hpa3 => ?_
  simp only [sepConj_assoc]
  sym_steps to 0xa50
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 8 16
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7a0#64 0x7a8#64 8 8 16
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7a0#64 16 16 0x20
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x1298#64 0x12f0#64 0x58 0x30 0x88
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7b0#64 0x1298#64 (0x1298 - 0x7b0) 0x88 (0x1320 - 0x7b0)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 (0x1320 - 0x7b0) (0x1320 - 0x790)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x790#64 0x20 (0x1320 - 0x790) (0x1320 - 0x770)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x3d0#64 0x770#64 0x3a0 (0x1320 - 0x770) (0x1320 - 0x3d0)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x190#64 0x3d0#64 0x240 (0x1320 - 0x3d0) (0x1320 - 0x190)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbCur
  refine Reaches.mono_pre ?_
    (ha50 rbCur dropPre preVn preInner stVn pa3 sa1
      rfl (simd_of_eq hsD2)
      (by dsimp +zetaDelta only; generalize dropPre = b; cases b <;> decide)
      (by omega) (by omega))
  dsimp only [RecvEnv.spF]; rw [recvFrameSavedOwn_eq]; sep_perm

set_option maxHeartbeats 400000 in
theorem recv_at_7c0 {F : ShaCompress} {K : MlKem}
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
    (ch0 ch1 : Chain) (pa sa : Nat)
    (hsp_cur : cur.sp = e.spF)
    (hx29 : cur.x29 = e.fp)
    (hx19 : cur.x19 = e.sretPtr)
    (hx28 : cur.x28 = (if dropPre then 1#64 else 0#64))
    (hx22 : cur.x22 = mp.epoch - 1#64)
    (hx21 : BitVec.truncate 32 cur.x21 = mp.index)
    (hsimd : SimdD8To15Eq e.rb cur)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hch1 : (match rOut.key with
      | some es => ch0.addEpoch (spqrHkdfWith F) es
      | none => .ok ch0) = .ok ch1)
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hpa_need : recvFinishCost d.chainRecvKeyPhys d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys
      mp rOut ch1 ≤ pa)
    (hpa_rem : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - recvFinishCost d.chainRecvKeyPhys d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys
        mp rOut ch1)
    (hsa_need : recvFinishCost d.chainRecvKeySlots d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots
      mp rOut ch1 ≤ sa)
    (hsa_rem : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - recvFinishCost d.chainRecvKeySlots d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots
        mp rOut ch1)
    (hcost_max : recvFinishCost d.chainRecvKeyPhys d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys
      mp rOut ch1 ≤ MAX_MALLOC_REQ) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x7c0#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
        OptVnWordOwn m.Block (e.spF + 0x160#64) cur.x23 statePb.versionNegotiation ∗
        ptsToUninit (e.spF + 0x190#64) 0x240 ∗
        StatesOwn m.Block (e.spF + 0x3d0#64) .full rOut.state ∗
        ptsToUninit (e.spF + 0x770#64) (0x1298 - 0x770) ∗
        ChainOwn m.Block (e.spF + 0x1298#64) .full ch1 ∗
        ptsToUninit (e.spF + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hcode := e.hcode
  have hspF_al := spF_align16 e.hsp e.hsp_bound
  have hsret_al := e.hsret_al; have hsret_bnd := e.hsret_bnd
  have hv_7d4 := e.hpl.ven_0x7d4
  have hv_804 := e.hpl.ven_0x804
  have hv_80c := e.hpl.ven_0x80c
  obtain ⟨_, _, hsn_dst, hsn_dch, _, _, _, _, hsn_rk, _⟩ := sn_bounds d
  have hnp_post : !(recvV1Post F K mp statePb).isPanic = true :=
    not_decide_isPanic (hrecv_eq ▸ e.hno_panic)
  have hrk_np := recvV1Post_recvKey_not_panic F K hnp_post hinner hdes hfp hsr hep hcf hch1
  have hrk_np' : (!(SpqrApiResult.ofChainResult
      (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index)).isPanic) = true := by
    revert hrk_np
    cases (SpqrApiResult.ofChainResult
      (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index)).isPanic <;> decide
  let x20Orig := cur.x20
  let vnWord := cur.x23
  change Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x7c0#64)
    (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
      PreSlotOwn m.Block e.spF x20Orig dropPre preVn preInner ∗
      OptVnWordOwn m.Block (e.spF + 0x160#64) vnWord statePb.versionNegotiation ∗
      ptsToUninit (e.spF + 0x190#64) 0x240 ∗
      StatesOwn m.Block (e.spF + 0x3d0#64) .full rOut.state ∗
      ptsToUninit (e.spF + 0x770#64) (0x1298 - 0x770) ∗
      ChainOwn m.Block (e.spF + 0x1298#64) .full ch1 ∗
      ptsToUninit (e.spF + 0x12f0#64) 0x30 ∗
      ptsToUninit e.sretPtr 0x30 ∗
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
      m.Heap pa sa ∗ e.extraPre) e.exitPost
  have hx20_0 : cur.x20 = x20Orig := rfl
  have hx23_0 : cur.x23 = vnWord := rfl
  have hcur_eq : cur = { cur with
      sp := e.rb.sp - 0x1380#64, x29 := e.fp,
      x19 := e.sretPtr, x20 := x20Orig, x23 := vnWord,
      x28 := if dropPre then 1#64 else 0#64, x22 := mp.epoch - 1#64 } := by
    dsimp only [RecvEnv.spF] at hsp_cur
    cases cur; simp_all
  conv in regsOwn _ => rw [hcur_eq]
  dsimp only [RecvEnv.spF] at *
  rw [recvFrameSavedOwn_eq]
  obtain ⟨h790_nz, h790_al, h790_bnd160⟩ :=
    sp_off_props e.rb.sp 0x1380 0x790 0x160 e.hsp e.hsp_bound
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h1298_nz, h1298_al, h1298_bnd58⟩ :=
    sp_off_props e.rb.sp 0x1380 0x1298 0x58 e.hsp e.hsp_bound
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, h3d0_bnd3a0⟩ :=
    sp_off_props e.rb.sp 0x1380 0x3d0 0x3a0 e.hsp e.hsp_bound
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [split_uninit_off (e.rb.sp - 0x1380#64) 0x770#64 0x790#64 0x20 (0x1298 - 0x790) (0x1298 - 0x770),
      split_uninit_off (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 (0x1298 - 0x7b0) (0x1298 - 0x790)]
  simp only [sepConj_assoc]
  sym_steps
  rw [efp_sub_88_eq_spF e]
  dsimp only [recvFinishCost] at hpa_need hsa_need
  have h790_bnd20 : ((e.rb.sp - 0x1380#64) + 0x790#64).toNat + 0x20 ≤ 2 ^ 64 := by omega
  have hx3_rk : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 cur.x21)) = mp.index := by
    rw [← hx21]; ext i hi; simp
  have hrk_call := d.chain_recv_key_ok
    ((e.rb.sp - 0x1380#64) + 0x790#64) ((e.rb.sp - 0x1380#64) + 0x1298#64)
    ch1 (mp.epoch - 1#64) mp.index pa sa
  sym_call hrk_call
  have hs1 := simd_stepN (by assumption) hsimd
  refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
  cases hrk : SpqrApiResult.ofChainResult
      (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
  | error rkErr =>
    cases rkErr with
    | panic p =>
      rw [hrk] at hrk_np; simp [SpqrApiResult.isPanic, SpqrApiError.isPanic] at hrk_np
    | err err =>
      have hrk_raw_err : ∃ eRaw, ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index = .error eRaw := by
        cases h : ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
        | error eRaw => exact ⟨eRaw, rfl⟩
        | ok v => rw [h] at hrk; simp [SpqrApiResult.ofChainResult] at hrk
      obtain ⟨eRaw, heRaw⟩ := hrk_raw_err
      dsimp only [recvFinishCost] at hpa_need hpa_rem hsa_need hsa_rem
      rw [heRaw] at hpa_need hpa_rem hsa_need hsa_rem
      dsimp only at hpa_need hpa_rem hsa_need hsa_rem
      have hrecv_err : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err) := by
        rw [hrecv_eq]; exact recvV1Post_recvKey_err F K hinner hdes hfp hsr hep hcf hch1 hrk
      sym_bind_regs rbErr
      refine Reaches.mono_pre ?_
        (recv_at_7c0_err m d e hrel ha50 rbErr x20Orig vnWord dropPre preVn preInner
          statePb.versionNegotiation rOut.state err pa1 sa1
          rfl rfl rfl rfl rfl rfl (simd_of_eq hs1) hrecv_err (by omega) (by omega))
      sep_perm
  | ok rkPair =>
    obtain ⟨ch2, rawKey⟩ := rkPair
    have hrk_raw := recvKey_ok_of_ofChainResult_ok hrk
    dsimp only [recvFinishCost] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    rw [hrk_raw] at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    dsimp only at hpa_need hpa_rem hsa_need hsa_rem hcost_max
    have hch_max : 112 * ch2.links.length ≤ MAX_MALLOC_REQ :=
      opt_req_le_max_of_phys_avail (d.chainIntoPb_phys_ge ch2)
        (Nat.le_trans (Nat.le_add_left _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _) hcost_max)))
    have hrecv_ok : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok {
        state := encodeState (pbToPqRatchetState {
          inner := some rOut.state.into_pb
          versionNegotiation := none
          chain := some ch2.intoPb
        })
        key := if rawKey.isEmpty then none else some rawKey } := by
      rw [hrecv_eq]; exact recvV1Post_ok F K hinner hdes hfp hsr hep hcf hch1 hrk
    refine reaches_focus_4th
      (P := ChainRecvKeyPostOwn m.Block ((e.rb.sp - 0x1380#64) + 0x790#64)
        ((e.rb.sp - 0x1380#64) + 0x1298#64) (.ok (ch2, rawKey)))
      (by sep_frame; exact Entails.rfl) ?_
    dsimp only [ChainRecvKeyPostOwn, ByteVecResultOwn]
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun _ => ?_
    refine reaches_entails_4th (by sep_frame; exact Entails.rfl)
      (spqrByteVecOwn_full_unpack m.Block (((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64) rawKey) ?_
    refine reaches_exists_4th fun keyCap => ?_
    refine reaches_exists_4th fun keyBufPtr => ?_
    simp only [sepConj_assoc]
    refine reaches_pure_head_4th fun ⟨_, hk_le, hk_cap63, hk_nz, hk_bnd⟩ => ?_
    have h798 : ((e.rb.sp - 0x1380#64) + 0x790#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x798#64 := by bv_omega
    have h7a0 : ((e.rb.sp - 0x1380#64) + 0x798#64) + 8#64 = (e.rb.sp - 0x1380#64) + 0x7a0#64 := by bv_omega
    have h7a8 : ((e.rb.sp - 0x1380#64) + 0x798#64) + 16#64 = (e.rb.sp - 0x1380#64) + 0x7a8#64 := by bv_omega
    rw [h798, h7a0, h7a8]
    sym_steps to 0xa70
    refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x790#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x798#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x7a0#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64_4th ((e.rb.sp - 0x1380#64) + 0x7a8#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x798#64 8 8 16
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x7a0#64 0x7a8#64 8 8 16
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7a0#64 16 16 0x20
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x790#64 0x7b0#64 0x20 (0x1298 - 0x7b0) (0x1298 - 0x790)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_4th (e.rb.sp - 0x1380#64) 0x770#64 0x790#64 0x20 (0x1298 - 0x790) (0x1298 - 0x770)
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (recv_at_a70 m d e hrel h370 rbCur x20Orig vnWord dropPre preVn preInner statePb.versionNegotiation
        rOut.state ch2 rawKey keyCap keyBufPtr pa1 sa1
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp +zetaDelta only; generalize dropPre = b; cases b <;> decide)
        (simd_of_eq hs1)
        hk_le hk_cap63 hk_nz hk_bnd hrecv_ok
        (budget_step_need hpa_need hpa1) (budget_step_rem hpa_rem hpa1)
        (budget_step_need hsa_need hsa1) (budget_step_rem hsa_rem hsa1) hch_max)
    sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiV1Finish
