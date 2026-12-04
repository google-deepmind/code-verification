/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidPure

/-!
# SPQR v1.6.0 `Ok(.done)` Path Helper for `Ct1Acknowledged::recv_ek_chunk` (`ChunkedRecvCtBraidOk`)

Factors out the `recv_ek = .ok uc'` continuation (`0x98..0x184` -> `0x244..0x260`) of
`Ct1Acknowledged::recv_ek_chunk` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidOk

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepExists_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder MlKem spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  Ct1SentEkReceived
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  PolyDecoderOwn PolyEncoderOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn ChunkedCt2SampledOwn
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff
  ct1SentEkRecvSendCt2Atom ct1AckRecvEkChunkAtom
  relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SendCt2OutOwn Ct1AckRecvEkResOwn
  ct1SentEkRecvSendCt2Spec ct1SentEkRecvSendCt2Spec_frameX16 ct1SentEkRecvSendCt2Spec_frameX30
  sendCt2EncoderSpec_frameX16 sendCt2EncoderSpec_frameX30
  ct1AckRecvEkChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf (
  sendCt2EncPhysNeed sendCt2EncSlotsNeed sendCt2EncStackNeed send_ct2_encoder_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (
  pull_front pull_pure_ne pull_sepExists_nat reaches_unpack_reloc pure_intro_left
  reaches_unpack_byteVec byteVecTail_reclaim
  cap_ofNat64_eq_zero_iff ptsTo_48_split ptsTo_48_split3 send_ct2_lengths
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidPure (
  ptsTo_120_split_uc unchunkedCt1SentEkRecv_reloc_nonneg polyDecoder_drop_ready recv_ek_ct1_eq
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  ct1SentEkRecvSendCt2Spec_frameX16 ct1SentEkRecvSendCt2Spec_frameX30
  sendCt2EncoderSpec_frameX16 sendCt2EncoderSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

@[local simp] private theorem readSlice_pair64 (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [Carbon.Pure.readSlice]

theorem word64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_pair64, ← Carbon.Pure.leBytes128_append b a,
      Carbon.Pure.word64OfBytesLE_leBytes128_lo]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
  simp [hi]

theorem word64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_pair64, ← Carbon.Pure.leBytes128_append b a,
      Carbon.Pure.word64OfBytesLE_leBytes128_hi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hge : ¬ (64 + i < 64) := by omega
  have hsub : 64 + i - 64 = i := by omega
  simp [hi, hge, hsub]

theorem pull_regs {r : MachineRegs} : regsOwn r = regsOwn r := rfl
theorem pull_stackBelow {sp : BitVec 64} {n : Nat} : StackBelow sp n = StackBelow sp n := rfl

theorem reaches_ret_exact {onExit : ProcessOutcome → Prop}
    {rb r_out : MachineRegs} {stackNeed : Nat}
    {rest : SepProp} {Q : MachineRegs → SepProp}
    (hcs : CalleeSavedPreserved rb r_out)
    (hframe : rest ⊢ |==> Q r_out) :
    Reaches onExit rb.x30 (StackBelow rb.sp stackNeed ∗ regsOwn r_out ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ Q rb') :=
  Reaches.ret rfl hcs (by sep_rw [hframe]; sep_frame)

theorem eq_vecNone_of_add_one {w : BitVec 64} (h : (w + 1#64 == 0#64) = true) :
    w = vecNoneNicheWord := by
  have hz : w + 1#64 = 0#64 := beq_iff_eq.mp h
  unfold vecNoneNicheWord; bv_omega

theorem callee_saved_regs_eq {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    post = { post with
      x19 := pre.x19, x20 := pre.x20, x21 := pre.x21, x22 := pre.x22,
      x23 := pre.x23, x24 := pre.x24, x25 := pre.x25, x26 := pre.x26,
      x27 := pre.x27, x28 := pre.x28, x29 := pre.x29, sp := pre.sp } := by
  cases post
  rcases h with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, _, _, _, _⟩
  rfl

/-- Base register template after the prologue of `Ct1Acknowledged::recv_ek_chunk`. -/
@[expose] def ct1AckBaseRegs (rb : MachineRegs) : MachineRegs :=
  { rb with
    x19 := rb.x0, x20 := rb.x1, x21 := rb.x2, x22 := rb.x3,
    x23 := (rb.sp - 0x6e0#64) + 0x88#64,
    x29 := rb.sp - 0x40#64, sp := rb.sp - 0x6e0#64 }

private structure GprSpEq (pre post : MachineRegs) : Prop where
  (x19_eq : post.x19 = pre.x19 := by rfl) (x20_eq : post.x20 = pre.x20 := by rfl)
  (x21_eq : post.x21 = pre.x21 := by rfl) (x22_eq : post.x22 = pre.x22 := by rfl)
  (x23_eq : post.x23 = pre.x23 := by rfl) (x24_eq : post.x24 = pre.x24 := by rfl)
  (x25_eq : post.x25 = pre.x25 := by rfl) (x26_eq : post.x26 = pre.x26 := by rfl)
  (x27_eq : post.x27 = pre.x27 := by rfl) (x28_eq : post.x28 = pre.x28 := by rfl)
  (x29_eq : post.x29 = pre.x29 := by rfl) (sp_eq : post.sp = pre.sp := by rfl)
private structure SimdEq (pre post : MachineRegs) : Prop where
  (d8_eq : post.simd.v8.truncate 64 = pre.simd.v8.truncate 64 := by rfl)
  (d9_eq : post.simd.v9.truncate 64 = pre.simd.v9.truncate 64 := by rfl)
  (d10_eq : post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 := by rfl)
  (d11_eq : post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 := by rfl)
  (d12_eq : post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 := by rfl)
  (d13_eq : post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 := by rfl)
  (d14_eq : post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 := by rfl)
  (d15_eq : post.simd.v15.truncate 64 = pre.simd.v15.truncate 64 := by rfl)
private theorem SimdEq.trans {a b c : MachineRegs} (h1 : SimdEq a b) (h2 : SimdEq b c) : SimdEq a c :=
  { d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq,
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq,
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq,
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }
private theorem cs_to_simd {a b : MachineRegs} (h : CalleeSavedPreserved a b) : SimdEq a b :=
  { d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq,
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }
private theorem cs_chain6 {rb r0 r1 b1 r2 b2 r3 b3 r4 b4 r5 b5 r6 b6 r_out : MachineRegs}
    (h0 : CalleeSavedPreserved (ct1AckBaseRegs rb) r0)
    (hc1 : CalleeSavedPreserved r1 b1) (hc2 : CalleeSavedPreserved r2 b2)
    (hc3 : CalleeSavedPreserved r3 b3) (hc4 : CalleeSavedPreserved r4 b4)
    (hc5 : CalleeSavedPreserved r5 b5) (hc6 : CalleeSavedPreserved r6 b6)
    (hg : GprSpEq rb r_out := by exact {})
    (hs0 : SimdEq r0 r1 := by exact {}) (hs1 : SimdEq b1 r2 := by exact {})
    (hs2 : SimdEq b2 r3 := by exact {}) (hs3 : SimdEq b3 r4 := by exact {})
    (hs4 : SimdEq b4 r5 := by exact {}) (hs5 : SimdEq b5 r6 := by exact {})
    (hs6 : SimdEq b6 r_out := by exact {}) :
    CalleeSavedPreserved rb r_out :=
  let hbase : SimdEq rb (ct1AckBaseRegs rb) := {}
  let hs := (((((((((((((hbase.trans (cs_to_simd h0)).trans hs0).trans (cs_to_simd hc1)).trans hs1).trans
    (cs_to_simd hc2)).trans hs2).trans (cs_to_simd hc3)).trans hs3).trans
    (cs_to_simd hc4)).trans hs4).trans (cs_to_simd hc5)).trans hs5).trans
    (cs_to_simd hc6)).trans hs6
  { x19_eq := hg.x19_eq, x20_eq := hg.x20_eq, x21_eq := hg.x21_eq, x22_eq := hg.x22_eq,
    x23_eq := hg.x23_eq, x24_eq := hg.x24_eq, x25_eq := hg.x25_eq, x26_eq := hg.x26_eq,
    x27_eq := hg.x27_eq, x28_eq := hg.x28_eq, x29_eq := hg.x29_eq, sp_eq := hg.sp_eq,
    d8_eq := hs.d8_eq, d9_eq := hs.d9_eq, d10_eq := hs.d10_eq, d11_eq := hs.d11_eq,
    d12_eq := hs.d12_eq, d13_eq := hs.d13_eq, d14_eq := hs.d14_eq, d15_eq := hs.d15_eq }

set_option maxHeartbeats 350000 in
/-- Executes `0x98..0x184` -> `0x244..0x260` of `Ct1Acknowledged::recv_ek_chunk` when
`self.uc.recv_ek K rb.x2 decoded = .ok uc'`. -/
theorem ct1_ack_ok_branch
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sendCt2PN : Nat → Nat) (sendCt2SlN sendCt2SN stackNeed : Nat)
    (hsn_ge : 0x6e0 + Nat.max sendCt2SN
      (Nat.max (sendCt2EncStackNeed deps)
        (Nat.max deps.deallocSN deps.dropSortedSet16SN)) ≤ stackNeed)
    (hsend_ct2 : ∀ outPtr selfPtr self res dqLog logVal pa sa,
      AbiCallOk onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id) ctx
        (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
          (LogFilterOff pl dqLog logVal) pa sa (sendCt2PN self.ct1.length) sendCt2SlN sendCt2SN))
    (rb r_cur : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_ge : 0x6e0 ≤ rb.sp.toNat)
    (hcs_cur : CalleeSavedPreserved (ct1AckBaseRegs rb) r_cur)
    (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (chunk : Chunk) (receivingEk : PolyDecoder) (decoded : List (BitVec 8))
    (uc' : Ct1SentEkReceived (spqrAuthApi F))
    (dqLog : Dfrac) (logVal : BitVec 64)
    (pa sa pa3 sa2 physNeed slotsNeed : Nat)
    (hout_al : rb.x0.toNat % 8 = 0) (hout_bnd : rb.x0.toNat + 0x218 ≤ 2 ^ 64)
    (hrek_eq : self.uc.recv_ek K rb.x2 decoded = .ok uc')
    (hrek_case : ∃ uc2 ct2 mac enc,
      uc'.send_ct2 K = .ok (uc2, ct2, mac) ∧
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac =
        .ok enc ∧
      self.recv_ek_chunk K rb.x2 chunk = .ok (.done { uc := uc2, sending_ct2 := enc }))
    (hpa_bud : sendCt2PN self.uc.ct1.length + sendCt2EncPhysNeed deps ≤ pa3 ∧
      pa - physNeed ≤ pa3 - (sendCt2PN self.uc.ct1.length + sendCt2EncPhysNeed deps))
    (hsa_bud : sendCt2SlN + sendCt2EncSlotsNeed deps ≤ sa2 ∧
      sa - slotsNeed ≤ sa2 - (sendCt2SlN + sendCt2EncSlotsNeed deps)) :
    Reaches onExit (pl.atomAddr ct1AckRecvEkChunkAtom.id + 0x98#64)
      (ctx ∗ regsOwn r_cur ∗
        StackBelow (rb.sp - 0x6e0#64) (stackNeed - 0x6e0) ∗
        ptsTo (rb.sp - 0x40#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 0x40#64) + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 0x40#64) + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 0x40#64) + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 0x6e0#64) 0x80 ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x80#64) 8 ∗
        PolyDecoderOwn m.Block ((rb.sp - 0x6e0#64) + 0x88#64) .full receivingEk ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x218#64) 24 ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x230#64) 16 ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x240#64) 8 ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x248#64) 0x80 ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x2c8#64) 456 ∗
        UnchunkedCt1SentEkReceivedOwn m.Block ((rb.sp - 0x6e0#64) + 0x490#64) .full uc' ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x510#64) 400 ∗
        ptsToUninit rb.x0 0x218 ∗
        ptsToUninit rb.x1 0x210 ∗
        ChunkOwn rb.x3 dqChunk chunk ∗
        m.Heap pa3 sa2 ∗
        LogFilterOff pl dqLog logVal)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
          (ct1AckRecvEkChunkSpec F K m.Heap m.Block rb.x0 rb.x1 rb.x3 dqChunk self rb.x2 chunk
            (LogFilterOff pl dqLog logVal) pa sa physNeed slotsNeed stackNeed).post rb rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1AckRecvEkChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hvfc := hpl.ven_ct1_ack 0xfc (by decide); have hv140 := hpl.ven_ct1_ack 0x140 (by decide)
  have hv154 := hpl.ven_ct1_ack 0x154 (by decide); have hv168 := hpl.ven_ct1_ack 0x168 (by decide)
  have hv180 := hpl.ven_ct1_ack 0x180 (by decide); have hv248 := hpl.ven_ct1_ack 0x248 (by decide)
  rw [callee_saved_regs_eq hcs_cur]; dsimp only [ct1AckBaseRegs]
  have hsp_frame64 : (rb.sp - 0x6e0#64) + 0x6a0#64 = rb.sp - 0x40#64 := by bv_omega
  have hsp_sp0 : (rb.sp - 0x6e0#64).toNat % 16 = 0 := by bv_omega
  have h490_al :
      ((rb.sp - 0x6e0#64) + 0x490#64).toNat % 8 = 0 ∧
      ((rb.sp - 0x6e0#64) + 0x490#64).toNat + 0x80 ≤ 2 ^ 64 := by
    constructor <;> bv_omega
  obtain ⟨uc2, ct2, mac, enc, hsend_res, henc_res, hdone_eq⟩ := hrek_case
  obtain ⟨_, hct2_len, hmac_len⟩ := send_ct2_lengths hsend_res
  have hct1_eq : uc'.ct1 = self.uc.ct1 := recv_ek_ct1_eq hrek_eq
  sep_rw [unchunkedCt1SentEkRecv_reloc_nonneg m.Block ((rb.sp - 0x6e0#64) + 0x490#64)
    uc' h490_al.2]
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro w0
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro tail120
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro Huc'
  sep_rw [pull_pure_ne w0 vecNoneNicheWord]
  apply Reaches.pure_left; rintro ⟨hw0_ne, ht120_len, huc'_rec⟩
  rw [ptsTo_120_split_uc (((rb.sp - 0x6e0#64) + 0x490#64) + 8#64) (by bv_omega) ht120_len]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps
  sym_branch hcmn_ok
  · exact False.elim (hw0_ne (eq_vecNone_of_add_one hcmn_ok))
  · rw [ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x248#64) 8 120 (by decide),
        ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x248#64) + 8#64) 16 104 (by decide),
        ptsToUninit_split2 ((((rb.sp - 0x6e0#64) + 0x248#64) + 8#64) + 16#64) 8 96 (by decide),
        ptsToUninit_split2 (((((rb.sp - 0x6e0#64) + 0x248#64) + 8#64) + 16#64) + 8#64) 32 64 (by decide),
        ptsToUninit_split2 ((((((rb.sp - 0x6e0#64) + 0x248#64) + 8#64) + 16#64) + 8#64) + 32#64) 32 32 (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps
    have h248_al :
        ((rb.sp - 0x6e0#64) + 0x248#64).toNat % 8 = 0 ∧
        ((rb.sp - 0x6e0#64) + 0x248#64).toNat + 0x80 ≤ 2 ^ 64 := by
      constructor <;> bv_omega
    have huc'_248 :
        (ptsTo ((rb.sp - 0x6e0#64) + 0x248#64) .full (leBytes64 w0) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x250#64) .full (leBytes128 (word128OfBytesLE tail120 0)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x260#64) .full (leBytes64 (word64OfBytesLE tail120 16)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x268#64) .full
           (leBytes128 (word128OfBytesLE tail120 24) ++ leBytes128 (word128OfBytesLE tail120 40)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x288#64) .full
           (leBytes128 (word128OfBytesLE tail120 56) ++ leBytes128 (word128OfBytesLE tail120 72)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x2a8#64) .full
           (leBytes128 (word128OfBytesLE tail120 88) ++ leBytes128 (word128OfBytesLE tail120 104)) ∗
         Huc') ⊢
        UnchunkedCt1SentEkReceivedOwn m.Block ((rb.sp - 0x6e0#64) + 0x248#64) .full uc' := by
      have hs := ptsTo_120_split_uc ((rb.sp - 0x6e0#64) + 0x250#64) (by bv_omega) ht120_len
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs
      have hp :
          (ptsTo ((rb.sp - 0x6e0#64) + 0x250#64) .full (leBytes128 (word128OfBytesLE tail120 0)) ∗
           ptsTo ((rb.sp - 0x6e0#64) + 0x260#64) .full (leBytes64 (word64OfBytesLE tail120 16)) ∗
           ptsTo ((rb.sp - 0x6e0#64) + 0x268#64) .full
             (leBytes128 (word128OfBytesLE tail120 24) ++ leBytes128 (word128OfBytesLE tail120 40)) ∗
           ptsTo ((rb.sp - 0x6e0#64) + 0x288#64) .full
             (leBytes128 (word128OfBytesLE tail120 56) ++ leBytes128 (word128OfBytesLE tail120 72)) ∗
           ptsTo ((rb.sp - 0x6e0#64) + 0x2a8#64) .full
             (leBytes128 (word128OfBytesLE tail120 88) ++ leBytes128 (word128OfBytesLE tail120 104))) =
          ptsTo (((rb.sp - 0x6e0#64) + 0x248#64) + 8#64) .full tail120 := by
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact hs.symm
      have h := huc'_rec ((rb.sp - 0x6e0#64) + 0x248#64) h248_al.2
      unfold ptsToU64 at h
      refine Entails.trans ?_ h
      rw [← hp]; sep_perm
    have h490_reclaim :
        (ptsToU64 ((rb.sp - 0x6e0#64) + 0x490#64) .full w0 ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x498#64) .full (leBytes128 (word128OfBytesLE tail120 0)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x4a8#64) .full (leBytes64 (word64OfBytesLE tail120 16)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x4b0#64) .full
           (leBytes128 (word128OfBytesLE tail120 24) ++ leBytes128 (word128OfBytesLE tail120 40)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x4d0#64) .full
           (leBytes128 (word128OfBytesLE tail120 56) ++ leBytes128 (word128OfBytesLE tail120 72)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x4f0#64) .full
           (leBytes128 (word128OfBytesLE tail120 88) ++ leBytes128 (word128OfBytesLE tail120 104))) ⊢
        |==> (ptsToUninit ((rb.sp - 0x6e0#64) + 0x490#64) 0x68 ∗
              ptsToUninit ((rb.sp - 0x6e0#64) + 0x4f8#64) 24) := by
      have hs := ptsTo_120_split_uc ((rb.sp - 0x6e0#64) + 0x498#64) (by bv_omega) ht120_len
      have h1 := ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x490#64) 0x68 24 (by decide)
      have h2 := ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x490#64) 8 120 (by decide)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs h1 h2
      rw [← hs, h1.symm.trans h2]
      sep_frame
    sep_rw [huc'_248, h490_reclaim]
    have hsend_pa : sendCt2PN uc'.ct1.length ≤ pa3 := by rw [hct1_eq]; omega
    have hsend_sa : sendCt2SlN ≤ sa2 := by omega
    have hsend_call := hsend_ct2 ((rb.sp - 0x6e0#64) + 0x490#64)
      ((rb.sp - 0x6e0#64) + 0x248#64) uc' (uc2, ct2, mac) dqLog logVal pa3 sa2
    sym_call hsend_call
    let hc1 := hcs
    sep_rw [pull_sepExists_nat]
    rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa4
    rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro sa4
    rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa4, hsa4⟩
    rw [hct1_eq] at hpa4
    dsimp only [SendCt2OutOwn]
    unfold UnchunkedCt2SentOwn
    sep_rw [pull_front (⌜((rb.sp - 0x6e0#64) + 0x490#64).toNat + 0x68 ≤ 2 ^ 64⌝)]
    apply Reaches.pure_left; intro _
    sep_rw [pull_front (⌜((rb.sp - 0x6e0#64) + 0x490#64).toNat + 0x38 ≤ 2 ^ 64⌝)]
    apply Reaches.pure_left; intro h490_38
    sep_rw [pull_front (AuthenticatorOwn m.Block ((rb.sp - 0x6e0#64) + 0x490#64) .full uc2.auth)]
    refine reaches_unpack_reloc (relocatable_authenticatorOwn m.Block uc2.auth)
      ((rb.sp - 0x6e0#64) + 0x490#64) (by omega) fun authBs Hauth hauth_len hauth_rec => ?_
    rw [ptsTo_48_split3 ((rb.sp - 0x6e0#64) + 0x490#64) (by bv_omega) hauth_len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_rw [pull_front (SpqrByteVecOwn m.Block ((rb.sp - 0x6e0#64) + 0x4c8#64) .full ct2)]
    refine reaches_unpack_byteVec ((rb.sp - 0x6e0#64) + 0x4c8#64) ct2
      fun ct2Cap ct2Buf _ hct2_le hct2_cap hct2_ne hct2_buf => ?_
    sep_rw [pull_front (SpqrByteVecOwn m.Block ((rb.sp - 0x6e0#64) + 0x4e0#64) .full mac)]
    refine reaches_unpack_byteVec ((rb.sp - 0x6e0#64) + 0x4e0#64) mac
      fun macCap macBuf _ hmac_le hmac_cap hmac_ne hmac_buf => ?_
    rw [ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x2c8#64) 0x190 0x38 (by decide),
        ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x2c8#64) + 0x190#64) 32 24 (by decide),
        ptsToUninit_split2 ((((rb.sp - 0x6e0#64) + 0x2c8#64) + 0x190#64) + 32#64) 16 8 (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have h2c8_al :
        ((rb.sp - 0x6e0#64) + 0x2c8#64).toNat % 8 = 0 ∧
        ((rb.sp - 0x6e0#64) + 0x2c8#64).toNat + 0x190 ≤ 2 ^ 64 := by
      constructor <;> bv_omega
    sym_steps
    have huc2_458 :
        (ptsTo ((rb.sp - 0x6e0#64) + 0x458#64) .full
            (leBytes128 (word128OfBytesLE authBs 0) ++ leBytes128 (word128OfBytesLE authBs 16)) ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x478#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
         Hauth ∗
         ptsTo ((rb.sp - 0x6e0#64) + 0x488#64) .full (leBytes64 uc2.epoch)) ⊢
        UnchunkedCt2SentOwn m.Block ((rb.sp - 0x6e0#64) + 0x458#64) .full uc2 := by
      unfold UnchunkedCt2SentOwn ptsToU64
      have hs := ptsTo_48_split ((rb.sp - 0x6e0#64) + 0x458#64) (by bv_omega) hauth_len
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs ⊢
      rw [← sepConj_assoc, ← hs]
      sep_rw [hauth_rec ((rb.sp - 0x6e0#64) + 0x458#64) (by bv_omega)]
      exact pure_intro_left (by bv_omega)
    sep_rw [huc2_458]
    have henc_pa : sendCt2EncPhysNeed deps ≤ pa4 := by omega
    have henc_sa : sendCt2EncSlotsNeed deps ≤ sa4 := by omega
    have henc_call := send_ct2_encoder_ok hpl hctx deps
      ((rb.sp - 0x6e0#64) + 0x2c8#64) ct2Buf macBuf .full .full ct2 mac enc
      pa4 sa4 hct2_len hmac_len
    sym_call henc_call
    let hc2 := hcs
    sep_rw [pull_sepExists_nat]
    rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa5
    rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro sa5
    rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa5, hsa5⟩
    sym_branch hcbz_mac
    · exfalso; have := (cap_ofNat64_eq_zero_iff hmac_cap).mp hcbz_mac; omega
    have hmac_nz : macCap ≠ 0 := by omega
    sep_rw [byteVecTail_reclaim m hmac_nz hmac_le hmac_cap]
    sym_steps
    have hfree_mac := deps.dealloc_no_refund_ok macBuf macCap pa5 sa5
    sym_call hfree_mac
    let hc3 := hcs
    sym_branch hcbz_ct2
    · exfalso; have := (cap_ofNat64_eq_zero_iff hct2_cap).mp hcbz_ct2; omega
    have hct2_nz : ct2Cap ≠ 0 := by omega
    sep_rw [byteVecTail_reclaim m hct2_nz hct2_le hct2_cap]
    sym_steps
    have hfree_ct2 := deps.dealloc_no_refund_ok ct2Buf ct2Cap pa5 sa5
    sym_call hfree_ct2
    let hc4 := hcs
    have hct2s_2c8 :
        (PolyEncoderOwn m.Block ((rb.sp - 0x6e0#64) + 0x2c8#64) .full enc ∗
         UnchunkedCt2SentOwn m.Block ((rb.sp - 0x6e0#64) + 0x458#64) .full uc2) ⊢
        ChunkedCt2SampledOwn m.Block ((rb.sp - 0x6e0#64) + 0x2c8#64) .full
          { uc := uc2, sending_ct2 := enc } := by
      unfold ChunkedCt2SampledOwn
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      exact pure_intro_left (by bv_omega)
    sep_rw [hct2s_2c8]
    sep_rw [pull_front (ChunkedCt2SampledOwn m.Block ((rb.sp - 0x6e0#64) + 0x2c8#64) .full
      { uc := uc2, sending_ct2 := enc })]
    refine reaches_unpack_reloc
      (relocatable_chunkedCt2SampledOwn m.Block { uc := uc2, sending_ct2 := enc })
      ((rb.sp - 0x6e0#64) + 0x2c8#64) (by bv_omega)
      fun ct2sBs Hct2s hct2s_len hct2s_rec => ?_
    rw [ptsToUninit_split2 rb.x0 8 0x210 (by decide),
        ptsToUninit_split2 (rb.x0 + 8#64) 0x1c8 72 (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_rw [pull_front (ptsToUninit (rb.x0 + 0x1d0#64) 72)]
    refine Reaches.materialize_uninit (rb.x0 + 0x1d0#64) 72 fun tail72 htail72 => ?_
    sym_steps
    have hmc_done := deps.memcpy_ok .full ct2sBs
    sym_call hmc_done
    let hc5 := hcs
    sep_rw [polyDecoder_drop_ready m.Block ((rb.sp - 0x6e0#64) + 0x88#64) receivingEk]
    rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro sets16
    sep_rw [pull_front (⌜sets16.length = 16⌝)]
    apply Reaches.pure_left; intro hsets16
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps
    have hdrop := deps.drop_sorted_set16_ok ((rb.sp - 0x6e0#64) + 0x88#64) sets16 pa5 sa5 hsets16
    sym_call hdrop
    let hc6 := hcs
    sep_rw [pull_sepExists_nat]
    rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa6
    rw [sepConj_assoc]; apply Reaches.pure_left; intro hpa6
    sym_steps
    try rw [← hsp_frame64]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_stack_free
    simp only [word64_pair_0, word64_pair_8]
    sep_rw [pull_regs, pull_stackBelow]
    refine reaches_ret_exact (cs_chain6 hcs_cur hc1 hc2 hc3 hc4 hc5 hc6) ?_
    dsimp only [ct1AckRecvEkChunkSpec]
    rw [hdone_eq]; dsimp only [Ct1AckRecvEkResOwn]
    have hdone_out :
        (ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord) ∗
         ptsTo (rb.x0 + 8#64) .full ct2sBs ∗ Hct2s ∗
         ptsTo (rb.x0 + 0x1d0#64) .full tail72) ⊢
        (∃ₛ tail : List (BitVec 8),
          ⌜rb.x0.toNat + 0x218 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
          ptsToU64 rb.x0 .full vecNoneNicheWord ∗
          ChunkedCt2SampledOwn m.Block (rb.x0 + 8#64) .full
            { uc := uc2, sending_ct2 := enc } ∗
          ptsTo (rb.x0 + 0x1d0#64) .full tail) := by
      rw [← sepConj_assoc, sepConj_assoc (ptsTo rb.x0 _ _)]
      sep_rw [hct2s_rec (rb.x0 + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 0x1c8) (by omega))]
      apply Entails.trans _ (sepExists_intro _ tail72)
      refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, htail72⟩)
      unfold ptsToU64; sep_cancel
    sep_rw [hdone_out]
    apply Entails.trans _ (Carbon.bupd_intro _)
    apply Entails.trans _ (sepExists_intro _ pa6)
    apply Entails.trans _ (sepExists_intro _ sa5)
    refine Entails.trans ?_ (pure_intro_left ⟨by omega, by omega⟩)
    sep_cancel

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidOk
