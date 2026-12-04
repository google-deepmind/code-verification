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
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidPure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidOk

/-!
# SPQR v1.6.0 Braided `send_ct` Receive Contracts (`ChunkedRecvCtBraid`)

Proves `AbiCallOk` for `Ct1Acknowledged::recv_ek_chunk` (`ct1_ack_recv_ek_chunk_of_send_ct2`) and
re-exports `EkReceivedCt1Sampled::recv_ct1_ack` from `ChunkedRecvCtBraidAck` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CalleeSavedPreserved SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepConj_assoc sepConj_emp
  sepExists_intro ptsTo_append ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk PolyDecoder MlKem Error spqrPolyApi spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent Ct1SentEkReceived Ct2Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn
  SortedSetSliceOwn PolyDecoderOwn PolyEncoderOwn SpqrErrorOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_ptsToU64 relocatable_spqrByteVecOwn
  relocatable_authenticatorOwn relocatable_polyDecoderOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn ChunkedCt2SampledOwn
  dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf LogFilterOff resultErrNicheWord
  ct1SentEkRecvSendCt2Atom ekRecvCt1SampledRecvCt1AckAtom ct1AckRecvEkChunkAtom
  cap_ne_niche_words relocatable_unchunkedCt1SentOwn relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  Ct1SentRecvEkResOwn SendCt2OutOwn Ct1AckRecvEkResOwn ct1SentRecvEkSpec_frameX16
  ct1SentRecvEkSpec_frameX30 ct1SentEkRecvSendCt2Spec ct1SentEkRecvSendCt2Spec_frameX16
  ct1SentEkRecvSendCt2Spec_frameX30 sendCt2EncoderSpec_frameX16 sendCt2EncoderSpec_frameX30
  ekRecvCt1SampledRecvCt1AckSpec ct1AckRecvEkChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk (ct1RecvEkStackNeed ct1_sent_recv_ek_ok)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf (
  sendCt2EncPhysNeed sendCt2EncSlotsNeed sendCt2EncStackNeed send_ct2_encoder_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2 (
  sendCt2PhysNeed sendCt2SlotsNeed sendCt2StackNeed ct1_sent_ek_recv_send_ct2_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (
  pull_front pull_pure_ne pull_pure_len_right pull_sepExists_nat reaches_unpack_reloc
  pure_intro_left reaches_pure_4th ByteVecTail spqrByteVecOwn_unpack reaches_unpack_byteVec
  byteVecTail_reclaim cap_ofNat64_eq_zero_iff ptsTo_48_split ptsTo_48_split3 send_ct2_lengths
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidPure (
  ptsTo_128_split4 ptsTo_64_split2 ptsTo_24_split ptsTo_120_split_self
  polyDecoder_drop_ready ct1_ack_recv_ek_pure
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidOk (
  word64_pair_0 word64_pair_8 pull_regs pull_stackBelow reaches_ret_exact
  eq_vecNone_of_add_one callee_saved_regs_eq ct1AckBaseRegs ct1_ack_ok_branch
)
export LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (
  ekRecvAckPhysNeedOf ekRecvAckSlotsNeedOf ekRecvAckStackNeedOf
  ek_recv_ct1_sampled_recv_ct1_ack_of_send_ct2
)
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30
  ct1SentRecvEkSpec_frameX16 ct1SentRecvEkSpec_frameX30 ct1SentEkRecvSendCt2Spec_frameX16
  ct1SentEkRecvSendCt2Spec_frameX30 sendCt2EncoderSpec_frameX16 sendCt2EncoderSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

private theorem full_to_uninit_len (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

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
private theorem cs_chain4 {rb r1 b1 r2 b2 r3 b3 r4 b4 r_out : MachineRegs}
    (hc1 : CalleeSavedPreserved r1 b1) (hc2 : CalleeSavedPreserved r2 b2)
    (hc3 : CalleeSavedPreserved r3 b3) (hc4 : CalleeSavedPreserved r4 b4)
    (hg : GprSpEq (ct1AckBaseRegs rb) r_out := by exact {})
    (hs0 : SimdEq rb r1 := by exact {}) (hs1 : SimdEq b1 r2 := by exact {})
    (hs2 : SimdEq b2 r3 := by exact {}) (hs3 : SimdEq b3 r4 := by exact {})
    (hs4 : SimdEq b4 r_out := by exact {}) :
    CalleeSavedPreserved (ct1AckBaseRegs rb) r_out :=
  let hs := (((((((hs0.trans (cs_to_simd hc1)).trans hs1).trans (cs_to_simd hc2)).trans hs2).trans
    (cs_to_simd hc3)).trans hs3).trans (cs_to_simd hc4)).trans hs4
  { x19_eq := hg.x19_eq, x20_eq := hg.x20_eq, x21_eq := hg.x21_eq, x22_eq := hg.x22_eq,
    x23_eq := hg.x23_eq, x24_eq := hg.x24_eq, x25_eq := hg.x25_eq, x26_eq := hg.x26_eq,
    x27_eq := hg.x27_eq, x28_eq := hg.x28_eq, x29_eq := hg.x29_eq, sp_eq := hg.sp_eq,
    d8_eq := hs.d8_eq, d9_eq := hs.d9_eq, d10_eq := hs.d10_eq, d11_eq := hs.d11_eq,
    d12_eq := hs.d12_eq, d13_eq := hs.d13_eq, d14_eq := hs.d14_eq, d15_eq := hs.d15_eq }
private theorem cs_ret5 {rb r1 b1 r2 b2 r3 b3 r4 b4 r5 b5 r_out : MachineRegs}
    (hc1 : CalleeSavedPreserved r1 b1) (hc2 : CalleeSavedPreserved r2 b2)
    (hc3 : CalleeSavedPreserved r3 b3) (hc4 : CalleeSavedPreserved r4 b4)
    (hc5 : CalleeSavedPreserved r5 b5)
    (hg : GprSpEq rb r_out := by exact {})
    (hs0 : SimdEq rb r1 := by exact {}) (hs1 : SimdEq b1 r2 := by exact {})
    (hs2 : SimdEq b2 r3 := by exact {}) (hs3 : SimdEq b3 r4 := by exact {})
    (hs4 : SimdEq b4 r5 := by exact {}) (hs5 : SimdEq b5 r_out := by exact {}) :
    CalleeSavedPreserved rb r_out :=
  let hs := (((((((((hs0.trans (cs_to_simd hc1)).trans hs1).trans (cs_to_simd hc2)).trans hs2).trans
    (cs_to_simd hc3)).trans hs3).trans (cs_to_simd hc4)).trans hs4).trans (cs_to_simd hc5)).trans hs5
  { x19_eq := hg.x19_eq, x20_eq := hg.x20_eq, x21_eq := hg.x21_eq, x22_eq := hg.x22_eq,
    x23_eq := hg.x23_eq, x24_eq := hg.x24_eq, x25_eq := hg.x25_eq, x26_eq := hg.x26_eq,
    x27_eq := hg.x27_eq, x28_eq := hg.x28_eq, x29_eq := hg.x29_eq, sp_eq := hg.sp_eq,
    d8_eq := hs.d8_eq, d9_eq := hs.d9_eq, d10_eq := hs.d10_eq, d11_eq := hs.d11_eq,
    d12_eq := hs.d12_eq, d13_eq := hs.d13_eq, d14_eq := hs.d14_eq, d15_eq := hs.d15_eq }
private theorem cs_chain3 {rb r1 b1 r2 b2 r3 b3 r_out : MachineRegs}
    (hc1 : CalleeSavedPreserved r1 b1) (hc2 : CalleeSavedPreserved r2 b2)
    (hc3 : CalleeSavedPreserved r3 b3)
    (hg : GprSpEq (ct1AckBaseRegs rb) r_out := by exact {})
    (hs0 : SimdEq rb r1 := by exact {}) (hs1 : SimdEq b1 r2 := by exact {})
    (hs2 : SimdEq b2 r3 := by exact {}) (hs3 : SimdEq b3 r_out := by exact {}) :
    CalleeSavedPreserved (ct1AckBaseRegs rb) r_out :=
  let hs := (((((hs0.trans (cs_to_simd hc1)).trans hs1).trans (cs_to_simd hc2)).trans hs2).trans
    (cs_to_simd hc3)).trans hs3
  { x19_eq := hg.x19_eq, x20_eq := hg.x20_eq, x21_eq := hg.x21_eq, x22_eq := hg.x22_eq,
    x23_eq := hg.x23_eq, x24_eq := hg.x24_eq, x25_eq := hg.x25_eq, x26_eq := hg.x26_eq,
    x27_eq := hg.x27_eq, x28_eq := hg.x28_eq, x29_eq := hg.x29_eq, sp_eq := hg.sp_eq,
    d8_eq := hs.d8_eq, d9_eq := hs.d9_eq, d10_eq := hs.d10_eq, d11_eq := hs.d11_eq,
    d12_eq := hs.d12_eq, d13_eq := hs.d13_eq, d14_eq := hs.d14_eq, d15_eq := hs.d15_eq }
private theorem cs_none_ret {rb r0 r1 b1 r2 b2 r3 b3 r_out : MachineRegs}
    (h0 : CalleeSavedPreserved (ct1AckBaseRegs rb) r0)
    (hc1 : CalleeSavedPreserved r1 b1) (hc2 : CalleeSavedPreserved r2 b2)
    (hc3 : CalleeSavedPreserved r3 b3)
    (hg : GprSpEq rb r_out := by exact {})
    (hs0 : SimdEq r0 r1 := by exact {}) (hs1 : SimdEq b1 r2 := by exact {})
    (hs2 : SimdEq b2 r3 := by exact {}) (hs3 : SimdEq b3 r_out := by exact {}) :
    CalleeSavedPreserved rb r_out :=
  let hbase : SimdEq rb (ct1AckBaseRegs rb) := {}
  let hs := (((((((hbase.trans (cs_to_simd h0)).trans hs0).trans (cs_to_simd hc1)).trans hs1).trans
    (cs_to_simd hc2)).trans hs2).trans (cs_to_simd hc3)).trans hs3
  { x19_eq := hg.x19_eq, x20_eq := hg.x20_eq, x21_eq := hg.x21_eq, x22_eq := hg.x22_eq,
    x23_eq := hg.x23_eq, x24_eq := hg.x24_eq, x25_eq := hg.x25_eq, x26_eq := hg.x26_eq,
    x27_eq := hg.x27_eq, x28_eq := hg.x28_eq, x29_eq := hg.x29_eq, sp_eq := hg.sp_eq,
    d8_eq := hs.d8_eq, d9_eq := hs.d9_eq, d10_eq := hs.d10_eq, d11_eq := hs.d11_eq,
    d12_eq := hs.d12_eq, d13_eq := hs.d13_eq, d14_eq := hs.d14_eq, d15_eq := hs.d15_eq }
private theorem mono_with_cs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_base r_cur : MachineRegs} {rest P' : SepProp} {Q : BitVec 64 → SepProp}
    (hcs : CalleeSavedPreserved rb_base r_cur)
    (hbranch : CalleeSavedPreserved rb_base r_cur → Reaches onExit pc P' Q)
    (himp : ctx ∗ regsOwn r_cur ∗ rest ⊢ P') :
    Reaches onExit pc (ctx ∗ regsOwn r_cur ∗ rest) Q :=
  Reaches.mono_pre himp (hbranch hcs)

/-! ## 1. Resource Budgets & Byte-Slicing / Ownership Helpers -/

/-- Parameterized physical heap budget for `Ct1Acknowledged::recv_ek_chunk`. -/
@[expose] def ct1AckPhysNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2PN : Nat → Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed self.receiving_ek.ptsNeeded +
    sendCt2PN self.uc.ct1.length + sendCt2EncPhysNeed deps

/-- Parameterized slot heap budget for `Ct1Acknowledged::recv_ek_chunk`. -/
@[expose] def ct1AckSlotsNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2SlN : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed self.receiving_ek.ptsNeeded +
    sendCt2SlN + sendCt2EncSlotsNeed deps

/-- Parameterized stack budget for `Ct1Acknowledged::recv_ek_chunk`. -/
@[expose] def ct1AckStackNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2SN : Nat) : Nat :=
  0x6e0 + Nat.max deps.addChunkSN
    (Nat.max deps.decodedMsgSN
      (Nat.max (ct1RecvEkStackNeed deps)
        (Nat.max sendCt2SN
          (Nat.max (sendCt2EncStackNeed deps)
            (Nat.max deps.deallocSN deps.dropSortedSet16SN)))))

/-! ## 2. `Ct1Acknowledged::recv_ek_chunk` (Parameterized by `send_ct2_ok`) -/

set_option maxHeartbeats 350000 in
private theorem ct1_ack_none_branch
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb r_cur : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_ge : 0x6e0 ≤ rb.sp.toNat)
    (hcs_cur : CalleeSavedPreserved (ct1AckBaseRegs rb) r_cur)
    (stackNeed : Nat) (hsn_ge : 0x6e0 ≤ stackNeed)
    (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (chunk : Chunk) (receivingEk : PolyDecoder)
    (ucBs decBs : List (BitVec 8)) (Huc : SepProp)
    (huc_len : ucBs.length = 128)
    (huc_rec : ∀ dst, dst.toNat + 128 ≤ 2 ^ 64 →
      (ptsTo dst .full ucBs ∗ Huc) ⊢ UnchunkedCt1SentOwn m.Block dst .full self.uc)
    (hdec_len : decBs.length = 400)
    (hdec'_wf : DecoderRecvWf receivingEk)
    (hopt_case : self.recv_ek_chunk K rb.x2 chunk =
      .ok (.stillReceiving { uc := self.uc, receiving_ek := receivingEk }))
    (_hout_al : rb.x0.toNat % 8 = 0) (hout_bnd : rb.x0.toNat + 0x218 ≤ 2 ^ 64)
    (_hself_al : rb.x1.toNat % 8 = 0) (_hself_bnd : rb.x1.toNat + 0x210 ≤ 2 ^ 64)
    (extraLog : SepProp) (pa sa pa2 sa2 physNeed slotsNeed : Nat)
    (hpa_le : pa - physNeed ≤ pa2) (hsa_le : sa - slotsNeed ≤ sa2) :
    Reaches onExit (pl.atomAddr ct1AckRecvEkChunkAtom.id + 0x78#64)
      (ctx ∗ regsOwn r_cur ∗
        StackBelow (rb.sp - 0x6e0#64) (stackNeed - 0x6e0) ∗
        ptsTo (rb.sp - 0x40#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 0x40#64) + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 0x40#64) + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 0x40#64) + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsTo (rb.sp - 0x6e0#64) .full ucBs ∗ Huc ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x80#64) 8 ∗
        PolyDecoderOwn m.Block ((rb.sp - 0x6e0#64) + 0x88#64) .full receivingEk ∗
        SpqrOptByteVecOwn m.Block ((rb.sp - 0x6e0#64) + 0x218#64) .full none ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 0x230#64) 1136 ∗
        ptsTo rb.x1 .full ucBs ∗ ptsTo (rb.x1 + 0x80#64) .full decBs ∗
        ptsToUninit rb.x0 0x218 ∗
        ChunkOwn rb.x3 dqChunk chunk ∗
        m.Heap pa2 sa2 ∗ extraLog)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
          (ct1AckRecvEkChunkSpec F K m.Heap m.Block rb.x0 rb.x1 rb.x3 dqChunk self rb.x2 chunk
            extraLog pa sa physNeed slotsNeed stackNeed).post rb rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1AckRecvEkChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hv198 := hpl.ven_ct1_ack 0x198 (by decide)
  have hv1ec := hpl.ven_ct1_ack 0x1ec (by decide)
  have hv200 := hpl.ven_ct1_ack 0x200 (by decide)
  rw [callee_saved_regs_eq hcs_cur]; dsimp only [ct1AckBaseRegs]
  have hsp_frame64 : (rb.sp - 0x6e0#64) + 0x6a0#64 = rb.sp - 0x40#64 := by bv_omega
  sep_rw [pull_front (SpqrOptByteVecOwn m.Block ((rb.sp - 0x6e0#64) + 0x218#64) .full none)]
  dsimp only [SpqrOptByteVecOwn]
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro noneTail16
  sep_rw [pull_pure_len_right noneTail16 16]
  apply Reaches.pure_left; rintro ⟨_, hnone16⟩
  sep_rw [pull_front (PolyDecoderOwn m.Block ((rb.sp - 0x6e0#64) + 0x88#64) .full receivingEk)]
  refine reaches_unpack_reloc (relocatable_polyDecoderOwn m.Block receivingEk)
    ((rb.sp - 0x6e0#64) + 0x88#64) (by bv_omega) fun dec'Bs Hdec' hdec'_len hdec'_rec => ?_
  rw [ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x230#64) 608 528 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x230#64) 152 456 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x230#64) + 608#64) 120 408 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0x6e0#64) + 0x230#64) + 608#64) + 120#64) 400 8 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps
  have hmc_dec := deps.memcpy_ok .full dec'Bs
  sym_call hmc_dec
  let hcsn1 := hcs
  have huc_sp_split : ptsTo (rb.sp - 0x6e0#64) .full ucBs =
      (ptsToU64 (rb.sp - 0x6e0#64) .full (word64OfBytesLE ucBs 0) ∗
       ptsTo ((rb.sp - 0x6e0#64) + 8#64) .full (ucBs.drop 8)) := by
    unfold ptsToU64
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
    conv_lhs => rw [(List.take_append_drop 8 ucBs).symm]
    rw [ptsTo_append (by simp [huc_len]), show (ucBs.take 8).length = 8 by simp [huc_len]]
  have huc_self_split : ptsTo rb.x1 .full ucBs =
      (ptsTo rb.x1 .full (ucBs.take 8) ∗ ptsTo (rb.x1 + 8#64) .full (ucBs.drop 8)) := by
    conv_lhs => rw [(List.take_append_drop 8 ucBs).symm]
    rw [ptsTo_append (by simp [huc_len]), show (ucBs.take 8).length = 8 by simp [huc_len]]
  rw [huc_sp_split, huc_self_split,
      ptsTo_120_split_self (rb.x1 + 8#64)
        (add_ofNat_bound (n1 := 8) (n2 := 120) (by omega)) (by simp [huc_len]),
      ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x490#64) 64 56 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x490#64) 32 32 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x490#64) 16 16 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x490#64) + 32#64) 16 16 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x490#64) + 64#64) 32 24 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x490#64) + 64#64) 16 16 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0x6e0#64) + 0x490#64) + 64#64) + 32#64) 16 8 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps
  have hm490 := (ptsTo_120_split_self ((rb.sp - 0x6e0#64) + 0x490#64) (t := ucBs.drop 8)
    (by bv_omega) (by simp [huc_len])).symm
  try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm490
  sep_rw [Entails.of_eq hm490]
  have hdec'_508 : ptsTo ((rb.sp - 0x6e0#64) + 0x508#64) .full dec'Bs =
      (ptsTo ((rb.sp - 0x6e0#64) + 0x508#64) .full (dec'Bs.take 336) ∗
       ptsTo ((rb.sp - 0x6e0#64) + 0x658#64) .full (dec'Bs.drop 336)) := by
    conv_lhs => rw [(List.take_append_drop 336 dec'Bs).symm]
    rw [ptsTo_append (by simp [hdec'_len])]
    have hl336 : (dec'Bs.take 336).length = 336 := by simp [hdec'_len]
    rw [hl336]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hdec'_508]
  have hmerge_456 :
      (ptsTo ((rb.sp - 0x6e0#64) + 0x490#64) .full (ucBs.drop 8) ∗
       ptsTo ((rb.sp - 0x6e0#64) + 0x508#64) .full (dec'Bs.take 336)) =
      ptsTo ((rb.sp - 0x6e0#64) + 0x490#64) .full (ucBs.drop 8 ++ dec'Bs.take 336) := by
    simpa [huc_len, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_append (addr := (rb.sp - 0x6e0#64) + 0x490#64) (dq := .full)
        (bs1 := ucBs.drop 8) (bs2 := dec'Bs.take 336)
        (by simp [huc_len, hdec'_len])).symm
  sep_rw [hmerge_456]
  have hmc2 := deps.memcpy_ok .full (ucBs.drop 8 ++ dec'Bs.take 336)
  sym_call hmc2
  let hcsn2 := hcs
  rw [ptsToUninit_split2 rb.x0 8 0x210 (by decide),
      ptsToUninit_split2 (rb.x0 + 8#64) 0x1c8 72 (by decide),
      ptsToUninit_split2 ((rb.x0 + 8#64) + 0x1c8#64) 64 8 (by decide),
      ptsToUninit_split2 ((rb.x0 + 8#64) + 0x1c8#64) 32 32 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [pull_front (ptsToUninit (rb.x0 + 0x210#64) 8)]
  refine Reaches.materialize_uninit (rb.x0 + 0x210#64) 8 fun tail8 htail8 => ?_
  sym_steps
  have hmc3 := deps.memcpy_ok .full (ucBs.drop 8 ++ dec'Bs.take 336)
  sym_call hmc3
  let hcsn3 := hcs
  have hdec'_88 : ptsTo ((rb.sp - 0x6e0#64) + 0x88#64) .full dec'Bs =
      (ptsTo ((rb.sp - 0x6e0#64) + 0x88#64) .full (dec'Bs.take 336) ∗
       ptsTo ((rb.sp - 0x6e0#64) + 0x1d8#64) .full (dec'Bs.drop 336)) := by
    conv_lhs => rw [(List.take_append_drop 336 dec'Bs).symm]
    rw [ptsTo_append (by simp [hdec'_len])]
    have hl336 : (dec'Bs.take 336).length = 336 := by simp [hdec'_len]
    rw [hl336]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hdec'_88, ptsTo_64_split2 ((rb.sp - 0x6e0#64) + 0x1d8#64) (by bv_omega)
        (by simp [hdec'_len])]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps
  have hm1d0 := (ptsTo_64_split2 (rb.x0 + 0x1d0#64) (bs := dec'Bs.drop 336)
    (add_ofNat_bound (n1 := 0x1d0) (n2 := 64) (by omega)) (by simp [hdec'_len])).symm
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm1d0
  sep_rw [Entails.of_eq hm1d0]
  have hout_split : ptsTo (rb.x0 + 8#64) .full (ucBs.drop 8 ++ dec'Bs.take 336) =
      (ptsTo (rb.x0 + 8#64) .full (ucBs.drop 8) ∗
       ptsTo (rb.x0 + 0x80#64) .full (dec'Bs.take 336)) := by
    rw [ptsTo_append (by simp [huc_len, hdec'_len])]
    have hl120 : (ucBs.drop 8).length = 120 := by simp [huc_len]
    rw [hl120]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hout_uc :
      (ptsTo rb.x0 .full (leBytes64 (word64OfBytesLE ucBs 0)) ∗
       ptsTo (rb.x0 + 8#64) .full (ucBs.drop 8) ∗ Huc) ⊢
      UnchunkedCt1SentOwn m.Block rb.x0 .full self.uc := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, ← sepConj_assoc]
    have hm : (ptsTo rb.x0 .full (ucBs.take 8) ∗ ptsTo (rb.x0 + 8#64) .full (ucBs.drop 8)) =
        ptsTo rb.x0 .full ucBs := by
      conv_rhs => rw [(List.take_append_drop 8 ucBs).symm]
      rw [ptsTo_append (by simp [huc_len]), show (ucBs.take 8).length = 8 by simp [huc_len]]
    rw [hm]; exact huc_rec rb.x0 (by omega)
  have hout_dec :
      (ptsTo (rb.x0 + 0x80#64) .full (dec'Bs.take 336) ∗
       ptsTo (rb.x0 + 0x1d0#64) .full (dec'Bs.drop 336) ∗ Hdec') ⊢
      PolyDecoderOwn m.Block (rb.x0 + 0x80#64) .full receivingEk := by
    rw [← sepConj_assoc]
    have hm : (ptsTo (rb.x0 + 0x80#64) .full (dec'Bs.take 336) ∗
        ptsTo (rb.x0 + 0x1d0#64) .full (dec'Bs.drop 336)) =
        ptsTo (rb.x0 + 0x80#64) .full dec'Bs := by
      have hl336 : (dec'Bs.take 336).length = 336 := by simp [hdec'_len]
      simpa [hl336, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        (ptsTo_append (addr := rb.x0 + 0x80#64) (dq := .full)
          (bs1 := dec'Bs.take 336) (bs2 := dec'Bs.drop 336)
          (by simp [hdec'_len])).symm
    rw [hm]
    exact hdec'_rec (rb.x0 + 0x80#64) (add_ofNat_bound (n1 := 0x80) (n2 := 0x190) (by omega))
  have hmx1 := (ptsTo_120_split_self (rb.x1 + 8#64) (t := ucBs.drop 8)
    (add_ofNat_bound (n1 := 8) (n2 := 120) (by omega)) (by simp [huc_len])).symm
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmx1
  rw [hout_split]
  sep_rw [Entails.of_eq hmx1, Entails.of_eq huc_self_split.symm]
  sep_rw [hout_uc, hout_dec]
  have hself_reclaim :
      (ptsTo rb.x1 .full ucBs ∗ ptsTo (rb.x1 + 0x80#64) .full decBs) ⊢
      |==> ptsToUninit rb.x1 0x210 := by
    rw [ptsToUninit_split2 rb.x1 0x80 0x190 (by decide)]; sep_frame
  sep_rw [hself_reclaim,
    full_to_uninit_len ((rb.sp - 0x6e0#64) + 8#64) (ucBs.drop 8) 120 (by simp [huc_len]),
    full_to_uninit_len ((rb.sp - 0x6e0#64) + 136#64) (dec'Bs.take 336) 336 (by simp [hdec'_len]),
    full_to_uninit_len ((rb.sp - 0x6e0#64) + 544#64) noneTail16 16 hnone16,
    full_to_uninit_len ((rb.sp - 0x6e0#64) + 712#64) (ucBs.drop 8 ++ dec'Bs.take 336) 456
      (by simp [huc_len, hdec'_len]),
    full_to_uninit_len ((rb.sp - 0x6e0#64) + 1168#64) (ucBs.drop 8 ++ dec'Bs.take 336) 456
      (by simp [huc_len, hdec'_len]),
    full_to_uninit_len ((rb.sp - 0x6e0#64) + 1624#64) (dec'Bs.drop 336) 64 (by simp [hdec'_len])]
  try rw [← hsp_frame64]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_stack_free
  simp only [word64_pair_0, word64_pair_8]
  sep_rw [pull_regs, pull_stackBelow]
  refine reaches_ret_exact (cs_none_ret hcs_cur hcsn1 hcsn2 hcsn3) ?_
  dsimp only [ct1AckRecvEkChunkSpec]
  rw [hopt_case]; dsimp only [Ct1AckRecvEkResOwn]
  have hres_pack :
      (UnchunkedCt1SentOwn m.Block rb.x0 .full self.uc ∗
       PolyDecoderOwn m.Block (rb.x0 + 0x80#64) .full receivingEk ∗
       ptsTo (rb.x0 + 0x210#64) .full tail8) ⊢
      (∃ₛ tail : List (BitVec 8),
        ⌜rb.x0.toNat + 0x218 ≤ 2 ^ 64 ∧ tail.length = 8 ∧ DecoderRecvWf receivingEk⌝ ∗
        UnchunkedCt1SentOwn m.Block rb.x0 .full self.uc ∗
        PolyDecoderOwn m.Block (rb.x0 + 0x80#64) .full receivingEk ∗
        ptsTo (rb.x0 + 0x210#64) .full tail) := by
    apply Entails.trans _ (sepExists_intro _ tail8)
    exact pure_intro_left ⟨hout_bnd, htail8, hdec'_wf⟩
  sep_rw [hres_pack]
  apply Entails.trans _ (Carbon.bupd_intro _)
  apply Entails.trans _ (sepExists_intro _ pa2)
  apply Entails.trans _ (sepExists_intro _ sa2)
  refine Entails.trans ?_ (pure_intro_left ⟨hpa_le, hsa_le⟩)
  sep_cancel

set_option maxHeartbeats 350000 in
/-- `AbiCallOk` for `Ct1Acknowledged::recv_ek_chunk`, parameterized by `send_ct2`. -/
theorem ct1_ack_recv_ek_chunk_of_send_ct2
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sendCt2PN : Nat → Nat) (sendCt2SlN sendCt2SN : Nat)
    (hsend_ct2 : ∀ outPtr selfPtr self res dqLog logVal pa sa,
      AbiCallOk onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id) ctx
        (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
          (LogFilterOff pl dqLog logVal) pa sa (sendCt2PN self.ct1.length) sendCt2SlN sendCt2SN))
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1AckRecvEkChunkAtom.id) ctx
      (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self ep chunk
        (LogFilterOff pl dqLog logVal) pa sa
        (ct1AckPhysNeedOf deps sendCt2PN self)
        (ct1AckSlotsNeedOf deps sendCt2SlN self)
        (ct1AckStackNeedOf deps sendCt2SN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1AckRecvEkChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hv5c := hpl.ven_ct1_ack 0x5c (by decide); have hv68 := hpl.ven_ct1_ack 0x68 (by decide)
  have hv74 := hpl.ven_ct1_ack 0x74 (by decide); have hv94 := hpl.ven_ct1_ack 0x94 (by decide)
  have hvfc := hpl.ven_ct1_ack 0xfc (by decide); have hv140 := hpl.ven_ct1_ack 0x140 (by decide)
  have hv154 := hpl.ven_ct1_ack 0x154 (by decide); have hv168 := hpl.ven_ct1_ack 0x168 (by decide)
  have hv180 := hpl.ven_ct1_ack 0x180 (by decide); have hv198 := hpl.ven_ct1_ack 0x198 (by decide)
  have hv1ec := hpl.ven_ct1_ack 0x1ec (by decide); have hv200 := hpl.ven_ct1_ack 0x200 (by decide)
  have hv248 := hpl.ven_ct1_ack 0x248 (by decide)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ct1AckRecvEkChunkSpec, ct1AckPhysNeedOf, ct1AckSlotsNeedOf, ct1AckStackNeedOf]
  refine reaches_pure_4th
    fun ⟨hx0, hx1, hx2, hx3, hnop, hdec_wf, hout_al, hout_bnd, hself_al, hself_bnd,
         hchk_bnd, hpn, hsln⟩ => ?_
  obtain ⟨receivingEk, optMsg, hadd_ok, hdec_ok, hopt_case⟩ := ct1_ack_recv_ek_pure hnop
  subst hx0 hx1 hx2 hx3
  sep_rw [pull_front (UnchunkedCt1SentOwn m.Block rb.x1 .full self.uc)]
  refine reaches_unpack_reloc (relocatable_unchunkedCt1SentOwn m.Block self.uc) rb.x1 (by omega)
    fun ucBs Huc huc_len huc_rec => ?_
  sep_rw [pull_front (PolyDecoderOwn m.Block (rb.x1 + 0x80#64) .full self.receiving_ek)]
  refine reaches_unpack_reloc (relocatable_polyDecoderOwn m.Block self.receiving_ek)
    (rb.x1 + 0x80#64) (add_ofNat_bound (n1 := 0x80) (n2 := 0x190) (by omega))
    fun decBs Hdec hdec_len hdec_rec => ?_
  rw [ptsTo_128_split4 rb.x1 (by omega) huc_len]
  sym_stack_alloc 0x6e0
  have hsp_frame64 : (rb.sp - 0x6e0#64) + 0x6a0#64 = rb.sp - 0x40#64 := by bv_omega
  have hsp_sub2 : (rb.sp - 64#64) - 1696#64 = rb.sp - 0x6e0#64 := by bv_omega
  rw [ptsToUninit_split2 (rb.sp - 0x6e0#64) 0x6a0 0x40 (by decide),
      hsp_frame64,
      ptsToUninit_split2 (rb.sp - 0x40#64) 16 48 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x40#64) + 16#64) 16 32 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x40#64) + 16#64) + 16#64) 16 16 (by decide),
      ptsToUninit_split2 (rb.sp - 0x6e0#64) 0x80 1568 (by decide),
      ptsToUninit_split2 (rb.sp - 0x6e0#64) 32 96 (by decide),
      ptsToUninit_split2 (rb.sp - 0x6e0#64) 8 24 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 32#64) 32 64 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 32#64) + 32#64) 32 32 (by decide),
      ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x80#64) 8 1560 (by decide),
      ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x80#64) + 8#64) 0x190 1160 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0x6e0#64) + 0x80#64) + 8#64) + 0x190#64) 24 1136 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps to 0x18
  rw [hsp_sub2]
  sym_steps to 0x48
  have hsp0_32 :
      (ptsTo (rb.sp - 0x6e0#64) .full (leBytes64 0#64) ∗
        ptsToUninit ((rb.sp - 0x6e0#64) + 8#64) 24) ⊢
        |==> ptsToUninit (rb.sp - 0x6e0#64) 32 := by
    rw [ptsToUninit_split2 (rb.sp - 0x6e0#64) 8 24 (by decide)]; sep_frame
  sep_rw [hsp0_32]
  sym_steps
  have hmc1 := deps.memcpy_ok .full decBs
  sym_call hmc1
  let hcs1 := hcs
  have hsp88_al :
      ((rb.sp - 0x6e0#64) + 0x88#64).toNat % 8 = 0 ∧
        ((rb.sp - 0x6e0#64) + 0x88#64).toNat + 0x190 ≤ 2 ^ 64 := by
    constructor <;> bv_omega
  have hsp218_al :
      ((rb.sp - 0x6e0#64) + 0x218#64).toNat % 8 = 0 ∧
        ((rb.sp - 0x6e0#64) + 0x218#64).toNat + 24 ≤ 2 ^ 64 := by
    constructor <;> bv_omega
  sep_rw [hdec_rec ((rb.sp - 0x6e0#64) + 0x88#64) hsp88_al.2]
  sym_steps
  have hdec_poly_wf : PolyDecoderWf self.receiving_ek := hdec_wf.1
  have hadd_pa : deps.addChunkPhysNeed ≤ pa := by omega
  have hadd_sa : deps.addChunkSlotsNeed ≤ sa := by omega
  have hadd_call := deps.poly_add_chunk_ok ((rb.sp - 0x6e0#64) + 0x88#64) rb.x3 dqChunk
    self.receiving_ek receivingEk chunk pa sa
  sym_call hadd_call
  let hcs2 := hcs
  sep_rw [pull_sepExists_nat]
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa1
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro sa1
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa1, hsa1, hdec'_poly_wf, hpts_eq⟩
  have hdec'_wf : DecoderRecvWf receivingEk := ⟨hdec'_poly_wf, by rw [hpts_eq]; exact hdec_wf.2⟩
  sym_steps
  have hmsg_pa : deps.decodedMsgPhysNeed receivingEk.ptsNeeded ≤ pa1 := by rw [hpts_eq]; omega
  have hmsg_sa : deps.decodedMsgSlotsNeed receivingEk.ptsNeeded ≤ sa1 := by rw [hpts_eq]; omega
  have hmsg_call := deps.poly_decoded_msg_ok ((rb.sp - 0x6e0#64) + 0x88#64)
    ((rb.sp - 0x6e0#64) + 0x218#64) .full receivingEk optMsg pa1 sa1
  sym_call hmsg_call
  let hcs3 := hcs
  sep_rw [pull_sepExists_nat]
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa2
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro sa2
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa2, hsa2⟩
  rw [hpts_eq] at hpa2 hsa2
  sep_rw [Entails.of_eq (ptsTo_128_split4 rb.x1 (by omega) huc_len).symm,
    Entails.of_eq (ptsTo_128_split4 (rb.sp - 0x6e0#64) (by bv_omega) huc_len).symm]
  cases optMsg with
  | none =>
    sep_rw [pull_regs, pull_front ctx]
    refine mono_with_cs (cs_chain3 hcs1 hcs2 hcs3)
      (fun hcs_cur => ct1_ack_none_branch hpl hctx deps rb _ hsp (by bv_omega) hcs_cur
        (ct1AckStackNeedOf deps sendCt2SN) (by dsimp only [ct1AckStackNeedOf]; omega)
        dqChunk self chunk receivingEk ucBs decBs Huc huc_len huc_rec hdec_len hdec'_wf
        hopt_case hout_al hout_bnd hself_al hself_bnd (LogFilterOff pl dqLog logVal)
        pa sa pa2 sa2 (ct1AckPhysNeedOf deps sendCt2PN self)
        (ct1AckSlotsNeedOf deps sendCt2SlN self)
        (by dsimp only [ct1AckPhysNeedOf] at *; omega)
        (by dsimp only [ct1AckSlotsNeedOf] at *; omega)) ?_
    dsimp only [ct1AckStackNeedOf]
    sep_perm
  | some decoded =>
    dsimp only [SpqrOptByteVecOwn] at hopt_case ⊢
    obtain ⟨hrek_nop, hrek_case⟩ := hopt_case
    have hself_reclaim :
        (ptsTo rb.x1 .full ucBs ∗ ptsTo (rb.x1 + 0x80#64) .full decBs) ⊢
        |==> ptsToUninit rb.x1 0x210 := by
      rw [ptsToUninit_split2 rb.x1 0x80 0x190 (by decide)]; sep_frame
    sep_rw [hself_reclaim, huc_rec (rb.sp - 0x6e0#64) (by bv_omega)]
    sep_rw [pull_front (SpqrByteVecOwn m.Block ((rb.sp - 0x6e0#64) + 0x218#64) .full decoded)]
    unfold SpqrByteVecOwn
    rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro decCap
    rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro decBuf
    sep_rw [pull_front (⌜((rb.sp - 0x6e0#64) + 0x218#64).toNat + 24 ≤ 2 ^ 64 ∧
      decoded.length ≤ decCap ∧ decCap < 2 ^ 63 ∧ decBuf ≠ 0#64 ∧ decBuf.toNat + decCap ≤ 2 ^ 64⌝)]
    apply Reaches.pure_left; rintro ⟨hdec_hb, hdec_le, hdec_cap, hdec_ne, hdec_buf⟩
    let decHeap : SepProp :=
      if decCap = 0 then emp
      else ptsTo decBuf .full decoded ∗
        (if (Carbon.Dfrac.full : Carbon.Dfrac) = .full then
          ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
            m.Block decBuf decCap
         else emp)
    sym_steps
    sym_branch hcmn_some
    · exact False.elim ((cap_ne_niche_words hdec_cap).1 (eq_vecNone_of_add_one hcmn_some))
    · have hdec_repack :
          (ptsTo ((rb.sp - 0x6e0#64) + 0x218#64) .full (leBytes64 (BitVec.ofNat 64 decCap)) ∗
            ptsToU64 (((rb.sp - 0x6e0#64) + 0x218#64) + 8#64) .full decBuf ∗
            ptsToU64 (((rb.sp - 0x6e0#64) + 0x218#64) + 16#64) .full
              (BitVec.ofNat 64 decoded.length) ∗
            decHeap) ⊢
          SpqrByteVecOwn m.Block ((rb.sp - 0x6e0#64) + 0x218#64) .full decoded := by
        unfold SpqrByteVecOwn ptsToU64; dsimp only [decHeap]
        apply Entails.trans _ (sepExists_intro _ decCap)
        apply Entails.trans _ (sepExists_intro _ decBuf)
        refine Entails.trans ?_
          (pure_intro_left ⟨hdec_hb, hdec_le, hdec_cap, hdec_ne, hdec_buf⟩)
        sep_perm
      sep_rw [hdec_repack]
      rw [ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x230#64) 608 528 (by decide),
          ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x230#64) 24 584 (by decide),
          ptsToUninit_split2 ((rb.sp - 0x6e0#64) + 0x230#64) 16 8 (by decide),
          ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x230#64) + 24#64) 0x80 456 (by decide),
          ptsToUninit_split2 (((rb.sp - 0x6e0#64) + 0x230#64) + 608#64) 0x80 400 (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have hsp0_al :
          (rb.sp - 0x6e0#64).toNat % 8 = 0 ∧ (rb.sp - 0x6e0#64).toNat + 0x80 ≤ 2 ^ 64 ∧
          ((rb.sp - 0x6e0#64) + 0x490#64).toNat % 8 = 0 ∧
          ((rb.sp - 0x6e0#64) + 0x490#64).toNat + 0x80 ≤ 2 ^ 64 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_omega
      sym_steps
      have hrek_call := ct1_sent_recv_ek_ok hpl hctx deps
        ((rb.sp - 0x6e0#64) + 0x490#64) (rb.sp - 0x6e0#64) ((rb.sp - 0x6e0#64) + 0x218#64)
        self.uc rb.x2 decoded pa2 sa2
      sym_call hrek_call
      let hcs4 := hcs
      sep_rw [pull_sepExists_nat]
      rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa3
      rw [sepConj_assoc]; apply Reaches.pure_left; intro hpa3
      rcases hrek_eq : self.uc.recv_ek K rb.x2 decoded with ⟨err | p⟩ | uc'
      · -- `.error (.err err)` branch (`0x98..0xb4`, `0x22c..0x260`)
        simp only [hrek_eq] at hrek_case ⊢
        dsimp only [Ct1SentRecvEkResOwn]
        rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_left]
        apply Reaches.exists_left; intro errPad96
        sep_rw [pull_pure_len_right errPad96 96]
        apply Reaches.pure_left; rintro ⟨_, herrPad96⟩
        sep_rw [pull_front (SpqrErrorOwn (((rb.sp - 0x6e0#64) + 0x490#64) + 8#64) .full err)]
        unfold SpqrErrorOwn
        rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro errBs
        rw [sepConj_assoc]
        apply Reaches.pure_left; rintro ⟨_, herr_match⟩
        rw [ptsTo_24_split (((rb.sp - 0x6e0#64) + 0x490#64) + 8#64)
              (by bv_omega) herr_match.1,
            ptsToUninit_split2 rb.x0 32 504 (by decide),
            ptsToUninit_split2 rb.x0 8 24 (by decide),
            ptsToUninit_split2 (rb.x0 + 8#64) 16 8 (by decide)]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        sep_rw [pull_front (ptsToUninit (rb.x0 + 0x20#64) 504)]
        refine Reaches.materialize_uninit (rb.x0 + 0x20#64) 504 fun tail504 htail504 => ?_
        sep_rw [polyDecoder_drop_ready m.Block ((rb.sp - 0x6e0#64) + 0x88#64) receivingEk]
        rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro sets16
        sep_rw [pull_front (⌜sets16.length = 16⌝)]
        apply Reaches.pure_left; intro hsets16
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        sym_steps
        have hdrop := deps.drop_sorted_set16_ok ((rb.sp - 0x6e0#64) + 0x88#64) sets16 pa3 sa2 hsets16
        sym_call hdrop
        let hcs5 := hcs
        sep_rw [pull_sepExists_nat]
        rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa4
        rw [sepConj_assoc]; apply Reaches.pure_left; intro hpa4
        sym_steps
        sep_rw [full_to_uninit_len ((rb.sp - 0x6e0#64) + 1200#64) errPad96 96 herrPad96]
        try rw [← hsp_frame64]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        sym_stack_free
        simp only [word64_pair_0, word64_pair_8]
        sep_rw [pull_regs, pull_stackBelow]
        refine reaches_ret_exact (cs_ret5 hcs1 hcs2 hcs3 hcs4 hcs5) ?_
        rw [hrek_case]; dsimp only [Ct1AckRecvEkResOwn]
        have he24 :
            (ptsTo (rb.x0 + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
             ptsTo (rb.x0 + 24#64) .full (leBytes64 (word64OfBytesLE errBs 16))) =
            ptsTo (rb.x0 + 8#64) .full errBs := by
          have hs := ptsTo_24_split (rb.x0 + 8#64)
            (add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)) herr_match.1
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs
          exact hs.symm
        sep_rw [Entails.of_eq he24]
        apply Entails.trans _ (Carbon.bupd_intro _)
        apply Entails.trans _ (sepExists_intro _ pa4)
        apply Entails.trans _ (sepExists_intro _ sa2)
        refine Entails.trans ?_ (pure_intro_left ⟨by omega, by omega⟩)
        sep_cancel
        apply Entails.trans _ (sepExists_intro _ tail504)
        refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, htail504⟩)
        unfold SpqrErrorOwn ptsToU64
        sep_cancel
        apply Entails.trans _ (sepExists_intro _ errBs)
        refine Entails.trans ?_
          (pure_intro_left ⟨add_ofNat_bound (n1 := 8) (n2 := 24) (by omega), herr_match⟩)
        sep_cancel
      · -- `.error (.panic p)`: ruled out by `hnop`
        simp only [hrek_eq] at hrek_case
      · -- `.ok uc'` branch (`0x98..0x184`, `0x244..0x260`)
        simp only [hrek_eq] at hrek_case ⊢
        dsimp only [Ct1SentRecvEkResOwn]
        sep_rw [pull_regs, pull_front ctx]
        refine mono_with_cs (cs_chain4 hcs1 hcs2 hcs3 hcs4)
          (fun hcs_cur => ct1_ack_ok_branch hpl hctx deps sendCt2PN sendCt2SlN sendCt2SN
            (ct1AckStackNeedOf deps sendCt2SN)
            (Nat.add_le_add_left
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) 0x6e0)
            hsend_ct2 rb _ hsp (by bv_omega) hcs_cur
            dqChunk self chunk receivingEk decoded uc' dqLog logVal
            pa sa pa3 sa2 (ct1AckPhysNeedOf deps sendCt2PN self)
            (ct1AckSlotsNeedOf deps sendCt2SlN self)
            hout_al hout_bnd hrek_eq hrek_case
            (by dsimp only [ct1AckPhysNeedOf] at *; omega)
            (by dsimp only [ct1AckSlotsNeedOf] at *; omega)) ?_
        dsimp only [ct1AckStackNeedOf]
        sep_perm

section ConcreteContracts
variable {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

@[expose] def ekRecvAckPhysNeed (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat → Nat :=
  ekRecvAckPhysNeedOf deps (sendCt2PhysNeed deps)
@[expose] def ekRecvAckSlotsNeed (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  ekRecvAckSlotsNeedOf deps (sendCt2SlotsNeed deps)
@[expose] def ekRecvAckStackNeed (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  ekRecvAckStackNeedOf deps (sendCt2StackNeed deps)
@[expose] def ct1AckPhysNeed (deps : SpqrRecvDeps F K onExit pl ctx m) :
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F) → Nat :=
  ct1AckPhysNeedOf deps (sendCt2PhysNeed deps)
@[expose] def ct1AckSlotsNeed (deps : SpqrRecvDeps F K onExit pl ctx m) :
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F) → Nat :=
  ct1AckSlotsNeedOf deps (sendCt2SlotsNeed deps)
@[expose] def ct1AckStackNeed (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  ct1AckStackNeedOf deps (sendCt2StackNeed deps)

theorem ek_recv_ct1_sampled_recv_ct1_ack_ok [SepPersistent ctx]
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)) (ep : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ekRecvCt1SampledRecvCt1AckAtom.id) ctx
      (ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block outPtr selfPtr self ep res
        (LogFilterOff pl dqLog logVal) pa sa (ekRecvAckPhysNeed deps self.uc.ct1.length)
        (ekRecvAckSlotsNeed deps) (ekRecvAckStackNeed deps)) :=
  ek_recv_ct1_sampled_recv_ct1_ack_of_send_ct2 hpl hctx deps
    (sendCt2PhysNeed deps) (sendCt2SlotsNeed deps) (sendCt2StackNeed deps)
    (ct1_sent_ek_recv_send_ct2_ok hpl hctx deps) outPtr selfPtr self ep res dqLog logVal pa sa

theorem ct1_ack_recv_ek_chunk_ok [SepPersistent ctx]
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) (ep : Epoch) (chunk : Chunk)
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1AckRecvEkChunkAtom.id) ctx
      (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self ep chunk
        (LogFilterOff pl dqLog logVal) pa sa (ct1AckPhysNeed deps self)
        (ct1AckSlotsNeed deps self) (ct1AckStackNeed deps)) :=
  ct1_ack_recv_ek_chunk_of_send_ct2 hpl hctx deps
    (sendCt2PhysNeed deps) (sendCt2SlotsNeed deps) (sendCt2StackNeed deps)
    (ct1_sent_ek_recv_send_ct2_ok hpl hctx deps)
    outPtr selfPtr chunkPtr dqChunk self ep chunk dqLog logVal pa sa

end ConcreteContracts

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid
