/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2b
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2c
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame

/-!
# `RatchetState::consume_message_key` `take_skipped_key` Found Path (`Protocol.DoubleRatchet2d`)

Proves the `counter < ck.index` skipped-key FOUND path (`+0x04c .. +0x0b0` -> `+0x614 .. +0x7b0`)
of `P109` in [LibsignalBinary](../../../README.md). The not-found
(`DuplicatedMessage`) path is proved via VDec in `DoubleRatchet2b`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepImp_mp_symm
  sepExists_intro sepExists_mono emp_sepConj sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memmoveInBufSpec memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey MessageKeyGenerator MessageType ReceiverChain RatchetState
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.SessionModel.AdvanceAndFrame (mem_of_getElem?_some)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  PublicKeyAt RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  VecProtoChainOwn OptSenderChainAt RatchetStateOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo ptsToU64_pair_eq
  ofNat64_eq_zero_iff ofNat64_add_one_ne_zero SimdCsEq simdCsEq_upd simdCsEq_step simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  reaches_bind_framed ofNat64_sub_one leBytes128_pair64
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGenVal)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  findRecvChainIdxAtom ratchetConsumeMessageKeyAtom ConsumeMessageKeyResultOwn
  findReceiverChainIndexSpec findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
  protoChainSliceOwn_split findIdx_lt_length
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ConsumeSavedRegs OptVecBlock reloc_protoMessageKeySlice protoMessageKeySliceOwn_split
  protoMessageKeySliceOwn_append protoChainSliceOwn_set vecProtoChain_payload_split
  pack_ratchetState_full writeSlice_erase_104 reaches_vec_payload_to_optBlock
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2b (
  findIdx?_some_spec take_append_drop_succ_eq_eraseIdx consumeMessageKey_lt_key_some
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2c (
  reassemble_seed_cap_ptr merge_sp_0_2_3 dealloc_c_6a0 dealloc_m_6b4 dealloc_i_6d4 sret_write_ok_718
)

attribute [local simp]
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30

/-! ## 1. Stack Split & Header-Pack Helpers for `+0x614 .. +0x718` -/

private theorem sp_split_384_take (p : BitVec 64) :
    ptsToUninit p 0x180 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 36 ∗ ptsToUninit (p + 40#64) 8 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 4 ∗
        ptsToUninit (p + 76#64) 4 ∗ ptsToUninit (p + 80#64) 8 ∗ ptsToUninit (p + 88#64) 16 ∗
        ptsToUninit (p + 104#64) 56 ∗ ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 48 ∗
        ptsToUninit (p + 224#64) 32 ∗ ptsToUninit (p + 256#64) 16 ∗ ptsToUninit (p + 272#64) 112) := by
  rw [ptsToUninit_add (addr := p) (m := 4) (n := 380) (by decide),
      ptsToUninit_add (addr := p + 4#64) (m := 36) (n := 344) (by decide),
      ptsToUninit_add (addr := (p + 4#64) + 36#64) (m := 8) (n := 336) (by decide),
      ptsToUninit_add (addr := ((p + 4#64) + 36#64) + 8#64) (m := 16) (n := 320) (by decide),
      ptsToUninit_add (addr := (((p + 4#64) + 36#64) + 8#64) + 16#64) (m := 8) (n := 312) (by decide),
      ptsToUninit_add (addr := ((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) (m := 4) (n := 308) (by decide),
      ptsToUninit_add (addr := (((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) (m := 4) (n := 304) (by decide),
      ptsToUninit_add (addr := ((((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) (m := 8) (n := 296) (by decide),
      ptsToUninit_add (addr := (((((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) (m := 16) (n := 280) (by decide),
      ptsToUninit_add (addr := ((((((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) (m := 56) (n := 224) (by decide),
      ptsToUninit_add (addr := (((((((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) + 56#64) (m := 16) (n := 208) (by decide),
      ptsToUninit_add (addr := ((((((((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) + 56#64) + 16#64) (m := 48) (n := 160) (by decide),
      ptsToUninit_add (addr := (((((((((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) + 56#64) + 16#64) + 48#64) (m := 32) (n := 128) (by decide),
      ptsToUninit_add (addr := ((((((((((((p + 4#64) + 36#64) + 8#64) + 16#64) + 8#64) + 4#64) + 4#64) + 8#64) + 16#64) + 56#64) + 16#64) + 48#64) + 32#64) (m := 16) (n := 112) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem sp_join_48_224 (p : BitVec 64) :
    (ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗
      ptsToUninit (p + 72#64) 4 ∗ ptsToUninit (p + 76#64) 4 ∗ ptsToUninit (p + 80#64) 16 ∗
      ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 56 ∗ ptsToUninit (p + 160#64) 16 ∗
      ptsToUninit (p + 176#64) 48) = ptsToUninit (p + 48#64) 176 := by
  have j1 := ptsToUninit_add (addr := p + 160#64) (m := 16) (n := 48) (by decide)
  have j2 := ptsToUninit_add (addr := p + 104#64) (m := 56) (n := 64) (by decide)
  have j3 := ptsToUninit_add (addr := p + 96#64) (m := 8) (n := 120) (by decide)
  have j4 := ptsToUninit_add (addr := p + 80#64) (m := 16) (n := 128) (by decide)
  have j5 := ptsToUninit_add (addr := p + 76#64) (m := 4) (n := 144) (by decide)
  have j6 := ptsToUninit_add (addr := p + 72#64) (m := 4) (n := 148) (by decide)
  have j7 := ptsToUninit_add (addr := p + 64#64) (m := 8) (n := 152) (by decide)
  have j8 := ptsToUninit_add (addr := p + 56#64) (m := 8) (n := 160) (by decide)
  have j9 := ptsToUninit_add (addr := p + 48#64) (m := 8) (n := 168) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at j1 j2 j3 j4 j5 j6 j7 j8 j9
  rw [← j1, ← j2, ← j3, ← j4, ← j5, ← j6, ← j7, ← j8, ← j9]

private theorem pack_mk_hdr104 (curPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) (q16 : List (BitVec 8))
    (w11 : BitVec 64) (kCtr : BitVec 32) (padMk : List (BitVec 8))
    (_hbnd : curPtr.toNat + 104 ≤ 2 ^ 64) (hq16 : q16.length = 16) (hpad : padMk.length = 4) :
    ∃ hdr104 : List (BitVec 8), hdr104.length = 104 ∧
      (ptsToU64 curPtr .full w0 ∗ ptsToU64 (curPtr + 8#64) .full w1 ∗
        ptsToU64 (curPtr + 16#64) .full w2 ∗ ptsToU64 (curPtr + 24#64) .full w3 ∗
        ptsToU64 (curPtr + 32#64) .full w4 ∗ ptsToU64 (curPtr + 40#64) .full w5 ∗
        ptsToU64 (curPtr + 48#64) .full w6 ∗ ptsToU64 (curPtr + 56#64) .full w7 ∗
        ptsToU64 (curPtr + 64#64) .full w8 ∗ ptsTo (curPtr + 72#64) .full q16 ∗
        ptsToU64 (curPtr + 88#64) .full w11 ∗ ptsToU32 (curPtr + 96#64) .full kCtr ∗
        ptsTo (curPtr + 100#64) .full padMk) = ptsTo curPtr .full hdr104 := by
  have m (p1 p2 : BitVec 64) (b1 b2 : List (BitVec 8))
      (hp : p1 + BitVec.ofNat 64 b1.length = p2) (hl : b1.length + b2.length ≤ 104) :
      (ptsTo p1 .full b1 ∗ ptsTo p2 .full b2) = ptsTo p1 .full (b1 ++ b2) := by
    have ha := ptsTo_append (addr := p1) (dq := .full) (bs1 := b1) (bs2 := b2) (by omega)
    rw [hp] at ha; exact ha.symm
  dsimp only [ptsToU64, ptsToU32]
  refine ⟨leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
    (leBytes64 w4 ++ (leBytes64 w5 ++ (leBytes64 w6 ++ (leBytes64 w7 ++
      (leBytes64 w8 ++ (q16 ++ (leBytes64 w11 ++ (leBytes32 kCtr ++ padMk))))))))))),
    by simp [hq16, hpad], ?_⟩
  rw [m (curPtr + 96#64) (curPtr + 100#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hpad]),
      m (curPtr + 88#64) (curPtr + 96#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hpad]),
      m (curPtr + 72#64) (curPtr + 88#64) _ _ (by simp [hq16, BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 64#64) (curPtr + 72#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 56#64) (curPtr + 64#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 48#64) (curPtr + 56#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 40#64) (curPtr + 48#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 32#64) (curPtr + 40#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 24#64) (curPtr + 32#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 16#64) (curPtr + 24#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m (curPtr + 8#64) (curPtr + 16#64) _ _ (by simp [BitVec.add_assoc]) (by simp [hq16, hpad]),
      m curPtr (curPtr + 8#64) _ _ (by simp) (by simp [hq16, hpad])]

/-! ## 2. `+0x614 .. +0x718`: Matched Skipped Key Removal & Deallocation -/

set_option maxHeartbeats 400000 in
private theorem take_found_tail_660 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 rMm : MachineRegs) (sretPtr elemPtr mkBuf cBuf mBuf iBuf sBuf : BitVec 64)
    (ch : ReceiverChain) (k : MessageKeyGenerator) (pos mkCap cCap mCap iCap sCap pa sa stackRem : Nat)
    (sLow36 sMid32 : List (BitVec 8)) (R R' : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_bound : 480 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hstack_free : m.freeStackNeed ≤ stackRem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hmkCap_ne0 : ¬ mkCap = 0) (hmkLe : ch.messageKeys.length ≤ mkCap)
    (hmk63 : mkCap < 2 ^ 63) (hmk104_63 : 104 * mkCap < 2 ^ 63)
    (hmkNz : mkBuf ≠ 0#64) (hmkAl : mkBuf.toNat % 8 = 0) (hmkBnd : mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64)
    (hpos_lt : pos < ch.messageKeys.length) (hseed_ne : k.seed ≠ [])
    (hc63 : cCap < 2 ^ 63) (hcNe : cBuf ≠ 0#64) (hm63 : mCap < 2 ^ 63) (hmNe : mBuf ≠ 0#64)
    (hi63 : iCap < 2 ^ 63) (hiNe : iBuf ≠ 0#64)
    (hsCap_ne0 : ¬ sCap = 0) (hsLe : k.seed.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hsLow36 : sLow36.length = 36) (hsMid32 : sMid32.length = 32)
    (hsp_mm : rMm.sp = rb0.sp - 480#64) (hx29_mm : rMm.x29 = (rb0.sp - 480#64) + 384#64)
    (hx19_mm : rMm.x19 = elemPtr) (hx21_mm : rMm.x21 = BitVec.ofNat 64 k.seed.length)
    (hx22_mm : rMm.x22 = (rb0.sp - 480#64) + 256#64)
    (hx24_mm : rMm.x24 = BitVec.ofNat 64 ch.messageKeys.length)
    (hx26_mm : rMm.x26 = BitVec.ofNat 64 cCap) (hs_mm : SimdCsEq rb0 rMm)
    (hrepack_rs :
      ProtoChainOwn m.Block elemPtr .full
        (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx pos }) ∗ R ⊢ R') :
    let spF := rb0.sp - 480#64
    let q16 := leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x660#64)
      (ctx ∗ regsOwn rMm ∗ StackBelow spF stackRem ∗ ptsToUninit sretPtr 0x58 ∗
        ptsToUninit spF 4 ∗ ptsTo (spF + 4#64) .full sLow36 ∗ ptsToU64 (spF + 40#64) .full 0#64 ∗
        ptsTo (spF + 48#64) .full (leBytes64 cBuf ++ leBytes64 mBuf) ∗ ptsToU64 (spF + 64#64) .full iBuf ∗
        ptsToUninit (spF + 72#64) 4 ∗ ptsTo (spF + 76#64) .full (leBytes32 k.counter) ∗
        ptsToU64 (spF + 80#64) .full (BitVec.ofNat 64 iCap) ∗
        ptsTo (spF + 88#64) .full (leBytes64 sretPtr ++ leBytes64 (BitVec.ofNat 64 mCap)) ∗
        ptsToUninit (spF + 104#64) 56 ∗ ptsToUninit (spF + 160#64) 16 ∗ ptsToUninit (spF + 176#64) 48 ∗
        ptsTo (spF + 224#64) .full sMid32 ∗ ptsTo (spF + 256#64) .full q16 ∗
        ptsToUninit (spF + 272#64) 112 ∗ ConsumeSavedRegs spF rb0 ∗
        ptsTo sBuf .full k.seed ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗ m.Block sBuf sCap ∗
        OptVecBlock m.Block cCap cBuf ∗ OptVecBlock m.Block mCap mBuf ∗ OptVecBlock m.Block iCap iBuf ∗
        RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
        RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
        ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn m.Block mkBuf .full ((ch.messageKeys.take pos).map .ofGenerator) ∗
        ProtoMessageKeySliceOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full
          ((ch.messageKeys.drop (pos + 1)).map .ofGenerator) ∗
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) 104 ∗
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (mkCap - ch.messageKeys.length)) ∗ m.Block mkBuf (104 * mkCap) ∗
        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey) ∗
        m.Heap pa sa ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗
          (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗ m.Heap pa sa ∗ R')) := by
  dsimp only
  have hsp_lt := rb0.sp.isLt
  have hspF_bnd : (rb0.sp - 480#64).toNat + 480 ≤ 2 ^ 64 := by bv_omega
  have hs_pos : 1 ≤ k.seed.length := List.length_pos_iff.mpr hseed_ne
  generalize hq16 : leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf = q16
  have hq16_len : q16.length = 16 := by rw [← hq16]; simp
  have hrMm : rMm =
      { rMm with
        sp := rb0.sp - 480#64, x29 := (rb0.sp - 480#64) + 384#64,
        x19 := elemPtr, x21 := BitVec.ofNat 64 k.seed.length, x22 := (rb0.sp - 480#64) + 256#64,
        x24 := BitVec.ofNat 64 ch.messageKeys.length, x26 := BitVec.ofNat 64 cCap } := by
    cases rMm; dsimp only at *; rw [hsp_mm, hx29_mm, hx19_mm, hx21_mm, hx22_mm, hx24_mm, hx26_mm]
  rw [hrMm]
  sym_steps to 0x66c; sym_branch hcmn_c
  · exfalso; rw [ofNat64_add_one_ne_zero hc63] at hcmn_c; cases hcmn_c
  · have hfp_m80 : ((rb0.sp - 480#64) + 384#64) - 128#64 = (rb0.sp - 480#64) + 256#64 := by bv_omega
    sym_steps to 0x67c; sym_branch hcbz_s
    · exact absurd ((ofNat64_eq_zero_iff (by omega : k.seed.length < 2 ^ 64)).mp hcbz_s) (by omega)
    · have hq16_id : leBytes128 (word128OfBytesLE q16 0) = q16 := by
        rw [← hq16]; exact leBytes128_pair64 (BitVec.ofNat 64 sCap) sBuf
      rw [hq16_id]
      refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 256#64) 16 (by sep_frame; exact Entails.rfl) hq16_len ?_
      rw [ptsToUninit_add (addr := (rb0.sp - 480#64) + 256#64) (m := 2) (n := 14) (by decide),
          ptsToUninit_add (addr := ((rb0.sp - 480#64) + 256#64) + 2#64) (m := 1) (n := 13) (by decide),
          ptsToUninit_add (addr := (((rb0.sp - 480#64) + 256#64) + 2#64) + 1#64) (m := 8) (n := 5) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hfp_m7e : ((rb0.sp - 480#64) + 384#64) - 126#64 = (rb0.sp - 480#64) + 258#64 := by bv_omega
      sym_steps to 0x6a0; sym_bind_regs r6a0
      have hsp11_eq := merge_sp_0_2_3 ((rb0.sp - 480#64) + 256#64)
        (BitVec.truncate 16 (BitVec.zeroExtend 64 (word16OfBytesLE (Carbon.Pure.readSlice q16 0 2) 0)))
        (BitVec.truncate 8 (BitVec.zeroExtend 64 ((Carbon.Pure.readSlice q16 2 1).getD 0 0#8)))
        (word64OfBytesLE (Carbon.Pure.readSlice q16 3 8) 0) (by bv_omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp11_eq
      have hu117 : (ptsToUninit ((rb0.sp - 480#64) + 267#64) 5 ∗ ptsToUninit ((rb0.sp - 480#64) + 272#64) 112) =
          ptsToUninit ((rb0.sp - 480#64) + 267#64) 117 := by
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
          (ptsToUninit_add (addr := (rb0.sp - 480#64) + 267#64) (m := 5) (n := 112) (by decide)).symm
      sep_rw [Entails.of_eq hsp11_eq, Entails.of_eq hu117,
        Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 480#64) + 48#64) cBuf mBuf).symm,
        Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 480#64) + 88#64) sretPtr (BitVec.ofNat 64 mCap)).symm]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h50_pair :
          (ptsToU64 ((rb0.sp - 480#64) + 80#64) .full (BitVec.ofNat 64 iCap) ∗
            ptsToU64 ((rb0.sp - 480#64) + 88#64) .full sretPtr) =
          ptsTo ((rb0.sp - 480#64) + 80#64) .full (leBytes64 (BitVec.ofNat 64 iCap) ++ leBytes64 sretPtr) := by
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
          ptsToU64_pair_eq ((rb0.sp - 480#64) + 80#64) (BitVec.ofNat 64 iCap) sretPtr
      sep_rw [Entails.of_eq h50_pair]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (dealloc_c_6a0 m rb0 r6a0 (rb0.sp - 480#64) cBuf cCap pa sa stackRem
          hpl hcode hrt hm hsp_al (by omega) hstack_free hc63 hcNe rfl rfl (simdCsEq_v8_15 hs_mm)) ?_
      sym_open_inv as ⟨r6b4, hsp_b4, hfp_b4, hx19_b4, hx21_b4, hx22_b4, hx23_b4, hs_b4⟩
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (dealloc_m_6b4 m rb0 r6b4 (rb0.sp - 480#64) mBuf mCap pa sa stackRem
          hpl hcode hrt hm hsp_al (by omega) hstack_free hm63 hmNe hsp_b4 hs_b4) ?_
      sym_open_inv as ⟨r6d4, hsp_d4, hfp_d4, hx19_d4, hx21_d4, hx24_d4, hx26_d4, hs_d4⟩
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (dealloc_i_6d4 m rb0 r6d4 (rb0.sp - 480#64) sretPtr iBuf k.counter iCap pa sa stackRem
          hpl hcode hrt hm hsp_al (by omega) hstack_free hi63 hiNe hsp_d4 hs_d4) ?_
      sym_open_inv as ⟨r718, hsp_718, hfp_718, hx19_718, hx22_718, hx23_718, hx24_718, hx25_718, hx26_718, hw14_718, hs_718⟩
      have hsLow44_eq : (ptsTo ((rb0.sp - 480#64) + 4#64) .full sLow36 ∗ ptsToU64 ((rb0.sp - 480#64) + 40#64) .full 0#64) =
          ptsTo ((rb0.sp - 480#64) + 4#64) .full (sLow36 ++ leBytes64 0#64) := by
        have ha := ptsTo_append (addr := (rb0.sp - 480#64) + 4#64) (dq := .full) (bs1 := sLow36) (bs2 := leBytes64 0#64) (by simp [hsLow36])
        rw [hsLow36, show ((rb0.sp - 480#64) + 4#64) + 36#64 = (rb0.sp - 480#64) + 40#64 by bv_omega] at ha; exact ha.symm
      sep_rw [Entails.of_eq hsLow44_eq]
      refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 48#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 56#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 64#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 76#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 80#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 96#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 480#64) + 160#64) 16 (by sep_frame; exact Entails.rfl) hq16_len ?_
      sep_rw [Entails.of_eq (sp_join_48_224 (rb0.sp - 480#64))]
      have herase_len : (ch.messageKeys.eraseIdx pos).length = ch.messageKeys.length - 1 := by
        rw [← take_append_drop_succ_eq_eraseIdx]; simp; omega
      have hlen_bv : BitVec.ofNat 64 ch.messageKeys.length - 1#64 =
          BitVec.ofNat 64 ((ch.messageKeys.eraseIdx pos).map ProtoMessageKeyData.ofGenerator).length := by
        rw [List.length_map, herase_len]; exact ofNat64_sub_one (by omega) (by omega)
      have hslice_merge :
          (ProtoMessageKeySliceOwn m.Block mkBuf .full ((ch.messageKeys.take pos).map .ofGenerator) ∗
            ProtoMessageKeySliceOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full
              ((ch.messageKeys.drop (pos + 1)).map .ofGenerator)) =
          ProtoMessageKeySliceOwn m.Block mkBuf .full ((ch.messageKeys.eraseIdx pos).map .ofGenerator) := by
        have hap := protoMessageKeySliceOwn_append m.Block .full
          ((ch.messageKeys.take pos).map .ofGenerator) ((ch.messageKeys.drop (pos + 1)).map .ofGenerator) mkBuf
        rw [show ((ch.messageKeys.take pos).map ProtoMessageKeyData.ofGenerator).length = pos by simp; omega,
            ← List.map_append, take_append_drop_succ_eq_eraseIdx] at hap; exact hap.symm
      have huninit_merge :
          (ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) 104 ∗
            ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (mkCap - ch.messageKeys.length))) =
          ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ((ch.messageKeys.eraseIdx pos).map ProtoMessageKeyData.ofGenerator).length))
            (104 * (mkCap - ((ch.messageKeys.eraseIdx pos).map ProtoMessageKeyData.ofGenerator).length)) := by
        rw [List.length_map, herase_len]
        have hu := ptsToUninit_add (addr := mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1)))
          (m := 104) (n := 104 * (mkCap - ch.messageKeys.length)) (by omega)
        rw [show (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) + 104#64 =
              mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length) by bv_omega,
            show 104 + 104 * (mkCap - ch.messageKeys.length) = 104 * (mkCap - (ch.messageKeys.length - 1)) by omega] at hu
        exact hu.symm
      sep_rw [Entails.of_eq hslice_merge, Entails.of_eq huninit_merge]
      have hvec_mk :
          (ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗ ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
            ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length - 1#64) ∗
            ProtoMessageKeySliceOwn m.Block mkBuf .full ((ch.messageKeys.eraseIdx pos).map .ofGenerator) ∗
            ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ((ch.messageKeys.eraseIdx pos).map ProtoMessageKeyData.ofGenerator).length))
              (104 * (mkCap - ((ch.messageKeys.eraseIdx pos).map ProtoMessageKeyData.ofGenerator).length)) ∗
            m.Block mkBuf (104 * mkCap)) ⊢
          VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full ((ch.messageKeys.eraseIdx pos).map .ofGenerator) := by
        rw [hlen_bv]; dsimp only [VecProtoMessageKeyOwn]
        refine Entails.trans ?_ (sepExists_intro _ mkCap); refine Entails.trans ?_ (sepExists_intro _ mkBuf)
        have herase_le : ((ch.messageKeys.eraseIdx pos).map ProtoMessageKeyData.ofGenerator).length ≤ mkCap := by
          rw [List.length_map, herase_len]; omega
        simp only [hmkCap_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
        rw [pure_eq_emp ⟨by bv_omega, herase_le, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩, emp_sepConj]; sep_perm
      have hchain_pack :
          (RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
            RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
            VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full ((ch.messageKeys.eraseIdx pos).map .ofGenerator) ∗
            OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey)) ⊢
          ProtoChainOwn m.Block elemPtr .full (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx pos }) := by
        dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain]; rw [pure_eq_emp helem104, emp_sepConj]; exact Entails.rfl
      sep_rw [hvec_mk, hchain_pack, hrepack_rs]
      have hz8 : ∀ b : BitVec 8, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = BitVec.zeroExtend 64 b := fun _ => by bv_omega
      have hz32 : ∀ w : BitVec 32, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w)) = BitVec.zeroExtend 64 w := fun _ => by bv_omega
      have hreasm := reassemble_seed_cap_ptr (BitVec.ofNat 64 sCap) sBuf
      dsimp only at hreasm; rw [hq16] at hreasm; simp only [hz8, hz32] at hreasm
      have hsret_write := sret_write_ok_718 (onExit := onExit) m.Block rb0 r718 sretPtr sBuf k sCap stackRem
        (sLow36 ++ leBytes64 0#64) sMid32
        (leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (word16OfBytesLE (Carbon.Pure.readSlice q16 0 2) 0))) ++
          [BitVec.truncate 8 (BitVec.zeroExtend 64 ((Carbon.Pure.readSlice q16 2 1).getD 0 0#8))] ++
          leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice q16 3 8) 0))
        (m.Heap pa sa ∗ R') hcode hsp_bound hsp_al hsret_al hsret_bnd hsCap_ne0 hsLe hs63 hsNe hsBnd
        (by simp [hsLow36]) hsMid32 (by simp) hreasm.1
        (by rw [hx19_718, hx24_718, hx19_d4, hx24_d4, hx22_b4, hx23_b4, hx19_b4]; exact hreasm.2)
        hsp_718 (by rw [hfp_718, hfp_d4, hfp_b4]) hx22_718 hx25_718 hw14_718
        (by rw [hx26_718, hx26_d4, hx21_b4]) (by rw [hx23_718, hx21_d4, hx21_b4]) hs_718
      exact Reaches.mono_pre (by sep_frame) hsret_write

set_option maxHeartbeats 400000 in
private theorem take_found_614 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb0 rF : MachineRegs) (sretPtr elemPtr mkBuf : BitVec 64)
    (ch : ReceiverChain) (k : MessageKeyGenerator) (pos rem mkCap pa sa stackRem : Nat) (R R' : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemmove : ∀ base bufBs dstOff srcOff, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hsp_bound : 480 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hstack_free : m.freeStackNeed ≤ stackRem) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64) (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hmkCap_ne0 : ¬ mkCap = 0) (hmkLe : ch.messageKeys.length ≤ mkCap)
    (hmk63 : mkCap < 2 ^ 63) (hmk104_63 : 104 * mkCap < 2 ^ 63)
    (hmkNz : mkBuf ≠ 0#64) (hmkAl : mkBuf.toNat % 8 = 0) (hmkBnd : mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64)
    (hpos_rem : pos + (rem + 1) = ch.messageKeys.length) (hseed_ne : k.seed ≠ [])
    (hspF_r : rF.sp = rb0.sp - 480#64) (hx29_r : rF.x29 = (rb0.sp - 480#64) + 384#64)
    (hx8_r : rF.x8 = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 0x38#64)
    (hx2_r : rF.x2 = BitVec.ofNat 64 (104 * rem))
    (hx19_r : rF.x19 = elemPtr) (hx22_r : rF.x22 = sretPtr)
    (hx24_r : rF.x24 = BitVec.ofNat 64 ch.messageKeys.length) (hsimd_r : SimdCsEq rb0 rF)
    (hrepack_rs :
      ProtoChainOwn m.Block elemPtr .full
        (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx pos }) ∗ R ⊢ R') :
    let curPtr := mkBuf + BitVec.ofNat 64 (104 * pos)
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x614#64)
      (ctx ∗ regsOwn rF ∗ StackBelow (rb0.sp - 480#64) stackRem ∗ ptsToUninit sretPtr 0x58 ∗
        ptsToUninit (rb0.sp - 480#64) 0x180 ∗ ConsumeSavedRegs (rb0.sp - 480#64) rb0 ∗
        RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
        RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
        ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn m.Block mkBuf .full ((ch.messageKeys.take pos).map .ofGenerator) ∗
        ProtoMessageKeyOwn m.Block curPtr .full (.ofGenerator k) ∗
        ProtoMessageKeySliceOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * (pos + 1))) .full
          ((ch.messageKeys.drop (pos + 1)).map .ofGenerator) ∗
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (mkCap - ch.messageKeys.length)) ∗ m.Block mkBuf (104 * mkCap) ∗
        OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey) ∗
        m.Heap pa sa ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗
          (ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗ m.Heap pa sa ∗ R')) := by
  dsimp only
  let spF := rb0.sp - 480#64
  generalize hcur_eq : mkBuf + BitVec.ofNat 64 (104 * pos) = curPtr
  have hsp_lt := rb0.sp.isLt
  have hspF_bnd : spF.toNat + 480 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hcur_bnd : curPtr.toNat + 104 * (rem + 1) ≤ 2 ^ 64 := by
    rw [← hcur_eq]
    have : 104 * pos + 104 * (rem + 1) ≤ 104 * mkCap := by omega
    bv_omega
  have hven65c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x65c
  dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
  sym_open_inv as ⟨padMk, hcur104, hpadMk⟩
  generalize hvEk : RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize = vEk
  generalize hvPriv : RustVecU8Own m.Block (elemPtr + 24#64) .full [] = vPriv
  dsimp only [RustVecU8Own]
  sym_open_inv as ⟨cCap, cBuf, mCap, mBuf, iCap, iBuf, sCap, sBuf,
    _, _, hc63, hcNe, _, _, _, hm63, hmNe, _, _, _, hi63, hiNe, _, _, hsLe, hs63, hsNe, hsBnd⟩
  subst hvEk hvPriv
  have hs_pos : 1 ≤ k.seed.length := List.length_pos_iff.mpr hseed_ne
  have hsCap_ne0 : ¬ sCap = 0 := by omega
  refine reaches_vec_payload_to_optBlock m.Block cCap cBuf [] (Nat.zero_le _) hc63 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_payload_to_optBlock m.Block mCap mBuf [] (Nat.zero_le _) hm63 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_payload_to_optBlock m.Block iCap iBuf [] (Nat.zero_le _) hi63 (by sep_frame; exact Entails.rfl) ?_
  simp only [hsCap_ne0, ↓reduceIte, List.length_nil]
  have hp8 := ptsToU64_pair_eq (curPtr + 8#64) cBuf 0#64
  have hp24 := ptsToU64_pair_eq (curPtr + 24#64) (BitVec.ofNat 64 mCap) mBuf
  have hp40 := ptsToU64_pair_eq (curPtr + 40#64) 0#64 (BitVec.ofNat 64 iCap)
  have hp56 := ptsToU64_pair_eq (curPtr + 56#64) iBuf 0#64
  have h72_pair := ptsToU64_pair_eq (curPtr + 72#64) (BitVec.ofNat 64 sCap) sBuf
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp8 hp24 hp40 hp56 h72_pair ⊢
  sep_rw [Entails.of_eq hp8, Entails.of_eq hp24, Entails.of_eq hp40, Entails.of_eq hp56, Entails.of_eq h72_pair]
  rw [sp_split_384_take spF]
  refine reaches_mat_uninit (spF + 4#64) 36 (by sep_frame; exact Entails.rfl) fun sLow36 hsLow36 => ?_
  refine reaches_mat_uninit (spF + 224#64) 32 (by sep_frame; exact Entails.rfl) fun sMid32 hsMid32 => ?_
  have hsp_in_al : rF.sp.toNat % 16 = 0 := hspF_r ▸ hsp_al
  rw [hcur_eq] at hx8_r
  have hx8_m38 : rF.x8 - 56#64 = curPtr := by rw [hx8_r]; bv_omega
  have hx8_m30 : rF.x8 - 48#64 = curPtr + 8#64 := by rw [hx8_r]; bv_omega
  have hx8_m20 : rF.x8 - 32#64 = curPtr + 24#64 := by rw [hx8_r]; bv_omega
  have hx8_m10 : rF.x8 - 16#64 = curPtr + 40#64 := by rw [hx8_r]; bv_omega
  have hx8_0 : rF.x8 = curPtr + 56#64 := hx8_r
  have hx8_p10 : rF.x8 + 16#64 = curPtr + 72#64 := by rw [hx8_r]; bv_omega
  have hx8_p20 : rF.x8 + 32#64 = curPtr + 88#64 := by rw [hx8_r]; bv_omega
  have hx8_p28 : rF.x8 + 40#64 = curPtr + 96#64 := by rw [hx8_r]; bv_omega
  have hx8_p30 : rF.x8 + 48#64 = curPtr + 104#64 := by rw [hx8_r]; bv_omega
  have hx29_m80 : rF.x29 - 128#64 = spF + 256#64 := by rw [hx29_r]; dsimp only [spF]; bv_omega
  dsimp only [spF] at *; rw [hspF_r.symm] at hx29_m80 hspF_bnd ⊢
  generalize hq16 : leBytes64 (BitVec.ofNat 64 sCap) ++ leBytes64 sBuf = q16
  have hq16_len : q16.length = 16 := by rw [← hq16]; simp
  sym_steps to 0x65c; rw [hspF_r] at hspF_bnd ⊢
  sep_rw [Entails.of_eq hp8.symm, Entails.of_eq hp24.symm, Entails.of_eq hp40.symm, Entails.of_eq hp56.symm]
  subst hcur_eq
  obtain ⟨hdr104, hhdr104, hhdr_eq⟩ := pack_mk_hdr104 (mkBuf + BitVec.ofNat 64 (104 * pos))
    (BitVec.ofNat 64 cCap) cBuf 0#64 (BitVec.ofNat 64 mCap) mBuf 0#64
    (BitVec.ofNat 64 iCap) iBuf 0#64 q16 (BitVec.ofNat 64 k.seed.length) k.counter padMk hcur104 hq16_len hpadMk
  sep_rw [Entails.of_eq hhdr_eq]
  have htail_len : ((ch.messageKeys.drop (pos + 1)).map ProtoMessageKeyData.ofGenerator).length = rem := by simp; omega
  rw [show mkBuf + BitVec.ofNat 64 (104 * (pos + 1)) = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 104#64 by bv_omega]
  have hrel_tail := reloc_protoMessageKeySlice m.Block .full ((ch.messageKeys.drop (pos + 1)).map .ofGenerator)
    ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 104#64) (mkBuf + BitVec.ofNat 64 (104 * pos)) (by rw [htail_len]; omega)
  dsimp only at hrel_tail; sep_rw [hrel_tail]
  sym_open_inv as ⟨tailRaw, htailRaw_len⟩; rw [htail_len] at htailRaw_len
  have hbuf_merge :
      (ptsTo (mkBuf + BitVec.ofNat 64 (104 * pos)) .full hdr104 ∗
        ptsTo ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 104#64) .full tailRaw) =
      ptsTo (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (hdr104 ++ tailRaw) := by
    have ha := ptsTo_append (addr := mkBuf + BitVec.ofNat 64 (104 * pos)) (dq := .full)
      (bs1 := hdr104) (bs2 := tailRaw) (by simp [hhdr104, htailRaw_len]; omega)
    rw [hhdr104] at ha; exact ha.symm
  sep_rw [Entails.of_eq hbuf_merge]
  have hrem_tn : rF.x2.toNat = 104 * rem := by rw [hx2_r]; exact Nat.mod_eq_of_lt (by omega)
  have hm0 : (mkBuf + BitVec.ofNat 64 (104 * pos)) + BitVec.ofNat 64 0 = mkBuf + BitVec.ofNat 64 (104 * pos) := by bv_omega
  have hm1 : rF.x8 + 48#64 = mkBuf + BitVec.ofNat 64 (104 * pos + 104) := by rw [hx8_p30]; bv_omega
  have hm2 : 0 + rF.x2.toNat ≤ (hdr104 ++ tailRaw).length := by simp [hhdr104, htailRaw_len, hrem_tn]
  have hm3 : 104 + rF.x2.toNat ≤ (hdr104 ++ tailRaw).length := by simp [hhdr104, htailRaw_len, hrem_tn]
  have hm4 : rF.x2.toNat < 2 ^ 63 := by rw [hrem_tn]; omega
  have hm5 : (mkBuf + BitVec.ofNat 64 (104 * pos)).toNat + (hdr104 ++ tailRaw).length ≤ 2 ^ 64 := by simp [hhdr104, htailRaw_len]; omega
  rw [hspF_r.symm]; sym_call (hmemmove (mkBuf + BitVec.ofNat 64 (104 * pos)) (hdr104 ++ tailRaw) 0 104)
  sym_bind_regs rMm; rw [hspF_r]
  rcases ‹CalleeSavedPreserved _ _› with ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩
  have hs_mm : SimdCsEq rb0 rMm :=
    ⟨d8.trans hsimd_r.1, d9.trans hsimd_r.2.1, d10.trans hsimd_r.2.2.1, d11.trans hsimd_r.2.2.2.1,
     d12.trans hsimd_r.2.2.2.2.1, d13.trans hsimd_r.2.2.2.2.2.1,
     d14.trans hsimd_r.2.2.2.2.2.2.1, d15.trans hsimd_r.2.2.2.2.2.2.2⟩
  rw [hrem_tn, ← htailRaw_len]
  obtain ⟨rem104, hrem104, hws_eq⟩ := writeSlice_erase_104 (tailRaw := tailRaw) hhdr104
  rw [hws_eq]
  have hbuf_split :
      ptsTo (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (tailRaw ++ rem104) =
      (ptsTo (mkBuf + BitVec.ofNat 64 (104 * pos)) .full tailRaw ∗
        ptsTo (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) .full rem104) := by
    have ha := ptsTo_append (addr := mkBuf + BitVec.ofNat 64 (104 * pos)) (dq := .full)
      (bs1 := tailRaw) (bs2 := rem104) (by simp [htailRaw_len, hrem104]; omega)
    rw [show (mkBuf + BitVec.ofNat 64 (104 * pos)) + BitVec.ofNat 64 tailRaw.length =
          mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1)) by rw [htailRaw_len]; bv_omega] at ha
    exact ha
  sep_rw [Entails.of_eq hbuf_split]
  refine reaches_forget_ptsTo (mkBuf + BitVec.ofNat 64 (104 * (ch.messageKeys.length - 1))) 104
    (by sep_frame; exact Entails.rfl) hrem104 ?_
  sep_rw [sepImp_mp_symm (ptsTo (mkBuf + BitVec.ofNat 64 (104 * pos)) .full tailRaw)
    (ProtoMessageKeySliceOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full
      ((ch.messageKeys.drop (pos + 1)).map .ofGenerator))]
  have hq16_id : leBytes128 (word128OfBytesLE q16 0) = q16 := by
    rw [← hq16]; exact leBytes128_pair64 (BitVec.ofNat 64 sCap) sBuf
  rw [hq16_id, hx22_r, ← hq16]
  have htail_reach := take_found_tail_660 m rb0 rMm sretPtr elemPtr mkBuf cBuf mBuf iBuf sBuf
    ch k pos mkCap cCap mCap iCap sCap pa sa stackRem sLow36 sMid32 R R'
    hpl hcode hrt hm hsp_bound hsp_al hstack_free hsret_al hsret_bnd helem104
    hmkCap_ne0 hmkLe hmk63 hmk104_63 hmkNz hmkAl hmkBnd (by omega) hseed_ne
    hc63 hcNe hm63 hmNe hi63 hiNe hsCap_ne0 hsLe hs63 hsNe hsBnd hsLow36 hsMid32
    hspF_r hx29_r hx19_r rfl (hspF_r ▸ hx29_m80) hx24_r rfl hs_mm hrepack_rs
  dsimp only at htail_reach; exact Reaches.mono_pre (by sep_frame) htail_reach

/-! ## 3. `+0x04c .. +0x0b0`: FOUND-Only `take_skipped_key` Search & Entry -/

set_option maxHeartbeats 400000 in
/-- Linear scan over `ch.messageKeys` guaranteed to match `targetPos` (`pos + dist = targetPos`). -/
private theorem take_search_found_loop_094 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (rb0 : MachineRegs) (sretPtr rsPtr elemPtr mkBuf : BitVec 64)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (ch : ReceiverChain) (kTarget : MessageKeyGenerator)
    (ci targetPos mkCap pa sa stackRem : Nat) (R_rs R_tail : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemmove : ∀ base bufBs dstOff srcOff, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hsp_bound : 480 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hstack_free : m.freeStackNeed ≤ stackRem) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hlt : counter < ck.index) (hci : rs.findReceiverChainIndex theirEk = some ci)
    (hch : rs.receiverChains[ci]? = some ch) (hchains : ChainsOk rs)
    (hfind : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = some targetPos)
    (hget_t : ch.messageKeys[targetPos]? = some kTarget)
    (heq_t : (kTarget.counter == counter) = true)
    (hprev_t : ∀ j, j < targetPos → ∀ y, ch.messageKeys[j]? = some y → (y.counter == counter) = false)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64) (hmkCap_ne0 : ¬ mkCap = 0)
    (hmkLe : ch.messageKeys.length ≤ mkCap) (hmk63 : mkCap < 2 ^ 63) (hmk104_63 : 104 * mkCap < 2 ^ 63)
    (hmkNz : mkBuf ≠ 0#64) (hmkAl : mkBuf.toNat % 8 = 0) (hmkBnd : mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64)
    (hrepack_erased :
      ProtoChainOwn m.Block elemPtr .full
        (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx targetPos }) ∗ R_rs ⊢
      RatchetStateOwn m.Block rsPtr .full
        { rs with receiverChains := rs.receiverChains.set ci { ch with messageKeys := ch.messageKeys.eraseIdx targetPos } } ∗ R_tail) :
    ∀ (dist pos rem : Nat) (rL : MachineRegs),
      pos + dist = targetPos → pos + (rem + 1) = ch.messageKeys.length →
      rL.sp = rb0.sp - 480#64 → rL.x29 = (rb0.sp - 480#64) + 384#64 →
      rL.x8 = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 0x38#64 →
      rL.x2 = BitVec.ofNat 64 (104 * rem) → rL.x27 = BitVec.ofNat 64 pos →
      rL.x19 = elemPtr → rL.x22 = sretPtr → rL.x24 = BitVec.ofNat 64 ch.messageKeys.length →
      rL.x20.truncate 32 = counter → SimdCsEq rb0 rL →
      Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x094#64)
        (ctx ∗ regsOwn rL ∗ StackBelow (rb0.sp - 480#64) stackRem ∗ ptsToUninit sretPtr 0x58 ∗
          ptsToUninit (rb0.sp - 480#64) 0x180 ∗ ConsumeSavedRegs (rb0.sp - 480#64) rb0 ∗
          RustVecU8Own m.Block elemPtr .full ch.senderRatchetKey.serialize ∗
          RustVecU8Own m.Block (elemPtr + 24#64) .full [] ∗
          ptsToU64 (elemPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
          ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
          ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
          ProtoMessageKeySliceOwn m.Block mkBuf .full (ch.messageKeys.map .ofGenerator) ∗
          ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (mkCap - ch.messageKeys.length)) ∗ m.Block mkBuf (104 * mkCap) ∗
          OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (ch.chainKey.map .ofChainKey) ∗
          m.Heap pa sa ∗ R_rs)
        (fun pc' =>
          let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
          ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗
            (ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
              RatchetStateOwn m.Block rsPtr .full rs' ∗ m.Heap pa sa ∗ R_tail)) := by
  have ht_lt : targetPos < ch.messageKeys.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hget_t; cases hget_t
  intro dist
  induction dist with
  | zero =>
    intro pos rem rL hdist hpos_rem hsp hfp hx8 hx2 _hx27 hx19 hx22 hx24 hw20 hsimd
    have hpeq : pos = targetPos := by omega
    subst hpeq
    have hsplit := protoMessageKeySliceOwn_split m.Block .full (ch.messageKeys.map .ofGenerator)
      mkBuf pos (.ofGenerator kTarget) (by simp [hget_t])
    rw [← List.map_take, ← List.map_drop] at hsplit; sep_rw [Entails.of_eq hsplit]
    dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
    sym_open_inv as ⟨padMk, hcur104, hpadMk⟩
    have hx8_28 : rL.x8 + 40#64 = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64 := by rw [hx8]; bv_omega
    sym_steps to 0x09c; sym_branch heq_ctr
    · rw [consumeMessageKey_lt_key_some F rs theirEk ck counter msgType ci pos ch kTarget hlt hci hch hfind hget_t]
      dsimp only [Except.map]
      have hseed_ne : kTarget.seed ≠ [] :=
        (hchains ch (mem_of_getElem?_some rs.receiverChains ci ch hch)).2 kTarget
          (mem_of_getElem?_some ch.messageKeys pos kTarget hget_t)
      have hmk_repack :
          (RustVecU8Own m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full [] ∗
            RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 24#64) .full [] ∗
            RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 48#64) .full [] ∗
            RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 72#64) .full kTarget.seed ∗
            ptsToU32 ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64) .full kTarget.counter ∗
            ptsTo ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 100#64) .full padMk) ⊢
          ProtoMessageKeyOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (.ofGenerator kTarget) := by
        dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
        refine Entails.trans ?_ (sepExists_intro _ padMk); rw [pure_eq_emp ⟨hcur104, hpadMk⟩, emp_sepConj]; exact Entails.rfl
      sep_rw [hmk_repack]; sym_bind_regs r614
      have ht := take_found_614 m rb0 r614 sretPtr elemPtr mkBuf ch kTarget pos rem mkCap pa sa stackRem R_rs
        (RatchetStateOwn m.Block rsPtr .full
          { rs with receiverChains := rs.receiverChains.set ci { ch with messageKeys := ch.messageKeys.eraseIdx pos } } ∗ R_tail)
        hpl hcode hrt hm hmemmove hsp_bound hsp_al hstack_free hsret_al hsret_bnd
        helem104 hmkCap_ne0 hmkLe hmk63 hmk104_63 hmkNz hmkAl hmkBnd hpos_rem hseed_ne
        hsp hfp hx8 hx2 hx19 hx22 hx24 (simdCsEq_upd hsimd (by simp [r614])) hrepack_erased
      refine Reaches.mono_pre (by sep_frame) (Reaches.mono_post ?_ ht)
      intro _; refine sepConj_mono_right _ (sepExists_mono fun _ => ?_); sep_frame
    · exfalso
      have heq' : kTarget.counter = counter := beq_iff_eq.mp heq_t
      simp only [beq_eq_false_iff_ne, ne_eq] at heq_ctr; rw [← hw20] at heq'; bv_omega
  | succ d' ih =>
    intro pos rem rL hdist hpos_rem hsp hfp hx8 hx2 hx27 hx19 hx22 hx24 hw20 hsimd
    have hpos_lt : pos < ch.messageKeys.length := by omega
    obtain ⟨k, hk_get⟩ : ∃ k, ch.messageKeys[pos]? = some k := Option.isSome_iff_exists.mp (by simp [hpos_lt])
    have hsplit := protoMessageKeySliceOwn_split m.Block .full (ch.messageKeys.map .ofGenerator)
      mkBuf pos (.ofGenerator k) (by simp [hk_get])
    rw [← List.map_take, ← List.map_drop] at hsplit; sep_rw [Entails.of_eq hsplit]
    dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
    sym_open_inv as ⟨padMk, hcur104, hpadMk⟩
    have hx8_28 : rL.x8 + 40#64 = (mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64 := by rw [hx8]; bv_omega
    sym_steps to 0x09c; sym_branch heq_ctr
    · exfalso
      have hne : k.counter ≠ counter := beq_eq_false_iff_ne.mp (hprev_t pos (by omega) k hk_get)
      simp only [beq_iff_eq] at heq_ctr; rw [← hw20] at hne; bv_omega
    · sym_steps to 0x0b0; sym_branch hloop_ne
      · have hmk_repack :
            (RustVecU8Own m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full [] ∗
              RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 24#64) .full [] ∗
              RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 48#64) .full [] ∗
              RustVecU8Own m.Block ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 72#64) .full k.seed ∗
              ptsToU32 ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 96#64) .full k.counter ∗
              ptsTo ((mkBuf + BitVec.ofNat 64 (104 * pos)) + 100#64) .full padMk) ⊢
            ProtoMessageKeyOwn m.Block (mkBuf + BitVec.ofNat 64 (104 * pos)) .full (.ofGenerator k) := by
          dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
          refine Entails.trans ?_ (sepExists_intro _ padMk); rw [pure_eq_emp ⟨hcur104, hpadMk⟩, emp_sepConj]; exact Entails.rfl
        sep_rw [hmk_repack, Entails.of_eq hsplit.symm]; sym_bind_regs rNext
        have hrem_pos : 1 ≤ rem := by omega
        have hrec := ih (pos + 1) (rem - 1) rNext (by omega) (by omega) hsp hfp
          (by dsimp only [rNext]; rw [hx8]; bv_omega)
          (by dsimp only [rNext]; rw [hx2]; bv_omega)
          (by dsimp only [rNext]; rw [hx27]; bv_omega)
          hx19 hx22 hx24 hw20 (simdCsEq_upd hsimd (by simp [rNext]))
        exact Reaches.mono_pre (by sep_frame) hrec
      · exfalso
        have hx2_zero : rL.x2 = 0#64 := by simp only [bne_eq_false_iff_eq] at hloop_ne; bv_omega
        rw [hx2] at hx2_zero
        have ht := congrArg BitVec.toNat hx2_zero
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht; omega

set_option maxHeartbeats 400000 in
/-- FOUND-only `counter < ck.index` branch (`+0x04c .. +0x0b0` -> `+0x614 .. +0x7b0`). -/
theorem consume_lt_found_04c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (rb0 r4c : MachineRegs) (sretPtr rsPtr theirEkPtr : BitVec 64) (dqEk : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (ci targetPos pa sa stackRem : Nat) (ch : ReceiverChain) (R_tail : SepProp)
    (hpl : ProtocolPlacementCore pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfindIdx : ∀ bufPtr rcs,
      AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk))
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hsp_bound : 480 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hstack_384 : 384 ≤ stackRem) (hstack_free : m.freeStackNeed ≤ stackRem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hlt : counter < ck.index) (hchains : ChainsOk rs)
    (hci : rs.findReceiverChainIndex theirEk = some ci)
    (hch : rs.receiverChains[ci]? = some ch)
    (hfind : ch.messageKeys.findIdx? (fun mk => mk.counter == counter) = some targetPos)
    (hsp4c : r4c.sp = rb0.sp - 480#64) (hfp4c : r4c.x29 = (rb0.sp - 480#64) + 384#64)
    (hx22_4c : r4c.x22 = sretPtr) (hx23_4c : r4c.x23 = rsPtr) (hx26_4c : r4c.x26 = theirEkPtr)
    (hw20_4c : r4c.x20.truncate 32 = counter) (hsimd_4c : SimdCsEq rb0 r4c) :
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x04c#64)
      (ctx ∗ regsOwn r4c ∗ StackBelow (rb0.sp - 480#64) stackRem ∗ ptsToUninit sretPtr 0x58 ∗
        ptsToUninit (rb0.sp - 480#64) 0x180 ∗ ConsumeSavedRegs (rb0.sp - 480#64) rb0 ∗
        RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
        m.Heap pa sa ∗ R_tail)
      (fun pc' =>
        let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗
          (ConsumeMessageKeyResultOwn m.Block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
            RatchetStateOwn m.Block rsPtr .full rs' ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
            m.Heap pa sa ∗ R_tail)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hven05c := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x05c
  obtain ⟨⟨kTarget, hget_t, heq_t⟩, hprev_t⟩ := findIdx?_some_spec (fun mk => mk.counter == counter) ch.messageKeys targetPos hfind
  have ht_lt : targetPos < ch.messageKeys.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hget_t; cases hget_t
  have hci_lt : ci < rs.receiverChains.length := findIdx_lt_length hci
  conv => enter [3]; conv in RatchetStateOwn _ _ _ _ => unfold RatchetStateOwn; unfold VecProtoChainOwn
  sym_open_inv as ⟨padRs, rcCap, rcBuf, hrs176, hpadRs, hrs24, hrcLe, hrc63, hrc104_63, hrcNz, hrcAl, hrcBnd⟩
  have hml_rc : (rs.receiverChains.map ProtoChainData.ofReceiverChain).length = rs.receiverChains.length := List.length_map _
  rw [hml_rc] at hrcLe ⊢
  sep_rw [Entails.of_eq (vecProtoChain_payload_split m.Block rcBuf rcCap rs.receiverChains hrcLe)]
  have hr4c : r4c = { r4c with sp := rb0.sp - 480#64, x23 := rsPtr, x26 := theirEkPtr } := by
    cases r4c; dsimp only at *; rw [hsp4c, hx23_4c, hx26_4c]
  rw [hr4c]; sym_steps to 0x05c
  have hf_pre1 : 104 * rs.receiverChains.length < 2 ^ 63 := by omega
  have hf_pre2 : rs.receiverChains.length = 0 ∨ rcBuf.toNat + 104 * rs.receiverChains.length ≤ 2 ^ 64 := by
    by_cases h0 : rcCap = 0
    · left; omega
    · right; omega
  sym_call (hfindIdx rcBuf rs.receiverChains)
  have hs_after := simdCsEq_step (simdCsEq_v8_15 hsimd_4c) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hret_find⟩
  change rs.findReceiverChainIndex theirEk = some ci at hci
  have hfind_eq : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = some ci := hci
  rw [hfind_eq] at hret_find; obtain ⟨hx0_1, hx1_ci⟩ := hret_find
  sym_steps to 0x064; sym_branch hne1
  · exfalso; rw [hx0_1] at hne1; simp at hne1
  · sym_steps to 0x06c; sym_branch hhs_ci
    · exfalso; rw [hx1_ci] at hhs_ci; have : rs.receiverChains.length < 2 ^ 63 := by omega
      simp only [decide_eq_true_eq] at hhs_ci; bv_omega
    · have hrc_split := protoChainSliceOwn_split m.Block .full (rs.receiverChains.map .ofReceiverChain) rcBuf ci
        (.ofReceiverChain ch) (by simp [hch])
      sep_rw [Entails.of_eq hrc_split]
      generalize helem_eq : rcBuf + BitVec.ofNat 64 (104 * ci) = elemPtr
      dsimp only [ProtoChainOwn, ProtoChainData.ofReceiverChain, VecProtoMessageKeyOwn]
      sym_open_inv as ⟨mkCap, mkBuf, helem104, _, hmkLe, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩
      have hml_mk : (ch.messageKeys.map ProtoMessageKeyData.ofGenerator).length = ch.messageKeys.length := List.length_map _
      rw [hml_mk] at hmkLe ⊢
      have hmadd_eq : rcBuf + rb_ret.x1 * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = elemPtr := by
        rw [hx1_ci, ← helem_eq]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        change (ci % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ci) % 2 ^ 64; omega
      sym_steps to 0x07c; sym_branch hcbz_mk
      · exfalso; have := (ofNat64_eq_zero_iff (by omega)).mp hcbz_mk; omega
      · have hmkCap_ne0 : ¬ mkCap = 0 := by omega
        simp only [hmkCap_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
        rw [hmadd_eq]; sym_steps to 0x094; sym_bind_regs r094
        let R_rs :=
          ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (rsPtr + 8#64) .full rcBuf ∗
          ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
          ProtoChainSliceOwn m.Block rcBuf .full ((rs.receiverChains.map .ofReceiverChain).take ci) ∗
          ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * (ci + 1))) .full
            ((rs.receiverChains.map .ofReceiverChain).drop (ci + 1)) ∗
          (if rcCap = 0 then emp else ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rs.receiverChains.length))
            (104 * (rcCap - rs.receiverChains.length)) ∗ m.Block rcBuf (104 * rcCap)) ∗
          OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
          ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
          ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
          ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗ ptsTo (rsPtr + 0xac#64) .full padRs ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ R_tail
        have hrepack_erased :
            ProtoChainOwn m.Block elemPtr .full (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx targetPos }) ∗ R_rs ⊢
            RatchetStateOwn m.Block rsPtr .full
              { rs with receiverChains := rs.receiverChains.set ci { ch with messageKeys := ch.messageKeys.eraseIdx targetPos } } ∗
              (PublicKeyAt theirEkPtr dqEk theirEk ∗ R_tail) := by
          let rs' := { rs with receiverChains := rs.receiverChains.set ci { ch with messageKeys := ch.messageKeys.eraseIdx targetPos } }
          dsimp only [R_rs]; rw [← helem_eq]
          have hset := protoChainSliceOwn_set m.Block .full (rs.receiverChains.map .ofReceiverChain) rcBuf ci
            (.ofReceiverChain { ch with messageKeys := ch.messageKeys.eraseIdx targetPos }) (by simp [hci_lt])
          rw [← List.map_set] at hset; sep_rw [Entails.of_eq hset]
          have hlen_set : rs'.receiverChains.length = rs.receiverChains.length := by simp [rs']
          rw [← hlen_set]
          sep_rw [Entails.of_eq (vecProtoChain_payload_split m.Block rcBuf rcCap rs'.receiverChains (by omega)).symm]
          simp only [↓reduceIte]
          sep_rw [pack_ratchetState_full m.Block rsPtr rs' padRs rcCap rcBuf hrs176 hpadRs hrs24 (by omega) hrc63 hrc104_63 hrcNz hrcAl hrcBnd]
          sep_frame
        have hmul_mk : BitVec.ofNat 64 ch.messageKeys.length * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
            BitVec.ofNat 64 (104 * ch.messageKeys.length) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          change (ch.messageKeys.length % 2 ^ 64 * 104) % 2 ^ 64 = (104 * ch.messageKeys.length) % 2 ^ 64; omega
        have hloop := take_search_found_loop_094 m F rb0 sretPtr rsPtr elemPtr mkBuf
          rs theirEk ck counter msgType ch kTarget ci targetPos mkCap pa sa stackRem
          R_rs (PublicKeyAt theirEkPtr dqEk theirEk ∗ R_tail)
          hpl hcode hrt hm hmemmove hsp_bound hsp_al hstack_free hsret_al hsret_bnd
          hlt hci hch hchains hfind hget_t heq_t hprev_t
          helem104 hmkCap_ne0 hmkLe hmk63 hmk104_63 hmkNz hmkAl hmkBnd hrepack_erased
          targetPos 0 (ch.messageKeys.length - 1) r094 (by omega) (by omega)
          rfl hfp4c (by dsimp only [r094]; bv_omega) (by dsimp only [r094]; rw [hmul_mk]; bv_omega)
          rfl rfl hx22_4c rfl hw20_4c (simdCsEq_v8_15 hs_after)
        refine Reaches.mono_pre (by dsimp only [R_rs]; sep_frame) (Reaches.mono_post ?_ hloop)
        intro _; refine sepConj_mono_right _ (sepExists_mono fun _ => ?_); sep_frame

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2d
