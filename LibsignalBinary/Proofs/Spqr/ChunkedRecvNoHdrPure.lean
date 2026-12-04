/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` Pure & Spatial Bridges (`ChunkedRecvNoHdrPure`)

Pure non-panic inversion of `NoHeaderReceived.recv_hdr_chunk`, constant-time `compare_prefix`
64-bit / 128-bit NEON reduction identities, `PolyDecoder.new 1152` stack-frame materialization,
`rev64` big-endian encoding, and unaligned byte-shuffle helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure

open Arm64
open Carbon (
  SepProp Dfrac Entails MachineRegs emp ptsTo ptsToU8 ptsToU64
  ptsTo_nil ptsTo_append sepConj_mono sepExists_intro
  pure_sepConj_intro_left
)
open Carbon.Pure (
  readSlice writeSlice readSlice_length writeSlice_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error Epoch Chunk SortedSetPt PolyDecoder Authenticator
  StatesResult isNonZero compare_prefix
  HEADER_SIZE ENCAPSULATION_KEY_SIZE spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn SortedSetPtOwn SortedSetSliceOwn PolyDecoderOwn
  SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  DecoderRecvWf decodedMessage_some_length
)

/-! ## 1. `PolyDecoder.new 1152` (`ekDec`) & Non-Panic Inversion of `recv_hdr_chunk` -/

/-- Fresh `PolyDecoder` created by `PolyDecoder.new ENCAPSULATION_KEY_SIZE` (`1152` B, `576` pts). -/
@[expose] def ekDec : PolyDecoder :=
  { ptsNeeded := 576
    pts := List.replicate 16 SortedSetPt.new
    isComplete := false }

theorem polyDecoder_new_1152 :
    PolyDecoder.new ENCAPSULATION_KEY_SIZE = .ok (.ok ekDec) := rfl

theorem ekDec_wf : DecoderRecvWf ekDec := by
  refine ⟨?_, by decide⟩
  intro s hs
  rw [ekDec, List.mem_replicate] at hs
  rcases hs with ⟨_, rfl⟩
  exact List.Pairwise.nil

/-- Non-panic inversion of `NoHeaderReceived.recv_hdr_chunk` up to `decoded_message`. -/
theorem recv_hdr_chunk_nonpanic {F : ShaCompress}
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk)
    (hpan : !(self.recv_hdr_chunk ep chunk).isPanic) :
    ep = self.uc.epoch ∧
      ∃ (dec' : PolyDecoder) (optMsg : Option (List (BitVec 8))),
        self.receiving_hdr.addChunk chunk = .ok dec' ∧
        dec'.decodedMessage = .ok optMsg := by
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk at hpan
  by_cases hep : ep != self.uc.epoch
  · simp [hep, StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hpan
  · have hep_eq : ep = self.uc.epoch := by simpa [bne_iff_ne] using hep
    refine ⟨hep_eq, ?_⟩
    simp only [hep, Bool.false_eq_true, ↓reduceIte, spqrPolyApi] at hpan
    cases hadd : self.receiving_hdr.addChunk chunk with
    | error e =>
      simp [hadd, Except.mapError, StatesResult.ofPanic, Bind.bind, Except.bind,
        StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hpan
    | ok dec' =>
      cases hdec : dec'.decodedMessage with
      | error e =>
        simp [hadd, hdec, Except.mapError, StatesResult.ofPanic, Bind.bind, Except.bind,
          StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hpan
      | ok optMsg =>
        exact ⟨dec', optMsg, rfl, hdec⟩

/-- `optMsg = none` branch equation for `NoHeaderReceived.recv_hdr_chunk`. -/
theorem recv_hdr_chunk_eq_stillReceiving {F : ShaCompress}
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder)
    (hep : ep = self.uc.epoch)
    (hadd : self.receiving_hdr.addChunk chunk = .ok dec')
    (hdec : dec'.decodedMessage = .ok none) :
    self.recv_hdr_chunk ep chunk =
      .ok (.stillReceiving { uc := self.uc, receiving_hdr := dec' }) := by
  subst hep
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk
  simp [spqrPolyApi, hadd, hdec, Except.mapError, StatesResult.ofPanic, Bind.bind, Except.bind]

/-- Full non-panic inversion and branch equations on the `optMsg = some hdrFull` path. -/
theorem recv_hdr_chunk_some_props {F : ShaCompress}
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dec' : PolyDecoder) (hdrFull : List (BitVec 8))
    (hpan : !(self.recv_hdr_chunk ep chunk).isPanic)
    (hep : ep = self.uc.epoch)
    (hadd : self.receiving_hdr.addChunk chunk = .ok dec')
    (hpts : dec'.ptsNeeded = self.receiving_hdr.ptsNeeded)
    (hdec : dec'.decodedMessage = .ok (some hdrFull)) :
    let hdr := hdrFull.take 64
    let mac := hdrFull.drop 64
    let cmac := (hmacWith F self.uc.auth.macKey
      (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32
    hdrFull.length = 2 * self.receiving_hdr.ptsNeeded ∧
      64 ≤ hdrFull.length ∧
      hdrFull.length ≤ 96 ∧
      mac.length = hdrFull.length - 64 ∧
      mac.length ≤ 32 ∧
      hdr.length = 64 ∧
      hdrFull = hdr ++ mac ∧
      self.uc.auth.macKey.length < 2 ^ 32 ∧
      (compare_prefix mac cmac = 0#8 →
        self.recv_hdr_chunk ep chunk =
          .ok (.done { uc := { epoch := self.uc.epoch, auth := self.uc.auth, hdr := hdr },
                       receiving_ek := ekDec })) ∧
      (compare_prefix mac cmac ≠ 0#8 →
        self.recv_hdr_chunk ep chunk = .error (.err .macVerifyFailed)) := by
  subst hep
  dsimp only
  have hlen_full : hdrFull.length = 2 * self.receiving_hdr.ptsNeeded := by
    rw [← hpts]; exact decodedMessage_some_length hdec
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk at hpan ⊢
  have hbne : (self.uc.epoch != self.uc.epoch) = false := bne_self_eq_false _
  have hadd_api : spqrPolyApi.add_chunk self.receiving_hdr chunk = .ok dec' := by
    simp [spqrPolyApi, hadd, Except.mapError]
  have hdec_api : spqrPolyApi.decoded_message dec' = .ok (some hdrFull) := by
    simp [spqrPolyApi, hdec, Except.mapError]
  have hnew_api : spqrPolyApi.decoder_new ENCAPSULATION_KEY_SIZE = .ok (.ok ekDec) := by
    simp [spqrPolyApi, polyDecoder_new_1152, Except.mapError]
  simp only [hbne, Bool.false_eq_true, ↓reduceIte, hadd_api, hdec_api, hnew_api, HEADER_SIZE,
    StatesResult.ofPanic, Bind.bind, Except.bind] at hpan ⊢
  by_cases hlt64 : hdrFull.length < 64
  · simp [hlt64, StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hpan
  · simp only [hlt64, ↓reduceIte] at hpan ⊢
    have hge64 : 64 ≤ hdrFull.length := by omega
    have hhdr_len : (hdrFull.take 64).length = 64 := List.length_take_of_le hge64
    have hmac_len : (hdrFull.drop 64).length = hdrFull.length - 64 := List.length_drop
    unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.recv_header at hpan ⊢
    simp only [hbne, Bool.false_eq_true, ↓reduceIte, spqrAuthApi,
      Authenticator.verifyHdrError, Authenticator.verifyHdr,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map] at hpan ⊢
    cases hmac_call : self.uc.auth.macHdr F self.uc.epoch (hdrFull.take 64) with
    | error p =>
      simp only [hmac_call, StatesResult.ofPanic, StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bool.not_true] at hpan
      cases hpan
    | ok macTag =>
      simp only [hmac_call] at hpan ⊢
      have ⟨hmk, htag_eq⟩ : self.uc.auth.macKey.length < 2 ^ 32 ∧
          macTag = (hmacWith F self.uc.auth.macKey
            (Authenticator.hdrLabel ++ toBEBytes 8 self.uc.epoch ++ hdrFull.take 64)).take 32 := by
        unfold Authenticator.macHdr Authenticator.macHdrUnchecked Authenticator.macSize at hmac_call
        dsimp only at hmac_call
        by_cases hc : self.uc.auth.macKey.length < 2 ^ 32 ∧
            (Authenticator.hdrLabel ++ toBEBytes 8 self.uc.epoch ++ hdrFull.take 64).length < 2 ^ 32
        · simp only [hc.1, hc.2, and_self, ↓reduceIte] at hmac_call
          injection hmac_call with heq
          exact ⟨hc.1, heq.symm⟩
        · simp only [hc, ↓reduceIte] at hmac_call
          cases hmac_call
      cases hcmp_call : CryptoVerification.LibsignalSpqrV1.compare (hdrFull.drop 64) macTag with
      | error p =>
        simp only [hcmp_call, StatesResult.ofPanic, StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bool.not_true] at hpan
        cases hpan
      | ok c =>
        have htag_len : macTag.length = 32 := by
          rw [htag_eq]; simp [CryptoVerification.LibsignalSpqrV1.length_hmacWith]
        have ⟨hmle, hc_eq⟩ : (hdrFull.drop 64).length ≤ macTag.length ∧
            c = compare_prefix (hdrFull.drop 64) macTag := by
          unfold CryptoVerification.LibsignalSpqrV1.compare at hcmp_call
          by_cases hm : (hdrFull.drop 64).length ≤ macTag.length
          · simp only [hm, ↓reduceIte] at hcmp_call
            injection hcmp_call with heq
            exact ⟨hm, heq.symm⟩
          · simp only [hm, ↓reduceIte] at hcmp_call
            cases hcmp_call
        have hmle32 : (hdrFull.drop 64).length ≤ 32 := by omega
        simp only [StatesResult.ofPanic]
        subst htag_eq hc_eq
        refine ⟨hlen_full, hge64, by omega, hmac_len, hmle32, hhdr_len,
          (List.take_append_drop 64 hdrFull).symm, hmk, ?_, ?_⟩
        · intro heq0
          have hbne0 : (compare_prefix (hdrFull.drop 64) _ != 0#8) = false :=
            bne_eq_false_iff_eq.mpr heq0
          simp only [hbne0, Bool.false_eq_true, ↓reduceIte, Except.mapError]
        · intro hne0
          have hbne0 : (compare_prefix (hdrFull.drop 64) _ != 0#8) = true :=
            bne_iff_ne.mpr hne0
          simp only [hbne0, ↓reduceIte, Except.mapError,
            CryptoVerification.LibsignalSpqrV1.AuthError.toError]

/-! ## 2. Constant-Time `xorOrBytes` & `reduceOr64` / NEON Reduction Identities -/

/-- Left-to-right bytewise `(r, (a, b)) ↦ r ||| (a ^^^ b)` accumulator of `spqr::util::compare`. -/
@[expose] def xorOrBytes (lhs rhs : List (BitVec 8)) (acc : BitVec 8) : BitVec 8 :=
  (lhs.zip rhs).foldl (fun r (a, b) => r ||| (a ^^^ b)) acc

theorem compare_prefix_eq_xorOrBytes (lhs rhs : List (BitVec 8)) :
    compare_prefix lhs rhs = isNonZero (xorOrBytes lhs rhs 0#8) := rfl

@[simp] theorem xorOrBytes_nil_left (rhs : List (BitVec 8)) (acc : BitVec 8) :
    xorOrBytes [] rhs acc = acc := rfl

@[simp] theorem xorOrBytes_cons (a : BitVec 8) (xs : List (BitVec 8))
    (b : BitVec 8) (ys : List (BitVec 8)) (acc : BitVec 8) :
    xorOrBytes (a :: xs) (b :: ys) acc = xorOrBytes xs ys (acc ||| (a ^^^ b)) := rfl

theorem xorOrBytes_acc_or (lhs rhs : List (BitVec 8)) (u v : BitVec 8) :
    xorOrBytes lhs rhs (u ||| v) = u ||| xorOrBytes lhs rhs v := by
  induction lhs generalizing rhs v with
  | nil => simp [xorOrBytes]
  | cons a xs ih =>
    cases rhs with
    | nil => simp [xorOrBytes]
    | cons b ys =>
      rw [xorOrBytes_cons, xorOrBytes_cons, BitVec.or_assoc]
      exact ih ys (v ||| (a ^^^ b))

theorem xorOrBytes_append {xs1 xs2 ys1 ys2 : List (BitVec 8)} (acc : BitVec 8)
    (hlen : xs1.length = ys1.length) :
    xorOrBytes (xs1 ++ xs2) (ys1 ++ ys2) acc =
      xorOrBytes xs2 ys2 (xorOrBytes xs1 ys1 acc) := by
  unfold xorOrBytes
  rw [List.zip_append hlen, List.foldl_append]

/-- Exact 64-bit-to-8-bit bitwise OR reduction (`orr >>32; orr >>16; lsr >>8; orr w0`). -/
@[expose] def reduceOr64 (w : BitVec 64) : BitVec 8 :=
  let s32 := w ||| (w >>> 32)
  let s16 := s32 ||| (s32 >>> 16)
  ((s16.truncate 32) ||| ((s16 >>> 8).truncate 32)).truncate 8

theorem reduceOr64_def_zext (w : BitVec 64) :
    (let s32 := w ||| (w >>> 32)
     let s16 := s32 ||| (s32 >>> 16)
     (((s16.truncate 32) ||| ((s16 >>> 8).truncate 32)).zeroExtend 64)).truncate 8 =
      reduceOr64 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h64 : i < 64 := by omega
  simp only [reduceOr64, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    hi, h64, decide_true, Bool.true_and]

@[simp] theorem reduceOr64_zero : reduceOr64 0#64 = 0#8 := by decide

theorem bitvec_or4_swap {n : Nat} (a b c d : BitVec n) :
    (a ||| b) ||| (c ||| d) = (a ||| c) ||| (b ||| d) := by
  rw [BitVec.or_assoc, ← BitVec.or_assoc b c d, BitVec.or_comm b c,
      BitVec.or_assoc c b d, ← BitVec.or_assoc a c (b ||| d)]

theorem reduceOr64_or (u v : BitVec 64) :
    reduceOr64 (u ||| v) = reduceOr64 u ||| reduceOr64 v := by
  have hs32 : (u ||| v) ||| ((u ||| v) >>> 32) = (u ||| (u >>> 32)) ||| (v ||| (v >>> 32)) := by
    rw [BitVec.ushiftRight_or_distrib, bitvec_or4_swap]
  have hs16 : ∀ (a b : BitVec 64),
      (a ||| b) ||| ((a ||| b) >>> 16) = (a ||| (a >>> 16)) ||| (b ||| (b >>> 16)) := by
    intro a b; rw [BitVec.ushiftRight_or_distrib, bitvec_or4_swap]
  dsimp only [reduceOr64]
  rw [hs32, hs16]
  simp only [BitVec.ushiftRight_or_distrib, BitVec.truncate_eq_setWidth, BitVec.setWidth_or]
  exact bitvec_or4_swap _ _ _ _

theorem list_len8_expand {bs : List (BitVec 8)} (h : bs.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ | cases h

theorem reduceOr64_xor_word64 {xs ys : List (BitVec 8)}
    (hx : xs.length = 8) (hy : ys.length = 8) :
    reduceOr64 (word64OfBytesLE ys 0 ^^^ word64OfBytesLE xs 0) = xorOrBytes xs ys 0#8 := by
  rcases list_len8_expand hx with ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  rcases list_len8_expand hy with ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [reduceOr64, word64OfBytesLE, word32OfBytesLE, xorOrBytes, List.zip_cons_cons,
      List.zip_nil_right, List.foldl_cons, List.foldl_nil, List.getD_cons_zero, List.getD_cons_succ,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_zero]
    simp (config := { decide := true }) only [↓reduceIte, Bool.false_or]
    rw [Bool.xor_comm (b0.getLsbD _), Bool.xor_comm (b1.getLsbD _),
        Bool.xor_comm (b2.getLsbD _), Bool.xor_comm (b3.getLsbD _),
        Bool.xor_comm (b4.getLsbD _), Bool.xor_comm (b5.getLsbD _),
        Bool.xor_comm (b6.getLsbD _), Bool.xor_comm (b7.getLsbD _)]
    generalize (a0.getLsbD _ ^^ b0.getLsbD _) = x0,
      (a1.getLsbD _ ^^ b1.getLsbD _) = x1,
      (a2.getLsbD _ ^^ b2.getLsbD _) = x2,
      (a3.getLsbD _ ^^ b3.getLsbD _) = x3,
      (a4.getLsbD _ ^^ b4.getLsbD _) = x4,
      (a5.getLsbD _ ^^ b5.getLsbD _) = x5,
      (a6.getLsbD _ ^^ b6.getLsbD _) = x6,
      (a7.getLsbD _ ^^ b7.getLsbD _) = x7
    revert x0 x1 x2 x3 x4 x5 x6 x7; decide

theorem ext16b_eight_lo64 (v : BitVec 128) :
    ((((v ++ v : BitVec 256) >>> 64).truncate 128).truncate 64) = v.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h128 : i < 128 := by omega
  have h64_lt : 64 + i < 128 := by omega
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, h128, h64_lt,
    decide_true, ↓reduceIte, Bool.true_and]

private theorem truncate64_xor128 (x y : BitVec 128) :
    (x ^^^ y).truncate 64 = x.truncate 64 ^^^ y.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and]

theorem word128_xor_lo_hi {xs ys : List (BitVec 8)}
    (hx : xs.length = 16) (hy : ys.length = 16) :
    let v := word128OfBytesLE ys 0 ^^^ word128OfBytesLE xs 0
    reduceOr64 (v.truncate 64 ||| v.extractLsb' 64 64) = xorOrBytes xs ys 0#8 := by
  intro v
  have hx0 : (xs.take 8).length = 8 := by simp [hx]
  have hx1 : (xs.drop 8).length = 8 := by simp [hx]
  have hy0 : (ys.take 8).length = 8 := by simp [hy]
  have hy1 : (ys.drop 8).length = 8 := by simp [hy]
  have hlo : v.truncate 64 = word64OfBytesLE (ys.take 8) 0 ^^^ word64OfBytesLE (xs.take 8) 0 := by
    have hwx : (word128OfBytesLE xs 0).truncate 64 = word64OfBytesLE (xs.take 8) 0 := by
      have he : (word128OfBytesLE xs 0).truncate 64 = (word128OfBytesLE xs 0).extractLsb' 0 64 := rfl
      rw [he, ← Carbon.Pure.word64OfBytesLE_leBytes128_lo (word128OfBytesLE xs 0),
          leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
      rcases list_len8_expand hx0 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, heq⟩
      conv_lhs => rw [← List.take_append_drop 8 xs, heq]
      rw [heq]; rfl
    have hwy : (word128OfBytesLE ys 0).truncate 64 = word64OfBytesLE (ys.take 8) 0 := by
      have he : (word128OfBytesLE ys 0).truncate 64 = (word128OfBytesLE ys 0).extractLsb' 0 64 := rfl
      rw [he, ← Carbon.Pure.word64OfBytesLE_leBytes128_lo (word128OfBytesLE ys 0),
          leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
      rcases list_len8_expand hy0 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, heq⟩
      conv_lhs => rw [← List.take_append_drop 8 ys, heq]
      rw [heq]; rfl
    dsimp only [v]
    rw [truncate64_xor128, hwy, hwx]
  have hhi : v.extractLsb' 64 64 =
      word64OfBytesLE (ys.drop 8) 0 ^^^ word64OfBytesLE (xs.drop 8) 0 := by
    have hexor : v.extractLsb' 64 64 =
        (word128OfBytesLE ys 0).extractLsb' 64 64 ^^^ (word128OfBytesLE xs 0).extractLsb' 64 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [v, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    have hwx : (word128OfBytesLE xs 0).extractLsb' 64 64 = word64OfBytesLE (xs.drop 8) 0 := by
      rw [← Carbon.Pure.word64OfBytesLE_leBytes128_hi (word128OfBytesLE xs 0),
          leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
      rcases list_len8_expand hx0 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, heq⟩
      conv_lhs => rw [← List.take_append_drop 8 xs, heq]
      rfl
    have hwy : (word128OfBytesLE ys 0).extractLsb' 64 64 = word64OfBytesLE (ys.drop 8) 0 := by
      rw [← Carbon.Pure.word64OfBytesLE_leBytes128_hi (word128OfBytesLE ys 0),
          leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
      rcases list_len8_expand hy0 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, heq⟩
      conv_lhs => rw [← List.take_append_drop 8 ys, heq]
      rfl
    rw [hexor, hwy, hwx]
  rw [hlo, hhi, reduceOr64_or, reduceOr64_xor_word64 hx0 hy0, reduceOr64_xor_word64 hx1 hy1]
  conv_rhs => rw [← List.take_append_drop 8 xs, ← List.take_append_drop 8 ys]
  rw [xorOrBytes_append 0#8 (by omega), ← xorOrBytes_acc_or, BitVec.or_zero]

/-! ## 3. `rev64`, `orr #9`, `writeSlice`/`readSlice`, `ekDecBytes`, & `SpqrErrorOwn` Bridges -/

theorem leBytes64_rev64_eq_toBEBytes8 (x : BitVec 64) :
    leBytes64 (rev64 x) = toBEBytes 8 x := by
  have hbyte : ∀ k : Nat, k < 8 →
      (rev64 x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * (7 - k)) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { decide := true }) only [rev64, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']; rfl)
  dsimp only [leBytes64, toBEBytes]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero]
  refine congrArg₂ List.cons (hbyte 0 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 1 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 2 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 3 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 4 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 5 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 6 (by omega)) ?_
  exact congrArg₂ List.cons (hbyte 7 (by omega)) rfl

theorem align16_orr_nine {p : BitVec 64} (h : p.toNat % 16 = 0) :
    p ||| 9#64 = p + 9#64 := by
  have hlo : p &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change p.toNat &&& 15 = 0
    rw [Nat.and_two_pow_sub_one_eq_mod p.toNat 4]
    exact h
  have hdisj : p &&& 9#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h4 : i < 4
    · have hb := congrArg (fun x => x.getLsbD i) hlo
      have h15 : (15#64).getLsbD i = true := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h15, Bool.and_true] at hb
      simp [hb]
    · have hlt : 9 < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 9 < 2 ^ 4)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i))
      have hdiv : 9 / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
      have h9 : (9#64).getLsbD i = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      simp [h9]
  exact (BitVec.add_eq_or_of_and_eq_zero p 9#64 hdisj).symm

theorem getElem_readSlice {bs : List (BitVec 8)} {off len i : Nat}
    (h : off + len ≤ bs.length) (hi : i < len) :
    (readSlice bs off len)[i]'(by rw [readSlice_length h]; exact hi) =
      bs[off + i]'(by omega) := by
  simp only [readSlice, List.getElem_take, List.getElem_drop]

theorem getElem_writeSlice {bs patch : List (BitVec 8)} {off i : Nat}
    (hw : off + patch.length ≤ bs.length) (hi : i < bs.length) :
    (writeSlice bs off patch)[i]'(by rw [writeSlice_length hw]; exact hi) =
      if h1 : i < off then bs[i]
      else if h2 : i < off + patch.length then patch[i - off]'(by omega)
      else bs[i] := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem]
  have ht : (bs.take off).length = off := List.length_take_of_le (by omega)
  unfold writeSlice
  rw [List.append_assoc, List.getElem?_append]
  by_cases h1 : i < off
  · have h1' : i < (bs.take off).length := by omega
    simp only [h1', h1, ↓reduceIte, ↓reduceDIte,
      List.getElem?_take_of_lt h1, List.getElem?_eq_getElem hi]
  · have h1' : ¬i < off := h1
    rw [ht, List.getElem?_append]
    simp only [h1', ↓reduceIte, ↓reduceDIte]
    by_cases h2 : i < off + patch.length
    · have h2' : i - off < patch.length := by omega
      simp only [h2', h2, ↓reduceIte, ↓reduceDIte, List.getElem?_eq_getElem (by omega)]
    · have h2' : ¬i - off < patch.length := by omega
      simp only [h2', h2, ↓reduceIte, ↓reduceDIte, List.getElem?_drop,
        show off + patch.length + (i - off - patch.length) = i by omega,
        List.getElem?_eq_getElem hi]

theorem leBytes64_word64_readSlice8 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hl : (readSlice bs off 8).length = 8 := readSlice_length h
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes128_word128_readSlice16 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 16) 0) = readSlice bs off 16 := by
  have hl : (readSlice bs off 16).length = 16 := readSlice_length h
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

theorem byte_zext_trunc_readSlice1 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 1 ≤ bs.length) :
    [((((readSlice bs off 1).getD 0 0#8).zeroExtend 64).truncate 8)] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases h1 : readSlice bs off 1 with _ | ⟨b, _ | _⟩ <;> simp [h1] at hl ⊢

/-- Overlapping unaligned write sequence at `0x530..0x56c` reproduces `authBs` (`48` B). -/
theorem done_auth_shuffle_eq {authBs dstBs : List (BitVec 8)}
    (ha : authBs.length = 48) (hd : dstBs.length = 48) :
    writeSlice
      (writeSlice
        (writeSlice
          (writeSlice
            (writeSlice dstBs 0 (readSlice authBs 0 8))
            32 (readSlice authBs 32 16))
          8 (readSlice authBs 8 1))
        9 (readSlice authBs 9 16))
      24 (readSlice authBs 24 8) = authBs := by
  have hr0 : (readSlice authBs 0 8).length = 8 := readSlice_length (by omega)
  have hr32 : (readSlice authBs 32 16).length = 16 := readSlice_length (by omega)
  have hr8 : (readSlice authBs 8 1).length = 1 := readSlice_length (by omega)
  have hr9 : (readSlice authBs 9 16).length = 16 := readSlice_length (by omega)
  have hr24 : (readSlice authBs 24 8).length = 8 := readSlice_length (by omega)
  generalize hd1 : writeSlice dstBs 0 (readSlice authBs 0 8) = d1
  have hl1 : d1.length = 48 := by subst hd1; rw [writeSlice_length (by omega)]; exact hd
  generalize hd2 : writeSlice d1 32 (readSlice authBs 32 16) = d2
  have hl2 : d2.length = 48 := by subst hd2; rw [writeSlice_length (by omega)]; exact hl1
  generalize hd3 : writeSlice d2 8 (readSlice authBs 8 1) = d3
  have hl3 : d3.length = 48 := by subst hd3; rw [writeSlice_length (by omega)]; exact hl2
  generalize hd4 : writeSlice d3 9 (readSlice authBs 9 16) = d4
  have hl4 : d4.length = 48 := by subst hd4; rw [writeSlice_length (by omega)]; exact hl3
  generalize hd5 : writeSlice d4 24 (readSlice authBs 24 8) = d5
  have hl5 : d5.length = 48 := by subst hd5; rw [writeSlice_length (by omega)]; exact hl4
  refine List.ext_getElem (by omega) fun i hi _ => ?_
  have hi48 : i < 48 := by omega
  subst hd5
  rw [getElem_writeSlice (by omega) (by omega)]
  by_cases h24 : i < 24
  · simp only [h24, ↓reduceDIte]
    subst hd4
    rw [getElem_writeSlice (by omega) (by omega)]
    by_cases h9 : i < 9
    · simp only [h9, ↓reduceDIte]
      subst hd3
      rw [getElem_writeSlice (by omega) (by omega)]
      by_cases h8 : i < 8
      · simp only [h8, ↓reduceDIte]
        subst hd2
        have hlt32 : i < 32 := by omega
        rw [getElem_writeSlice (by omega) (by omega)]
        simp only [hlt32, ↓reduceDIte]
        subst hd1
        have hn0 : ¬i < 0 := by omega
        have hlt08 : i < 0 + (readSlice authBs 0 8).length := by omega
        rw [getElem_writeSlice (by omega) (by omega)]
        simp only [hn0, hlt08, ↓reduceDIte]
        rw [getElem_readSlice (by omega) (by omega)]
        congr 1; omega
      · have hlt9 : i < 8 + (readSlice authBs 8 1).length := by omega
        simp only [h8, hlt9, ↓reduceDIte]
        rw [getElem_readSlice (by omega) (by omega)]
        congr 1; omega
    · have hlt25 : i < 9 + (readSlice authBs 9 16).length := by omega
      simp only [h9, hlt25, ↓reduceDIte]
      rw [getElem_readSlice (by omega) (by omega)]
      congr 1; omega
  · simp only [h24, ↓reduceDIte]
    by_cases h32 : i < 32
    · have hlt32 : i < 24 + (readSlice authBs 24 8).length := by omega
      simp only [hlt32, ↓reduceDIte]
      rw [getElem_readSlice (by omega) (by omega)]
      congr 1; omega
    · have hn32 : ¬i < 24 + (readSlice authBs 24 8).length := by omega
      simp only [hn32, ↓reduceDIte]
      subst hd4
      have hn9 : ¬i < 9 := by omega
      have hn25 : ¬i < 9 + (readSlice authBs 9 16).length := by omega
      rw [getElem_writeSlice (by omega) (by omega)]
      simp only [hn9, hn25, ↓reduceDIte]
      subst hd3
      have hn8 : ¬i < 8 := by omega
      have hn9' : ¬i < 8 + (readSlice authBs 8 1).length := by omega
      rw [getElem_writeSlice (by omega) (by omega)]
      simp only [hn8, hn9', ↓reduceDIte]
      subst hd2
      have hlt48 : i < 32 + (readSlice authBs 32 16).length := by omega
      rw [getElem_writeSlice (by omega) (by omega)]
      simp only [h32, hlt48, ↓reduceDIte]
      rw [getElem_readSlice (by omega) (by omega)]
      congr 1; omega

/-- 24-byte header of an empty `SortedSetPt.new` (`cap = 0, ptr = 2, len = 0`). -/
@[expose] def ekDecBucketBytes : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 2#64 ++ leBytes64 0#64

/-- 400-byte layout of `ekDec` (`[SortedSetPt.new; 16]`, `ptsNeeded = 576`, `isComplete = false`). -/
@[expose] def ekDecBytes (pad7 : List (BitVec 8)) : List (BitVec 8) :=
  (List.replicate 16 ekDecBucketBytes).flatten ++ leBytes64 576#64 ++ [0#8] ++ pad7

theorem ekDecBucketBytes_length : ekDecBucketBytes.length = 24 := rfl

theorem ekDecBuckets_length : (List.replicate 16 ekDecBucketBytes).flatten.length = 384 := by
  simp [ekDecBucketBytes_length]

theorem ekDecBytes_length {pad7 : List (BitVec 8)} (hp : pad7.length = 7) :
    (ekDecBytes pad7).length = 400 := by
  rw [ekDecBytes, List.length_append, List.length_append, List.length_append,
    ekDecBuckets_length, hp]
  rfl

theorem ekDecBytes_head_split {pad7 : List (BitVec 8)} :
    leBytes64 0#64 ++ ([2#8] ++ (ekDecBytes pad7).drop 9) = ekDecBytes pad7 := by
  have hbkt : leBytes64 0#64 ++ ([2#8] ++ ekDecBucketBytes.drop 9) = ekDecBucketBytes := rfl
  have h16 : (List.replicate 16 ekDecBucketBytes).flatten =
      ekDecBucketBytes ++ (List.replicate 15 ekDecBucketBytes).flatten := rfl
  unfold ekDecBytes
  have hdrop :
      ((List.replicate 16 ekDecBucketBytes).flatten ++ leBytes64 576#64 ++ [0#8] ++ pad7).drop 9 =
        (List.replicate 16 ekDecBucketBytes).flatten.drop 9 ++ leBytes64 576#64 ++ [0#8] ++ pad7 := by
    rw [List.append_assoc, List.append_assoc,
        List.drop_append_of_le_length (by rw [ekDecBuckets_length]; omega),
        ← List.append_assoc, ← List.append_assoc]
  rw [hdrop, h16, List.drop_append_of_le_length (by rw [ekDecBucketBytes_length]; omega)]
  have hassoc :
      leBytes64 0#64 ++ ([2#8] ++ ((ekDecBucketBytes.drop 9 ++
          (List.replicate 15 ekDecBucketBytes).flatten) ++ leBytes64 576#64 ++ [0#8] ++ pad7)) =
        (leBytes64 0#64 ++ ([2#8] ++ ekDecBucketBytes.drop 9)) ++
          (List.replicate 15 ekDecBucketBytes).flatten ++ leBytes64 576#64 ++ [0#8] ++ pad7 := by
    simp only [List.append_assoc]
  rw [hassoc, hbkt]

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

theorem ptsTo_ekDecBucket_entails_sortedSetPtOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    ptsTo ptr .full ekDecBucketBytes ⊢ SortedSetPtOwn block ptr .full SortedSetPt.new := by
  unfold SortedSetPtOwn SpqrFlatVecOwn SortedSetPt.new LibsignalBinary.Proofs.Spqr.Defs.ptListLeBytes
  apply Entails.trans _ (sepExists_intro _ 0)
  apply Entails.trans _ (sepExists_intro _ 2#64)
  simp only [List.flatMap_nil, List.length_nil, Nat.zero_div, Nat.zero_mul, ↓reduceIte]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, trivial, Nat.le_refl 0, by decide, by decide,
    by decide, by decide, by decide⟩)
  unfold ekDecBucketBytes ptsToU64
  rw [List.append_assoc, ptsTo_append (by decide), ptsTo_append (by decide)]
  change (ptsTo ptr .full (leBytes64 0#64) ∗
    (ptsTo (ptr + 8#64) .full (leBytes64 2#64) ∗
      ptsTo ((ptr + 8#64) + 8#64) .full (leBytes64 0#64))) ⊢ _
  simp only [BitVec.add_assoc]
  sep_cancel

theorem ptsTo_ekDecBuckets_entails_sortedSetSliceOwn (block : BitVec 64 → Nat → SepProp) :
    ∀ (n : Nat) (ptr : BitVec 64), ptr.toNat + 24 * n ≤ 2 ^ 64 →
      ptsTo ptr .full (List.replicate n ekDecBucketBytes).flatten ⊢
        SortedSetSliceOwn block ptr .full (List.replicate n SortedSetPt.new)
  | 0, ptr, _ => by
    simp only [List.replicate_zero, List.flatten_nil, SortedSetSliceOwn, ptsTo_nil]
    exact Entails.rfl
  | n + 1, ptr, hbnd => by
    simp only [List.replicate_succ, List.flatten_cons, SortedSetSliceOwn]
    have htail_len : (List.replicate n ekDecBucketBytes).flatten.length = 24 * n := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate_nat,
          ekDecBucketBytes_length, Nat.mul_comm]
    rw [ptsTo_append (by rw [ekDecBucketBytes_length, htail_len]; omega)]
    change (ptsTo ptr .full ekDecBucketBytes ∗
      ptsTo (ptr + 24#64) .full (List.replicate n ekDecBucketBytes).flatten) ⊢ _
    have hb1 : ptr.toNat + 24 ≤ 2 ^ 64 := by omega
    have hb2 : (ptr + 24#64).toNat + 24 * n ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 24) (n2 := 24 * n) (by omega)
    exact sepConj_mono (ptsTo_ekDecBucket_entails_sortedSetPtOwn block ptr hb1)
      (ptsTo_ekDecBuckets_entails_sortedSetSliceOwn block n (ptr + 24#64) hb2)

theorem ptsTo_ekDecBytes_entails_polyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {pad7 : List (BitVec 8)}
    (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64) (hpad : pad7.length = 7) :
    ptsTo ptr .full (ekDecBytes pad7) ⊢ PolyDecoderOwn block ptr .full ekDec := by
  unfold PolyDecoderOwn ekDec
  apply Entails.trans _ (sepExists_intro _ pad7)
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, by simp, by decide, hpad⟩)
  unfold ekDecBytes ptsToU64 ptsToU8
  have hl8 : (leBytes64 576#64).length = 8 := rfl
  have hl1 : ([0#8] : List (BitVec 8)).length = 1 := rfl
  have hlen1 : (List.replicate 16 ekDecBucketBytes).flatten.length +
      (leBytes64 576#64 ++ ([0#8] ++ pad7)).length ≤ 2 ^ 64 := by
    rw [ekDecBuckets_length, List.length_append, List.length_append, hl8, hl1, hpad]; omega
  have hlen2 : (leBytes64 576#64).length + ([0#8] ++ pad7).length ≤ 2 ^ 64 := by
    rw [List.length_append, hl8, hl1, hpad]; omega
  have hlen3 : ([0#8] : List (BitVec 8)).length + pad7.length ≤ 2 ^ 64 := by
    rw [hl1, hpad]; omega
  have hb384 : BitVec.ofNat 64 (List.replicate 16 ekDecBucketBytes).flatten.length = 0x180#64 := by
    rw [ekDecBuckets_length]
  have hb8 : BitVec.ofNat 64 (leBytes64 576#64).length = 8#64 := rfl
  have hb1 : BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 := rfl
  rw [List.append_assoc, List.append_assoc,
      ptsTo_append hlen1, hb384,
      ptsTo_append hlen2, hb8,
      ptsTo_append hlen3, hb1]
  change (ptsTo ptr .full (List.replicate 16 ekDecBucketBytes).flatten ∗
    (ptsTo (ptr + 0x180#64) .full (leBytes64 576#64) ∗
      (ptsTo ((ptr + 0x180#64) + 8#64) .full [0#8] ∗
        ptsTo (((ptr + 0x180#64) + 8#64) + 1#64) .full pad7))) ⊢ _
  simp only [BitVec.add_assoc]
  refine Entails.trans (sepConj_mono
    (ptsTo_ekDecBuckets_entails_sortedSetSliceOwn block 16 ptr (by omega)) Entails.rfl) ?_
  sep_perm

theorem ptsTo_macErr_entails_spqrErrorOwn (ptr : BitVec 64) {bs : List (BitVec 8)}
    (hbnd : ptr.toNat + 0x18 ≤ 2 ^ 64) (hlen : bs.length = 24) (hb0 : bs[0]? = some 3#8) :
    ptsTo ptr .full bs ⊢ SpqrErrorOwn ptr .full .macVerifyFailed := by
  unfold SpqrErrorOwn
  apply Entails.trans _ (sepExists_intro _ bs)
  have hm : SpqrErrorBytesMatch bs .macVerifyFailed := ⟨hlen, hb0, trivial⟩
  refine Entails.trans ?_ (pure_intro_left ⟨hbnd, hm⟩)
  change ptsTo ptr .full bs ⊢ ptsTo ptr .full bs ∗ emp
  sep_cancel

/-! ## 6. Epilogue `SimdEq` Chaining Helpers -/

@[expose] def simdCallee8 (r : MachineRegs) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (r.simd.v8.truncate 64, r.simd.v9.truncate 64,
   r.simd.v10.truncate 64, r.simd.v11.truncate 64,
   r.simd.v12.truncate 64, r.simd.v13.truncate 64,
   r.simd.v14.truncate 64, r.simd.v15.truncate 64)

structure SimdEq (pre post : MachineRegs) : Prop where
  eq : simdCallee8 post = simdCallee8 pre := by exact Eq.refl _

theorem SimdEq.refl (a : MachineRegs) : SimdEq a a := ⟨Eq.refl _⟩

theorem SimdEq.trans_rfl {a b c : MachineRegs}
    (h1 : SimdEq a b)
    (hv8  : c.simd.v8  = b.simd.v8  := by exact Eq.refl _)
    (hv9  : c.simd.v9  = b.simd.v9  := by exact Eq.refl _)
    (hv10 : c.simd.v10 = b.simd.v10 := by exact Eq.refl _)
    (hv11 : c.simd.v11 = b.simd.v11 := by exact Eq.refl _)
    (hv12 : c.simd.v12 = b.simd.v12 := by exact Eq.refl _)
    (hv13 : c.simd.v13 = b.simd.v13 := by exact Eq.refl _)
    (hv14 : c.simd.v14 = b.simd.v14 := by exact Eq.refl _)
    (hv15 : c.simd.v15 = b.simd.v15 := by exact Eq.refl _) : SimdEq a c := by
  refine ⟨Eq.trans ?_ h1.eq⟩
  unfold simdCallee8; rw [hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]

theorem SimdEq.of_cs {a b : MachineRegs} (h : Carbon.CalleeSavedPreserved a b) : SimdEq a b := by
  refine ⟨?_⟩; unfold simdCallee8
  rw [h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq]

theorem SimdEq.step_cs {a b b' c : MachineRegs}
    (h1 : SimdEq a b) (hcs : Carbon.CalleeSavedPreserved b' c)
    (hv8  : b'.simd.v8  = b.simd.v8  := by exact Eq.refl _)
    (hv9  : b'.simd.v9  = b.simd.v9  := by exact Eq.refl _)
    (hv10 : b'.simd.v10 = b.simd.v10 := by exact Eq.refl _)
    (hv11 : b'.simd.v11 = b.simd.v11 := by exact Eq.refl _)
    (hv12 : b'.simd.v12 = b.simd.v12 := by exact Eq.refl _)
    (hv13 : b'.simd.v13 = b.simd.v13 := by exact Eq.refl _)
    (hv14 : b'.simd.v14 = b.simd.v14 := by exact Eq.refl _)
    (hv15 : b'.simd.v15 = b.simd.v15 := by exact Eq.refl _) : SimdEq a c :=
  ⟨(SimdEq.of_cs hcs).eq.trans
    ((SimdEq.trans_rfl h1 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15).eq)⟩

theorem SimdEq.step_simd {a b b' c : MachineRegs}
    (h1 : SimdEq a b) (h2 : SimdEq b' c)
    (hv8  : b'.simd.v8  = b.simd.v8  := by exact Eq.refl _)
    (hv9  : b'.simd.v9  = b.simd.v9  := by exact Eq.refl _)
    (hv10 : b'.simd.v10 = b.simd.v10 := by exact Eq.refl _)
    (hv11 : b'.simd.v11 = b.simd.v11 := by exact Eq.refl _)
    (hv12 : b'.simd.v12 = b.simd.v12 := by exact Eq.refl _)
    (hv13 : b'.simd.v13 = b.simd.v13 := by exact Eq.refl _)
    (hv14 : b'.simd.v14 = b.simd.v14 := by exact Eq.refl _)
    (hv15 : b'.simd.v15 = b.simd.v15 := by exact Eq.refl _) : SimdEq a c :=
  ⟨h2.eq.trans ((SimdEq.trans_rfl h1 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15).eq)⟩

structure GprSpEq (pre post : MachineRegs) : Prop where
  (x19_eq : post.x19 = pre.x19 := by exact Eq.refl _) (x20_eq : post.x20 = pre.x20 := by exact Eq.refl _)
  (x21_eq : post.x21 = pre.x21 := by exact Eq.refl _) (x22_eq : post.x22 = pre.x22 := by exact Eq.refl _)
  (x23_eq : post.x23 = pre.x23 := by exact Eq.refl _) (x24_eq : post.x24 = pre.x24 := by exact Eq.refl _)
  (x25_eq : post.x25 = pre.x25 := by exact Eq.refl _) (x26_eq : post.x26 = pre.x26 := by exact Eq.refl _)
  (x27_eq : post.x27 = pre.x27 := by exact Eq.refl _) (x28_eq : post.x28 = pre.x28 := by exact Eq.refl _)
  (x29_eq : post.x29 = pre.x29 := by exact Eq.refl _) (sp_eq  : post.sp  = pre.sp  := by exact Eq.refl _)

theorem calleeSaved_of_gpr_simd {pre r_out : MachineRegs}
    (hg : GprSpEq pre r_out) (hs : SimdEq pre r_out) :
    Carbon.CalleeSavedPreserved pre r_out := by
  have heq := hs.eq
  unfold simdCallee8 at heq
  injection heq with h8 ht1
  injection ht1 with h9 ht2
  injection ht2 with h10 ht3
  injection ht3 with h11 ht4
  injection ht4 with h12 ht5
  injection ht5 with h13 ht6
  injection ht6 with h14 h15
  exact { x19_eq := hg.x19_eq, x20_eq := hg.x20_eq, x21_eq := hg.x21_eq, x22_eq := hg.x22_eq,
          x23_eq := hg.x23_eq, x24_eq := hg.x24_eq, x25_eq := hg.x25_eq, x26_eq := hg.x26_eq,
          x27_eq := hg.x27_eq, x28_eq := hg.x28_eq, x29_eq := hg.x29_eq, sp_eq := hg.sp_eq,
          d8_eq := h8, d9_eq := h9, d10_eq := h10, d11_eq := h11,
          d12_eq := h12, d13_eq := h13, d14_eq := h14, d15_eq := h15 }

end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure
