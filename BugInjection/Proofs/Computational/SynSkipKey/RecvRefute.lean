/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import

/-!
# Whisper-`recv` Tier 1a Refutation Carrier & Session-Serialization Separation (`SynSkipKey.RecvRefute`)

Reusable, image-free lemmas for skipped-key-cache computational disproofs (`Synthetic/Bug08`,
`Synthetic/Bug15`):
1. `binaryRefinementRefuted_of_recv_whisper_ne`: a single whisper `recv` call
   (`wireWhisper :: c`) on a domain-valid `PqParty` whose `cliRun elf` outcome differs from
   `pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes` with **zero**
   `SampleNTT` hypotheses.
2. Pure protobuf length separation on `SessionEncode1.encodeRecordStructure` / `sessEnc`:
   - `encodeRecordStructure_ne_of_rc_cons`: prepending a receiver chain strictly increases
     encoded `SessionRecord` byte length (`Bug08`: 6 chains vs 5).
   - `encodeRecordStructure_ne_of_single_rc_mk_cons`: prepending a skipped `MessageKey` on a
     single receiver chain strictly increases encoded `SessionRecord` byte length (`Bug15`:
     1 skipped key vs 0).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.RecvRefute

open Arm64.Process (ElfImage)
open CryptoVerification.E2E (UnreachedPqxdhPrimitives wireWhisper)
open CryptoVerification.SignalSession (
  Outcome PqParty PqxdhPartyInSpecDomain cliRun pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome realPEParams stdinCapBytes
)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoMessageKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds varintLen_eq_encodeVarint_length
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeChainList encodeChainRaw encodeDelimited encodeDelimited_length
  encodeMessageKey encodeMessageKeyList encodeRecordStructure encodeSessionStructure
  sessEnc
)

/-! ## 1. Tier 1a Single-Call Whisper `recv` Refutation (Zero `SampleNTT` Hypotheses) -/

/-- A single whisper `recv` execution on a domain-valid `PqParty` with
`(wireWhisper :: c).length ≤ stdinCapBytes` whose `cliRun elf` outcome differs from
`pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recv_whisper_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hc : (wireWhisper :: c).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
      scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hSpec := (hCorr dummyX).1
  have hcLt : c.length < 2 ^ 32 := by
    have hcap : stdinCapBytes < 2 ^ 32 := by decide
    simp only [List.length_cons] at hc
    omega
  have hRecv := (hSpec st hDom).2.2.1 c rc hcLt
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wireWhisper :: c).length > stdinCapBytes := Nat.not_lt.mpr hc
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

/-! ## 2. Pure Protobuf Length Separation on `SessionRecord` Encoding -/

private theorem encodeVarintLoop_len_mono :
    ∀ (fuel : Nat) (v1 v2 : BitVec 64), v1 ≤ v2 →
      (CryptoVerification.LibsignalSpqrV1.encodeVarintLoop fuel v1).length ≤
        (CryptoVerification.LibsignalSpqrV1.encodeVarintLoop fuel v2).length
  | 0, _, _, _ => Nat.le_refl 0
  | fuel + 1, v1, v2, hle => by
    unfold CryptoVerification.LibsignalSpqrV1.encodeVarintLoop
    by_cases h1 : v1 < 0x80#64
    · simp only [h1, ↓reduceIte, List.length_singleton]
      by_cases h2 : v2 < 0x80#64
      · simp [h2]
      · simp only [h2, ↓reduceIte, List.length_cons]; omega
    · have h2 : ¬ v2 < 0x80#64 := by
        rw [BitVec.le_def] at hle
        rw [BitVec.lt_def] at h1 ⊢
        omega
      simp only [h1, h2, ↓reduceIte, List.length_cons]
      have hshr : v1 >>> 7 ≤ v2 >>> 7 := by
        rw [BitVec.le_def] at hle ⊢
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right hle
      exact Nat.succ_le_succ (encodeVarintLoop_len_mono fuel (v1 >>> 7) (v2 >>> 7) hshr)

/-- `varintLen (BitVec.ofNat 64 n)` is monotone for `m ≤ n < 2 ^ 64`. -/
theorem varintLen_ofNat_mono {m n : Nat} (hle : m ≤ n) (hn : n < 2 ^ 64) :
    varintLen (BitVec.ofNat 64 m) ≤ varintLen (BitVec.ofNat 64 n) := by
  rw [varintLen_eq_encodeVarint_length, varintLen_eq_encodeVarint_length]
  unfold CryptoVerification.LibsignalSpqrV1.encodeVarint
    CryptoVerification.LibsignalSpqrV1.encode_varint
  simp only [List.nil_append]
  refine encodeVarintLoop_len_mono _ _ _ ?_
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]
  exact hle

/-- Delimited protobuf field encoding is strictly length-monotone for bodies `< 2 ^ 64`. -/
theorem encodeDelimited_len_lt {tag : BitVec 8} {b1 b2 : List (BitVec 8)}
    (hlt : b1.length < b2.length) (hb2 : b2.length < 2 ^ 64) :
    (encodeDelimited tag b1).length < (encodeDelimited tag b2).length := by
  rw [encodeDelimited_length, encodeDelimited_length]
  unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen
  have hm := varintLen_ofNat_mono (Nat.le_of_lt hlt) hb2
  omega

/-- Every delimited protobuf field encodes to at least 2 bytes (1 tag + ≥ 1 varint). -/
theorem encodeDelimited_len_ge_two (tag : BitVec 8) (body : List (BitVec 8)) :
    2 ≤ (encodeDelimited tag body).length := by
  rw [encodeDelimited_length]
  unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen
  have hb := (varintLen_bounds (BitVec.ofNat 64 body.length)).1
  omega

/-- Prepending a receiver chain strictly increases `encodeSessionStructure` byte length. -/
theorem encodeSessionStructure_len_lt_of_rc_cons
    (sd : ProtoSessionData) (ch0 : ProtoChainData) :
    (encodeSessionStructure sd).length <
      (encodeSessionStructure { sd with receiverChains := ch0 :: sd.receiverChains }).length := by
  unfold encodeSessionStructure
  dsimp only [encodeChainList]
  have hge := encodeDelimited_len_ge_two 0x3a#8 (encodeChainRaw ch0)
  simp only [List.length_append]
  omega

/-- Prepending a skipped `MessageKey` on a single receiver chain strictly increases
`encodeSessionStructure` byte length. -/
theorem encodeSessionStructure_len_lt_of_single_rc_mk_cons
    (sd : ProtoSessionData) (ch : ProtoChainData) (mk0 : ProtoMessageKeyData)
    (hlt64 : (encodeChainRaw { ch with messageKeys := mk0 :: ch.messageKeys }).length < 2 ^ 64) :
    (encodeSessionStructure { sd with receiverChains := [ch] }).length <
      (encodeSessionStructure
        { sd with receiverChains := [{ ch with messageKeys := mk0 :: ch.messageKeys }] }).length := by
  have hraw_lt : (encodeChainRaw ch).length <
      (encodeChainRaw { ch with messageKeys := mk0 :: ch.messageKeys }).length := by
    unfold encodeChainRaw
    dsimp only [encodeMessageKeyList]
    have hge := encodeDelimited_len_ge_two 0x22#8 (encodeMessageKey mk0)
    simp only [List.length_append]
    omega
  have hch_lt := encodeDelimited_len_lt (tag := 0x3a#8) hraw_lt hlt64
  unfold encodeSessionStructure
  dsimp only [encodeChainList]
  simp only [List.length_append, List.append_nil]
  omega

/-- Strictly different `encodeSessionStructure` byte lengths (below `2 ^ 64`) separate
`encodeRecordStructure [] (some _)` and `sessEnc [] (some _)`. -/
theorem encodeRecordStructure_ne_of_sess_len_lt
    {sd1 sd2 : ProtoSessionData}
    (hlt : (encodeSessionStructure sd1).length < (encodeSessionStructure sd2).length)
    (hlt64 : (encodeSessionStructure sd2).length < 2 ^ 64) :
    encodeRecordStructure [] (some sd1) ≠ encodeRecordStructure [] (some sd2) := by
  intro heq
  have hlen := congrArg List.length heq
  unfold encodeRecordStructure at hlen
  simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePrevSessions,
    List.append_nil] at hlen
  have hlt' := encodeDelimited_len_lt (tag := 0x0a#8) hlt hlt64
  omega

theorem sessEnc_ne_of_sess_len_lt
    {sd1 sd2 : ProtoSessionData}
    (hlt : (encodeSessionStructure sd1).length < (encodeSessionStructure sd2).length)
    (hlt64 : (encodeSessionStructure sd2).length < 2 ^ 64) :
    sessEnc [] (some sd1) ≠ sessEnc [] (some sd2) := by
  unfold sessEnc
  intro heq
  injection heq with hbytes
  exact encodeRecordStructure_ne_of_sess_len_lt hlt hlt64 hbytes

end BugInjection.Proofs.Computational.SynSkipKey.RecvRefute
