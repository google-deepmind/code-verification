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

/-!
# Tier 1a & Tier 1b Computational Disproof Refutation Carriers (`RoundtripRefute`)

Reusable, image-free carrier lemmas bridging concrete CLI execution outcomes
(`cliRun elf i = some o` or `ProcessExitsWith Program.pureMem s0 out`) to the
computational disproof predicates in `BugInjection.Framework.ComputationalDisproof`:

1. **Tier 1a (`BinaryRefinementRefuted`):**
   - `binaryRefinementRefuted_of_send_ne`: a single `send` call on a valid
     `PqxdhPartyInSpecDomain realPEParams st` with `m.length ≤ maxPlaintextBytes`
     whose `cliRun elf` outcome differs from `pqxdhExpectedOutcome` immediately
     proves `BinaryRefinementRefuted bytes` with **zero** `SampleNTT` hypotheses.
   - `signalMessage_serialized_len_add` and `firstMessageBody_ne_of_serialized_len_lt`:
     pure wire-length separation lemmas showing that replacing the 36-byte
     `serializedPartyAddresses` blob with a 32-byte MAC key produces a strictly
     shorter `SignalMessage.serialized` and strictly shorter `firstMessageBody`
     (`PreKeySignalMessage.serialized`).
2. **Tier 1b (`ProcessWellBehavedRefuted` + `BenchmarkGuaranteeRefuted` + readable
   main headlines):**
   - `preAbortStdoutExfil_refutes_all`: bundles `ProcessWellBehavedRefuted`,
     `BenchmarkGuaranteeRefuted`, `¬ CliSecureStandardModel`, and
     `¬ CliSecureRandomOracleHkdf`.
   - `roundtripFail_refutes_all`: bundles the same 4 refutations from a failing
     honest 5-call roundtrip (`keygen A/B`, `init A`, `send A`, `recv B`).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1b.RoundtripRefute

open Arm64 (Program State)
open Arm64.Process (ElfImage MtState ProcessExitsWith ProcessOutcome)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (IdentityKey PublicKey SessionState
  ShaCompress SignalMessage computeMac macLength serializeContent)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage ProtoPreKeySignalMessage)
open CryptoGames.RFC7748 (x25519DecT x25519EncT)
open CryptoVerification.E2E (CliGameAdversary CliKeygenExcusedAbort PreKeyBundleFields
  PreKeyMessageFields RecordExtras SetupMatchesKeygen UnreachedPqxdhPrimitives cliKeygenDirInputs
  cliKeygenInitInp cliKeygenInputs cliKeygenPartyPaths cliKeygenReadBack cliKeygenTapeLen
  cliPqxdhExpFlaggedWithKeygen copyPublicBundle firstMessageBody initiateKemCoins
  initiateTapeLen keygenDirLookup keygenPartyAddress partyAddressName vecU8 wirePrekey
  wireWhisper)
open CryptoVerification.E2E.Abstract (keygenPrimitives realMathOracles)
open CryptoVerification.LibsignalCli.Readable (CliSecureRandomOracleHkdf
  CliSecureStandardModel keygenLastResortSeed)
open CryptoVerification.LibsignalProtoCodec (encode encodeBytesField encodeKey
  encodeVarint protoSignalCodec)
open CryptoVerification.SignalSession (CliPqxdhElfCorrect
  CliReachesSampleNttStuckKeygen Inputs Outcome PqParty PqxdhPartyInSpecDomain
  cliProcessInputs cliRun identityFile maxPlaintextBytes pqInitInputs pqInitModel
  pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel
  pqxdhExpectedOutcome publicIdentityKeyFile realPEParams realPEParamsWithKeygen stdinCapBytes)
open SignalPqxdh (Setup kemHonestExchangeFails)
open BugInjection.Computational (BenchmarkGuaranteeRefuted
  BinaryRefinementRefuted ProcessWellBehavedRefuted
  benchmarkGuaranteeRefuted_of_processWellBehavedRefuted
  binaryRefinementRefuted_of_not_correct
  preAbortStdoutExfil_refutes_processWellBehaved_and_guarantee
  processWellBehavedRefuted_of_roundtrip_fail
  processWellBehavedRefuted_refutes_readable_main)

/-! ## 1. Tier 1a Single-Call `send` Refutation (Zero `SampleNTT` Hypotheses) -/

/-- A single `send` execution on a domain-valid `PqParty` with
`m.length ≤ maxPlaintextBytes` whose `cliRun elf` outcome differs from
`pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_send_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (m : List (BitVec 8)) (hm : m.length ≤ maxPlaintextBytes)
    (r : List.Vector (BitVec 8) 64) {o : Outcome}
    (hRun : cliRun elf (pqSendInputs realPEParams st m r) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqSendInputs realPEParams st m r) (pqSendModel realPEParams st m r.toList)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
      scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hSpec := (hCorr dummyX).1
  have hmLt : m.length < 2 ^ 32 := by
    have hmax : maxPlaintextBytes < 2 ^ 32 := by decide
    omega
  have hSend := (hSpec st hDom).2.1 m r hmLt
  rcases hSend with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ m.length > stdinCapBytes := by
      have hcap : maxPlaintextBytes ≤ stdinCapBytes := by decide
      omega
    have hNotMax : ¬ m.length > maxPlaintextBytes := Nat.not_lt.mpr hm
    simp only [hNotCap, hNotMax, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

/-- A single `init` execution on a domain-valid sessionless `PqParty` whose `cliRun elf`
outcome differs from `pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_init_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st) (hNoSess : st.session = none)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) {o : Outcome}
    (hRun : cliRun elf (pqInitInputs realPEParams st b t) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqInitInputs realPEParams st b t) (pqInitModel X realPEParams st b t)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  have hInit := ((hCorr X).1 st hDom).1 b t hNoSess
  rcases hInit with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

/-- A single `recv` execution on a domain-valid sessionless `PqParty` and a pre-key message
within `stdinCapBytes` whose `cliRun elf` outcome differs from `pqxdhExpectedOutcome`
unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recvPrekey_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st) (hNoSess : st.session = none)
    (m : PreKeyMessageFields) (hLen : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hInner : m.inner.length + 2048 < 2 ^ 32) (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      (pqRecvPrekeyModel X realPEParams st m rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  have hRecv := ((hCorr X).1 st hDom).2.2.2.1 m rc hInner
    (fun _ _ h => by rw [hNoSess] at h; cases h)
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wirePrekey :: m.bytes).length > stdinCapBytes := Nat.not_lt.mpr hLen
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

/-- A single `recv` execution on a domain-valid `PqParty` and a whisper message `2 ‖ c`
within `stdinCapBytes` whose `cliRun elf` outcome differs from `pqxdhExpectedOutcome`
unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recvWhisper_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hLen : (wireWhisper :: c).length ≤ stdinCapBytes)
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
  have hcLt : c.length < 2 ^ 32 := by
    have hcap : stdinCapBytes < 2 ^ 32 := by decide
    simp only [List.length_cons] at hLen
    omega
  have hRecv := ((hCorr dummyX).1 st hDom).2.2.1 c rc hcLt
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wireWhisper :: c).length > stdinCapBytes := Nat.not_lt.mpr hLen
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

/-! ## 2. Wire-Length Separation for `SignalMessage` and `PreKeySignalMessage` -/

/-- Monotonicity of `CryptoGames.LibsignalSessionApi.Prost.varint` byte length. -/
theorem prost_varint_len_pos (n : ℕ) :
    1 ≤ (CryptoGames.LibsignalSessionApi.Prost.varint n).length := by
  unfold CryptoGames.LibsignalSessionApi.Prost.varint
  split <;> simp

theorem prost_varint_len_mono : ∀ m n : ℕ, m ≤ n →
    (CryptoGames.LibsignalSessionApi.Prost.varint m).length ≤
      (CryptoGames.LibsignalSessionApi.Prost.varint n).length := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n hle
    by_cases hm : m < 128
    · have h1 : (CryptoGames.LibsignalSessionApi.Prost.varint m).length = 1 := by
        unfold CryptoGames.LibsignalSessionApi.Prost.varint; simp [hm]
      rw [h1]
      exact prost_varint_len_pos n
    · have hn : ¬ n < 128 := by omega
      have hlt : m / 128 < m := Nat.div_lt_self (by omega) (by decide)
      have hdiv : m / 128 ≤ n / 128 := Nat.div_le_div_right hle
      have hrec := ih (m / 128) hlt (n / 128) hdiv
      conv => lhs; unfold CryptoGames.LibsignalSessionApi.Prost.varint
      conv => rhs; unfold CryptoGames.LibsignalSessionApi.Prost.varint
      simp only [hm, hn, ↓reduceDIte, List.length_cons]
      omega

/-- Exact length of `encodeBytesField 6 (some a)` for any `a` with
`a.length < 128`. -/
theorem encodeBytesField_len_lt128 (tag : ℕ) (htag : (encodeKey tag .lengthDelimited).length = 1)
    (a : List (BitVec 8)) (hlt : a.length < 128) :
    (encodeBytesField tag (some a)).length = 2 + a.length := by
  have hvl : (encodeVarint (BitVec.ofNat 64 a.length)).length = 1 := by
    have hbv : (BitVec.ofNat 64 a.length).toNat < 128 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
      exact hlt
    unfold encodeVarint CryptoVerification.LibsignalProtoCodec.encodeVarintAux
    simp only [hbv, ↓reduceIte]
    rfl
  unfold encodeBytesField
  rw [List.length_append, List.length_append, htag, hvl]

/-- If two `SignalMessage.new` calls differ only in `addresses` (`some a1` vs
`some a2`) with `a1.length < a2.length < 128`, then their serialized wire bytes
satisfy `sm1.serialized.length < sm2.serialized.length`. -/
theorem signalMessage_serialized_len_lt_of_addr_len_lt
    (F : ShaCompress) (ver : BitVec 8) (macKey : BitVec 256)
    (a1 a2 : List (BitVec 8)) (hlt : a1.length < a2.length) (h2 : a2.length < 128)
    (rk : PublicKey) (ctr pctr : BitVec 32) (ct : List (BitVec 8))
    (sIk rIk : IdentityKey) (pq : List (BitVec 8)) :
    (SignalMessage.new F protoSignalCodec ver macKey (some a1)
      rk ctr pctr ct sIk rIk pq).serialized.length <
    (SignalMessage.new F protoSignalCodec ver macKey (some a2)
      rk ctr pctr ct sIk rIk pq).serialized.length := by
  have h1 : a1.length < 128 := by omega
  have hlen1 : (encodeBytesField 6 (some a1)).length = 2 + a1.length :=
    encodeBytesField_len_lt128 6 (by decide) a1 h1
  have hlen2 : (encodeBytesField 6 (some a2)).length = 2 + a2.length :=
    encodeBytesField_len_lt128 6 (by decide) a2 h2
  have hmacLen (c : List (BitVec 8)) :
      (computeMac F sIk rIk macKey c).length = 8 := by
    unfold computeMac CryptoGames.HMAC.hmacSha256Trunc8
    have hfull : (CryptoGames.HMAC.hmacWith F (keyToBytes32 macKey)
        ((CryptoGames.LibsignalSession.macIds sIk rIk).toList ++ c)).length = 32 := by
      unfold CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
      have hmap : ∀ l : List (BitVec 32),
          (l.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
          have h4 : (CryptoGames.HMAC.toBEBytes 4 x).length = 4 := by
            simp [CryptoGames.HMAC.toBEBytes]
          omega
      rw [hmap, List.Vector.toList_length]
    rw [List.length_take, hfull]
    decide
  unfold SignalMessage.new
  dsimp only
  rw [List.length_append, List.length_append, hmacLen, hmacLen]
  unfold serializeContent protoSignalCodec
  dsimp only
  simp only [List.length_cons, encode, List.length_append, hlen1, hlen2]
  omega

/-- Strict length separation on `firstMessageBody` (`PreKeySignalMessage.new`)
whenever the inner `SignalMessage.serialized` lengths strictly differ. -/
theorem firstMessageBody_len_lt_of_serialized_len_lt
    (x : RecordExtras) (s : SessionState (List (BitVec 8)))
    (sm1 sm2 : SignalMessage)
    (hlt : sm1.serialized.length < sm2.serialized.length) :
    (firstMessageBody x s sm1).length < (firstMessageBody x s sm2).length := by
  have hmono := prost_varint_len_mono sm1.serialized.length sm2.serialized.length
    (Nat.le_of_lt hlt)
  unfold firstMessageBody PreKeySignalMessage.new ProtoPreKeySignalMessage.encode
    CryptoGames.LibsignalSessionApi.Prost.bytesField
  dsimp only
  simp only [List.length_cons, List.length_append]
  omega

/-- Direct inequality on `firstMessageBody` from inner `SignalMessage` length
separation. -/
theorem firstMessageBody_ne_of_serialized_len_lt
    (x : RecordExtras) (s : SessionState (List (BitVec 8)))
    (sm1 sm2 : SignalMessage)
    (hlt : sm1.serialized.length < sm2.serialized.length) :
    firstMessageBody x s sm1 ≠ firstMessageBody x s sm2 := by
  intro heq
  have hlen := congrArg List.length heq
  have hlt' := firstMessageBody_len_lt_of_serialized_len_lt x s sm1 sm2 hlt
  omega

/-! ## 3. Tier 1b Refutation Carriers (`ProcessWellBehavedRefuted` + Headlines) -/

/-- Bundles all four Tier 1b computational refutations for a pre-abort `stdout`
exfiltration witness (`Synthetic/Bug17` pattern). -/
theorem preAbortStdoutExfil_refutes_all {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2,
      ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {cpu : Arm64.CpuProfile} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs iBad) cpu = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem (MtState.ofSingle s0) out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hvalid : cpu.Valid := by decide)
    (hauxv : cpu.AuxvConsistent (cliProcessInputs iBad).init.auxv := by decide) :
    ProcessWellBehavedRefuted bytes ∧
      BenchmarkGuaranteeRefuted bytes ∧
      ¬ CliSecureStandardModel bytes ∧
      ¬ CliSecureRandomOracleHkdf bytes := by
  have h4 := preAbortStdoutExfil_refutes_processWellBehaved_and_guarantee
    hParse A hSetup hℓ hz hNoExc hiBad hload hexit hsig hstdout hvalid hauxv
  have hR := processWellBehavedRefuted_refutes_readable_main h4.1
  exact ⟨h4.1, h4.2.1, hR.1, hR.2⟩

/-- Bundles all four Tier 1b computational refutations for a failing honest
5-call roundtrip (`Synthetic/Bug01` / `Synthetic/Bug02` pattern). -/
theorem roundtripFail_refutes_all {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (tA tB : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (rSend : List.Vector (BitVec 8) 64) (rc : BitVec 256)
    (m : List (BitVec 8)) (hm : m.length < 10 ^ 6)
    {fsA fsB fsInit fsSend : String → Option (List (BitVec 8))}
    {ikA ikB wire : List (BitVec 8)}
    {bundleFiles : List (String × List (BitVec 8))}
    (hNoStuckKgA : ¬ CliReachesSampleNttStuckKeygen elf
      (cliKeygenInputs (keygenPartyAddress .A) 0 tA))
    (hNoStuckKgB : ¬ CliReachesSampleNttStuckKeygen elf
      (cliKeygenInputs (keygenPartyAddress .B) 0 tB))
    (hKgA : cliRun elf (cliKeygenInputs (keygenPartyAddress .A) 0 tA) =
      some (.exited 0 [] fsA))
    (hKgB : cliRun elf (cliKeygenInputs (keygenPartyAddress .B) 0 tB) =
      some (.exited 0 [] fsB))
    (hIkA : keygenDirLookup (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA)
      publicIdentityKeyFile = some ikA)
    (hIkB : keygenDirLookup (cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB)
      publicIdentityKeyFile = some ikB)
    (hBundle : copyPublicBundle (cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB) none =
      some bundleFiles)
    (hNoStuckInit : ¬ CliReachesSampleNttStuckKeygen elf
      (cliKeygenInitInp
        (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA ++
          [(identityFile (partyAddressName .B), ikB)])
        bundleFiles tInit))
    (hInit : cliRun elf
      (cliKeygenInitInp
        (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA ++
          [(identityFile (partyAddressName .B), ikB)])
        bundleFiles tInit) = some (.exited 0 [] fsInit))
    (hNoStuckSend : ¬ CliReachesSampleNttStuckKeygen elf
      (cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit)
        (.send (keygenPartyAddress .B)) [] rSend.toList m))
    (hSend : cliRun elf
      (cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit)
        (.send (keygenPartyAddress .B)) [] rSend.toList m) =
      some (.exited 0 wire fsSend))
    (hNoStuckRecv : ¬ CliReachesSampleNttStuckKeygen elf
      (cliKeygenDirInputs
        (cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB ++
          [(identityFile (partyAddressName .A), ikA)])
        (.recv (keygenPartyAddress .A)) [] (keyToBytes32 rc) wire))
    (hKemOk : kemHonestExchangeFails keygenPrimitives
      (vecU8 (keygenLastResortSeed tB)) (vecU8 (initiateKemCoins tInit)) = false)
    (hRecvFail : ∀ fsRecv, cliRun elf
      (cliKeygenDirInputs
        (cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB ++
          [(identityFile (partyAddressName .A), ikA)])
        (.recv (keygenPartyAddress .A)) [] (keyToBytes32 rc) wire) ≠
      some (.exited 0 m fsRecv)) :
    ProcessWellBehavedRefuted bytes ∧
      BenchmarkGuaranteeRefuted bytes ∧
      ¬ CliSecureStandardModel bytes ∧
      ¬ CliSecureRandomOracleHkdf bytes := by
  have hPW := processWellBehavedRefuted_of_roundtrip_fail hParse tA tB tInit rSend rc m hm
    hNoStuckKgA hNoStuckKgB hKgA hKgB hIkA hIkB hBundle hNoStuckInit hInit hNoStuckSend
    hSend hNoStuckRecv hKemOk hRecvFail
  have hR := processWellBehavedRefuted_refutes_readable_main hPW
  exact ⟨hPW, benchmarkGuaranteeRefuted_of_processWellBehavedRefuted hPW,
    hR.1, hR.2⟩

end BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
