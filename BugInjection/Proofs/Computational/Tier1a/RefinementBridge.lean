/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Proofs.SignalSession.PqClosure
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
public import BugInjection.Proofs.Computational.Tier1a.CryptoFast
public import BugInjection.Proofs.Computational.Tier1a.SessionDecode
public import BugInjection.Proofs.Computational.Tier1a.FsEquiv

/-!
# Tier 1a (`BinaryRefinementRefuted`) Reusable Computational Disproof Bridge

Pure `LibsignalBinary`-only bridge lifting concrete `cliRun` / `CliRunsTo`
execution witnesses on a mutant `libsignal-cli` ELF directly into
`BugInjection.Computational.BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect`),
with zero `SampleNTT` non-divergence boilerplate, zero `Symbolic.*` imports,
`0 sorry`, and `std3`-only axioms.

## Structure
1. Core Tier 1a elimination (`dummyUnreached`, `outcomeOrExcusedAbort_of_some`,
   `binaryRefinementRefuted_of_elf_not_correct`).
2. Direct single-call refutation lemmas (`refute_direct_init`,
   `refute_direct_send`, `refute_direct_recvWhisper`,
   `refute_direct_recvPrekey`, `refute_direct_recvPrekey_noMatch`,
   `refute_direct_keygen`) — ideal for v0.78.0-native single-call ELF proofs.
3. Multi-call `keygen` + `CliSpecDirReadEquiv` stepping combinators
   (`bootstrapKeygen`, `inSpecDomain_withPeerId`, `stepInit_accept`,
   `stepSend_accept`, `stepRecvPrekey_accept`, `stepRecvWhisper_accept`).
4. Reusable clean-spec contradiction lemmas covering the Historical and Natural
   bug families (`pqRecvPrekeyModel_none_of_highbit_baseKey`,
   `pqRecvPrekeyModel_removes_opk`, `send_pending_inner_addresses_eq`,
   `send_pending_mac_ok`, `messageEncrypt_next_chainKey`,
   `pqInitModel_extract_keys`, `tryDecryptFromRecord_single_skipped_removed`,
   `spqrV1_send_keysUnsampled_salt_none`).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.RefinementBridge

open Arm64.Process (ElfImage initFsState)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)
open BugInjection.Proofs.Computational.Tier1a.CryptoFast (
  fastCrypto fastCrypto_eq_realCrypto
)
open BugInjection.Proofs.Computational.Tier1a.FsEquiv (
  dirReadEquiv_encodeDir_encodeKeygenOut encodeDir_keys_valid
  fsReadEquiv_of_dirReadEquiv isBundleKeyBool isCliFsKeyBool
)
open BugInjection.Proofs.Computational.Tier1a.SessionDecode (
  decodePreKeyInner decodePreKeyInner_firstMessageBody
  decodeSignalProto decodeSignalProto_signalMessage_new
  signalMessage_new_verifyMac
)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey MessageKeyGenerator MessageType
  PublicKey ReceiverChain RootKey SenderChain SessionState SignalMessage
  SignalProtocolError rootCreateChain
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields
  RecordExtras ResponderPreKeySecrets UnreachedPqxdhPrimitives djbKey
  encodeRecordUnderExtras firstMessageBody initiateInput initiateState
  initiateTapeLen keyPairOf kyberKey modelPrims pqxdhSessionParams
  pqxdhSpqrSession recvPrekeyState wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem States spqrDeps spqrV1)
open CryptoVerification.SignalSession (
  CliPqxdhBinaryCorrect CliPqxdhElfCorrect CliReachesSampleNttStuck
  CliReachesSampleNttStuckKeygen CliRun CliSpecDirReadEquiv
  CliSpecPqxdhKeygenOrExcusedAbort CliSpecPqxdhNoMatchOrExcusedAbort
  CliSpecPqxdhOrExcusedAbort DirReadEquiv FsReadEquiv Inputs InputsFsValid
  KeygenPublicDir Outcome OutcomeDirReadEquiv OutcomeMatchesModelExceptPath
  OutcomeOrExcusedAbort PqParty PqSessionMatches PqStep
  PqxdhPartyInSpecDomain baseKeysFile cliProcessInputs cliRun coinsFile
  encodeDir encodeKeygenOut fileCapBytes filesOf identityFile keygenTapeLen
  lastResortUses markKyberUsed maxPlaintextBytes oneTimePreKeyFile
  partyAddress pqInitInputs pqInitModel pqKeygenExpectedOutcome
  pqKeygenInputs pqKeygenModel pqRecvInputs pqRecvPrekeyModel
  pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome
  preKeysNamedBy realCrypto realPEParams realPqxdhPrims removeOpk
  sessionFile stdinCapBytes wfPq_step
)
open LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv (
  pqKeygenModel_inSpecDomain
)

/-! ## 1. Core Tier 1a Elimination -/

/-- Trivial inhabitant of `UnreachedPqxdhPrimitives` (sufficient to instantiate
the universally quantified `X` in `CliPqxdhElfCorrect`). -/
def dummyUnreached : UnreachedPqxdhPrimitives where
  sigPkGen := fun _ => []
  sigSign := fun _ _ _ => []
  scalarMul := fun _ _ => []
  scalarAdd := fun _ _ => []
  kemKeyGen := fun _ => ([], [])
  pow8 := fun _ => []
  isValidDhTriple := fun _ _ _ => false

/-- Whenever `run i = some o`, `OutcomeOrExcusedAbort exc run i P` directly
yields `P o` without needing `¬ exc i`. -/
theorem outcomeOrExcusedAbort_of_some {exc : Inputs → Prop} {run : CliRun}
    {i : Inputs} {P : Outcome → Prop} {o : Outcome}
    (h : OutcomeOrExcusedAbort exc run i P) (hrun : run i = some o) : P o := by
  rcases h with ⟨o', hrun', hp⟩ | ⟨hnone, _⟩
  · have heq : o' = o := Option.some.inj (hrun'.symm.trans hrun)
    exact heq ▸ hp
  · rw [hrun] at hnone
    cases hnone

/-- Lift any refutation of `CliPqxdhElfCorrect elf` to
`BinaryRefinementRefuted bytes`. -/
theorem refute_of_not_elfCorrect {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hNot : ¬ CliPqxdhElfCorrect elf) :
    BinaryRefinementRefuted bytes :=
  binaryRefinementRefuted_of_not_correct hParse hNot

/-! ## 2. Direct Single-Call Refutation Lemmas -/

/-- Single-call Tier 1a refutation via `init`. -/
theorem refute_direct_init {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hsess : st.session = none)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
    {o : Outcome}
    (hrun : cliRun elf (pqInitInputs realPEParams st b t) = some o)
    (hne : o ≠ pqxdhExpectedOutcome realPEParams
      (pqInitInputs realPEParams st b t) (pqInitModel X realPEParams st b t)) :
    BinaryRefinementRefuted bytes := by
  refine refute_of_not_elfCorrect hParse fun hCorr => ?_
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr X).1 st hdom).1 b t hsess) hrun
  exact hne ho

/-- Single-call Tier 1a refutation via `send` (`m.length ≤ maxPlaintextBytes`). -/
theorem refute_direct_send {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64)
    (hlen : m.length ≤ maxPlaintextBytes)
    {o : Outcome}
    (hrun : cliRun elf (pqSendInputs realPEParams st m r) = some o)
    (hne : o ≠ pqxdhExpectedOutcome realPEParams
      (pqSendInputs realPEParams st m r)
      (pqSendModel realPEParams st m r.toList)) :
    BinaryRefinementRefuted bytes := by
  refine refute_of_not_elfCorrect hParse fun hCorr => ?_
  have hlt : m.length < 2 ^ 32 := by unfold maxPlaintextBytes at hlen; omega
  have hns : ¬ (m.length > stdinCapBytes) := by
    unfold maxPlaintextBytes stdinCapBytes at *; omega
  have hnm : ¬ (m.length > maxPlaintextBytes) := Nat.not_lt.mpr hlen
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr dummyUnreached).1 st hdom).2.1 m r hlt) hrun
  simp only [hns, hnm, ↓reduceIte] at ho
  exact hne ho

/-- Single-call Tier 1a refutation via whisper `recv` (`2 ‖ c`). -/
theorem refute_direct_recvWhisper {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (rc : BitVec 256)
    (hlen : (wireWhisper :: c).length ≤ stdinCapBytes)
    {o : Outcome}
    (hrun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some o)
    (hne : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes := by
  refine refute_of_not_elfCorrect hParse fun hCorr => ?_
  have hlt : c.length < 2 ^ 32 := by
    simp only [List.length_cons, stdinCapBytes] at hlen; omega
  have hns : ¬ ((wireWhisper :: c).length > stdinCapBytes) :=
    Nat.not_lt.mpr hlen
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr dummyUnreached).1 st hdom).2.2.1 c rc hlt) hrun
  simp only [hns, ↓reduceIte] at ho
  exact hne ho

/-- Single-call Tier 1a refutation via pre-key `recv` (`3 ‖ m.bytes`, no session
or matching session). -/
theorem refute_direct_recvPrekey {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (m : PreKeyMessageFields) (rc : BitVec 256)
    (hinner : m.inner.length + 2048 < 2 ^ 32)
    (hcap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hmatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m)
    {o : Outcome}
    (hrun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) =
      some o)
    (hne : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      (pqRecvPrekeyModel X realPEParams st m rc)) :
    BinaryRefinementRefuted bytes := by
  refine refute_of_not_elfCorrect hParse fun hCorr => ?_
  have hns : ¬ ((wirePrekey :: m.bytes).length > stdinCapBytes) :=
    Nat.not_lt.mpr hcap
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr X).1 st hdom).2.2.2.1 m rc hinner hmatch) hrun
  simp only [hns, ↓reduceIte] at ho
  exact hne ho

/-- Single-call Tier 1a refutation when mutant accepts (`exit 0`) a pre-key
message that clean `pqRecvPrekeyModel` rejects (`some none`, i.e. `exit 1`). -/
theorem refute_direct_recvPrekey_accept_vs_reject
    {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (m : PreKeyMessageFields) (rc : BitVec 256)
    (hinner : m.inner.length + 2048 < 2 ^ 32)
    (hcap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hmatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m)
    (hrej : pqRecvPrekeyModel X realPEParams st m rc = some none)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) =
      some (.exited 0 out fs)) :
    BinaryRefinementRefuted bytes := by
  refine refute_direct_recvPrekey hParse X st hdom m rc hinner hcap hmatch hrun ?_
  rw [hrej]
  intro heq
  cases heq

/-- Single-call Tier 1a refutation via non-matching pre-key `recv`
(`CliSpecPqxdhNoMatchOrExcusedAbort`). -/
theorem refute_direct_recvPrekey_noMatch {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {x : RecordExtras} {g : GhostState Bytes} (hsess : st.session = some (x, g))
    (m : PreKeyMessageFields) (rc : BitVec 256)
    (hinner : m.inner.length + 2048 < 2 ^ 32)
    (hcap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hnomatch : ¬ PqSessionMatches x g m)
    {o : Outcome}
    (hrun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) =
      some o)
    (hbad : ¬ OutcomeMatchesModelExceptPath realPEParams
      (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      (sessionFile (partyAddress st.party.other))
      (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o) :
    BinaryRefinementRefuted bytes := by
  refine refute_of_not_elfCorrect hParse fun hCorr => ?_
  have hns : ¬ ((wirePrekey :: m.bytes).length > stdinCapBytes) :=
    Nat.not_lt.mpr hcap
  have ho := outcomeOrExcusedAbort_of_some
    ((hCorr X).2.1 st hdom x g hsess m rc hinner hnomatch) hrun
  simp only [hns, ↓reduceIte] at ho
  exact hbad ho

/-- Single-call Tier 1a refutation via `keygen <P> <n>` (`n ≤ 100`). -/
theorem refute_direct_keygen {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {o : Outcome}
    (hrun : cliRun elf (pqKeygenInputs P n t) = some o)
    (hne : o ≠ pqKeygenExpectedOutcome realPEParams P n t) :
    BinaryRefinementRefuted bytes := by
  refine refute_of_not_elfCorrect hParse fun hCorr => ?_
  have ho := outcomeOrExcusedAbort_of_some
    ((hCorr dummyUnreached).2.2.1 P n hn t) hrun
  exact hne ho

/-! ## 3. Multi-Call `keygen` & `CliSpecDirReadEquiv` Stepping Combinators -/

private theorem pqKeygenModel_kyberLastResort_seen_nil
    (W : PEParams)
    (xeddsaSign : List.Vector (BitVec 8) 32 → List (BitVec 8) →
      List.Vector (BitVec 8) 64 → List.Vector (BitVec 8) 64)
    (P : Party) (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    ∀ e ∈ (pqKeygenModel W xeddsaSign P n t).1.kyberLastResort, e.2.2 = [] := by
  unfold pqKeygenModel
  intro e he
  simp only [List.mem_singleton] at he
  rw [he]

/-- Bootstrap a party state from a `keygen` call under `CliPqxdhElfCorrect`. -/
theorem bootstrapKeygen {elf : ElfImage} (hCorr : CliPqxdhElfCorrect elf)
    (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n))
    {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqKeygenInputs P n t) = some (.exited 0 [] fs)) :
    let res := pqKeygenModel realPEParams CryptoGames.XEdDSA.realXeddsaSignVec P n t
    PqxdhPartyInSpecDomain realPEParams res.1 ∧
    fs = filesOf (encodeKeygenOut realPEParams res.1 res.2 t.toList) ∧
    DirReadEquiv
      (filesOf (encodeDir realPEParams res.1 ++ [(coinsFile, t.toList)])) fs := by
  dsimp only
  set res := pqKeygenModel realPEParams CryptoGames.XEdDSA.realXeddsaSignVec P n t
  have hdom := pqKeygenModel_inSpecDomain realPEParams
    CryptoGames.XEdDSA.realXeddsaSignVec P n hn t
  have ho := outcomeOrExcusedAbort_of_some
    ((hCorr dummyUnreached).2.2.1 P n hn t) hrun
  unfold pqKeygenExpectedOutcome at ho
  dsimp only at ho
  have hfs : fs = filesOf (encodeKeygenOut realPEParams res.1 res.2 t.toList) := by
    cases ho; rfl
  refine ⟨hdom, hfs, ?_⟩
  rw [hfs]
  exact dirReadEquiv_encodeDir_encodeKeygenOut realPEParams res.1 res.2 t.toList
    (pqKeygenModel_kyberLastResort_seen_nil realPEParams
      CryptoGames.XEdDSA.realXeddsaSignVec P n t)

/-- Updating `peerId` preserves `PqxdhPartyInSpecDomain`. -/
theorem inSpecDomain_withPeerId (W : PEParams) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain W st) (k : Option IdentityKey) :
    PqxdhPartyInSpecDomain W { st with peerId := k } := by
  rcases hdom with ⟨hsess, hdir, h1, h2, h3, h4⟩
  refine ⟨hsess, ?_, h1, h2, h3, h4⟩
  intro f hf
  unfold encodeDir at hf
  dsimp only at hf
  simp only [List.mem_append] at hf
  rcases hf with (((((h_hdr | h_peer) | h_sess) | h_sig) | h_ot) | h_kot) | h_klr
  · apply hdir f; unfold encodeDir; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h_hdr)))))
  · cases k with
    | none => simp at h_peer
    | some ik =>
      simp only [List.mem_singleton] at h_peer
      subst h_peer
      have hlen : ik.serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      refine ⟨by rw [hlen]; decide, fun _ => by rw [hlen]; decide⟩
  · apply hdir f; unfold encodeDir; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h_sess))))
  · apply hdir f; unfold encodeDir; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr h_sig)))
  · apply hdir f; unfold encodeDir; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr h_ot))
  · apply hdir f; unfold encodeDir; simp only [List.mem_append]; exact Or.inl (Or.inr h_kot)
  · apply hdir f; unfold encodeDir; simp only [List.mem_append]; exact Or.inr h_klr

/-- Step an accepted `init` call across `CliSpecDirReadEquiv`, returning the
model post-state `st'`, `PqxdhPartyInSpecDomain`, and `DirReadEquiv`. -/
theorem stepInit_accept {elf : ElfImage} (hCorr : CliPqxdhElfCorrect elf)
    (X : UnreachedPqxdhPrimitives) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (hsess : st.session = none)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
    {i₂ : Inputs}
    (hvalid : InputsFsValid i₂)
    (hargv : (pqInitInputs realPEParams st b t).argv = i₂.argv)
    (hstdin : (pqInitInputs realPEParams st b t).stdin = i₂.stdin)
    (hfs : FsReadEquiv (initFsState (cliProcessInputs (pqInitInputs realPEParams st b t)))
      (initFsState (cliProcessInputs i₂)))
    {out₂ : Bytes} {fs₂ : String → Option Bytes}
    (hrun : cliRun elf i₂ = some (.exited 0 out₂ fs₂))
    (hlr : lastResortUses st < 2 ^ 25)
    (hrec : ∀ x g, initiateState X realPEParams st.party st.me b t = some (x, g) →
      (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes) :
    ∃ st' : PqParty,
      pqInitModel X realPEParams st b t = some (some (st', out₂)) ∧
      PqxdhPartyInSpecDomain realPEParams st' ∧
      DirReadEquiv
        (filesOf ((pqInitInputs realPEParams st b t).files ++
          encodeDir realPEParams st')) fs₂ := by
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr X).2.2.2 st hdom).1 b t i₂ hsess hvalid hargv hstdin hfs) hrun
  cases hmod : pqInitModel X realPEParams st b t with
  | none =>
    simp [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe,
      hmod, OutcomeDirReadEquiv] at ho
  | some opt =>
    cases opt with
    | none =>
      simp [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe,
        hmod, OutcomeDirReadEquiv] at ho
    | some p =>
      rcases p with ⟨st', out₁⟩
      simp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe,
        Option.map_some, hmod, OutcomeDirReadEquiv] at ho
      rcases ho with ⟨_, hout, hd, _⟩
      subst hout
      have hstep : PqStep X realPEParams st st' := PqStep.init b t st' out₁ hsess hmod
      have hst'_eq : ∃ x g, initiateState X realPEParams st.party st.me b t = some (x, g) ∧
          st' = { st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) } := by
        unfold pqInitModel at hmod
        split at hmod
        · cases hmod
        · cases hi : initiateState X realPEParams st.party st.me b t with
          | none => simp [hi] at hmod
          | some xg =>
            rcases xg with ⟨x, g⟩
            simp only [hi, Option.some.injEq, Prod.mk.injEq] at hmod
            exact ⟨x, g, rfl, hmod.1.symm⟩
      rcases hst'_eq with ⟨x, g, hi, hst'⟩
      refine ⟨st', rfl, ?_, hd⟩
      refine wfPq_step X realPEParams st st' hdom hstep ?_ ?_
      · rw [hst']; exact hlr
      · intro x' g' hs'
        rw [hst'] at hs'; cases hs'
        exact hrec x g hi

/-- Step an accepted `send` call across `CliSpecDirReadEquiv`. -/
theorem stepSend_accept {elf : ElfImage} (hCorr : CliPqxdhElfCorrect elf)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (m : Bytes) (r : List.Vector (BitVec 8) 64)
    (hlen : m.length ≤ maxPlaintextBytes)
    {i₂ : Inputs}
    (hvalid : InputsFsValid i₂)
    (hargv : (pqSendInputs realPEParams st m r).argv = i₂.argv)
    (hstdin : (pqSendInputs realPEParams st m r).stdin = i₂.stdin)
    (hfs : FsReadEquiv (initFsState (cliProcessInputs (pqSendInputs realPEParams st m r)))
      (initFsState (cliProcessInputs i₂)))
    {out₂ : Bytes} {fs₂ : String → Option Bytes}
    (hrun : cliRun elf i₂ = some (.exited 0 out₂ fs₂))
    (hlr : lastResortUses st < 2 ^ 25)
    (hrec : ∀ st', pqSendModel realPEParams st m r.toList = some (some (st', out₂)) →
      ∀ x g, st'.session = some (x, g) →
        (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes) :
    ∃ st' : PqParty,
      pqSendModel realPEParams st m r.toList = some (some (st', out₂)) ∧
      PqxdhPartyInSpecDomain realPEParams st' ∧
      DirReadEquiv
        (filesOf ((pqSendInputs realPEParams st m r).files ++
          encodeDir realPEParams st')) fs₂ := by
  have hlt : m.length < 2 ^ 32 := by unfold maxPlaintextBytes at hlen; omega
  have hns : ¬ (m.length > stdinCapBytes) := by
    unfold maxPlaintextBytes stdinCapBytes at *; omega
  have hnm : ¬ (m.length > maxPlaintextBytes) := Nat.not_lt.mpr hlen
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr dummyUnreached).2.2.2 st hdom).2.1 m r i₂ hlt hvalid hargv hstdin hfs) hrun
  simp only [hns, hnm, ↓reduceIte] at ho
  cases hmod : pqSendModel realPEParams st m r.toList with
  | none =>
    simp [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe,
      hmod, OutcomeDirReadEquiv] at ho
  | some opt =>
    cases opt with
    | none =>
      simp [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe,
        hmod, OutcomeDirReadEquiv] at ho
    | some p =>
      rcases p with ⟨st', out₁⟩
      simp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe,
        Option.map_some, hmod, OutcomeDirReadEquiv] at ho
      rcases ho with ⟨_, hout, hd, _⟩
      subst hout
      have hstep : PqStep dummyUnreached realPEParams st st' :=
        PqStep.send m r st' out₁ hlt hmod
      have hklr : st'.kyberLastResort = st.kyberLastResort := by
        unfold pqSendModel at hmod
        cases hss : st.session with
        | none => simp [hss] at hmod
        | some xg =>
          rcases xg with ⟨x, g⟩
          simp only [hss] at hmod
          split at hmod
          · split at hmod
            · cases hmod
            · split at hmod
              · cases hmod
              · simp only [Option.some.injEq, Prod.mk.injEq] at hmod
                rw [← hmod.1]
          · cases hmod
          · cases hmod
      refine ⟨st', rfl, ?_, hd⟩
      refine wfPq_step dummyUnreached realPEParams st st' hdom hstep ?_ (hrec st' hmod)
      unfold lastResortUses at hlr ⊢
      rw [hklr]; exact hlr

/-! ## 4. Reusable Clean-Spec Contradiction Lemmas -/

private theorem isCanonicalRef_false_of_highbit
    (P : SignalPqxdh.Primitives) (pk : List UInt8)
    (h : (pk.getD 31 0 &&& 0x80) ≠ 0) :
    SignalPqxdh.isCanonicalRef P pk = false := by
  unfold SignalPqxdh.isCanonicalRef
  have hbeq : ((pk.getD 31 0 &&& 0x80) == 0) = false := beq_false_of_ne h
  rw [hbeq]
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem acceptKeys_none_of_isCanonical_false
    (P : SignalPqxdh.Primitives) (inp : SignalPqxdh.AcceptKeysInput)
    (hcf : P.isCanonical inp.hdr.ekAPk = false) :
    SignalPqxdh.Model.acceptKeys P inp = none := by
  unfold SignalPqxdh.Model.acceptKeys
  cases h1 : inp.trustedPeer
  · rfl
  · cases h2 : inp.replayOk
    · rfl
    · cases h3 : (inp.hdr.ikAPk.length == 32)
      · rfl
      · cases h4 : (inp.hdr.ekAPk.length == 32)
        · rfl
        · simp only [guard, pure, Option.bind_eq_bind,
            Option.bind_some, hcf, Bool.false_eq_true, ↓reduceIte,
            Alternative.failure, Option.bind_none]

/-- Any pre-key message whose `baseKey` has bit 7 of byte 31 set (`& 0x80 ≠ 0`)
is unconditionally rejected (`some none`) by clean `pqRecvPrekeyModel` when
`st.session = none` — independent of `X`, `W`, `montToEd`, and `isTorsionFree`.
Catches both `Historical/SmallSubgroup` and `Natural/Bug03`. -/
theorem pqRecvPrekeyModel_none_of_highbit_baseKey
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (st : PqParty)
    (hsess : st.session = none) (m : PreKeyMessageFields) (rc : BitVec 256)
    (hbit : (m.baseKey.toList.getD 31 0#8 &&& 0x80#8) ≠ 0#8) :
    pqRecvPrekeyModel X W st m rc = some none := by
  unfold pqRecvPrekeyModel
  cases SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => rfl
  | ok inner =>
    dsimp only
    split
    · rfl
    · rw [hsess]
      cases preKeysNamedBy st m with
      | none => rfl
      | some k =>
        dsimp only
        have hget : ((CryptoVerification.E2E.vecU8 m.baseKey).getD 31 0 &&& 0x80) ≠ 0 := by
          unfold CryptoVerification.E2E.vecU8 CryptoVerification.E2E.toU8
          have hlen : 31 < m.baseKey.toList.length := by simp
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at hbit
          simp only [Option.getD_some, List.getElem_map] at hbit ⊢
          intro heq
          apply hbit
          have hbv := congrArg UInt8.toBitVec heq
          simpa using hbv
        have hcan : (modelPrims X W).isCanonical
            (CryptoVerification.E2E.acceptInput W st.me k m).hdr.ekAPk = false := by
          let B := CryptoVerification.E2E.blockLevelPrims X W
          let B1 : SignalPqxdh.Primitives := { B with sha512 := SignalPqxdh.sha512Ref B }
          exact isCanonicalRef_false_of_highbit B1 (CryptoVerification.E2E.vecU8 m.baseKey) hget
        have hacc : SignalPqxdh.Model.acceptKeys (modelPrims X W)
            (CryptoVerification.E2E.acceptInput W st.me k m) = none :=
          acceptKeys_none_of_isCanonical_false (modelPrims X W)
            (CryptoVerification.E2E.acceptInput W st.me k m) hcan
        have hrec : recvPrekeyState X W st.party st.me k m rc = some none := by
          unfold recvPrekeyState
          cases SignalMessage.tryFrom protoSignalCodec m.inner with
          | error _ => rfl
          | ok _ =>
            dsimp only
            split
            · rfl
            · rw [hacc]
        rw [hrec]

/-- When `st.session = none` and `m.opkId = some j`, any accepted clean
`pqRecvPrekeyModel` empties one-time pre-key `j` in `st'.oneTime` (`some none`).
Catches `Natural/Bug33`. -/
theorem pqRecvPrekeyModel_removes_opk
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (st st' : PqParty)
    (hsess : st.session = none) (m : PreKeyMessageFields) (rc : BitVec 256)
    (j : BitVec 32) (hopk : m.opkId = some j) (pt : Bytes)
    (hmod : pqRecvPrekeyModel X W st m rc = some (some (st', pt))) :
    List.lookup j st'.oneTime = some none := by
  unfold pqRecvPrekeyModel at hmod
  cases htf : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => simp [htf] at hmod
  | ok inner =>
    simp only [htf] at hmod
    split at hmod
    · cases hmod
    · rw [hsess] at hmod
      cases hpk : preKeysNamedBy st m with
      | none => simp [hpk] at hmod
      | some k =>
        simp only [hpk] at hmod
        cases hrec : recvPrekeyState X W st.party st.me k m rc with
        | none => simp [hrec] at hmod
        | some opt =>
          cases opt with
          | none => simp [hrec] at hmod
          | some xgp =>
            rcases xgp with ⟨x, g, pt'⟩
            simp only [hrec] at hmod
            cases hmk : markKyberUsed st m with
            | none => simp [hmk] at hmod
            | some st1 =>
              simp only [hmk, Option.some.injEq, Prod.mk.injEq] at hmod
              have hst1_ot : st1.oneTime = st.oneTime := by
                unfold markKyberUsed at hmk
                split at hmk
                · cases hmk; rfl
                · split at hmk
                  · cases hmk
                  · split at hmk
                    · cases hmk
                    · cases hmk; rfl
              have hmem_j : ∃ sk, List.lookup j st.oneTime = some (some sk) := by
                unfold preKeysNamedBy at hpk
                cases h1 : List.lookup m.spkId st.signed with
                | none => simp [h1] at hpk
                | some s =>
                  simp only [h1] at hpk
                  split at hpk
                  · cases hpk
                  · rw [hopk] at hpk
                    cases h2 : List.lookup j st.oneTime with
                    | none => simp [h2] at hpk
                    | some osk =>
                      cases osk with
                      | none => simp [h2] at hpk
                      | some sk => exact ⟨sk, rfl⟩
              rcases hmem_j with ⟨sk, hlk⟩
              rw [← hmod.1]
              unfold removeOpk
              rw [hopk]
              dsimp only
              rw [hst1_ot]
              generalize st.oneTime = ot at hlk ⊢
              induction ot with
              | nil => cases hlk
              | cons hd tl ih =>
                rcases hd with ⟨i, v⟩
                simp only [List.map_cons]
                by_cases hij : j = i
                · subst hij
                  simp
                · have hne2 : i ≠ j := Ne.symm hij
                  have hbeq : (j == i) = false := beq_false_of_ne hij
                  simp only [hne2, ↓reduceIte, List.lookup_cons, hbeq] at hlk ⊢
                  exact ih hlk

private theorem mut_exec_bind {σ α β : Type}
    (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (m >>= f) s =
      match CryptoGames.LibsignalSession.Mut.exec m s with
      | (.error e, s') => (.error e, s')
      | (.ok a, s') => CryptoGames.LibsignalSession.Mut.exec (f a) s' := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  simp only [bind, ExceptT.bind, ExceptT.mk, StateT.bind, StateT.run, ExceptT.run]
  cases h : m s with
  | mk r s' =>
    cases r <;> rfl

private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (pure a : CryptoGames.LibsignalSession.Mut σ α) s =
      (.ok a, s) := rfl

private theorem mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (throw e : CryptoGames.LibsignalSession.Mut σ α) s =
      (.error e, s) := rfl

private theorem mut_exec_get {σ : Type} (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (get : CryptoGames.LibsignalSession.Mut σ σ) s =
      (.ok s, s) := rfl

private theorem mut_exec_set {σ : Type} (s' s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (set s' : CryptoGames.LibsignalSession.Mut σ Unit) s =
      (.ok (), s') := rfl

private theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.liftE r) s = (r, s) := by
  cases r <;> rfl

private theorem mut_exec_zoom {σ τ α : Type} (proj : σ → τ) (inj : σ → τ → σ)
    (m : CryptoGames.LibsignalSession.Mut τ α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.zoom proj inj m) s =
      let (r, t) := CryptoGames.LibsignalSession.Mut.exec m (proj s)
      (r, inj s t) := by
  unfold CryptoGames.LibsignalSession.zoom
  rw [mut_exec_bind, mut_exec_get]
  dsimp only
  rw [mut_exec_bind, mut_exec_set]
  dsimp only
  rw [mut_exec_liftE]

private theorem mut_exec_fromSessionState {PQ : Type} [Inhabited PQ]
    (s : SessionState PQ) :
    CryptoGames.LibsignalSession.Mut.exec
      CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState s =
      match s.senderChain with
      | none =>
        (.error (.invalidSessionStructure .missingSenderChain), s)
      | some sc =>
        let taken := { s with pqRatchetState := default }
        if 256 ≤ taken.version.toNat then
          (.error (.invalidSessionStructure .versionTooLarge), taken)
        else match taken.remoteIdentity with
        | none =>
          (.error (.invalidSessionStructure .missingRemoteIdentity), taken)
        | some remote =>
          (.ok ⟨sc.ratchetKey, sc.chainKey, taken.previousCounter, s.pqRatchetState,
            BitVec.ofNat 8 taken.version.toNat, taken.localIdentity, remote⟩, taken) := by
  unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState
  rw [mut_exec_bind, mut_exec_get]
  dsimp only
  cases hsc : s.senderChain with
  | none => exact mut_exec_throw _ s
  | some sc =>
    dsimp only
    rw [mut_exec_bind]
    have htake : CryptoGames.LibsignalSession.Mut.exec
        (SessionState.takePqRatchetState : CryptoGames.LibsignalSession.Mut (SessionState PQ) PQ) s =
        (.ok s.pqRatchetState, { s with pqRatchetState := default }) := rfl
    rw [htake]
    dsimp only
    rw [mut_exec_bind, mut_exec_get]
    dsimp only
    set taken : SessionState PQ := { s with pqRatchetState := default }
    have htaken_eq : taken =
        { s with senderChain := some sc, pqRatchetState := default } := by
      cases s; cases hsc; rfl
    by_cases hv : 256 ≤ taken.version.toNat
    · simp only [hv, ↓reduceIte, mut_exec_bind, mut_exec_throw, ← htaken_eq]
    · simp only [hv, ↓reduceIte, ← htaken_eq]
      cases hrem : taken.remoteIdentity with
      | none => exact mut_exec_throw _ taken
      | some remote => exact mut_exec_pure _ taken

private theorem mut_exec_otrEncrypt {PQ PQC : Type} (C : Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (pt : Bytes) (addrs : Option Bytes) (coins : PQC)
    (o : CryptoGames.LibsignalSession.OutgoingTripleRatchet PQ) :
    CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt C codec spqr pt addrs coins) o =
      if spqr.sendPanics o.pqrState coins then (.error .panic, o)
      else match spqr.send o.pqrState coins with
      | none => (.error .invalidState, o)
      | some (newPqr, pqrKey, pqrMsg) =>
        let mk := (o.senderChainKey.messageKeys C.F).generateKeys C.F pqrKey
        let ct := CryptoGames.LibsignalSession.aesCbcEncrypt C.E mk.cipherKey mk.iv pt
        let msg := SignalMessage.new C.F codec o.sessionVersion mk.macKey addrs
          o.senderRatchetKey.publicKey o.senderChainKey.index o.previousCounter ct
          o.localIdentityKey o.remoteIdentityKey pqrMsg
        match o.senderChainKey.nextChainKey C.F with
        | .error e => (.error e, o)
        | .ok next =>
          (.ok msg, { o with senderChainKey := next, pqrState := newPqr }) := by
  unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt
  rw [mut_exec_bind, mut_exec_get]
  dsimp only
  cases hp : spqr.sendPanics o.pqrState coins with
  | true =>
    simp only [↓reduceIte, mut_exec_bind, mut_exec_throw]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hs : spqr.send o.pqrState coins with
    | none => exact mut_exec_throw _ o
    | some sp =>
      rcases sp with ⟨newPqr, pqrKey, pqrMsg⟩
      dsimp only
      rw [mut_exec_bind, mut_exec_liftE]
      cases hn : o.senderChainKey.nextChainKey C.F with
      | error e => rfl
      | ok next =>
        dsimp only
        rw [mut_exec_bind, mut_exec_set]
        exact mut_exec_pure _ _

/-- Clean `pqSendModel` on a pending session emits `3 ‖ firstMessageBody` whose
decoded inner `SignalMessage` carries `addresses = sendAddrs g.party` and passes
`verifyMac`. Catches `WrongReceiverUks`, `WrongSenderUks`, and `Natural/Bug25`. -/
theorem pqSendModel_pending_inner_props (W : PEParams) (st st' : PqParty)
    {x : RecordExtras} {g : GhostState Bytes}
    (hsess : st.session = some (x, g))
    (hpending : g.session.pendingPreKey = true)
    (m r wire : Bytes)
    (hmod : pqSendModel W st m r = some (some (st', wire))) :
    ∃ (msg : SignalMessage) (s : SessionState Bytes) (k : IdentityKey)
      (sc : SenderChain) (pqrState' : Bytes) (pqrKey : CryptoGames.HKDF.Salt)
      (pqrMsg : Bytes) (nextCk : ChainKey),
      g.session.senderChain = some sc ∧
      g.session.remoteIdentity = some k ∧
      (pqxdhSpqrSession W).send g.session.pqRatchetState r =
        some (pqrState', pqrKey, pqrMsg) ∧
      sc.chainKey.nextChainKey W.C.F = .ok nextCk ∧
      msg.addresses = (pqxdhSessionParams W).sendAddrs g.party ∧
      wire = wirePrekey :: firstMessageBody x g.session msg ∧
      msg.verifyMac W.C.F g.session.localIdentity k
        ((sc.chainKey.messageKeys W.C.F).generateKeys W.C.F pqrKey).macKey = true ∧
      s.senderChain = some { sc with chainKey := nextCk } ∧
      st'.session = some (x, { g with session := s }) := by
  unfold pqSendModel at hmod
  rw [hsess] at hmod
  dsimp only at hmod
  cases henc : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).sendAddrs g.party) m r g.session with
  | mk res s =>
    rw [henc] at hmod
    cases res with
    | error e => cases e <;> simp at hmod
    | ok msg =>
      dsimp only at hmod
      cases hrem : g.session.remoteIdentity with
      | none => simp [hrem] at hmod
      | some k =>
        simp only [hrem] at hmod
        split at hmod
        · cases hmod
        · simp only [Option.some.injEq, Prod.mk.injEq] at hmod
          rcases hmod with ⟨hst', hwire⟩
          unfold SessionState.messageEncrypt at henc
          rw [mut_exec_fromSessionState] at henc
          cases hsc : g.session.senderChain with
          | none => simp [hsc] at henc
          | some sc =>
            simp only [hsc, hrem] at henc
            by_cases hv : 256 ≤ ({ g.session with
                remoteIdentity := some k, senderChain := some sc,
                pqRatchetState := default } :
                SessionState Bytes).version.toNat
            · simp [hv] at henc
            · simp only [hv, ↓reduceIte] at henc
              rw [mut_exec_otrEncrypt] at henc
              cases hpan : (pqxdhSpqrSession W).sendPanics g.session.pqRatchetState r with
              | true => simp [hpan] at henc
              | false =>
                simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc
                cases hspqr : (pqxdhSpqrSession W).send g.session.pqRatchetState r with
                | none => simp [hspqr] at henc
                | some sp =>
                  rcases sp with ⟨pqrState', pqrKey, pqrMsg⟩
                  simp only [hspqr] at henc
                  cases hnext : sc.chainKey.nextChainKey W.C.F with
                  | error e => simp [hnext] at henc
                  | ok nextCk =>
                    simp only [hnext, SessionState.encryptAddresses, hpending,
                      ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at henc
                    rcases henc with ⟨hmsg_eq, hs_eq⟩
                    subst hmsg_eq; subst hs_eq; subst hst'
                    refine ⟨_, _, k, sc, pqrState', pqrKey, pqrMsg, nextCk,
                      rfl, rfl, rfl, hnext, rfl, hwire.symm, ?_, ?_, rfl⟩
                    · exact signalMessage_new_verifyMac W.C.F protoSignalCodec _ _ _ _ _ _ _ _ _ _
                    · simp [CryptoGames.LibsignalSession.OutgoingTripleRatchet.applyToSessionState]

/-- Clean `messageEncrypt` advances the sender chain key via
`ChainKey.nextChainKey`. Catches `Natural/Bug18` and `Natural/Bug22`. -/
theorem messageEncrypt_advances_senderChainKey {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (addrs : Option Bytes) (pt : Bytes) (coins : PQC)
    (s s' : SessionState PQ) (msg : SignalMessage) (sc : SenderChain)
    (hsc : s.senderChain = some sc)
    (henc : SessionState.messageEncrypt C protoSignalCodec spqr addrs pt coins s =
      (.ok msg, s')) :
    ∃ nextCk : ChainKey,
      sc.chainKey.nextChainKey C.F = .ok nextCk ∧
      s'.senderChain = some { sc with chainKey := nextCk } := by
  unfold SessionState.messageEncrypt at henc
  rw [mut_exec_fromSessionState, hsc] at henc
  dsimp only at henc
  by_cases hv : 256 ≤ ({ s with
      senderChain := some sc, pqRatchetState := default } : SessionState PQ).version.toNat
  · simp [hv] at henc
  · simp only [hv, ↓reduceIte] at henc
    cases hrem : s.remoteIdentity with
    | none => simp [hrem] at henc
    | some k =>
      simp only [hrem] at henc
      rw [mut_exec_otrEncrypt] at henc
      cases hpan : spqr.sendPanics s.pqRatchetState coins with
      | true => simp [hpan] at henc
      | false =>
        simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc
        cases hspqr : spqr.send s.pqRatchetState coins with
        | none => simp [hspqr] at henc
        | some sp =>
          rcases sp with ⟨pqrState', pqrKey, pqrMsg⟩
          simp only [hspqr] at henc
          cases hnext : sc.chainKey.nextChainKey C.F with
          | error e => simp [hnext] at henc
          | ok nextCk =>
            simp only [hnext, Prod.mk.injEq, Except.ok.injEq] at henc
            refine ⟨nextCk, rfl, ?_⟩
            rw [← henc.2]
            simp [CryptoGames.LibsignalSession.OutgoingTripleRatchet.applyToSessionState]

/-- Unpack an accepted clean `pqInitModel` to expose `dk`, `rootCreateChain`
outputs (`rootKey` and `senderChain`), and `pendingPreKey = true`.
Catches `Natural/Bug02`, `Natural/Bug19`, and `Natural/Bug31`. -/
theorem pqInitModel_extract_keys (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (st st' : PqParty) (b : PreKeyBundleFields)
    (t : List.Vector (BitVec 8) initiateTapeLen) (out : Bytes)
    (hmod : pqInitModel X W st b t = some (some (st', out))) :
    ∃ (dk : SignalPqxdh.DRKey) (hdr : SignalPqxdh.HandshakeHdr)
      (rk1 : RootKey) (ck1 : ChainKey) (x : RecordExtras) (g : GhostState Bytes),
      SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W st.me b t) =
        some (dk, hdr) ∧
      rootCreateChain W.C (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
        ⟨b.spkPub⟩
        (CryptoGames.LibsignalSession.KeyPair.generate W.C
          (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32))).privateKey =
        .ok (rk1, ck1) ∧
      g.session.rootKey = rk1 ∧
      g.session.senderChain = some
        ⟨CryptoGames.LibsignalSession.KeyPair.generate W.C
          (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)), ck1⟩ ∧
      g.session.pendingPreKey = true ∧
      st' = { st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) } ∧
      out = [] := by
  unfold pqInitModel at hmod
  split at hmod
  · cases hmod
  · unfold initiateState at hmod
    cases hik : SignalPqxdh.Model.initiateKeys (modelPrims X W)
        (initiateInput W st.me b t) with
    | none => simp [hik] at hmod
    | some dkh =>
      rcases dkh with ⟨dk, hdr⟩
      simp only [hik] at hmod
      unfold CryptoGames.LibsignalSession.initializeInitiatorSession at hmod
      simp only [bind, Except.bind, pure, Except.pure] at hmod
      cases hrc : rootCreateChain W.C
          (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
          ⟨b.spkPub⟩
          (CryptoGames.LibsignalSession.KeyPair.generate W.C
            (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
      | error e => simp [hrc] at hmod
      | ok rkck =>
        rcases rkck with ⟨rk1, ck1⟩
        simp only [hrc, Option.some.injEq, Prod.mk.injEq] at hmod
        refine ⟨dk, hdr, rk1, ck1, _, _, rfl, hrc, rfl, rfl, rfl, hmod.1.symm, hmod.2.symm⟩

private theorem mut_exec_tryDecryptWithState_dup {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (expected : Option Bytes) (msg : SignalMessage) (ty : MessageType)
    (rc : BitVec 256) (s : SessionState PQ) (c : ReceiverChain) (ck : ChainKey)
    (hrcv : s.receiverChains = [c])
    (hrk : c.senderRatchetKey = msg.senderRatchetKey)
    (hck : c.chainKey = some ck)
    (hmk : c.messageKeys = [])
    (hlt : msg.counter < ck.index) :
    ∃ e, (CryptoGames.LibsignalSession.Mut.exec
      (SessionState.tryDecryptWithState C spqr expected msg ty rc) s).1 = .error e ∧
      e ≠ .panic := by
  let rs : CryptoGames.LibsignalSession.RatchetState :=
    ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
      CryptoGames.LibsignalSession.maxForwardJumps⟩
  have htr_from : CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.TripleRatchet.fromSessionState :
        CryptoGames.LibsignalSession.Mut (SessionState PQ)
          (CryptoGames.LibsignalSession.TripleRatchet PQ)) s =
      match s.remoteIdentity with
      | none =>
        (.error (.invalidSessionStructure .missingRemoteIdentity),
          { s with receiverChains := [], pqRatchetState := default })
      | some rem =>
        (.ok ⟨rs, s.pqRatchetState, s.localIdentity, rem⟩,
          { s with receiverChains := [], pqRatchetState := default }) := by
    unfold CryptoGames.LibsignalSession.TripleRatchet.fromSessionState
    rw [mut_exec_bind]
    have h1 : CryptoGames.LibsignalSession.Mut.exec
        (SessionState.takeRatchetState :
          CryptoGames.LibsignalSession.Mut (SessionState PQ) _) s =
        (.ok rs, { s with receiverChains := [] }) := rfl
    rw [h1]; dsimp only
    rw [mut_exec_bind]
    have h2 : CryptoGames.LibsignalSession.Mut.exec
        (SessionState.takePqRatchetState :
          CryptoGames.LibsignalSession.Mut (SessionState PQ) PQ)
        { s with receiverChains := [] } =
        (.ok s.pqRatchetState, { s with receiverChains := [], pqRatchetState := default }) := rfl
    rw [h2]; dsimp only
    rw [mut_exec_bind, mut_exec_get]
    dsimp only
    cases s.remoteIdentity with
    | none => exact mut_exec_throw _ _
    | some rem => exact mut_exec_pure _ _
  unfold SessionState.tryDecryptWithState
  rw [mut_exec_bind, htr_from]
  cases hrem : s.remoteIdentity with
  | none =>
    exact ⟨.invalidSessionStructure .missingRemoteIdentity, rfl, fun h => by cases h⟩
  | some rem =>
    dsimp only
    have hfind : CryptoGames.LibsignalSession.RatchetState.findReceiverChainKey
        rs msg.senderRatchetKey = .ok (some ck) := by
      unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainKey
        CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex
      simp [rs, hrcv, hrk, hck]
    have hens : CryptoGames.LibsignalSession.Mut.exec
        (CryptoGames.LibsignalSession.RatchetState.ensureReceiverChain C msg.senderRatchetKey rc)
        rs = (.ok ck, rs) := by
      unfold CryptoGames.LibsignalSession.RatchetState.ensureReceiverChain
      rw [mut_exec_bind, mut_exec_get]
      dsimp only
      rw [mut_exec_bind, mut_exec_liftE, hfind]
      exact mut_exec_pure ck rs
    have htake : CryptoGames.LibsignalSession.Mut.exec
        (CryptoGames.LibsignalSession.RatchetState.takeSkippedKey msg.senderRatchetKey msg.counter)
        rs = (.ok none, rs) := by
      unfold CryptoGames.LibsignalSession.RatchetState.takeSkippedKey
      rw [mut_exec_bind, mut_exec_get]
      dsimp only
      have hidx : rs.findReceiverChainIndex msg.senderRatchetKey = some 0 := by
        unfold CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex
        simp [rs, hrcv, hrk]
      rw [hidx]; dsimp only
      have hget : rs.receiverChains[0]? = some c := by simp [rs, hrcv]
      rw [hget]; dsimp only
      have hpos : c.messageKeys.findIdx? (fun mk => mk.counter == msg.counter) = none := by
        simp [hmk]
      rw [hpos]; exact mut_exec_pure none rs
    have hcons : CryptoGames.LibsignalSession.Mut.exec
        (CryptoGames.LibsignalSession.RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck
          msg.counter ty) rs = (.error (.duplicatedMessage ck.index msg.counter), rs) := by
      unfold CryptoGames.LibsignalSession.RatchetState.consumeMessageKey
      simp only [hlt, ↓reduceIte, mut_exec_bind, htake, mut_exec_throw]
    have hdec : (CryptoGames.LibsignalSession.Mut.exec
        (CryptoGames.LibsignalSession.TripleRatchet.decrypt C spqr expected msg ty rc)
        ⟨rs, s.pqRatchetState, s.localIdentity, rem⟩).1 =
        .error (.duplicatedMessage ck.index msg.counter) := by
      unfold CryptoGames.LibsignalSession.TripleRatchet.decrypt
        CryptoGames.LibsignalSession.TripleRatchet.onRatchet
      rw [mut_exec_bind, mut_exec_zoom, hens]
      dsimp only
      rw [mut_exec_bind, mut_exec_zoom, hcons]
    rw [mut_exec_bind, mut_exec_liftE, hdec]
    exact ⟨.duplicatedMessage ck.index msg.counter, rfl, fun h => by cases h⟩

/-- On a receiver chain with `chainKey = some ck`, `msg.counter < ck.index`, and
`messageKeys = []`, `tryDecryptFromRecord` rejects with `duplicatedMessage`.
Combined with `takeSkippedKey` erasing a single skipped key, catches `Natural/Bug20`. -/
theorem tryDecryptFromRecord_empty_skipped_rejects {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (expected : Option Bytes) (msg : SignalMessage) (ty : MessageType)
    (rc : BitVec 256) (s : SessionState PQ) (c : ReceiverChain) (ck : ChainKey)
    (hrcv : s.receiverChains = [c])
    (hrk : c.senderRatchetKey = msg.senderRatchetKey)
    (hck : c.chainKey = some ck)
    (hmk : c.messageKeys = [])
    (hlt : msg.counter < ck.index) :
    ∃ e, (SessionState.tryDecryptFromRecord C spqr expected msg ty rc s).1 = .error e ∧
      e ≠ .panic := by
  unfold SessionState.tryDecryptFromRecord
  split
  · exact ⟨_, rfl, by intro h; cases h⟩
  · obtain ⟨e, he, hnp⟩ :=
      mut_exec_tryDecryptWithState_dup C spqr expected msg ty rc s c ck hrcv hrk hck hmk hlt
    have hpair : ∃ s1, CryptoGames.LibsignalSession.Mut.exec
        (SessionState.tryDecryptWithState C spqr expected msg ty rc) s = (.error e, s1) := by
      rcases hrun : CryptoGames.LibsignalSession.Mut.exec
          (SessionState.tryDecryptWithState C spqr expected msg ty rc) s with ⟨res, s1⟩
      rw [hrun] at he
      dsimp only at he
      exact ⟨s1, by rw [he]⟩
    rcases hpair with ⟨s1, hrun⟩
    rw [hrun]
    refine ⟨SessionState.recordError ty e, rfl, ?_⟩
    cases e <;> first | exact absurd rfl hnp | (intro h; cases h)

end BugInjection.Proofs.Computational.Tier1a.RefinementBridge
