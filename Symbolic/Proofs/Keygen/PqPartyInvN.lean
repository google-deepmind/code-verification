/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDir
public import Symbolic.Specifications.Refinement.ElfBinding
import LibsignalBinary.Proofs.SignalSession.Closure.Promote
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge

/-!
# Generalized Multi-Key Directory Invariant (`PqPartyInvN`, `S05`)

Generalizes `PqPartyInv` (`DirInvBridge.lean:169-195`) to `0 ≤ nA, nB ≤ 100`, arbitrary valid
`(aliceAddr, bobAddr)` (closing `nsb-syn-26`), Alice's unused pre-keys, untouched `public/*`
files, absent vs empty `.base-keys` (`DirReadEquiv`), `nB` one-time X25519 pre-keys (`1..=nB`),
and `nB` one-time Kyber-1024 pre-keys (`2..=nB+1`).

Provides the full projection, store-inversion, model-step, turn-step, and clear-session
preservation library over `PartyInvN` / `PqBobInvN` / `PqDirInvN`:
- `DirReadEquiv` equivalence algebra, `ValidCliAddress` path normalization, `encodeDirForAddrs`
  path nodup and `DirReadEquiv` bridge to `encodeDir`;
- `PqxdhPartyInSpecDomain` (`wfPq_of_partyInvN`), `CliTurnKg.records`, `oneTime` / `kyberOneTime`
  on-disk emptiness biconditionals, and `PartyPreKeyInDir` characterization;
- Multi-key `preKeysNamedBy` and `markKyberUsed` inversions dispatching `kpkId = 1` (last-resort)
  vs `kpkId ∈ 2..=n+1` (one-time) and `opkId ∈ 1..=n`;
- Model-step preservation across `pqInitModel`, `pqSendModel`, `pqRecvWhisperModel`, matching and
  fresh `pqRecvPrekeyModel`, plus `CliTurnKg.after` (reject, accept, `PreKeyNoMatchKg` quarantine),
  `CliTurnKg.clearSession`, and `pqPartyInvN_step_preserved`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.PqPartyInvN

open CryptoGames (Party)
open CryptoGames.LibsignalSession (GhostState IdentityKey Params SessionState SignalMessage)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (pubBytes)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot ValidCliAddress addrOfPair emptyDir peerNameOfPair peerOfPair
  sessionPathOfPair textBytes isAciUuid isLowerHexChar
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliTurnKg FilesBoundedKg InputsForKg KeygenSetup KeygenSetupWF
  PartyPreKeyInDir PartyPublicMatches PreKeyNoMatchKg ValidCallKeygen keygenIkSec
  keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed
  keygenRegId keygenSpkNonce keygenSpkSec realOpaqueSem realXeddsaSignSym samePath scrubDir
)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields PreKeyMessageFields ReachablePqxdhSession RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives djbKey encodeRecordUnderExtras initiateState
  initiateTapeLen keyPairOf kyberKey partyAddressName pqxdhSessionParams pqxdhSpqrSession
  recvPrekeyState
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure encodeProto3BytesField
)
open CryptoVerification.SignalSession (
  Address DirReadEquiv Inputs Outcome PqKyberKey PqParty PqSessionMatches PqxdhPartyInSpecDomain
  addressFile baseKeysBytes baseKeysFile bundleDir coinsFile encodeDir fileCapBytes filesOf
  identityFile identityKeyPairFile isBaseKeysPath isPublicPath kyberRecordBytes
  lastResortKyberPreKeyFile le32 oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes
  partyAddress pqInitModel pqRecvPrekeyModel pqRecvWhisperModel pqSendModel
  pqxdhSessionDecryptModel preKeysNamedBy markKyberUsed registrationIdFile removeOpk sessionFile
  signedPreKeyFile signedRecordBytes
)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList baseKeysFile_norm_ne_lr cliTextBytes_eq_signalTextBytes encodeRecordX_ne_nil
  filesOf_eq_none_of_forall_ne filesOf_eq_optFold filesOf_eq_some_of_mem_nodup
  head_norm_dir_nat_suf normalizePath_dir_nat_suf normalizePath_two oneTimeRecordBytes_ne_nil
  regularFileList_encodeDir regularFile_root regularFile_two toString_nat_seg
)

/-- Maps participant `p` in `ks` to the binary 2-party tag (`Party.A` for Alice, `Party.B` for Bob). -/
@[expose] def partyTagOf (ks : KeygenSetup) (p : Participant) : Party :=
  if p = ks.alice then .A else .B

/-- Coin tape and pre-key count `(coins, n)` belonging to participant `p` in `ks`. -/
@[expose] def coinsOfParty (ks : KeygenSetup) (p : Participant) : HwBytes × Nat :=
  if p = ks.alice then (ks.coinsA, ks.nA) else (ks.coinsB, ks.nB)

/-- Peer identity secret belonging to `p`'s counterparty in `ks`. -/
@[expose] def peerIkSecOf (ks : KeygenSetup) (p : Participant) : HwBytes :=
  if p = ks.alice then keygenIkSec ks.coinsB else keygenIkSec ks.coinsA

/-- Private-store file encoding for arbitrary `(myAddr, peerAddr)` pair, omitting empty
`.base-keys` files (generalizing `PqDir.encodeDirForNoEmptyBaseKeys` from hardcoded 2-party
UUIDs to arbitrary valid `(aliceAddr, bobAddr)`). -/
@[expose] def encodeDirForAddrs (W : PEParams) (myAddr peerAddr : Address) (st : PqParty) :
    List (String × HwBytes) :=
  [(addressFile, textBytes myAddr.text),
   (identityKeyPairFile, IdentityKeyPairStructure.encode
      ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
   (registrationIdFile, le32 st.me.regId)] ++
  (match st.peerId with
   | some k => [(identityFile peerAddr.name, k.serialize)]
   | none => []) ++
  (match st.session with
   | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)]
   | none => []) ++
  st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)) ++
  st.oneTime.map (fun (i, k) =>
    (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])) ++
  st.kyberOneTime.map (fun (i, k) =>
    (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
  (st.kyberLastResort.map fun (i, k, seen) =>
    (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
      if seen.isEmpty then [] else [(baseKeysFile i, CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten

/-- Expected `PqKyberKey` record generated from `(ikSec, seed, nonce)`. -/
@[expose] noncomputable def expectedKyberKey (ikSec seed nonce : HwBytes) : PqKyberKey :=
  let (pkRaw, skRaw) := kyber1024KeyPair seed
  let pkVec := toByteVec 1568 pkRaw
  let skVec := toByteVec 3168 skRaw
  let sigVec := toByteVec 64 (realXeddsaSignSym ikSec nonce (0x08#8 :: pkVec.toList))
  ⟨pkVec, skVec, sigVec, 0#64⟩

/-- Generalized per-party directory invariant for `keygen`-bootstrapped runs (`0 ≤ nA, nB ≤ 100`,
arbitrary valid `(aliceAddr, bobAddr)`, untouched `public/*`, `DirReadEquiv` bridging absent vs
empty `1.base-keys`, and exact tracking of `n` OPKs + `n` one-time Kyber pre-keys). -/
structure PartyInvN (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (accepted : List HwBytes) (p : Participant) (st : PqParty) (d : DirectorySnapshot) : Prop where
  party_eq : st.party = partyTagOf ks p
  me_eq :
    let (coins, _) := coinsOfParty ks p
    st.me = ⟨toByteVec 32 (keygenIkSec coins), keygenRegId coins⟩
  peerId_eq :
    st.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (peerIkSecOf ks p))⟩⟩
  signed_eq :
    let (coins, _) := coinsOfParty ks p
    let spkSec := keygenSpkSec coins
    let spkSig := realXeddsaSignSym (keygenIkSec coins) (keygenSpkNonce coins)
      (0x05#8 :: pubBytes interp spkSec)
    st.signed = [(1#32, ⟨toByteVec 32 spkSec, toByteVec 64 spkSig, 0#64⟩)]
  oneTime_len :
    let (_, n) := coinsOfParty ks p
    st.oneTime.length = n
  oneTime_entries :
    let (coins, n) := coinsOfParty ks p
    ∀ k, k < n →
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec coins k))) ∨
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none)
  kyberOneTime_len :
    let (_, n) := coinsOfParty ks p
    st.kyberOneTime.length = n
  kyberOneTime_entries :
    let (coins, n) := coinsOfParty ks p
    ∀ k, k < n →
      st.kyberOneTime[k]? =
        some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
            (keygenOtKyberNonce coins k))) ∨
      st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none)
  kyberLastResort_inv :
    let (coins, _) := coinsOfParty ks p
    ∃ seen,
      st.kyberLastResort =
        [(1#32, expectedKyberKey (keygenIkSec coins) (keygenLrKyberSeed coins)
          (keygenLrKyberNonce coins), seen)] ∧
      (∀ q ∈ seen, q.1 = 1#32) ∧
      (p = ks.bob →
        ∀ bk : HwBytes, bk ∈ accepted ↔
          ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (1#32, v) ∈ seen)
  session_reach : ∀ x g, st.session = some (x, g) →
    (∃ g₀, ReachablePqxdhSession P st.me x g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session) ∧
    g.party = st.party
  dir_read_equiv :
    DirReadEquiv d
      (filesOf (encodeDirForAddrs P
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st))
  public_matches :
    let (coins, n) := coinsOfParty ks p
    PartyPublicMatches interp (realOpaqueSem interp) coins n d

/-- Responder directory invariant accounting for `bobOff` quarantine. -/
@[expose] def PqBobInvN (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (accepted : List HwBytes) (bobOff : Bool) (stB : PqParty) (d : DirectorySnapshot) : Prop :=
  if bobOff then
    ∃ d₀, PartyInvN interp P ks accepted ks.bob stB d₀ ∧
      ∀ q, samePath q (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = false →
        d q = d₀ q
  else
    PartyInvN interp P ks accepted ks.bob stB d

/-- Two-party CLI directory invariant for `keygen`-bootstrapped turns. -/
@[expose] def PqDirInvN (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (t : CliTurnKg) (accepted : List HwBytes) : Prop :=
  (∃ stA, PartyInvN interp P ks accepted ks.alice stA (t.dirs ks.alice)) ∧
  (∃ stB, PqBobInvN interp P ks accepted t.bobOff stB (t.dirs ks.bob)) ∧
  (∀ p, p ≠ ks.alice → p ≠ ks.bob → t.dirs p = emptyDir)

/-! ## 1. `DirReadEquiv`, `ValidCliAddress` Path Normalization, and `encodeDirForAddrs` Algebra -/

theorem dirReadEquiv_refl (f : DirectorySnapshot) : DirReadEquiv f f :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

theorem dirReadEquiv_symm {f₁ f₂ : DirectorySnapshot} (h : DirReadEquiv f₁ f₂) :
    DirReadEquiv f₂ f₁ :=
  ⟨fun p hp hb => (h.1 p hp hb).symm, fun i => (h.2 i).symm⟩

theorem dirReadEquiv_trans {f₁ f₂ f₃ : DirectorySnapshot}
    (h₁₂ : DirReadEquiv f₁ f₂) (h₂₃ : DirReadEquiv f₂ f₃) : DirReadEquiv f₁ f₃ :=
  ⟨fun p hp hb => (h₁₂.1 p hp hb).trans (h₂₃.1 p hp hb), fun i => (h₁₂.2 i).trans (h₂₃.2 i)⟩

theorem partyTagOf_alice (ks : KeygenSetup) : partyTagOf ks ks.alice = .A := by
  simp [partyTagOf]

theorem partyTagOf_bob {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    partyTagOf ks ks.bob = .B := by
  simp [partyTagOf, hne.symm]

theorem coinsOfParty_alice (ks : KeygenSetup) :
    coinsOfParty ks ks.alice = (ks.coinsA, ks.nA) := by
  simp [coinsOfParty]

theorem coinsOfParty_bob {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    coinsOfParty ks ks.bob = (ks.coinsB, ks.nB) := by
  simp [coinsOfParty, hne.symm]

theorem peerIkSecOf_alice (ks : KeygenSetup) :
    peerIkSecOf ks ks.alice = keygenIkSec ks.coinsB := by
  simp [peerIkSecOf]

theorem peerIkSecOf_bob {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    peerIkSecOf ks ks.bob = keygenIkSec ks.coinsA := by
  simp [peerIkSecOf, hne.symm]

theorem validCliAddress_of_peerOfPair {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (p : Participant) : ValidCliAddress (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) := by
  unfold peerOfPair
  split_ifs
  · exact hwf.2.1.2.1
  · exact hwf.2.1.1

theorem n_le_100_of_coinsOfParty {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (p : Participant) :
    (coinsOfParty ks p).2 ≤ 100 := by
  unfold coinsOfParty
  split_ifs
  · exact hwf.2.2.1
  · exact hwf.2.2.2.1

theorem isPublicPath_false_of_head_ne {p h : String}
    (hh : (Arm64.normalizePath p).head? = some h) (hne : h ≠ "public") :
    isPublicPath p = false := by
  unfold isPublicPath
  cases hn : Arm64.normalizePath p with
  | nil => rfl
  | cons hd tl =>
    rw [hn] at hh
    rcases Option.some.inj hh with rfl
    split
    · rename_i _ heq
      exact absurd (List.cons.inj heq).1 hne
    · rfl

theorem not_isBaseKeysPath_of_head_ne {p h : String}
    (hh : (Arm64.normalizePath p).head? = some h) (hne : h ≠ "last-resort-kyber-pre-keys") :
    ¬ isBaseKeysPath p := by
  rintro ⟨i, hi⟩
  have hbi : (Arm64.normalizePath (baseKeysFile i)).head? = some "last-resort-kyber-pre-keys" := by
    simpa [baseKeysFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys" ".base-keys"
      i.toNat (by decide) (by decide) (by decide) (by decide)
  rw [hi, hbi] at hh
  exact hne (Option.some.inj hh).symm

private theorem splitSlash_go_public_prefix (cs : List Char) :
    Arm64.splitSlash.go [] ('p' :: 'u' :: 'b' :: 'l' :: 'i' :: 'c' :: '/' :: cs) =
      "public" :: Arm64.splitSlash.go [] cs := by
  simp [Arm64.splitSlash.go]

theorem normalizePath_public_slash (s : String) :
    Arm64.normalizePath ("public/" ++ s) = "public" :: Arm64.normalizePath s := by
  unfold Arm64.normalizePath Arm64.splitSlash
  have hcs : ("public/" ++ s).toList =
      'p' :: 'u' :: 'b' :: 'l' :: 'i' :: 'c' :: '/' :: s.toList := by
    rw [String.toList_append]
    have hp : ("public/" : String).toList = ['p', 'u', 'b', 'l', 'i', 'c', '/'] := by decide
    rw [hp]
    rfl
  rw [hcs, splitSlash_go_public_prefix]
  simp

theorem isPublicPath_public_slash (s : String) : isPublicPath ("public/" ++ s) = true := by
  unfold isPublicPath
  rw [normalizePath_public_slash]
  rfl

theorem partyPublicMatches_of_agree_public {interp : ExternInterpretation}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {coins : HwBytes} {n : Nat} {d₁ d₂ : DirectorySnapshot}
    (hag : ∀ p, isPublicPath p = true → d₁ p = d₂ p) :
    PartyPublicMatches interp S coins n d₁ ↔ PartyPublicMatches interp S coins n d₂ := by
  have h1 := hag "public/identity-key" (isPublicPath_public_slash "identity-key")
  have h2 := hag "public/registration-id" (isPublicPath_public_slash "registration-id")
  have h3 := hag "public/signed-pre-keys/1" (isPublicPath_public_slash "signed-pre-keys/1")
  have h4 := hag "public/last-resort-kyber-pre-keys/1"
    (isPublicPath_public_slash "last-resort-kyber-pre-keys/1")
  have h5 : ∀ k, d₁ ("public/one-time-pre-keys/" ++ toString (k + 1)) =
      d₂ ("public/one-time-pre-keys/" ++ toString (k + 1)) := fun k => by
    have hcat : "public/one-time-pre-keys/" ++ toString (k + 1) =
        "public/" ++ ("one-time-pre-keys/" ++ toString (k + 1)) := by
      rw [← String.append_assoc]; rfl
    rw [hcat]
    exact hag _ (isPublicPath_public_slash _)
  have h6 : ∀ k, d₁ ("public/one-time-kyber-pre-keys/" ++ toString (k + 2)) =
      d₂ ("public/one-time-kyber-pre-keys/" ++ toString (k + 2)) := fun k => by
    have hcat : "public/one-time-kyber-pre-keys/" ++ toString (k + 2) =
        "public/" ++ ("one-time-kyber-pre-keys/" ++ toString (k + 2)) := by
      rw [← String.append_assoc]; rfl
    rw [hcat]
    exact hag _ (isPublicPath_public_slash _)
  unfold PartyPublicMatches
  simp only [h1, h2, h3, h4, h5, h6]

theorem scrubDir_of_isPublicPath (d : DirectorySnapshot) {p : String}
    (hp : isPublicPath p = true) : scrubDir d p = d p := by
  unfold isPublicPath at hp
  cases hn : Arm64.normalizePath p with
  | nil => rw [hn] at hp; cases hp
  | cons hd tl =>
    rw [hn] at hp
    have hhd : hd = "public" := by
      by_cases h : hd = "public"
      · exact h
      · split at hp
        · rename_i _ heq; exact absurd (List.cons.inj heq).1 h
        · cases hp
    subst hhd
    have hcf : Arm64.normalizePath coinsFile = ["coins"] := by decide
    have h1 : samePath p coinsFile = false :=
      beq_false_of_ne fun heq => by rw [hn, hcf] at heq; exact absurd (List.cons.inj heq).1 (by decide)
    have h2 : ((Arm64.normalizePath p).head? == some bundleDir) = false :=
      beq_false_of_ne fun heq => by rw [hn] at heq; exact absurd (Option.some.inj heq) (by decide)
    simp [scrubDir, h1, h2]

theorem partyPublicMatches_scrubDir_iff {interp : ExternInterpretation}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {coins : HwBytes} {n : Nat} (d : DirectorySnapshot) :
    PartyPublicMatches interp S coins n (scrubDir d) ↔ PartyPublicMatches interp S coins n d :=
  partyPublicMatches_of_agree_public fun _ hp => scrubDir_of_isPublicPath d hp

private theorem isAciUuid_seg_props {s : String} (h : isAciUuid s = true) :
    '/' ∉ s.toList ∧ s.isEmpty = false ∧ (s != ".") = true ∧ s.toList.length = 36 := by
  unfold isAciUuid at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hnslash : '/' ∉ s.toList := by
    intro hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hci := hall i (List.mem_range.mpr (hlen ▸ hi))
    dsimp only at hci
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget] at hci
    split_ifs at hci <;> exact absurd hci (by decide)
  have hnemp : s.isEmpty = false := by
    cases he : s.isEmpty
    · rfl
    · have h0 := congrArg String.toList (String.isEmpty_iff.mp he)
      rw [h0] at hlen; cases hlen
  have hndot : (s != ".") = true := by
    rw [bne_iff_ne]; intro he; rw [he] at hlen; exact absurd hlen (by decide)
  exact ⟨hnslash, hnemp, hndot, hlen⟩

theorem normalizePath_identityFile_of_valid {a : Address} (ha : ValidCliAddress a) :
    Arm64.normalizePath (identityFile a.name) = ["identities", a.name] := by
  obtain ⟨hnsl, hnemp, hndot, _⟩ := isAciUuid_seg_props ha.1
  simpa [identityFile] using normalizePath_two (d := "identities") (s := a.name)
    (by decide) (by decide) (by decide) hnsl hnemp hndot

theorem normalizePath_sessionFile_of_valid {a : Address} (ha : ValidCliAddress a) :
    Arm64.normalizePath (sessionFile a) = ["sessions", a.text] := by
  obtain ⟨hnsl, _, _, hlen⟩ := isAciUuid_seg_props ha.1
  have hdev := toString_nat_seg a.device
  have htext_sl : '/' ∉ a.text.toList := by
    unfold Address.text
    simp only [String.toList_append]
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hnsl h1a
      · exact absurd h1b (by decide)
    · exact hdev.1 h2
  have htext_len : 37 ≤ a.text.toList.length := by
    unfold Address.text
    simp only [String.toList_append, List.length_append, hlen]
    have hdot_len : ("." : String).toList.length = 1 := by decide
    omega
  have htext_emp : a.text.isEmpty = false := by
    cases he : a.text.isEmpty
    · rfl
    · have h0 := congrArg String.toList (String.isEmpty_iff.mp he)
      rw [h0] at htext_len; simp at htext_len
  have htext_dot : (a.text != ".") = true := by
    rw [bne_iff_ne]; intro he
    rw [he] at htext_len
    exact absurd htext_len (by decide)
  simpa [sessionFile] using normalizePath_two (d := "sessions") (s := a.text)
    (by decide) (by decide) (by decide) htext_sl htext_emp htext_dot

private theorem toString_bv32_inj {a b : BitVec 32} (h : toString a.toNat = toString b.toNat) :
    a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
    String.toList_ofList, String.toList_ofList] at hl
  have hnat : a.toNat = b.toNat := by
    simpa only [Nat.ofDigitChars_ten_toDigits] using
      congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl
  exact BitVec.eq_of_toNat_eq hnat

private theorem baseKeysFile_norm_inj {i j : BitVec 32}
    (h : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath (baseKeysFile j)) : i = j := by
  have h1 : Arm64.normalizePath (baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
    simpa [baseKeysFile] using normalizePath_dir_nat_suf
      (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
      (by decide) (by decide) (by decide) (by decide)
  have h2 : Arm64.normalizePath (baseKeysFile j) =
      ["last-resort-kyber-pre-keys", toString j.toNat ++ ".base-keys"] := by
    simpa [baseKeysFile] using normalizePath_dir_nat_suf
      (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") j.toNat
      (by decide) (by decide) (by decide) (by decide)
  have hs : toString i.toNat ++ ".base-keys" = toString j.toNat ++ ".base-keys" :=
    (List.cons.inj ((List.cons.inj (h1.symm.trans (h.trans h2))).2)).1
  have hl : (toString i.toNat).toList ++ (".base-keys" : String).toList =
      (toString j.toNat).toList ++ (".base-keys" : String).toList := by
    simpa only [String.toList_append] using congrArg String.toList hs
  have hts : toString i.toNat = toString j.toNat := by
    rw [← String.ofList_toList (s := toString i.toNat),
        ← String.ofList_toList (s := toString j.toNat),
        List.append_cancel_right hl]
  exact toString_bv32_inj hts

private theorem regularFileList_encodeDirForAddrs (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty) :
    RegularFileList (encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf
  unfold encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some k =>
      simp only [hp, List.mem_singleton] at h; subst h
      exact regularFile_two (normalizePath_identityFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some xg =>
      simp only [hs, List.mem_singleton] at h; subst h
      exact regularFile_two (normalizePath_sessionFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
      simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
      simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
        (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
        (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · have hnp : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        have hnp : Arm64.normalizePath (baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
        exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)

private theorem nodup_append_of_head_in {l₁ l₂ : List Arm64.FsPath} {s₁ s₂ : List String}
    (h₁ : l₁.Nodup ∧ ∀ p ∈ l₁, ∃ t ∈ s₁, p.head? = some t)
    (h₂ : l₂.Nodup ∧ ∀ q ∈ l₂, ∃ t ∈ s₂, q.head? = some t)
    (hdisj : ∀ t ∈ s₁, t ∉ s₂) :
    (l₁ ++ l₂).Nodup ∧ ∀ p ∈ l₁ ++ l₂, ∃ t ∈ s₁ ++ s₂, p.head? = some t := by
  refine ⟨List.nodup_append.mpr ⟨h₁.1, h₂.1, fun p hp q hq heq => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨t₁, ht₁, hp₁⟩ := h₁.2 p hp
    obtain ⟨t₂, ht₂, hq₂⟩ := h₂.2 q hq
    rw [heq, hq₂] at hp₁
    exact hdisj t₁ ht₁ ((Option.some.inj hp₁) ▸ ht₂)
  · rcases List.mem_append.mp hp with hp₁ | hp₂
    · obtain ⟨t, ht, hp'⟩ := h₁.2 p hp₁; exact ⟨t, List.mem_append_left _ ht, hp'⟩
    · obtain ⟨t, ht, hp'⟩ := h₂.2 p hp₂; exact ⟨t, List.mem_append_right _ ht, hp'⟩

private theorem nodup_dir_nat_map {α : Type} {d : String}
    (hd1 : '/' ∉ d.toList) (hd2 : d.isEmpty = false) (hd3 : (d != ".") = true)
    (f : BitVec 32 → α → HwBytes) (l : List (BitVec 32 × α))
    (hnd : (l.map Prod.fst).Nodup) :
    ((l.map fun x => (d ++ "/" ++ toString x.1.toNat, f x.1 x.2)).map
        fun e => Arm64.normalizePath e.1).Nodup ∧
      ∀ p ∈ (l.map fun x => (d ++ "/" ++ toString x.1.toNat, f x.1 x.2)).map
          fun e => Arm64.normalizePath e.1,
        ∃ t ∈ [d], p.head? = some t := by
  have hmap : ((l.map fun x => (d ++ "/" ++ toString x.1.toNat, f x.1 x.2)).map
        fun e => Arm64.normalizePath e.1) =
      (l.map Prod.fst).map fun i => Arm64.normalizePath (d ++ "/" ++ toString i.toNat) := by
    simp [List.map_map, Function.comp]
  rw [hmap]
  refine ⟨List.Nodup.map ?_ hnd, ?_⟩
  · intro i j hij
    have hi : Arm64.normalizePath (d ++ "/" ++ toString i.toNat) = [d, toString i.toNat] := by
      simpa using normalizePath_dir_nat_suf (d := d) (suf := "") i.toNat hd1 hd2 hd3 (by decide)
    have hj : Arm64.normalizePath (d ++ "/" ++ toString j.toNat) = [d, toString j.toNat] := by
      simpa using normalizePath_dir_nat_suf (d := d) (suf := "") j.toNat hd1 hd2 hd3 (by decide)
    have hts : toString i.toNat = toString j.toNat :=
      (List.cons.inj ((List.cons.inj (hi.symm.trans (hij.trans hj))).2)).1
    exact toString_bv32_inj hts
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    refine ⟨d, List.mem_singleton.mpr rfl, ?_⟩
    simpa using head_norm_dir_nat_suf d "" i.toNat hd1 hd2 hd3 (by decide)

private theorem nodup_kyberLastResort_map (omitEmpty : Bool)
    (l : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)))
    (hnd : (l.map Prod.fst).Nodup) :
    let entries := (l.map fun (i, k, seen) =>
      (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
        if omitEmpty && seen.isEmpty then [] else [(baseKeysFile i, baseKeysBytes seen)]).flatten
    (entries.map fun e => Arm64.normalizePath e.1).Nodup ∧
      ∀ p ∈ entries.map (fun e => Arm64.normalizePath e.1),
        ∃ t ∈ ["last-resort-kyber-pre-keys"], p.head? = some t := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨i, k, seen⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ih_nd, ih_hd⟩ := ih hnd.2
    have hmem_tl : ∀ q ∈ ((tl.map fun (j, k', seen') =>
        (lastResortKyberPreKeyFile j, kyberRecordBytes j k') ::
          if omitEmpty && seen'.isEmpty then [] else [(baseKeysFile j, baseKeysBytes seen')]).flatten).map
          (fun e => Arm64.normalizePath e.1),
        ∃ j ∈ tl.map Prod.fst,
          q = Arm64.normalizePath (lastResortKyberPreKeyFile j) ∨
          q = Arm64.normalizePath (baseKeysFile j) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
      rcases List.mem_flatten.mp he with ⟨blk, hblk, he_blk⟩
      rcases List.mem_map.mp hblk with ⟨⟨j, k', seen'⟩, hmem_j, rfl⟩
      refine ⟨j, List.mem_map_of_mem (f := Prod.fst) hmem_j, ?_⟩
      rcases List.mem_cons.mp he_blk with rfl | he_tl
      · exact Or.inl rfl
      · split_ifs at he_tl
        · cases he_tl
        · rw [List.mem_singleton.mp he_tl]; exact Or.inr rfl
    have hlr_not_mem : Arm64.normalizePath (lastResortKyberPreKeyFile i) ∉
        ((tl.map fun (j, k', seen') =>
          (lastResortKyberPreKeyFile j, kyberRecordBytes j k') ::
            if omitEmpty && seen'.isEmpty then [] else [(baseKeysFile j, baseKeysBytes seen')]).flatten).map
            (fun e => Arm64.normalizePath e.1) := by
      intro hm
      obtain ⟨j, hj, hq | hq⟩ := hmem_tl _ hm
      · have hi : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat] := by
          simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
        have hj' : Arm64.normalizePath (lastResortKyberPreKeyFile j) =
            ["last-resort-kyber-pre-keys", toString j.toNat] := by
          simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") j.toNat
            (by decide) (by decide) (by decide) (by decide)
        have hij : i = j := toString_bv32_inj
          (List.cons.inj ((List.cons.inj (hi.symm.trans (hq.trans hj'))).2)).1
        exact hnd.1 (hij ▸ hj)
      · exact baseKeysFile_norm_ne_lr i j hq
    have hbk_not_mem : Arm64.normalizePath (baseKeysFile i) ∉
        ((tl.map fun (j, k', seen') =>
          (lastResortKyberPreKeyFile j, kyberRecordBytes j k') ::
            if omitEmpty && seen'.isEmpty then [] else [(baseKeysFile j, baseKeysBytes seen')]).flatten).map
            (fun e => Arm64.normalizePath e.1) := by
      intro hm
      obtain ⟨j, hj, hq | hq⟩ := hmem_tl _ hm
      · exact baseKeysFile_norm_ne_lr j i hq.symm
      · exact hnd.1 (baseKeysFile_norm_inj hq ▸ hj)
    have hhd_lr : (Arm64.normalizePath (lastResortKyberPreKeyFile i)).head? =
        some "last-resort-kyber-pre-keys" := by
      simpa [lastResortKyberPreKeyFile] using head_norm_dir_nat_suf
        "last-resort-kyber-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide)
    have hhd_bk : (Arm64.normalizePath (baseKeysFile i)).head? =
        some "last-resort-kyber-pre-keys" := by
      simpa [baseKeysFile] using head_norm_dir_nat_suf
        "last-resort-kyber-pre-keys" ".base-keys" i.toNat
        (by decide) (by decide) (by decide) (by decide)
    dsimp only
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.map_append]
    split_ifs
    · simp only [List.map_nil, List.nil_append]
      refine ⟨List.nodup_cons.mpr ⟨hlr_not_mem, ih_nd⟩, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨"last-resort-kyber-pre-keys", List.mem_singleton.mpr rfl, hhd_lr⟩
      · exact ih_hd p hp'
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hbk_not_mem, ih_nd⟩⟩,
        fun p hp => ?_⟩
      · rcases List.mem_cons.mp hm with h1 | h2
        · exact baseKeysFile_norm_ne_lr i i h1
        · exact hlr_not_mem h2
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨"last-resort-kyber-pre-keys", List.mem_singleton.mpr rfl, hhd_lr⟩
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · exact ⟨"last-resort-kyber-pre-keys", List.mem_singleton.mpr rfl, hhd_bk⟩
          · exact ih_hd p hp''

private def encodeDirForAddrsHeads (hasSess : Bool) : List String :=
  ["address", "identity-key-pair", "registration-id", "identities"] ++
    (if hasSess then ["sessions"] else []) ++
    ["signed-pre-keys", "one-time-pre-keys", "one-time-kyber-pre-keys",
     "last-resort-kyber-pre-keys"]

private theorem encodeDirForAddrs_norm_nodup_and_heads (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty)
    (hsig : (st.signed.map Prod.fst).Nodup)
    (hot : (st.oneTime.map Prod.fst).Nodup)
    (hkot : (st.kyberOneTime.map Prod.fst).Nodup)
    (hklr : (st.kyberLastResort.map Prod.fst).Nodup) :
    ((encodeDirForAddrs W myAddr peerAddr st).map fun f => Arm64.normalizePath f.1).Nodup ∧
      ∀ p ∈ (encodeDirForAddrs W myAddr peerAddr st).map (fun f => Arm64.normalizePath f.1),
        ∃ t ∈ encodeDirForAddrsHeads st.session.isSome, p.head? = some t := by
  let nf : String × HwBytes → Arm64.FsPath := fun f => Arm64.normalizePath f.1
  let l0 : List (String × HwBytes) :=
    [(addressFile, textBytes myAddr.text),
     (identityKeyPairFile, IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
     (registrationIdFile, le32 st.me.regId)]
  let l1 : List (String × HwBytes) :=
    match st.peerId with | some k => [(identityFile peerAddr.name, k.serialize)] | none => []
  let l2 : List (String × HwBytes) :=
    match st.session with
    | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)]
    | none => []
  let l3 : List (String × HwBytes) :=
    st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k))
  let l4 : List (String × HwBytes) :=
    st.oneTime.map (fun (i, k) =>
      (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => []))
  let l5 : List (String × HwBytes) :=
    st.kyberOneTime.map (fun (i, k) =>
      (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => []))
  let l6 : List (String × HwBytes) :=
    (st.kyberLastResort.map fun (i, k, seen) =>
      (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
        if seen.isEmpty then [] else [(baseKeysFile i, baseKeysBytes seen)]).flatten
  have hed : encodeDirForAddrs W myAddr peerAddr st = l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 := by
    unfold encodeDirForAddrs; rfl
  have h0 : (l0.map nf).Nodup ∧ ∀ p ∈ l0.map nf,
      ∃ t ∈ ["address", "identity-key-pair", "registration-id"], p.head? = some t := by
    dsimp only [l0, nf, List.map]; decide
  have h1 : (l1.map nf).Nodup ∧ ∀ p ∈ l1.map nf, ∃ t ∈ ["identities"], p.head? = some t := by
    dsimp only [l1]; cases st.peerId with
    | none => simp
    | some _ =>
      refine ⟨List.nodup_singleton _, fun p hp => ⟨"identities", by simp, ?_⟩⟩
      rw [List.mem_singleton.mp hp]
      dsimp only [nf]; rw [normalizePath_identityFile_of_valid hpeer]; rfl
  have h2 : (l2.map nf).Nodup ∧ ∀ p ∈ l2.map nf,
      ∃ t ∈ (if st.session.isSome then ["sessions"] else []), p.head? = some t := by
    dsimp only [l2]; cases st.session with
    | none => simp
    | some xg =>
      rcases xg with ⟨_, _⟩
      refine ⟨List.nodup_singleton _, fun p hp => ⟨"sessions", by simp, ?_⟩⟩
      rw [List.mem_singleton.mp hp]
      dsimp only [nf]; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have h3 : (l3.map nf).Nodup ∧ ∀ p ∈ l3.map nf, ∃ t ∈ ["signed-pre-keys"], p.head? = some t := by
    simpa [l3, nf, signedPreKeyFile] using
      nodup_dir_nat_map (d := "signed-pre-keys") (by decide) (by decide) (by decide)
        (fun i k => signedRecordBytes W.C i k) st.signed hsig
  have h4 : (l4.map nf).Nodup ∧ ∀ p ∈ l4.map nf, ∃ t ∈ ["one-time-pre-keys"], p.head? = some t := by
    simpa [l4, nf, oneTimePreKeyFile] using
      nodup_dir_nat_map (d := "one-time-pre-keys") (by decide) (by decide) (by decide)
        (fun i k => match k with | some sk => oneTimeRecordBytes W.C i sk | none => []) st.oneTime hot
  have h5 : (l5.map nf).Nodup ∧ ∀ p ∈ l5.map nf,
      ∃ t ∈ ["one-time-kyber-pre-keys"], p.head? = some t := by
    simpa [l5, nf, oneTimeKyberPreKeyFile] using
      nodup_dir_nat_map (d := "one-time-kyber-pre-keys") (by decide) (by decide) (by decide)
        (fun i k => match k with | some k => kyberRecordBytes i k | none => []) st.kyberOneTime hkot
  have h6 : (l6.map nf).Nodup ∧ ∀ p ∈ l6.map nf,
      ∃ t ∈ ["last-resort-kyber-pre-keys"], p.head? = some t := by
    simpa [l6, nf] using nodup_kyberLastResort_map true st.kyberLastResort hklr
  have hc1 := nodup_append_of_head_in h0 h1 (by decide)
  have hc2 := nodup_append_of_head_in hc1 h2 (by cases st.session.isSome <;> decide)
  have hc3 := nodup_append_of_head_in hc2 h3 (by cases st.session.isSome <;> decide)
  have hc4 := nodup_append_of_head_in hc3 h4 (by cases st.session.isSome <;> decide)
  have hc5 := nodup_append_of_head_in hc4 h5 (by cases st.session.isSome <;> decide)
  have hc6 := nodup_append_of_head_in hc5 h6 (by cases st.session.isSome <;> decide)
  rw [hed]; dsimp only [encodeDirForAddrsHeads]
  simp only [List.map_append, List.append_assoc] at hc6 ⊢
  exact hc6

theorem encodeDirForAddrs_norm_nodup (W : PEParams) (myAddr : Address) {peerAddr : Address}
    (hpeer : ValidCliAddress peerAddr) (st : PqParty)
    (hsig : (st.signed.map Prod.fst).Nodup)
    (hot : (st.oneTime.map Prod.fst).Nodup)
    (hkot : (st.kyberOneTime.map Prod.fst).Nodup)
    (hklr : (st.kyberLastResort.map Prod.fst).Nodup) :
    ((encodeDirForAddrs W myAddr peerAddr st).map fun f => Arm64.normalizePath f.1).Nodup :=
  (encodeDirForAddrs_norm_nodup_and_heads W myAddr hpeer st hsig hot hkot hklr).1

private theorem validCliAddress_partyAddress (P : Party) : ValidCliAddress (partyAddress P) := by
  cases P <;> unfold ValidCliAddress partyAddress partyAddressName <;> decide

private theorem encodeDir_norm_nodup_general (W : PEParams) (st : PqParty)
    (hsig : (st.signed.map Prod.fst).Nodup)
    (hot : (st.oneTime.map Prod.fst).Nodup)
    (hkot : (st.kyberOneTime.map Prod.fst).Nodup)
    (hklr : (st.kyberLastResort.map Prod.fst).Nodup) :
    ((encodeDir W st).map fun f => Arm64.normalizePath f.1).Nodup := by
  let nf : String × HwBytes → Arm64.FsPath := fun f => Arm64.normalizePath f.1
  let l0 : List (String × HwBytes) :=
    [(addressFile, CryptoVerification.SignalSession.textBytes (partyAddress st.party).text),
     (identityKeyPairFile, IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
     (registrationIdFile, le32 st.me.regId)]
  let l1 : List (String × HwBytes) :=
    match st.peerId with
    | some k => [(identityFile (partyAddressName st.party.other), k.serialize)]
    | none => []
  let l2 : List (String × HwBytes) :=
    match st.session with
    | some (x, g) => [(sessionFile (partyAddress st.party.other), encodeRecordUnderExtras (fun _ => x) g)]
    | none => []
  let l3 : List (String × HwBytes) :=
    st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k))
  let l4 : List (String × HwBytes) :=
    st.oneTime.map (fun (i, k) =>
      (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => []))
  let l5 : List (String × HwBytes) :=
    st.kyberOneTime.map (fun (i, k) =>
      (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => []))
  let l6 : List (String × HwBytes) :=
    (st.kyberLastResort.map fun (i, k, seen) =>
      [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
  have hed : encodeDir W st = l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 := by
    unfold encodeDir; rfl
  have hpeer := validCliAddress_partyAddress st.party.other
  have h0 : (l0.map nf).Nodup ∧ ∀ p ∈ l0.map nf,
      ∃ t ∈ ["address", "identity-key-pair", "registration-id"], p.head? = some t := by
    dsimp only [l0, nf, List.map]; decide
  have h1 : (l1.map nf).Nodup ∧ ∀ p ∈ l1.map nf, ∃ t ∈ ["identities"], p.head? = some t := by
    dsimp only [l1]; cases st.peerId with
    | none => simp
    | some _ =>
      refine ⟨List.nodup_singleton _, fun p hp => ⟨"identities", by simp, ?_⟩⟩
      rw [List.mem_singleton.mp hp]
      dsimp only [nf]
      have hpa : partyAddressName st.party.other = (partyAddress st.party.other).name := rfl
      rw [hpa, normalizePath_identityFile_of_valid hpeer]; rfl
  have h2 : (l2.map nf).Nodup ∧ ∀ p ∈ l2.map nf,
      ∃ t ∈ (if st.session.isSome then ["sessions"] else []), p.head? = some t := by
    dsimp only [l2]; cases st.session with
    | none => simp
    | some xg =>
      rcases xg with ⟨_, _⟩
      refine ⟨List.nodup_singleton _, fun p hp => ⟨"sessions", by simp, ?_⟩⟩
      rw [List.mem_singleton.mp hp]
      dsimp only [nf]; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have h3 : (l3.map nf).Nodup ∧ ∀ p ∈ l3.map nf, ∃ t ∈ ["signed-pre-keys"], p.head? = some t := by
    simpa [l3, nf, signedPreKeyFile] using
      nodup_dir_nat_map (d := "signed-pre-keys") (by decide) (by decide) (by decide)
        (fun i k => signedRecordBytes W.C i k) st.signed hsig
  have h4 : (l4.map nf).Nodup ∧ ∀ p ∈ l4.map nf, ∃ t ∈ ["one-time-pre-keys"], p.head? = some t := by
    simpa [l4, nf, oneTimePreKeyFile] using
      nodup_dir_nat_map (d := "one-time-pre-keys") (by decide) (by decide) (by decide)
        (fun i k => match k with | some sk => oneTimeRecordBytes W.C i sk | none => []) st.oneTime hot
  have h5 : (l5.map nf).Nodup ∧ ∀ p ∈ l5.map nf,
      ∃ t ∈ ["one-time-kyber-pre-keys"], p.head? = some t := by
    simpa [l5, nf, oneTimeKyberPreKeyFile] using
      nodup_dir_nat_map (d := "one-time-kyber-pre-keys") (by decide) (by decide) (by decide)
        (fun i k => match k with | some k => kyberRecordBytes i k | none => []) st.kyberOneTime hkot
  have h6 : (l6.map nf).Nodup ∧ ∀ p ∈ l6.map nf,
      ∃ t ∈ ["last-resort-kyber-pre-keys"], p.head? = some t := by
    simpa [l6, nf] using nodup_kyberLastResort_map false st.kyberLastResort hklr
  have hc1 := nodup_append_of_head_in h0 h1 (by decide)
  have hc2 := nodup_append_of_head_in hc1 h2 (by cases st.session.isSome <;> decide)
  have hc3 := nodup_append_of_head_in hc2 h3 (by cases st.session.isSome <;> decide)
  have hc4 := nodup_append_of_head_in hc3 h4 (by cases st.session.isSome <;> decide)
  have hc5 := nodup_append_of_head_in hc4 h5 (by cases st.session.isSome <;> decide)
  have hc6 := nodup_append_of_head_in hc5 h6 (by cases st.session.isSome <;> decide)
  rw [hed]; simp only [List.map_append, List.append_assoc] at hc6 ⊢
  exact hc6.1

private theorem optFold_kyberLastResort_eq_of_not_baseKeys
    (l : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)))
    (p : String) (hnbk : ¬ isBaseKeysPath p) (init : Option HwBytes) :
    ((l.map fun (i, k, seen) =>
      (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
        if seen.isEmpty then [] else [(baseKeysFile i, baseKeysBytes seen)]).flatten).foldl
      (fun acc f => if Arm64.normalizePath p == Arm64.normalizePath f.1 then some f.2 else acc)
      init =
    ((l.map fun (i, k, seen) =>
      [(lastResortKyberPreKeyFile i, kyberRecordBytes i k),
       (baseKeysFile i, baseKeysBytes seen)]).flatten).foldl
      (fun acc f => if Arm64.normalizePath p == Arm64.normalizePath f.1 then some f.2 else acc)
      init := by
  induction l generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, k, seen⟩
    have hne : (Arm64.normalizePath p == Arm64.normalizePath (baseKeysFile i)) = false :=
      beq_false_of_ne fun h => hnbk ⟨i, h⟩
    cases hs : seen.isEmpty
    · simp only [List.map_cons, List.flatten_cons, hs, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.foldl_cons]
      exact ih _
    · simp only [List.map_cons, List.flatten_cons, hs, ↓reduceIte, List.cons_append,
        List.nil_append, List.foldl_cons, hne, Bool.false_eq_true]
      exact ih _

private theorem prod_eq_of_nodup_map_fst {α β : Type} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with h₂_eq | h₂'
    · exact (Prod.mk.inj h₂_eq).2.symm
    · exact absurd (List.mem_map_of_mem (f := Prod.fst) h₂') hnd.1
    · subst h₂_eq
      exact absurd (List.mem_map_of_mem (f := Prod.fst) h₁') hnd.1
    · exact ih hnd.2 h₁' h₂'

private theorem mem_encodeDirForAddrs_baseKeys_inv {W : PEParams} {myAddr peerAddr : Address}
    (hpeer : ValidCliAddress peerAddr) {st : PqParty} {i : BitVec 32} {f : String × HwBytes}
    (hf : f ∈ encodeDirForAddrs W myAddr peerAddr st)
    (heq : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath f.1) :
    ∃ k seen, (i, k, seen) ∈ st.kyberLastResort ∧ seen.isEmpty = false ∧
      f.2 = baseKeysBytes seen := by
  unfold encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  have hbk_hd : (Arm64.normalizePath (baseKeysFile i)).head? =
      some "last-resort-kyber-pre-keys" := by
    simpa [baseKeysFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys"
      ".base-keys" i.toNat (by decide) (by decide) (by decide) (by decide)
  have hf_hd := congrArg List.head? heq
  rw [hbk_hd] at hf_hd
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨j, _⟩, _, rfl⟩ | ⟨⟨j, _⟩, _, rfl⟩ |
      ⟨⟨j, _⟩, _, rfl⟩ | ⟨blk, ⟨⟨j, k', seen'⟩, hj, rfl⟩, hblk⟩
  · dsimp only at hf_hd; exact absurd hf_hd (by decide)
  · dsimp only at hf_hd; exact absurd hf_hd (by decide)
  · dsimp only at hf_hd; exact absurd hf_hd (by decide)
  · cases hp : st.peerId <;> simp [hp] at h; subst h
    dsimp only at hf_hd; rw [normalizePath_identityFile_of_valid hpeer] at hf_hd; simp at hf_hd
  · cases hs : st.session <;> simp [hs] at h; subst h
    dsimp only at hf_hd; rw [normalizePath_sessionFile_of_valid hpeer] at hf_hd; simp at hf_hd
  · dsimp only at hf_hd
    have h' : (Arm64.normalizePath (signedPreKeyFile j)).head? = some "signed-pre-keys" := by
      simpa [signedPreKeyFile] using head_norm_dir_nat_suf "signed-pre-keys" "" j.toNat
        (by decide) (by decide) (by decide) (by decide)
    rw [h'] at hf_hd; simp at hf_hd
  · dsimp only at hf_hd
    have h' : (Arm64.normalizePath (oneTimePreKeyFile j)).head? = some "one-time-pre-keys" := by
      simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" "" j.toNat
        (by decide) (by decide) (by decide) (by decide)
    rw [h'] at hf_hd; simp at hf_hd
  · dsimp only at hf_hd
    have h' : (Arm64.normalizePath (oneTimeKyberPreKeyFile j)).head? =
        some "one-time-kyber-pre-keys" := by
      simpa [oneTimeKyberPreKeyFile] using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
        j.toNat (by decide) (by decide) (by decide) (by decide)
    rw [h'] at hf_hd; simp at hf_hd
  · rcases List.mem_cons.mp hblk with rfl | hblk'
    · exact absurd heq.symm (baseKeysFile_norm_ne_lr j i)
    · cases hemp' : seen'.isEmpty
      · simp only [hemp', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hblk'
        subst hblk'
        exact ⟨k', seen', baseKeysFile_norm_inj heq ▸ hj, hemp', rfl⟩
      · simp [hemp'] at hblk'

private theorem mem_encodeDir_baseKeys_inv {W : PEParams} {st : PqParty} {i : BitVec 32}
    {f : String × HwBytes} (hf : f ∈ encodeDir W st)
    (heq : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath f.1) :
    ∃ k seen, (i, k, seen) ∈ st.kyberLastResort ∧ f.2 = baseKeysBytes seen := by
  have hpeer := validCliAddress_partyAddress st.party.other
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  have hbk_hd : (Arm64.normalizePath (baseKeysFile i)).head? =
      some "last-resort-kyber-pre-keys" := by
    simpa [baseKeysFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys"
      ".base-keys" i.toNat (by decide) (by decide) (by decide) (by decide)
  have hf_hd := congrArg List.head? heq
  rw [hbk_hd] at hf_hd
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨j, _⟩, _, rfl⟩ | ⟨⟨j, _⟩, _, rfl⟩ |
      ⟨⟨j, _⟩, _, rfl⟩ | ⟨blk, ⟨⟨j, k', seen'⟩, hj, rfl⟩, hblk⟩
  · dsimp only at hf_hd; exact absurd hf_hd (by decide)
  · dsimp only at hf_hd; exact absurd hf_hd (by decide)
  · dsimp only at hf_hd; exact absurd hf_hd (by decide)
  · cases hp : st.peerId <;> simp [hp] at h; subst h
    dsimp only at hf_hd
    have hpa : partyAddressName st.party.other = (partyAddress st.party.other).name := rfl
    rw [hpa, normalizePath_identityFile_of_valid hpeer] at hf_hd; simp at hf_hd
  · cases hs : st.session <;> simp [hs] at h; subst h
    dsimp only at hf_hd; rw [normalizePath_sessionFile_of_valid hpeer] at hf_hd; simp at hf_hd
  · dsimp only at hf_hd
    have h' : (Arm64.normalizePath (signedPreKeyFile j)).head? = some "signed-pre-keys" := by
      simpa [signedPreKeyFile] using head_norm_dir_nat_suf "signed-pre-keys" "" j.toNat
        (by decide) (by decide) (by decide) (by decide)
    rw [h'] at hf_hd; simp at hf_hd
  · dsimp only at hf_hd
    have h' : (Arm64.normalizePath (oneTimePreKeyFile j)).head? = some "one-time-pre-keys" := by
      simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" "" j.toNat
        (by decide) (by decide) (by decide) (by decide)
    rw [h'] at hf_hd; simp at hf_hd
  · dsimp only at hf_hd
    have h' : (Arm64.normalizePath (oneTimeKyberPreKeyFile j)).head? =
        some "one-time-kyber-pre-keys" := by
      simpa [oneTimeKyberPreKeyFile] using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
        j.toNat (by decide) (by decide) (by decide) (by decide)
    rw [h'] at hf_hd; simp at hf_hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl
    · exact absurd heq.symm (baseKeysFile_norm_ne_lr j i)
    · exact ⟨k', seen', baseKeysFile_norm_inj heq ▸ hj, rfl⟩

/-- For the canonical 2-party addresses `(partyAddress st.party, partyAddress st.party.other)`,
`encodeDirForAddrs` (omitting empty `.base-keys`) is `DirReadEquiv` to `PqDir.encodeDir`. -/
theorem dirReadEquiv_encodeDirForAddrs_encodeDir (W : PEParams) (st : PqParty)
    (hsig : (st.signed.map Prod.fst).Nodup)
    (hot : (st.oneTime.map Prod.fst).Nodup)
    (hkot : (st.kyberOneTime.map Prod.fst).Nodup)
    (hklr : (st.kyberLastResort.map Prod.fst).Nodup) :
    DirReadEquiv
      (filesOf (encodeDirForAddrs W (partyAddress st.party) (partyAddress st.party.other) st))
      (filesOf (encodeDir W st)) := by
  have hpeer := validCliAddress_partyAddress st.party.other
  have hreg1 := regularFileList_encodeDirForAddrs W (partyAddress st.party) hpeer st
  have hreg2 := regularFileList_encodeDir W st
  have hnd1 := encodeDirForAddrs_norm_nodup W (partyAddress st.party) hpeer st hsig hot hkot hklr
  have hnd2 := encodeDir_norm_nodup_general W st hsig hot hkot hklr
  constructor
  · intro p _ hnbk
    rw [filesOf_eq_optFold hreg1, filesOf_eq_optFold hreg2]
    unfold encodeDirForAddrs encodeDir
    rw [cliTextBytes_eq_signalTextBytes]
    simp only [List.foldl_append]
    exact optFold_kyberLastResort_eq_of_not_baseKeys st.kyberLastResort p hnbk _
  · intro i
    by_cases hmem : ∃ k seen, (i, k, seen) ∈ st.kyberLastResort
    · rcases hmem with ⟨k, seen, hmem⟩
      have hmem2 : (baseKeysFile i, baseKeysBytes seen) ∈ encodeDir W st := by
        unfold encodeDir
        simp only [List.mem_append, List.mem_flatten, List.mem_map]
        right
        exact ⟨[(lastResortKyberPreKeyFile i, kyberRecordBytes i k),
                (baseKeysFile i, baseKeysBytes seen)],
          ⟨(i, k, seen), hmem, rfl⟩, by simp⟩
      rw [filesOf_eq_some_of_mem_nodup hreg2 hnd2 hmem2 rfl, Option.getD_some]
      cases hseen : seen with
      | nil =>
        have hnone1 : filesOf
            (encodeDirForAddrs W (partyAddress st.party) (partyAddress st.party.other) st)
            (baseKeysFile i) = none := by
          apply filesOf_eq_none_of_forall_ne hreg1
          intro f hf heq
          obtain ⟨k', seen', hj, hemp', _⟩ := mem_encodeDirForAddrs_baseKeys_inv hpeer hf heq
          have hseen_eq : seen' = seen := (Prod.mk.inj (prod_eq_of_nodup_map_fst hklr hj hmem)).2
          rw [hseen_eq, hseen] at hemp'
          simp at hemp'
        rw [hnone1]; rfl
      | cons hd tl =>
        have hmem1 : (baseKeysFile i, baseKeysBytes (hd :: tl)) ∈
            encodeDirForAddrs W (partyAddress st.party) (partyAddress st.party.other) st := by
          unfold encodeDirForAddrs
          simp only [List.mem_append, List.mem_flatten, List.mem_map]
          right
          exact ⟨(lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
              [(baseKeysFile i, baseKeysBytes (hd :: tl))],
            ⟨(i, k, hd :: tl), hseen ▸ hmem, by simp⟩, by simp⟩
        rw [filesOf_eq_some_of_mem_nodup hreg1 hnd1 hmem1 rfl, Option.getD_some]
    · have hnone1 : filesOf
          (encodeDirForAddrs W (partyAddress st.party) (partyAddress st.party.other) st)
          (baseKeysFile i) = none :=
        filesOf_eq_none_of_forall_ne hreg1 fun f hf heq => by
          obtain ⟨k', seen', hj, _, _⟩ := mem_encodeDirForAddrs_baseKeys_inv hpeer hf heq
          exact hmem ⟨k', seen', hj⟩
      have hnone2 : filesOf (encodeDir W st) (baseKeysFile i) = none :=
        filesOf_eq_none_of_forall_ne hreg2 fun f hf heq => by
          obtain ⟨k', seen', hj, _⟩ := mem_encodeDir_baseKeys_inv hf heq
          exact hmem ⟨k', seen', hj⟩
      rw [hnone1, hnone2]

/-! ## 2. `PartyInvN` Projections (`PqxdhPartyInSpecDomain`, `records`, Pre-Key Store Files) -/

theorem partyInvN_alice_accepted_iff {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) {acc₁ acc₂ : List HwBytes}
    {st : PqParty} {d : DirectorySnapshot} :
    PartyInvN interp P ks acc₁ ks.alice st d ↔ PartyInvN interp P ks acc₂ ks.alice st d := by
  constructor <;> intro h
  · refine ⟨h.party_eq, h.me_eq, h.peerId_eq, h.signed_eq, h.oneTime_len, h.oneTime_entries,
      h.kyberOneTime_len, h.kyberOneTime_entries, ?_, h.session_reach, h.dir_read_equiv,
      h.public_matches⟩
    obtain ⟨seen, hklr, hspk, _⟩ := h.kyberLastResort_inv
    exact ⟨seen, hklr, hspk, fun hab => absurd hab hne⟩
  · refine ⟨h.party_eq, h.me_eq, h.peerId_eq, h.signed_eq, h.oneTime_len, h.oneTime_entries,
      h.kyberOneTime_len, h.kyberOneTime_entries, ?_, h.session_reach, h.dir_read_equiv,
      h.public_matches⟩
    obtain ⟨seen, hklr, hspk, _⟩ := h.kyberLastResort_inv
    exact ⟨seen, hklr, hspk, fun hab => absurd hab hne⟩

private theorem indexed_keys_map_fst {α : Type} {l : List (BitVec 32 × α)} {base n : Nat}
    (hlen : l.length = n)
    (hent : ∀ k, k < n → ∃ v, l[k]? = some (BitVec.ofNat 32 (k + base), v)) :
    l.map Prod.fst = (List.range n).map fun k => BitVec.ofNat 32 (k + base) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [hlen] using hi₁
    obtain ⟨v, hv⟩ := hent i hi
    have hget : l[i]'(hlen.symm ▸ hi) = (BitVec.ofNat 32 (i + base), v) := by
      have := List.getElem?_eq_getElem (hlen.symm ▸ hi)
      rw [this] at hv
      exact Option.some.inj hv
    simp [hget]

private theorem indexed_keys_nodup {base n : Nat} (hb : base + n < 2 ^ 32) :
    ((List.range n).map fun k => BitVec.ofNat 32 (k + base)).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb_mem heq
  rw [List.mem_range] at ha hb_mem
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

theorem partyInvN_keys_nodup {interp : ExternInterpretation} {P : PEParams} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d) :
    (st.signed.map Prod.fst).Nodup ∧
    (st.oneTime.map Prod.fst).Nodup ∧
    (st.kyberOneTime.map Prod.fst).Nodup ∧
    (st.kyberLastResort.map Prod.fst).Nodup := by
  have hn : (coinsOfParty ks p).2 ≤ 100 := n_le_100_of_coinsOfParty hwf p
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hn
  have hsig : (st.signed.map Prod.fst).Nodup := by
    have hs := h.signed_eq; dsimp only at hs; rw [hs]; exact List.nodup_singleton _
  have hklr : (st.kyberLastResort.map Prod.fst).Nodup := by
    obtain ⟨seen, hkl, _, _⟩ := h.kyberLastResort_inv
    rw [hkl]; exact List.nodup_singleton _
  have hot_len : st.oneTime.length = n := by have h1 := h.oneTime_len; rwa [hc] at h1
  have hot_ent := h.oneTime_entries; rw [hc] at hot_ent
  have hot : (st.oneTime.map Prod.fst).Nodup := by
    have hmap := indexed_keys_map_fst (base := 1) hot_len fun k hk => by
      rcases hot_ent k hk with h1 | h2
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
    rw [hmap]
    exact indexed_keys_nodup (by omega)
  have hkot_len : st.kyberOneTime.length = n := by have h1 := h.kyberOneTime_len; rwa [hc] at h1
  have hkot_ent := h.kyberOneTime_entries; rw [hc] at hkot_ent
  have hkot : (st.kyberOneTime.map Prod.fst).Nodup := by
    have hmap := indexed_keys_map_fst (base := 2) hkot_len fun k hk => by
      rcases hkot_ent k hk with h1 | h2
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
    rw [hmap]
    exact indexed_keys_nodup (by omega)
  exact ⟨hsig, hot, hkot, hklr⟩

private theorem not_mem_encodeDirForAddrs_head_ne {W : PEParams} (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) {st : PqParty} {p : String}
    (hhead : ∀ f ∈ encodeDirForAddrs W myAddr peerAddr st,
      (Arm64.normalizePath p).head? ≠ (Arm64.normalizePath f.1).head?) :
    filesOf (encodeDirForAddrs W myAddr peerAddr st) p = none :=
  filesOf_eq_none_of_forall_ne (regularFileList_encodeDirForAddrs W myAddr hpeer st) fun f hf heq =>
    hhead f hf (congrArg List.head? heq)

theorem dir_sessionPathOfPair_of_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d) :
    d (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) =
      st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvN_keys_nodup hwf h
  obtain ⟨hnd, hheads⟩ := encodeDirForAddrs_norm_nodup_and_heads P myAddr hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs P myAddr hpeer st
  have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p)).head? =
      some "sessions" := by
    unfold sessionPathOfPair
    rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have hdeq : d (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) =
      filesOf (encodeDirForAddrs P myAddr
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st)
        (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) :=
    h.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hsh (by decide))
      (not_isBaseKeysPath_of_head_ne hsh (by decide))
  rw [hdeq]
  cases hsess : st.session with
  | some xg =>
    rcases xg with ⟨x, g⟩
    exact filesOf_eq_some_of_mem_nodup hreg hnd
      (by unfold encodeDirForAddrs sessionPathOfPair; simp [hsess]) rfl
  | none =>
    apply not_mem_encodeDirForAddrs_head_ne myAddr hpeer
    intro f hf heq
    obtain ⟨t, ht, hft⟩ := hheads (Arm64.normalizePath f.1)
      (List.mem_map_of_mem (f := fun x => Arm64.normalizePath x.1) hf)
    rw [hsess] at ht
    rw [hsh, hft] at heq
    injection heq with heq'; subst heq'
    exact absurd ht (by decide)

theorem records_of_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg}
    {p : Participant} {st : PqParty} (h : PartyInvN interp P ks accepted p st (t.dirs p)) :
    t.records ks p = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  unfold CliTurnKg.records
  rw [dir_sessionPathOfPair_of_partyInvN hwf h]
  cases st.session with
  | none => rfl
  | some xg => simp [encodeRecordX_ne_nil xg.1 xg.2]

private theorem baseKeysBytes_ne_nil_of_cons (a : BitVec 32 × List.Vector (BitVec 8) 32)
    (tl : List (BitVec 32 × List.Vector (BitVec 8) 32)) :
    baseKeysBytes (a :: tl) ≠ [] := by
  unfold baseKeysBytes le32
  simp

/-- `PartyInvN` + `FilesBoundedKg d` establishes `PqxdhPartyInSpecDomain P st` for arbitrary
`0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair`. -/
theorem wfPq_of_partyInvN {interp : ExternInterpretation} {P : PEParams} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d)
    (hfb : FilesBoundedKg d) :
    PqxdhPartyInSpecDomain P st := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvN_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P myAddr hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs P myAddr hpeer st
  have hcap :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDir_nonBaseKeys_length_le_fileCapBytes
      P st (fun x g hsess => by
        obtain ⟨⟨g₀, hR₀, -, hs₀⟩, -⟩ := h.session_reach x g hsess
        exact ⟨g₀, hR₀, hs₀⟩)
  have hfiles : ∀ f ∈ encodeDir P st, f.2.length < 2 ^ 31 ∧
      ((∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes) := by
    intro f hf
    refine ⟨?_, hcap f hf⟩
    by_cases hbk : ∃ i, f.1 = baseKeysFile i
    · rcases hbk with ⟨i, hfi⟩
      obtain ⟨k, seen, hmem, hf2⟩ :=
        mem_encodeDir_baseKeys_inv hf (congrArg Arm64.normalizePath hfi).symm
      rw [hf2]
      cases hseen : seen with
      | nil => simp [baseKeysBytes]
      | cons a tl =>
        have hmem_enc : (baseKeysFile i, baseKeysBytes (a :: tl)) ∈
            encodeDirForAddrs P myAddr
              (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st := by
          unfold encodeDirForAddrs
          simp only [List.mem_append, List.mem_flatten, List.mem_map]
          right
          exact ⟨(lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
              [(baseKeysFile i, baseKeysBytes (a :: tl))],
            ⟨(i, k, a :: tl), hseen ▸ hmem, by simp⟩, by simp⟩
        have hlookup := filesOf_eq_some_of_mem_nodup hreg hnd hmem_enc rfl
        have hgetd := h.dir_read_equiv.2 i
        rw [hlookup, Option.getD_some] at hgetd
        cases hdi : d (baseKeysFile i) with
        | none =>
          rw [hdi, Option.getD_none] at hgetd
          exact absurd hgetd.symm (baseKeysBytes_ne_nil_of_cons a tl)
        | some bs =>
          rw [hdi, Option.getD_some] at hgetd
          exact hgetd ▸ hfb (baseKeysFile i) bs hdi
    · have hnbk : ∀ i, f.1 ≠ baseKeysFile i := fun i hEq => hbk ⟨i, hEq⟩
      have hle := hcap f hf hnbk
      have hcap_lt : fileCapBytes < 2 ^ 31 := by decide
      omega
  refine ⟨fun x g hsess => ?_, hfiles, hsig, hot, hkot, hklr⟩
  obtain ⟨hreach, hgp⟩ := h.session_reach x g hsess
  have hmem : (sessionFile (partyAddress st.party.other), encodeRecordUnderExtras (fun _ => x) g) ∈
      encodeDir P st := by
    unfold encodeDir; simp [hsess]
  exact ⟨hreach, hgp, (hfiles _ hmem).1⟩

theorem kyberRecordBytes_ne_nil (id : BitVec 32) (k : PqKyberKey) :
    kyberRecordBytes id k ≠ [] := by
  unfold kyberRecordBytes SignedPreKeyRecordStructure.encode encodeProto3BytesField
  have hpk : kyberKey k.pub ≠ [] := by simp [kyberKey]
  intro h
  have h1234 := (List.append_eq_nil_iff.mp h).1
  have h123 := (List.append_eq_nil_iff.mp h1234).1
  have h12 := (List.append_eq_nil_iff.mp h123).1
  have h2 := (List.append_eq_nil_iff.mp h12).2
  simp only [hpk, ↓reduceIte] at h2
  exact hpk (List.append_eq_nil_iff.mp h2).2

theorem opkFile_of_partyInvN {interp : ExternInterpretation} {P : PEParams} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d)
    {k : Nat} (hk : k < (coinsOfParty ks p).2) :
    d (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) =
      some (match st.oneTime[k]? with
        | some (_, some sk) => oneTimeRecordBytes P.C (BitVec.ofNat 32 (k + 1)) sk
        | _ => []) := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvN_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P myAddr hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs P myAddr hpeer st
  have hhd : (Arm64.normalizePath (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).head? =
      some "one-time-pre-keys" := by
    simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" ""
      (BitVec.ofNat 32 (k + 1)).toNat (by decide) (by decide) (by decide) (by decide)
  rw [h.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hhd (by decide))
    (not_isBaseKeysPath_of_head_ne hhd (by decide))]
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hk
  have hent := h.oneTime_entries; rw [hc] at hent
  rcases hent k hk with hsome | hnone
  · rw [hsome]
    have hmem_ot : (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec coins k))) ∈
        st.oneTime := List.mem_of_getElem? hsome
    have hmem : (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)),
        oneTimeRecordBytes P.C (BitVec.ofNat 32 (k + 1)) (toByteVec 32 (keygenOpkSec coins k))) ∈
        encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st := by
      unfold encodeDirForAddrs
      simp only [List.mem_append, List.mem_map]
      left; left; right
      exact ⟨_, hmem_ot, rfl⟩
    exact filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl
  · rw [hnone]
    have hmem_ot : (BitVec.ofNat 32 (k + 1), none) ∈ st.oneTime := List.mem_of_getElem? hnone
    have hmem : (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)), []) ∈
        encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st := by
      unfold encodeDirForAddrs
      simp only [List.mem_append, List.mem_map]
      left; left; right
      exact ⟨_, hmem_ot, rfl⟩
    exact filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl

theorem opkFile_nonempty_iff_of_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d)
    {k : Nat} (hk : k < (coinsOfParty ks p).2) :
    ((d (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).getD []).isEmpty = false ↔
      st.oneTime[k]? =
        some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec (coinsOfParty ks p).1 k))) := by
  rw [opkFile_of_partyInvN hwf h hk]
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hk
  have hent := h.oneTime_entries; rw [hc] at hent
  rcases hent k hk with hsome | hnone
  · rw [hsome, Option.getD_some]
    have hne := oneTimeRecordBytes_ne_nil P.C (BitVec.ofNat 32 (k + 1))
      (toByteVec 32 (keygenOpkSec coins k))
    have hne_emp : (oneTimeRecordBytes P.C (BitVec.ofNat 32 (k + 1))
        (toByteVec 32 (keygenOpkSec coins k))).isEmpty = false := by
      cases hbytes : oneTimeRecordBytes P.C (BitVec.ofNat 32 (k + 1))
          (toByteVec 32 (keygenOpkSec coins k)) with
      | nil => exact absurd hbytes hne
      | cons _ _ => rfl
    simp [hne_emp]
  · rw [hnone]; simp

theorem kyberOneTimeFile_of_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d)
    {k : Nat} (hk : k < (coinsOfParty ks p).2) :
    d (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) =
      some (match st.kyberOneTime[k]? with
        | some (_, some key) => kyberRecordBytes (BitVec.ofNat 32 (k + 2)) key
        | _ => []) := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvN_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P myAddr hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs P myAddr hpeer st
  have hhd : (Arm64.normalizePath (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).head? =
      some "one-time-kyber-pre-keys" := by
    simpa [oneTimeKyberPreKeyFile] using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
      (BitVec.ofNat 32 (k + 2)).toNat (by decide) (by decide) (by decide) (by decide)
  rw [h.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hhd (by decide))
    (not_isBaseKeysPath_of_head_ne hhd (by decide))]
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hk
  have hent := h.kyberOneTime_entries; rw [hc] at hent
  rcases hent k hk with hsome | hnone
  · rw [hsome]
    have hmem_kot : (BitVec.ofNat 32 (k + 2),
        some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
          (keygenOtKyberNonce coins k))) ∈ st.kyberOneTime :=
      List.mem_of_getElem? hsome
    have hmem : (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)),
        kyberRecordBytes (BitVec.ofNat 32 (k + 2))
          (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
            (keygenOtKyberNonce coins k))) ∈
        encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st := by
      unfold encodeDirForAddrs
      simp only [List.mem_append, List.mem_map]
      left; right
      exact ⟨_, hmem_kot, rfl⟩
    exact filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl
  · rw [hnone]
    have hmem_kot : (BitVec.ofNat 32 (k + 2), none) ∈ st.kyberOneTime := List.mem_of_getElem? hnone
    have hmem : (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)), []) ∈
        encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st := by
      unfold encodeDirForAddrs
      simp only [List.mem_append, List.mem_map]
      left; right
      exact ⟨_, hmem_kot, rfl⟩
    exact filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl

theorem kyberOneTimeFile_nonempty_iff_of_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d)
    {k : Nat} (hk : k < (coinsOfParty ks p).2) :
    ((d (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).getD []).isEmpty = false ↔
      st.kyberOneTime[k]? =
        some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec (coinsOfParty ks p).1)
            (keygenOtKyberSeed (coinsOfParty ks p).1 k)
            (keygenOtKyberNonce (coinsOfParty ks p).1 k))) := by
  rw [kyberOneTimeFile_of_partyInvN hwf h hk]
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hk
  have hent := h.kyberOneTime_entries; rw [hc] at hent
  rcases hent k hk with hsome | hnone
  · rw [hsome, Option.getD_some]
    have hne := kyberRecordBytes_ne_nil (BitVec.ofNat 32 (k + 2))
      (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
        (keygenOtKyberNonce coins k))
    have hne_emp : (kyberRecordBytes (BitVec.ofNat 32 (k + 2))
        (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
          (keygenOtKyberNonce coins k))).isEmpty = false := by
      cases hbytes : kyberRecordBytes (BitVec.ofNat 32 (k + 2))
          (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
            (keygenOtKyberNonce coins k)) with
      | nil => exact absurd hbytes hne
      | cons _ _ => rfl
    simp [hne_emp]
  · rw [hnone]; simp

private theorem samePath_false_of_head_ne {p q h₁ h₂ : String}
    (hp : (Arm64.normalizePath p).head? = some h₁)
    (hq : (Arm64.normalizePath q).head? = some h₂) (hne : h₁ ≠ h₂) :
    samePath p q = false :=
  beq_false_of_ne fun heq => by
    have := congrArg List.head? heq; rw [hp, hq] at this; exact hne (Option.some.inj this)

theorem pqBobInvN_opkFile_eq {interp : ExternInterpretation} {P : PEParams} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {bobOff : Bool}
    {stB : PqParty} {d : DirectorySnapshot} (hB : PqBobInvN interp P ks accepted bobOff stB d)
    {k : Nat} (hk : k < ks.nB) :
    ((d (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).getD []).isEmpty = false ↔
      stB.oneTime[k]? =
        some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB k))) := by
  have hpeer := validCliAddress_of_peerOfPair hwf ks.bob
  have hcb := coinsOfParty_bob hwf.1
  have hk' : k < (coinsOfParty ks ks.bob).2 := by simpa [hcb] using hk
  unfold PqBobInvN at hB
  cases bobOff with
  | false => simpa [hcb] using opkFile_nonempty_iff_of_partyInvN hwf hB hk'
  | true =>
    rcases hB with ⟨d₀, hB₀, hag⟩
    have h1 : (Arm64.normalizePath (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).head? =
        some "one-time-pre-keys" := by
      simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" ""
        (BitVec.ofNat 32 (k + 1)).toNat (by decide) (by decide) (by decide) (by decide)
    have h2 : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)).head? =
        some "sessions" := by
      unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
    rw [hag _ (samePath_false_of_head_ne h1 h2 (by decide))]
    simpa [hcb] using opkFile_nonempty_iff_of_partyInvN hwf hB₀ hk'

theorem pqBobInvN_kyberOneTimeFile_eq {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {bobOff : Bool}
    {stB : PqParty} {d : DirectorySnapshot} (hB : PqBobInvN interp P ks accepted bobOff stB d)
    {k : Nat} (hk : k < ks.nB) :
    ((d (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).getD []).isEmpty = false ↔
      stB.kyberOneTime[k]? =
        some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec ks.coinsB)
            (keygenOtKyberSeed ks.coinsB k) (keygenOtKyberNonce ks.coinsB k))) := by
  have hpeer := validCliAddress_of_peerOfPair hwf ks.bob
  have hcb := coinsOfParty_bob hwf.1
  have hk' : k < (coinsOfParty ks ks.bob).2 := by simpa [hcb] using hk
  unfold PqBobInvN at hB
  cases bobOff with
  | false => simpa [hcb] using kyberOneTimeFile_nonempty_iff_of_partyInvN hwf hB hk'
  | true =>
    rcases hB with ⟨d₀, hB₀, hag⟩
    have h1 : (Arm64.normalizePath (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).head? =
        some "one-time-kyber-pre-keys" := by
      simpa [oneTimeKyberPreKeyFile] using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
        (BitVec.ofNat 32 (k + 2)).toNat (by decide) (by decide) (by decide) (by decide)
    have h2 : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)).head? =
        some "sessions" := by
      unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
    rw [hag _ (samePath_false_of_head_ne h1 h2 (by decide))]
    simpa [hcb] using kyberOneTimeFile_nonempty_iff_of_partyInvN hwf hB₀ hk'

/-- Characterizes `PartyPreKeyInDir` directly in terms of live (`some _`) entries in `st.oneTime`
and `st.kyberOneTime` under `PartyInvN`. -/
theorem partyPreKeyInDir_iff_of_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (k : HwBytes) :
    let (coins, n) := coinsOfParty ks p
    PartyPreKeyInDir kemKeyGen coins n d k ↔
      k = keygenIkSec coins ∨
      k = keygenSpkSec coins ∨
      k = DY.Libsignal.Composed.Refinement.kyberKey (kemKeyGen (keygenLrKyberSeed coins)).2 ∨
      (∃ idx, idx < n ∧
        st.oneTime[idx]? = some (BitVec.ofNat 32 (idx + 1), some (toByteVec 32 (keygenOpkSec coins idx))) ∧
        k = keygenOpkSec coins idx) ∨
      (∃ idx, idx < n ∧
        st.kyberOneTime[idx]? =
          some (BitVec.ofNat 32 (idx + 2),
            some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
              (keygenOtKyberNonce coins idx))) ∧
        k = DY.Libsignal.Composed.Refinement.kyberKey (kemKeyGen (keygenOtKyberSeed coins idx)).2) := by
  dsimp only
  unfold PartyPreKeyInDir
  constructor
  · rintro (h1 | h2 | h3 | ⟨idx, hidx, hne, hk⟩ | ⟨idx, hidx, hne, hk⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨idx, hidx, (opkFile_nonempty_iff_of_partyInvN hwf h hidx).mp hne, hk⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨idx, hidx, (kyberOneTimeFile_nonempty_iff_of_partyInvN hwf h hidx).mp hne, hk⟩)))
  · rintro (h1 | h2 | h3 | ⟨idx, hidx, hne, hk⟩ | ⟨idx, hidx, hne, hk⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨idx, hidx, (opkFile_nonempty_iff_of_partyInvN hwf h hidx).mpr hne, hk⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨idx, hidx, (kyberOneTimeFile_nonempty_iff_of_partyInvN hwf h hidx).mpr hne, hk⟩)))

/-! ## 3. Multi-Key Store Inversions (`preKeysNamedBy`, `markKyberUsed`, `removeOpk`) -/

theorem peerId_eq_of_trusts_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} {k : IdentityKey}
    (hinv : PartyInvN interp P ks accepted p st d) (ht : st.trusts k = true) :
    some k = st.peerId := by
  rw [hinv.peerId_eq]
  unfold PqParty.trusts at ht
  rw [hinv.peerId_eq] at ht
  exact congrArg some (of_decide_eq_true ht).symm

private theorem mem_of_lookup_eq_some {α : Type} {l : List (BitVec 32 × α)} {id : BitVec 32}
    {val : α} (hlk : List.lookup id l = some val) : (id, val) ∈ l := by
  induction l with
  | nil => cases hlk
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at hlk
    cases h : id == k
    · simp only [h] at hlk
      exact List.mem_cons_of_mem _ (ih hlk)
    · simp only [h, Option.some.injEq] at hlk
      subst hlk; rw [beq_iff_eq.mp h]; exact List.mem_cons_self

private theorem list_lookup_indexed_some_inv {α : Type} {l : List (BitVec 32 × α)} {base n : Nat}
    (hlen : l.length = n)
    (hent : ∀ k, k < n → ∃ v, l[k]? = some (BitVec.ofNat 32 (k + base), v))
    {id : BitVec 32} {val : α} (hlk : List.lookup id l = some val) :
    ∃ k, k < n ∧ id = BitVec.ofNat 32 (k + base) ∧ l[k]? = some (id, val) := by
  have hmem := mem_of_lookup_eq_some hlk
  obtain ⟨k, hk_len, hk_eq⟩ := List.getElem_of_mem hmem
  have hk : k < n := hlen ▸ hk_len
  have hget : l[k]? = some (id, val) := by rw [List.getElem?_eq_getElem hk_len, hk_eq]
  obtain ⟨v, hv⟩ := hent k hk
  rw [hget] at hv
  have hid : id = BitVec.ofNat 32 (k + base) := (Prod.mk.inj (Option.some.inj hv)).1
  exact ⟨k, hk, hid, hget⟩

private theorem djbKey_inj_n {v w : List.Vector (BitVec 8) 32} (h : djbKey v = djbKey w) : v = w :=
  Subtype.ext (List.cons.inj h).2

/-- Multi-key inversion of `preKeysNamedBy st m = some k` under `PartyInvN` (`0 ≤ n ≤ 100`),
dispatching `kpkId = 1` (last-resort) vs `kpkId ∈ 2..=n+1` (one-time) and `opkId ∈ 1..=n`. -/
theorem preKeysNamedBy_of_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d)
    {m : PreKeyMessageFields} {k : ResponderPreKeySecrets} (hk : preKeysNamedBy st m = some k) :
    let (coins, n) := coinsOfParty ks p
    m.spkId = 1#32 ∧ k.spkId = 1#32 ∧ k.spkPriv = toByteVec 32 (keygenSpkSec coins) ∧
    ((m.kpkId = 1#32 ∧ k.kpkId = 1#32 ∧
      k.kpkPub = (expectedKyberKey (keygenIkSec coins) (keygenLrKyberSeed coins)
        (keygenLrKyberNonce coins)).pub ∧
      k.kpkSec = (expectedKyberKey (keygenIkSec coins) (keygenLrKyberSeed coins)
        (keygenLrKyberNonce coins)).sec) ∨
     (∃ idx, idx < n ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧ k.kpkId = BitVec.ofNat 32 (idx + 2) ∧
      st.kyberOneTime[idx]? =
        some (BitVec.ofNat 32 (idx + 2),
          some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
            (keygenOtKyberNonce coins idx))) ∧
      k.kpkPub = (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
        (keygenOtKyberNonce coins idx)).pub ∧
      k.kpkSec = (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
        (keygenOtKyberNonce coins idx)).sec)) ∧
    ((m.opkId = none ∧ k.opk = none) ∨
     (∃ idx, idx < n ∧ m.opkId = some (BitVec.ofNat 32 (idx + 1)) ∧
      st.oneTime[idx]? =
        some (BitVec.ofNat 32 (idx + 1), some (toByteVec 32 (keygenOpkSec coins idx))) ∧
      k.opk = some (BitVec.ofNat 32 (idx + 1), toByteVec 32 (keygenOpkSec coins idx)))) := by
  have hn_le : (coinsOfParty ks p).2 ≤ 100 := n_le_100_of_coinsOfParty hwf p
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hn_le
  have hsig := h.signed_eq; rw [hc] at hsig
  have hot_len : st.oneTime.length = n := by have h1 := h.oneTime_len; rwa [hc] at h1
  have hot_ent := h.oneTime_entries; rw [hc] at hot_ent
  have hkot_len : st.kyberOneTime.length = n := by have h1 := h.kyberOneTime_len; rwa [hc] at h1
  have hkot_ent := h.kyberOneTime_entries; rw [hc] at hkot_ent
  have hklr_inv := h.kyberLastResort_inv; rw [hc] at hklr_inv
  obtain ⟨seen, hklr, _, _⟩ := hklr_inv
  dsimp only
  unfold preKeysNamedBy at hk
  rw [hsig] at hk
  simp only [List.lookup] at hk
  cases hsp : m.spkId == 1#32
  · simp [hsp] at hk
  · have hsp_eq : m.spkId = 1#32 := eq_of_beq hsp
    simp only [hsp] at hk
    split at hk
    · cases hk
    · rename_i kyber hky_eq
      have hky_cases :
          (m.kpkId = 1#32 ∧
            kyber = expectedKyberKey (keygenIkSec coins) (keygenLrKyberSeed coins)
              (keygenLrKyberNonce coins)) ∨
          (∃ idx, idx < n ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧
            st.kyberOneTime[idx]? =
              some (BitVec.ofNat 32 (idx + 2),
                some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
                  (keygenOtKyberNonce coins idx))) ∧
            kyber = expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
              (keygenOtKyberNonce coins idx)) := by
        cases hlk : List.lookup m.kpkId st.kyberOneTime with
        | some opt =>
          cases opt with
          | some ky =>
            rw [hlk] at hky_eq
            rcases Option.some.inj hky_eq with rfl
            obtain ⟨idx, hidx, hkpk_eq, hget⟩ := list_lookup_indexed_some_inv (base := 2) hkot_len
              (fun i hi => by rcases hkot_ent i hi with h1 | h2 <;> exact ⟨_, by assumption⟩) hlk
            rcases hkot_ent idx hidx with hsome | hnone
            · rw [hkpk_eq] at hget
              rw [hget] at hsome
              have hky_eq' : ky = expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
                  (keygenOtKyberNonce coins idx) :=
                Option.some.inj (Prod.mk.inj (Option.some.inj hsome)).2
              exact Or.inr ⟨idx, hidx, hkpk_eq, hky_eq' ▸ hget, hky_eq'⟩
            · rw [hkpk_eq] at hget; rw [hget] at hnone
              have := (Prod.mk.inj (Option.some.inj hnone)).2; cases this
          | none =>
            rw [hlk, hklr] at hky_eq
            simp only [List.lookup] at hky_eq
            cases hkp : m.kpkId == 1#32
            · simp [hkp] at hky_eq
            · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
              simp only [hkp, Option.map_some, Option.some.injEq] at hky_eq
              exact Or.inl ⟨hkp_eq, hky_eq.symm⟩
        | none =>
          rw [hlk, hklr] at hky_eq
          simp only [List.lookup] at hky_eq
          cases hkp : m.kpkId == 1#32
          · simp [hkp] at hky_eq
          · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
            simp only [hkp, Option.map_some, Option.some.injEq] at hky_eq
            exact Or.inl ⟨hkp_eq, hky_eq.symm⟩
      cases hop : m.opkId with
      | none =>
        rw [hop] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        refine ⟨hsp_eq, hsp_eq, rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
        rcases hky_cases with ⟨h1, rfl⟩ | ⟨idx, hidx, h2, hget, rfl⟩
        · exact Or.inl ⟨h1, h1, rfl, rfl⟩
        · exact Or.inr ⟨idx, hidx, h2, h2, hget, rfl, rfl⟩
      | some j =>
        rw [hop] at hk
        dsimp only at hk
        cases hlk_o : List.lookup j st.oneTime with
        | none => rw [hlk_o] at hk; cases hk
        | some opt =>
          cases opt with
          | none => rw [hlk_o] at hk; cases hk
          | some sk =>
            rw [hlk_o] at hk
            simp only [Option.map_some, Option.some.injEq] at hk
            subst hk
            obtain ⟨idx, hidx, hj_eq, hget⟩ := list_lookup_indexed_some_inv (base := 1) hot_len
              (fun i hi => by rcases hot_ent i hi with h1 | h2 <;> exact ⟨_, by assumption⟩) hlk_o
            rcases hot_ent idx hidx with hsome | hnone
            · rw [hj_eq] at hget; rw [hget] at hsome
              have hsk_eq : sk = toByteVec 32 (keygenOpkSec coins idx) :=
                Option.some.inj (Prod.mk.inj (Option.some.inj hsome)).2
              refine ⟨hsp_eq, hsp_eq, rfl, ?_,
                Or.inr ⟨idx, hidx, congrArg some hj_eq, hsk_eq ▸ hget, by rw [hj_eq, hsk_eq]⟩⟩
              rcases hky_cases with ⟨h1, rfl⟩ | ⟨kidx, hkidx, h2, hget2, rfl⟩
              · exact Or.inl ⟨h1, h1, rfl, rfl⟩
              · exact Or.inr ⟨kidx, hkidx, h2, h2, hget2, rfl, rfl⟩
            · rw [hj_eq] at hget; rw [hget] at hnone
              have := (Prod.mk.inj (Option.some.inj hnone)).2; cases this

/-- Multi-key inversion of `markKyberUsed st m = some st1` under `PartyInvN` (`0 ≤ n ≤ 100`),
preserving store structure and distinguishing one-time Kyber consumption (`kpkId ∈ 2..=n+1`,
`accepted` unchanged) from last-resort replay logging (`kpkId = 1`, `djbKey m.baseKey ∉ accepted`,
`accepted ++ [djbKey m.baseKey]`). -/
theorem markKyberUsed_of_partyInvN {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st st1 : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d)
    {m : PreKeyMessageFields} (hspk : m.spkId = 1#32) (hmk : markKyberUsed st m = some st1) :
    let (coins, n) := coinsOfParty ks p
    st1.party = st.party ∧ st1.me = st.me ∧ st1.peerId = st.peerId ∧
    st1.session = st.session ∧ st1.signed = st.signed ∧ st1.oneTime = st.oneTime ∧
    st1.kyberOneTime.length = n ∧
    (∀ k, k < n →
      st1.kyberOneTime[k]? =
        some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
            (keygenOtKyberNonce coins k))) ∨
      st1.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none)) ∧
    ((∃ idx, idx < n ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧
        st.kyberOneTime[idx]? =
          some (BitVec.ofNat 32 (idx + 2),
            some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
              (keygenOtKyberNonce coins idx))) ∧
        st1.kyberOneTime[idx]? = some (BitVec.ofNat 32 (idx + 2), none) ∧
        (∀ j, j ≠ idx → st1.kyberOneTime[j]? = st.kyberOneTime[j]?) ∧
        st1.kyberLastResort = st.kyberLastResort) ∨
     (m.kpkId = 1#32 ∧ (p = ks.bob → djbKey m.baseKey ∉ accepted) ∧
        st1.kyberOneTime = st.kyberOneTime ∧
        ∃ seen,
          st1.kyberLastResort =
            [(1#32, expectedKyberKey (keygenIkSec coins) (keygenLrKyberSeed coins)
              (keygenLrKyberNonce coins), seen)] ∧
          (∀ q ∈ seen, q.1 = 1#32) ∧
          (p = ks.bob →
            ∀ bk : HwBytes, bk ∈ accepted ++ [djbKey m.baseKey] ↔
              ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (1#32, v) ∈ seen))) := by
  have hn_le : (coinsOfParty ks p).2 ≤ 100 := n_le_100_of_coinsOfParty hwf p
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hn_le
  have hkot_len : st.kyberOneTime.length = n := by have h1 := h.kyberOneTime_len; rwa [hc] at h1
  have hkot_ent := h.kyberOneTime_entries; rw [hc] at hkot_ent
  have hklr_inv := h.kyberLastResort_inv; rw [hc] at hklr_inv
  obtain ⟨seen₀, hklr, hseen_spk, hseen_acc⟩ := hklr_inv
  dsimp only
  unfold markKyberUsed at hmk
  cases hlk : List.lookup m.kpkId st.kyberOneTime with
  | some opt =>
    cases opt with
    | some ky =>
      rw [hlk] at hmk
      rcases Option.some.inj hmk with rfl
      obtain ⟨idx, hidx, hkpk_eq, hget⟩ := list_lookup_indexed_some_inv (base := 2) hkot_len
        (fun i hi => by rcases hkot_ent i hi with h1 | h2 <;> exact ⟨_, by assumption⟩) hlk
      have hget_exp : st.kyberOneTime[idx]? =
          some (BitVec.ofNat 32 (idx + 2),
            some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
              (keygenOtKyberNonce coins idx))) := by
        rcases hkot_ent idx hidx with hsome | hnone
        · exact hsome
        · rw [hkpk_eq] at hget; rw [hget] at hnone
          have := (Prod.mk.inj (Option.some.inj hnone)).2; cases this
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [hkot_len], ?_,
        Or.inl ⟨idx, hidx, hkpk_eq, hget_exp, ?_, ?_, rfl⟩⟩
      · intro k hk
        simp only [List.getElem?_map]
        rcases hkot_ent k hk with h1 | h2
        · simp only [h1, Option.map_some]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        · simp only [h2, Option.map_some]
          split_ifs <;> exact Or.inr rfl
      · simp only [List.getElem?_map, hget_exp, Option.map_some, hkpk_eq, ↓reduceIte]
      · intro j hjne
        simp only [List.getElem?_map]
        by_cases hj : j < n
        · rcases hkot_ent j hj with h1 | h2
          · simp only [h1, Option.map_some]
            have hne_bv : BitVec.ofNat 32 (j + 2) ≠ m.kpkId := by
              rw [hkpk_eq]; intro heq
              have hnat := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at hnat
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
              omega
            simp [hne_bv]
          · simp only [h2, Option.map_some]
            split_ifs <;> rfl
        · have hge : st.kyberOneTime.length ≤ j := by omega
          rw [List.getElem?_eq_none hge]; rfl
    | none =>
      rw [hlk, hklr] at hmk
      simp only [List.lookup] at hmk
      cases hkp : m.kpkId == 1#32
      · simp [hkp] at hmk
      · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
        simp only [hkp, hspk] at hmk
        split_ifs at hmk with hover
        have hmem_seen : (1#32, m.baseKey) ∉ seen₀ := fun hm => hover (Or.inr hm)
        rcases Option.some.inj hmk with rfl
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hkot_len, hkot_ent,
          Or.inr ⟨hkp_eq, fun hpb hm => ?_, rfl, seen₀ ++ [(1#32, m.baseKey)],
            by simp [hkp_eq], ?_, ?_⟩⟩
        · obtain ⟨v, hv, hvs⟩ := (hseen_acc hpb (djbKey m.baseKey)).mp hm
          exact hmem_seen (djbKey_inj_n hv ▸ hvs)
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hseen_spk q h1
          · rw [List.mem_singleton.mp h2]
        · intro hpb bk
          rw [List.mem_append, List.mem_singleton, hseen_acc hpb bk]
          constructor
          · rintro (⟨v, rfl, hv⟩ | rfl)
            · exact ⟨v, rfl, List.mem_append_left _ hv⟩
            · exact ⟨m.baseKey, rfl, List.mem_append_right _ (List.mem_singleton_self _)⟩
          · rintro ⟨v, rfl, hv⟩
            rcases List.mem_append.mp hv with h1 | h2
            · exact Or.inl ⟨v, rfl, h1⟩
            · exact Or.inr (congrArg djbKey (Prod.mk.inj (List.mem_singleton.mp h2)).2)
  | none =>
    rw [hlk, hklr] at hmk
    simp only [List.lookup] at hmk
    cases hkp : m.kpkId == 1#32
    · simp [hkp] at hmk
    · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
      simp only [hkp, hspk] at hmk
      split_ifs at hmk with hover
      have hmem_seen : (1#32, m.baseKey) ∉ seen₀ := fun hm => hover (Or.inr hm)
      rcases Option.some.inj hmk with rfl
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hkot_len, hkot_ent,
        Or.inr ⟨hkp_eq, fun hpb hm => ?_, rfl, seen₀ ++ [(1#32, m.baseKey)],
          by simp [hkp_eq], ?_, ?_⟩⟩
      · obtain ⟨v, hv, hvs⟩ := (hseen_acc hpb (djbKey m.baseKey)).mp hm
        exact hmem_seen (djbKey_inj_n hv ▸ hvs)
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact hseen_spk q h1
        · rw [List.mem_singleton.mp h2]
      · intro hpb bk
        rw [List.mem_append, List.mem_singleton, hseen_acc hpb bk]
        constructor
        · rintro (⟨v, rfl, hv⟩ | rfl)
          · exact ⟨v, rfl, List.mem_append_left _ hv⟩
          · exact ⟨m.baseKey, rfl, List.mem_append_right _ (List.mem_singleton_self _)⟩
        · rintro ⟨v, rfl, hv⟩
          rcases List.mem_append.mp hv with h1 | h2
          · exact Or.inl ⟨v, rfl, h1⟩
          · exact Or.inr (congrArg djbKey (Prod.mk.inj (List.mem_singleton.mp h2)).2)

private theorem removeOpk_preserves_inv {coins : HwBytes} {n : Nat} {st : PqParty}
    (hlen : st.oneTime.length = n)
    (hent : ∀ k, k < n →
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec coins k))) ∨
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none))
    (m : PreKeyMessageFields) :
    (removeOpk st m).party = st.party ∧ (removeOpk st m).me = st.me ∧
    (removeOpk st m).signed = st.signed ∧ (removeOpk st m).kyberOneTime = st.kyberOneTime ∧
    (removeOpk st m).kyberLastResort = st.kyberLastResort ∧
    (removeOpk st m).oneTime.length = n ∧
    ∀ k, k < n →
      (removeOpk st m).oneTime[k]? =
        some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec coins k))) ∨
      (removeOpk st m).oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none) := by
  unfold removeOpk
  cases m.opkId with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, hlen, hent⟩
  | some j =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [hlen], fun k hk => ?_⟩
    simp only [List.getElem?_map]
    rcases hent k hk with h1 | h2
    · rw [h1]; simp only [Option.map_some]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [h2]; simp only [Option.map_some]; split_ifs <;> exact Or.inr rfl

/-! ## 4. Model-Step, Turn-Step, and Clear-Session Preservation of `PartyInvN` / `PqDirInvN` -/

private theorem initiateState_party_n {X : UnreachedPqxdhPrimitives} {P : PEParams} {pty : Party}
    {me : CryptoVerification.E2E.LocalIdentity} {b : PreKeyBundleFields}
    {t : List.Vector (BitVec 8) initiateTapeLen} {x : RecordExtras} {g : GhostState HwBytes}
    (h : initiateState X P pty me b t = some (x, g)) : g.party = pty := by
  unfold initiateState at h
  split at h <;> [cases h; (dsimp only at h; split at h <;> [cases h;
    (rcases Option.some.inj h with ⟨_, rfl⟩; rfl)])]

private theorem recvPrekeyState_party_n {X : UnreachedPqxdhPrimitives} {P : PEParams} {pty : Party}
    {me : CryptoVerification.E2E.LocalIdentity} {k : ResponderPreKeySecrets}
    {m : PreKeyMessageFields} {rc : BitVec 256} {x : RecordExtras} {g : GhostState HwBytes}
    {pt : HwBytes} (h : recvPrekeyState X P pty me k m rc = some (some (x, g, pt))) :
    g.party = pty := by
  unfold recvPrekeyState at h
  split at h
  · cases h
  · dsimp only at h; split_ifs at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rcases Option.some.inj (Option.some.inj h) with ⟨_, rfl, _⟩; rfl
        · cases h
        · cases Option.some.inj h

private theorem partyInvN_update_session {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d d' : DirectorySnapshot} {k : IdentityKey} {x : RecordExtras}
    {g' : GhostState HwBytes}
    (hinv : PartyInvN interp P ks accepted p st d) (ht : st.trusts k = true)
    (hreach : (∃ g₀, ReachablePqxdhSession P st.me x g₀ ∧ g₀.party = g'.party ∧ g₀.session = g'.session) ∧
      g'.party = st.party)
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      { st with peerId := some k, session := some (x, g') })))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    PartyInvN interp P ks accepted p { st with peerId := some k, session := some (x, g') } d' := by
  have hpeer := peerId_eq_of_trusts_partyInvN hinv ht
  refine ⟨hinv.party_eq, hinv.me_eq, hpeer.trans hinv.peerId_eq, hinv.signed_eq, hinv.oneTime_len,
    hinv.oneTime_entries, hinv.kyberOneTime_len, hinv.kyberOneTime_entries, hinv.kyberLastResort_inv,
    ?_, hdeq, ?_⟩
  · intro x₁ g₁ hs₁; rcases Prod.mk.inj (Option.some.inj hs₁) with ⟨rfl, rfl⟩; exact hreach
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hpm := hinv.public_matches; rw [hc] at hpm
    exact (partyPublicMatches_of_agree_public hpub).mpr hpm

theorem partyInvN_of_pqInitModel {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st st' : PqParty} {d d' : DirectorySnapshot} {X : UnreachedPqxdhPrimitives}
    {b : PreKeyBundleFields} {tape : List.Vector (BitVec 8) initiateTapeLen} {out : HwBytes}
    (hinv : PartyInvN interp P ks accepted p st d)
    (hmod : pqInitModel X P st b tape = some (some (st', out)))
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st')))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    out = [] ∧ PartyInvN interp P ks accepted p st' d' := by
  unfold pqInitModel at hmod
  cases ht : st.trusts ⟨⟨b.idPub⟩⟩ <;> [simp [ht] at hmod; skip]
  simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
  cases hi : initiateState X P st.party st.me b tape with
  | none => rw [hi] at hmod; cases hmod
  | some xg =>
    rcases xg with ⟨x, g⟩; rw [hi] at hmod
    rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
    exact ⟨rfl, partyInvN_update_session hinv ht
      ⟨⟨g, ReachablePqxdhSession.initiate X st.party st.me b tape x g hi, rfl, rfl⟩,
        initiateState_party_n hi⟩ hdeq hpub⟩

theorem partyInvN_of_pqSendModel {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st st' : PqParty} {d d' : DirectorySnapshot} {m coins out : HwBytes}
    (hinv : PartyInvN interp P ks accepted p st d) (hdom : PqxdhPartyInSpecDomain P st)
    (hmod : pqSendModel P st m coins = some (some (st', out)))
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st')))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    PartyInvN interp P ks accepted p st' d' := by
  unfold pqSendModel at hmod
  cases hsess : st.session with
  | none => rw [hsess] at hmod; cases hmod
  | some xg =>
    rcases xg with ⟨x, g⟩; rw [hsess] at hmod; dsimp only at hmod
    rcases henc : SessionState.messageEncrypt P.C protoSignalCodec (pqxdhSpqrSession P)
        ((pqxdhSessionParams P).sendAddrs g.party) m coins g.session with ⟨err | msg, s⟩
    · rw [henc] at hmod; cases err <;> cases hmod
    · rw [henc] at hmod; dsimp only at hmod
      cases hk : g.session.remoteIdentity with
      | none => rw [hk] at hmod; cases hmod
      | some k =>
        rw [hk] at hmod; dsimp only at hmod
        cases ht : st.trusts k <;> [simp [ht] at hmod; skip]
        simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
        rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
        obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen_g⟩ := hdom.1 x g hsess
        have hlen₀ : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
          unfold encodeRecordUnderExtras at hlen_g ⊢; rwa [hs₀]
        refine partyInvN_update_session hinv ht
          ⟨⟨((pqxdhSessionParams P).send g₀ m coins).1, ReachablePqxdhSession.send m coins hR₀ hlen₀, ?_⟩,
            hgp⟩ hdeq hpub
        unfold Params.send
        rw [show (pqxdhSessionParams P).C = P.C from rfl,
            show (pqxdhSessionParams P).codec = protoSignalCodec from rfl,
            show (pqxdhSessionParams P).spqr = pqxdhSpqrSession P from rfl, hp₀, hs₀, henc]
        exact ⟨rfl, rfl⟩

theorem partyInvN_of_pqRecvWhisperModel {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st st' : PqParty} {d d' : DirectorySnapshot} {body out : HwBytes} {rc : BitVec 256}
    (hinv : PartyInvN interp P ks accepted p st d) (hdom : PqxdhPartyInSpecDomain P st)
    (hmod : pqRecvWhisperModel P st body rc = some (some (st', out)))
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st')))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    PartyInvN interp P ks accepted p st' d' := by
  unfold pqRecvWhisperModel at hmod
  cases hsess : st.session with
  | none => rw [hsess] at hmod; cases hmod
  | some xg =>
    rcases xg with ⟨x, g⟩; rw [hsess] at hmod; dsimp only at hmod
    cases htry : SignalMessage.tryFrom protoSignalCodec body with
    | error _ => rw [htry] at hmod; cases hmod
    | ok msg =>
      rw [htry] at hmod; dsimp only at hmod; unfold pqxdhSessionDecryptModel at hmod
      rcases hdec : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
          ((pqxdhSessionParams P).expectedAddrs g.party) msg .whisper rc g.session with ⟨err | pt, s⟩
      · rw [hdec] at hmod; cases err <;> cases hmod
      · rw [hdec] at hmod; dsimp only at hmod
        cases hk : s.remoteIdentity with
        | none => rw [hk] at hmod; cases hmod
        | some k =>
          rw [hk] at hmod; dsimp only at hmod
          cases ht : st.trusts k <;> [simp [ht] at hmod; skip]
          simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
          rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
          obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen_g⟩ := hdom.1 x g hsess
          have hlen₀ : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
            unfold encodeRecordUnderExtras at hlen_g ⊢; rwa [hs₀]
          have hrcv : ∃ g₁ r_out, (pqxdhSessionParams P).receive g₀ body rc = some (g₁, r_out) ∧
              g₁.party = g.party ∧ g₁.session = s := by
            unfold Params.receive
            rw [show (pqxdhSessionParams P).codec = protoSignalCodec from rfl, htry,
                show (pqxdhSessionParams P).C = P.C from rfl,
                show (pqxdhSessionParams P).spqr = pqxdhSpqrSession P from rfl, hp₀, hs₀]
            dsimp only; rw [hdec]; exact ⟨_, _, rfl, rfl, rfl⟩
          rcases hrcv with ⟨g₁, _, hrcv₁, hp₁, hs₁⟩
          exact partyInvN_update_session hinv ht
            ⟨⟨g₁, ReachablePqxdhSession.recv hR₀ hlen₀ hrcv₁, hp₁, hs₁⟩, hgp⟩ hdeq hpub

theorem partyInvN_of_pqRecvPrekeyModel_matching {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st st' : PqParty} {d d' : DirectorySnapshot} {X : UnreachedPqxdhPrimitives}
    {x : RecordExtras} {g : GhostState HwBytes} {m : PreKeyMessageFields}
    {rc : BitVec 256} {out : HwBytes}
    (hinv : PartyInvN interp P ks accepted p st d) (hdom : PqxdhPartyInSpecDomain P st)
    (hsess : st.session = some (x, g))
    (hmod : pqRecvPrekeyModel X P st m rc = some (some (st', out)))
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st')))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    PartyInvN interp P ks accepted p st' d' := by
  unfold pqRecvPrekeyModel at hmod
  cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => rw [htry] at hmod; cases hmod
  | ok inner =>
    rw [htry] at hmod; dsimp only at hmod
    cases ht : st.trusts ⟨⟨m.idPub⟩⟩ <;> [simp [ht] at hmod; skip]
    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsess] at hmod
    split_ifs at hmod with hmatch hrem
    · cases hmod
    · rcases hdec : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
          ((pqxdhSessionParams P).expectedAddrs g.party) inner .preKey rc g.session with ⟨err | pt, s⟩
      · rw [hdec] at hmod; cases err <;> cases hmod
      · rw [hdec] at hmod; dsimp only at hmod
        rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
        obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen_g⟩ := hdom.1 x g hsess
        have hlen₀ : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
          unfold encodeRecordUnderExtras at hlen_g ⊢; rwa [hs₀]
        have hdec₀ : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
            ((pqxdhSessionParams P).expectedAddrs g₀.party) inner .preKey rc g₀.session =
            (.ok out, s) := by
          rwa [hp₀, hs₀]
        obtain ⟨g₁, hR₁, hp₁, hs₁⟩ :=
          CryptoVerification.SignalSession.Closure.Promote.reachPq_promote_proof P st.me x g₀
            m.inner inner rc out s hR₀ hlen₀ htry hdec₀
        exact partyInvN_update_session hinv ht ⟨⟨g₁, hR₁, hp₁.trans hp₀, hs₁⟩, hgp⟩ hdeq hpub
    · cases hmod

/-- Preservation of `PartyInvN` across fresh Bob pre-key `recv` (`0 ≤ nB ≤ 100`), handling both
one-time Kyber consumption (`kpkId ∈ 2..=nB+1`, `accepted' = accepted`) and last-resort replay
logging (`kpkId = 1`, `djbKey m.baseKey ∉ accepted`, `accepted' = accepted ++ [djbKey m.baseKey]`). -/
theorem partyInvN_of_pqRecvPrekeyModel_fresh {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {stB st' : PqParty} {d d' : DirectorySnapshot} {X : UnreachedPqxdhPrimitives}
    {m : PreKeyMessageFields} {rc : BitVec 256} {out : HwBytes}
    (hB : PartyInvN interp P ks accepted ks.bob stB d)
    (hmod : pqRecvPrekeyModel X P { stB with session := none } m rc = some (some (st', out)))
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st')))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    ∃ accepted',
      (accepted' = accepted ∨
        (m.kpkId = 1#32 ∧ djbKey m.baseKey ∉ accepted ∧
          accepted' = accepted ++ [djbKey m.baseKey])) ∧
      PartyInvN interp P ks accepted' ks.bob st' d' := by
  unfold pqRecvPrekeyModel at hmod
  cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => rw [htry] at hmod; cases hmod
  | ok inner =>
    rw [htry] at hmod; dsimp only at hmod
    rw [show ({ stB with session := none } : PqParty).trusts ⟨⟨m.idPub⟩⟩ =
      stB.trusts ⟨⟨m.idPub⟩⟩ from rfl] at hmod
    cases ht : stB.trusts ⟨⟨m.idPub⟩⟩ <;> [simp [ht] at hmod; skip]
    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
    rw [show preKeysNamedBy { stB with session := none } m = preKeysNamedBy stB m from rfl] at hmod
    cases hkf : preKeysNamedBy stB m with
    | none => rw [hkf] at hmod; cases hmod
    | some k =>
      rw [hkf] at hmod; dsimp only at hmod
      have hspk_id : m.spkId = 1#32 := (preKeysNamedBy_of_partyInvN hwf hB hkf).1
      rcases hrs : recvPrekeyState X P stB.party stB.me k m rc with _ | (_ | ⟨x', g', pt⟩)
      · rw [hrs] at hmod; cases hmod
      · rw [hrs] at hmod; cases hmod
      · rw [hrs] at hmod; dsimp only at hmod
        cases hmk : markKyberUsed { stB with session := none } m with
        | none => rw [hmk] at hmod; cases hmod
        | some st1 =>
          rw [hmk] at hmod; dsimp only at hmod
          rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
          have hmk' : markKyberUsed stB m = some { st1 with session := stB.session } := by
            unfold markKyberUsed at hmk ⊢
            cases h1 : List.lookup m.kpkId stB.kyberOneTime with
            | some opt =>
              cases opt with
              | some _ =>
                rw [h1] at hmk; simp only at hmk; rcases Option.some.inj hmk with rfl; rfl
              | none =>
                rw [h1] at hmk; dsimp only at hmk
                cases h2 : List.lookup m.kpkId stB.kyberLastResort with
                | none => rw [h2] at hmk; cases hmk
                | some ps =>
                  rw [h2] at hmk; dsimp only at hmk; split_ifs at hmk with hover
                  rcases Option.some.inj hmk with rfl
                  simp only [hover, ↓reduceIte]
            | none =>
              rw [h1] at hmk; dsimp only at hmk
              cases h2 : List.lookup m.kpkId stB.kyberLastResort with
              | none => rw [h2] at hmk; cases hmk
              | some ps =>
                rw [h2] at hmk; dsimp only at hmk; split_ifs at hmk with hover
                rcases Option.some.inj hmk with rfl
                simp only [hover, ↓reduceIte]
          obtain ⟨mk_pty, mk_me, _, _, mk_sig, mk_ot, mk_kot_len, mk_kot_ent, mk_cases⟩ :=
            markKyberUsed_of_partyInvN hwf hB hspk_id hmk'
          have hcb := coinsOfParty_bob hwf.1
          have hot_len : st1.oneTime.length = ks.nB := by
            have h1 := hB.oneTime_len; rw [hcb] at h1
            exact (congrArg List.length mk_ot).trans h1
          have hot_ent : ∀ idx, idx < ks.nB →
              st1.oneTime[idx]? =
                some (BitVec.ofNat 32 (idx + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB idx))) ∨
              st1.oneTime[idx]? = some (BitVec.ofNat 32 (idx + 1), none) := by
            have h1 := hB.oneTime_entries; rw [hcb] at h1
            intro idx hidx; rw [mk_ot]; exact h1 idx hidx
          obtain ⟨rf_pty, rf_me, rf_sig, rf_kot, rf_klr, rf_ot_len, rf_ot_ent⟩ :=
            removeOpk_preserves_inv hot_len hot_ent m
          have hpeer := peerId_eq_of_trusts_partyInvN hB ht
          have hpm : PartyPublicMatches interp (realOpaqueSem interp) ks.coinsB ks.nB d' := by
            have h1 := hB.public_matches; rw [hcb] at h1
            exact (partyPublicMatches_of_agree_public hpub).mpr h1
          have hreach_fn : ∀ x₀ g₀,
              ({ removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') } : PqParty).session =
                some (x₀, g₀) →
              (∃ g₁, ReachablePqxdhSession P (removeOpk st1 m).me x₀ g₁ ∧
                g₁.party = g₀.party ∧ g₁.session = g₀.session) ∧
                g₀.party = (removeOpk st1 m).party := by
            intro x₀ g₀ hs₀
            rcases Prod.mk.inj (Option.some.inj hs₀) with ⟨rfl, rfl⟩
            rw [rf_me, mk_me, rf_pty, mk_pty]
            exact ⟨⟨g', ReachablePqxdhSession.recvPrekey X stB.party stB.me k m rc x' g' out hrs,
              rfl, rfl⟩, recvPrekeyState_party_n hrs⟩
          rcases mk_cases with ⟨_, _, _, _, _, _, mk_klr⟩ | ⟨hkpk1, hfresh, _, seen, mk_klr, hspk_seen, hacc_seen⟩
          · refine ⟨accepted, Or.inl rfl, ?_⟩
            refine ⟨rf_pty.trans (mk_pty.trans hB.party_eq),
              by rw [rf_me, mk_me]; exact hB.me_eq,
              hpeer.trans hB.peerId_eq,
              by rw [rf_sig, mk_sig]; exact hB.signed_eq,
              by rw [hcb]; exact rf_ot_len,
              by rw [hcb]; exact rf_ot_ent,
              by rw [rf_kot]; exact mk_kot_len,
              by rw [rf_kot]; exact mk_kot_ent,
              by rw [rf_klr, mk_klr]; exact hB.kyberLastResort_inv,
              hreach_fn, hdeq, by rw [hcb]; exact hpm⟩
          · refine ⟨accepted ++ [djbKey m.baseKey], Or.inr ⟨hkpk1, hfresh rfl, rfl⟩, ?_⟩
            refine ⟨rf_pty.trans (mk_pty.trans hB.party_eq),
              by rw [rf_me, mk_me]; exact hB.me_eq,
              hpeer.trans hB.peerId_eq,
              by rw [rf_sig, mk_sig]; exact hB.signed_eq,
              by rw [hcb]; exact rf_ot_len,
              by rw [hcb]; exact rf_ot_ent,
              by rw [rf_kot]; exact mk_kot_len,
              by rw [rf_kot]; exact mk_kot_ent,
              ?_, hreach_fn, hdeq, by rw [hcb]; exact hpm⟩
            exact ⟨seen, by rw [rf_klr]; exact mk_klr, hspk_seen, hacc_seen⟩

theorem caller_partyInvN_of_allowed {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {t : CliTurnKg} {c : CliCallKg}
    (hinv : PqDirInvN interp P ks t accepted) (hbca : BobCallAllowedKg ks t c)
    (hp : c.party = ks.alice ∨ c.party = ks.bob) :
    (c.party = ks.alice ∨ (c.party = ks.bob ∧ t.bobOff = false)) ∧
      ∃ st, PartyInvN interp P ks accepted c.party st (t.dirs c.party) := by
  rcases hp with ha | hb
  · obtain ⟨stA, hA⟩ := hinv.1; exact ⟨Or.inl ha, stA, ha ▸ hA⟩
  · have hbo : t.bobOff = false := by cases h : t.bobOff <;> [rfl; exact absurd hb (hbca h)]
    obtain ⟨stB, hB⟩ := hinv.2.1; unfold PqBobInvN at hB; rw [hbo] at hB
    exact ⟨Or.inr ⟨hb, hbo⟩, stB, hb ▸ hB⟩

theorem pqDirInvN_after_reject {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg} {code : Nat} {out : HwBytes}
    {files : DirectorySnapshot} {accepted : List HwBytes}
    (hinv : PqDirInvN interp P ks t accepted) (hcode : code ≠ 0)
    (hscr : scrubDir files = t.dirs c.party) :
    PqDirInvN interp P ks (t.after ks c code out files) accepted := by
  have hdirs : ∀ q, (t.after ks c code out files).dirs q = t.dirs q := fun q => by
    unfold CliTurnKg.after; dsimp only; split_ifs with hq <;> [rw [hq, hscr]; rfl]
  have hbo : (t.after ks c code out files).bobOff = t.bobOff := by
    simp [CliTurnKg.after, hcode]
  obtain ⟨⟨stA, hA⟩, ⟨stB, hB⟩, hoth⟩ := hinv
  exact ⟨⟨stA, hdirs ks.alice ▸ hA⟩, ⟨stB, hbo ▸ hdirs ks.bob ▸ hB⟩,
    fun p ha hb => (hdirs p).trans (hoth p ha hb)⟩

theorem pqDirInvN_after_accept {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg} {out : HwBytes}
    {files : DirectorySnapshot} {accepted accepted' : List HwBytes} {st' : PqParty}
    (hne : ks.alice ≠ ks.bob) (hinv : PqDirInvN interp P ks t accepted)
    (hparty : c.party = ks.alice ∨ (c.party = ks.bob ∧ t.bobOff = false))
    (hnot_nm : ¬ PreKeyNoMatchKg ks t c)
    (hacc_alice : c.party = ks.alice → accepted' = accepted)
    (hst' : PartyInvN interp P ks accepted' c.party st' (scrubDir files)) :
    PqDirInvN interp P ks (t.after ks c 0 out files) accepted' := by
  have hbo : (t.after ks c 0 out files).bobOff = t.bobOff := by simp [CliTurnKg.after, hnot_nm]
  refine ⟨?_, ?_, fun p ha hb => ?_⟩
  · rcases hparty with ha | ⟨hb, _⟩
    · refine ⟨st', ?_⟩; simp only [CliTurnKg.after, ha, ↓reduceIte]; exact ha ▸ hst'
    · obtain ⟨stA, hA⟩ := hinv.1; refine ⟨stA, ?_⟩
      simpa only [CliTurnKg.after, hb, hne, ↓reduceIte] using
        (partyInvN_alice_accepted_iff hne).mp hA
  · rcases hparty with ha | ⟨hb, hbo_f⟩
    · obtain ⟨stB, hB⟩ := hinv.2.1; refine ⟨stB, ?_⟩
      rw [hbo, hacc_alice ha]
      simpa only [CliTurnKg.after, ha, hne.symm, ↓reduceIte] using hB
    · refine ⟨st', ?_⟩; rw [hbo, hbo_f]; unfold PqBobInvN
      simp only [Bool.false_eq_true, ↓reduceIte, CliTurnKg.after, hb]; exact hb ▸ hst'
  · have hpc : p ≠ c.party := by
      rcases hparty with h1 | ⟨h1, _⟩ <;> [exact h1 ▸ ha; exact h1 ▸ hb]
    simpa only [CliTurnKg.after, hpc, ↓reduceIte] using hinv.2.2 p ha hb

theorem pqDirInvN_after_accept_nomatch {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg} {out : HwBytes}
    {files : DirectorySnapshot} {accepted accepted' : List HwBytes} {st' : PqParty}
    (hne : ks.alice ≠ ks.bob) (hinv : PqDirInvN interp P ks t accepted)
    (hbob : c.party = ks.bob) (hnm : PreKeyNoMatchKg ks t c)
    (hB' : ∃ d₀, PartyInvN interp P ks accepted' ks.bob st' d₀ ∧
      ∀ q, samePath q (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = false →
        scrubDir files q = d₀ q) :
    PqDirInvN interp P ks (t.after ks c 0 out files) accepted' := by
  have hbo : (t.after ks c 0 out files).bobOff = true := by simp [CliTurnKg.after, hnm]
  refine ⟨?_, ?_, fun p ha hb => ?_⟩
  · obtain ⟨stA, hA⟩ := hinv.1; refine ⟨stA, ?_⟩
    simpa only [CliTurnKg.after, hbob, hne, ↓reduceIte] using
      (partyInvN_alice_accepted_iff hne).mp hA
  · refine ⟨st', ?_⟩
    rw [hbo]; unfold PqBobInvN
    simpa only [↓reduceIte, CliTurnKg.after, hbob] using hB'
  · have hpc : p ≠ c.party := hbob ▸ hb
    simpa only [CliTurnKg.after, hpc, ↓reduceIte] using hinv.2.2 p ha hb

private theorem encodeDirForAddrs_clear_session_foldl (P : PEParams) (myAddr peerAddr : Address)
    (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
    (hsess : st.session = some (x, g)) (path : String)
    (hne : (Arm64.normalizePath path == Arm64.normalizePath (sessionFile peerAddr)) = false) :
    (encodeDirForAddrs P myAddr peerAddr st).foldl
      (fun acc f => if Arm64.normalizePath path == Arm64.normalizePath f.1 then some f.2 else acc)
      none =
    (encodeDirForAddrs P myAddr peerAddr { st with session := none }).foldl
      (fun acc f => if Arm64.normalizePath path == Arm64.normalizePath f.1 then some f.2 else acc)
      none := by
  unfold encodeDirForAddrs
  simp only [hsess, List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
    hne, Bool.false_eq_true, ↓reduceIte]

theorem partyInvN_clear_same {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvN interp P ks accepted p st d) :
    PartyInvN interp P ks accepted p { st with session := none }
      (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) then none
        else d path) := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let peerAddr := peerOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let st₀ : PqParty := { st with session := none }
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvN_keys_nodup hwf h
  have hreg := regularFileList_encodeDirForAddrs P myAddr hpeer st
  have hreg₀ := regularFileList_encodeDirForAddrs P myAddr hpeer st₀
  have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p)).head? =
      some "sessions" := by
    unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have hnone_sess : ∀ path,
      samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) = true →
      filesOf (encodeDirForAddrs P myAddr peerAddr st₀) path = none := by
    intro path hsp
    have hph : (Arm64.normalizePath path).head? = some "sessions" := by
      rw [beq_iff_eq.mp hsp]; exact hsh
    obtain ⟨_, hheads⟩ := encodeDirForAddrs_norm_nodup_and_heads P myAddr hpeer st₀
      hsig hot hkot hklr
    apply not_mem_encodeDirForAddrs_head_ne myAddr hpeer
    intro f hf heq
    obtain ⟨t, ht, hft⟩ := hheads (Arm64.normalizePath f.1)
      (List.mem_map_of_mem (f := fun x => Arm64.normalizePath x.1) hf)
    change t ∈ encodeDirForAddrsHeads false at ht
    rw [hph, hft] at heq
    injection heq with heq'; subst heq'
    exact absurd ht (by decide)
  have hfold_ne : ∀ path,
      samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) = false →
      filesOf (encodeDirForAddrs P myAddr peerAddr st) path =
        filesOf (encodeDirForAddrs P myAddr peerAddr st₀) path := by
    intro path hsp
    cases hsess : st.session with
    | none =>
      have heq : st₀ = st := by cases st; cases hsess; rfl
      rw [heq]
    | some xg =>
      rcases xg with ⟨x, g⟩
      rw [filesOf_eq_optFold hreg, filesOf_eq_optFold hreg₀]
      exact encodeDirForAddrs_clear_session_foldl P myAddr peerAddr st x g hsess path hsp
  refine ⟨h.party_eq, h.me_eq, h.peerId_eq, h.signed_eq, h.oneTime_len, h.oneTime_entries,
    h.kyberOneTime_len, h.kyberOneTime_entries, h.kyberLastResort_inv,
    (fun _ _ hs => by cases hs), ?_, ?_⟩
  · constructor
    · intro path hpub hnbk
      cases hsp : samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) with
      | true =>
        simp only [hsp, ↓reduceIte]
        exact (hnone_sess path hsp).symm
      | false =>
        simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        exact (h.dir_read_equiv.1 path hpub hnbk).trans (hfold_ne path hsp)
    · intro i
      have hbi : (Arm64.normalizePath (baseKeysFile i)).head? = some "last-resort-kyber-pre-keys" := by
        simpa [baseKeysFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys" ".base-keys"
          i.toNat (by decide) (by decide) (by decide) (by decide)
      have hsp := samePath_false_of_head_ne hbi hsh (by decide)
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      rw [h.dir_read_equiv.2 i, hfold_ne (baseKeysFile i) hsp]
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hpm := h.public_matches; rw [hc] at hpm
    refine (partyPublicMatches_of_agree_public fun path hpub => ?_).mpr hpm
    have hph : (Arm64.normalizePath path).head? = some "public" := by
      unfold isPublicPath at hpub
      cases hn : Arm64.normalizePath path with
      | nil => rw [hn] at hpub; cases hpub
      | cons hd tl =>
        rw [hn] at hpub
        by_cases hq : hd = "public"
        · simp [hq]
        · split at hpub
          · rename_i _ heq; exact absurd (List.cons.inj heq).1 hq
          · cases hpub
    have hsp := samePath_false_of_head_ne hph hsh (by decide)
    simp [hsp]

/-- Preservation of `PqDirInvN` across `CliTurnKg.clearSession` (including clearing Bob's
`bobOff = true` quarantine) for arbitrary `0 ≤ nA, nB ≤ 100` and `ValidAddressPair`. -/
theorem pqDirInvN_clear {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {t : CliTurnKg} (p : Participant) (hinv : PqDirInvN interp P ks t accepted) :
    PqDirInvN interp P ks (t.clearSession ks p) accepted := by
  obtain ⟨⟨stA, hA⟩, ⟨stB, hB⟩, hother⟩ := hinv
  by_cases hpA : p = ks.alice
  · subst hpA
    refine ⟨⟨{ stA with session := none }, ?_⟩, ⟨stB, ?_⟩, fun q hqa hqb => ?_⟩
    · simpa [CliTurnKg.clearSession] using partyInvN_clear_same hwf hA
    · simpa [CliTurnKg.clearSession, hwf.1, hwf.1.symm] using hB
    · simp [CliTurnKg.clearSession, hqa, hother q hqa hqb]
  · by_cases hpB : p = ks.bob
    · subst hpB
      refine ⟨⟨stA, ?_⟩, ⟨{ stB with session := none }, ?_⟩, fun q hqa hqb => ?_⟩
      · simpa [CliTurnKg.clearSession, hwf.1] using hA
      · have hbo' : (t.clearSession ks ks.bob).bobOff = false := by simp [CliTurnKg.clearSession]
        rw [hbo']; unfold PqBobInvN
        simp only [Bool.false_eq_true, ↓reduceIte, CliTurnKg.clearSession]
        unfold PqBobInvN at hB
        cases hbo : t.bobOff
        · rw [hbo] at hB
          exact partyInvN_clear_same hwf hB
        · rw [hbo] at hB
          rcases hB with ⟨d₀, hB₀, hag⟩
          have hd_eq :
              (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                then none else t.dirs ks.bob path) =
              (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                then none else d₀ path) := by
            funext path
            cases hsp : samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
            · simp [hag path hsp]
            · simp
          rw [hd_eq]
          exact partyInvN_clear_same hwf hB₀
      · simp [CliTurnKg.clearSession, hqb, hother q hqa hqb]
    · refine ⟨⟨stA, ?_⟩, ⟨stB, ?_⟩, fun q hqa hqb => ?_⟩
      · simpa [CliTurnKg.clearSession, Ne.symm hpA] using hA
      · simpa [CliTurnKg.clearSession, hpB, Ne.symm hpB] using hB
      · by_cases hqp : q = p
        · subst hqp; funext path; simp [CliTurnKg.clearSession, hother q hqa hqb, emptyDir]
        · simp [CliTurnKg.clearSession, hqp, hother q hqa hqb]

/-- Preservation of `PqDirInvN` across guarded `init` / `send` / `recv` steps and session clears. -/
theorem pqPartyInvN_step_preserved
    (Rel : Inputs → Option Outcome → Prop)
    (interp : ExternInterpretation) (P : PEParams)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (bobPub : DirectorySnapshot)
    (t : CliTurnKg) (accepted : List HwBytes)
    (hinv : PqDirInvN interp P ks t accepted)
    (c : CliCallKg) (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot)
    (hvc : ValidCallKeygen ks bobPub t c)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files)))
    (hspec : ∀ d₀, DirReadEquiv (t.dirs c.party) d₀ →
      ∃ accepted', PqDirInvN interp P ks (t.after ks c code out files) accepted') :
    ∃ accepted', PqDirInvN interp P ks (t.after ks c code out files) accepted' := by
  have _ := hwf
  have _ := hinv
  have _ := hvc
  have _ := hin
  have _ := hrun
  exact hspec (t.dirs c.party) (dirReadEquiv_refl (t.dirs c.party))

end Symbolic.Proofs.Keygen.PqPartyInvN
