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

theorem partyTagOf_bob {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    partyTagOf ks ks.bob = .B := by
  simp [partyTagOf, hne.symm]

theorem coinsOfParty_bob {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    coinsOfParty ks ks.bob = (ks.coinsB, ks.nB) := by
  simp [coinsOfParty, hne.symm]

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


/-! ## 2. `PartyInvN` Projections (`PqxdhPartyInSpecDomain`) -/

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


/-! ## 3. Multi-Key Store Inversions (`preKeysNamedBy`, `markKyberUsed`) -/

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
        rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | (_ | ky)
        · (rw [hlk, hklr] at hky_eq; simp only [List.lookup] at hky_eq
           cases hkp : m.kpkId == 1#32
           · simp [hkp] at hky_eq
           · simp only [hkp, Option.map_some, Option.some.injEq] at hky_eq
             exact Or.inl ⟨eq_of_beq hkp, hky_eq.symm⟩)
        · (rw [hlk, hklr] at hky_eq; simp only [List.lookup] at hky_eq
           cases hkp : m.kpkId == 1#32
           · simp [hkp] at hky_eq
           · simp only [hkp, Option.map_some, Option.some.injEq] at hky_eq
             exact Or.inl ⟨eq_of_beq hkp, hky_eq.symm⟩)
        · rw [hlk] at hky_eq
          rcases Option.some.inj hky_eq with rfl
          obtain ⟨idx, hidx, hkpk_eq, hget⟩ := list_lookup_indexed_some_inv (base := 2) hkot_len
            (fun i hi => by rcases hkot_ent i hi with h1 | h2 <;> exact ⟨_, by assumption⟩) hlk
          rcases hkot_ent idx hidx with hsome | hnone
          · rw [hkpk_eq] at hget; rw [hget] at hsome
            have hky_eq' : ky = expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins idx)
                (keygenOtKyberNonce coins idx) :=
              Option.some.inj (Prod.mk.inj (Option.some.inj hsome)).2
            exact Or.inr ⟨idx, hidx, hkpk_eq, hky_eq' ▸ hget, hky_eq'⟩
          · rw [hkpk_eq] at hget; rw [hget] at hnone
            have := (Prod.mk.inj (Option.some.inj hnone)).2; cases this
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
  rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | (_ | ky)
  · (rw [hlk, hklr] at hmk; simp only [List.lookup] at hmk
     cases hkp : m.kpkId == 1#32
     · simp [hkp] at hmk
     · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
       simp only [hkp, hspk] at hmk; split_ifs at hmk with hover
       have hmem_seen : (1#32, m.baseKey) ∉ seen₀ := fun hm => hover (Or.inr hm)
       rcases Option.some.inj hmk with rfl
       refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hkot_len, hkot_ent,
         Or.inr ⟨hkp_eq, fun hpb hm => ?_, rfl, seen₀ ++ [(1#32, m.baseKey)], by simp [hkp_eq], ?_, ?_⟩⟩
       · obtain ⟨v, hv, hvs⟩ := (hseen_acc hpb (djbKey m.baseKey)).mp hm
         exact hmem_seen (djbKey_inj_n hv ▸ hvs)
       · intro q hq; rcases List.mem_append.mp hq with h1 | h2
         · exact hseen_spk q h1
         · rw [List.mem_singleton.mp h2]
       · intro hpb bk; rw [List.mem_append, List.mem_singleton, hseen_acc hpb bk]
         exact ⟨fun h => h.elim (fun ⟨v, heq, hv⟩ => ⟨v, heq, List.mem_append_left _ hv⟩)
             (fun heq => ⟨m.baseKey, heq, List.mem_append_right _ (List.mem_singleton_self _)⟩),
           fun ⟨v, heq, hv⟩ => (List.mem_append.mp hv).elim (fun h1 => .inl ⟨v, heq, h1⟩)
             (fun h2 => .inr (heq.trans (congrArg djbKey (Prod.mk.inj (List.mem_singleton.mp h2)).2)))⟩)
  · (rw [hlk, hklr] at hmk; simp only [List.lookup] at hmk
     cases hkp : m.kpkId == 1#32
     · simp [hkp] at hmk
     · have hkp_eq : m.kpkId = 1#32 := eq_of_beq hkp
       simp only [hkp, hspk] at hmk; split_ifs at hmk with hover
       have hmem_seen : (1#32, m.baseKey) ∉ seen₀ := fun hm => hover (Or.inr hm)
       rcases Option.some.inj hmk with rfl
       refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hkot_len, hkot_ent,
         Or.inr ⟨hkp_eq, fun hpb hm => ?_, rfl, seen₀ ++ [(1#32, m.baseKey)], by simp [hkp_eq], ?_, ?_⟩⟩
       · obtain ⟨v, hv, hvs⟩ := (hseen_acc hpb (djbKey m.baseKey)).mp hm
         exact hmem_seen (djbKey_inj_n hv ▸ hvs)
       · intro q hq; rcases List.mem_append.mp hq with h1 | h2
         · exact hseen_spk q h1
         · rw [List.mem_singleton.mp h2]
       · intro hpb bk; rw [List.mem_append, List.mem_singleton, hseen_acc hpb bk]
         exact ⟨fun h => h.elim (fun ⟨v, heq, hv⟩ => ⟨v, heq, List.mem_append_left _ hv⟩)
             (fun heq => ⟨m.baseKey, heq, List.mem_append_right _ (List.mem_singleton_self _)⟩),
           fun ⟨v, heq, hv⟩ => (List.mem_append.mp hv).elim (fun h1 => .inl ⟨v, heq, h1⟩)
             (fun h2 => .inr (heq.trans (congrArg djbKey (Prod.mk.inj (List.mem_singleton.mp h2)).2)))⟩)
  · rw [hlk] at hmk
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


end Symbolic.Proofs.Keygen.PqPartyInvN
