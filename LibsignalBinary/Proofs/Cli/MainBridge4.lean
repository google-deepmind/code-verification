/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge3b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap

/-!
# CLI Pre-Key Commit, `CliProtocolPureLaws`, & `coinsTapePad` Invariance (`Cli.MainBridge4`)

Proves `noMatchRecordBytes_length_le{,_for}`, `commit_prekey_recv_fsView{,_for}`,
`prostVarint_eq_encodeVarint`, `ReachablePqxdhSession{,For}` step preservation across
`messageEncrypt` and `tryDecryptFromRecord`, `CliProtocolPureLaws{,For}` (+ `.toLegacy`),
`coinsTapePad` 64-byte tape invariance, and `sendPanicsB_eq_sendPanicsPureB`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge4

open Arm64
open Arm64.Process (bytesOfString initFsState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  Crypto ShaCompress MessageType PublicKey IdentityKey SignalMessage RatchetState
  OutgoingTripleRatchet TripleRatchet SessionState GhostState Mut rootCreateChain
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (encodeKey encodeVarint encodeVarintAux protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem spqrDeps spqrHkdfWith send sendAfterStates recv messageKeyToSalt?
  sendPanicsB sendPanicsPureB KEY_GENERATION_SEED_SIZE SHARED_SECRET_SIZE
)
open CryptoVerification.E2E (
  PEParams PreKeyMessageFields LocalIdentity RecordExtras ReachablePqxdhSession
  pqxdhSpqrSession pqxdhSessionParams partyAddressName encodeRecordUnderExtras encStateUnderExtras lenField
)
open CryptoVerification.SignalSession (
  Address PqKyberKey PqParty PqxdhPartyInSpecDomain realCrypto realPqxdhPrims realPEParams
  fileCapBytes cliProcessInputs fsView sessionFile baseKeysFile oneTimePreKeyFile
  oneTimeKyberPreKeyFile lastResortKyberPreKeyFile partyAddress oneTimeRecordBytes
  kyberRecordBytes baseKeysBytes encodeDir pqInputs markKyberUsed removeOpk filesOf
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (SenderChainClamped)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes StoresState)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (baseKeysSuffixBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (bytesToVector?_eq_some_of_length)
open LibsignalBinary.Proofs.Cli.MainExecDefs (CommitStoresValid commitStoresEntries)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf noMatchRecordBytes)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidAddressPair addrOfParty pqxdhSessionParamsFor ReachablePqxdhSessionFor
  encodeDirFor pqInputsFor PqxdhPartyInSpecDomainFor
  validAddressPair_partyAddress addrOfParty_partyAddress
  reachablePqxdhSessionFor_partyAddress_iff encodeDirFor_partyAddress
  pqInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (revLookup revLookup_append)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  u32_toString_inj validStoreKey_decimal_u32 validStoreKey_baseKeys_u32
  normalizePath_encodeDir_paths revLookup_sec_ne revLookup_map_nodup revLookup_klr_nodup
  baseKeysBytes_length validCliAddress_of_pair reachPqFor_encodeRecordX_length_le_1209331
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (reachPqFor_encodeRecord_le_1209331_of_eq)
open LibsignalBinary.Proofs.Cli.MainBridge3b (
  encOtList encKotList encKlrList norm_store_paths_for commit_stores_core_for
)

/-! ## 1. `noMatchRecordBytes_length_le` & `commit_prekey_recv_fsView` -/

theorem varintAux_len_le : ∀ (n : Nat) (v : BitVec 64), (encodeVarintAux n v).length ≤ n
  | 0, _ => Nat.zero_le _
  | n + 1, v => by
    unfold encodeVarintAux
    by_cases hv : v.toNat < 128
    · simp [hv]
    · simp only [hv, ↓reduceIte, List.length_cons]
      have := varintAux_len_le n (v >>> 7); omega

theorem noMatchRecordBytes_length_le_for {W : PEParams} {aA aB : Address} {me : LocalIdentity}
    {x x' : RecordExtras} {g₀ g g₀' g' : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hsess : g₀.session = g.session)
    (hR' : ReachablePqxdhSessionFor W aA aB me x' g₀') (hsess' : g₀'.session = g'.session) :
    (noMatchRecordBytes x g x' g').length ≤ 2418680 ∧
    (noMatchRecordBytes x g x' g').length ≤ 2 * FILE_CAP ∧
    (noMatchRecordBytes x g x' g').length ≤ FS_SAFE_MAX_FILESIZE := by
  have h1 := reachPqFor_encodeRecord_le_1209331_of_eq hR' hsess'
  have h2_full := reachPqFor_encodeRecordX_length_le_1209331 hR
  unfold noMatchRecordBytes
  set s_clr : SessionState (List (BitVec 8)) := { g.session with pendingPreKey := false }
  have hclr_le : (encStateUnderExtras x s_clr).length ≤ (encStateUnderExtras x g₀.session).length := by
    dsimp only [s_clr]; rw [← hsess]; unfold encStateUnderExtras
    by_cases hp : g₀.session.pendingPreKey
    · simp only [hp, ↓reduceIte, Bool.false_eq_true]
      unfold CryptoVerification.E2E.msgField
      simp only [List.length_append, List.length_nil]; omega
    · simp [hp]
  have hfull_ge : (encStateUnderExtras x g₀.session).length ≤
      (encodeRecordUnderExtras (fun _ => x) g₀).length := by
    unfold encodeRecordUnderExtras CryptoVerification.E2E.msgField lenField
    dsimp only; simp only [List.length_append]; omega
  have hlen_f : (lenField 2 (encStateUnderExtras x s_clr)).length ≤
      11 + (encStateUnderExtras x s_clr).length := by
    unfold lenField
    have hk : encodeKey 2 .lengthDelimited = [18#8] := rfl
    have hv := varintAux_len_le 10 (BitVec.ofNat 64 (encStateUnderExtras x s_clr).length)
    unfold encodeVarint; rw [hk]; simp only [List.length_append, List.length_singleton]; omega
  have htot : (encodeRecordUnderExtras (fun _ => x') g' ++
      lenField 2 (encStateUnderExtras x s_clr)).length ≤ 2418680 := by
    rw [List.length_append]; omega
  exact ⟨htot, by unfold FILE_CAP; omega, by unfold FS_SAFE_MAX_FILESIZE; omega⟩

theorem noMatchRecordBytes_length_le {W : PEParams} {me : LocalIdentity}
    {x x' : RecordExtras} {g₀ g g₀' g' : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSession W me x g₀) (hsess : g₀.session = g.session)
    (hR' : ReachablePqxdhSession W me x' g₀') (hsess' : g₀'.session = g'.session) :
    (noMatchRecordBytes x g x' g').length ≤ 2418680 ∧
    (noMatchRecordBytes x g x' g').length ≤ 2 * FILE_CAP ∧
    (noMatchRecordBytes x g x' g').length ≤ FS_SAFE_MAX_FILESIZE :=
  noMatchRecordBytes_length_le_for (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hsess
    (reachablePqxdhSessionFor_partyAddress_iff.mpr hR') hsess'

private theorem map_fst_upd {α : Type} (j : BitVec 32) (f : α → α) :
    ∀ xs : List (BitVec 32 × α), (xs.map fun (i, v) => if i = j then (i, f v) else (i, v)).map (·.1) = xs.map (·.1)
  | [] => rfl
  | (i, v) :: rest => by simp only [List.map_cons, map_fst_upd j f rest]; by_cases h : i = j <;> simp [h]

private theorem map_fst_klr_upd (j : BitVec 32)
    (s' : List (BitVec 32 × List.Vector (BitVec 8) 32) → List (BitVec 32 × List.Vector (BitVec 8) 32)) :
    ∀ xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)),
      (xs.map fun (i, k, s) => if i = j then (i, k, s' s) else (i, k, s)).map (·.1) = xs.map (·.1)
  | [] => rfl
  | (i, k, s) :: rest => by simp only [List.map_cons, map_fst_klr_upd j s' rest]; by_cases h : i = j <;> simp [h]

private theorem lookup_map_upd {α : Type} (j : BitVec 32) (v' : α) :
    ∀ (xs : List (BitVec 32 × α)) {v₀ : α}, List.lookup j xs = some v₀ →
      List.lookup j (xs.map fun (i, v) => if i = j then (i, v') else (i, v)) = some v'
  | [], _, h => by cases h
  | (i, v) :: rest, _, h => by
    rw [List.map_cons]; by_cases hij : j = i
    · subst hij; simp
    · rw [List.lookup_cons, beq_false_of_ne hij] at h
      simp only [Ne.symm hij, ↓reduceIte, List.lookup_cons, beq_false_of_ne hij]; exact lookup_map_upd j v' rest h

private theorem revLookup_map_upd_ne {α : Type} (fn : BitVec 32 → String)
    (val : BitVec 32 → α → List (BitVec 8)) (j : BitVec 32) (v' : α) (q : FsPath) (hq : q ≠ normalizePath (fn j)) :
    ∀ (xs : List (BitVec 32 × α)),
      revLookup ((xs.map fun (i, v) => if i = j then (i, v') else (i, v)).map fun x => (fn x.1, val x.1 x.2)) q =
      revLookup (xs.map fun x => (fn x.1, val x.1 x.2)) q
  | [] => rfl
  | (i, v) :: rest => by
    simp only [List.map_cons, revLookup, revLookup_map_upd_ne fn val j v' q hq rest]
    by_cases hij : i = j
    · subst hij; cases revLookup (rest.map fun x => (fn x.1, val x.1 x.2)) q <;> simp [Ne.symm hq]
    · simp [hij]

private theorem lookup_klr_upd (j : BitVec 32)
    (s' : List (BitVec 32 × List.Vector (BitVec 8) 32) → List (BitVec 32 × List.Vector (BitVec 8) 32)) :
    ∀ (xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)))
      {k₀ : PqKyberKey} {s₀ : List (BitVec 32 × List.Vector (BitVec 8) 32)},
      List.lookup j xs = some (k₀, s₀) →
      List.lookup j (xs.map fun (i, k, s) => if i = j then (i, k, s' s) else (i, k, s)) = some (k₀, s' s₀)
  | [], _, _, h => by cases h
  | (i, k, s) :: rest, _, _, h => by
    rw [List.map_cons]; by_cases hij : j = i
    · subst hij; simp only [List.lookup_cons, beq_self_eq_true] at h
      injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; simp
    · rw [List.lookup_cons, beq_false_of_ne hij] at h
      simp only [Ne.symm hij, ↓reduceIte, List.lookup_cons, beq_false_of_ne hij]; exact lookup_klr_upd j s' rest h

private theorem revLookup_klr_upd_ne (j : BitVec 32)
    (s' : List (BitVec 32 × List.Vector (BitVec 8) 32) → List (BitVec 32 × List.Vector (BitVec 8) 32)) (q : FsPath)
    (hq : q ≠ ["last-resort-kyber-pre-keys", toString j.toNat ++ ".base-keys"]) :
    ∀ (xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32))),
      revLookup (encKlrList (xs.map fun (i, k, s) => if i = j then (i, k, s' s) else (i, k, s))) q =
      revLookup (encKlrList xs) q
  | [] => rfl
  | (i, k, s) :: rest => by
    unfold encKlrList; rw [List.map_cons, List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons]
    have ih := revLookup_klr_upd_ne j s' q hq rest; unfold encKlrList at ih
    by_cases hij : i = j
    · subst hij; have hne_bk := Ne.symm hq
      simp only [↓reduceIte, List.cons_append, List.nil_append, revLookup, ih]
      rw [(normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.2.2.2]
      cases revLookup ((rest.map fun x =>
          [(lastResortKyberPreKeyFile x.1, kyberRecordBytes x.1 x.2.1),
           (baseKeysFile x.1, baseKeysBytes x.2.2)]).flatten) q <;> simp only [hne_bk, ↓reduceIte]
    · simp only [hij, ↓reduceIte, List.cons_append, List.nil_append, revLookup, ih]

theorem commit_prekey_recv_fsView_for {W : PEParams} {aA aB : Address} {st st1 : PqParty}
    {coins stdin : List (BitVec 8)} {m : PreKeyMessageFields}
    {cOt cLr : List (List (BitVec 8) × List (BitVec 8))}
    {idA : IdentityKey} {x' : RecordExtras} {g' : GhostState (List (BitVec 8))}
    {serBs : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hmk_eq : markKyberUsed st m = some st1)
    (hkyb_ch :
      (∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧
        (cOt, cLr) = ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
      ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧
          37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
          (cOt, cLr) = ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes,
            baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))])))
    (hopk : ∀ j, m.opkId = some j → ∃ sk, List.lookup j st.oneTime = some (some sk))
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE) :
    let peerAddr := addrOfParty aA aB st.party.other
    let inp := pqInputsFor W aA aB st (.recv peerAddr) [] coins stdin
    let pi := cliProcessInputs inp
    let cOpk := match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => []
    let stStores : StoresState := {
      identityOwn := [], signed := [], pubDir := []
      identityPeers := [(bytesOfString peerAddr.name, idA.publicKey.serialize)]
      kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk
      sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
    let st_new : PqParty := { removeOpk st1 m with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile peerAddr) = some serBs ∧
    (∀ q, normalizePath q ≠ normalizePath (sessionFile peerAddr) →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } q =
        filesOf (inp.files ++ encodeDirFor W aA aB st_new) q) ∧
    (serBs = encodeRecordUnderExtras (fun _ => x') g' →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } =
        filesOf (inp.files ++ encodeDirFor W aA aB st_new)) := by
  have hpeer := validCliAddress_of_pair hpair st.party.other
  set cOpk0 : List (List (BitVec 8) × List (BitVec 8)) :=
    match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => []
  have hlr_step : ∀ (h : (match List.lookup m.kpkId st.kyberLastResort with
      | none => none
      | some (_, seen) =>
        if 37 * seen.length > fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen then none
        else some { st with kyberLastResort := st.kyberLastResort.map fun (i, k, s) =>
          if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s) }) = some st1),
      st1 = { st with kyberLastResort := st.kyberLastResort.map fun (i, k, s) =>
        if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s) } := by
    intro h; rcases hlr : List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, seen⟩ <;> rw [hlr] at h
    · cases h
    · by_cases hc : 37 * seen.length > fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen
      · simp [hc] at h
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; exact h.symm
  have hst1_fields : st1.party = st.party ∧ st1.me = st.me ∧ st1.signed = st.signed ∧ st1.oneTime = st.oneTime := by
    unfold markKyberUsed at hmk_eq; rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | k <;> rw [hlk] at hmk_eq
    · rw [hlr_step hmk_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [hlr_step hmk_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
    · injection hmk_eq with h'; rw [← h']; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, hnk_kpk, hnl_kpk⟩ := norm_store_paths_for hpeer m.kpkId
  have hex_d : ∀ d ∈ ([] : List String), d = CryptoVerification.SignalSession.bundleDir := fun _ h => nomatch h
  have hex_f : Spec.BundleFilesFlatRaw [] := fun _ h => nomatch h
  have hmid_hdr : (removeOpk st1 m).party = st.party ∧ (removeOpk st1 m).me = st.me ∧ (removeOpk st1 m).signed = st.signed := by
    unfold removeOpk; cases m.opkId <;> exact ⟨hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1⟩
  have hkot_bnd : cOt.length ≤ 1 ∧ ∀ kv ∈ cOt, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE := by
    rcases hkyb_ch with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, _, hp⟩ <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    · refine ⟨Nat.le_refl _, fun kv hkv => ?_⟩; rw [List.mem_singleton] at hkv; subst hkv; exact ⟨validStoreKey_decimal_u32 m.kpkId, Nat.zero_le _⟩
    · exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
  have hklr_bnd : cLr.length ≤ 1 ∧ ∀ kv ∈ cLr, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE := by
    rcases hkyb_ch with ⟨_, _, hp⟩ | ⟨_, _, seen, _, hcap, _, hp⟩ <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    · exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    · refine ⟨Nat.le_refl _, fun kv hkv => ?_⟩; rw [List.mem_singleton] at hkv; subst hkv; dsimp only
      rw [show baseKeysSuffixBytes = StoresDefs.baseKeysSuffixBytes from rfl]; refine ⟨validStoreKey_baseKeys_u32 m.kpkId, ?_⟩
      rw [baseKeysBytes_length, List.length_append, List.length_singleton]; unfold fileCapBytes at hcap; unfold FS_SAFE_MAX_FILESIZE; omega
  have hopk_bnd : cOpk0.length ≤ 1 ∧ ∀ kv ∈ cOpk0, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE := by
    dsimp only [cOpk0]; cases m.opkId with
    | none => exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    | some j => refine ⟨Nat.le_refl _, fun kv hkv => ?_⟩; rw [List.mem_singleton] at hkv; subst hkv; exact ⟨validStoreKey_decimal_u32 j, Nat.zero_le _⟩
  have hkot_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt, ∃ sub, normalizePath f.1 = ["one-time-kyber-pre-keys", sub] := fun f hf => by
    rcases hkyb_ch with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, _, hp⟩ <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    · simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; exact ⟨_, hnk_kpk⟩
    · simp only [MainBridge1.dirChangesToFiles, List.map_nil, List.not_mem_nil] at hf
  have hklr_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr, ∃ sub, normalizePath f.1 = ["last-resort-kyber-pre-keys", sub] := fun f hf => by
    rcases hkyb_ch with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, _, hp⟩ <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    · simp only [MainBridge1.dirChangesToFiles, List.map_nil, List.not_mem_nil] at hf
    · simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; exact ⟨_, hnl_kpk⟩
  have hopk_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk0, ∃ sub, normalizePath f.1 = ["one-time-pre-keys", sub] := fun f hf => by
    dsimp only [cOpk0] at hf; cases hm : m.opkId <;> rw [hm] at hf
    · simp only [MainBridge1.dirChangesToFiles, List.map_nil, List.not_mem_nil] at hf
    · rename_i j; simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; exact ⟨_, (norm_store_paths_for hpeer j).2.2.1⟩
  have hopk_rev : ∀ q, revLookup (encOtList W (removeOpk st1 m).oneTime) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk0) q).or (revLookup (encOtList W st.oneTime) q) := fun q => by
    dsimp only [cOpk0]; unfold removeOpk; cases hm_opk : m.opkId with
    | none => dsimp only; rw [hst1_fields.2.2.2]; simp only [MainBridge1.dirChangesToFiles, List.map_nil, revLookup, Option.none_or]
    | some j =>
      dsimp only; rw [hst1_fields.2.2.2]
      obtain ⟨sk, hlk_j⟩ := hopk j hm_opk
      have hno := (norm_store_paths_for hpeer j).2.2.1
      have hfn_j := (normalizePath_encodeDir_paths .A j).2.2.2.2.2.2.2.1
      by_cases hqj : q = ["one-time-pre-keys", toString j.toNat]
      · subst hqj
        have hnd' : ((st.oneTime.map fun (i, k) => if i = j then (i, none) else (i, k)).map (·.1)).Nodup := by
          rw [map_fst_upd j (fun _ => none)]; exact hdom.2.2.2.1
        have hrm := revLookup_map_nodup oneTimePreKeyFile
          (fun i (k : Option (List.Vector (BitVec 8) 32)) => k.elim [] (oneTimeRecordBytes W.C i))
          (fun i1 i2 he => by
            rw [(normalizePath_encodeDir_paths .A i1).2.2.2.2.2.2.2.1,
                (normalizePath_encodeDir_paths .A i2).2.2.2.2.2.2.2.1] at he
            exact u32_toString_inj (List.cons.inj (List.cons.inj he).2).1) _ j hnd'
        have hmap_ot : ∀ xs, encOtList W xs =
            xs.map (fun (i, k) => (oneTimePreKeyFile i, k.elim [] (oneTimeRecordBytes W.C i))) :=
          fun _ => List.map_congr_left fun ⟨_, _⟩ _ => rfl
        rw [hfn_j, lookup_map_upd j none st.oneTime hlk_j] at hrm
        rw [hmap_ot, hrm]
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, revLookup, hno,
          ↓reduceIte, Option.some_or, Option.map_some, Option.elim]
      · rw [← hfn_j] at hqj; unfold encOtList
        rw [revLookup_map_upd_ne oneTimePreKeyFile
          (fun i (k : Option (List.Vector (BitVec 8) 32)) => k.elim [] (oneTimeRecordBytes W.C i))
          j none q hqj st.oneTime]; rw [hfn_j] at hqj
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, revLookup, hno,
          Ne.symm hqj, ↓reduceIte, Option.none_or]
  have hkyb_rev : ∀ q, revLookup (encKotList (removeOpk st1 m).kyberOneTime ++
        encKlrList (removeOpk st1 m).kyberLastResort) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt ++
          MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr) q).or
        (revLookup (encKotList st.kyberOneTime ++ encKlrList st.kyberLastResort) q) := fun q => by
    have hnew_k : (removeOpk st1 m).kyberOneTime = st1.kyberOneTime ∧
        (removeOpk st1 m).kyberLastResort = st1.kyberLastResort := by
      unfold removeOpk; cases m.opkId <;> exact ⟨rfl, rfl⟩
    rw [hnew_k.1, hnew_k.2]
    rcases hkyb_ch with ⟨k_ot, hlk_ot, hp_ch⟩ | ⟨hnot_ot, k_lr, seen, hlk_lr, _, _, hp_ch⟩
    · rcases Prod.mk.inj hp_ch with ⟨rfl, rfl⟩
      have hst1_ot : st1.kyberOneTime = st.kyberOneTime.map (fun (i, k) =>
          if i = m.kpkId then (i, none) else (i, k)) ∧ st1.kyberLastResort = st.kyberLastResort := by
        unfold markKyberUsed at hmk_eq; rw [hlk_ot] at hmk_eq; injection hmk_eq with hst1; rw [← hst1]; exact ⟨rfl, rfl⟩
      rw [hst1_ot.1, hst1_ot.2]
      have hfn_k := (normalizePath_encodeDir_paths .A m.kpkId).2.2.2.2.2.2.2.2.1
      have hklr_miss : revLookup (encKlrList st.kyberLastResort)
          ["one-time-kyber-pre-keys", toString m.kpkId.toNat] = none :=
        revLookup_sec_ne "one-time-kyber-pre-keys" (by
          intro f hf; unfold encKlrList at hf; rw [List.mem_flatten] at hf
          rcases hf with ⟨subL, hsubL, hfin⟩; rw [List.mem_map] at hsubL
          rcases hsubL with ⟨⟨i, _, _⟩, -, rfl⟩; have hpi := normalizePath_encodeDir_paths .A i
          rcases List.mem_cons.mp hfin with rfl | hfin2
          · exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.1⟩
          · rw [List.mem_singleton] at hfin2; subst hfin2; exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.2⟩) (by decide)
      by_cases hqk : q = ["one-time-kyber-pre-keys", toString m.kpkId.toNat]
      · subst hqk
        have hnd' : ((st.kyberOneTime.map fun (i, k) =>
            if i = m.kpkId then (i, none) else (i, k)).map (·.1)).Nodup := by
          rw [map_fst_upd m.kpkId (fun _ => none)]; exact hdom.2.2.2.2.1
        have hrm := revLookup_map_nodup oneTimeKyberPreKeyFile
          (fun i (k : Option PqKyberKey) => k.elim [] (kyberRecordBytes i))
          (fun i1 i2 he => by
            rw [(normalizePath_encodeDir_paths .A i1).2.2.2.2.2.2.2.2.1,
                (normalizePath_encodeDir_paths .A i2).2.2.2.2.2.2.2.2.1] at he
            exact u32_toString_inj (List.cons.inj (List.cons.inj he).2).1) _ m.kpkId hnd'
        have hmap_kot : ∀ xs, encKotList xs =
            xs.map (fun (i, k) => (oneTimeKyberPreKeyFile i, k.elim [] (kyberRecordBytes i))) :=
          fun _ => List.map_congr_left fun ⟨_, _⟩ _ => rfl
        rw [hfn_k, lookup_map_upd m.kpkId none st.kyberOneTime hlk_ot] at hrm
        rw [revLookup_append, hklr_miss, hmap_kot, hrm]
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.append_nil,
          revLookup, hnk_kpk, ↓reduceIte, Option.none_or, Option.some_or, Option.map_some, Option.elim]
      · rw [← hfn_k] at hqk; rw [revLookup_append]; unfold encKotList
        rw [revLookup_map_upd_ne oneTimeKyberPreKeyFile
          (fun i (k : Option PqKyberKey) => k.elim [] (kyberRecordBytes i))
          m.kpkId none q hqk st.kyberOneTime]; rw [hfn_k] at hqk
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.append_nil,
          revLookup_append, revLookup, hnk_kpk, Ne.symm hqk, ↓reduceIte, Option.none_or]
    · rcases Prod.mk.inj hp_ch with ⟨rfl, rfl⟩
      have hst1_lr : st1.kyberOneTime = st.kyberOneTime ∧
          st1.kyberLastResort = st.kyberLastResort.map fun (i, k, s) =>
            if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s) := by
        unfold markKyberUsed at hmk_eq
        rcases hko : List.lookup m.kpkId st.kyberOneTime with _ | _ | k <;> rw [hko] at hmk_eq
        · rw [hlr_step hmk_eq]; exact ⟨rfl, rfl⟩
        · rw [hlr_step hmk_eq]; exact ⟨rfl, rfl⟩
        · exact absurd hko (hnot_ot k)
      rw [hst1_lr.1, hst1_lr.2]
      by_cases hql : q = ["last-resort-kyber-pre-keys", toString m.kpkId.toNat ++ ".base-keys"]
      · subst hql
        have hnd' : ((st.kyberLastResort.map fun (i, k, s) =>
            if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s)).map (·.1)).Nodup := by
          rw [map_fst_klr_upd m.kpkId (· ++ [(m.spkId, m.baseKey)])]; exact hdom.2.2.2.2.2
        have hrm := (revLookup_klr_nodup m.kpkId _ hnd').2
        have heq_klr : ∀ xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)),
            encKlrList xs = (xs.map fun (i, k, seen) =>
              [(lastResortKyberPreKeyFile i, kyberRecordBytes i k),
               (baseKeysFile i, baseKeysBytes seen)]).flatten :=
          fun _ => congrArg List.flatten (List.map_congr_left fun ⟨_, _, _⟩ _ => rfl)
        rw [lookup_klr_upd m.kpkId (· ++ [(m.spkId, m.baseKey)]) st.kyberLastResort hlk_lr] at hrm
        rw [revLookup_append, heq_klr, hrm]
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.nil_append,
          revLookup_append, revLookup, hnl_kpk, ↓reduceIte, Option.map_some, Option.some_or]
      · rw [revLookup_append, revLookup_klr_upd_ne m.kpkId (· ++ [(m.spkId, m.baseKey)]) q hql st.kyberLastResort]
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.nil_append,
          revLookup_append, revLookup, hnl_kpk, Ne.symm hql, ↓reduceIte, Option.none_or]
  exact commit_stores_core_for
    (pi := cliProcessInputs (pqInputsFor W aA aB st (.recv (addrOfParty aA aB st.party.other)) [] coins stdin))
    (W := W) (aA := aA) (aB := aB) (st := st) (st_mid := removeOpk st1 m)
    (cmd := .recv (addrOfParty aA aB st.party.other)) (extra := [])
    hpair rfl rfl hex_d hex_f hser_len hmid_hdr hkot_bnd hklr_bnd hopk_bnd
    hkot_sec hklr_sec hopk_sec hopk_rev hkyb_rev

theorem commit_prekey_recv_fsView {W : PEParams} {st st1 : PqParty}
    {coins stdin : List (BitVec 8)} {m : PreKeyMessageFields}
    {cOt cLr : List (List (BitVec 8) × List (BitVec 8))}
    {idA : IdentityKey} {x' : RecordExtras} {g' : GhostState (List (BitVec 8))}
    {serBs : List (BitVec 8)}
    (hdom : PqxdhPartyInSpecDomain W st)
    (hmk_eq : markKyberUsed st m = some st1)
    (hkyb_ch :
      (∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧
        (cOt, cLr) = ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
      ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧
          37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
          (cOt, cLr) = ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes,
            baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))])))
    (hopk : ∀ j, m.opkId = some j → ∃ sk, List.lookup j st.oneTime = some (some sk))
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE) :
    let inp := pqInputs W st (.recv (partyAddress st.party.other)) [] coins stdin
    let pi := cliProcessInputs inp
    let cOpk := match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => []
    let stStores : StoresState := {
      identityOwn := [], signed := [], pubDir := []
      identityPeers := [(bytesOfString (partyAddressName st.party.other), idA.publicKey.serialize)]
      kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk
      sessions := [(addressTextBytes (bytesOfString (partyAddressName st.party.other)) 1#8, serBs)] }
    let st_new : PqParty := { removeOpk st1 m with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile (partyAddress st.party.other)) = some serBs ∧
    (∀ q, normalizePath q ≠ normalizePath (sessionFile (partyAddress st.party.other)) →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } q =
        filesOf (inp.files ++ encodeDir W st_new) q) ∧
    (serBs = encodeRecordUnderExtras (fun _ => x') g' →
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } =
        filesOf (inp.files ++ encodeDir W st_new)) := by
  have h := commit_prekey_recv_fsView_for (aA := partyAddress .A) (aB := partyAddress .B)
    (coins := coins) (stdin := stdin) (idA := idA) (x' := x') (g' := g')
    validAddressPair_partyAddress (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom)
    hmk_eq hkyb_ch hopk hser_len
  have hdev : BitVec.ofNat 8 (partyAddress st.party.other).device = 1#8 := by
    cases st.party <;> rfl
  have hname : (partyAddress st.party.other).name = partyAddressName st.party.other := by
    cases st.party <;> rfl
  dsimp only at h ⊢
  rw [addrOfParty_partyAddress, hdev, hname, pqInputsFor_partyAddress,
      encodeDirFor_partyAddress] at h
  exact h

/-! ## 2. `Prost.varint`, `ReachablePqxdhSession` Step Preservation, & `CliProtocolPureLaws` -/

private theorem prost_mask_byte :
    ∀ x : Fin 256, (((BitVec.ofNat 8 x.1) &&& 0x7F#8) ||| 0x80#8) = BitVec.ofNat 8 (x.1 % 128 + 128) := by
  have h16 : ∀ a b : Fin 16,
      (((BitVec.ofNat 8 (16 * a.1 + b.1)) &&& 0x7F#8) ||| 0x80#8) = BitVec.ofNat 8 ((16 * a.1 + b.1) % 128 + 128) := by decide
  intro x; have hx := Nat.div_add_mod x.1 16; simpa only [hx] using h16 ⟨x.1 / 16, by omega⟩ ⟨x.1 % 16, by omega⟩

private theorem prostVarint_eq_aux :
    ∀ (k n : Nat), n < 128 ^ (k + 1) → n < 2 ^ 64 →
      CryptoGames.LibsignalSessionApi.Prost.varint n = encodeVarintAux (k + 1) (BitVec.ofNat 64 n)
  | k, n, hpow, h64 => by
    rw [CryptoGames.LibsignalSessionApi.Prost.varint]; unfold encodeVarintAux
    have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
    by_cases hn : n < 128
    · simp only [hn, ↓reduceDIte, htn, ↓reduceIte, List.cons.injEq, and_true]; apply BitVec.eq_of_toNat_eq; simp
    · cases k with
      | zero => simp at hpow; omega
      | succ k' =>
        simp only [hn, ↓reduceDIte, htn, ↓reduceIte, List.cons.injEq]; refine ⟨?_, ?_⟩
        · have hb : (((BitVec.ofNat 64 n &&& 0x7F) ||| 0x80).setWidth 8) = (((BitVec.ofNat 8 (n % 256)) &&& 0x7F#8) ||| 0x80#8) := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [hb, prost_mask_byte ⟨n % 256, Nat.mod_lt _ (by decide)⟩]; congr 1; dsimp only; omega
        · have hsh : BitVec.ofNat 64 n >>> 7 = BitVec.ofNat 64 (n / 128) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, htn, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hsh]; exact prostVarint_eq_aux k' (n / 128) (by rw [Nat.pow_succ] at hpow; omega) (by omega)

theorem prostVarint_eq_encodeVarint {n : Nat} (h64 : n < 2 ^ 64) :
    CryptoGames.LibsignalSessionApi.Prost.varint n = encodeVarint (BitVec.ofNat 64 n) :=
  prostVarint_eq_aux 9 n (Nat.lt_trans h64 (by decide)) h64

theorem consumeMessageKey_msgType_ok {F : ShaCompress} {their : PublicKey}
    {ck : CryptoGames.LibsignalSession.ChainKey} {ctr : BitVec 32} {ty1 ty2 : MessageType}
    {rs rs' : RatchetState} {mkg : CryptoGames.LibsignalSession.MessageKeyGenerator}
    (h : Mut.exec (RatchetState.consumeMessageKey F their ck ctr ty1) rs = (.ok mkg, rs')) :
    Mut.exec (RatchetState.consumeMessageKey F their ck ctr ty2) rs = (.ok mkg, rs') := by
  unfold RatchetState.consumeMessageKey Mut.exec at h ⊢
  dsimp only [StateM, Id.run, ExceptT.run, StateT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Pure.pure, ExceptT.pure, StateT.pure, MonadState.get, get, getThe,
    MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, ExceptT.mk,
    liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map] at h ⊢
  by_cases hlt : ctr < ck.index
  · simp only [hlt, ↓reduceIte] at h ⊢; dsimp only [StateT.bind, StateT.pure, ExceptT.bindCont, Id.instMonad] at h ⊢
    rcases hsk : RatchetState.takeSkippedKey their ctr rs with ⟨_ | _ | k, rs1⟩ <;>
      simp only [hsk, Bind.bind, Pure.pure, StateT.bind, StateT.pure, ExceptT.bindCont] at h ⊢ <;> [cases h; cases h; exact h]
  · simp only [hlt, ↓reduceIte] at h ⊢
    dsimp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, StateT.get, StateT.map,
      ExceptT.bindCont, Id.instMonad] at h ⊢
    by_cases hjump : rs.maxForwardJumps < (ctr - ck.index).toNat
    · simp only [hjump, ↓reduceIte] at h
      dsimp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, ExceptT.bindCont, Id.instMonad] at h
      cases h
    · simp only [hjump, ↓reduceIte] at h ⊢; exact h

private theorem mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  unfold Mut.exec; simp only [Bind.bind, ExceptT.bind, ExceptT.mk]
  unfold ExceptT.run StateT.run StateT.bind ExceptT.bindCont
  rcases m s with ⟨res, s'⟩; cases res <;> rfl

private theorem mut_exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl

private theorem mut_exec_onRatchet {PQ α : Type} (m : Mut RatchetState α) (tr : TripleRatchet PQ) :
    Mut.exec (TripleRatchet.onRatchet m) tr =
      let p := Mut.exec m tr.ratchet; (p.1, { tr with ratchet := p.2 }) := by
  unfold TripleRatchet.onRatchet CryptoGames.LibsignalSession.zoom
  rw [mut_exec_bind]; dsimp only
  change (match Mut.exec m tr.ratchet with
    | (r, t) => Mut.exec (set { tr with ratchet := t } >>= fun _ => CryptoGames.LibsignalSession.liftE r) tr) = _
  rcases hm : Mut.exec m tr.ratchet with ⟨r, t⟩; dsimp only; rw [mut_exec_bind]; cases r <;> rfl

theorem tryDecryptFromRecord_msgType_ok {PQ PQC : Type} [Inhabited PQ]
    {C : Crypto} {spqr : CryptoGames.LibsignalSession.Spqr PQ PQC}
    {expected : Option (List (BitVec 8))} {sm : SignalMessage}
    {ty1 ty2 : MessageType} {rc : BitVec 256} {rec s' : SessionState PQ} {pt : List (BitVec 8)}
    (h : SessionState.tryDecryptFromRecord C spqr expected sm ty1 rc rec = (.ok pt, s')) :
    SessionState.tryDecryptFromRecord C spqr expected sm ty2 rc rec = (.ok pt, s') := by
  unfold SessionState.tryDecryptFromRecord at h ⊢
  by_cases hv : rec.version.toNat ≠ sm.messageVersion.toNat
  · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hv, ↓reduceIte] at h ⊢
    unfold SessionState.tryDecryptWithState at h ⊢; rw [mut_exec_bind] at h ⊢
    rcases hfrom : Mut.exec TripleRatchet.fromSessionState rec with ⟨_ | tr0, rec1⟩ <;> simp only [hfrom] at h ⊢
    · cases h
    · suffices hok_imp : ∀ p tr', Mut.exec (TripleRatchet.decrypt C spqr expected sm ty1 rc) tr0 = (.ok p, tr') →
          Mut.exec (TripleRatchet.decrypt C spqr expected sm ty2 rc) tr0 = (.ok p, tr') by
        rcases hd1 : Mut.exec (TripleRatchet.decrypt C spqr expected sm ty1 rc) tr0 with ⟨_ | p1, tr'⟩
        · simp only [mut_exec_bind, hd1] at h; cases h
        · rw [mut_exec_bind, hd1] at h; rw [mut_exec_bind, hok_imp p1 tr' hd1]; exact h
      intro p1 tr' hd; unfold TripleRatchet.decrypt at hd ⊢; rw [mut_exec_bind] at hd ⊢
      rcases hens : Mut.exec (TripleRatchet.onRatchet (RatchetState.ensureReceiverChain C sm.senderRatchetKey rc)) tr0 with ⟨_ | ck, tr1⟩ <;>
        simp only [hens] at hd ⊢
      · cases hd
      · rw [mut_exec_bind, mut_exec_onRatchet] at hd ⊢
        rcases hc1 : Mut.exec (RatchetState.consumeMessageKey C.F sm.senderRatchetKey ck sm.counter ty1) tr1.ratchet with ⟨_ | mkg, rs2⟩
        · rw [hc1] at hd; cases hd
        · rw [hc1] at hd; rw [consumeMessageKey_msgType_ok hc1]; dsimp only at hd ⊢
          rw [mut_exec_bind, mut_exec_get] at hd ⊢; dsimp only at hd ⊢
          cases hpan : spqr.recvPanics tr1.pqrState sm.pqRatchet
          · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hd ⊢
            cases hrecv : spqr.recv tr1.pqrState sm.pqRatchet with
            | error b => cases b <;> (simp only [hrecv, mut_exec_bind] at hd; cases hd)
            | ok pair =>
              rcases pair with ⟨newPq, salt⟩; simp only [hrecv, mut_exec_bind, mut_exec_pure] at hd ⊢
              by_cases hmac : (!sm.verifyMacWithAddresses C.F expected tr1.remoteIdentityKey
                  tr1.localIdentityKey ((mkg.generateKeys C.F salt).macKey)) = true
              · simp only [hmac, ↓reduceIte] at hd; cases hd
              · simp only [hmac, Bool.false_eq_true, ↓reduceIte] at hd ⊢
                cases hdec : CryptoGames.LibsignalSession.aesCbcDecrypt C.D ((mkg.generateKeys C.F salt).cipherKey)
                    ((mkg.generateKeys C.F salt).iv) sm.ciphertext with
                | none => simp only [hdec] at hd; cases hd
                | some _ => simp only [hdec] at hd ⊢; exact hd
          · simp only [hpan, ↓reduceIte] at hd; cases hd

theorem reachPqFor_of_messageEncrypt {W : PEParams} {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} {ptext r : List (BitVec 8)}
    {msg : SignalMessage} {s' : SessionState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hp : g₀.party = g.party) (hs : g₀.session = g.session)
    (hok : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).sendAddrs g.party) ptext r g.session = (.ok msg, s')) :
    ∃ g₀', ReachablePqxdhSessionFor W aA aB me x g₀' ∧ g₀'.session = s' := by
  have hlt : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
    have := reachPqFor_encodeRecordX_length_le_1209331 hR; omega
  refine ⟨((pqxdhSessionParamsFor W aA aB).send g₀ ptext r).1, ReachablePqxdhSessionFor.send ptext r hR hlt, ?_⟩
  unfold CryptoGames.LibsignalSession.Params.send
  dsimp only [pqxdhSessionParamsFor] at hok ⊢; rw [hp, hs, hok]

theorem reachPq_of_messageEncrypt {W : PEParams} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} {ptext r : List (BitVec 8)}
    {msg : SignalMessage} {s' : SessionState (List (BitVec 8))}
    (hR : ReachablePqxdhSession W me x g₀) (hp : g₀.party = g.party) (hs : g₀.session = g.session)
    (hok : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).sendAddrs g.party) ptext r g.session = (.ok msg, s')) :
    ∃ g₀', ReachablePqxdhSession W me x g₀' ∧ g₀'.session = s' := by
  obtain ⟨g₀', hR', hs'⟩ := reachPqFor_of_messageEncrypt
    (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hp hs hok
  exact ⟨g₀', reachablePqxdhSessionFor_partyAddress_iff.mp hR', hs'⟩

theorem reachPqFor_of_tryDecrypt {W : PEParams} {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} {body : List (BitVec 8)} {sm : SignalMessage}
    {ty : MessageType} {rc : BitVec 256} {pt : List (BitVec 8)} {s' : SessionState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hp : g₀.party = g.party) (hs : g₀.session = g.session)
    (htf : SignalMessage.tryFrom protoSignalCodec body = .ok sm)
    (hok : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) sm ty rc g.session = (.ok pt, s')) :
    ∃ g₀', ReachablePqxdhSessionFor W aA aB me x g₀' ∧ g₀'.session = s' := by
  have hlt : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
    have := reachPqFor_encodeRecordX_length_le_1209331 hR; omega
  have hok_w : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g₀.party) sm .whisper rc g₀.session = (.ok pt, s') := by
    rw [hp, hs]; exact tryDecryptFromRecord_msgType_ok hok
  have hrec : ∃ g₁ msgEp idx, (pqxdhSessionParamsFor W aA aB).receive g₀ body rc = some (g₁, msgEp, idx, pt) ∧
      g₁.session = s' := by
    unfold CryptoGames.LibsignalSession.Params.receive
    dsimp only [pqxdhSessionParamsFor] at hok_w ⊢
    rw [htf]; dsimp only; rw [hok_w]; exact ⟨_, _, _, rfl, rfl⟩
  obtain ⟨g₁, msgEp, idx, hrec_eq, hs₁⟩ := hrec
  exact ⟨g₁, ReachablePqxdhSessionFor.recv hR hlt hrec_eq, hs₁⟩

theorem reachPq_of_tryDecrypt {W : PEParams} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} {body : List (BitVec 8)} {sm : SignalMessage}
    {ty : MessageType} {rc : BitVec 256} {pt : List (BitVec 8)} {s' : SessionState (List (BitVec 8))}
    (hR : ReachablePqxdhSession W me x g₀) (hp : g₀.party = g.party) (hs : g₀.session = g.session)
    (htf : SignalMessage.tryFrom protoSignalCodec body = .ok sm)
    (hok : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).expectedAddrs g.party) sm ty rc g.session = (.ok pt, s')) :
    ∃ g₀', ReachablePqxdhSession W me x g₀' ∧ g₀'.session = s' := by
  obtain ⟨g₀', hR', hs'⟩ := reachPqFor_of_tryDecrypt
    (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hp hs htf hok
  exact ⟨g₀', reachablePqxdhSessionFor_partyAddress_iff.mp hR', hs'⟩

/-- Pure behavioral laws for `pops : CliProtocolModelOps` and `sops : CliStoresSpqrOps` on
`realPEParams` reachable sessions. -/
structure CliProtocolPureLaws (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Prop where
  sessDec_record : ∀ {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSession realPEParams me x g₀ → g₀.session = g.session →
    sops.sessDec (encodeRecordUnderExtras (fun _ => x) g) = some ([], some (.ofSession (pqSessionOf x g)))
  sessEnc_curr : ∀ {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSession realPEParams me x g₀ → g₀.session = g.session →
    sops.sessEnc [] (some (.ofSession (pqSessionOf x g))) = some (encodeRecordUnderExtras (fun _ => x) g)
  sessEnc_noMatch : ∀ {me : LocalIdentity} {x x' : RecordExtras} {g₀ g g₀' g' : GhostState (List (BitVec 8))},
    ReachablePqxdhSession realPEParams me x g₀ → g₀.session = g.session →
    ReachablePqxdhSession realPEParams me x' g₀' → g₀'.session = g'.session →
    sops.sessEnc [encStateUnderExtras x { g.session with pendingPreKey := false }]
      (some (.ofSession (pqSessionOf x' g'))) = some (noMatchRecordBytes x g x' g')
  otrExtract_ofSession : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    SenderChainClamped g.session.senderChain → pops.otrExtract (.ofSession (pqSessionOf x g)) = (Mut.exec OutgoingTripleRatchet.fromSessionState g.session).1
  unackEval_ofSession : ∀ {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSession realPEParams me x g₀ → g₀.session = g.session →
    pops.unackEval (.ofSession (pqSessionOf x g)) =
      if g.session.pendingPreKey then
        some (some (x.pending.preKeyId, x.kyber.map (·.preKeyId), x.pending.timestamp, 0#32,
          x.pending.baseKey, x.kyber.map (·.ciphertext), x.pending.signedPreKeyId))
      else some none
  pksmBuild_eq : ∀ ver regId opkId spkId kyberOpt bk ik sm,
    pops.pksmBuild ver regId opkId spkId kyberOpt bk ik sm = .ok (PreKeySignalMessage.new ver regId opkId spkId kyberOpt bk ik sm)
  trExtract_false : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    SenderChainClamped g.session.senderChain → pops.trExtract (.ofSession (pqSessionOf x g)) false = (Mut.exec TripleRatchet.fromSessionState g.session).1
  trExtract_ok : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))) (selfS : Bool) (tr : TripleRatchet (List (BitVec 8))),
    pops.trExtract (.ofSession (pqSessionOf x g)) selfS = .ok tr →
    g.session.remoteIdentity = some tr.remoteIdentityKey ∧ tr.pqrState = g.session.pqRatchetState ∧
    tr.ratchet.receiverChains = g.session.receiverChains ∧ (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000)
  createChainEval_eq : ∀ rk their our,
    pops.createChainEval (keyToBytes32 rk) their our =
      (rootCreateChain realCrypto rk their our).map fun (rk', ck) => (keyToBytes32 rk', ck)
  trPqrValid_topStateTight : ∀ stateBs,
    LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight realCrypto.F realPqxdhPrims.K stateBs →
    pops.trPqrValid stateBs

/-- Address-parametric pure behavioral laws for `pops : CliProtocolModelOps` and
`sops : CliStoresSpqrOps` on `realPEParams` reachable sessions over arbitrary `(aA, aB)`. -/
structure CliProtocolPureLawsFor (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Prop where
  sessDec_record : ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session →
    sops.sessDec (encodeRecordUnderExtras (fun _ => x) g) = some ([], some (.ofSession (pqSessionOf x g)))
  sessEnc_curr : ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session →
    sops.sessEnc [] (some (.ofSession (pqSessionOf x g))) = some (encodeRecordUnderExtras (fun _ => x) g)
  sessEnc_noMatch : ∀ {aA aB : Address} {me : LocalIdentity} {x x' : RecordExtras} {g₀ g g₀' g' : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session →
    ReachablePqxdhSessionFor realPEParams aA aB me x' g₀' → g₀'.session = g'.session →
    sops.sessEnc [encStateUnderExtras x { g.session with pendingPreKey := false }]
      (some (.ofSession (pqSessionOf x' g'))) = some (noMatchRecordBytes x g x' g')
  otrExtract_ofSession : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    SenderChainClamped g.session.senderChain → pops.otrExtract (.ofSession (pqSessionOf x g)) = (Mut.exec OutgoingTripleRatchet.fromSessionState g.session).1
  unackEval_ofSession : ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session →
    pops.unackEval (.ofSession (pqSessionOf x g)) =
      if g.session.pendingPreKey then
        some (some (x.pending.preKeyId, x.kyber.map (·.preKeyId), x.pending.timestamp, 0#32,
          x.pending.baseKey, x.kyber.map (·.ciphertext), x.pending.signedPreKeyId))
      else some none
  pksmBuild_eq : ∀ ver regId opkId spkId kyberOpt bk ik sm,
    pops.pksmBuild ver regId opkId spkId kyberOpt bk ik sm = .ok (PreKeySignalMessage.new ver regId opkId spkId kyberOpt bk ik sm)
  trExtract_false : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    SenderChainClamped g.session.senderChain → pops.trExtract (.ofSession (pqSessionOf x g)) false = (Mut.exec TripleRatchet.fromSessionState g.session).1
  trExtract_ok : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))) (selfS : Bool) (tr : TripleRatchet (List (BitVec 8))),
    pops.trExtract (.ofSession (pqSessionOf x g)) selfS = .ok tr →
    g.session.remoteIdentity = some tr.remoteIdentityKey ∧ tr.pqrState = g.session.pqRatchetState ∧
    tr.ratchet.receiverChains = g.session.receiverChains ∧ (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000)
  createChainEval_eq : ∀ rk their our,
    pops.createChainEval (keyToBytes32 rk) their our =
      (rootCreateChain realCrypto rk their our).map fun (rk', ck) => (keyToBytes32 rk', ck)
  trPqrValid_topStateTight : ∀ stateBs,
    LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight realCrypto.F realPqxdhPrims.K stateBs →
    pops.trPqrValid stateBs

theorem CliProtocolPureLawsFor.toLegacy {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (h : CliProtocolPureLawsFor pops sops) : CliProtocolPureLaws pops sops where
  sessDec_record hR hs := h.sessDec_record (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hs
  sessEnc_curr hR hs := h.sessEnc_curr (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hs
  sessEnc_noMatch hR hs hR' hs' :=
    h.sessEnc_noMatch (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hs
      (reachablePqxdhSessionFor_partyAddress_iff.mpr hR') hs'
  otrExtract_ofSession := h.otrExtract_ofSession
  unackEval_ofSession hR hs := h.unackEval_ofSession (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hs
  pksmBuild_eq := h.pksmBuild_eq
  trExtract_false := h.trExtract_false
  trExtract_ok := h.trExtract_ok
  createChainEval_eq := h.createChainEval_eq
  trPqrValid_topStateTight := h.trPqrValid_topStateTight

/-! ## 3. `coinsTapePad` 64-Byte Invariance & `sendPanicsB_eq_sendPanicsPureB` -/

theorem send_fst_coinsTapePad_64 (F : ShaCompress) (K : MlKem) (stBs tape : List (BitVec 8)) (h64 : 64 ≤ tape.length) :
    (send (spqrDeps F K) (spqrHkdfWith F) stBs (coinsTapePad tape)).1 =
      (send (spqrDeps F K) (spqrHkdfWith F) stBs tape).1 := by
  have hgen : (CryptoVerification.LibsignalSpqrV1.generate K (coinsTapePad tape)).map Prod.fst =
      (CryptoVerification.LibsignalSpqrV1.generate K tape).map Prod.fst := by
    unfold CryptoVerification.LibsignalSpqrV1.generate coinsTapePad KEY_GENERATION_SEED_SIZE
    have hl : (tape.take 64).length = 64 := by simp [h64]
    rw [List.take_append_of_le_length h64, bytesToVector?_eq_some_of_length hl]; dsimp only; cases K.fromSeed ⟨tape.take 64, hl⟩; rfl
  have henc1 : ∀ hdr, (CryptoVerification.LibsignalSpqrV1.encaps1 K hdr (coinsTapePad tape)).map Prod.fst =
      (CryptoVerification.LibsignalSpqrV1.encaps1 K hdr tape).map Prod.fst := fun hdr => by
    unfold CryptoVerification.LibsignalSpqrV1.encaps1 coinsTapePad SHARED_SECRET_SIZE
    have hl : (tape.take 32).length = 32 := by simp [show 32 ≤ tape.length by omega]
    rw [List.take_append_of_le_length (by omega), bytesToVector?_eq_some_of_length hl]; dsimp only; cases K.encaps1 hdr ⟨tape.take 32, hl⟩ <;> rfl
  have hst_send : ∀ st0 : CryptoVerification.LibsignalSpqrV1.States
      CryptoVerification.LibsignalSpqrV1.spqrPolyApi (CryptoVerification.LibsignalSpqrV1.spqrAuthApi F),
      ((spqrDeps F K).statesSend st0 (coinsTapePad tape)).1 = ((spqrDeps F K).statesSend st0 tape).1 := fun st0 => by
    dsimp only [spqrDeps]
    have hmap : (st0.send K (coinsTapePad tape)).map Prod.fst = (st0.send K tape).map Prod.fst := by
      cases st0 with
      | keysUnsampled s =>
        have hsh : (s.uc.send_header K (coinsTapePad tape)).map (fun (u, h, m, _) => (u, h, m)) =
            (s.uc.send_header K tape).map (fun (u, h, m, _) => (u, h, m)) := by
          unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header
          dsimp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift]
          rcases hg1 : CryptoVerification.LibsignalSpqrV1.generate K (coinsTapePad tape) with e1 | ⟨k1, _⟩ <;>
            rcases hg2 : CryptoVerification.LibsignalSpqrV1.generate K tape with e2 | ⟨k2, _⟩ <;>
            (rw [hg1, hg2] at hgen; dsimp only [Except.map] at hgen; try cases hgen)
          · rfl
          · dsimp only; cases (CryptoVerification.LibsignalSpqrV1.spqrAuthApi F).mac_hdr s.uc.auth s.uc.epoch k1.hdr <;> rfl
        unfold CryptoVerification.LibsignalSpqrV1.States.send CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
        dsimp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
        rcases hu1 : s.uc.send_header K (coinsTapePad tape) with e1 | ⟨u1, h1, m1, _⟩ <;>
          rcases hu2 : s.uc.send_header K tape with e2 | ⟨u2, h2, m2, _⟩ <;>
          (rw [hu1, hu2] at hsh; dsimp only [Except.map] at hsh; try cases hsh)
        · rfl
        · dsimp only
          cases CryptoVerification.LibsignalSpqrV1.expectEncodeBytes CryptoVerification.LibsignalSpqrV1.spqrPolyApi "v1/chunked/send_ek.rs:63" _ <;> [rfl; dsimp only]
          cases CryptoVerification.LibsignalSpqrV1.spqrPolyApi.next_chunk _ <;> rfl
      | headerReceived s =>
        have hsc : (s.uc.send_ct1 K (coinsTapePad tape)).map (fun (u, c, e, _) => (u, c, e)) =
            (s.uc.send_ct1 K tape).map (fun (u, c, e, _) => (u, c, e)) := by
          unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1
          dsimp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift]; have he := henc1 s.uc.hdr
          rcases hc1 : CryptoVerification.LibsignalSpqrV1.encaps1 K s.uc.hdr (coinsTapePad tape) with e1 | ⟨⟨ct1, es1, ss1⟩, _⟩ <;>
            rcases hc2 : CryptoVerification.LibsignalSpqrV1.encaps1 K s.uc.hdr tape with e2 | ⟨⟨ct2, es2, ss2⟩, _⟩ <;>
            (rw [hc1, hc2] at he; dsimp only [Except.map] at he; try cases he)
          · rfl
          · dsimp only; split <;> [rfl; (split <;> rfl)]
        unfold CryptoVerification.LibsignalSpqrV1.States.send CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk
        dsimp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
        rcases hu1 : s.uc.send_ct1 K (coinsTapePad tape) with e1 | ⟨u1, c1, es1, _⟩ <;>
          rcases hu2 : s.uc.send_ct1 K tape with e2 | ⟨u2, c2, es2, _⟩ <;>
          (rw [hu1, hu2] at hsc; dsimp only [Except.map] at hsc; try cases hsc)
        · rfl
        · dsimp only
          cases CryptoVerification.LibsignalSpqrV1.expectEncodeBytes CryptoVerification.LibsignalSpqrV1.spqrPolyApi "v1/chunked/send_ct.rs:131" _ <;> [rfl; dsimp only]
          cases CryptoVerification.LibsignalSpqrV1.spqrPolyApi.next_chunk _ <;> rfl
      | _ =>
        unfold CryptoVerification.LibsignalSpqrV1.States.send
        dsimp only [bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]; first | rfl | (split <;> rfl)
    cases hr1 : st0.send K (coinsTapePad tape) <;> cases hr2 : st0.send K tape <;>
      simp only [hr1, hr2, Except.map] at hmap
    · rename_i e1 e2; have he := Except.error.inj hmap; subst he; cases e1 <;> rfl
    · nomatch hmap
    · nomatch hmap
    · rename_i p1 p2; have hp : p1.1 = p2.1 := Except.ok.inj hmap
      rcases p1 with ⟨s1, _⟩; rcases p2 with ⟨s2, _⟩; dsimp only at hp; subst hp; rfl
  have hss_all : ∀ st0, ((spqrDeps F K).statesSend st0 (coinsTapePad tape)).1 = ((spqrDeps F K).statesSend st0 tape).1 := hst_send
  generalize spqrDeps F K = D at hss_all ⊢; unfold send
  cases CryptoVerification.LibsignalSpqrV1.decodeState D stBs with | error _ => rfl | ok spb =>
  dsimp only; cases spb.inner with | none => rfl | some pb =>
  dsimp only; cases D.statesFromPb pb with | error _ => rfl | ok st0 =>
  dsimp only; have hss : (D.8 st0 (coinsTapePad tape)).1 = (D.8 st0 tape).1 := hss_all st0
  rw [hss]; rcases (D.8 st0 tape).1 with _ | ⟨_, _, _⟩ <;> rfl

private theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private def SendKeyOk :
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send → Prop
  | .ok s => (messageKeyToSalt? s.key).isNone = false | .error _ => True

private theorem sendKeyOk_bind {α : Type} (m : CryptoVerification.LibsignalSpqrV1.SpqrApiResult α)
    (k : α → CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send)
    (hk : ∀ a, m = .ok a → SendKeyOk (k a)) : SendKeyOk (m >>= k) := by
  cases m with | error _ => trivial | ok a => exact hk a rfl

private theorem sendKeyOk_jp1 (F : ShaCompress) (K : MlKem) (msg : (spqrDeps F K).MessageV1)
    (key : Option CryptoVerification.LibsignalSpqrV1.EpochSecret)
    (k : BitVec 32 × List (BitVec 8) × Option CryptoVerification.LibsignalSpqrV1.ChainPB →
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send)
    (hsk_len : ∀ ch1 ep ch2 idx mk,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult
        (CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) ch1 ep) = .ok (ch2, idx, mk) →
      mk.length = 32)
    (hk : ∀ x, (x.2.1 = [] ∨ x.2.1.length = 32) → SendKeyOk (k x))
    (chain : Option CryptoVerification.LibsignalSpqrV1.Chain) :
    SendKeyOk
      (match chain with
       | none =>
         if key.isNone = true then do let __x ← pure (0#32, [], none); k __x
         else do let __x ← Except.error (.panic .sendKeySomeWithoutChain); k __x
       | some chain0 =>
         have __do_jp : CryptoVerification.LibsignalSpqrV1.Chain →
             CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send := fun chain1 =>
           have epoch := (spqrDeps F K).msgEpoch msg
           if (epoch == 0#64) = true then do let __x ← Except.error (.panic .sendEpochUnderflow); k __x
           else do
             let __x ← CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult
               (CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) chain1 (epoch - 1#64))
             match __x with | (chain2, idx, mk) => do let __x ← pure (idx, mk, some chain2.intoPb); k __x
         match key with
         | some es => do
           let ch1 ← CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic (chain0.addEpoch (spqrHkdfWith F) es)
           __do_jp ch1
         | none => do let ch1 ← pure chain0; __do_jp ch1) := by
  cases chain with
  | none =>
    by_cases hkn : key.isNone = true
    · simp only [hkn, ↓reduceIte, pure, Except.pure, bind, Except.bind]; exact hk _ (Or.inl rfl)
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]; trivial
  | some chain0 =>
    have hc1 : ∀ chain1, SendKeyOk
        (have epoch := (spqrDeps F K).msgEpoch msg
         if (epoch == 0#64) = true then do let __x ← Except.error (.panic .sendEpochUnderflow); k __x
         else do
           let __x ← CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult
             (CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) chain1 (epoch - 1#64))
           match __x with | (chain2, idx, mk) => do let __x ← pure (idx, mk, some chain2.intoPb); k __x) := by
      intro chain1; dsimp only
      by_cases hep : ((spqrDeps F K).msgEpoch msg == 0#64) = true
      · simp only [hep, ↓reduceIte, bind, Except.bind]; trivial
      · simp only [hep, Bool.false_eq_true, ↓reduceIte]
        exact sendKeyOk_bind _ _ fun ⟨ch2, idx, mk⟩ hsk => hk _ (Or.inr (hsk_len _ _ _ _ _ hsk))
    cases key with
    | none => dsimp only [pure, Except.pure, bind, Except.bind]; exact hc1 chain0
    | some _ => exact sendKeyOk_bind _ _ fun ch1 _ => hc1 ch1

private theorem sendKeyOk_jp2 (F : ShaCompress) (K : MlKem)
    (vn? : Option CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB)
    (msg : (spqrDeps F K).MessageV1) (st1 : (spqrDeps F K).States)
    (x : BitVec 32 × List (BitVec 8) × Option CryptoVerification.LibsignalSpqrV1.ChainPB)
    (hmk : x.2.1 = [] ∨ x.2.1.length = 32) :
    SendKeyOk
      (match x with
       | (index, msgKey, chainPb) =>
         have msgBytes := (spqrDeps F K).msgSerialize msg index
         match msgBytes with
         | [] => Except.error (.panic .sendMsgEmpty)
         | b0 :: _ =>
           if (b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = true then
             Except.error (.panic .sendMsgBadVersion)
           else
             have ns := (spqrDeps F K).encodeState
               { inner := some ((spqrDeps F K).statesIntoPb st1), versionNegotiation := vn?, chain := chainPb }
             have ok := if msgKey.isEmpty = true then none else some msgKey
             Except.ok { state := ns, msg := msgBytes, key := ok }) := by
  rcases x with ⟨index, msgKey, chainPb⟩; dsimp only
  cases (spqrDeps F K).msgSerialize msg index; · trivial
  dsimp only; split; · trivial
  rcases hmk with rfl | h32
  · rfl
  · have hne : msgKey.isEmpty = false := by cases msgKey <;> [simp at h32; rfl]
    dsimp only [SendKeyOk]; simp [hne, messageKeyToSalt?, h32]

theorem sendPanicsB_eq_sendPanicsPureB (F : ShaCompress) (K : MlKem) (stBs tape : List (BitVec 8)) :
    sendPanicsB (spqrDeps F K) (spqrHkdfWith F) stBs tape =
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stBs tape := by
  have hsendKey_len : ∀ ch1 ep ch2 idx mk,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult
        (CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) ch1 ep) = .ok (ch2, idx, mk) →
      mk.length = 32 := by
    intro ch1 ep ch2 idx mk hsk
    rw [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult_eq_ok] at hsk
    unfold CryptoVerification.LibsignalSpqrV1.Chain.sendKey at hsk; split at hsk; · nomatch hsk
    rcases except_bind_ok hsk with ⟨_, _, hsk⟩; dsimp only at hsk; split at hsk; · nomatch hsk
    rcases except_bind_ok hsk with ⟨⟨_, _, _⟩, hnk, hsk⟩
    rw [CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic_eq_ok] at hnk
    unfold CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKey at hnk
    rcases except_bind_ok hnk with ⟨⟨_, _, _, _⟩, hnki, hnk⟩
    have h32 := CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal_key_length F _ _ hnki
    injection hnk with hnk'; injection hsk with hsk'
    rcases Prod.mk.inj hnk' with ⟨_, hnk2⟩; rcases Prod.mk.inj (Prod.mk.inj hsk').2 with ⟨rfl, rfl⟩
    rw [← (Prod.mk.inj hnk2).2]; exact h32
  have hafter : ∀ statePb msg key st1,
      SendKeyOk (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) statePb msg key st1) := by
    intro statePb msg key st1; unfold sendAfterStates
    have hjp1 (vn? : Option CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB) (ch : Option CryptoVerification.LibsignalSpqrV1.Chain) :=
      sendKeyOk_jp1 F K msg key _ hsendKey_len (sendKeyOk_jp2 F K vn? msg st1) ch
    cases statePb.chain with
    | some pb =>
      refine sendKeyOk_bind _ _ fun c _ => ?_
      have hc := hjp1 statePb.versionNegotiation (some c); dsimp only [pure, Except.pure, bind, Except.bind] at hc ⊢; cases key <;> exact hc
    | none =>
      cases statePb.versionNegotiation with
      | none => trivial
      | some vn =>
        by_cases hslt : CryptoVerification.LibsignalSpqrV1.Version.v0.toI32.slt vn.minVersion = true
        · simp only [hslt, ↓reduceIte]; refine sendKeyOk_bind _ _ fun c _ => ?_
          have hc := hjp1 (some vn) (some c); dsimp only [pure, Except.pure, bind, Except.bind] at hc ⊢; cases key <;> exact hc
        · have hc := hjp1 (some vn) none
          simp only [hslt, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hc ⊢; exact hc
  unfold sendPanicsB sendPanicsPureB
  rcases hs : (send (spqrDeps F K) (spqrHkdfWith F) stBs tape).1 with e | s
  · cases e <;> rfl
  · suffices hok : SendKeyOk (.ok s) from hok
    rw [← hs]; clear hs hsendKey_len
    generalize spqrDeps F K = D at hafter ⊢; unfold send
    cases CryptoVerification.LibsignalSpqrV1.decodeState D stBs with | error _ => trivial | ok spb =>
    dsimp only; cases spb.inner with | none => rfl | some pb =>
    dsimp only; cases D.statesFromPb pb with | error _ => trivial | ok st0 =>
    dsimp only; rcases (D.8 st0 tape).1 with _ | ⟨m0, k0, s1⟩
    · trivial
    · exact hafter spb m0 k0 s1

end LibsignalBinary.Proofs.Cli.MainBridge4
