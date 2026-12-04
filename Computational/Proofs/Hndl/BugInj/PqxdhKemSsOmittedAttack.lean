/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.BugInj.HndlSplit -- proof-setup: allow-public-import
public import Computational.Specifications.Assumptions.KeyInd1KeyReal

/-!
# Post-Quantum HNDL Attack & Conditional Disproof for `pqxdh-kem-ss-omitted`

**Checked by Lean.** Models the exact `pqxdh-kem-ss-omitted` mutant handshake
(`third_party/libsignal/bug-injection/synthetic/patches/pqxdh-kem-ss-omitted/v0.105.4.diff`, where
`pqxdh_initiate` and `pqxdh_accept` still run Kyber-1024 encapsulation/decapsulation and emit
`kemCt` on the wire, but drop the 32-byte Kyber shared secret `ss` from the HKDF input key
material `secrets`), constructs the explicit 6-query straight-line `piMinHndl`-bounded HNDL
adversary `A_kemOmitted`, and proves:

1. **`A_kemOmitted_profileBounded`:** `A_kemOmitted P` strictly satisfies `HndlProfileBounded
   piMinHndl` (2 principals, 1 SPK+PQSPK bundle, 0 OPKs, 1 honest session, 1 `.revealDhSecrets`
   query, 1 `.testSession` query, 6 total online queries, 0 RO queries).
2. **`pqxdhKemSsOmitted_attack_adv`:** for every `WellFormedPrimitivesδ P`, `A_kemOmitted P`
   achieves exact post-quantum HNDL distinguishing advantage `1 - 1 / 2^768 > 1 / 4` against the
   mutant handshake `pqxdhKemSsOmittedHndlImpl`.
3. **`pqxdhKemSsOmitted_hndl_cond_disproof`:** applying `cond_disproof_hndl_piMin` yields a
   machine-checked post-quantum conditional disproof refuting `HndlSecure` of
   `pqxdh-kem-ss-omitted` under `StandardHndlHard` (no classical X25519 DH assumption). Note that
   classical Gap-DH security alone cannot catch this mutant because the three X25519 legs
   `dh1 ‖ dh2 ‖ dh3` remain in `secrets`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.BugInj.PqxdhKemSsOmittedAttack

open OracleComp OracleSpec
open scoped ENNReal
open SignalPqxdh (
  Bytes DRKey Primitives Setup SessionId
  PreKeyBundleInput HandshakeHdr AcceptKeysInput PrincipalEntry
  KeyIndInitiatorEntry KeyIndQuery KeyIndResponse keyIndSpec KeyIndState KeyIndAdversary
  F_X25519 encodeEC encodeKEM buildSecrets Model.acceptKeys
  WellFormedPrimitivesδ WellFormedKdf
  findHonestPrincipal resolveSigPk isHonestUncorruptedPeer checkBundleProvenance
  koskBundleOk koskSenderOk checkAndMarkKyberBaseKeySeen evalHkdfOrRo
  recordKeyIndResp keyIndPartnerRandKey? pqxdhKeyIndImpl
  isKeyIndInitStillFresh isKeyIndRoQuery isKeyIndSendQuery
  isKeyIndRecvQuery isKeyIndOnlineQuery isGameQuery
  word256ToBytes sampleBytes32 sampleScalar32 sampleCoins32 sampleRandom64
  sampleDRKey96 sampleKemKeyGen
)
open Computational.Proofs.Hndl.BugInj.HndlSplit (
  pqxdhHndlKeyIndExpForHandshake HndlKeyIndAdvantageFor
  KemIndCcaAdv HkdfPrfAdv HndlSecure HndlSecureInClass StandardHndlHard
  isKeyIndGenSpkQuery isKeyIndRevealDhQuery isKeyIndTestQuery
  HndlProfileBounded piMinHndlSetup piMinHndl
  cond_disproof_hndl_piMin cond_disproof_hndl_piMin_inClass
)

/-! ## 1. Exact `pqxdh-kem-ss-omitted` mutant handshake oracle -/

/-- Mutant PQXDH `secrets` assembly for `pqxdh-kem-ss-omitted`: keeps the 32-byte `0xFF` domain
    separator and all X25519 DH legs (`dh1 ‖ dh2 ‖ dh3 [‖ dh4]`) while omitting the 32-byte
    Kyber-1024 shared secret `ss` (`patches/pqxdh-kem-ss-omitted/v0.105.4.diff`). -/
@[expose] def buildSecretsKemOmitted (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) : Bytes :=
  match dh4? with
  | none     => F_X25519 ++ dh1 ++ dh2 ++ dh3
  | some dh4 => F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4

theorem buildSecretsKemOmitted_eq_buildSecrets_nil (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) :
    buildSecretsKemOmitted dh1 dh2 dh3 dh4? = buildSecrets dh1 dh2 dh3 dh4? [] := by
  cases dh4? <;> simp [buildSecretsKemOmitted, buildSecrets]

/-- Initiator step for the `pqxdh-kem-ss-omitted` mutant handshake (`useRo = false`): identical to
    `SignalPqxdh.runKeyIndInitiate false S P`, still running `P.kemEncaps` and placing `kemCt` in
    the wire header, except omitting `ss` from the HKDF input `secrets`. -/
@[expose] def runKeyIndInitiateKemOmitted (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.sessions.any (fun e => e.sid == sid) then
    return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return .noneResp
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return .noneResp
  let ekASk ← liftM sampleScalar32
  let kemCoins ← liftM sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let some (_ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return .noneResp
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecretsKemOmitted dh1 dh2 dh3 dh4?
  let (drKeyReal, roCache') ← liftM (evalHkdfOrRo false P st.roCache secrets)
  let hdr : HandshakeHdr := {
    ikAPk   := uEntry.ikAPk
    ekAPk   := ekAPk
    spkId   := bundle.spkId
    opkId?  := bundle.opkB?.map Prod.fst
    pqspkId := bundle.pqspkId
    kemCt   := kemCt
  }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid         := sid
    honestPeer  := honestPeer
    peerIkPk    := bundle.ikB
    peerSpkPk   := bundle.spkB
    peerOpkPk?  := bundle.opkB?.map Prod.snd
    peerPqspkPk := bundle.pqspkB
    spkHonest   := spkHon
    opkHonest   := opkHon
    pqspkHonest := pqspkHon
    ekASk       := ekASk
    fresh       := honestPeer.isSome
    drKeyReal   := drKeyReal
    drKeyRand   := drKeyReal
    hdr         := hdr
    tested      := false
  }
  let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
    | some k => pure k
    | none   => liftM sampleDRKey96
  set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions,
                roCache := roCache' }
  match findHonestPrincipal P st.principals bundle.ikB with
  | some _ => return .hdrResp hdr
  | none   => return .initUnfreshResp drKeyReal hdr

/-- One-key standard-model HNDL oracle for the `pqxdh-kem-ss-omitted` mutant handshake:
    matches `pqxdhHndlKeyIndImpl1Key` on every query except that both initiation (`initiateOPK`,
    `initiateNoOPK`) and acceptance (`acceptOPK`, `acceptNoOPK`) drop `ss` from `secrets`. -/
@[expose] def pqxdhKemSsOmittedHndlImpl (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q =>
  match q with
  | .initPrin u => do
    let st ← get
    if st.principals.any (fun (idx, _) => idx == u.val) then
      return .noneResp
    let secIKA0 ← liftM sampleScalar32
    let ikAPk := P.x25519Base secIKA0
    let entry : PrincipalEntry :=
      { secIKA0 := secIKA0, ikAPk := ikAPk,
        secIKAsign := secIKA0, ikSignPk := ikAPk, corrupted := false }
    set { st with principals := (u.val, entry) :: st.principals }
    return .initPrinResp ikAPk ikAPk
  | .initiateOPK u i bundle => do
    if bundle.opkB?.isNone then return .noneResp
    runKeyIndInitiateKemOmitted S P (.sendOPK u i) u bundle
  | .initiateNoOPK u i bundle => do
    if bundle.opkB?.isSome then return .noneResp
    runKeyIndInitiateKemOmitted S P (.sendNoOPK u i) u bundle
  | .acceptOPK k j o hdr => do
    let st ← get
    if !(hdr.spkId == UInt32.ofNat j.val &&
         hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == some (UInt32.ofNat o.val) &&
         hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if st.usedRecvOPK.contains (k.val, j.val, o.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return .noneResp
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
      | return .noneResp
    if oEntry.consumed then return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk       := kEntry.secIKA0
      ikBPk       := kEntry.ikAPk
      spkBSk      := bEntry.spkSk
      spkBPk      := bEntry.spkPk
      opkBSk?     := some oEntry.opkSk
      pqspkBSk    := bEntry.pqspkSk
      pqspkBPk    := bEntry.pqspkPk
      trustedPeer := true
      replayOk    := replayOk
      hdr         := hdr
    }
    let some _ := Model.acceptKeys P accInp | return .noneResp
    let some _ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk hdr.ekAPk
    let secrets := buildSecretsKemOmitted dh1 dh2 dh3 (some dh4)
    let (drKey, roCache') ← liftM (evalHkdfOrRo false P st.roCache secrets)
    let opkEntries' := st.opkEntries.map (fun (idx, e) =>
      if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
    set { st with
      opkEntries       := opkEntries'
      usedRecvOPK      := (k.val, j.val, o.val) :: st.usedRecvOPK
      seenKyberBaseKeys := usedTriples'
      roCache          := roCache' }
    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
    recordKeyIndResp S P {
      sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
    match findHonestPrincipal P st.principals hdr.ikAPk with
    | some _ => return .acceptFreshResp
    | none   => return .drKeyResp drKey
  | .acceptNoOPK k j l hdr => do
    let st ← get
    if !(hdr.spkId == UInt32.ofNat j.val &&
         hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == none &&
         hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk       := kEntry.secIKA0
      ikBPk       := kEntry.ikAPk
      spkBSk      := bEntry.spkSk
      spkBPk      := bEntry.spkPk
      opkBSk?     := none
      pqspkBSk    := bEntry.pqspkSk
      pqspkBPk    := bEntry.pqspkPk
      trustedPeer := true
      replayOk    := replayOk
      hdr         := hdr
    }
    let some _ := Model.acceptKeys P accInp | return .noneResp
    let some _ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let secrets := buildSecretsKemOmitted dh1 dh2 dh3 none
    let (drKey, roCache') ← liftM (evalHkdfOrRo false P st.roCache secrets)
    set { st with
      usedRecvNoOPK    := (k.val, j.val, l.val) :: st.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples'
      roCache          := roCache' }
    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
    recordKeyIndResp S P {
      sid := .recvNoOPK k j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
    match findHonestPrincipal P st.principals hdr.ikAPk with
    | some _ => return .acceptFreshResp
    | none   => return .drKeyResp drKey
  | q => pqxdhKeyIndImpl false S P q

/-! ## 2. Explicit straight-line `piMinHndl`-bounded attacker `A_kemOmitted` -/

/-- Principal `0` (Alice, initiator) in `piMinHndlSetup`. -/
@[expose] def aliceId : Fin piMinHndlSetup.N_id := ⟨0, by decide⟩

/-- Principal `1` (Bob, responder) in `piMinHndlSetup`. -/
@[expose] def bobId : Fin piMinHndlSetup.N_id := ⟨1, by decide⟩

/-- Bob's signed pre-key / Kyber-1024 pre-key bundle slot `0`. -/
@[expose] def bobSpk0 : Fin piMinHndlSetup.N_recv := ⟨0, by decide⟩

/-- Alice's No-OPK initiator session slot `0`. -/
@[expose] def aliceSess0 : Fin piMinHndlSetup.N_send_no_opk := ⟨0, by decide⟩

/-- The single honest session initiated by Alice toward Bob. -/
@[expose] def targetSid : SessionId piMinHndlSetup := .sendNoOPK aliceId aliceSess0

/-- Emit a single `KeyIndQuery` in `OracleComp (unifSpec + keyIndSpec piMinHndlSetup)`. -/
@[expose] def qGame (q : KeyIndQuery piMinHndlSetup) :
    OracleComp (unifSpec + keyIndSpec piMinHndlSetup) KeyIndResponse :=
  liftM (OracleSpec.query (spec := unifSpec + keyIndSpec piMinHndlSetup) (.inr q))

/-- Explicit straight-line post-quantum HNDL attacker against `pqxdh-kem-ss-omitted`:
    1. Registers Alice (`0`) and Bob (`1`) and Bob's SPK+PQSPK bundle `(1, 0)`.
    2. Initiates 1 honest No-OPK session `targetSid` from Alice to Bob.
    3. Calls `.revealDhSecrets` to obtain the leaked X25519 scalars `(skB, skA, spkSk, ekASk)`.
    4. Calls `.testSession targetSid` to receive `dkTest` (real when `b = true`, uniform 96B when
       `b = false`).
    5. Recomputes `dh1, dh2, dh3` locally from the leaked X25519 scalars, runs `P.hkdfDerive96` on
       `buildSecretsKemOmitted dh1 dh2 dh3 none`, and outputs `decide (dkTest == dkComputed)`. -/
@[expose] def A_kemOmitted (P : Primitives) : KeyIndAdversary piMinHndlSetup where
  run := do
    let _ ← qGame (.initPrin aliceId)
    let _ ← qGame (.initPrin bobId)
    let respBundle ← qGame (.genSPK bobId bobSpk0)
    match respBundle with
    | .bundleResp bundle =>
      let _ ← qGame (.initiateNoOPK aliceId aliceSess0 bundle)
      let respDh ← qGame .revealDhSecrets
      match respDh with
      | .dhSecretsResp [skB, skA] [spkSk] _ [ekASk] =>
        let respTest ← qGame (.testSession targetSid)
        match respTest with
        | .drKeyResp dkTest =>
          let ikBPk := P.x25519Base skB
          let spkPk := P.x25519Base spkSk
          let dh1 := P.x25519 skA spkPk
          let dh2 := P.x25519 ekASk ikBPk
          let dh3 := P.x25519 ekASk spkPk
          let dkComputed := P.hkdfDerive96 (buildSecretsKemOmitted dh1 dh2 dh3 none)
          return decide (dkTest == dkComputed)
        | _ => return false
      | _ => return false
    | _ => return false

private theorem isQueryBoundP_qGame_bind
    {p : (Nat ⊕ KeyIndQuery piMinHndlSetup) → Prop} [DecidablePred p]
    (q : KeyIndQuery piMinHndlSetup)
    (k : KeyIndResponse → OracleComp (unifSpec + keyIndSpec piMinHndlSetup) Bool)
    (n : Nat)
    (hcan : ¬ p (.inr q) ∨ 0 < n)
    (hk : ∀ r, OracleComp.IsQueryBoundP (k r) p (if p (.inr q) then n - 1 else n)) :
    OracleComp.IsQueryBoundP (qGame q >>= k) p n := by
  rw [OracleComp.isQueryBoundP_def, qGame, OracleComp.isQueryBound_query_bind_iff]
  exact ⟨hcan, hk⟩

private theorem isQueryBoundP_A_kemOmitted (P : Primitives)
    (p : (Nat ⊕ KeyIndQuery piMinHndlSetup) → Prop) [DecidablePred p]
    (c1 c2 c3 c4 c5 c6 n : Nat)
    (h1 : (if p (.inr (.initPrin aliceId)) then 1 else 0) ≤ c1)
    (h2 : (if p (.inr (.initPrin bobId)) then 1 else 0) ≤ c2)
    (h3 : (if p (.inr (.genSPK bobId bobSpk0)) then 1 else 0) ≤ c3)
    (h4 : ∀ b, (if p (.inr (.initiateNoOPK aliceId aliceSess0 b)) then 1 else 0) ≤ c4)
    (h5 : (if p (.inr .revealDhSecrets) then 1 else 0) ≤ c5)
    (h6 : (if p (.inr (.testSession targetSid)) then 1 else 0) ≤ c6)
    (hsum : c1 + c2 + c3 + c4 + c5 + c6 ≤ n) :
    OracleComp.IsQueryBoundP (A_kemOmitted P).run p n := by
  have step : ∀ (q : KeyIndQuery piMinHndlSetup) (c rem m : Nat)
      {k : KeyIndResponse → OracleComp (unifSpec + keyIndSpec piMinHndlSetup) Bool},
      (if p (.inr q) then 1 else 0) ≤ c →
      c + rem ≤ m →
      (∀ r m', rem ≤ m' → OracleComp.IsQueryBoundP (k r) p m') →
      OracleComp.IsQueryBoundP (qGame q >>= k) p m := by
    intro q c rem m k hc hm hk
    apply isQueryBoundP_qGame_bind
    · by_cases hp : p (.inr q)
      · right; simp only [hp, ↓reduceIte] at hc; omega
      · exact Or.inl hp
    · intro r
      apply hk r
      by_cases hp : p (.inr q)
      · simp only [hp, ↓reduceIte] at hc ⊢; omega
      · simp only [hp, ↓reduceIte]; omega
  unfold A_kemOmitted
  apply step _ c1 (c2 + c3 + c4 + c5 + c6) n h1 (by omega)
  intro _ m1 hm1
  apply step _ c2 (c3 + c4 + c5 + c6) m1 h2 (by omega)
  intro _ m2 hm2
  apply step _ c3 (c4 + c5 + c6) m2 h3 (by omega)
  intro rB m3 hm3
  cases rB <;> try exact trivial
  case bundleResp bundle =>
    apply step _ c4 (c5 + c6) m3 (h4 bundle) (by omega)
    intro _ m4 hm4
    apply step _ c5 c6 m4 h5 (by omega)
    intro rDh m5 hm5
    cases rDh with
    | dhSecretsResp iks spks opks eks =>
      cases iks with
      | nil => exact trivial
      | cons skB iks1 =>
        cases iks1 with
        | nil => exact trivial
        | cons skA iks2 =>
          cases iks2 with
          | cons _ _ => exact trivial
          | nil =>
            cases spks with
            | nil => exact trivial
            | cons spkSk spks1 =>
              cases spks1 with
              | cons _ _ => exact trivial
              | nil =>
                cases eks with
                | nil => exact trivial
                | cons ekASk eks1 =>
                  cases eks1 with
                  | cons _ _ => exact trivial
                  | nil =>
                    apply step _ c6 0 m5 h6 (by omega)
                    intro rT _ _
                    cases rT <;> exact trivial
    | _ => exact trivial

/-- `A_kemOmitted P` strictly respects the minimal post-quantum HNDL attack profile `piMinHndl`. -/
theorem A_kemOmitted_profileBounded (P : Primitives) :
    HndlProfileBounded piMinHndl (A_kemOmitted P) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact isQueryBoundP_A_kemOmitted P isKeyIndRoQuery 0 0 0 0 0 0 0
      (by simp [isKeyIndRoQuery]) (by simp [isKeyIndRoQuery]) (by simp [isKeyIndRoQuery])
      (fun _ => by simp [isKeyIndRoQuery]) (by simp [isKeyIndRoQuery])
      (by simp [isKeyIndRoQuery]) (by omega)
  · exact isQueryBoundP_A_kemOmitted P isKeyIndSendQuery 0 0 0 1 0 0 piMinHndlSetup.N_send_tot
      (by simp [isKeyIndSendQuery]) (by simp [isKeyIndSendQuery]) (by simp [isKeyIndSendQuery])
      (fun _ => by simp [isKeyIndSendQuery]) (by simp [isKeyIndSendQuery])
      (by simp [isKeyIndSendQuery]) (by decide)
  · exact isQueryBoundP_A_kemOmitted P isKeyIndRecvQuery 0 0 0 0 0 0 piMinHndlSetup.N_recv_tot
      (by simp [isKeyIndRecvQuery]) (by simp [isKeyIndRecvQuery]) (by simp [isKeyIndRecvQuery])
      (fun _ => by simp [isKeyIndRecvQuery]) (by simp [isKeyIndRecvQuery])
      (by simp [isKeyIndRecvQuery]) (by decide)
  · exact isQueryBoundP_A_kemOmitted P (fun q => isGameQuery q = true) 1 1 1 1 1 1 6
      (by simp [isGameQuery]) (by simp [isGameQuery]) (by simp [isGameQuery])
      (fun _ => by simp [isGameQuery]) (by simp [isGameQuery])
      (by simp [isGameQuery]) (by omega)
  · exact isQueryBoundP_A_kemOmitted P isKeyIndOnlineQuery 1 1 1 1 1 1 6
      (by simp [isKeyIndOnlineQuery]) (by simp [isKeyIndOnlineQuery])
      (by simp [isKeyIndOnlineQuery]) (fun _ => by simp [isKeyIndOnlineQuery])
      (by simp [isKeyIndOnlineQuery]) (by simp [isKeyIndOnlineQuery]) (by omega)
  · exact isQueryBoundP_A_kemOmitted P isKeyIndGenSpkQuery 0 0 1 0 0 0 1
      (by simp [isKeyIndGenSpkQuery]) (by simp [isKeyIndGenSpkQuery])
      (by simp [isKeyIndGenSpkQuery]) (fun _ => by simp [isKeyIndGenSpkQuery])
      (by simp [isKeyIndGenSpkQuery]) (by simp [isKeyIndGenSpkQuery]) (by omega)
  · exact isQueryBoundP_A_kemOmitted P isKeyIndSendQuery 0 0 0 1 0 0 1
      (by simp [isKeyIndSendQuery]) (by simp [isKeyIndSendQuery]) (by simp [isKeyIndSendQuery])
      (fun _ => by simp [isKeyIndSendQuery]) (by simp [isKeyIndSendQuery])
      (by simp [isKeyIndSendQuery]) (by omega)
  · exact isQueryBoundP_A_kemOmitted P isKeyIndRevealDhQuery 0 0 0 0 1 0 1
      (by simp [isKeyIndRevealDhQuery]) (by simp [isKeyIndRevealDhQuery])
      (by simp [isKeyIndRevealDhQuery]) (fun _ => by simp [isKeyIndRevealDhQuery])
      (by simp [isKeyIndRevealDhQuery]) (by simp [isKeyIndRevealDhQuery]) (by omega)
  · exact isQueryBoundP_A_kemOmitted P isKeyIndTestQuery 0 0 0 0 0 1 1
      (by simp [isKeyIndTestQuery]) (by simp [isKeyIndTestQuery]) (by simp [isKeyIndTestQuery])
      (fun _ => by simp [isKeyIndTestQuery]) (by simp [isKeyIndTestQuery])
      (by simp [isKeyIndTestQuery]) (by omega)

/-! ## 3. Exact uniform 96-byte `DRKey` hit probability (`1 / 2^768`) -/

private theorem word256ToBytes_length (w : BitVec 256) : (word256ToBytes w).length = 32 := by
  simp [word256ToBytes]

private theorem word256ToBytes_getElem (w : BitVec 256) (i : Nat) (hi : i < 32) :
    (word256ToBytes w)[i]'(by rw [word256ToBytes_length]; exact hi) =
      UInt8.ofNat ((w.toNat >>> (8 * i)) % 256) := by
  unfold word256ToBytes
  rw [List.getElem_ofFn]

private theorem word256ToBytes_inj : Function.Injective word256ToBytes := by
  intro w w' h
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 256
  · have hi : j / 8 < 32 := by omega
    have hbyte : (word256ToBytes w)[j / 8]'(by rw [word256ToBytes_length]; exact hi) =
        (word256ToBytes w')[j / 8]'(by rw [word256ToBytes_length]; exact hi) := by
      simp [h]
    rw [word256ToBytes_getElem w (j / 8) hi, word256ToBytes_getElem w' (j / 8) hi] at hbyte
    have hnat : (w.toNat >>> (8 * (j / 8))) % (2 ^ 8) =
        (w'.toNat >>> (8 * (j / 8))) % (2 ^ 8) := by
      have hval := congrArg UInt8.toNat hbyte
      simpa [UInt8.toNat_ofNat] using hval
    have hmod : j % 8 < 8 := Nat.mod_lt j (by decide)
    have hbit := congrArg (fun x => x.testBit (j % 8)) hnat
    simp only [Nat.testBit_mod_two_pow, hmod, decide_true, Bool.true_and,
      Nat.testBit_shiftRight, Nat.div_add_mod] at hbit
    exact hbit
  · rw [Nat.testBit_lt_two_pow
        (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le w'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]

private def bytesToNatLE : Bytes → Nat
  | []      => 0
  | x :: xs => x.toNat + 256 * bytesToNatLE xs

private theorem bytesToNatLE_lt (bs : Bytes) : bytesToNatLE bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => decide
  | cons x xs ih =>
    have hx : x.toNat < 256 := x.toBitVec.isLt
    simp only [bytesToNatLE, List.length_cons, Nat.mul_add, Nat.mul_one, pow_add]
    have h256 : 2 ^ 8 = 256 := by decide
    rw [h256]
    omega

private theorem bytesToNatLE_shift_mod (bs : Bytes) :
    ∀ (i : Nat) (hi : i < bs.length),
      (bytesToNatLE bs >>> (8 * i)) % 256 = bs[i].toNat := by
  induction bs with
  | nil => intro i hi; cases hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      have hx : x.toNat < 256 := x.toBitVec.isLt
      simp only [bytesToNatLE, Nat.mul_zero, Nat.shiftRight_zero, List.getElem_cons_zero]
      omega
    | succ i' =>
      have hx : x.toNat < 256 := x.toBitVec.isLt
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hdiv : bytesToNatLE (x :: xs) >>> (8 * (i' + 1)) =
          bytesToNatLE xs >>> (8 * i') := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_add, Nat.mul_one,
          pow_add, Nat.mul_comm (2 ^ (8 * i')) (2 ^ 8), ← Nat.div_div_eq_div_mul]
        have hstep : bytesToNatLE (x :: xs) / 2 ^ 8 = bytesToNatLE xs := by
          simp only [bytesToNatLE]
          have h256 : 2 ^ 8 = 256 := by decide
          rw [h256]
          omega
        rw [hstep]
      rw [hdiv]
      exact ih i' hi'

private theorem word256ToBytes_surj_len32 (b : Bytes) (hb : b.length = 32) :
    ∃ w : BitVec 256, word256ToBytes w = b := by
  refine ⟨BitVec.ofNat 256 (bytesToNatLE b), ?_⟩
  have hlt : bytesToNatLE b < 2 ^ 256 := by
    have h := bytesToNatLE_lt b
    rw [hb] at h
    exact h
  apply List.ext_getElem
  · rw [word256ToBytes_length, hb]
  · intro i h1 h2
    have hi : i < 32 := by rw [hb] at h2; exact h2
    rw [word256ToBytes_getElem _ i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      bytesToNatLE_shift_mod b i h2, UInt8.ofNat_toNat]

private theorem evalDist_bind_const_prob {α β : Type}
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (mx : ProbComp α) (f : α → ProbComp β) (s : Set β) (c : ℝ≥0∞)
    (hf : ∀ x, 𝒟[f x] s = c) :
    𝒟[mx >>= f] s = c := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
      Measurable.of_discrete.aemeasurable]
  simp only [hf, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

private theorem evalDist_sampleBytes32_singleton
    [MeasurableSpace Bytes] [DiscreteMeasurableSpace Bytes]
    (target : Bytes) (ht : target.length = 32) :
    𝒟[sampleBytes32] {target} = 1 / (2 : ℝ≥0∞) ^ 256 := by
  obtain ⟨w₀, hw₀⟩ := word256ToBytes_surj_len32 target ht
  unfold sampleBytes32
  rw [evalDist_map_apply_of_discrete _ _ MeasurableSet.of_discrete]
  have hpre : word256ToBytes ⁻¹' {target} = {w : BitVec 256 | w = w₀} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro hw; exact word256ToBytes_inj (hw.trans hw₀.symm)
    · rintro rfl; exact hw₀
  rw [hpre, ← prEvent_eq_evalDist_of_discrete, SampleableType.prEvent_uniformSample]
  have hcard : (Fintype.card (BitVec 256) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
    simp only [Fintype.card_bitVec]
    norm_num
  have hfilt : (Finset.univ.filter (fun w : BitVec 256 => w = w₀)).card = 1 := by
    have : Finset.univ.filter (fun w : BitVec 256 => w = w₀) = {w₀} := by
      ext w; simp
    rw [this, Finset.card_singleton]
  simp only [hfilt, hcard, Nat.cast_one]

private theorem evalDist_sampleBytes32_eq_bool (target : Bytes) (ht : target.length = 32) :
    𝒟[do let x ← sampleBytes32; pure (decide (x == target))] {true} = 1 / (2 : ℝ≥0∞) ^ 256 := by
  let _ : MeasurableSpace Bytes := ⊤
  have _ : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
  have hmap : (do let x ← sampleBytes32; pure (decide (x == target))) =
      (fun x => decide (x == target)) <$> sampleBytes32 := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hmap, evalDist_map_apply_of_discrete _ _ (measurableSet_singleton true)]
  have hpre : (fun x : Bytes => decide (x == target)) ⁻¹' {true} = {target} := by
    ext x; simp
  rw [hpre]
  exact evalDist_sampleBytes32_singleton target ht

private theorem evalDist_bind_if_eq_singleton {α : Type} [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp α) (a : α) (c : ℝ≥0∞) (f : α → ProbComp Bool)
    (hf : ∀ x, 𝒟[f x] {true} = if x = a then c else 0) :
    𝒟[mx >>= f] {true} = c * 𝒟[mx] {a} := by
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (measurableSet_singleton true)
      Measurable.of_discrete.aemeasurable]
  have hfn : (fun x => 𝒟[f x] {true}) = Set.indicator {a} (fun _ => c) := by
    funext x
    by_cases hx : x = a
    · subst hx; simp [hf]
    · simp [hf, hx]
  rw [hfn, MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete]

private theorem evalDist_sampleDRKey96_eq_target (target : DRKey)
    (h1 : target.rootKey.length = 32) (h2 : target.chainKey.length = 32)
    (h3 : target.pqrKey.length = 32) :
    𝒟[do let dk ← sampleDRKey96; pure (decide (dk == target))] {true} =
      1 / (2 : ℝ≥0∞) ^ 768 := by
  let _ : MeasurableSpace Bytes := ⊤
  have _ : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
  unfold sampleDRKey96
  simp only [bind_assoc, pure_bind]
  have hstep1 : ∀ rk ck : Bytes,
      𝒟[do
        let pk ← sampleBytes32
        pure (decide ({ rootKey := rk, chainKey := ck, pqrKey := pk : DRKey } == target))] {true} =
      if rk = target.rootKey ∧ ck = target.chainKey then 1 / (2 : ℝ≥0∞) ^ 256 else 0 := by
    intro rk ck
    by_cases hrc : rk = target.rootKey ∧ ck = target.chainKey
    · rcases hrc with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hbind : (do
          let pk ← sampleBytes32
          pure (decide ({ rootKey := target.rootKey, chainKey := target.chainKey, pqrKey := pk : DRKey } == target))) =
          (do let pk ← sampleBytes32; pure (decide (pk == target.pqrKey))) := by
        congr 1; funext pk
        cases target
        simp only [beq_iff_eq, DRKey.mk.injEq, true_and]
      rw [hbind]
      exact evalDist_sampleBytes32_eq_bool target.pqrKey h3
    · simp only [hrc, ↓reduceIte]
      have hbind : (do
          let pk ← sampleBytes32
          pure (decide ({ rootKey := rk, chainKey := ck, pqrKey := pk : DRKey } == target))) =
          (do let _ ← sampleBytes32; pure false) := by
        congr 1; funext pk
        have hne : ({ rootKey := rk, chainKey := ck, pqrKey := pk : DRKey } == target) = false := by
          cases target
          simp only [beq_eq_false_iff_ne, ne_eq, DRKey.mk.injEq, not_and]
          intro h1' h2' _; exact hrc ⟨h1', h2'⟩
        simp [hne]
      rw [hbind, evalDist_bind_const_prob sampleBytes32 (fun _ => pure false) {true} 0 (by intro _; simp)]
  have hstep2 : ∀ rk : Bytes,
      𝒟[do
        let ck ← sampleBytes32
        let pk ← sampleBytes32
        pure (decide ({ rootKey := rk, chainKey := ck, pqrKey := pk : DRKey } == target))] {true} =
      if rk = target.rootKey then (1 / (2 : ℝ≥0∞) ^ 256) * (1 / (2 : ℝ≥0∞) ^ 256) else 0 := by
    intro rk
    by_cases hr : rk = target.rootKey
    · simp only [hr, ↓reduceIte]
      rw [evalDist_bind_if_eq_singleton sampleBytes32 target.chainKey (1 / (2 : ℝ≥0∞) ^ 256) _
        (fun ck => by simpa [hr] using hstep1 rk ck),
        evalDist_sampleBytes32_singleton target.chainKey h2]
    · simp only [hr, ↓reduceIte]
      exact evalDist_bind_const_prob sampleBytes32 _ {true} 0 (fun ck => by
        simpa [hr] using hstep1 rk ck)
  rw [evalDist_bind_if_eq_singleton sampleBytes32 target.rootKey
    ((1 / (2 : ℝ≥0∞) ^ 256) * (1 / (2 : ℝ≥0∞) ^ 256)) _ hstep2,
    evalDist_sampleBytes32_singleton target.rootKey h1]
  have h256_top : (2 : ℝ≥0∞) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [one_div, one_div,
    ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl h256_top),
    ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.mul_ne_top h256_top h256_top)),
    ← pow_add, ← pow_add]

private theorem hkdfDerive96_field_lengths (P : Primitives) (hKdf : WellFormedKdf P)
    (secrets : Bytes) :
    (P.hkdfDerive96 secrets).rootKey.length = 32 ∧
    (P.hkdfDerive96 secrets).chainKey.length = 32 ∧
    (P.hkdfDerive96 secrets).pqrKey.length = 32 := by
  rw [hKdf.hkdfDerive96_eq_ref]
  simp [SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref, SignalPqxdh.hmacSha256Ref,
    SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length]

/-! ## 4. Exact symbolic execution of `A_kemOmitted` & `pqxdhKemSsOmitted_attack_adv` -/

private def attackRealBranch (P : Primitives) : ProbComp Bool := do
  let skA ← sampleScalar32
  let skB ← sampleScalar32
  let spkSk ← sampleScalar32
  let _rSpk ← sampleRandom64
  let _seed ← sampleRandom64
  let _rPq ← sampleRandom64
  let ekASk ← sampleScalar32
  let _wCoins ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let _drKeyRand ← sampleDRKey96
  let dkReal := P.hkdfDerive96 (buildSecretsKemOmitted
    (P.x25519 skA (P.x25519Base spkSk))
    (P.x25519 ekASk (P.x25519Base skB))
    (P.x25519 ekASk (P.x25519Base spkSk))
    none)
  return decide (dkReal == dkReal)

private def attackRandBranch (P : Primitives) : ProbComp Bool := do
  let skA ← sampleScalar32
  let skB ← sampleScalar32
  let spkSk ← sampleScalar32
  let _rSpk ← sampleRandom64
  let _seed ← sampleRandom64
  let _rPq ← sampleRandom64
  let ekASk ← sampleScalar32
  let _wCoins ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let drKeyRand ← sampleDRKey96
  let dkReal := P.hkdfDerive96 (buildSecretsKemOmitted
    (P.x25519 skA (P.x25519Base spkSk))
    (P.x25519 ekASk (P.x25519Base skB))
    (P.x25519 ekASk (P.x25519Base spkSk))
    none)
  return decide (drKeyRand == dkReal)

private theorem attackRealBranch_prob_true (P : Primitives) :
    𝒟[attackRealBranch P] {true} = 1 := by
  unfold attackRealBranch
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  simp

private theorem attackRandBranch_prob_true (P : Primitives) (hKdf : WellFormedKdf P) :
    𝒟[attackRandBranch P] {true} = 1 / (2 : ℝ≥0∞) ^ 768 := by
  unfold attackRandBranch
  apply evalDist_bind_const_prob; intro skA
  apply evalDist_bind_const_prob; intro skB
  apply evalDist_bind_const_prob; intro spkSk
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro _
  apply evalDist_bind_const_prob; intro ekASk
  apply evalDist_bind_const_prob; intro _
  have hlen := hkdfDerive96_field_lengths P hKdf (buildSecretsKemOmitted
    (P.x25519 skA (P.x25519Base spkSk))
    (P.x25519 ekASk (P.x25519Base skB))
    (P.x25519 ekASk (P.x25519Base spkSk))
    none)
  exact evalDist_sampleDRKey96_eq_target _ hlen.1 hlen.2.1 hlen.2.2

private theorem simulateQ_qGame_bind {σ : Type}
    (ki : QueryImpl (keyIndSpec piMinHndlSetup) (StateT σ ProbComp))
    (q : KeyIndQuery piMinHndlSetup)
    (k : KeyIndResponse → OracleComp (unifSpec + keyIndSpec piMinHndlSetup) Bool)
    (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
      (qGame q >>= k)).run st =
    (ki q).run st >>= fun p =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + ki)
        (k p.1)).run p.2 := by
  rw [qGame, simulateQ_query_bind, StateT.run_bind]
  rfl

private theorem pqxdhKemSsOmitted_exp_inner_eq (P : Primitives) (hP : WellFormedPrimitivesδ P)
    (secb : Bool) :
    (do
      let (b', finalSt) ←
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState piMinHndlSetup) ProbComp) +
            pqxdhKemSsOmittedHndlImpl piMinHndlSetup P)
          (A_kemOmitted P).run).run (KeyIndState.empty piMinHndlSetup secb)
      let allTestedClean :=
        finalSt.sessions.all (fun s =>
          !s.tested ||
            isKeyIndInitStillFresh P false finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
        finalSt.respSessions.all (fun r =>
          !r.tested ||
            SignalPqxdh.isKeyIndRespStillFresh P false finalSt.principals finalSt.spkBundles finalSt.sessions r)
      if !allTestedClean then
        let coin ← $ᵗ Bool
        return coin
      else
        return (b' == secb)) =
    (do
      let skA ← sampleScalar32
      let skB ← sampleScalar32
      let spkSk ← sampleScalar32
      let _rSpk ← sampleRandom64
      let _seed ← sampleRandom64
      let _rPq ← sampleRandom64
      let ekASk ← sampleScalar32
      let _wCoins ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let drKeyRand ← sampleDRKey96
      let dkReal := P.hkdfDerive96 (buildSecretsKemOmitted
        (P.x25519 skA (P.x25519Base spkSk))
        (P.x25519 ekASk (P.x25519Base skB))
        (P.x25519 ekASk (P.x25519Base spkSk))
        none)
      return (decide ((if secb then dkReal else drKeyRand) == dkReal) == secb)) := by
  dsimp only [A_kemOmitted]
  -- Step 1: `.initPrin aliceId`
  rw [simulateQ_qGame_bind]
  simp only [pqxdhKemSsOmittedHndlImpl, KeyIndState.empty, aliceId, List.any_nil,
    Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_set,
    StateT.run_pure, StateT.run_monadLift, bind_assoc, pure_bind]
  congr 1; funext skA
  -- Step 2: `.initPrin bobId`
  rw [simulateQ_qGame_bind]
  simp only [pqxdhKemSsOmittedHndlImpl, bobId, List.any_cons, List.any_nil,
    show (0 == 1) = false by decide, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
    bind_assoc, pure_bind]
  congr 1; funext skB
  -- Step 3: `.genSPK bobId bobSpk0`
  rw [simulateQ_qGame_bind]
  simp only [pqxdhKemSsOmittedHndlImpl, pqxdhKeyIndImpl, bobSpk0,
    List.any_nil, List.find?_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
    bind_assoc, pure_bind]
  congr 1; funext spkSk
  congr 1; funext rSpk
  simp only [monadLift_self, sampleKemKeyGen, bind_assoc, pure_bind]
  congr 1; funext seed
  congr 1; funext rPq
  -- Step 4: `.initiateNoOPK aliceId aliceSess0 bundle`
  rw [simulateQ_qGame_bind]
  have hFindBob :
      findHonestPrincipal P
        [(1, { secIKA0 := skB, ikAPk := P.x25519Base skB,
               secIKAsign := skB, ikSignPk := P.x25519Base skB, corrupted := false }),
         (0, { secIKA0 := skA, ikAPk := P.x25519Base skA,
               secIKAsign := skA, ikSignPk := P.x25519Base skA, corrupted := false })]
        (P.x25519Base skB) =
      some (1, { secIKA0 := skB, ikAPk := P.x25519Base skB,
                 secIKAsign := skB, ikSignPk := P.x25519Base skB, corrupted := false }) := by
    simp [findHonestPrincipal]
  have hSig1 :
      P.sigVerify (P.x25519Base skB) (encodeEC (P.x25519Base spkSk))
        (P.sigSign skB (encodeEC (P.x25519Base spkSk)) rSpk) = true := by
    simpa [hP.sigPkGen_eq_x25519Base] using hP.sig_corr skB (encodeEC (P.x25519Base spkSk)) rSpk
  have hSig2 :
      P.sigVerify (P.x25519Base skB) (encodeKEM (P.kemKeyGen seed).1)
        (P.sigSign skB (encodeKEM (P.kemKeyGen seed).1) rPq) = true := by
    simpa [hP.sigPkGen_eq_x25519Base] using hP.sig_corr skB (encodeKEM (P.kemKeyGen seed).1) rPq
  simp only [pqxdhKemSsOmittedHndlImpl, runKeyIndInitiateKemOmitted, evalHkdfOrRo,
    aliceSess0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    List.any_nil, List.find?_cons, show (1 == 0) = false by decide,
    koskBundleOk, SignalPqxdh.isGameIdKey, SignalPqxdh.isGameSpk, hFindBob,
    Option.isSome_some, Bool.true_or, List.any_cons, beq_self_eq_true, Bool.and_self,
    Bool.not_true, resolveSigPk, hSig1, hSig2,
    StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
    bind_assoc, pure_bind]
  congr 1; funext ekASk
  simp only [sampleCoins32, sampleBytes32, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  congr 1; funext wCoins
  have hEncSome : (P.kemEncaps (P.kemKeyGen seed).1 (word256ToBytes wCoins)).isSome = true :=
    hP.kemEncaps_isSome (P.kemKeyGen seed).1 (word256ToBytes wCoins)
      (hP.kemKeyGen_valid seed).1 (word256ToBytes_length wCoins)
  obtain ⟨⟨ss, kemCt⟩, hEnc⟩ := Option.isSome_iff_exists.mp hEncSome
  simp only [hEnc, Option.map_none, isHonestUncorruptedPeer, checkBundleProvenance,
    hFindBob, Bool.not_false, ↓reduceIte, List.any_cons, beq_self_eq_true, Bool.and_self,
    keyIndPartnerRandKey?, List.find?_nil,
    StateT.run_bind, StateT.run_set, StateT.run_pure, StateT.run_monadLift, monadLift_self,
    bind_assoc, pure_bind]
  -- Steps 5–6 (`.revealDhSecrets`, `.testSession`) and end-of-game freshness are purely
  -- deterministic (no further random draws), so the remaining continuation matches directly.
  congr 1

private theorem pqxdhKemSsOmitted_exp_eq_branches (P : Primitives) (hP : WellFormedPrimitivesδ P) :
    pqxdhHndlKeyIndExpForHandshake piMinHndl.setup P
      (pqxdhKemSsOmittedHndlImpl piMinHndl.setup P) (A_kemOmitted P) =
    (do
      let secb ← ($ᵗ Bool : ProbComp Bool)
      let z ← if secb then attackRealBranch P else attackRandBranch P
      pure (secb == z)) := by
  unfold pqxdhHndlKeyIndExpForHandshake
  congr 1
  funext secb
  refine (pqxdhKemSsOmitted_exp_inner_eq P hP secb).trans ?_
  cases secb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, attackRealBranch, attackRandBranch,
      bind_assoc, pure_bind, Bool.beq_comm]

/-- Exact distinguishing advantage of `A_kemOmitted` against `pqxdh-kem-ss-omitted`:
    `Adv = 1 - 1 / 2^768`. -/
theorem pqxdhKemSsOmitted_attack_adv_eq (P : Primitives) (hP : WellFormedPrimitivesδ P) :
    HndlKeyIndAdvantageFor piMinHndl.setup P
      (pqxdhKemSsOmittedHndlImpl piMinHndl.setup P) (A_kemOmitted P) =
    1 - 1 / (2 : ℝ≥0∞) ^ 768 := by
  unfold HndlKeyIndAdvantageFor
  rw [pqxdhKemSsOmitted_exp_eq_branches P hP,
    evalDist_boolBias_bind_uniformBool (attackRealBranch P) (attackRandBranch P)]
  unfold MeasureTheory.Measure.boolDist ENNReal.absDiff
  rw [attackRealBranch_prob_true P, attackRandBranch_prob_true P hP.toWellFormedKdf]
  have hle : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 768 ≤ 1 := by
    rw [one_div]
    exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
  rw [tsub_eq_zero_of_le hle, add_zero]

/-- Strict gap above `piMinHndl.threshold = 1 / 4`: `1 / 4 < 1 - 1 / 2^768`. -/
theorem quarter_lt_one_sub_two_pow_neg768 :
    piMinHndl.threshold < 1 - 1 / (2 : ℝ≥0∞) ^ 768 := by
  change (1 : ℝ≥0∞) / 4 < 1 - 1 / (2 : ℝ≥0∞) ^ 768
  have h4le : (4 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 768 := by
    calc (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 2 := by norm_num
      _ ≤ (2 : ℝ≥0∞) ^ 768 := pow_le_pow_right₀ (by norm_num) (by decide)
  have h768 : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 768 ≤ (1 : ℝ≥0∞) / 4 := by
    rw [one_div, one_div]
    exact ENNReal.inv_le_inv.mpr h4le
  have h768_ne_top : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 768 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) h768
  have hquarter_lt_half : (1 : ℝ≥0∞) / 4 + (1 : ℝ≥0∞) / 4 < 1 := by
    have hsum : (1 : ℝ≥0∞) / 4 + (1 : ℝ≥0∞) / 4 = (1 : ℝ≥0∞) / 2 := by
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
        show (2 : ℝ≥0∞) / 4 = (2 * 1) / (2 * 2) by norm_num,
        ENNReal.mul_div_mul_left _ _ (by norm_num) ENNReal.ofNat_ne_top]
    rw [hsum, one_div]
    exact ENNReal.inv_lt_one.mpr (by norm_num)
  have hsum_lt : (1 : ℝ≥0∞) / 4 + (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 768 < 1 :=
    lt_of_le_of_lt (add_le_add_right h768 _) hquarter_lt_half
  have h768_le_one : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 768 ≤ 1 := by
    rw [one_div]; exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
  by_contra hnot
  have hge : 1 - (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 768 ≤ (1 : ℝ≥0∞) / 4 := not_lt.mp hnot
  have hadd := add_le_add_left hge ((1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 768)
  rw [tsub_add_cancel_of_le h768_le_one] at hadd
  exact not_lt_of_ge hadd hsum_lt

/-- **Combined attack theorem (`pqxdhKemSsOmitted_attack_adv`):**
    `A_kemOmitted P` respects `piMinHndl` AND achieves exact post-quantum HNDL distinguishing
    advantage `1 - 2^(-768) > 1 / 4` against `pqxdh-kem-ss-omitted`. -/
theorem pqxdhKemSsOmitted_attack_adv (P : Primitives) (hP : WellFormedPrimitivesδ P) :
    HndlProfileBounded piMinHndl (A_kemOmitted P) ∧
    HndlKeyIndAdvantageFor piMinHndl.setup P
      (pqxdhKemSsOmittedHndlImpl piMinHndl.setup P) (A_kemOmitted P) =
      1 - 1 / (2 : ℝ≥0∞) ^ 768 ∧
    piMinHndl.threshold <
      HndlKeyIndAdvantageFor piMinHndl.setup P
        (pqxdhKemSsOmittedHndlImpl piMinHndl.setup P) (A_kemOmitted P) := by
  refine ⟨A_kemOmitted_profileBounded P, pqxdhKemSsOmitted_attack_adv_eq P hP, ?_⟩
  rw [pqxdhKemSsOmitted_attack_adv_eq P hP]
  exact quarter_lt_one_sub_two_pow_neg768

/-! ## 5. Machine-checked post-quantum conditional disproof of `pqxdh-kem-ss-omitted` -/

/-- **Post-quantum HNDL conditional disproof for `pqxdh-kem-ss-omitted`:**
    under `WellFormedPrimitivesδ P` and conservative post-quantum hardness `StandardHndlHard`
    (with **no classical X25519 DH assumption**), `pqxdh-kem-ss-omitted` does **not** satisfy
    `HndlSecure` at `piMinHndl`. -/
theorem pqxdhKemSsOmitted_hndl_cond_disproof
    (P : Primitives) (hP : WellFormedPrimitivesδ P)
    (C_kem : KemIndCcaAdv → Prop) (C_hkdf : HkdfPrfAdv → Prop) :
    StandardHndlHard P C_kem C_hkdf →
      ¬ HndlSecure piMinHndl.setup piMinHndl.budget P C_kem C_hkdf
          (pqxdhKemSsOmittedHndlImpl piMinHndl.setup P) := by
  have ⟨hBound, _, hGt⟩ := pqxdhKemSsOmitted_attack_adv P hP
  exact cond_disproof_hndl_piMin (A_kemOmitted P) hBound hGt

/-- Class-parameterized post-quantum HNDL conditional disproof for `pqxdh-kem-ss-omitted`,
    applicable to any concrete adversary class `C_game` (e.g., native Word-RAM with sufficient
    time/description budget for the 6-query straight-line attacker `A_kemOmitted P`). -/
theorem pqxdhKemSsOmitted_hndl_cond_disproof_inClass
    (P : Primitives) (hP : WellFormedPrimitivesδ P)
    (C_game : KeyIndAdversary piMinHndl.setup → Prop)
    (hAdmissible : C_game (A_kemOmitted P))
    (C_kem : KemIndCcaAdv → Prop) (C_hkdf : HkdfPrfAdv → Prop) :
    StandardHndlHard P C_kem C_hkdf →
      ¬ HndlSecureInClass piMinHndl.setup piMinHndl.budget P C_game C_kem C_hkdf
          (pqxdhKemSsOmittedHndlImpl piMinHndl.setup P) := by
  have ⟨hBound, _, hGt⟩ := pqxdhKemSsOmitted_attack_adv P hP
  exact cond_disproof_hndl_piMin_inClass (A_kemOmitted P) hBound hAdmissible hGt

/-! ## 6. Classical-game contrast: disabling `.revealDhSecrets` yields zero advantage -/

/-- Classical one-key variant of `pqxdhKemSsOmittedHndlImpl` matching `pqxdhKeyIndImpl1KeyReal`:
    `.revealDhSecrets` is disabled (returns `.noneResp`), so the adversary does not learn the
    X25519 secret scalars. -/
@[expose] def pqxdhKemSsOmittedClassicalImpl (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q =>
  match q with
  | .revealDhSecrets => return .noneResp
  | q => pqxdhKemSsOmittedHndlImpl S P q

/-- In the classical one-key game (`pqxdhKeyInd1KeyExpForHandshake`, `.revealDhSecrets` disabled),
    `A_kemOmitted P` receives `.noneResp` instead of the X25519 scalars and achieves distinguishing
    advantage `0` (illustrating why classical Gap-DH alone cannot catch `pqxdh-kem-ss-omitted`,
    whose three X25519 DH legs remain intact in `secrets`). -/
theorem pqxdhKemSsOmitted_classical_adv_zero (P : Primitives) (hP : WellFormedPrimitivesδ P) :
    𝒟[SignalPqxdh.pqxdhKeyInd1KeyExpForHandshake piMinHndl.setup P
        (pqxdhKemSsOmittedClassicalImpl piMinHndl.setup P) (A_kemOmitted P)].boolBias = 0 := by
  let constFalse : ProbComp Bool := do
    let _ ← sampleScalar32
    let _ ← sampleScalar32
    let _ ← sampleScalar32
    let _ ← sampleRandom64
    let _ ← sampleRandom64
    let _ ← sampleRandom64
    let _ ← sampleScalar32
    let _ ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    let _ ← sampleDRKey96
    pure false
  have hInner : ∀ secb : Bool,
      (do
        let (b', finalSt) ←
          (simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState piMinHndlSetup) ProbComp) +
              pqxdhKemSsOmittedClassicalImpl piMinHndlSetup P)
            (A_kemOmitted P).run).run (KeyIndState.empty piMinHndlSetup secb)
        let allTestedClean :=
          finalSt.sessions.all (fun s =>
            !s.tested ||
              isKeyIndInitStillFresh P true finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
          finalSt.respSessions.all (fun r =>
            !r.tested ||
              SignalPqxdh.isKeyIndRespStillFresh P true finalSt.principals finalSt.spkBundles finalSt.sessions r)
        if !allTestedClean then
          let coin ← $ᵗ Bool
          return coin
        else
          return (b' == secb)) =
      (do
        let z ← constFalse
        pure (secb == z)) := by
    intro secb
    dsimp only [A_kemOmitted, constFalse]
    -- Step 1: `.initPrin aliceId`
    rw [simulateQ_qGame_bind]
    simp only [pqxdhKemSsOmittedClassicalImpl, pqxdhKemSsOmittedHndlImpl, KeyIndState.empty,
      aliceId, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
      bind_assoc, pure_bind]
    congr 1; funext skA
    -- Step 2: `.initPrin bobId`
    rw [simulateQ_qGame_bind]
    simp only [pqxdhKemSsOmittedClassicalImpl, pqxdhKemSsOmittedHndlImpl, bobId, List.any_cons,
      List.any_nil, show (0 == 1) = false by decide, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
      bind_assoc, pure_bind]
    congr 1; funext skB
    -- Step 3: `.genSPK bobId bobSpk0`
    rw [simulateQ_qGame_bind]
    simp only [pqxdhKemSsOmittedClassicalImpl, pqxdhKemSsOmittedHndlImpl, pqxdhKeyIndImpl,
      bobSpk0, List.any_nil, List.find?_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
      bind_assoc, pure_bind]
    congr 1; funext spkSk
    congr 1; funext rSpk
    simp only [monadLift_self, sampleKemKeyGen, bind_assoc, pure_bind]
    congr 1; funext seed
    congr 1; funext rPq
    -- Step 4: `.initiateNoOPK aliceId aliceSess0 bundle`
    rw [simulateQ_qGame_bind]
    have hFindBob :
        findHonestPrincipal P
          [(1, { secIKA0 := skB, ikAPk := P.x25519Base skB,
                 secIKAsign := skB, ikSignPk := P.x25519Base skB, corrupted := false }),
           (0, { secIKA0 := skA, ikAPk := P.x25519Base skA,
                 secIKAsign := skA, ikSignPk := P.x25519Base skA, corrupted := false })]
          (P.x25519Base skB) =
        some (1, { secIKA0 := skB, ikAPk := P.x25519Base skB,
                   secIKAsign := skB, ikSignPk := P.x25519Base skB, corrupted := false }) := by
      simp [findHonestPrincipal]
    have hSig1 :
        P.sigVerify (P.x25519Base skB) (encodeEC (P.x25519Base spkSk))
          (P.sigSign skB (encodeEC (P.x25519Base spkSk)) rSpk) = true := by
      simpa [hP.sigPkGen_eq_x25519Base] using hP.sig_corr skB (encodeEC (P.x25519Base spkSk)) rSpk
    have hSig2 :
        P.sigVerify (P.x25519Base skB) (encodeKEM (P.kemKeyGen seed).1)
          (P.sigSign skB (encodeKEM (P.kemKeyGen seed).1) rPq) = true := by
      simpa [hP.sigPkGen_eq_x25519Base] using hP.sig_corr skB (encodeKEM (P.kemKeyGen seed).1) rPq
    simp only [pqxdhKemSsOmittedClassicalImpl, pqxdhKemSsOmittedHndlImpl,
      runKeyIndInitiateKemOmitted, evalHkdfOrRo, aliceSess0, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, List.any_nil, List.find?_cons,
      show (1 == 0) = false by decide, koskBundleOk, SignalPqxdh.isGameIdKey,
      SignalPqxdh.isGameSpk, hFindBob, Option.isSome_some, Bool.true_or, List.any_cons,
      beq_self_eq_true, Bool.and_self, Bool.not_true, resolveSigPk, hSig1, hSig2,
      StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind]
    congr 1; funext ekASk
    simp only [sampleCoins32, sampleBytes32, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind]
    congr 1; funext wCoins
    have hEncSome : (P.kemEncaps (P.kemKeyGen seed).1 (word256ToBytes wCoins)).isSome = true :=
      hP.kemEncaps_isSome (P.kemKeyGen seed).1 (word256ToBytes wCoins)
        (hP.kemKeyGen_valid seed).1 (word256ToBytes_length wCoins)
    obtain ⟨⟨ss, kemCt⟩, hEnc⟩ := Option.isSome_iff_exists.mp hEncSome
    simp only [hEnc, Option.map_none, isHonestUncorruptedPeer, checkBundleProvenance,
      hFindBob, Bool.not_false, ↓reduceIte, List.any_cons, beq_self_eq_true, Bool.and_self,
      keyIndPartnerRandKey?, List.find?_nil,
      StateT.run_bind, StateT.run_set, StateT.run_pure, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind]
    congr 1; funext _drKeyRand
    -- Step 5: `.revealDhSecrets` returns `.noneResp`, so `A_kemOmitted` aborts with `false`
    rw [simulateQ_qGame_bind]
    simp only [pqxdhKemSsOmittedClassicalImpl, StateT.run_pure, simulateQ_pure,
      List.all_cons, List.all_nil, Bool.not_false, Bool.true_or, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.beq_comm]
  have hExp :
      SignalPqxdh.pqxdhKeyInd1KeyExpForHandshake piMinHndl.setup P
        (pqxdhKemSsOmittedClassicalImpl piMinHndl.setup P) (A_kemOmitted P) =
      (do
        let secb ← ($ᵗ Bool : ProbComp Bool)
        let z ← if secb then constFalse else constFalse
        pure (secb == z)) := by
    unfold SignalPqxdh.pqxdhKeyInd1KeyExpForHandshake
    congr 1; funext secb
    refine (hInner secb).trans ?_
    cases secb <;> rfl
  rw [hExp, evalDist_boolBias_bind_uniformBool, MeasureTheory.Measure.boolDist_self]

end Computational.Proofs.Hndl.BugInj.PqxdhKemSsOmittedAttack
