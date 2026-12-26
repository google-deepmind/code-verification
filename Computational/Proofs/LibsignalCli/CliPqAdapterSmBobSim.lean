/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.CliPqAdapterRemoteIdInv -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.CliPqBadKemBound -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Simulation
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core
import Computational.Proofs.E2E.ComposedBinaryLinkV1
import Computational.Proofs.LibsignalCli.CliPqAdapterSmSendCorrA
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.Entry.CliPqEntryBridges
import Computational.Proofs.LibsignalCli.Entry.CliPqReachSize
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure
import LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize

/-!
# Bob SM step coupling

**Checked by Lean.** Proves Bob's SM deliver and inject step couplings (`cliDrvSM_bob_dl_coupled`,
`cliDrvSM_bob_ij_coupled`) outside `cliClause2BadKemBool`.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.E2E

open CryptoGames (
  HMAC.keyToBytes32 Party SM.GameState SM.GameState.accept SM.GameState.delete
  SM.GameState.inTransit SM.Pos SM.Record SM.RecvResult SM.oracleImplR SM.spec
)
open CryptoGames.CBC (Plain)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Lazy (DEq)
open CryptoGames.LibsignalSM.Proofs.Refinement (
  injectRPure stepR_deliver_eq stepR_inject_eq
)
open CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey KeyPair Params PublicKey SessionState SignalMessage
  maxReceiverChains
)
open CryptoGames.LibsignalSessionApi (
  Prost.bytesField Prost.key Prost.uint32Field Prost.varint ProtoPreKeySignalMessage
)
open CryptoGames.Ratchet (padOrTruncatePlain)
open CryptoGames.Ratchet.LibsignalInst (configR1OnCurve ratchetKeyAdmissible)
open CryptoVerification.E2E.BhAdapterIjHelpersV1 (
  injectPost injectR_run paramsV1_receive_whisper_props params_receive_nil
  params_receive_wirePrekey_cons params_receive_wireWhisper_cons
  ratchetKeyOnCurve_wirePrekey_cons ratchetKeyOnCurve_wireWhisper_cons
)
open CryptoVerification.LibsignalCli.Entry (
  pqLength_le_286196_of_wfPq reachPq_invCli reachPq_validState_cli spqrV1Init_length_le
  wfPq_step_r3
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (
  CliDirState CliRun CliSpecPqxdh Inputs PqParty PqStep PqxdhPartyInSpecDomain addressFile
  cliDirStateOf cliPqDirRawSpec_encodeRecordX_eq_encodeDir cliPqDirRawSpec_nil_eq_encodeDir
  cliPqRawInputs cliPqRecvInputsFromFiles cliPqRecvPrekeyInitDir
  cliPqRecvPrekeyInitDir_eq_pqRecvPrekeyModel cliPqRecvPrekeyMatchingDir
  cliPqRecvPrekeyMatchingDir_eq_paramsPqBIds_receive cliPqRecvWhisperDir
  cliPqRecvWhisperDir_eq_paramsPqBIds_receive encodeDir encodeRecordX_isEmpty_eq_false fileCapBytes
  identityFile identityKeyPairFile keyPairOf_eq_keyPair_generate lastResortUses markKyberUsed
  paramsPqBIds partyAddress pqInputs pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel
  pqxdhSessionDecryptModel preKeysNamedBy readBackDir recvPrekeyState_join_eq_initB_receive
  registrationIdFile removeOpk sessionFile stdinCapBytes
)
open LibsignalBinary.UntrustedSpecs.SignalSession (
  tryDecryptFromRecord_sessionVersion_remoteIdentity
)
open LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize (validState_spqrV1Init)

private abbrev bobCliIjStep {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (W : PEParams) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (st_cli : SignalPqxdh.KeyIndState S) (ds_cli : ModelDriverState S ℓ) (i : ℕ)
    (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : SM.GameState BinState (Plain ℓ) Bytes) (c : Bytes) :=
  (SM.oracleImplR (smCliSch run W st_cli bi) (2 + 1) qep (cfgCli ℓ decT encT)
    (.inl (.inr (.B, c)))).run gs >>= fun x =>
    pure ((x.1,
      { ds_cli with
        bhInsts := ds_cli.bhInsts.set i { bi with gs := some x.2 }
        instMeta := ds_cli.instMeta.set i im }), st_cli)

private abbrev bobModStep {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ_e2e : BHE2EDrvState S ℓ) (i : ℕ) (d : BHModelInst S ℓ)
    (updAd : Option (SM.RecvResult (Plain ℓ)) → CliAdapterState S)
    (imE_fn : Option (SM.RecvResult (Plain ℓ)) → ModelDriverInstanceMeta S)
    (gs : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes) (isInj : Bool) (c : Bytes) :
    ProbComp ((Option (SM.RecvResult (Plain ℓ)) × CliAdapterState S) × BHE2EDrvState S ℓ) :=
  let k (x : Option (SM.RecvResult (Plain ℓ)) × SM.GameState (GhostState Bytes) (Plain ℓ) Bytes) :=
    pure ((x.1, updAd x.1),
      { σ_e2e with
        insts := σ_e2e.insts.set i { d with gs := some x.2 }
        instMeta := σ_e2e.instMeta.set i (imE_fn x.1) })
  match isInj with
  | false =>
    (SM.oracleImplR (smModSch C K d) (2 + 1) qep (cfgMod ℓ decT encT)
      (.inl (.inl (.inr (.B, c))))).run gs >>= k
  | true =>
    (SM.oracleImplR (smModSch C K d) (2 + 1) qep (cfgMod ℓ decT encT)
      (.inl (.inr (.B, c)))).run gs >>= k

private abbrev bobE2EStepNone {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) (i : ℕ) (c' : Bytes) :=
  bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, c'))) >>= fun (_, σ_e2e') =>
    pure (((none : Option (SM.RecvResult (Plain ℓ))), σ_ad), σ_e2e')

private abbrev bobE2EStepRecv {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (updAd : Option (SM.RecvResult (Plain ℓ)) → CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) (i : ℕ)
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :=
  bhE2EStepLocalSm C K qep decT encT σ_e2e i sq >>= fun (sr, σ_e2e') =>
    pure ((sr.2.1, updAd sr.2.1), σ_e2e')

/-! ## Canonical tag-3 wire helpers and Bob `cliPqReceive` specs -/

private theorem params_receive_party_and_remoteId {PQ PQC : Type} [Inhabited PQ]
    (P : Params PQ PQC) (g g' : GhostState PQ) (c : Bytes) (rc : BitVec 256)
    {t i : ℕ} {pt : Bytes} (h : P.receive g c rc = some (g', t, i, pt)) :
    g'.party = g.party ∧ g'.session.remoteIdentity = g.session.remoteIdentity := by
  unfold Params.receive at h
  rcases htf : SignalMessage.tryFrom P.codec c with _ | msg
  · simp [htf] at h
  rw [htf] at h
  dsimp only at h
  rcases hd : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
      msg .whisper rc g.session with ⟨_ | pt', s'⟩
  · simp [hd] at h
  rw [hd] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  have hrem := (tryDecryptFromRecord_sessionVersion_remoteIdentity
    P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g.session).2
  rw [hd] at hrem
  exact ⟨h.1 ▸ rfl, h.1 ▸ hrem⟩

private theorem wirePrekey_bytes_len_le {m : PreKeyMessageFields} (hlen : m.inner.length < 2 ^ 32) :
    (wirePrekey :: m.bytes).length ≤ m.inner.length + 1720 := by
  have hvar : ∀ k n, n < 128 ^ (k + 1) → (Prost.varint n).length ≤ k + 1 := fun k => by
    induction k with
    | zero =>
      intro n hn
      rw [Prost.varint.eq_1]
      simp [show n < 128 by omega]
    | succ k ih =>
      intro n hn
      rw [Prost.varint.eq_1]
      split_ifs
      · simp
      have : 128 ^ (k + 1 + 1) = 128 * 128 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have := ih (n / 128) (by omega)
      simp only [List.length_cons]
      omega
  have hu32 : ∀ {tag : ℕ}, tag ≤ 8 → ∀ v? : Option (BitVec 32), (Prost.uint32Field tag v?).length ≤ 10 :=
      fun {tag} ht v? => by
    cases v? with
    | none => simp [Prost.uint32Field]
    | some v =>
      have := hvar 0 (8 * tag + 0) (by omega)
      have := hvar 4 v.toNat (by
        have := v.isLt
        omega)
      simp only [Prost.uint32Field, Prost.key, List.length_append]
      omega
  have hbf : ∀ {tag : ℕ}, tag ≤ 8 → ∀ bs : List (BitVec 8), bs.length < 2 ^ 32 →
      (Prost.bytesField tag (some bs)).length ≤ 10 + bs.length := fun {tag} ht bs hbs => by
    have := hvar 0 (8 * tag + 2) (by omega)
    have := hvar 4 bs.length (by omega)
    simp only [Prost.bytesField, Prost.key, List.length_append]
    omega
  unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode
  have := hu32 (tag := 1) (by omega) m.opkId
  have := hbf (tag := 2) (by omega) (djbKey m.baseKey) (by simp [djbKey])
  have := hbf (tag := 3) (by omega) (djbKey m.idPub) (by simp [djbKey])
  have := hbf (tag := 4) (by omega) m.inner hlen
  have := hu32 (tag := 5) (by omega) (some m.regId)
  have := hu32 (tag := 6) (by omega) (some m.spkId)
  have := hu32 (tag := 7) (by omega) (some m.kpkId)
  have := hbf (tag := 8) (by omega) (kyberKey m.kyberCt) (by simp [kyberKey])
  simp only [List.length_cons, List.length_append, djbKey, kyberKey, List.Vector.toList_length] at *
  omega

private theorem cliPqLenOk_of_decode_some {c : Bytes} {m : PreKeyMessageFields}
    (hdec : bhDecodePreKeyMsgE c = some m) (hlen : m.inner.length + 2048 < 2 ^ 32) :
    cliPqLenOk c = true := by
  obtain ⟨hc, _⟩ := bhDecodePreKeyMsgE_eq_some_imp hdec
  have hlen' := wirePrekey_bytes_len_le (m := m) (by omega)
  simp only [List.length_cons] at hlen'
  unfold cliPqLenOk shortCiphertext
  rw [hdec, hc]
  simp
  omega

private theorem cliPqInputs_recv_eq_cliPqRecvInputsFromFiles (W : PEParams)
    (d st : PqParty) (rec c : Bytes) (rc : BitVec 256)
    (hp : d.party = st.party) (hraw : cliPqDirRaw W d rec = encodeDir W st) :
    cliPqInputs W d rec (.recv (partyAddress d.party.other)) [] (HMAC.keyToBytes32 rc) c =
      cliPqRecvInputsFromFiles st.party (encodeDir W st) c rc := by
  unfold cliPqInputs cliPqRecvInputsFromFiles cliPqRawInputs
  rw [hp, hraw]

section BobRecvSpecs
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}

private theorem cliPqRecv_eq_of_run_spec {idA idB : IdentityKey} {spkCoins : BitVec 256}
    {d d1 : PqParty} {sB : BinState} {x : RecordExtras} {g : GhostState Bytes} {c body : Bytes} {rc : BitVec 256}
    {inp : Inputs}
    (hsB_party : sB.party = .B) (hg_party : g.party = .B) (hwire : bhWireInnerBytes c = some body)
    (hinp : cliPqInputs W d sB.bytes (.recv (partyAddress Party.B.other)) [] (HMAC.keyToBytes32 rc) c = inp)
    (hd1_p : d1.party = .B) (hd1_peer : d1.peerId = some idA)
    (hnone : (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB).receive g body rc = none →
      ∀ pt fs, run inp ≠ some (.exited 0 pt fs))
    (hsome : ∀ g' t idx pt msg,
      (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB).receive g body rc =
        some (g', t, idx, pt) →
      SignalMessage.tryFrom protoSignalCodec body = .ok msg →
      ∃ paths fs, run inp = some (.exited 0 pt fs) ∧
        readBackDir paths fs = encodeDir W { d1 with session := some (x, g') } ∧
        sB.epochs.recv msg.senderRatchetKey = (t, EpochGhost.ofGhost g') ∧
        msg.counter.toNat + 1 = idx) :
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    (cliPqRecv run W d sB c rc).map (fun (s', t, idx, pt) => (s', t, idx, padOrTruncatePlain ℓ pt)) =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc).map
        (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => x) g', t, idx, pt)) := by
  intro P_v1
  unfold cliPqRecv
  rw [hsB_party, hwire, hinp]
  dsimp only [sessionSchemeFixedSpk]
  rcases hrec : P_v1.receive g body rc with _ | ⟨g', t, idx, pt⟩
  · rcases hrun : run inp with _ | ⟨_ | _, pt, fs⟩ | _
    case some.exited.zero => exact absurd hrun (hnone hrec pt fs)
    all_goals rfl
  · have hrec' := hrec
    unfold Params.receive at hrec'
    rcases htf : SignalMessage.tryFrom P_v1.codec body with _ | msg
    · simp [htf] at hrec'
    obtain ⟨paths, fs, hrun, hrb, hep, hidx⟩ := hsome g' t idx pt msg hrec htf
    have hlook_rb : ∀ {ps : List String} {p : String} {v : Bytes},
        List.lookup p (readBackDir ps fs) = some v → fs p = some v := by
      intro ps p v h
      induction ps with
      | nil => cases h
      | cons q qs ih =>
        simp only [readBackDir, List.filterMap_cons] at h
        cases hfq : fs q with
        | none =>
          rw [hfq] at h
          exact ih h
        | some bs =>
          rw [hfq] at h
          simp only [Option.map_some, List.lookup_cons] at h
          cases hbeq : (p == q) with
          | true =>
            simp only [hbeq, Option.some.injEq] at h
            rw [beq_iff_eq.mp hbeq, hfq, h]
          | false =>
            simp only [hbeq] at h
            exact ih h
    have hlook : List.lookup (sessionFile (partyAddress .A)) (encodeDir W { d1 with session := some (x, g') }) =
        some (encodeRecordUnderExtras (fun _ => x) g') := by
      unfold encodeDir
      rw [hd1_p, show Party.B.other = .A from rfl, hd1_peer]
      simp only [List.lookup, List.nil_append, List.cons_append, beq_self_eq_true,
        show (sessionFile (partyAddress .A) == addressFile) = false by decide,
        show (sessionFile (partyAddress .A) == identityKeyPairFile) = false by decide,
        show (sessionFile (partyAddress .A) == registrationIdFile) = false by decide,
        show (sessionFile (partyAddress .A) == identityFile (partyAddressName .A)) = false by decide]
    have hafter : cliPqAfter .B (some (.exited 0 pt fs)) = some (encodeRecordUnderExtras (fun _ => x) g', pt) := by
      simp [cliPqAfter, Party.other, hlook_rb (hrb.symm ▸ hlook)]
    have hbin : BinState.mk .B (encodeRecordUnderExtras (fun _ => x) g') (EpochGhost.ofGhost g') =
        binStateOfUnderExtras (fun _ => x) g' := by
      unfold binStateOfUnderExtras
      rw [(params_receive_party_and_remoteId P_v1 g g' body rc hrec).1.trans hg_party]
    simp only [hrun, hafter, Option.map_some, show SignalMessage.tryFrom protoSignalCodec body = .ok msg from htf,
      hep, hidx, hbin]

private theorem cliPqDirB0_prekey_keys_and_mark (P : SignalPqxdh.Primitives) (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64) (inner : Bytes) (dk : SignalPqxdh.DRKey)
    (hids : (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).spkId = bi.keysB.spkId ∧
            (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).kpkId = bi.keysB.kpkId)
    (hacc : SignalPqxdh.Model.acceptKeys P
      (acceptInput W bi.meB bi.keysB (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner)) = some dk) :
    let d0 := cliPqxdhDirBobBeforeAccept bi sigs
    let m := bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner
    (∃ k, preKeysNamedBy d0 m = some k ∧
      k.spkId = bi.keysB.spkId ∧ k.spkPriv = bi.keysB.spkPriv ∧ k.kpkId = bi.keysB.kpkId ∧
      acceptInput W bi.meB k m = acceptInput W bi.meB bi.keysB m) ∧
    (∃ st1, markKyberUsed d0 m = some st1 ∧
      ∀ x g,
        { removeOpk st1 m with
          peerId := some ⟨⟨m.idPub⟩⟩
          session := some (x, g) } =
        { cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) }) := by
  intro d0 m
  have hkot : List.lookup m.kpkId d0.kyberOneTime = none := by simp [d0, cliPqxdhDirBobBeforeAccept]
  have hklr : List.lookup m.kpkId d0.kyberLastResort =
      some ({ pub := bi.keysB.kpkPub
              sec := bi.keysB.kpkSec
              sig := sigs.2
              timestamp := 0#64 }, []) := by simp [d0, m, cliPqxdhDirBobBeforeAccept, hids.2]
  refine ⟨?_, ?_⟩
  · unfold preKeysNamedBy
    rw [show List.lookup m.spkId d0.signed =
          some { priv := bi.keysB.spkPriv
                 sig := sigs.1
                 timestamp := 0#64 } by simp [d0, m, cliPqxdhDirBobBeforeAccept, hids.1], hkot, hklr]
    dsimp only [Option.map]
    rcases hopk : m.opkId with _ | j
    · refine ⟨{ spkId := m.spkId
                spkPriv := bi.keysB.spkPriv
                kpkId := m.kpkId
                kpkPub := bi.keysB.kpkPub
                kpkSec := bi.keysB.kpkSec
                opk := none }, rfl, hids.1, rfl, hids.2, ?_⟩
      simp [acceptInput, hopk]
    · unfold SignalPqxdh.Model.acceptKeys at hacc
      have hinp_hdr : (acceptInput W bi.meB bi.keysB m).hdr.opkId? = some (u32 j) := by simp [acceptInput, hopk]
      rcases hkb : bi.keysB.opk with _ | ⟨j', sk⟩
      · rw [hinp_hdr, show (acceptInput W bi.meB bi.keysB m).opkBSk? = none by simp [acceptInput, hopk, hkb]] at hacc
        simp at hacc
      · by_cases hj : j = j'
        · subst hj
          dsimp only
          rw [show List.lookup j d0.oneTime = some (some sk) by simp [d0, cliPqxdhDirBobBeforeAccept, hkb]]
          refine ⟨bi.keysB, ?_, rfl, rfl, rfl, rfl⟩
          cases hkeys : bi.keysB
          simp only [hkeys] at hkb hids ⊢
          rw [hids.1, hids.2, hkb]
        · rw [hinp_hdr,
            show (acceptInput W bi.meB bi.keysB m).opkBSk? = none by simp [acceptInput, hopk, hkb, Ne.symm hj]] at hacc
          simp at hacc
  · obtain ⟨st1, hst1⟩ : ∃ st1, markKyberUsed d0 m = some st1 := by
      unfold markKyberUsed
      rw [hkot, hklr]
      simp only [List.length_nil, Nat.mul_zero, fileCapBytes, Nat.not_lt_zero, List.not_mem_nil, or_self, ↓reduceIte]
      exact ⟨_, rfl⟩
    refine ⟨st1, hst1, fun x g => ?_⟩
    have hb1 : cliPqxdhDirBobAfterAccept bi sigs = removeOpk st1 m := by
      change removeOpk ((markKyberUsed d0 (bhExpectedPreKeyMsg bi.meA.regId bi.hdr [])).getD d0)
        (bhExpectedPreKeyMsg bi.meA.regId bi.hdr []) = removeOpk st1 m
      rw [show markKyberUsed d0 (bhExpectedPreKeyMsg bi.meA.regId bi.hdr []) = markKyberUsed d0 m from rfl, hst1]
      rfl
    change { removeOpk st1 m with
        peerId := some (bhIdKeyOf bi.hdr.ikAPk)
        session := some (x, g) } = _
    rw [← hb1, ← (cliPqDirB1_props bi sigs).2.2.1]

private theorem cliPqRecv_prekey_first_spec (hspec : CliSpecPqxdh run X W) (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (idA idB : IdentityKey) (spkCoins aliceCoins : BitVec 256) (dk : SignalPqxdh.DRKey) (q_rem : ℕ)
    (inner : Bytes) (rc : BitVec 256)
    (hidA : idA = bhIdKeyOf bi.hdr.ikAPk) (hidB : idB = ⟨(keyPairOf W.C bi.meB.idPriv).publicKey⟩)
    (hspk : keyPairOf W.C bi.keysB.spkPriv = KeyPair.generate W.C spkCoins)
    (hlen : inner.length + 2048 < 2 ^ 32)
    (hcap : (wirePrekey :: (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).bytes).length ≤ stdinCapBytes)
    (hids : (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).spkId = bi.keysB.spkId ∧
            (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner).kpkId = bi.keysB.kpkId)
    (hacc : SignalPqxdh.Model.acceptKeys (modelPrims X W)
      (acceptInput W bi.meB bi.keysB (bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner)) = some dk) :
    let m := bhExpectedPreKeyMsg bi.meA.regId bi.hdr inner
    let c := wirePrekey :: m.bytes
    let sB0 : BinState :=
      { party := .B
        bytes := []
        epochs :=
          { epoch := 0
            chains := [] } }
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    let gB0 := (sessionSchemeFixedSpk P_v1 ℓ spkCoins).initB (bhKeySOf dk aliceCoins)
    let xB := bhRecvExtrasOfHdr bi.meA bi.meB bi.hdr
    (cliPqScheme run W ℓ bi sigs bi.stA0 sB0).receive sB0 c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive gB0 inner rc).map
        (fun (gB', t, idx, pt) => (binStateOfUnderExtras (fun _ => xB) gB', t, idx, pt)) ∧
    (∀ gB' t idx pt, (sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive gB0 inner rc = some (gB', t, idx, pt) →
      0 < q_rem → gB'.party = .B ∧ gB'.epoch = 1 ∧ gB'.session.pendingPreKey = false ∧
      gB'.session.remoteIdentity = some idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) xB gB' (q_rem - 1)) := by
  intro m c sB0 P_v1 gB0 xB
  set d0 := cliPqxdhDirBobBeforeAccept bi sigs
  have hwf0 := wfPq_cliPqDirB0 W bi sigs
  have hdec_c : bhDecodePreKeyMsgE c = some m := cliBhDecodePreKeyMsgE_wirePrekey m
  obtain ⟨⟨k, hk_for, hk_spkId, hk_spkPriv, hk_kpkId, hk_inp⟩, ⟨st1, hmk_st1, hst1_b1⟩⟩ :=
    cliPqDirB0_prekey_keys_and_mark (W := W) (modelPrims X W) bi sigs inner dk hids hacc
  have hjoin := recvPrekeyState_join_eq_initB_receive X W bi.meB k m rc aliceCoins dk
    ⟨hids.1.trans hk_spkId.symm, hids.2.trans hk_kpkId.symm⟩ (hk_inp ▸ hacc)
  have hP_eq : paramsPqBIds W ⟨⟨m.idPub⟩⟩ ⟨(keyPairOf W.C bi.meB.idPriv).publicKey⟩ = P_v1 := by
    dsimp only [P_v1]
    rw [show (⟨⟨m.idPub⟩⟩ : IdentityKey) = idA from hidA.symm, ← hidB]
    rfl
  have hgB0_eq : P_v1.initB (initKeysOfSampled (bytesToKey32 k.spkPriv.toList)
      ((bytesToKey32 (ofU8 dk.rootKey), bytesToKey32 (ofU8 dk.chainKey)), aliceCoins,
        bytesToKey32 (ofU8 dk.pqrKey))) = gB0 := by
    dsimp only [gB0, sessionSchemeFixedSpk, Params.initB, initKeysOfSampled, bhKeySOf, bhBytesWord, P_v1,
      paramsIdsWithSpqr]
    rw [← keyPairOf_eq_keyPair_generate W.C k.spkPriv, hk_spkPriv, hspk]
  dsimp only at hjoin
  rw [hP_eq, hgB0_eq, show m.inner = inner from rfl] at hjoin
  have hmod_join : (pqRecvPrekeyModel X W d0 m rc).join =
      (P_v1.receive gB0 inner rc).map (fun (gB', _, _, pt) =>
        ({ cliPqxdhDirBobAfterAccept bi sigs with session := some (xB, gB') }, pt)) := by
    unfold pqRecvPrekeyModel
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with err | msg
    · rw [show P_v1.receive gB0 inner rc = none by
        unfold Params.receive
        rw [show SignalMessage.tryFrom P_v1.codec inner = .error err from htf]]
      rfl
    · have htrust0 : (!d0.trusts ⟨⟨m.idPub⟩⟩) = false := by
        simp [d0, cliPqxdhDirBobBeforeAccept, PqParty.trusts, m, bhExpectedPreKeyMsg, bhIdKeyOf]
      change preKeysNamedBy d0 m = some k at hk_for
      change markKyberUsed d0 m = some st1 at hmk_st1
      simp only [htrust0, Bool.false_eq_true, ↓reduceIte, show d0.session = none from rfl, hk_for,
        show d0.party = .B from rfl, show d0.me = bi.meB from rfl]
      rcases hrps : recvPrekeyState X W .B bi.meB k m rc with _ | _ | ⟨x', g', pt'⟩
      case some.some =>
        rw [hrps] at hjoin
        rcases hrec : P_v1.receive gB0 inner rc with _ | ⟨gB', _, _, _⟩
        · simp [hrec] at hjoin
        · simp only [hrec, Option.join_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hjoin
          rcases hjoin with ⟨rfl, rfl, rfl⟩
          simp only [hmk_st1, Option.map_some, Option.join_some]
          exact congrArg (fun p => some (p, pt')) (hst1_b1 xB g')
      all_goals
        rw [hrps] at hjoin
        cases hrec : P_v1.receive gB0 inner rc
        · rfl
        · simp [hrec] at hjoin
  have hcomm := cliPqRecvPrekeyInitDir_eq_pqRecvPrekeyModel hspec d0 hwf0 rfl m rc hlen hcap
  rw [hmod_join] at hcomm
  have hb1_p := cliPqDirB1_props bi sigs
  refine ⟨?_, fun gB' t idx pt hrec_s _ => ?_⟩
  · change cliPqReceive run W ℓ bi sigs sB0 c rc = _
    unfold cliPqReceive
    dsimp only
    simp only [cliPqLenOk_of_decode_some hdec_c hlen, show sB0.party = .B from rfl, hdec_c,
      show (sB0.bytes.isEmpty || sB0.epochs.epoch == 0) = true from rfl,
      show (c == wirePrekey :: (bhExpectedPreKeyMsg bi.meA.regId bi.hdr m.inner).bytes) = true from beq_self_eq_true c,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine cliPqRecv_eq_of_run_spec (W := W) (idA := idA) (idB := idB) (d1 := cliPqxdhDirBobAfterAccept bi sigs)
      rfl rfl (by simp [bhWireInnerBytes, hdec_c, m, bhExpectedPreKeyMsg])
      (cliPqInputs_recv_eq_cliPqRecvInputsFromFiles W d0 d0 sB0.bytes c rc rfl (cliPqDirRawSpec_nil_eq_encodeDir W d0))
      hb1_p.1 (hidA ▸ hb1_p.2.2.1)
      (fun hrec pt fs hrun => by
        rw [hrec] at hcomm
        unfold cliPqRecvPrekeyInitDir cliDirStateOf at hcomm
        rw [hrun] at hcomm
        cases htf0 : SignalMessage.tryFrom protoSignalCodec m.inner
        all_goals simp [htf0] at hcomm)
      (fun gB' t idx pt msg hrec htf => by
        have hrec' := hrec
        unfold Params.receive at hrec'
        rw [show SignalMessage.tryFrom P_v1.codec inner = .ok msg from htf, show gB0.party = .B from rfl] at hrec'
        dsimp only at hrec'
        rcases hdec : SessionState.tryDecryptFromRecord P_v1.C P_v1.spqr
            (P_v1.expectedAddrs .B) msg .whisper rc gB0.session with ⟨_ | _, _⟩
        · rw [hdec] at hrec'
          cases hrec'
        rw [hdec, show gB0.session.receiverChains.findIdx?
              (fun rc_1 => rc_1.senderRatchetKey == msg.senderRatchetKey) = none by rfl] at hrec'
        simp only [Option.some.injEq, Prod.mk.injEq] at hrec'
        rcases hrec' with ⟨_, rfl, rfl, rfl⟩
        rw [hrec] at hcomm
        unfold cliPqRecvPrekeyInitDir cliDirStateOf at hcomm
        rcases hrun : run (cliPqRecvInputsFromFiles d0.party (encodeDir W d0) c rc) with _ | ⟨_ | _, _, fs⟩ | _
        case some.exited.zero =>
          rw [hrun, show SignalMessage.tryFrom protoSignalCodec m.inner = .ok msg from htf] at hcomm
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcomm
          rcases hcomm with ⟨hds_eq, rfl⟩
          refine ⟨_, fs, rfl, congrArg CliDirState.dirFiles hds_eq, ?_, rfl⟩
          have hep_gB' : EpochGhost.mk 1 [(msg.senderRatchetKey, 1)] = EpochGhost.ofGhost gB' :=
            congrArg CliDirState.epochs hds_eq
          simp [sB0, EpochGhost.recv, maxReceiverChains, hep_gB', show gB0.epoch + 1 = 1 from rfl]
        all_goals
          rw [hrun] at hcomm
          cases hcomm)
  · obtain ⟨⟨g1, t1, idx1, pt1⟩, hpm_ex, hEq⟩ := Option.map_eq_some_iff.mp hrec_s
    rcases Prod.mk.inj hEq with ⟨rfl, rfl, rfl, rfl⟩
    have hmod_some : pqRecvPrekeyModel X W d0 m rc =
        some (some ({ cliPqxdhDirBobAfterAccept bi sigs with session := some (xB, g1) }, pt1)) := by
      rw [hpm_ex] at hmod_join
      rcases hpm : pqRecvPrekeyModel X W d0 m rc with _ | _ | v
      case some.some =>
        exact congrArg some (by simpa only [hpm, Option.join_some, Option.map_some] using hmod_join)
      all_goals simp [hpm] at hmod_join
    have hwf_b1 := (wfPq_step_r3 hwf0 (PqStep.recvPrekey m rc _ pt1 hlen (fun _ _ hs => nomatch hs) hmod_some)
      (by
        unfold lastResortUses
        exact Nat.lt_of_le_of_lt hb1_p.2.2.2.2.2.1 (by decide))).1
    have hp_props := paramsV1_receive_whisper_props W W.Q.K idA idB gB0 inner rc hpm_ex (fun _ h => nomatch h)
      (Nat.zero_le _) rfl (validState_spqrV1Init W.C.F W.Q.K .b2a _)
      (by
        have : gB0.session.pqRatchetState.length ≤ 640 := spqrV1Init_length_le W.C.F W.Q.K .b2a _
        omega)
    refine ⟨hp_props.1, hp_props.2.2.2.2.1 rfl, hp_props.2.1,
      (params_receive_party_and_remoteId P_v1 gB0 g1 inner rc hpm_ex).2, hwf_b1, ?_,
      hp_props.2.2.2.2.2.1, pqLength_le_286196_of_wfPq hwf_b1⟩
    unfold lastResortUses
    exact Nat.lt_of_le_of_lt hb1_p.2.2.2.2.2.1 (by decide)

/-- Shared post-`hcomm` core for Bob's already-active `cliPqReceive` (whisper & matched prekey). -/
private theorem cliPqRecv_active_core {X : UnreachedPqxdhPrimitives} (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (x : RecordExtras) (g : GhostState Bytes) (q_rem : ℕ)
    (c body : Bytes) (rc : BitVec 256)
    (hact : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g q_rem)
    (hp : g.party = .B) (hep : 0 < g.epoch)
    (hidA : idA = bhIdKeyOf bi.hdr.ikAPk) (hrem : g.session.remoteIdentity = some idA)
    (hlen_body : body.length < 2 ^ 32)
    (hrecv_eq :
      ((binStateOfUnderExtras (fun _ => x) g).bytes.isEmpty ||
          (binStateOfUnderExtras (fun _ => x) g).epochs.epoch == 0) = false →
      (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive (binStateOfUnderExtras (fun _ => x) g) c rc =
      (cliPqRecv run W (cliPqDirOf bi sigs (binStateOfUnderExtras (fun _ => x) g))
        (binStateOfUnderExtras (fun _ => x) g) c rc).map (fun (s', t, idx, pt) => (s', t, idx,
          padOrTruncatePlain ℓ pt)))
    (hwire_in : bhWireInnerBytes c = some body)
    (hcomm :
      let st := { cliPqxdhDirBobAfterAccept bi sigs with session := some (x, g) }
      let s := cliDirStateOf W st
      let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
      (match run (cliPqRecvInputsFromFiles s.party s.dirFiles c rc),
          SignalMessage.tryFrom protoSignalCodec body with
      | some (.exited 0 pt fs), .ok msg =>
        let (t, e) := s.epochs.recv msg.senderRatchetKey
        some ({ s with
          dirFiles := readBackDir s.candidatePaths fs
          epochs := e }, t, msg.counter.toNat + 1, pt)
      | some (.exited 0 pt fs), .error _ =>
        some ({ s with dirFiles := readBackDir s.candidatePaths fs }, s.epochs.epoch, 0, pt)
      | _, _ => none) =
      (P_v1.receive g body rc).map fun (g', t, idx, pt) =>
        (cliDirStateOf W { st with
          peerId := some idA
          session := some (x, g') }, t, idx, pt)) :
    let sB := binStateOfUnderExtras (fun _ => x) g
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive sB c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc).map
        (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => x) g', t, idx, pt)) ∧
    (∀ g' t idx pt, (sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc = some (g', t, idx, pt) →
      g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
      g'.session.remoteIdentity = some idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g' (q_rem - 1)) := by
  intro sB P_v1
  set d1 := cliPqxdhDirBobAfterAccept bi sigs
  set st := { d1 with session := some (x, g) }
  have hb1_p := cliPqDirB1_props bi sigs
  have hst_peer : st.peerId = some idA := hidA ▸ hb1_p.2.2.1
  obtain ⟨⟨g₀, hR₀, _, hsess₀⟩, _, _⟩ := hact.1.1 x g rfl
  have hrc_len : g.session.receiverChains.length ≤ maxReceiverChains :=
    hsess₀ ▸ (reachPq_invCli hR₀).receiverChains_len
  have hinp_eq : cliPqInputs W (cliPqDirOf bi sigs sB) sB.bytes (.recv (partyAddress Party.B.other)) []
      (HMAC.keyToBytes32 rc) c = cliPqRecvInputsFromFiles st.party (encodeDir W st) c rc := by
    have hd_of : cliPqDirOf bi sigs sB = d1 := by
      simp [cliPqDirOf, sB, binStateOfUnderExtras, hp, encodeRecordX_isEmpty_eq_false, d1]
    rw [hd_of, ← hb1_p.1]
    exact cliPqInputs_recv_eq_cliPqRecvInputsFromFiles W d1 st sB.bytes c rc rfl
      (cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d1 x g)
  refine ⟨?_, fun g' t idx pt hrec_s => ?_⟩
  · rw [hrecv_eq (by
      simp [binStateOfUnderExtras, encodeRecordX_isEmpty_eq_false, EpochGhost.ofGhost, Nat.ne_of_gt hep])]
    refine cliPqRecv_eq_of_run_spec (W := W) (idA := idA) (idB := idB) (d1 := { st with peerId := some idA })
      hp hp hwire_in hinp_eq hb1_p.1 rfl
      (fun hrec pt fs hrun => by
        dsimp only at hcomm
        rw [hrec] at hcomm
        simp only [cliDirStateOf, hrun] at hcomm
        cases htf0 : SignalMessage.tryFrom protoSignalCodec body
        all_goals simp [htf0] at hcomm)
      (fun g' t idx pt msg hrec htf => by
        dsimp only at hcomm
        rw [hrec] at hcomm
        simp only [Option.map_some, cliDirStateOf] at hcomm
        rcases hrun : run (cliPqRecvInputsFromFiles st.party (encodeDir W st) c rc) with _ | ⟨_ | _, _, fs⟩ | _
        case some.exited.zero =>
          rw [hrun, htf] at hcomm
          simp only [Option.some.injEq, Prod.mk.injEq] at hcomm
          rcases hcomm with ⟨hds_eq, ht_eq, hidx_eq, rfl⟩
          refine ⟨_, fs, rfl, congrArg CliDirState.dirFiles hds_eq, Prod.ext ht_eq ?_, hidx_eq⟩
          simpa [st, binStateOfUnderExtras] using congrArg CliDirState.epochs hds_eq
        all_goals
          rw [hrun] at hcomm
          cases hcomm)
  · obtain ⟨⟨g1, t1, idx1, pt1⟩, hrec, hEq⟩ := Option.map_eq_some_iff.mp hrec_s
    rcases Prod.mk.inj hEq with ⟨rfl, rfl, rfl, rfl⟩
    have hp_props := paramsV1_receive_whisper_props W W.Q.K idA idB g body rc hrec
      (fun rc_c hrc_c mk hmk => (hsess₀ ▸ (reachPq_invCli hR₀).receiverChains_inv) rc_c hrc_c |>.2.2.2 mk hmk)
      hrc_len hact.2.2.1 (hsess₀ ▸ reachPq_validState_cli hR₀) (by
        have := hact.2.2.2
        omega)
    have hrec_raw := hrec
    unfold Params.receive at hrec_raw
    rcases htf : SignalMessage.tryFrom P_v1.codec body with _ | msg
    · simp [htf] at hrec_raw
    rw [htf, hp] at hrec_raw
    dsimp only at hrec_raw
    rcases hdec : SessionState.tryDecryptFromRecord P_v1.C P_v1.spqr
        (P_v1.expectedAddrs .B) msg .whisper rc g.session with ⟨_ | pt_d, s_dec⟩
    · simp [hdec] at hrec_raw
    rw [hdec] at hrec_raw
    simp only [Option.some.injEq, Prod.mk.injEq] at hrec_raw
    have hg1_sess : g1.session = s_dec := by rw [← hrec_raw.1]
    have hs_rem : s_dec.remoteIdentity = some idA :=
      hg1_sess ▸ (params_receive_party_and_remoteId P_v1 g g1 body rc hrec).2.trans hrem
    let g_dec : GhostState Bytes := { g with session := s_dec }
    have hmod : pqRecvWhisperModel W st body rc = some (some ({ d1 with session := some (x, g_dec) }, pt_d)) := by
      unfold pqRecvWhisperModel pqxdhSessionDecryptModel
      dsimp only [st]
      rw [show SignalMessage.tryFrom protoSignalCodec body = .ok msg from htf, hp]
      dsimp only
      rw [show SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
          ((pqxdhSessionParams W).expectedAddrs .B) msg .whisper rc g.session = (.ok pt_d, s_dec) from hdec]
      simp [hs_rem, PqParty.trusts, show d1.peerId = some idA from hst_peer, g_dec, hp]
    have hwf_raw := (wfPq_step_r3 (X := X) hact.1 (PqStep.recvWhisper (X := X) body rc _ pt_d hlen_body hmod)
      (by simpa [lastResortUses] using hact.2.1)).1
    have hwf_g1 : PqxdhPartyInSpecDomain W { d1 with session := some (x, g1) } :=
      wfPq_of_session_party_eq hwf_raw hp_props.1.symm hg1_sess.symm
    have hgep : 0 < g1.epoch := by
      rcases hp_props.2.2.2.1 with h | h
      all_goals omega
    refine ⟨hp_props.1.trans hp, hgep, hp_props.2.1, hg1_sess ▸ hs_rem, hwf_g1, ?_,
      hp_props.2.2.2.2.2.1, pqLength_le_286196_of_wfPq hwf_g1⟩
    simpa [lastResortUses] using hact.2.1

private theorem cliPqRecv_whisper_spec (hspec : CliSpecPqxdh run X W) (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (idA idB : IdentityKey) (spkCoins : BitVec 256) (x : RecordExtras) (g : GhostState Bytes) (q_rem : ℕ)
    (body : Bytes) (rc : BitVec 256)
    (hact : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g q_rem)
    (_hq : 0 < q_rem) (hp : g.party = .B) (hep : 0 < g.epoch)
    (hidA : idA = bhIdKeyOf bi.hdr.ikAPk) (hrem : g.session.remoteIdentity = some idA)
    (hlen : (wireWhisper :: body).length < 2 ^ 32) (hcap : (wireWhisper :: body).length ≤ stdinCapBytes) :
    let c := wireWhisper :: body
    let sB := binStateOfUnderExtras (fun _ => x) g
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive sB c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc).map
        (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => x) g', t, idx, pt)) ∧
    (∀ g' t idx pt, (sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g body rc = some (g', t, idx, pt) →
      g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
      g'.session.remoteIdentity = some idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g' (q_rem - 1)) := by
  set d1 := cliPqxdhDirBobAfterAccept bi sigs
  have hb1_p := cliPqDirB1_props bi sigs
  obtain ⟨⟨g₀, hR₀, _, hsess₀⟩, _, _⟩ := hact.1.1 x g rfl
  have hcomm := cliPqRecvWhisperDir_eq_paramsPqBIds_receive (X := X) hspec { d1 with session := some (x, g) } hact.1
    idA idB x g idA rfl hact.2.2.1 (hsess₀ ▸ (reachPq_invCli hR₀).receiverChains_len) (hp.trans hb1_p.1.symm) hrem
    (by simp [PqParty.trusts, d1, hb1_p.2.2.1, hidA]) body rc hlen hcap
  unfold cliPqRecvWhisperDir at hcomm
  exact cliPqRecv_active_core (X := X) bi sigs idA idB spkCoins x g q_rem (wireWhisper :: body) body rc hact hp hep
    hidA hrem
    (by
      simp at hlen
      omega)
    (fun hsB_ep => by
      change cliPqReceive run W ℓ bi sigs _ _ _ = _
      unfold cliPqReceive
      dsimp only
      have hmal_f : bhMalformedPreKeyForBob (!(binStateOfUnderExtras (fun _ => x) g).bytes.isEmpty)
          bi.hdr (wireWhisper :: body) = false := by
        unfold bhMalformedPreKeyForBob
        rw [bhDecodePreKeyMsgE_wireWhisper]
        rfl
      have hlen_ok : cliPqLenOk (wireWhisper :: body) = true := by
        unfold cliPqLenOk shortCiphertext
        rw [bhDecodePreKeyMsgE_wireWhisper]
        simpa using hlen
      simp only [hlen_ok, show (binStateOfUnderExtras (fun _ => x) g).party = .B from hp,
        bhDecodePreKeyMsgE_wireWhisper, hmal_f, hsB_ep,
        show ((wireWhisper :: body).head? == some wireWhisper) = true from rfl,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte])
    (by simp [bhWireInnerBytes, bhDecodePreKeyMsgE_wireWhisper]) hcomm

private theorem cliPqRecv_prekey_matched_spec (hspec : CliSpecPqxdh run X W) (bi : ModelDriverInstance S ℓ)
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (idA idB : IdentityKey) (spkCoins : BitVec 256) (x : RecordExtras) (g : GhostState Bytes) (q_rem : ℕ)
    (c : Bytes) (m : PreKeyMessageFields) (rc : BitVec 256)
    (hact : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g q_rem)
    (_hq : 0 < q_rem) (hp : g.party = .B) (hep : 0 < g.epoch)
    (hx : x.aliceBaseKey = djbKey (u8Vec 32 bi.hdr.ekAPk))
    (hidA : idA = bhIdKeyOf bi.hdr.ikAPk) (hrem : g.session.remoteIdentity = some idA)
    (hdec_c : bhDecodePreKeyMsgE c = some m) (hhdr : (bhHdrOfPreKeyMsg m == bi.hdr) = true)
    (hlen : m.inner.length + 2048 < 2 ^ 32) (hcap : c.length ≤ stdinCapBytes) :
    let sB := binStateOfUnderExtras (fun _ => x) g
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) idA idB
    (cliPqScheme run W ℓ bi sigs bi.stA0 bi.stB0).receive sB c rc =
      ((sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g m.inner rc).map
        (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => x) g', t, idx, pt)) ∧
    (∀ g' t idx pt, (sessionSchemeFixedSpk P_v1 ℓ spkCoins).receive g m.inner rc = some (g', t, idx, pt) →
      g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
      g'.session.remoteIdentity = some idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi sigs) x g' (q_rem - 1)) := by
  set d1 := cliPqxdhDirBobAfterAccept bi sigs
  have hb1_p := cliPqDirB1_props bi sigs
  have hhdr_eq : bhHdrOfPreKeyMsg m = bi.hdr := beq_iff_eq.mp hhdr
  have hm_idA : (⟨⟨m.idPub⟩⟩ : IdentityKey) = idA := by
    rw [hidA, ← hhdr_eq]
    simp [bhHdrOfPreKeyMsg, bhIdKeyOf]
  obtain ⟨⟨g₀, hR₀, _, hsess₀⟩, _, _⟩ := hact.1.1 x g rfl
  obtain ⟨hc_wire, _⟩ := bhDecodePreKeyMsgE_eq_some_imp hdec_c
  have hcomm := cliPqRecvPrekeyMatchingDir_eq_paramsPqBIds_receive (X := X) hspec { d1 with session := some (x, g) }
    hact.1 idA idB x g m rfl hact.2.2.1 (hsess₀ ▸ (reachPq_invCli hR₀).receiverChains_len) (hp.trans hb1_p.1.symm)
    ⟨hx.trans (congrArg djbKey (hhdr_eq ▸ u8Vec_vecU8 m.baseKey)), hsess₀ ▸ (reachPq_invCli hR₀).sessionVersion_eq⟩
    (hm_idA ▸ hrem) (by simp [PqParty.trusts, d1, hb1_p.2.2.1, hm_idA, hidA]) rc hlen (hc_wire ▸ hcap)
  unfold cliPqRecvPrekeyMatchingDir at hcomm
  rw [← hc_wire, hm_idA] at hcomm
  exact cliPqRecv_active_core (X := X) bi sigs idA idB spkCoins x g q_rem c m.inner rc hact hp hep hidA hrem (by omega)
    (fun hsB_ep => by
      change cliPqReceive run W ℓ bi sigs _ _ _ = _
      unfold cliPqReceive
      dsimp only
      simp only [cliPqLenOk_of_decode_some hdec_c hlen, show (binStateOfUnderExtras (fun _ => x) g).party = .B from hp,
        hdec_c, hsB_ep, hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
    (by simp [bhWireInnerBytes, hdec_c]) hcomm

end BobRecvSpecs

/-! ## `L_bh` Bob SM query unfolding -/

section BobAdapterRun
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (P : SignalPqxdh.Primitives)
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

private def cliBobAdapterUpdate (inst : BHAdapterInstMeta S) (c : Bytes) (σ_ad : CliAdapterState S) (i : ℕ)
    (optRr : Option (SM.RecvResult (Plain ℓ))) : CliAdapterState S :=
  match optRr with
  | some (.accepted _ _ _) =>
    ((fun j => if j = i then some (bhShallowUpdateInstMeta inst false true c).2 else σ_ad.1 j), σ_ad.2)
  | _ => σ_ad

local macro "close_bob_sm_bind" : tactic => `(tactic| (
  simp (config := { failIfUnchanged := false }) only [
    StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
    monadLift_self, simulateQ_bind, simulateQ_pure, simulateQ_query, OracleSpec.query_def,
    id_map, Option.map_none, Option.map_some, List.isEmpty_nil, List.isEmpty_cons,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  dsimp [OracleQuery.cont, OracleQuery.input]
  rw [cliE2EDrvImplWith_run_sm]
  simp (config := { failIfUnchanged := false }) only [
    bhUnpackSmResp, simulateQ_pure, StateT.run_pure, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  try
    congr 1
    funext ⟨_, _⟩
    rfl))

private theorem cliComposedAdapterImplWith_dl_B_run (i : ℕ) (c : Bytes)
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run σ_ad).run σ_e2e) =
      match σ_ad.1 i with
      | none => pure ((none, σ_ad), σ_e2e)
      | some inst =>
        match bhDecodePreKeyMsgE c with
        | some m =>
          match m.inner with
          | [] => bobE2EStepNone C K qep decT encT σ_ad σ_e2e i []
          | _ :: _ =>
            bobE2EStepRecv C K qep decT encT (cliBobAdapterUpdate inst c σ_ad i) σ_e2e i (.inl (.inl (.inr (.B, c))))
        | none =>
          match c with
          | [] => bobE2EStepNone C K qep decT encT σ_ad σ_e2e i []
          | t :: body =>
            if t == wireWhisper then
              match bhDecodePreKeyMsgE body with
              | some _ => bobE2EStepNone C K qep decT encT σ_ad σ_e2e i (t :: body)
              | none =>
                match body with
                | [] => bobE2EStepNone C K qep decT encT σ_ad σ_e2e i []
                | b :: bs =>
                  bobE2EStepRecv C K qep decT encT (fun _ => σ_ad) σ_e2e i (.inl (.inl (.inr (.B, b :: bs))))
            else bobE2EStepNone C K qep decT encT σ_ad σ_e2e i (wireWhisper :: t :: body) := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
    ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper,
    bhShallowSplitWhisper, bhShallowParsePreKey, bhShallowBobUpdate, cliBobAdapterUpdate]
  cases σ_ad.1 i with
  | none => simp [simulateQ_pure, StateT.run_pure]
  | some inst =>
    rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE c) with hdec | ⟨m, hdec⟩
    · simp only [hdec, Option.map_none]
      rcases c with _ | ⟨t, body⟩
      · close_bob_sm_bind
      · dsimp only
        cases (t == wireWhisper)
        · close_bob_sm_bind
        · simp only [↓reduceIte]
          rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE body) with hdb | ⟨_, hdb⟩
          · simp only [hdb, Option.map_none]
            cases body
            all_goals close_bob_sm_bind
          · simp only [hdb, Option.map_some]
            close_bob_sm_bind
    · simp only [hdec, Option.map_some]
      cases m.inner
      all_goals
        close_bob_sm_bind
        try rfl

private theorem cliComposedAdapterImplWith_ij_B_run (i : ℕ) (c : Bytes)
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inr (.B, c))⟩)).run σ_ad).run σ_e2e) =
      match (match c with | t :: body => if t == wireWhisper then some body else none | [] => none) with
      | none =>
        match bhDecodePreKeyMsgE c with
        | none => bobE2EStepNone C K qep decT encT σ_ad σ_e2e i (if c.isEmpty then [] else wireWhisper :: c)
        | some m =>
          if decide (c.length ≤ stdinCapBytes) && shortCiphertext c && decide (m.inner.length + 2048 < 2 ^ 32) then
            let cq : Bytes := match σ_ad.1 i with
              | none => c
              | some inst =>
                if m.inner.isEmpty && (bhShallowUpdateInstMeta inst false false c).1 then
                  (if c.isEmpty then [] else wireWhisper :: c) else c
            bobE2EStepRecv C K qep decT encT (fun _ => σ_ad) σ_e2e i (.inl (.inr (.B, cq)))
          else bobE2EStepNone C K qep decT encT σ_ad σ_e2e i (if c.isEmpty then [] else wireWhisper :: c)
      | some body =>
        if decide (c.length ≤ stdinCapBytes) && shortCiphertext c then
          match bhDecodePreKeyMsgE body with
          | some _ =>
            bobE2EStepRecv C K qep decT encT (fun _ => σ_ad) σ_e2e i
              (.inl (.inr (.B, if body.isEmpty then [] else wireWhisper :: body)))
          | none =>
            if body.isEmpty then
              bobE2EStepRecv C K qep decT encT (fun _ => σ_ad) σ_e2e i
                (.inl (.inr (.B, if c.isEmpty then [] else wireWhisper :: c)))
            else bobE2EStepRecv C K qep decT encT (fun _ => σ_ad) σ_e2e i (.inl (.inr (.B, body)))
        else bobE2EStepNone C K qep decT encT σ_ad σ_e2e i (if c.isEmpty then [] else wireWhisper :: c) := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
    ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i, .inl (.inr (.B, c))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper,
    bhShallowSplitWhisper, bhShallowParsePreKey, bhShallowUpdateInstMeta]
  rcases c with _ | ⟨t, body⟩
  · have hdec : bhDecodePreKeyMsgE ([] : Bytes) = none := by
      unfold bhDecodePreKeyMsgE
      rfl
    simp only [hdec]
    close_bob_sm_bind
  · dsimp only
    cases (t == wireWhisper)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
      rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE (t :: body)) with hdec | ⟨m, hdec⟩
      · simp only [hdec]
        close_bob_sm_bind
      · simp only [hdec, Option.map_some]
        cases (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body) &&
            decide (m.inner.length + 2048 < 2 ^ 32))
        · close_bob_sm_bind
        · simp only [↓reduceIte]
          rcases σ_ad.1 i with _ | inst
          · close_bob_sm_bind
          · cases m.inner
            all_goals
              rcases Bool.eq_false_or_eq_true inst.bobAccepted with hb | hb
              all_goals
                simp (config := { failIfUnchanged := false }) only [hb, Bool.not_false, Bool.not_true,
                  Bool.true_and, Bool.false_and, List.isEmpty_nil, List.isEmpty_cons,
                  beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                try split_ifs
                all_goals close_bob_sm_bind
    · simp only [↓reduceIte, List.isEmpty_cons]
      cases (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body))
      · close_bob_sm_bind
      · simp only [↓reduceIte]
        rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE body) with hdb | ⟨_, hdb⟩
        · simp only [hdb]
          cases body
          all_goals close_bob_sm_bind
        · simp only [hdb]
          close_bob_sm_bind

private abbrev bobRecvQuery (ℓ : ℕ) (isInj : Bool) (c : Bytes) : (cliGameSmSpec ℓ (BitVec 512)).Domain :=
  match isInj with
  | false => .inl (.inl (.inr (.B, c)))
  | true => .inl (.inr (.B, c))

private theorem cliComposedAdapterImplWith_bob_of_stepLocalSm_none (i : ℕ) (isInj : Bool) (c : Bytes)
    (σ_ad : CliAdapterState S) (σ_e2e σ_e2e' : BHE2EDrvState S ℓ)
    (hStep : ∀ sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain,
      (match isInj with
      | false => bhIsBobRecvSMQuery sq = true
      | true => ∃ c', sq = .inl (.inr (.B, c'))) →
      bhE2EStepLocalSm C K qep decT encT σ_e2e i sq = pure ((none, none, none), σ_e2e'))
    (hCond : σ_e2e = σ_e2e' ∨ (σ_ad.1 i).isSome = true) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, bobRecvQuery ℓ isInj c⟩)).run
      σ_ad).run σ_e2e) = pure ((bhSmDefaultWithSpqr (bobRecvQuery ℓ isInj c), σ_ad), σ_e2e') := by
  cases isInj with
  | false =>
    have hSdl : ∀ c', bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.B, c')))) =
        pure ((none, none, none), σ_e2e') := fun _ => hStep _ rfl
    have hSij : ∀ c', bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, c'))) =
        pure ((none, none, none), σ_e2e') := fun _ => hStep _ rfl
    dsimp only [bobRecvQuery, bhSmDefaultWithSpqr]
    rw [cliComposedAdapterImplWith_dl_B_run]
    rcases hinst : σ_ad.1 i with _ | inst
    · exact hCond.elim (fun h => h ▸ rfl) (fun his => by simp [hinst] at his)
    · dsimp only
      repeat
        first
        | simp only [bobE2EStepNone, bobE2EStepRecv, hSij, hSdl, pure_bind, cliBobAdapterUpdate]
        | (split
           all_goals try dsimp only)
  | true =>
    have hSij : ∀ c', bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.B, c'))) =
        pure ((none, none, none), σ_e2e') := fun c' => hStep _ ⟨c', rfl⟩
    dsimp only [bobRecvQuery, bhSmDefaultWithSpqr]
    rw [cliComposedAdapterImplWith_ij_B_run]
    repeat
      first
      | simp only [bobE2EStepNone, bobE2EStepRecv, hSij, pure_bind]
      | (split
         all_goals try dsimp only)

end BobAdapterRun

/-! ## Coupling, transcript, and active-instance helpers -/

section BobCtxHelpers
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

/-- Unified Bob-accept `CliAdapterInstRel` preservation for both deliver (with aligned `trans`) and inject. -/
private theorem cliAdapterInstRel_of_bob_accept_step {q_rem q' : ℕ} (_hq' : q' ≤ q_rem)
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e im' : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    {gs_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs_cli : bi.gs = some gs_cli) (hgs_m : d.gs = some gs_m) (hCorr : im.ikACorrAtAccept = false)
    (g' : GhostState Bytes) (pos : SM.Pos) (transIn : List (SM.Record (Plain ℓ) Bytes))
    (him'_acc : im'.bobAccepted = true) (him'_corr : im'.ikACorrAtAccept = false)
    (him'_resp : im'.respPrin = im.respPrin ∧ im'.respSpkIdx = im.respSpkIdx)
    (hg'_party : g'.party = .B) (hg'_ppk : g'.session.pendingPreKey = false) (hg'_epB : 0 < g'.epoch)
    (hg'_actB : CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi (cliPqSigsOf st_cli bi)) (bhInstExtrasB inst) g' q') :
    CliAdapterInstRel X W q' st_cli ds_cli
      { bi with
        gs := some { ({ gs_cli with trans := transIn }.accept .B
          (binStateOfUnderExtras (fun _ => bhInstExtrasB inst) g') pos) with
          trans := gs_cli.trans.filter (fun rec => rec.pos != pos) } }
      { d with gs := some (gs_m.accept .B g' pos) } im' im' { inst with bobAccepted := true } ack := by
  have hgs := hInstRel.gs_rel
  rw [hgs_cli, hgs_m] at hgs
  rcases hgs with ⟨hb_eq, hrest⟩
  simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
  rcases hrest with ⟨_, h_win, h_ep, h_idx, h_max, h_ch, h_comp, h_tL, h_lk, h_cr, h_tr, h_ppkA, _, h_idA,
    _, _, _, _, _, _, _, h_stA, _, _, h_pA, _, h_actA, _⟩
  have hneAB : Party.A ≠ Party.B := by decide
  refine ⟨rfl, hInstRel.sid_eq, hInstRel.hdr_eq, hInstRel.idB_eq, hInstRel.respSlot_eq,
    ⟨him'_resp.1.trans hInstRel.respMeta_eq.1, him'_resp.2.trans hInstRel.respMeta_eq.2⟩,
    hInstRel.regIdA_eq, hInstRel.regIdB_eq, hInstRel.aliceAcked_false, hInstRel.idA_pub_eq,
    hInstRel.idB_pub_eq, hInstRel.extrasB_eq, hInstRel.stB0_empty, hInstRel.resp_bundle_rel,
    ?_, hb_eq, ?_⟩
  · obtain ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, _⟩ := hInstRel.handshake_rel
    refine ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, fun _ _ _ _ _ hacc₁ => ?_⟩
    simp [him'_acc] at hacc₁
  · simp only [him'_corr, him'_acc, Bool.false_eq_true, ↓reduceIte, Bool.not_true, SM.GameState.accept,
      SM.GameState.delete]
    refine ⟨trivial, h_win, ?_, h_idx, ?_, ?_, ?_, h_tL, h_lk, h_cr,
      (cliAdapterTrans_filter_pos h_tr pos).imp fun _ _ h => cliAdapterTransEntryRel_of_bobAccepted_true h,
      ?_, ?_, ?_, False.elim, False.elim, False.elim, False.elim, False.elim, False.elim,
      ?_, ?_, False.elim, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h_ep]
    · rw [h_max]
    · rw [h_ch]
    · rw [h_comp]
    · simp [Function.update, hneAB, h_ppkA]
    · simp [Function.update, hg'_ppk]
    · simp [Function.update, hneAB, h_idA]
    · intro _
      simp [Function.update, hg'_epB]
    · simp [Function.update, hneAB, bhBinStateOfParty, bhInstExtrasA, bhInstExtrasB, h_stA]
    · intro _
      simp [Function.update, bhBinStateOfParty, bhInstExtrasB, hg'_party]
    · simp [Function.update, hneAB, h_pA]
    · simp [Function.update, hg'_party]
    · simp only [Function.update, hneAB, ↓reduceDIte]
      exact h_actA
    · intro _
      simp only [Function.update, ↓reduceDIte]
      exact hg'_actB

private theorem bhAdapterUpdateInstMeta_bob_eq_cli (inst : BHAdapterInstMeta S) (c : Bytes)
    (hreg : ∀ m, bhDecodePreKeyMsgE c = some m → inst.bobAccepted = false → m.regId = inst.bobRemoteRegId) :
    (bhShallowUpdateInstMeta inst false true c).2 = { inst with bobAccepted := true } := by
  cases inst
  dsimp [bhShallowUpdateInstMeta] at hreg ⊢
  rename_i _ _ _ _ _ bobAccepted _
  cases bobAccepted
  all_goals
    cases hm : bhDecodePreKeyMsgE c
    all_goals simp [hm] at hreg ⊢
    try rw [hreg]

end BobCtxHelpers

section BobTransHelpers
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S}
  {hdr : SignalPqxdh.HandshakeHdr}

private theorem cliAdapterAlignTransList_find?_A {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m)
    {c inner : Bytes} (hc : bhWireInnerBytes c = some inner) (hinner : inner ≠ []) :
    ((bhAlignTransList inner c trans_cli).find? (fun r => r.pos.sender == .A && decide (r.ct = c))).map
      (fun r => (r.pos, r.msg)) =
      (trans_m.find? (fun r => r.pos.sender == .A && decide (r.ct = inner))).map (fun r => (r.pos, r.msg)) ∧
    (bobAccepted = false → c = wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId sid) hdr inner).bytes →
      bhAlignTransList inner c trans_cli = trans_cli) := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | @cons r_cli r_m _ _ hrel _ ih =>
    rcases hrel with ⟨hpos, hmsg, hct⟩
    have hA_iff : r_cli.pos.sender = .A → (bhWireInnerBytes r_cli.ct = some inner ↔ r_m.ct = inner) := fun hs =>
      hct.elim (fun ⟨h1, h2⟩ => by
          rw [h1, h2, show bhWireInnerBytes [] = none from rfl]
          exact ⟨fun h => (nomatch h), fun h => absurd h.symm hinner⟩)
        (fun ⟨_, _, _, _, hA, _⟩ => by
          rw [(hA hs).1]
          exact ⟨Option.some.inj, fun h => h ▸ rfl⟩)
    unfold bhAlignTransList
    by_cases hm : (r_m.pos.sender == .A && decide (r_m.ct = inner)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      refine ⟨?_, fun hacc hc_eq => ?_⟩
      · simp [(hA_iff (hpos ▸ hm.1)).2 hm.2, hm.1, hm.2, hpos, hmsg]
      · simp only [(hA_iff (hpos ▸ hm.1)).2 hm.2, hpos ▸ hm.1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rcases hct with ⟨_, h2⟩ | ⟨_, _, _, _, hA, _⟩
        · exact absurd (h2.symm.trans hm.2).symm hinner
        · have hrct : r_cli.ct = c := ((hA (hpos ▸ hm.1)).2 (by simp [hacc])).trans (hm.2 ▸ hc_eq.symm)
          cases r_cli
          simp only at hrct
          simp [hrct]
    · have hna : (r_cli.pos.sender == .A && bhWireInnerBytes r_cli.ct == some inner) = false :=
        Bool.eq_false_iff.mpr fun hal => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hal
          exact hm (by simp [hpos ▸ hal.1, (hA_iff hal.1).1 hal.2])
      have hnc : (r_cli.pos.sender == .A && decide (r_cli.ct = c)) = false :=
        Bool.eq_false_iff.mpr fun hce => by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hce
          exact hm (by simp [hpos ▸ hce.1, (hA_iff hce.1).1 (hce.2 ▸ hc)])
      refine ⟨?_, fun hacc hc_eq => ?_⟩
      · simp only [hna, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hnc, Bool.eq_false_iff.mpr hm]
        exact ih.1
      · simp only [hna, Bool.false_eq_true, ↓reduceIte, ih.2 hacc hc_eq]

private theorem cliAdapterTrans_A_bad_common {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m)
    {inner : Bytes} (hbad : inner = [] ∨ (bhDecodePreKeyMsgE inner).isSome) :
    trans_cli.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = false ∧
    ∀ c, bhWireInnerBytes c = some inner → bhAlignTransList inner c trans_cli = trans_cli ∧
      trans_cli.find? (fun r => r.pos.sender == .A && decide (r.ct = c)) = none := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | @cons r_cli r_m _ _ hrel _ ih =>
    have hno : r_cli.pos.sender = .A → bhWireInnerBytes r_cli.ct ≠ some inner := fun hs hw => by
      rcases hrel.2.2 with ⟨h1, _⟩ | ⟨hne, hdec, _, _, hA, _⟩
      · rw [h1, show bhWireInnerBytes [] = none from rfl] at hw
        cases hw
      · obtain rfl := Option.some.inj (hw ▸ (hA hs).1)
        exact hbad.elim hne fun h0 => by
          rw [hdec] at h0
          cases h0
    have hal : (r_cli.pos.sender == .A && bhWireInnerBytes r_cli.ct == some inner) = false :=
      Bool.eq_false_iff.mpr fun hm => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact hno hm.1 hm.2
    refine ⟨by simp only [List.any_cons, hal, ih.1, Bool.false_or], fun c hc => ?_⟩
    have hfc : (r_cli.pos.sender == .A && decide (r_cli.ct = c)) = false :=
      Bool.eq_false_iff.mpr fun hm => by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
        exact hno hm.1 (hm.2 ▸ hc)
    refine ⟨?_, ?_⟩
    · unfold bhAlignTransList
      simp only [hal, Bool.false_eq_true, ↓reduceIte, (ih.2 c hc).1]
    · simp only [List.find?_cons, hfc, (ih.2 c hc).2]

private theorem cliAdapterTrans_any_A_inner_eq {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (inner : Bytes)
    (hinner : inner ≠ []) :
    trans_cli.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) =
      trans_m.any (fun r => r.pos.sender == .A && decide (r.ct = inner)) := by
  induction h with
  | nil => rfl
  | @cons r_cli r_m _ _ hrel _ ih =>
    have hp : (r_cli.pos.sender == .A && bhWireInnerBytes r_cli.ct == some inner) =
        (r_m.pos.sender == .A && decide (r_m.ct = inner)) := by
      rw [hrel.1]
      cases hs : r_m.pos.sender with
      | B => rfl
      | A =>
        rcases hrel.2.2 with ⟨h1, h2⟩ | ⟨_, _, _, _, hA, _⟩
        · rw [h1, h2, show bhWireInnerBytes [] = none from rfl]
          simp [Ne.symm hinner]
        · rw [(hA (by rw [hrel.1, hs])).1]
          by_cases hq : r_m.ct = inner
          all_goals simp [hq]
    simp only [List.any_cons, hp, ih]

end BobTransHelpers

private theorem bhPartneredInnerBytes_wire_cli (acc : Bool) (regIdA : BitVec 32)
    (sessionHdr : SignalPqxdh.HandshakeHdr) (c inner : Bytes)
    (h : bhPartneredInnerBytes acc regIdA sessionHdr c = some inner) :
    bhWireInnerBytes c = some inner := by
  unfold bhPartneredInnerBytes at h
  unfold bhWireInnerBytes
  cases hd : bhDecodePreKeyMsgE c with
  | some m =>
    rw [hd] at h
    dsimp only
    cases acc
    all_goals
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h
      all_goals exact h
  | none =>
    rw [hd] at h
    dsimp only
    cases acc with
    | false => simp at h
    | true => simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h

/-! ## Active Bob instance context and early-exit dispatch -/

section BobCtxDef
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

/-- Bundled clean active Bob instance state extending `CliActiveSmCtx` for `dl_B` and `ij_B`. -/
private structure BobActiveCtx
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ)
    extends CliActiveSmCtx hRel i where
  hikA_eq : bhInstIkACorrupted ds_cli bi = bhE2EInstIkACorr σ_e2e d
  hNC : (!im.bobAccepted && bhInstIkACorrupted ds_cli bi) = false
  hNC_e2e : (!im_e2e.bobAccepted && bhE2EInstIkACorr σ_e2e d) = false
  hremB : (gs_m.st .B).session.remoteIdentity = some d.idA

private theorem BobActiveCtx.dummy {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : BobActiveCtx hRel i) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (c' : Bytes) (hc' : c' = [] ∨ ∃ body, c' = wireWhisper :: body) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (pure (((none : Option (SM.RecvResult (Plain ℓ))), ds_cli), st_cli))
      (bobE2EStepNone W.C W.Q.K qep decT encT σ_ad σ_e2e i c') := by
  have hm : ∀ x ∈ support (bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inr (.B, c')))), x.2 = σ_e2e := by
    intro x hx
    unfold bhE2EStepLocalSm at hx
    simp only [ctx.hClean_e2e, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ctx.hd_opt, ctx.hime_opt,
      bhIsBobRecvSMQuery, Bool.and_true, ctx.hNC_e2e, ctx.hgs_m] at hx
    cases hacc : ctx.im_e2e.bobAccepted with
    | false =>
      simp only [hacc, Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
      rw [hx]
    | true =>
      have hdec : bhDecodePreKeyMsgE c' = none :=
        hc'.elim (fun h => h ▸ by
          unfold bhDecodePreKeyMsgE
          rfl) (fun ⟨_, h⟩ => h ▸ bhDecodePreKeyMsgE_wireWhisper _)
      simp only [hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec] at hx
      have hrcv : ∀ rc, (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) c' rc = none :=
        fun _ => hc'.elim
          (fun h => by simp [h, smModSch, sessionSchemeFixedSpk, params_receive_nil])
          (fun ⟨_, h⟩ => by simp [h, smModSch, sessionSchemeFixedSpk, params_receive_wireWhisper_cons])
      rw [show (SM.oracleImplR (smModSch W.C W.Q.K ctx.d) (2 + 1) qep (cfgMod ℓ decT encT)
            (.inl (.inr (.B, c')))).run ctx.gs_m = _ from stepR_inject_eq _ _ _ _ _ _ _] at hx
      split_ifs at hx with hcond
      · simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hx
        simpa [hx] using ctx.he2e_same
      · simp only [bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
          exists_prop] at hx
        obtain ⟨rc, -, rfl⟩ := hx
        have hinj : injectRPure (smModSch W.C W.Q.K ctx.d) (2 + 1) qep (cfgMod ℓ decT encT)
            .B c' rc ctx.gs_m = (some .rejected, ctx.gs_m) := by
          unfold injectRPure
          simp only [hcond, hrcv rc, Bool.false_eq_true, ↓reduceIte]
        rw [hinj]
        simpa using ctx.he2e_same
  have hcong : bobE2EStepNone W.C W.Q.K qep decT encT σ_ad σ_e2e i c' =
      (bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i (.inl (.inr (.B, c'))) >>=
        fun _ => pure (((none : Option (SM.RecvResult (Plain ℓ))), σ_ad), σ_e2e)) :=
    OracleComp.bind_congr_of_forall_mem_support _ fun x hx => by
      dsimp only
      rw [hm x hx]
  rw [hcong]
  exact cliAdapterStepCoupled_of_deq (cliAdapterStepCoupled_ret none st_cli ds_cli σ_ad σ_e2e ctx.hR)
    (DEq.refl _) (DEq.bind_const _ _)

private theorem BobActiveCtx.inst_bobAccepted_self
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : BobActiveCtx hRel i) (hacc : ctx.im.bobAccepted = true) :
    { ctx.inst with bobAccepted := true } = ctx.inst := by
  have hib : ctx.inst.bobAccepted = true := ctx.h_acc ▸ hacc
  cases hinst_c : ctx.inst
  simp only [hinst_c] at hib ⊢
  rw [hib]

private theorem BobActiveCtx.inTransit_B_none_of_any_false
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : BobActiveCtx hRel i) {c_cli inner : Bytes} (hw : bhWireInnerBytes c_cli = some inner)
    (hany0 : ctx.gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = false) :
    ctx.gs_cli.inTransit Party.B.other c_cli = none :=
  List.find?_eq_none.mpr fun r hmem hr => by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
    have hne := List.any_eq_false.mp hany0 r hmem
    simp [show r.pos.sender = .A from hr.1, hr.2, hw] at hne

private theorem BobActiveCtx.cli_dlB_eq {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e}
    {i : ℕ} (ctx : BobActiveCtx hRel i) (run : CliRun) (qep : ℕ) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (c : Bytes) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds_cli).run st_cli) =
      (((if (bhPartneredInnerBytes ctx.im.bobAccepted ctx.bi.meA.regId ctx.bi.hdr c).isNone = true then pure none
        else cliRunStdSM S ℓ run W qep decT encT ds_cli i ctx.bi ctx.im ctx.gs_cli
          (.inl (.inl (.inr (.B, c))))).run ds_cli).run st_cli) := by
  unfold cliDrvSM
  simp only [StateT.run_bind, StateT.run_get, pure_bind, ctx.hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ctx.hbi_opt, ctx.him_opt,
    show (!ctx.im.bobAccepted && bhIsBobRecvSMQuery (.inl (.inl (.inr (.B, c)))) &&
      bhInstIkACorrupted ds_cli ctx.bi) = false by simpa [bhIsBobRecvSMQuery] using ctx.hNC,
    ctx.hgs_cli]
  rfl

private theorem BobActiveCtx.cli_dlB_noop {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e}
    {i : ℕ} (ctx : BobActiveCtx hRel i) (run : CliRun) (qep : ℕ) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ)) (c : Bytes)
    (hbad : ∀ inner, bhPartneredInnerBytes ctx.im.bobAccepted ctx.bi.meA.regId ctx.bi.hdr c = some inner →
      inner = [] ∨ (bhDecodePreKeyMsgE inner).isSome) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds_cli).run st_cli) =
      pure ((none, ds_cli), st_cli) := by
  rw [ctx.cli_dlB_eq run qep decT encT ext c]
  cases hp : bhPartneredInnerBytes ctx.im.bobAccepted ctx.bi.meA.regId ctx.bi.hdr c with
  | none => simp only [Option.isNone_none, ↓reduceIte, StateT.run_pure]
  | some inner =>
    obtain ⟨hal, hfind⟩ :=
      (cliAdapterTrans_A_bad_common ctx.h_tr (hbad inner hp)).2 c (bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp)
    have hgsIn : bhAlignTransForBob ctx.im.bobAccepted ctx.bi.meA.regId ctx.bi.hdr c ctx.gs_cli = ctx.gs_cli := by
      unfold bhAlignTransForBob
      cases hacc : ctx.im.bobAccepted with
      | false => rfl
      | true =>
        rw [hacc] at hp
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hal]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    unfold cliRunStdSM
    simp only [hgsIn, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_lift,
      StateT.run_liftM, pure_bind, bind_assoc]
    rw [show (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT)
          (.inl (.inl (.inr (.B, c))))).run ctx.gs_cli = _ from stepR_deliver_eq _ _ _ _ _ _ _,
      show ctx.gs_cli.inTransit Party.B.other c = none from hfind]
    simp only [Option.isNone_none, Bool.or_true, ↓reduceIte, pure_bind, bhMetaAfterSM, bhIsBobAcceptSMResp,
      Bool.and_false, Bool.false_eq_true, ctx.hds_same]

private theorem BobActiveCtx.cli_ijB_eq {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e}
    {i : ℕ} (ctx : BobActiveCtx hRel i) (run : CliRun) (qep : ℕ) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    (hacc : ctx.im.bobAccepted = true) (c : Bytes) (hmal : bhMalformedPreKeyForBob true ctx.bi.hdr c = false) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli) =
      if (bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr c).isNone ||
          bhPartneredInTransitA true ctx.bi.meA.regId ctx.bi.hdr c ctx.gs_cli then pure ((none, ds_cli), st_cli)
      else bobCliIjStep run W qep decT encT st_cli ds_cli i ctx.bi ctx.im ctx.gs_cli c := by
  unfold cliDrvSM cliStepLocalSM cliRunStdSM
  simp only [StateT.run_bind, StateT.run_get, pure_bind, ctx.hClean, ctx.hbi_opt, ctx.him_opt, ctx.hgs_cli,
    hacc, hmal, bhIsBobRecvSMQuery, Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  split_ifs
  · simp only [StateT.run_pure]
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_lift, StateT.run_liftM,
      pure_bind, bind_assoc, bhIsBobAcceptSMResp, bhMetaAfterSM, hacc, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]

end BobCtxDef

section BobEarlyExit
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

private theorem cliDrvSM_bob_coupled_dispatch
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliE2ERemoteIdInv σ_e2e) (i : ℕ) (isInj : Bool) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i)
    (hActive : BobActiveCtx hRel i → 0 < qs_rem i →
      cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
        (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, bobRecvQuery ℓ isInj c⟩).run ds_cli).run st_cli)
        (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
          (.inr ⟨i, bobRecvQuery ℓ isInj c⟩)).run σ_ad).run σ_e2e)) :
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, bobRecvQuery ℓ isInj c⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
        (.inr ⟨i, bobRecvQuery ℓ isInj c⟩)).run σ_ad).run σ_e2e) := by
  have hqs_eq : (fun k => if k = i then qs_rem k - 1 else qs_rem k) = Function.update qs_rem i (qs_rem i - 1) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp [Function.update]
    · simp [Function.update, hk]
  rw [hqs_eq]
  refine cliDrvSM_clean_dispatch run X W qep decT encT ext ki hRel i (bobRecvQuery ℓ isInj c)
    (fun h1 h2 => by
      rw [h1, h2]
      exact cliAdapterStepCoupled_ret _ st_cli ds_cli σ_ad σ_e2e (cliAdapterDrvRel_decrement_i hRel i))
    fun ctx => ?_
  have hikA_eq : bhInstIkACorrupted ds_cli ctx.bi = bhE2EInstIkACorr σ_e2e ctx.d := by
    unfold bhInstIkACorrupted bhE2EInstIkACorr
    rw [ctx.hInstRel.sid_eq.1, ctx.hInstRel.hdr_eq.1, hRel.base_e2e_eq, hRel.corrPrins_eq]
    rfl
  cases hNC : (!ctx.im.bobAccepted && bhInstIkACorrupted ds_cli ctx.bi) with
  | false =>
    have hNC_e2e : (!ctx.im_e2e.bobAccepted && bhE2EInstIkACorr σ_e2e ctx.d) = false := by
      rw [ctx.hacc_m, ← hikA_eq]
      exact hNC
    exact hActive ⟨ctx, hikA_eq, hNC, hNC_e2e,
      (hRem ctx.d (ctx.hd_def ▸ List.getElem_mem ctx.hi_e2e) ctx.gs_m ctx.hgs_m).2⟩ (hq_pos ctx.hi_cli)
  | true =>
    have hqb : bhIsBobRecvSMQuery (bobRecvQuery ℓ isInj c) = true := by
      cases isInj
      all_goals rfl
    have hIkQ : (!ctx.im.bobAccepted && bhIsBobRecvSMQuery (bobRecvQuery ℓ isInj c) &&
        bhInstIkACorrupted ds_cli ctx.bi) = true := by simpa [hqb] using hNC
    rw [show (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, bobRecvQuery ℓ isInj c⟩).run ds_cli).run st_cli) =
          pure ((bhSmDefaultWithSpqr (bobRecvQuery ℓ isInj c),
            { ds_cli with
              instMeta := ds_cli.instMeta.set i
                { ctx.im with
                  bobAccepted := true
                  ikACorrAtAccept := true } }), st_cli) by
        unfold cliDrvSM
        simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, ctx.hClean,
          ctx.hbi_opt, ctx.him_opt, hIkQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte],
      cliComposedAdapterImplWith_bob_of_stepLocalSm_none (modelPrims X W) ki W.C W.Q.K qep decT encT i isInj c
        σ_ad σ_e2e
        { σ_e2e with
          instMeta := σ_e2e.instMeta.set i
            { ctx.im_e2e with
              bobAccepted := true
              ikACorrAtAccept := true } }
        (fun sq hsq => by
          have hsq' : bhIsBobRecvSMQuery sq = true := by
            cases isInj
            · exact hsq
            · obtain ⟨_, rfl⟩ := hsq
              rfl
          have hIkE : (!ctx.im_e2e.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ_e2e ctx.d) = true := by
            rw [ctx.hacc_m, hsq', ← hikA_eq]
            simpa using hNC
          unfold bhE2EStepLocalSm
          simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, hIkE, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
        (Or.inr (by simp [ctx.hinst_ad]))]
    refine cliAdapterStepCoupled_ret _ st_cli _ σ_ad _ ?_
    have hU := ctx.updateSameAd ctx.bi ctx.d
      { ctx.im with
        bobAccepted := true
        ikACorrAtAccept := true }
      { ctx.im_e2e with
        bobAccepted := true
        ikACorrAtAccept := true }
      { cliAdapterInstRel_mono_q_rem ctx.hInstRel (Nat.sub_le _ 1) with
        im_eq := by rw [ctx.hInstRel.im_eq]
        handshake_rel := by
          obtain ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, _⟩ := ctx.hInstRel.handshake_rel
          refine ⟨bE, dk, aC, uI, bnd, tI, ss, h1, h2, h3, fun _ _ _ _ hc _ => ?_⟩
          cases hc
        gs_rel := by
          rw [ctx.hgs_cli, ctx.hgs_m]
          exact ⟨ctx.hb_eq, ctx.h_win⟩ }
    simpa only [ctx.hbi_def, ctx.hd_def, list_set_getElem_self_cli ds_cli.bhInsts i ctx.hi_cli,
      list_set_getElem_self_cli σ_e2e.insts i ctx.hi_e2e] using hU

end BobEarlyExit

/-! ## Bob deliver (`dl_B`) step coupling -/

section BobDeliver
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

/-- Shared Bob deliver coupling for all three active cases (first prekey, matched prekey, whisper). -/
private theorem bob_dl_active_deliver_step
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : BobActiveCtx hRel i) (c_cli inner : Bytes)
    (updAd : Option (SM.RecvResult (Plain ℓ)) → CliAdapterState S)
    (imE_fn : Option (SM.RecvResult (Plain ℓ)) → ModelDriverInstanceMeta S)
    (hp : bhPartneredInnerBytes ctx.im.bobAccepted ctx.bi.meA.regId ctx.bi.hdr c_cli = some inner)
    (hne : inner ≠ [])
    (himE_fn : ∀ r, imE_fn r =
      if !ctx.im_e2e.bobAccepted &&
          bhIsBobAcceptSMResp (St := GhostState Bytes) (PQC := BitVec 512) (.inl (.inl (.inr (.B, inner)))) r then
        { ctx.im_e2e with
          bobAccepted := true
          ikACorrAtAccept := bhE2EInstIkACorr σ_e2e ctx.d }
      else ctx.im_e2e)
    (hUpdNone : updAd none = σ_ad) (hUpdRej : updAd (some .rejected) = σ_ad)
    (hUpdAcc : ∀ t' i' mo, (updAd (some (.accepted t' i' mo))).2.2 = σ_ad.2.2 ∧
      (updAd (some (.accepted t' i' mo))).1 i = some { ctx.inst with bobAccepted := true } ∧
      (updAd (some (.accepted t' i' mo))).2.1 i = σ_ad.2.1 i ∧
      (∀ k, k ≠ i → (updAd (some (.accepted t' i' mo))).1 k = σ_ad.1 k) ∧
      (∀ k, k ≠ i → (updAd (some (.accepted t' i' mo))).2.1 k = σ_ad.2.1 k))
    (hrcv : ∀ rc, inner.length ≤ 1_000_300 → inner.length + 2048 < 2 ^ 32 →
      (smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .B) c_cli rc =
        ((smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) inner rc).map
          (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => bhInstExtrasB ctx.inst) g', t, idx, pt)) ∧
      (∀ g' t idx pt, (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) inner rc = some (g', t, idx, pt) →
        g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
        g'.session.remoteIdentity = some ctx.d.idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept ctx.bi (cliPqSigsOf st_cli ctx.bi))
          (bhInstExtrasB ctx.inst) g' (qs_rem i - 1))) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliRunStdSM S ℓ run W qep decT encT ds_cli i ctx.bi ctx.im ctx.gs_cli
        (.inl (.inl (.inr (.B, c_cli))))).run ds_cli).run st_cli)
      (bobModStep W.C W.Q.K qep decT encT σ_e2e i ctx.d updAd imE_fn ctx.gs_m false inner) := by
  set transIn := if !ctx.im.bobAccepted then ctx.gs_cli.trans else bhAlignTransList inner c_cli ctx.gs_cli.trans
  have hgsIn : bhAlignTransForBob ctx.im.bobAccepted ctx.bi.meA.regId ctx.bi.hdr c_cli ctx.gs_cli =
      { ctx.gs_cli with trans := transIn } := by
    unfold bhAlignTransForBob
    cases hacc : ctx.im.bobAccepted
    · simp only [transIn, hacc, Bool.not_false, ↓reduceIte]
    · simp only [transIn, hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hacc ▸ hp]
  have hfind : (transIn.find? (fun r => r.pos.sender == .A && decide (r.ct = c_cli))).map (fun r => (r.pos, r.msg)) =
      (ctx.gs_m.trans.find? (fun r => r.pos.sender == .A && decide (r.ct = inner))).map (fun r => (r.pos, r.msg)) := by
    obtain ⟨hfind0, hal0⟩ := cliAdapterAlignTransList_find?_A ctx.h_tr
      (bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp) hne
    cases hacc : ctx.im.bobAccepted with
    | true => simp only [transIn, hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfind0]
    | false =>
      have hp0 := hp
      rw [hacc] at hp0
      unfold bhPartneredInnerBytes at hp0
      cases hdec : bhDecodePreKeyMsgE c_cli with
      | none => simp [hdec] at hp0
      | some m =>
        simp only [Bool.not_false, ↓reduceIte, hdec] at hp0
        split_ifs at hp0 with hexp
        obtain rfl : m.inner = inner := Option.some.inj hp0
        have hc_exp : c_cli = wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId ctx.d.sid) ctx.d.hdr m.inner).bytes := by
          rw [← ctx.hInstRel.regIdA_eq.1, ← ctx.hInstRel.hdr_eq.1]
          exact beq_iff_eq.mp hexp
        simpa only [transIn, hacc, Bool.not_false, ↓reduceIte, hal0 hacc hc_exp] using hfind0
  set gsIn : SM.GameState BinState (Plain ℓ) Bytes := { ctx.gs_cli with trans := transIn }
  have hrun_eq : (((cliRunStdSM S ℓ run W qep decT encT ds_cli i ctx.bi ctx.im ctx.gs_cli
      (.inl (.inl (.inr (.B, c_cli))))).run ds_cli).run st_cli) =
      ((SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT)
          (.inl (.inl (.inr (.B, c_cli))))).run gsIn >>= fun x =>
        let gs' : SM.GameState BinState (Plain ℓ) Bytes := match x.1 with
          | some (.accepted _ _ _) =>
            match gsIn.inTransit .A c_cli with
            | some rM => { x.2 with trans := ctx.gs_cli.trans.filter (·.pos != rM.pos) }
            | none => { x.2 with trans := ctx.gs_cli.trans }
          | _ => { x.2 with trans := ctx.gs_cli.trans }
        pure ((x.1,
          { ds_cli with
            bhInsts := ds_cli.bhInsts.set i { ctx.bi with gs := some gs' }
            instMeta := ds_cli.instMeta.set i (bhMetaAfterSM (PQC := BitVec 512) ds_cli ctx.bi ctx.im
              (.inl (.inl (.inr (.B, c_cli)))) x.1) }), st_cli)) := by
    unfold cliRunStdSM
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_lift,
      StateT.run_liftM, pure_bind, bind_assoc, hgsIn]
    congr 1
    funext x
    cases x.1 with
    | none => rfl
    | some r =>
      cases r
      all_goals rfl
  rw [hrun_eq]
  refine cliAdapter_deliver_coupled_gen ctx.h_win hfind (fun _ => rfl) (fun _ => rfl)
    ⟨rfl, ?_⟩
    fun r_cli r_m rc _ hr_cli hr_m hpos => ?_
  · simp only [bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hUpdNone,
      himE_fn, gsIn]
    rw [ctx.hds_same, ctx.he2e_same]
    exact ctx.hR
  have hsat := List.find?_some hr_m
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsat
  have hlenm := hsat.2 ▸ cliAdapterTrans_m_ct_len ctx.h_tr r_m (List.mem_of_find?_eq_some hr_m) (hsat.2 ▸ hne)
  obtain ⟨hrcv_eq, hpost⟩ := hrcv rc hlenm.1 hlenm.2
  rcases hrm : (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) inner rc with _ | ⟨g', t', i', m'⟩
  · refine Or.inl ⟨?_, rfl, ⟨rfl, ?_⟩⟩
    · change (smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .B) c_cli rc = none
      rw [hrcv_eq, hrm]
      rfl
    · simp only [bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hUpdRej,
        himE_fn, gsIn]
      rw [ctx.hds_same, ctx.he2e_same]
      exact ctx.hR
  · obtain ⟨hg'_p, hg'_ep, hg'_ppk, _, hg'_act⟩ := hpost g' t' i' m' hrm
    refine Or.inr ⟨binStateOfUnderExtras (fun _ => bhInstExtrasB ctx.inst) g', g', t', i', m', ?_, rfl, ⟨?_, ?_⟩⟩
    · change (smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .B) c_cli rc = _
      rw [hrcv_eq, hrm]
      rfl
    · simp only [gsIn, hpos, ctx.h_ch]
    obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := hUpdAcc t' i' (if ctx.gs_m.chall.contains r_m.pos then none else some m')
    set im' : ModelDriverInstanceMeta S :=
      if !ctx.im.bobAccepted then
        { ctx.im with
          bobAccepted := true
          ikACorrAtAccept := bhInstIkACorrupted ds_cli ctx.bi }
      else ctx.im
    have him'_acc : im'.bobAccepted = true := by
      dsimp only [im']
      cases hacc : ctx.im.bobAccepted
      all_goals simp [hacc]
    have him'_corr : im'.ikACorrAtAccept = false := by
      dsimp only [im']
      cases hacc : ctx.im.bobAccepted with
      | false => simpa [hacc] using ctx.hNC
      | true => exact ctx.hCorr
    have him'_resp : im'.respPrin = ctx.im.respPrin ∧ im'.respSpkIdx = ctx.im.respSpkIdx ∧
        im'.instOpkId? = ctx.im.instOpkId? := by
      dsimp only [im']
      split_ifs
      all_goals exact ⟨rfl, rfl, rfl⟩
    have hupd_e2e : imE_fn (some (.accepted t' i' (if ctx.gs_m.chall.contains r_m.pos then none else some m'))) =
        im' := by
      rw [himE_fn]
      simp only [bhIsBobAcceptSMResp, Bool.and_true, im', ← ctx.hikA_eq, ← ctx.hInstRel.im_eq]
    simp only [show gsIn.inTransit .A c_cli = some r_cli from hr_cli, hpos, hupd_e2e,
      show bhMetaAfterSM (PQC := BitVec 512) ds_cli ctx.bi ctx.im (.inl (.inl (.inr (.B, c_cli))))
        (some (.accepted t' i' (if gsIn.chall.contains r_m.pos then none else some m'))) = im' by
        simp only [bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_true, im']]
    exact cliAdapterDrvRel_update_inst_ad hRel ctx.hi_cli _ _ im' im' { ctx.inst with bobAccepted := true }
      (σ_ad.2.1 i) hu1 hu2 hu3 hu4 hu5
      (cliAdapterInstRel_of_bob_accept_step (Nat.sub_le _ _) ctx.hInstRel ctx.hgs_cli ctx.hgs_m ctx.hCorr
        g' r_m.pos transIn him'_acc him'_corr ⟨him'_resp.1, him'_resp.2.1⟩ hg'_p hg'_ppk hg'_ep hg'_act)
      (ctx.him_def ▸ him'_resp)

private theorem bob_dl_active
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (hSpec : CliSpecPqxdh run X W) (ctx : BobActiveCtx hRel i)
    (hGood : cliClause2BadKemBool S (modelPrims X W) st_cli ds_cli = false)
    (hq_pos : 0 < qs_rem i) (c : Bytes) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
        (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run σ_ad).run σ_e2e) := by
  have hNoop_dl : ∀ (c' : Bytes), (c' = [] ∨ ∃ b0, c' = wireWhisper :: b0) →
      (∀ inner, bhWireInnerBytes c = some inner → inner = [] ∨ (bhDecodePreKeyMsgE inner).isSome) →
      cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
        (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds_cli).run st_cli)
        (bobE2EStepNone W.C W.Q.K qep decT encT σ_ad σ_e2e i c') := fun c' hc' hbad => by
    rw [ctx.cli_dlB_noop run qep decT encT ext c fun inner hp =>
      hbad inner (bhPartneredInnerBytes_wire_cli _ _ _ _ _ hp)]
    exact ctx.dummy qep decT encT c' hc'
  rw [cliComposedAdapterImplWith_dl_B_run, ctx.hinst_ad]
  cases hd : bhDecodePreKeyMsgE c with
  | some m =>
    have hreg := ctx.hInstRel.regIdA_eq.1
    have hhdr := ctx.hInstRel.hdr_eq.1
    dsimp only
    cases hinner : m.inner with
    | nil => exact hNoop_dl [] (Or.inl rfl) fun inner hw => Or.inl (by
        simp [bhWireInnerBytes, hd, hinner] at hw
        exact hw)
    | cons x xs =>
      rw [ctx.cli_dlB_eq run qep decT encT ext c]
      have hne : m.inner ≠ [] := by simp [hinner]
      obtain ⟨hc_eq, _⟩ := bhDecodePreKeyMsgE_eq_some_imp hd
      subst hc_eq
      cases hacc : ctx.im.bobAccepted with
      | false =>
        have hacc_m : ctx.im_e2e.bobAccepted = false := ctx.hacc_m.trans hacc
        have hik : bhE2EInstIkACorr σ_e2e ctx.d = false := by simpa [hacc_m] using ctx.hNC_e2e
        unfold bobE2EStepRecv bhE2EStepLocalSm
        simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hd, bhIsBobRecvSMQuery, hacc_m, hik,
          Bool.not_false, Bool.true_and, ↓reduceIte]
        by_cases hexp : (wirePrekey :: m.bytes) =
            wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId ctx.d.sid) ctx.d.hdr m.inner).bytes
        · have hexpb := beq_iff_eq.mpr hexp
          have hp : bhPartneredInnerBytes false ctx.bi.meA.regId ctx.bi.hdr (wirePrekey :: m.bytes) = some m.inner := by
            unfold bhPartneredInnerBytes
            simp only [Bool.not_false, ↓reduceIte, hd, hreg, hhdr, hexpb]
          simp only [hexpb, hp, Option.isNone_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc,
            pure_bind, bhPackSmResp]
          have hm_exp_bi : m = bhExpectedPreKeyMsg ctx.bi.meA.regId ctx.bi.hdr m.inner := by
            have h1 := congrArg bhDecodePreKeyMsgE (show wirePrekey :: m.bytes =
                wirePrekey :: (bhExpectedPreKeyMsg ctx.bi.meA.regId ctx.bi.hdr m.inner).bytes by
              rw [hreg, hhdr]
              exact hexp)
            rw [cliBhDecodePreKeyMsgE_wirePrekey, cliBhDecodePreKeyMsgE_wirePrekey] at h1
            exact Option.some.inj h1
          have hinst' := bhAdapterUpdateInstMeta_bob_eq_cli ctx.inst (wirePrekey :: m.bytes) fun m0 hm0 _ => by
            cases hd.symm.trans hm0
            rw [ctx.hInstRel.regIdA_eq.2, hm_exp_bi, hreg]
            rfl
          refine bob_dl_active_deliver_step run X W qep decT encT ctx (wirePrekey :: m.bytes) m.inner
            (cliBobAdapterUpdate ctx.inst (wirePrekey :: m.bytes) σ_ad i)
            (fun r => if bhIsBobAcceptSMResp (.inl (.inl (.inr (.B, m.inner)))) r then
              { ctx.im_e2e with
                bobAccepted := true
                ikACorrAtAccept := false } else ctx.im_e2e)
            (hacc ▸ hp) hne
            (fun _ => by simp only [hacc_m, hik, Bool.not_false, Bool.true_and]) rfl rfl ?_
            fun rc hlen1 hlen2 => ?_
          · intro _ _ _
            refine ⟨rfl, ?_, rfl, ?_, fun _ _ => rfl⟩
            · simp [cliBobAdapterUpdate, hinst']
            · intro k hk
              simp [cliBobAdapterUpdate, hk]
          obtain ⟨bEntry, hb_mem, hd_spkCoins, hspk_gen, _, _⟩ := ctx.hInstRel.resp_bundle_rel
          obtain ⟨_, dk, aliceCoins, _, _, _, _, _, hTape, hSpkRel, hInitB⟩ := ctx.hInstRel.handshake_rel
          obtain ⟨hPk_eq, hEnc_eq, hDecImp⟩ := hSpkRel bEntry hb_mem
          obtain ⟨hspkId, hkpkId, hacc_dk⟩ :=
            hDecImp (not_cliClause2BadKemBool_decaps_eq hGood hTape hb_mem hPk_eq.symm (hPk_eq ▸ hEnc_eq)) m.inner
          have hcap_exp : (wirePrekey :: (bhExpectedPreKeyMsg ctx.bi.meA.regId ctx.bi.hdr m.inner).bytes).length ≤
              stdinCapBytes := by
            have := wirePrekey_bytes_len_le (m := bhExpectedPreKeyMsg ctx.bi.meA.regId ctx.bi.hdr m.inner) (by
              change m.inner.length < 2 ^ 32
              omega)
            dsimp only [bhExpectedPreKeyMsg] at this ⊢
            unfold stdinCapBytes
            omega
          have hfirst := cliPqRecv_prekey_first_spec hSpec ctx.bi (cliPqSigsOf st_cli ctx.bi) ctx.d.idA ctx.d.idB
            ctx.d.spkCoins aliceCoins dk (qs_rem i) m.inner rc ctx.hidA_bi
            (ctx.hInstRel.idB_eq.2.2.trans ctx.hInstRel.idB_pub_eq) (hd_spkCoins ▸ hspk_gen) hlen2 hcap_exp
            ⟨hspkId, hkpkId⟩ hacc_dk
          have hgB0_m := (hInitB ctx.gs_cli ctx.gs_m ctx.hgs_cli ctx.hgs_m (by simp [ctx.hCorr]) (by simp [hacc])).symm
          have hxB_inst : bhRecvExtrasOfHdr ctx.bi.meA ctx.bi.meB ctx.bi.hdr = bhInstExtrasB ctx.inst := by
            rw [ctx.hInstRel.extrasB_eq, hhdr]
          dsimp only at hfirst
          rw [← hm_exp_bi, ← ctx.hInstRel.stB0_empty, hgB0_m, hxB_inst, ← ctx.h_stB0 (by simp [hacc])] at hfirst
          refine ⟨hfirst.1, fun g' t idx pt h => ?_⟩
          obtain ⟨a, hb, c, d, e⟩ := hfirst.2 g' t idx pt h hq_pos
          refine ⟨a, ?_, c, d, e⟩
          omega
        · have hexpb : ((wirePrekey :: m.bytes) ==
              wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId ctx.d.sid) ctx.d.hdr m.inner).bytes) = false := by
            simpa using hexp
          simp only [hexpb, show bhPartneredInnerBytes false ctx.bi.meA.regId ctx.bi.hdr (wirePrekey :: m.bytes) = none
              by simp [bhPartneredInnerBytes, hd, hreg, hhdr, hexpb],
            Option.isNone_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, cliBobAdapterUpdate]
          exact cliAdapterStepCoupled_ret _ _ _ _ _ ctx.hR
      | true =>
        have hacc_m : ctx.im_e2e.bobAccepted = true := ctx.hacc_m.trans hacc
        unfold bobE2EStepRecv bhE2EStepLocalSm
        simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hd, bhIsBobRecvSMQuery, hacc_m,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hh : bhHdrOfPreKeyMsg m = ctx.d.hdr
        · have hhb := beq_iff_eq.mpr hh
          have hhb_bi := beq_iff_eq.mpr (hh.trans hhdr.symm)
          have hp : bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr (wirePrekey :: m.bytes) = some m.inner := by
            unfold bhPartneredInnerBytes
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hhb_bi]
          simp only [hhb, hp, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc,
            pure_bind, bhPackSmResp]
          have hinst' := bhAdapterUpdateInstMeta_bob_eq_cli ctx.inst (wirePrekey :: m.bytes)
            fun _ _ h => by simp [ctx.h_acc.trans hacc] at h
          refine bob_dl_active_deliver_step run X W qep decT encT ctx (wirePrekey :: m.bytes) m.inner
            (cliBobAdapterUpdate ctx.inst (wirePrekey :: m.bytes) σ_ad i) (fun _ => ctx.im_e2e)
            (hacc ▸ hp) hne
            (fun _ => by simp only [hacc_m, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
            rfl rfl ?_ fun rc hlen1 hlen2 => ?_
          · intro _ _ _
            refine ⟨rfl, ?_, rfl, ?_, fun _ _ => rfl⟩
            · simp [cliBobAdapterUpdate, hinst']
            · intro k hk
              simp [cliBobAdapterUpdate, hk]
          rw [ctx.hbinB hacc]
          exact cliPqRecv_prekey_matched_spec hSpec ctx.bi (cliPqSigsOf st_cli ctx.bi) ctx.d.idA ctx.d.idB
            ctx.d.spkCoins (bhInstExtrasB ctx.inst) (ctx.gs_m.st .B) (qs_rem i) (wirePrekey :: m.bytes) m rc
            (ctx.h_actB hacc) hq_pos ctx.h_pB (ctx.h_epB1 hacc) (by
              rw [ctx.hInstRel.extrasB_eq, ← hhdr]
              rfl) ctx.hidA_bi ctx.hremB hd hhb_bi hlen2 (by
              have := wirePrekey_bytes_len_le (m := m) (by omega)
              unfold stdinCapBytes
              omega)
        · have hhb : (bhHdrOfPreKeyMsg m == ctx.d.hdr) = false := by simpa using hh
          simp only [hhb, show bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr (wirePrekey :: m.bytes) = none by
              simp [bhPartneredInnerBytes, hd, hhdr ▸ hhb],
            Option.isNone_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, cliBobAdapterUpdate]
          exact cliAdapterStepCoupled_ret _ _ _ _ _ ctx.hR
  | none =>
    dsimp only
    rcases c with _ | ⟨t, body⟩
    · exact hNoop_dl [] (Or.inl rfl) fun _ hw => by cases hw
    · by_cases ht : t = wireWhisper
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte]
        have hw : bhWireInnerBytes (wireWhisper :: body) = some body := by
          simp [bhWireInnerBytes, bhDecodePreKeyMsgE_wireWhisper]
        cases hdb : bhDecodePreKeyMsgE body with
        | some mb => exact hNoop_dl _ (Or.inr ⟨body, rfl⟩) fun _ h1 => Or.inr (by
            obtain rfl := Option.some.inj (hw.symm.trans h1)
            simp [hdb])
        | none =>
          rcases body with _ | ⟨b0, bs⟩
          · exact hNoop_dl [] (Or.inl rfl) fun _ h1 => Or.inl (Option.some.inj (hw.symm.trans h1)).symm
          · rw [ctx.cli_dlB_eq run qep decT encT ext (wireWhisper :: b0 :: bs)]
            cases hacc : ctx.im.bobAccepted with
            | false =>
              have hacc_m : ctx.im_e2e.bobAccepted = false := ctx.hacc_m.trans hacc
              have hik : bhE2EInstIkACorr σ_e2e ctx.d = false := by simpa [hacc_m] using ctx.hNC_e2e
              simp only [show bhPartneredInnerBytes false ctx.bi.meA.regId ctx.bi.hdr
                    (wireWhisper :: b0 :: bs) = none by simp [bhPartneredInnerBytes, hd],
                Option.isNone_none, ↓reduceIte, StateT.run_pure]
              unfold bobE2EStepRecv bhE2EStepLocalSm
              simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hacc_m, hik, hdb, bhIsBobRecvSMQuery,
                Bool.not_false, Bool.true_and, ↓reduceIte]
              exact cliAdapterStepCoupled_ret _ _ _ _ _ ctx.hR
            | true =>
              have hp : bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr (wireWhisper :: b0 :: bs) =
                  some (b0 :: bs) := by simp [bhPartneredInnerBytes, hd]
              have hacc_m : ctx.im_e2e.bobAccepted = true := ctx.hacc_m.trans hacc
              simp only [hp, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              unfold bobE2EStepRecv bhE2EStepLocalSm
              simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hacc_m, hdb, bhIsBobRecvSMQuery,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bhPackSmResp, bind_assoc, pure_bind]
              refine bob_dl_active_deliver_step run X W qep decT encT ctx (wireWhisper :: b0 :: bs) (b0 :: bs)
                (fun _ => σ_ad) (fun _ => ctx.im_e2e) (hacc ▸ hp) (List.cons_ne_nil _ _)
                (fun _ => by simp only [hacc_m, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
                rfl rfl (fun _ _ _ => ⟨rfl, (ctx.inst_bobAccepted_self hacc).symm ▸ ctx.hinst_ad, rfl,
                  fun _ _ => rfl, fun _ _ => rfl⟩) fun rc hlen1 hlen2 => ?_
              rw [ctx.hbinB hacc]
              exact cliPqRecv_whisper_spec hSpec ctx.bi (cliPqSigsOf st_cli ctx.bi) ctx.d.idA ctx.d.idB
                ctx.d.spkCoins (bhInstExtrasB ctx.inst) (ctx.gs_m.st .B) (qs_rem i) (b0 :: bs) rc
                (ctx.h_actB hacc) hq_pos ctx.h_pB (ctx.h_epB1 hacc) ctx.hidA_bi ctx.hremB
                (by
                  rw [List.length_cons]
                  omega)
                (by
                  unfold stdinCapBytes
                  rw [List.length_cons]
                  omega)
      · have htb : (t == wireWhisper) = false := by simpa using ht
        simp only [htb, Bool.false_eq_true, ↓reduceIte]
        exact hNoop_dl _ (Or.inr ⟨t :: body, rfl⟩) fun _ h1 => by simp [bhWireInnerBytes, hd, htb] at h1

end BobDeliver

/-- Bob's deliver (`dl_B`) SM step coupling outside `cliClause2BadKemBool`. -/
theorem cliDrvSM_bob_dl_coupled {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hSpec : CliSpecPqxdh run X W)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliE2ERemoteIdInv σ_e2e)
    (hGood : cliClause2BadKemBool S (modelPrims X W) st_cli ds_cli = false)
    (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      (((cliDrvSM S ℓ run W qep decT encT ext
          ⟨i, .inl (.inl (.inr (.B, c)))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
          (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)).run σ_ad).run σ_e2e) := by
  exact cliDrvSM_bob_coupled_dispatch run X W ki qep decT encT ext hRel hRem i false c hq_pos fun ctx hq =>
    bob_dl_active run X W ki qep decT encT ext hSpec ctx hGood hq c

/-! ## Bob inject (`ij_B`) step coupling -/

section BobInject
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

private theorem cli_ijB_malformed_deq
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (hSpec : CliSpecPqxdh run X W) (ctx : BobActiveCtx hRel i) (st : PqParty) (c : Bytes)
    (hwf : PqxdhPartyInSpecDomain W st)
    (hsB_party : (ctx.gs_cli.st .B).party = .B) (hsB_emp : (!(ctx.gs_cli.st .B).bytes.isEmpty) = ctx.im.bobAccepted)
    (hmal : bhMalformedPreKeyForBob ctx.im.bobAccepted ctx.bi.hdr c = true)
    (hPre : ctx.im.bobAccepted = false → st.session = none)
    (hPost : ctx.im.bobAccepted = true → ∀ x0 g0, st.session = some (x0, g0) →
      x0.aliceBaseKey = djbKey (u8Vec 32 ctx.bi.hdr.ekAPk) ∧ g0.session.sessionVersion = 4)
    (hinp : ∀ body rc, c = wirePrekey :: body →
      cliPqInputs W (cliPqDirOf ctx.bi (cliPqSigsOf st_cli ctx.bi) (ctx.gs_cli.st .B)) (ctx.gs_cli.st .B).bytes
        (.recv (partyAddress (ctx.gs_cli.st .B).party.other)) [] (HMAC.keyToBytes32 rc) c =
        pqRecvInputs W st (wirePrekey :: body) rc) :
    DEq
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli)
      (pure ((none, ds_cli), st_cli)) := by
  have hrcv : ∀ rc, (smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .B) c rc = none := fun rc => by
    change cliPqReceive run W ℓ ctx.bi (cliPqSigsOf st_cli ctx.bi) (ctx.gs_cli.st .B) c rc = none
    unfold cliPqReceive
    by_cases hlen : cliPqLenOk c = true
    · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hc32 : c.length < 2 ^ 32 := by
        unfold cliPqLenOk shortCiphertext at hlen
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hlen).1
      have hdec := bhMalformedPreKeyForBob_imp_decode_none hmal
      rw [hsB_party]
      dsimp only
      rw [hdec, hsB_emp]
      simp only [hmal, ↓reduceIte]
      obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob (st := st) hmal hPre hPost
      have hbody : body.length < 2 ^ 32 := by
        rw [hc_eq] at hc32
        simp at hc32
        omega
      unfold cliPqRecv
      dsimp only
      rw [hinp body rc hc_eq, (hSpec st hwf).2.2.2.2.2 body rc hbody hrej]
      split_ifs
      all_goals rfl
    · simp [hlen]
  have hnc_full : (!ctx.im.bobAccepted && bhIsBobRecvSMQuery (.inl (.inr (.B, c)) :
      (cliGameSmSpec ℓ (BitVec 512)).Domain) && bhInstIkACorrupted ds_cli ctx.bi) = false := by
    simpa [bhIsBobRecvSMQuery] using ctx.hNC
  unfold cliDrvSM cliStepLocalSM cliRunStdSM
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_lift, StateT.run_liftM,
    pure_bind, bind_assoc, ctx.hClean, ctx.hbi_opt, ctx.him_opt, ctx.hgs_cli, hnc_full, hmal,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT)
      (.inl (.inr (.B, c)))).run ctx.gs_cli = _ from injectR_run _ _ _ _ _ _ _]
  split_ifs
  · simp only [pure_bind, bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      ctx.hds_same]
    exact DEq.refl _
  · simp only [bind_assoc, pure_bind]
    have hpost_eq : ∀ rc, injectPost (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT)
        ctx.gs_cli .B c rc = (some .rejected, ctx.gs_cli) := fun rc => by
      unfold injectPost
      rw [hrcv rc]
    simp only [hpost_eq, bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      ctx.hds_same]
    exact DEq.bind_const _ _

/-- Shared post-accept Bob inject coupling step (both real decryption and dual-rejection). -/
private theorem bob_ij_post_real_step
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : BobActiveCtx hRel i) (hacc : ctx.im.bobAccepted = true) (c_cli c_m : Bytes)
    (hcond :
      (ctx.gs_cli.win || (ctx.gs_cli.inTransit Party.B.other c_cli).isSome || !(ctx.gs_cli.safeInj (2 + 1)) ||
          !((cfgCli ℓ decT encT).injOK c_cli)) =
      (ctx.gs_m.win || (ctx.gs_m.inTransit Party.B.other c_m).isSome || !(ctx.gs_m.safeInj (2 + 1)) ||
          !((cfgMod ℓ decT encT).injOK c_m)))
    (hrcv : ∀ rc,
      (smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .B) c_cli rc =
        ((smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) c_m rc).map
          (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => bhInstExtrasB ctx.inst) g', t, idx, pt)) ∧
      (∀ g' t idx pt, (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) c_m rc = some (g', t, idx, pt) →
        g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
        g'.session.remoteIdentity = some ctx.d.idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept ctx.bi (cliPqSigsOf st_cli ctx.bi))
          (bhInstExtrasB ctx.inst) g' (qs_rem i - 1))) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (bobCliIjStep run W qep decT encT st_cli ds_cli i ctx.bi ctx.im ctx.gs_cli c_cli)
      (bobModStep W.C W.Q.K qep decT encT σ_e2e i ctx.d (fun _ => σ_ad) (fun _ => ctx.im_e2e)
        ctx.gs_m true c_m) := by
  refine cliAdapter_inject_coupled_gen hcond (fun _ => rfl) (ctx.htriv_eq Party.B.other)
    ⟨rfl, ?_⟩ ⟨rfl, ?_⟩
    (fun _ => ⟨rfl, ctx.updateSameAd _ _ ctx.im ctx.im_e2e
      (cliAdapterInstRel_set_win (cliAdapterInstRel_mono_q_rem ctx.hInstRel (Nat.sub_le _ _))
        ctx.hgs_cli ctx.hgs_m)⟩)
    fun rc => ?_
  · dsimp only
    rw [ctx.hds_same, ctx.he2e_same]
    exact ctx.hR
  · dsimp only
    rw [ctx.hds_same, ctx.he2e_same]
    exact ctx.hR
  obtain ⟨hrcv_eq, hpost⟩ := hrcv rc
  rcases hrm : (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) c_m rc with _ | ⟨g', t', i', m'⟩
  · refine Or.inl ⟨?_, rfl⟩
    rw [hrcv_eq, hrm]
    rfl
  · obtain ⟨hg'_p, hg'_ep, hg'_ppk, _, hg'_actB⟩ := hpost g' t' i' m' hrm
    refine Or.inr ⟨binStateOfUnderExtras (fun _ => bhInstExtrasB ctx.inst) g', g', t', i', m', ?_, rfl,
      fun _ => ⟨rfl, ctx.updateSameAd _ _ ctx.im ctx.im_e2e ?_⟩⟩
    · rw [hrcv_eq, hrm]
      rfl
    · rw [← ctx.hInstRel.im_eq, ← ctx.inst_bobAccepted_self hacc]
      exact cliAdapterInstRel_of_bob_accept_step (Nat.sub_le _ _) ctx.hInstRel ctx.hgs_cli ctx.hgs_m
        ctx.hCorr g' ⟨Party.B.other, t', i'⟩ ctx.gs_cli.trans hacc ctx.hCorr ⟨rfl, rfl⟩
        hg'_p hg'_ppk hg'_ep hg'_actB

private theorem bob_ij_post_dual_rej
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : BobActiveCtx hRel i) (hacc : ctx.im.bobAccepted = true)
    (c_cli inner rest_m : Bytes) (hw : bhWireInnerBytes c_cli = some inner)
    (hbad : inner = [] ∨ (bhDecodePreKeyMsgE inner).isSome)
    (hic : (cfgCli ℓ decT encT).injOK c_cli = true)
    (him : (cfgMod ℓ decT encT).injOK (wireWhisper :: rest_m) = true)
    (hrcv : ∀ rc, (smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .B) c_cli rc = none) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (if ctx.gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = true then
          pure ((none, ds_cli), st_cli)
       else bobCliIjStep run W qep decT encT st_cli ds_cli i ctx.bi ctx.im ctx.gs_cli c_cli)
      (bobModStep W.C W.Q.K qep decT encT σ_e2e i ctx.d (fun _ => σ_ad) (fun _ => ctx.im_e2e)
        ctx.gs_m true (wireWhisper :: rest_m)) := by
  have hany0 := (cliAdapterTrans_A_bad_common ctx.h_tr hbad).1
  simp only [hany0, Bool.false_eq_true, ↓reduceIte]
  refine bob_ij_post_real_step run X W qep decT encT ctx hacc c_cli (wireWhisper :: rest_m)
    (by rw [ctx.inTransit_B_none_of_any_false hw hany0,
      show ctx.gs_m.inTransit Party.B.other (wireWhisper :: rest_m) = none from
        cliAdapterTrans_find?_m_ww_none ctx.h_tr _ _, ctx.hsafe, ctx.h_win, hic, him])
    fun rc => ?_
  refine ⟨?_, fun _ _ _ _ h => ?_⟩
  · rw [hrcv rc]
    simp [smModSch, sessionSchemeFixedSpk, params_receive_wireWhisper_cons]
  · simp [smModSch, sessionSchemeFixedSpk, params_receive_wireWhisper_cons] at h

private theorem bob_ij_post_nonempty
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : BobActiveCtx hRel i) (hacc : ctx.im.bobAccepted = true)
    (c_cli inner : Bytes) (hw : bhWireInnerBytes c_cli = some inner) (hne : inner ≠ [])
    (hinj : (cfgCli ℓ decT encT).injOK c_cli = (cfgMod ℓ decT encT).injOK inner)
    (hrcv : ∀ rc,
      (smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .B) c_cli rc =
        ((smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) inner rc).map
          (fun (g', t, idx, pt) => (binStateOfUnderExtras (fun _ => bhInstExtrasB ctx.inst) g', t, idx, pt)) ∧
      (∀ g' t idx pt, (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .B) inner rc = some (g', t, idx, pt) →
        g'.party = .B ∧ 0 < g'.epoch ∧ g'.session.pendingPreKey = false ∧
        g'.session.remoteIdentity = some ctx.d.idA ∧
        CliPartyActiveInv W (cliPqxdhDirBobAfterAccept ctx.bi (cliPqSigsOf st_cli ctx.bi))
          (bhInstExtrasB ctx.inst) g' (qs_rem i - 1))) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (if ctx.gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = true then
          pure ((none, ds_cli), st_cli)
       else bobCliIjStep run W qep decT encT st_cli ds_cli i ctx.bi ctx.im ctx.gs_cli c_cli)
      (bobModStep W.C W.Q.K qep decT encT σ_e2e i ctx.d (fun _ => σ_ad) (fun _ => ctx.im_e2e)
        ctx.gs_m true inner) := by
  have hanyeq := cliAdapterTrans_any_A_inner_eq ctx.h_tr inner hne
  by_cases hpitv : ctx.gs_cli.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner) = true
  · simp only [hpitv, ↓reduceIte]
    have hin : (ctx.gs_m.inTransit Party.B.other inner).isSome = true := by
      simp only [SM.GameState.inTransit, Party.other, List.find?_isSome]
      simpa [List.any_eq_true] using hanyeq.symm.trans hpitv
    unfold bobModStep
    rw [show (SM.oracleImplR (smModSch W.C W.Q.K ctx.d) (2 + 1) qep
          (cfgMod ℓ decT encT) (.inl (.inr (.B, inner)))).run ctx.gs_m = _ from injectR_run _ _ _ _ _ _ _]
    simp only [hin, Bool.or_true, Bool.true_or, ↓reduceIte, pure_bind, ctx.he2e_same]
    exact cliAdapterStepCoupled_ret _ _ _ _ _ ctx.hR
  · have hpitf := Bool.eq_false_iff.mpr hpitv
    simp only [hpitf, Bool.false_eq_true, ↓reduceIte]
    have htr_m : ctx.gs_m.inTransit Party.B.other inner = none :=
      List.find?_eq_none.mpr fun r hmem hr => by
        have hne := List.any_eq_false.mp (hanyeq.symm.trans hpitf) r hmem
        rw [show Party.B.other = .A from rfl] at hr
        simp [hr] at hne
    exact bob_ij_post_real_step run X W qep decT encT ctx hacc c_cli inner
      (by rw [ctx.inTransit_B_none_of_any_false hw hpitf, htr_m, ctx.hsafe, ctx.h_win, hinj]) hrcv

private theorem bob_ij_active_post
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (hSpec : CliSpecPqxdh run X W) (ctx : BobActiveCtx hRel i)
    (hacc : ctx.im.bobAccepted = true) (hq_pos : 0 < qs_rem i) (c : Bytes)
    (hmal : bhMalformedPreKeyForBob true ctx.bi.hdr c = false) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
        (.inr ⟨i, .inl (.inr (.B, c))⟩)).run σ_ad).run σ_e2e) := by
  have hacc_m : ctx.im_e2e.bobAccepted = true := ctx.hacc_m.trans hacc
  have hcap_fail : ∀ c_cli : Bytes, (cfgCli ℓ decT encT).injOK c_cli = false →
      cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
        (if (bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr c_cli).isNone ||
            bhPartneredInTransitA true ctx.bi.meA.regId ctx.bi.hdr c_cli ctx.gs_cli then pure ((none, ds_cli), st_cli)
         else bobCliIjStep run W qep decT encT st_cli ds_cli i ctx.bi ctx.im ctx.gs_cli c_cli)
        (bobE2EStepNone W.C W.Q.K qep decT encT σ_ad σ_e2e i (wireWhisper :: c_cli)) := fun c_cli hinj => by
    split_ifs
    · exact ctx.dummy qep decT encT _ (Or.inr ⟨_, rfl⟩)
    · rw [show bobCliIjStep run W qep decT encT st_cli ds_cli i ctx.bi ctx.im ctx.gs_cli c_cli =
          pure ((none, ds_cli), st_cli) by
        unfold bobCliIjStep
        rw [show (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep
              (cfgCli ℓ decT encT) (.inl (.inr (.B, c_cli)))).run ctx.gs_cli = _ from injectR_run _ _ _ _ _ _ _]
        simp only [hinj, Bool.not_false, Bool.or_true, ↓reduceIte, pure_bind, ctx.hds_same]]
      exact ctx.dummy qep decT encT _ (Or.inr ⟨_, rfl⟩)
  have he2e_none : ∀ c', bhDecodePreKeyMsgE c' = none →
      bobE2EStepRecv W.C W.Q.K qep decT encT (fun _ => σ_ad) σ_e2e i (.inl (.inr (.B, c'))) =
        bobModStep W.C W.Q.K qep decT encT σ_e2e i ctx.d (fun _ => σ_ad) (fun _ => ctx.im_e2e)
          ctx.gs_m true c' := fun _ hdc => by
    unfold bobE2EStepRecv bhE2EStepLocalSm bobModStep smModSch cfgMod
    simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hdc, hacc_m, bhIsBobRecvSMQuery,
      Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.and_true, ↓reduceIte, bhIsBobAcceptSMResp,
      bhPackSmResp, bind_assoc, pure_bind]
    rfl
  rw [ctx.cli_ijB_eq run qep decT encT ext hacc c hmal, cliComposedAdapterImplWith_ij_B_run]
  rcases c with _ | ⟨t, body⟩
  · have hdec : bhDecodePreKeyMsgE ([] : Bytes) = none := by
      unfold bhDecodePreKeyMsgE
      rfl
    simp only [show bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr [] = none by
        unfold bhPartneredInnerBytes
        rw [hdec]
        rfl,
      hdec, Option.isNone_none, Bool.true_or, List.isEmpty_nil, ↓reduceIte]
    exact ctx.dummy qep decT encT [] (Or.inl rfl)
  · by_cases ht : t = wireWhisper
    · subst ht
      have hspecW := fun (body' : Bytes) (rc : BitVec 256) (hc32 : (wireWhisper :: body').length < 2 ^ 32)
          (hcap : (wireWhisper :: body').length ≤ stdinCapBytes) =>
        (ctx.hbinB hacc).symm ▸ cliPqRecv_whisper_spec hSpec ctx.bi (cliPqSigsOf st_cli ctx.bi) ctx.d.idA ctx.d.idB
          ctx.d.spkCoins (bhInstExtrasB ctx.inst) (ctx.gs_m.st .B) (qs_rem i) body' rc (ctx.h_actB hacc) hq_pos
          ctx.h_pB (ctx.h_epB1 hacc) ctx.hidA_bi ctx.hremB hc32 hcap
      have hdc := bhDecodePreKeyMsgE_wireWhisper body
      have hw : bhWireInnerBytes (wireWhisper :: body) = some body := by simp [bhWireInnerBytes, hdc]
      have hp : bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr (wireWhisper :: body) = some body := by
        simp [bhPartneredInnerBytes, hdc]
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hcs : (decide ((wireWhisper :: body).length ≤ stdinCapBytes) &&
          shortCiphertext (wireWhisper :: body)) = true
      · have hcap := of_decide_eq_true (Bool.and_eq_true_iff.mp hcs).1
        have hshort := (Bool.and_eq_true_iff.mp hcs).2
        have hc32 := of_decide_eq_true hshort
        simp only [hp, bhPartneredInTransitA, Option.isNone_some, Bool.false_or, hcs, ↓reduceIte]
        rcases hdb : bhDecodePreKeyMsgE body with _ | mb
        · rcases body with _ | ⟨b0, bs⟩
          · simp only [List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true]
            rw [he2e_none _ (bhDecodePreKeyMsgE_wireWhisper _)]
            exact bob_ij_post_dual_rej run X W qep decT encT ctx hacc [wireWhisper] [] [wireWhisper] hw (Or.inl rfl)
              (by simp [cfgCli, bhConfigSpkS, bhInjOK, stdinCapBytes, hdc, shortCiphertext, ratchetKeyAdmissible])
              (by simp [cfgMod, configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyAdmissible])
              fun rc => by
                rw [(hspecW [] rc hc32 hcap).1]
                simp [sessionSchemeFixedSpk, params_receive_nil]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [he2e_none _ hdb]
            exact bob_ij_post_nonempty run X W qep decT encT ctx hacc _ (b0 :: bs) hw (List.cons_ne_nil _ _)
              (by simp only [cfgCli, cfgMod, bhConfigSpkS, bhInjOK, decide_eq_true hcap, hdc, hshort,
                Bool.true_and, beq_self_eq_true, ↓reduceIte, configRefuseEarlyBobCorr, configR1OnCurve])
              (fun rc => hspecW _ rc hc32 hcap)
        · obtain ⟨_, hhead⟩ := bhDecodePreKeyMsgE_eq_some_imp hdb
          rcases body with _ | ⟨b0, bs⟩
          · simp at hhead
          obtain rfl : b0 = wirePrekey := Option.some.inj hhead
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          rw [he2e_none _ (bhDecodePreKeyMsgE_wireWhisper _)]
          exact bob_ij_post_dual_rej run X W qep decT encT ctx hacc _ (wirePrekey :: bs) (wirePrekey :: bs) hw
            (Or.inr (by
              rw [hdb]
              rfl))
            (by simp only [cfgCli, bhConfigSpkS, bhInjOK, decide_eq_true hcap, hdc, hshort, Bool.true_and,
              beq_self_eq_true, ↓reduceIte, ratchetKeyOnCurve_wirePrekey_cons])
            (by simp only [cfgMod, configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyOnCurve_wireWhisper_cons])
            fun rc => by
              rw [(hspecW _ rc hc32 hcap).1]
              simp [sessionSchemeFixedSpk, params_receive_wirePrekey_cons]
      · simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
        exact hcap_fail (wireWhisper :: body) (Bool.eq_false_iff.mpr fun h => hcs (by
          unfold cfgCli bhConfigSpkS bhInjOK at h
          dsimp only at h
          exact (Bool.and_eq_true_iff.mp h).1))
    · have hhdr := ctx.hInstRel.hdr_eq.1
      have htb : (t == wireWhisper) = false := by simpa using ht
      simp only [htb, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rcases Option.eq_none_or_eq_some (bhDecodePreKeyMsgE (t :: body)) with hd | ⟨m, hd⟩
      · simp only [hd, show bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr (t :: body) = none by
            simp [bhPartneredInnerBytes, hd, htb],
          Option.isNone_none, Bool.true_or, ↓reduceIte]
        exact ctx.dummy qep decT encT _ (Or.inr ⟨_, rfl⟩)
      · simp only [hd]
        by_cases hcs : (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body) &&
            decide (m.inner.length + 2048 < 2 ^ 32)) = true
        · simp only [hcs, ↓reduceIte, ctx.hinst_ad, bhShallowUpdateInstMeta, hd, ctx.h_acc.trans hacc, Bool.not_true,
            Bool.false_eq_true, ctx.hInstRel.hdr_eq.2]
          have hcs12 := (Bool.and_eq_true _ _).mp hcs
          have hcs1 := (Bool.and_eq_true _ _).mp hcs12.1
          have hcap := of_decide_eq_true hcs1.1
          have hshort := hcs1.2
          have hlen := of_decide_eq_true hcs12.2
          have hw : bhWireInnerBytes (t :: body) = some m.inner := by simp [bhWireInnerBytes, hd]
          by_cases hh : bhHdrOfPreKeyMsg m = ctx.d.hdr
          · have hhb := beq_iff_eq.mpr hh
            have hhb' : (bhHdrOfPreKeyMsg m == ctx.bi.hdr) = true := hhdr ▸ hhb
            have hp : bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr (t :: body) = some m.inner := by
              unfold bhPartneredInnerBytes
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hhb']
            have hspecP := fun rc => (ctx.hbinB hacc).symm ▸ cliPqRecv_prekey_matched_spec hSpec ctx.bi
              (cliPqSigsOf st_cli ctx.bi) ctx.d.idA ctx.d.idB ctx.d.spkCoins (bhInstExtrasB ctx.inst) (ctx.gs_m.st .B)
              (qs_rem i) (t :: body) m rc (ctx.h_actB hacc) hq_pos ctx.h_pB (ctx.h_epB1 hacc) (by
                rw [ctx.hInstRel.extrasB_eq, ← hhdr]
                rfl) ctx.hidA_bi ctx.hremB hd hhb' hlen hcap
            simp only [hp, bhPartneredInTransitA, Option.isNone_some, Bool.false_or]
            by_cases hin : m.inner = []
            · simp only [hin, List.isEmpty_nil, hhb, Bool.and_true, ↓reduceIte]
              rw [he2e_none _ (bhDecodePreKeyMsgE_wireWhisper _)]
              exact bob_ij_post_dual_rej run X W qep decT encT ctx hacc (t :: body) [] (t :: body) (hin ▸ hw)
                (Or.inl rfl)
                (by simpa [cfgCli, bhConfigSpkS, bhInjOK, hd, hshort, hin, ratchetKeyAdmissible] using hcap)
                (by simp only [cfgMod, configRefuseEarlyBobCorr, configR1OnCurve,
                  ratchetKeyOnCurve_wireWhisper_cons])
                fun rc => by
                  rw [(hspecP rc).1]
                  simp [sessionSchemeFixedSpk, hin, params_receive_nil]
            · simp only [List.isEmpty_eq_false_iff.mpr hin, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              unfold bobE2EStepRecv bhE2EStepLocalSm
              simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hd, hacc_m, bhIsBobRecvSMQuery, hhb,
                hshort, decide_eq_true hlen, Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.and_true,
                ↓reduceIte, bhIsBobAcceptSMResp, bhPackSmResp, bind_assoc, pure_bind]
              exact bob_ij_post_nonempty run X W qep decT encT ctx hacc (t :: body) m.inner hw hin
                (by simp only [cfgCli, cfgMod, bhConfigSpkS, bhInjOK, hd, decide_eq_true hcap, hshort,
                  decide_eq_true hlen, Bool.true_and, configRefuseEarlyBobCorr, configR1OnCurve])
                hspecP
          · have hhb : (bhHdrOfPreKeyMsg m == ctx.d.hdr) = false := by simpa using hh
            simp only [show bhPartneredInnerBytes true ctx.bi.meA.regId ctx.bi.hdr (t :: body) = none by
                simp [bhPartneredInnerBytes, hd, hhdr ▸ hhb],
              Option.isNone_none, Bool.true_or, hhb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            unfold bobE2EStepRecv bhE2EStepLocalSm
            simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hd, hacc_m, bhIsBobRecvSMQuery, hhb,
              Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.and_true, ↓reduceIte, pure_bind]
            exact cliAdapterStepCoupled_ret _ _ _ _ _ ctx.hR
        · simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ↓reduceIte]
          exact hcap_fail (t :: body) (Bool.eq_false_iff.mpr fun h => by
            unfold cfgCli bhConfigSpkS bhInjOK at h
            dsimp only at h
            rw [hd] at h
            have h12 := (Bool.and_eq_true _ _).mp h
            exact hcs (Bool.and_eq_true_iff.mpr ⟨h12.1, ((Bool.and_eq_true _ _).mp h12.2).1⟩))

private theorem cliDrvSM_bob_ij_active
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (hSpec : CliSpecPqxdh run X W) (ctx : BobActiveCtx hRel i) (hq_pos : 0 < qs_rem i) (c : Bytes) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
        (.inr ⟨i, .inl (.inr (.B, c))⟩)).run σ_ad).run σ_e2e) := by
  cases hacc : ctx.im.bobAccepted with
  | false =>
    have hacc_m : ctx.im_e2e.bobAccepted = false := ctx.hacc_m.trans hacc
    have hikcli : bhInstIkACorrupted ds_cli ctx.bi = false := by simpa [hacc] using ctx.hNC
    have hik : bhE2EInstIkACorr σ_e2e ctx.d = false := by simpa [hacc_m] using ctx.hNC_e2e
    rw [cliComposedAdapterImplWith_bob_of_stepLocalSm_none (modelPrims X W) ki W.C W.Q.K qep decT encT
        i true c σ_ad σ_e2e σ_e2e
        (fun sq hsq => by
          obtain ⟨c', rfl⟩ := hsq
          unfold bhE2EStepLocalSm
          simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hacc_m, hik, bhIsBobRecvSMQuery,
            Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte])
        (Or.inl rfl)]
    by_cases hmal : bhMalformedPreKeyForBob false ctx.bi.hdr c = true
    · set d0 := cliPqxdhDirBobBeforeAccept ctx.bi (cliPqSigsOf st_cli ctx.bi)
      have hst0 := (ctx.h_stB0 (by simpa using hacc)).trans ctx.hInstRel.stB0_empty
      refine cliAdapterStepCoupled_of_deq (cliAdapterStepCoupled_ret _ _ _ _ _ ctx.hR)
        (cli_ijB_malformed_deq run X W qep decT encT ext hSpec ctx d0 c
          (wfPq_cliPqDirB0 W ctx.bi (cliPqSigsOf st_cli ctx.bi)) (by simp [hst0]) (by simp [hst0, hacc])
          (hacc ▸ hmal) (fun _ => rfl) (fun h => by simp [hacc] at h) fun body rc hc_eq => by
            have h1 := cliPqInputs_recv_eq_cliPqRecvInputsFromFiles W d0 d0 [] c rc rfl
              (cliPqDirRawSpec_nil_eq_encodeDir W d0)
            simpa [hst0, cliPqDirOf, cliPqRecvInputsFromFiles, cliPqRawInputs, pqRecvInputs, pqInputs, d0,
              cliPqxdhDirBobBeforeAccept, hc_eq] using h1)
        (DEq.refl _)
    · have hmal_f : bhMalformedPreKeyForBob false ctx.bi.hdr c = false := Bool.eq_false_iff.mpr hmal
      rw [show (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli) =
            pure ((none, ds_cli), st_cli) by
          unfold cliDrvSM cliStepLocalSM
          simp only [StateT.run_bind, StateT.run_get, pure_bind, ctx.hClean, ctx.hbi_opt, ctx.him_opt,
            ctx.hgs_cli, hacc, hikcli, hmal_f, bhIsBobRecvSMQuery, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, Bool.and_false, Bool.and_true, ↓reduceIte, StateT.run_pure]]
      exact cliAdapterStepCoupled_ret _ _ _ _ _ ctx.hR
  | true =>
    by_cases hmal : bhMalformedPreKeyForBob true ctx.bi.hdr c = true
    · have hdec_mal := bhMalformedPreKeyForBob_imp_decode_none hmal
      obtain ⟨body, rfl⟩ : ∃ body, c = wirePrekey :: body := by
        unfold bhMalformedPreKeyForBob at hmal
        rw [hdec_mal] at hmal
        rcases c with _ | ⟨t, body⟩
        · cases hmal
        · simp only [Bool.and_eq_true, beq_iff_eq] at hmal
          exact ⟨body, hmal.1 ▸ rfl⟩
      rw [cliComposedAdapterImplWith_ij_B_run]
      simp only [show (wirePrekey == wireWhisper) = false by decide, Bool.false_eq_true, ↓reduceIte, hdec_mal]
      set d1 := cliPqxdhDirBobAfterAccept ctx.bi (cliPqSigsOf st_cli ctx.bi)
      set st : PqParty := { d1 with session := some (bhInstExtrasB ctx.inst, ctx.gs_m.st .B) }
      have hst1 := ctx.hbinB hacc
      have hsB_empty := encodeRecordX_isEmpty_eq_false (fun _ => bhInstExtrasB ctx.inst) (ctx.gs_m.st .B)
      refine cliAdapterStepCoupled_of_deq (ctx.dummy qep decT encT _ (Or.inr ⟨_, rfl⟩))
        (cli_ijB_malformed_deq run X W qep decT encT ext hSpec ctx st (wirePrekey :: body) (ctx.h_actB hacc).1
          (by simp [hst1, binStateOfUnderExtras, ctx.h_pB]) (by simp [hst1, binStateOfUnderExtras, hsB_empty, hacc])
          (hacc ▸ hmal) (fun h => by simp [hacc] at h)
          (fun _ x0 g0 hsess => by
            rcases Option.some.inj hsess with ⟨rfl, rfl⟩
            obtain ⟨⟨g₀, hR₀, _, hsess₀⟩, _, _⟩ := (ctx.h_actB hacc).1.1 _ _ rfl
            refine ⟨?_, hsess₀ ▸ (reachPq_invCli hR₀).sessionVersion_eq⟩
            rw [ctx.hInstRel.extrasB_eq, ← ctx.hInstRel.hdr_eq.1]
            rfl)
          fun body' rc hc_eq => by
            have hd1p := (cliPqDirB1_props ctx.bi (cliPqSigsOf st_cli ctx.bi)).1
            have h1 := cliPqInputs_recv_eq_cliPqRecvInputsFromFiles W d1 st _ (wirePrekey :: body) rc rfl
              (cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d1 (bhInstExtrasB ctx.inst) (ctx.gs_m.st .B))
            rw [hd1p] at h1
            simp only [hst1, cliPqDirOf, binStateOfUnderExtras, ctx.h_pB, hsB_empty, Bool.false_eq_true, ↓reduceIte]
            rw [h1]
            simp [cliPqRecvInputsFromFiles, cliPqRawInputs, pqRecvInputs, pqInputs, st, hc_eq]
            rw [hd1p]
            rfl)
        (DEq.refl _)
    · exact bob_ij_active_post run X W ki qep decT encT ext hSpec ctx hacc hq_pos c (Bool.eq_false_iff.mpr hmal)

end BobInject

/-- Bob's inject (`ij_B`) SM step coupling. -/
theorem cliDrvSM_bob_ij_coupled {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hSpec : CliSpecPqxdh run X W)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
    {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliE2ERemoteIdInv σ_e2e)
    (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (fun k => if k = i then qs_rem k - 1 else qs_rem k)
      (((cliDrvSM S ℓ run W qep decT encT ext
          ⟨i, .inl (.inr (.B, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT
          (.inr ⟨i, .inl (.inr (.B, c))⟩)).run σ_ad).run σ_e2e) := by
  exact cliDrvSM_bob_coupled_dispatch run X W ki qep decT encT ext hRel hRem i true c hq_pos fun ctx hq =>
    cliDrvSM_bob_ij_active run X W ki qep decT encT ext hSpec ctx hq c

end CryptoVerification.E2E
