/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.CliPqAdapterRemoteIdInv -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Simulation
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core
import Computational.Proofs.LibsignalCli.CliPqBadKemBound
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import Computational.Proofs.SpqrV1Sync.SendTotalExtras
import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure
import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec

/-!
# SM adapter step coupling: corrupt, send, challenge, and Alice deliver/inject

Proves step-level coupling between `cliDrvSM` and `cliComposedAdapterImplWith` for early exits,
corruption, transmit, challenge, and Alice deliver/inject queries.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.E2E

open CryptoGames (
  CBC.blockToBytesLE HMAC.keyToBytes32 Party SM.ConfigR SM.GameState SM.GameState.accept
  SM.GameState.afterCorr SM.GameState.corrAllowed SM.GameState.delete SM.GameState.epMgmt
  SM.GameState.inTransit SM.GameState.leak SM.GameState.record SM.GameState.safeCh
  SM.GameState.safeInj SM.GameState.trivial SM.Pos SM.Record SM.RecvResult SM.challImpl SM.challR
  SM.configR1 SM.corrR SM.healedBy SM.inWindow SM.noAliceCorrWhileAliceBelowEpoch10
  SM.noBobSendInEpoch0 SM.oracleImplR SM.partyEnc SM.samIfNec SM.spec SM.transmitImpl SM.transmitR
  SMSchemeR
)
open CryptoGames.CBC (Plain)
open CryptoGames.Lazy (DEq)
open CryptoGames.LibsignalSM.Proofs.Refinement (deliverRPure stepR_deliver_eq)
open CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey Mut OutgoingTripleRatchet Params PublicKey SessionState
  SignalMessage SignalProtocolError aesCbcEncrypt liftE maxReceiverChains serializeContent
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.Ratchet (padOrTruncatePlain)
open CryptoGames.Ratchet.LibsignalInst (configR1OnCurve ratchetKeyAdmissible)
open CryptoVerification.E2E.BhAdapterIjHelpersV1 (
  injectPost injectR_run paramsV1_receive_whisper_props params_receive_nil
  params_receive_wirePrekey_cons params_receive_wireWhisper_cons
  ratchetKeyOnCurve_wirePrekey_cons ratchetKeyOnCurve_wireWhisper_cons
)
open CryptoVerification.LibsignalCli.Entry (
  pqLength_le_286196_of_wfPq reachPq_invCli reachPq_validState_cli wfPq_step_r3
)
open CryptoVerification.LibsignalProtoCodec (encode encodeBytesField protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalTripleRatchetRepr (addrBytes)
open CryptoVerification.SignalSession (
  CliRun CliSpecPqxdh Inputs PqParty PqStep PqxdhPartyInSpecDomain aligned_send_gen cliPqAfterSpec
  cliPqAfterSpec_pqObserve_eq cliPqDirRawSpec_encodeRecordX_eq_encodeDir coinBytesVec64
  coinBytesVec64_toList encodeDir encodeRecordX_isEmpty_eq_false lastResortUses maxPlaintextBytes
  paramsPqBIds paramsPqBIds_receive_eq paramsPqBIds_send_eq paramsPqIds paramsPqIds_idOfE
  partyAddress pqInputs pqRecvInputs pqRecvWhisperModel pqSendInputs pqSendModel
  pqxdhExpectedOutcome pqxdhSessionDecryptModel recv_aligned_and_epochs_gen stdinCapBytes
)
open CryptoVerification.SpqrV1Sync.SendTotal (spqrV1Send_msg_len_le)
open LibsignalBinary.UntrustedSpecs.SignalSession (
  tryDecryptFromRecord_sessionVersion_remoteIdentity
)

/-! ## Cleanliness and remote-identity invariants -/

/-- Per-instance cleanliness agrees across the CLI↔E2E coupling (`DEV-C17`). -/
theorem bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ) :
    bhDrvInstClean ds_cli i = bhE2EDrvInstClean σ_e2e i := by
  unfold bhDrvInstClean bhE2EDrvInstClean
  by_cases hi_cli : i < ds_cli.bhInsts.length
  · have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
    have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
    obtain ⟨_, _, hI⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
    rw [List.getElem?_eq_getElem hi_cli, List.getElem?_eq_getElem hi_e2e,
      List.getElem?_eq_getElem hi_mb, List.getElem?_eq_getElem hi_me]
    dsimp only
    rw [← hI.im_eq, hI.respMeta_eq.1, hI.respMeta_eq.2, hI.sid_eq.1, hRel.revealedSpks_eq]
  · have hi_e2e : ¬ i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi_cli), List.getElem?_eq_none (Nat.le_of_not_lt hi_e2e)]

theorem bhDrvInstClean_imp_ikACorrAtAccept_false {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds_cli : ModelDriverState S ℓ} {i : ℕ} (hclean : bhDrvInstClean ds_cli i = true)
    (hi_cli : i < ds_cli.bhInsts.length) (hi : i < ds_cli.instMeta.length) :
    ds_cli.instMeta[i].ikACorrAtAccept = false := by
  unfold bhDrvInstClean at hclean
  rw [List.getElem?_eq_getElem hi_cli, List.getElem?_eq_getElem hi] at hclean
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclean
  exact hclean.1.2

theorem cliPartyActiveInv_mono {W : PEParams} {d0 : PqParty} {x : RecordExtras}
    {g : GhostState Bytes} {q_rem q_rem' : ℕ}
    (h : CliPartyActiveInv W d0 x g q_rem) (_hle : q_rem' ≤ q_rem) :
    CliPartyActiveInv W d0 x g q_rem' := h

theorem cliAdapterInstRel_mono_q_rem {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem q_rem' : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (h : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (hle : q_rem' ≤ q_rem) :
    CliAdapterInstRel X W q_rem' st_cli ds_cli bi d im im_e2e inst ack := by
  have _ := hle
  refine { h with gs_rel := ?_ }
  have hgs := h.gs_rel
  rcases hbi : bi.gs with _ | _
  · simp [hbi] at hgs
  rcases hd : d.gs with _ | _
  · simp [hbi, hd] at hgs
  simp only [hbi, hd] at hgs ⊢
  refine ⟨hgs.1, ?_⟩
  split_ifs at hgs ⊢
  all_goals exact hgs.2

theorem cliAdapterDrvRel_mono_qs_rem {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem qs_rem' : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hle : ∀ k, qs_rem' k ≤ qs_rem k) :
    CliAdapterDrvRel S ℓ X W b qStart qs_rem' st_cli ds_cli σ_ad σ_e2e :=
  { hRel with insts_rel := fun i h1 h2 h3 h4 =>
    let ⟨inst, had, hI⟩ := hRel.insts_rel i h1 h2 h3 h4
    ⟨inst, had, cliAdapterInstRel_mono_q_rem hI (hle i)⟩ }

theorem cliAdapterDrvRel_decrement_i {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ) :
    CliAdapterDrvRel S ℓ X W b qStart (Function.update qs_rem i (qs_rem i - 1)) st_cli ds_cli σ_ad σ_e2e :=
  cliAdapterDrvRel_mono_qs_rem hRel fun k => by
    by_cases hk : k = i
    · simp [Function.update, hk]
    · simp [Function.update, hk]

theorem cliAdapterKeyIndInv_with_insts {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {W : PEParams} {st : SignalPqxdh.KeyIndState S} {ds : ModelDriverState S ℓ}
    (hInv : CliAdapterKeyIndInv S P W st ds)
    (bhInsts' : List (ModelDriverInstance S ℓ)) (instMeta' : List (ModelDriverInstanceMeta S))
    (hMeta : ∀ im ∈ ds.instMeta, ∃ im₁ ∈ instMeta',
      im₁.respPrin = im.respPrin ∧ im₁.respSpkIdx = im.respSpkIdx ∧ im₁.instOpkId? = im.instOpkId?) :
    CliAdapterKeyIndInv S P W st { ds with bhInsts := bhInsts', instMeta := instMeta' } :=
  { hInv with
    opk_consumed_tracked := fun idx oe hmem hcons =>
      (hInv.opk_consumed_tracked idx oe hmem hcons).elim Or.inl fun ⟨im, him, u, j, opkId, h1, h2, h3, hidx⟩ =>
        let ⟨im₁, him₁, r1, r2, r3⟩ := hMeta im him
        Or.inr ⟨im₁, him₁, u, j, opkId, r1.trans h1, r2.trans h2, r3.trans h3, hidx⟩ }

theorem cliAdapterInstRel_with_insts {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (h : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (bhInsts' : List (ModelDriverInstance S ℓ)) (instMeta' : List (ModelDriverInstanceMeta S)) :
    CliAdapterInstRel X W q_rem st_cli
      { ds_cli with bhInsts := bhInsts', instMeta := instMeta' } bi d im im_e2e inst ack :=
  { h with }

theorem cliAdapterDrvRel_update_inst_ad {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad σ_ad' : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    {i : ℕ} (hi_cli : i < ds_cli.bhInsts.length)
    (bi' : ModelDriverInstance S ℓ) (d' : BHModelInst S ℓ) (im' im_e2e' : ModelDriverInstanceMeta S)
    (inst' : BHAdapterInstMeta S) (ack' : Bool)
    (had_base : σ_ad'.2.2 = σ_ad.2.2) (had1_eq : σ_ad'.1 i = some inst') (had2_eq : σ_ad'.2.1 i = ack')
    (had1_ne : ∀ k, k ≠ i → σ_ad'.1 k = σ_ad.1 k) (had2_ne : ∀ k, k ≠ i → σ_ad'.2.1 k = σ_ad.2.1 k)
    (hInst' : CliAdapterInstRel X W (qs_rem i - 1) st_cli ds_cli bi' d' im' im_e2e' inst' ack')
    (hImSame : im'.respPrin = (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).respPrin ∧
      im'.respSpkIdx = (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).respSpkIdx ∧
      im'.instOpkId? =
        (ds_cli.instMeta[i]'(hRel.meta_cli_len_eq.symm ▸ hi_cli)).instOpkId? := by exact ⟨rfl, rfl, rfl⟩) :
    CliAdapterDrvRel S ℓ X W b qStart (Function.update qs_rem i (qs_rem i - 1)) st_cli
      { ds_cli with bhInsts := ds_cli.bhInsts.set i bi', instMeta := ds_cli.instMeta.set i im' } σ_ad'
      { σ_e2e with insts := σ_e2e.insts.set i d', instMeta := σ_e2e.instMeta.set i im_e2e' } := by
  have hMetaSet : ∀ im ∈ ds_cli.instMeta, ∃ im₁ ∈ ds_cli.instMeta.set i im',
      im₁.respPrin = im.respPrin ∧ im₁.respSpkIdx = im.respSpkIdx ∧ im₁.instOpkId? = im.instOpkId? := fun im him => by
    rcases List.mem_iff_getElem.mp him with ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst hki
      exact ⟨im', List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩, hImSame⟩
    · exact ⟨ds_cli.instMeta[k],
        List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp [List.getElem_set_ne (Ne.symm hki)]⟩, rfl, rfl, rfl⟩
  refine ⟨hRel.b_eq, hRel.st_rel, cliAdapterKeyIndInv_with_insts hRel.ki_inv _ _ hMetaSet,
    hRel.base_e2e_eq, had_base.trans hRel.base_ad_eq, hRel.corrPrins_eq, hRel.revealedSpks_eq, hRel.consumedOpks_eq,
    hRel.opk_consumed_agree.imp fun _ _ h hne =>
      let ⟨im, him, u, j, opkId, h1, h2, h3, hidx⟩ := h hne
      let ⟨im₁, him₁, r1, r2, r3⟩ := hMetaSet im him
      ⟨im₁, him₁, u, j, opkId, r1.trans h1, r2.trans h2, r3.trans h3, hidx⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hRel.insts_len_le]
  · simp [hRel.insts_len_eq]
  · simp [hRel.meta_cli_len_eq]
  · simp [hRel.meta_e2e_len_eq]
  · intro k hk
    simp only [List.length_set] at hk
    have hne : k ≠ i := by
      have : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
      omega
    rw [had1_ne k hne, had2_ne k hne]
    exact hRel.ad_none_of_ge k hk
  · intro k h_cli h_e2e h_mb h_me
    simp only [List.length_set] at h_cli h_e2e h_mb h_me
    by_cases hki : k = i
    · subst hki
      refine ⟨inst', had1_eq, ?_⟩
      simp only [Function.update_self, had2_eq, List.getElem_set_self]
      exact cliAdapterInstRel_with_insts hInst' _ _
    · obtain ⟨inst_k, had_k, hInst_k⟩ := hRel.insts_rel k h_cli h_e2e h_mb h_me
      refine ⟨inst_k, (had1_ne k hki).trans had_k, ?_⟩
      simp only [Function.update_of_ne hki, had2_ne k hki, List.getElem_set_ne (Ne.symm hki)]
      exact cliAdapterInstRel_with_insts hInst_k _ _

/-- Per-instance remote-identity agreement with CLI directory peer keys. -/
@[expose] def CliAdapterInstRemoteIdInv {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (d : BHModelInst S ℓ) (im : ModelDriverInstanceMeta S) : Prop :=
  ∀ gs_m, d.gs = some gs_m → !im.ikACorrAtAccept →
    (gs_m.st .A).session.remoteIdentity = some d.idB ∧
    (im.bobAccepted → (gs_m.st .B).session.remoteIdentity = some d.idA)

/-- Driver-wide remote-identity invariant across all active `BHModelInst` instances. -/
@[expose] def CliAdapterDrvRemoteIdInv (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (ds_cli : ModelDriverState S ℓ) (σ_e2e : BHE2EDrvState S ℓ) : Prop :=
  ∀ i (hi_e2e : i < σ_e2e.insts.length) (hi_mb : i < ds_cli.instMeta.length),
    CliAdapterInstRemoteIdInv σ_e2e.insts[i] ds_cli.instMeta[i]

theorem cliAdapterDrvRemoteIdInv_of_cliE2ERemoteIdInv {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds_cli : ModelDriverState S ℓ} {σ_e2e : BHE2EDrvState S ℓ} (hE2E : CliE2ERemoteIdInv σ_e2e) :
    CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e :=
  fun i hi_e2e _ gs_m hgs _ =>
    let h := hE2E σ_e2e.insts[i] (List.getElem_mem hi_e2e) gs_m hgs
    ⟨h.1, fun _ => h.2⟩

theorem cliAdapterDrvRemoteIdInv_update_inst {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {ds_cli : ModelDriverState S ℓ} {σ_e2e : BHE2EDrvState S ℓ}
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (bi' : ModelDriverInstance S ℓ) (d' : BHModelInst S ℓ) (im' im_e2e' : ModelDriverInstanceMeta S)
    (hInstRem' : CliAdapterInstRemoteIdInv d' im') :
    CliAdapterDrvRemoteIdInv S ℓ
      { ds_cli with bhInsts := ds_cli.bhInsts.set i bi', instMeta := ds_cli.instMeta.set i im' }
      { σ_e2e with insts := σ_e2e.insts.set i d', instMeta := σ_e2e.instMeta.set i im_e2e' } := by
  intro j hj_e2e hj_mb
  simp only [List.length_set] at hj_e2e hj_mb
  by_cases hji : j = i
  · subst hji
    simpa only [List.getElem_set_self] using hInstRem'
  · simpa only [List.getElem_set_ne (Ne.symm hji)] using hRem j hj_e2e hj_mb

/-- Step-level exact coupling preserving `CliAdapterDrvRel` and `CliAdapterDrvRemoteIdInv`. -/
def cliAdapterStepCoupledRem {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (b : Bool) (qStart' : ℕ) (qs_rem' : ℕ → ℕ)
    (c_cli : ProbComp ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S))
    (c_ad : ProbComp ((α × CliAdapterState S) × BHE2EDrvState S ℓ)) : Prop :=
  ∃ μ : ProbComp (((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S) ×
                  ((α × CliAdapterState S) × BHE2EDrvState S ℓ)),
    CryptoGames.Lazy.DEq (Prod.fst <$> μ) c_cli ∧
    CryptoGames.Lazy.DEq (Prod.snd <$> μ) c_ad ∧
    ∀ x y, (x, y) ∈ support μ →
      x.1.1 = y.1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' x.2 x.1.2 y.1.2 y.2 ∧
      CliAdapterDrvRemoteIdInv S ℓ x.1.2 y.2

theorem cliAdapterStepCoupledRem.toStepCoupled {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    {c_cli : ProbComp ((α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S)}
    {c_ad : ProbComp ((α × CliAdapterState S) × BHE2EDrvState S ℓ)}
    (h : cliAdapterStepCoupledRem X W b qStart' qs_rem' c_cli c_ad) :
    cliAdapterStepCoupled X W b qStart' qs_rem' c_cli c_ad :=
  let ⟨μ, h1, h2, hsupp⟩ := h
  ⟨μ, h1, h2, fun x y hxy => ⟨(hsupp x y hxy).1, (hsupp x y hxy).2.1⟩⟩

theorem cliAdapterStepCoupledRem_ret {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (r : α) (st_cli' : SignalPqxdh.KeyIndState S) (ds_cli' : ModelDriverState S ℓ)
    (σ_ad' : CliAdapterState S) (σ_e2e' : BHE2EDrvState S ℓ)
    (hRel' : CliAdapterDrvRel S ℓ X W b qStart' qs_rem' st_cli' ds_cli' σ_ad' σ_e2e')
    (hRem' : CliAdapterDrvRemoteIdInv S ℓ ds_cli' σ_e2e') :
    cliAdapterStepCoupledRem X W b qStart' qs_rem' (pure ((r, ds_cli'), st_cli')) (pure ((r, σ_ad'), σ_e2e')) := by
  refine ⟨pure (((r, ds_cli'), st_cli'), ((r, σ_ad'), σ_e2e')), ?_, ?_, fun _ _ hmem => ?_⟩
  · rw [map_pure]
  · rw [map_pure]
  · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, hRel', hRem'⟩

theorem cliAdapterStepCoupledRem_bind_pure {S : SignalPqxdh.Setup} {ℓ : ℕ} {α β : Type}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart' : ℕ} {qs_rem' : ℕ → ℕ}
    (m : ProbComp β)
    (f_cli : β → (α × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S)
    (f_ad : β → (α × CliAdapterState S) × BHE2EDrvState S ℓ)
    (h : ∀ x ∈ support m, (f_cli x).1.1 = (f_ad x).1.1 ∧
      CliAdapterDrvRel S ℓ X W b qStart' qs_rem' (f_cli x).2 (f_cli x).1.2 (f_ad x).1.2 (f_ad x).2 ∧
      CliAdapterDrvRemoteIdInv S ℓ (f_cli x).1.2 (f_ad x).2) :
    cliAdapterStepCoupledRem X W b qStart' qs_rem' (m >>= fun x => pure (f_cli x)) (m >>= fun x => pure (f_ad x)) := by
  refine ⟨(fun x => (f_cli x, f_ad x)) <$> m, ?_, ?_, fun _ _ huv => ?_⟩
  · rw [Functor.map_map, map_eq_bind_pure_comp]
    rfl
  · rw [Functor.map_map, map_eq_bind_pure_comp]
    rfl
  · simp only [support_map, Set.mem_image, Prod.mk.injEq] at huv
    rcases huv with ⟨x, hx, rfl, rfl⟩
    exact h x hx

/-- Setting a list element at index `i` to its existing value `xs[i]` leaves `xs` unchanged. -/
theorem list_set_getElem_self_cli {α : Type} (xs : List α) (i : ℕ) (hi : i < xs.length) : xs.set i xs[i] = xs :=
  List.ext_getElem (by simp) fun j _ _ => by
    by_cases h : j = i
    · simp [h]
    · simp

/-- Writing back an instance's unchanged `gs` and metadata leaves `ModelDriverState` unchanged. -/
private theorem bhDrvState_set_same_gs {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds : ModelDriverState S ℓ) (i : ℕ)
    (hi : i < ds.bhInsts.length) (hi_m : i < ds.instMeta.length) (gs : SM.GameState BinState (Plain ℓ) Bytes)
    (hgs : ds.bhInsts[i].gs = some gs) :
    { ds with
      bhInsts := ds.bhInsts.set i { ds.bhInsts[i] with gs := some gs }
      instMeta := ds.instMeta.set i ds.instMeta[i] } = ds := by
  have hbi : { ds.bhInsts[i] with gs := some gs } = ds.bhInsts[i] := by
    generalize ds.bhInsts[i] = bi at hgs ⊢
    cases bi
    dsimp only at hgs ⊢
    rw [hgs]
  rw [hbi, list_set_getElem_self_cli ds.bhInsts i hi, list_set_getElem_self_cli ds.instMeta i hi_m]

/-- Writing back an instance's unchanged `gs` and metadata leaves `BHE2EDrvState` unchanged. -/
private theorem bhE2EDrvState_set_same_gs {S : SignalPqxdh.Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) (i : ℕ)
    (hi : i < σ.insts.length) (hi_m : i < σ.instMeta.length) (gs : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hgs : σ.insts[i].gs = some gs) :
    { σ with
      insts := σ.insts.set i { σ.insts[i] with gs := some gs }
      instMeta := σ.instMeta.set i σ.instMeta[i] } = σ := by
  have hd : { σ.insts[i] with gs := some gs } = σ.insts[i] := by
    generalize σ.insts[i] = d at hgs ⊢
    cases d
    dsimp only at hgs ⊢
    rw [hgs]
  rw [hd, list_set_getElem_self_cli σ.insts i hi, list_set_getElem_self_cli σ.instMeta i hi_m]

theorem cliAdapterTrans_any_pos {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (f : SM.Pos → Bool) :
    trans_cli.any (fun r => f r.pos) = trans_m.any (fun r => f r.pos) := by
  induction h with
  | nil => rfl
  | cons hrel _ ih => simp only [List.any_cons, hrel.1, ih]

theorem cliAdapterTrans_filter_map_pos {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (f : SM.Pos → Bool) :
    (trans_cli.filter (fun r => f r.pos)).map (fun r => r.pos) =
      (trans_m.filter (fun r => f r.pos)).map (fun r => r.pos) := by
  induction h with
  | nil => rfl
  | cons hrel _ ih =>
    simp only [List.filter_cons, hrel.1]
    cases f _
    all_goals simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, hrel.1, ih]

/-- Filtering coupled transcripts by `pos` preserves `List.Forall₂ (CliAdapterTransEntryRel ...)`. -/
theorem cliAdapterTrans_filter_pos {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (pos : SM.Pos) :
    List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr)
      (trans_cli.filter (·.pos != pos)) (trans_m.filter (·.pos != pos)) := by
  induction h with
  | nil => exact .nil
  | @cons _ r_m _ _ hrel _ ih =>
    simp only [List.filter_cons, hrel.1]
    cases r_m.pos != pos
    · exact ih
    · exact .cons hrel ih

/-- Every non-empty ciphertext in the model transcript satisfies the CLI wire length cap. -/
theorem cliAdapterTrans_m_ct_len {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m)
    (r : SM.Record (Plain ℓ) Bytes) (hr : r ∈ trans_m) (hne : r.ct ≠ []) :
    r.ct.length ≤ 1_000_300 ∧ r.ct.length + 2048 < 2 ^ 32 := by
  induction h with
  | nil => simp at hr
  | @cons _ _ _ _ hrel _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hrel.2.2.elim (fun ⟨_, h2⟩ => absurd h2 hne) (fun ⟨_, _, _, hlen, _, _⟩ => hlen)
    · exact ih hr'

/-- No entry in the model transcript begins with the `wireWhisper` tag byte. -/
theorem cliAdapterTrans_find?_m_ww_none {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S} {hdr : SignalPqxdh.HandshakeHdr}
    {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (p : Party) (rest : Bytes) :
    trans_m.find? (fun r => r.pos.sender == p && decide (r.ct = wireWhisper :: rest)) = none := by
  induction h with
  | nil => rfl
  | @cons _ r_m _ _ hrel _ ih =>
    have hp : (r_m.pos.sender == p && decide (r_m.ct = wireWhisper :: rest)) = false :=
      hrel.2.2.elim (fun ⟨_, h2⟩ => by simp [h2]) (fun ⟨_, _, hww, _⟩ => by simp [hww rest])
    simp only [List.find?_cons, hp]
    exact ih

/-- A wire message whose leading tag byte is not `wirePrekey` fails pre-key decoding. -/
private theorem bhDecodePreKeyMsgE_head_ne (t : BitVec 8) (xs : Bytes) (ht : t ≠ wirePrekey) :
    bhDecodePreKeyMsgE (t :: xs) = none := by
  unfold bhDecodePreKeyMsgE bhDecodePreKeyMsgERaw
  cases xs
  all_goals simp [ht]

/-- Setting `win := true` simultaneously on both SM game states preserves `CliAdapterInstRel`. -/
theorem cliAdapterInstRel_set_win {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {X : UnreachedPqxdhPrimitives} {W : PEParams} {q_rem : ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    {gs_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hgs_cli : bi.gs = some gs_cli) (hgs_m : d.gs = some gs_m) :
    CliAdapterInstRel X W q_rem st_cli ds_cli { bi with gs := some { gs_cli with win := true } }
      { d with gs := some { gs_m with win := true } } im im_e2e inst ack :=
  { hInstRel with
    handshake_rel := by
      obtain ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, h4⟩ := hInstRel.handshake_rel
      refine ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, fun _ _ h5 h6 h7 h8 => ?_⟩
      cases h5
      cases h6
      exact h4 gs_cli gs_m hgs_cli hgs_m h7 h8
    gs_rel := by
      have hgs := hInstRel.gs_rel
      rw [hgs_cli, hgs_m] at hgs
      rcases hgs with ⟨hb, hrest⟩
      refine ⟨hb, ?_⟩
      split_ifs at hrest ⊢
      · rfl
      · exact ⟨hrest.1, rfl, hrest.2.2⟩ }

/-- CLI SM scheme for instance `bi` under key-indistinguishability state `st`. -/
abbrev smCliSch {S : SignalPqxdh.Setup} {ℓ : ℕ} (run : CliRun) (W : PEParams)
    (st : SignalPqxdh.KeyIndState S) (bi : ModelDriverInstance S ℓ) :=
  cliPqScheme run W ℓ bi (cliPqSigsOf st bi) bi.stA0 bi.stB0

/-- Model SM scheme for instance `d`. -/
abbrev smModSch {S : SignalPqxdh.Setup} {ℓ : ℕ} (C : Crypto) (K : MlKem)
    (d : BHModelInst S ℓ) :=
  sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins

/-- CLI SM configuration for `CliPqAdapterSmSendCorrA` and `CliPqAdapterSmBobSim`. -/
abbrev cfgCli (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :=
  bhConfigSpkS (Msg := Plain ℓ) decT encT

/-- Model SM configuration for `CliPqAdapterSmSendCorrA` and `CliPqAdapterSmBobSim`. -/
abbrev cfgMod (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :=
  configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT

section ActiveCtx
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {X : UnreachedPqxdhPrimitives} {W : PEParams}
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

/-- Bundled clean active-instance state extracted from `CliAdapterDrvRel` at index `i`,
shared across `CliPqAdapterSmSendCorrA` and `CliPqAdapterSmBobSim`. -/
structure CliActiveSmCtx
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ) where
  /-- Instance `i` is clean in the CLI driver state. -/
  hClean : bhDrvInstClean ds_cli i = true
  /-- Index `i` is in bounds for `ds_cli.bhInsts`. -/
  hi_cli : i < ds_cli.bhInsts.length
  /-- Index `i` is in bounds for `σ_e2e.insts`. -/
  hi_e2e : i < σ_e2e.insts.length
  /-- Index `i` is in bounds for `ds_cli.instMeta`. -/
  hi_mb : i < ds_cli.instMeta.length
  /-- Index `i` is in bounds for `σ_e2e.instMeta`. -/
  hi_me : i < σ_e2e.instMeta.length
  /-- CLI driver instance at index `i`. -/
  bi : ModelDriverInstance S ℓ
  /-- E2E model instance at index `i`. -/
  d : BHModelInst S ℓ
  /-- CLI instance metadata at index `i`. -/
  im : ModelDriverInstanceMeta S
  /-- E2E instance metadata at index `i`. -/
  im_e2e : ModelDriverInstanceMeta S
  /-- Definitional equation `bi = ds_cli.bhInsts[i]`. -/
  hbi_def : bi = ds_cli.bhInsts[i]'hi_cli
  /-- Definitional equation `d = σ_e2e.insts[i]`. -/
  hd_def : d = σ_e2e.insts[i]'hi_e2e
  /-- Definitional equation `im = ds_cli.instMeta[i]`. -/
  him_def : im = ds_cli.instMeta[i]'hi_mb
  /-- Definitional equation `im_e2e = σ_e2e.instMeta[i]`. -/
  hime_def : im_e2e = σ_e2e.instMeta[i]'hi_me
  /-- Option lookup `ds_cli.bhInsts[i]? = some bi`. -/
  hbi_opt : ds_cli.bhInsts[i]? = some bi
  /-- Option lookup `σ_e2e.insts[i]? = some d`. -/
  hd_opt : σ_e2e.insts[i]? = some d
  /-- Option lookup `ds_cli.instMeta[i]? = some im`. -/
  him_opt : ds_cli.instMeta[i]? = some im
  /-- Option lookup `σ_e2e.instMeta[i]? = some im_e2e`. -/
  hime_opt : σ_e2e.instMeta[i]? = some im_e2e
  /-- Adapter per-instance metadata for instance `i`. -/
  inst : BHAdapterInstMeta S
  /-- Adapter lookup `σ_ad.1 i = some inst`. -/
  hinst_ad : σ_ad.1 i = some inst
  /-- Per-instance coupling invariant at index `i`. -/
  hInstRel : CliAdapterInstRel X W (qs_rem i) st_cli ds_cli bi d im im_e2e inst (σ_ad.2.1 i)
  /-- Active CLI SM game state for `bi`. -/
  gs_cli : SM.GameState BinState (Plain ℓ) Bytes
  /-- Active model SM game state for `d`. -/
  gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes
  /-- Witness that `bi.gs = some gs_cli`. -/
  hgs_cli : bi.gs = some gs_cli
  /-- Witness that `d.gs = some gs_m`. -/
  hgs_m : d.gs = some gs_m
  /-- Initiator identity key was not corrupted at Bob accept. -/
  hCorr : im.ikACorrAtAccept = false
  /-- Instance `i` is clean in the E2E driver state. -/
  hClean_e2e : bhE2EDrvInstClean σ_e2e i = true
  /-- Writing back unchanged `gs_cli` and `im` leaves `ds_cli` unchanged. -/
  hds_same :
    { ds_cli with
      bhInsts := ds_cli.bhInsts.set i { bi with gs := some gs_cli }
      instMeta := ds_cli.instMeta.set i im } = ds_cli
  /-- Writing back unchanged `gs_m` and `im_e2e` leaves `σ_e2e` unchanged. -/
  he2e_same :
    { σ_e2e with
      insts := σ_e2e.insts.set i { d with gs := some gs_m }
      instMeta := σ_e2e.instMeta.set i im_e2e } = σ_e2e
  /-- Driver coupling relation with instance `i`'s remaining budget decremented by 1. -/
  hR : CliAdapterDrvRel S ℓ X W b qStart (Function.update qs_rem i (qs_rem i - 1)) st_cli ds_cli σ_ad σ_e2e
  /-- Challenge bit agrees between `gs_cli` and `gs_m`. -/
  hb_eq : gs_cli.b = gs_m.b
  /-- Adapter `bobAccepted` flag agrees with `im.bobAccepted`. -/
  h_acc : inst.bobAccepted = im.bobAccepted
  /-- E2E `bobAccepted` flag agrees with `im.bobAccepted`. -/
  hacc_m : im_e2e.bobAccepted = im.bobAccepted
  /-- Win flag agrees between `gs_cli` and `gs_m`. -/
  h_win : gs_cli.win = gs_m.win
  /-- Per-party epoch counters agree between `gs_cli` and `gs_m`. -/
  h_ep : gs_cli.epoch = gs_m.epoch
  /-- Per-party message indices agree between `gs_cli` and `gs_m`. -/
  h_idx : gs_cli.idx = gs_m.idx
  /-- Maximum accepted positions agree between `gs_cli` and `gs_m`. -/
  h_max : gs_cli.maxAcc = gs_m.maxAcc
  /-- Challenge position lists agree between `gs_cli` and `gs_m`. -/
  h_ch : gs_cli.chall = gs_m.chall
  /-- Compromised position lists agree between `gs_cli` and `gs_m`. -/
  h_comp : gs_cli.comp = gs_m.comp
  /-- Last leak epoch agrees between `gs_cli` and `gs_m`. -/
  h_tL : gs_cli.tL = gs_m.tL
  /-- Leak records agree between `gs_cli` and `gs_m`. -/
  h_lk : gs_cli.leaks = gs_m.leaks
  /-- Corruption records agree between `gs_cli` and `gs_m`. -/
  h_cr : gs_cli.corrs = gs_m.corrs
  /-- Transcript entries are pairwise related by `CliAdapterTransEntryRel`. -/
  h_tr : List.Forall₂ (CliAdapterTransEntryRel im.bobAccepted d.sid d.hdr) gs_cli.trans gs_m.trans
  /-- Alice's `pendingPreKey` flag equals the negation of adapter acknowledgement bit. -/
  h_ppkA : (gs_m.st .A).session.pendingPreKey = !(σ_ad.2.1 i)
  /-- Bob's `pendingPreKey` flag is always `false`. -/
  h_ppkB : (gs_m.st .B).session.pendingPreKey = false
  /-- Alice's session `localIdentity` equals `d.idA`. -/
  h_idA : (gs_m.st .A).session.localIdentity = d.idA
  /-- Model identity `d.idA` matches the handshake header's initiator key. -/
  hidA_bi : d.idA = bhIdKeyOf bi.hdr.ikAPk
  /-- Before Bob accepts, the adapter acknowledgement bit is `false`. -/
  h_ack0 : !im.bobAccepted → σ_ad.2.1 i = false
  /-- Before Bob accepts, Alice's epoch is at most `1`. -/
  h_epA0 : !im.bobAccepted → gs_m.epoch .A ≤ 1
  /-- Before Bob accepts, Bob's epoch is `0`. -/
  h_epB0 : !im.bobAccepted → gs_m.epoch .B = 0
  /-- Before Bob accepts, every transcript entry was sent by Alice. -/
  h_trA0 : !im.bobAccepted → ∀ r ∈ gs_m.trans, r.pos.sender = .A
  /-- Before Bob accepts, every compromised position has sender Alice. -/
  h_cpA0 : !im.bobAccepted → ∀ pos ∈ gs_m.comp, pos.sender = .A
  /-- Before Bob accepts, no leak has occurred (`tL = none`). -/
  h_tL0 : !im.bobAccepted → gs_m.tL = none
  /-- After Bob accepts, Bob's ghost epoch is strictly positive. -/
  h_epB1 : im.bobAccepted → 0 < (gs_m.st .B).epoch
  /-- Alice's CLI binary state is the projection of her model ghost state. -/
  h_stA : gs_cli.st .A = bhBinStateOfParty inst (gs_m.st .A)
  /-- Before Bob accepts, Bob's CLI binary state equals `bi.stB0`. -/
  h_stB0 : !im.bobAccepted → gs_cli.st .B = bi.stB0
  /-- After Bob accepts, Bob's CLI binary state is the projection of his model ghost state. -/
  h_stB1 : im.bobAccepted → gs_cli.st .B = bhBinStateOfParty inst (gs_m.st .B)
  /-- Alice's model ghost state has party `.A`. -/
  h_pA : (gs_m.st .A).party = .A
  /-- Bob's model ghost state has party `.B`. -/
  h_pB : (gs_m.st .B).party = .B
  /-- Active CLI party invariant for Alice with remaining budget `qs_rem i`. -/
  h_actA : CliPartyActiveInv W (cliPqDirA bi) (bhInstExtrasA inst) (gs_m.st .A) (qs_rem i)
  /-- Active CLI party invariant for Bob after accept with remaining budget `qs_rem i`. -/
  h_actB : im.bobAccepted →
    CliPartyActiveInv W (cliPqxdhDirBobAfterAccept bi (cliPqSigsOf st_cli bi))
      (bhInstExtrasB inst) (gs_m.st .B) (qs_rem i)
  /-- Alice's CLI state expressed via `binStateOfUnderExtras` and `bhInstExtrasA`. -/
  hbinA : gs_cli.st .A = binStateOfUnderExtras (fun _ => bhInstExtrasA inst) (gs_m.st .A)
  /-- Bob's post-accept CLI state expressed via `binStateOfUnderExtras` and `bhInstExtrasB`. -/
  hbinB : im.bobAccepted = true → gs_cli.st .B = binStateOfUnderExtras (fun _ => bhInstExtrasB inst) (gs_m.st .B)
  /-- Safe-injection predicate agrees between `gs_cli` and `gs_m`. -/
  hsafe : gs_cli.safeInj (2 + 1) = gs_m.safeInj (2 + 1)
  /-- Trivial-injection predicate agrees pointwise between `gs_cli` and `gs_m`. -/
  htriv_eq : ∀ p t' i', gs_cli.trivial (2 + 1) ⟨p, t', i'⟩ = gs_m.trivial (2 + 1) ⟨p, t', i'⟩

/-- Updates instance `i` in `CliAdapterDrvRel` while keeping `σ_ad` unchanged. -/
theorem CliActiveSmCtx.updateSameAd
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : CliActiveSmCtx hRel i) (bi' : ModelDriverInstance S ℓ) (d' : BHModelInst S ℓ)
    (im' im_e2e' : ModelDriverInstanceMeta S)
    (hInst' : CliAdapterInstRel X W (qs_rem i - 1) st_cli ds_cli bi' d' im' im_e2e' ctx.inst (σ_ad.2.1 i))
    (hImSame : im'.respPrin = ctx.im.respPrin ∧ im'.respSpkIdx = ctx.im.respSpkIdx ∧
      im'.instOpkId? = ctx.im.instOpkId? := by exact ⟨rfl, rfl, rfl⟩) :
    CliAdapterDrvRel S ℓ X W b qStart (Function.update qs_rem i (qs_rem i - 1)) st_cli
      { ds_cli with
        bhInsts := ds_cli.bhInsts.set i bi'
        instMeta := ds_cli.instMeta.set i im' } σ_ad
      { σ_e2e with
        insts := σ_e2e.insts.set i d'
        instMeta := σ_e2e.instMeta.set i im_e2e' } :=
  cliAdapterDrvRel_update_inst_ad hRel ctx.hi_cli bi' d' im' im_e2e' ctx.inst (σ_ad.2.1 i) rfl ctx.hinst_ad rfl
    (fun _ _ => rfl) (fun _ _ => rfl) hInst' (ctx.him_def ▸ hImSame)

end ActiveCtx

/-! ## Early-exit and corrupt coupling -/

@[expose] def cliAliceAdapterUpdate {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (σ_ad : CliAdapterState S) (i : ℕ) (optRr : Option (SM.RecvResult (Plain ℓ))) : CliAdapterState S :=
  match optRr with
  | some (.accepted _ _ _) => (σ_ad.1, (fun j => if j = i then true else σ_ad.2.1 j), σ_ad.2.2)
  | _ => σ_ad

@[expose] def cliWrapAdapterSend {S : SignalPqxdh.Setup}
    (inst : BHAdapterInstMeta S) (ack : Bool) (p : Party) (ct : Bytes) : Bytes :=
  if SM.partyEnc p then if ct.isEmpty then [] else wireWhisper :: ct
  else if ack then if ct.isEmpty then [] else wireWhisper :: ct
  else bhWrapSendOut inst .A ct

section AdapterRun
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (P : SignalPqxdh.Primitives)
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  (C : Crypto) (K : MlKem) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

theorem cliE2EDrvImplWith_run_sm (i : ℕ)
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) (σ_e2e : BHE2EDrvState S ℓ) :
    ((cliE2EDrvImplWith P ki C K qep decT encT (.inr (.inr ⟨i, sq⟩))).run σ_e2e) =
      (bhE2EStepLocalSm C K qep decT encT σ_e2e i sq >>= fun (sr, σ') => pure (bhUnpackSmResp sq sr, σ')) := by
  dsimp only [cliE2EDrvImplWith]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
    StateT.run_pure, bind_assoc]

private theorem simulateQ_cliE2EDrvImplWith_sm_bind {α : Type} (i : ℕ)
    (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (k : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq →
      OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ_e2e : BHE2EDrvState S ℓ) :
    (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
      ((liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, sq⟩))) :
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _) >>= k)).run σ_e2e =
    (bhE2EStepLocalSm C K qep decT encT σ_e2e i sq >>= fun (sr, σ_e2e') =>
      (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) (k (bhUnpackSmResp sq sr))).run σ_e2e') := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleSpec.query_def]
  dsimp [OracleQuery.cont, OracleQuery.input]
  rw [id_map, cliE2EDrvImplWith_run_sm]
  simp only [bind_assoc, pure_bind]

local macro "close_ad_sm_opt" : tactic => `(tactic| (
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper, cliWrapAdapterSend]
  split
  · rename_i h
    simp only [h, simulateQ_pure, StateT.run_pure]
  · rename_i h
    simp only [h]
    rw [simulateQ_cliE2EDrvImplWith_sm_bind]
    congr 1
    funext ⟨⟨a, _, b⟩, _⟩
    cases a
    all_goals cases b
    all_goals simp only [bhUnpackSmResp, simulateQ_pure, StateT.run_pure]))

theorem cliComposedAdapterImplWith_cr_run (i : ℕ) (p : Party) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inr p⟩)).run σ_ad).run σ_e2e) =
      match σ_ad.1 i with
      | none => pure ((none, σ_ad), σ_e2e)
      | some inst =>
        bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inr p) >>= fun (sr, σ_e2e') =>
          match sr.2.2 with | none => pure ((none, σ_ad), σ_e2e') | some g => pure ((some (bhBinStateOfParty inst g), σ_ad), σ_e2e') := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inr p⟩))).run σ_ad)).run σ_e2e = _
  close_ad_sm_opt

theorem cliComposedAdapterImplWith_tr_run (i : ℕ) (p : Party) (m : Plain ℓ) (r : Option (BitVec 512))
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p, m,
      r))))⟩)).run σ_ad).run σ_e2e) =
      match σ_ad.1 i with
      | none => pure ((none, σ_ad), σ_e2e)
      | some inst =>
        bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inl (.inl (p, m, r))))) >>= fun (sr, σ_e2e') =>
          match sr.1 with | none => pure ((none, σ_ad), σ_e2e') | some ct => pure ((some (cliWrapAdapterSend inst (σ_ad.2.1 i) p ct), σ_ad), σ_e2e') := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inl (.inl (.inl (.inl (p, m, r))))⟩))).run σ_ad)).run σ_e2e = _
  close_ad_sm_opt

theorem cliComposedAdapterImplWith_ch_run (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (r : Option (BitVec 512))
    (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1,
      r))))⟩)).run σ_ad).run σ_e2e) =
      match σ_ad.1 i with
      | none => pure ((none, σ_ad), σ_e2e)
      | some inst =>
        bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inl (.inr (p, m0, m1, r))))) >>= fun (sr, σ_e2e') =>
          match sr.1 with | none => pure ((none, σ_ad), σ_e2e') | some ct => pure ((some (cliWrapAdapterSend inst (σ_ad.2.1 i) p ct), σ_ad), σ_e2e') := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩))).run σ_ad)).run σ_e2e = _
  close_ad_sm_opt

theorem cliComposedAdapterImplWith_dl_A_run (i : ℕ) (c : Bytes) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)).run σ_ad).run σ_e2e) =
      match c with
      | [] =>
        bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.A, [])))) >>= fun (sr,
          σ_e2e') => pure ((sr.2.1, σ_ad), σ_e2e')
      | t :: body =>
        if t == wireWhisper then
          match body with
          | [] => pure ((none, σ_ad), σ_e2e)
          | b :: bs =>
            bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inl (.inr (.A, b :: bs)))) >>= fun (sr,
              σ_e2e') => pure ((sr.2.1, cliAliceAdapterUpdate σ_ad i sr.2.1), σ_e2e')
        else pure ((none, σ_ad), σ_e2e) := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inl (.inl (.inr (.A, c)))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper,
    bhShallowSplitWhisper, bhShallowAliceUpdate, cliAliceAdapterUpdate]
  rcases c with _ | ⟨t, body⟩
  · simp only [List.isEmpty_nil, ↓reduceIte]
    rw [simulateQ_cliE2EDrvImplWith_sm_bind]
    congr 1
  · dsimp only
    cases t == wireWhisper
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, BEq.rfl, simulateQ_pure, StateT.run_pure]
    · rcases body with _ | ⟨b, bs⟩
      · simp only [↓reduceIte, List.isEmpty_nil, simulateQ_pure, StateT.run_pure]
      · simp only [↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, BEq.rfl]
        rw [simulateQ_cliE2EDrvImplWith_sm_bind]
        congr 1

theorem cliComposedAdapterImplWith_ij_A_run (i : ℕ) (c : Bytes) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, .inl (.inr (.A, c))⟩)).run σ_ad).run σ_e2e) =
      match (match c with | t :: body => if t == wireWhisper then some body else none | [] => none) with
      | none => pure ((none, σ_ad), σ_e2e)
      | some body =>
        if decide (c.length ≤ stdinCapBytes) && shortCiphertext c then
          match bhDecodePreKeyMsgE body with
          | some _ => bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.A,
              if body.isEmpty then [] else wireWhisper :: body))) >>=
              fun (sr, σ_e2e') => pure ((sr.2.1, cliAliceAdapterUpdate σ_ad i sr.2.1), σ_e2e')
          | none =>
            if body.isEmpty then bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.A,
              if c.isEmpty then [] else wireWhisper :: c))) >>= fun (sr, σ_e2e') => pure ((sr.2.1, σ_ad), σ_e2e')
            else bhE2EStepLocalSm C K qep decT encT σ_e2e i (.inl (.inr (.A, body))) >>= fun (sr,
              σ_e2e') => pure ((sr.2.1, cliAliceAdapterUpdate σ_ad i sr.2.1), σ_e2e')
        else pure ((none, σ_ad), σ_e2e) := by
  change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT) ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i,
    .inl (.inr (.A, c))⟩))).run σ_ad)).run σ_e2e = _
  dsimp [bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowWrapWhisper,
    bhShallowSplitWhisper, bhShallowParsePreKey, bhShallowAliceUpdate, cliAliceAdapterUpdate]
  rcases c with _ | ⟨t, body⟩
  · simp only [simulateQ_pure, StateT.run_pure]
  · dsimp only
    cases t == wireWhisper
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure]
    · simp only [↓reduceIte]
      cases (decide ((t :: body).length ≤ stdinCapBytes) && shortCiphertext (t :: body))
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure]
      · simp only [↓reduceIte]
        cases bhDecodePreKeyMsgE body with
        | none =>
          cases body
          all_goals
            simp only [Option.map_none, List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true,
              beq_self_eq_true, ↓reduceIte]
            rw [simulateQ_cliE2EDrvImplWith_sm_bind]
            congr 1
        | some _ =>
          simp only [Option.map_some]
          rw [simulateQ_cliE2EDrvImplWith_sm_bind]
          congr 1

theorem cliComposedAdapterImplWith_sm_of_stepLocalSm_id_none (i : ℕ)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (σ_ad : CliAdapterState S) (σ_e2e : BHE2EDrvState S ℓ)
    (hStep : ∀ sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain,
      bhE2EStepLocalSm C K qep decT encT σ_e2e i sq = pure ((none, none, none), σ_e2e)) :
    (((cliComposedAdapterImplWith P ki C K qep decT encT (.inr ⟨i, q⟩)).run σ_ad).run σ_e2e) =
      pure ((bhSmDefaultWithSpqr q, σ_ad), σ_e2e) := by
  have hDone : ∀ (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
      (k : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq →
        OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
          (Option (SM.RecvResult (Plain ℓ)) × CliAdapterState S)),
      k (bhUnpackSmResp sq (none, none, none)) = pure (none, σ_ad) →
      (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
        (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inr ⟨i, sq⟩) >>= k)).run σ_e2e =
        pure ((none, σ_ad), σ_e2e) := fun sq k hk => by
    dsimp only [bhShallowQueryTarget]
    rw [simulateQ_cliE2EDrvImplWith_sm_bind, hStep _, pure_bind]
    dsimp only
    rw [hk, simulateQ_pure, StateT.run_pure]
  rcases q with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨_ | _, c⟩) | ⟨_ | _, c⟩) | p
  case inl.inl.inl.inl | inl.inl.inl.inr | inr =>
    try rw [cliComposedAdapterImplWith_tr_run]
    try rw [cliComposedAdapterImplWith_ch_run]
    try rw [cliComposedAdapterImplWith_cr_run]
    cases σ_ad.1 i
    · rfl
    · simp only [hStep _, pure_bind]
      rfl
  case inl.inl.inr.A | inl.inr.A =>
    try rw [cliComposedAdapterImplWith_dl_A_run]
    try rw [cliComposedAdapterImplWith_ij_A_run]
    repeat
      first
      | rfl
      | (simp only [hStep _, pure_bind, cliAliceAdapterUpdate]
         rfl)
      | (split
         all_goals try dsimp only)
  case inl.inl.inr.B | inl.inr.B =>
    change (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
      ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i, _⟩))).run σ_ad)).run σ_e2e = _
    dsimp only [bhShallowAdapterImpl, bhShallowAdapterGameStep, StateT.run, StateT.mk]
    repeat
      first
      | exact hDone _ _ (by simp [bhUnpackSmResp, bhShallowBobUpdate])
      | (simp only [simulateQ_pure]
         rfl)
      | (split
         all_goals try dsimp only [StateT.run, StateT.mk])

end AdapterRun

section EarlyAndCorrupt
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

/-- Both `cliDrvSM` and `cliComposedAdapterImplWith` return the default SM response unchanged when
instance `i` is dirty or out of bounds. -/
private theorem cliDrvSM_early_eq (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hExit : bhDrvInstClean ds_cli i = false ∨ ds_cli.bhInsts.length ≤ i) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli) = pure ((bhSmDefaultWithSpqr q,
      ds_cli), st_cli) ∧
    (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, q⟩)).run σ_ad).run σ_e2e) =
      pure ((bhSmDefaultWithSpqr q, σ_ad), σ_e2e) := by
  refine ⟨?_, cliComposedAdapterImplWith_sm_of_stepLocalSm_id_none _ _ _ _ _ _ _ _ _ _ _ fun _ => ?_⟩
  · unfold cliDrvSM
    rcases hExit with hD | hO
    · simp only [StateT.run_bind, StateT.run_get, pure_bind, hD, Bool.not_false, ↓reduceIte, StateT.run_pure]
    · simp only [StateT.run_bind, StateT.run_get, pure_bind, List.getElem?_eq_none hO]
      split_ifs
      all_goals simp only [StateT.run_pure]
  · unfold bhE2EStepLocalSm
    rcases hExit with hD | hO
    · simp only [(bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hD, Bool.not_false, ↓reduceIte]
    · simp only [List.getElem?_eq_none (hRel.insts_len_eq ▸ hO)]
      split_ifs
      all_goals rfl

/-- Splits an SM step coupling on instance `i` into the dirty/out-of-bounds early-exit case and
an extracted `CliActiveSmCtx` for clean in-bounds instances. -/
theorem cliDrvSM_clean_dispatch {P : Prop}
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (hEarly : (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli) =
        pure ((bhSmDefaultWithSpqr q, ds_cli), st_cli) →
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, q⟩)).run σ_ad).run σ_e2e) =
        pure ((bhSmDefaultWithSpqr q, σ_ad), σ_e2e) → P)
    (hActive : CliActiveSmCtx hRel i → P) : P := by
  cases hClean : bhDrvInstClean ds_cli i with
  | false =>
    obtain ⟨h1, h2⟩ := cliDrvSM_early_eq run X W qep decT encT ext ki hRel i q (Or.inl hClean)
    exact hEarly h1 h2
  | true =>
    by_cases hi_cli : i < ds_cli.bhInsts.length
    swap
    · obtain ⟨h1, h2⟩ := cliDrvSM_early_eq run X W qep decT encT ext ki hRel i q (Or.inr (Nat.le_of_not_lt hi_cli))
      exact hEarly h1 h2
    have hi_e2e : i < σ_e2e.insts.length := hRel.insts_len_eq ▸ hi_cli
    have hi_mb : i < ds_cli.instMeta.length := hRel.meta_cli_len_eq.symm ▸ hi_cli
    have hi_me : i < σ_e2e.instMeta.length := hRel.meta_e2e_len_eq.symm ▸ hi_e2e
    have hCorr := bhDrvInstClean_imp_ikACorrAtAccept_false hClean hi_cli hi_mb
    obtain ⟨inst, hinst_ad, hInstRel⟩ := hRel.insts_rel i hi_cli hi_e2e hi_mb hi_me
    have hgs := hInstRel.gs_rel
    rcases hgs_cli : ds_cli.bhInsts[i].gs with _ | gs_cli
    · rw [hgs_cli] at hgs
      exact False.elim hgs
    rcases hgs_m : σ_e2e.insts[i].gs with _ | gs_m
    · rw [hgs_cli, hgs_m] at hgs
      exact False.elim hgs
    rw [hgs_cli, hgs_m] at hgs
    rcases hgs with ⟨hb_eq, hrest⟩
    simp only [hCorr, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with ⟨h_acc, h_win, h_ep, h_idx, h_max, h_ch, h_comp, h_tL, h_lk, h_cr, h_tr, h_ppkA, h_ppkB,
      h_idA, h_ack0, h_epA0, h_epB0, h_trA0, h_cpA0, h_tL0, h_epB1, h_stA, h_stB0, h_stB1, h_pA, h_pB,
      h_actA, h_actB⟩
    have hacc_m : σ_e2e.instMeta[i].bobAccepted = ds_cli.instMeta[i].bobAccepted := by rw [← hInstRel.im_eq]
    have hidA_bi : σ_e2e.insts[i].idA = bhIdKeyOf ds_cli.bhInsts[i].hdr.ikAPk := by
      rw [hInstRel.idB_eq.2.1, hInstRel.hdr_eq.1]
    have hbinA : gs_cli.st .A = binStateOfUnderExtras (fun _ => bhInstExtrasA inst) (gs_m.st .A) := by
      simp only [h_stA, bhBinStateOfParty, h_pA]
    have hbinB : ds_cli.instMeta[i].bobAccepted = true →
        gs_cli.st .B = binStateOfUnderExtras (fun _ => bhInstExtrasB inst) (gs_m.st .B) := fun hacc => by
      simp only [h_stB1 hacc, bhBinStateOfParty, h_pB]
    have hsafe : gs_cli.safeInj (2 + 1) = gs_m.safeInj (2 + 1) := by
      simp only [SM.GameState.safeInj, h_tL, h_ep]
    have htriv_eq : ∀ p t' i', gs_cli.trivial (2 + 1) ⟨p, t', i'⟩ = gs_m.trivial (2 + 1) ⟨p, t', i'⟩ :=
      fun p t' i' => by
        simp only [SM.GameState.trivial, h_comp, h_tL, cliAdapterTrans_any_pos h_tr (fun pos => pos == ⟨p, t', i'⟩)]
    exact hActive ⟨hClean, hi_cli, hi_e2e, hi_mb, hi_me, _, _, _, _, rfl, rfl, rfl, rfl,
      List.getElem?_eq_getElem hi_cli, List.getElem?_eq_getElem hi_e2e, List.getElem?_eq_getElem hi_mb,
      List.getElem?_eq_getElem hi_me, inst, hinst_ad, hInstRel, gs_cli, gs_m, hgs_cli, hgs_m, hCorr,
      (bhDrvInstClean_eq_bhE2EDrvInstClean_of_cliRel hRel i).symm.trans hClean,
      bhDrvState_set_same_gs ds_cli i hi_cli hi_mb gs_cli hgs_cli,
      bhE2EDrvState_set_same_gs σ_e2e i hi_e2e hi_me gs_m hgs_m, cliAdapterDrvRel_decrement_i hRel i,
      hb_eq, h_acc.symm, hacc_m, h_win, h_ep, h_idx, h_max, h_ch, h_comp, h_tL, h_lk, h_cr, h_tr,
      h_ppkA, h_ppkB, h_idA, hidA_bi, h_ack0, h_epA0, h_epB0, h_trA0, h_cpA0,
      h_tL0, h_epB1, h_stA, h_stB0, h_stB1, h_pA, h_pB, h_actA, h_actB,
      hbinA, hbinB, hsafe, htriv_eq⟩

private theorem cliDrvSM_clean_nonBob_run
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : CliActiveSmCtx hRel i) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hq_bob : bhIsBobRecvSMQuery q = false) :
    (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli) =
      if (match q with
        | .inl (.inl (.inr (.A, c))) => (bhDecodePreKeyMsgE c).isSome
        | .inl (.inr (.A, c)) => c.head? == some wirePrekey
        | _ => false) then
        pure ((bhSmDefaultWithSpqr q, ds_cli), st_cli)
      else
        ((SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT) q).run ctx.gs_cli >>=
          fun x => pure ((x.1,
            { ds_cli with
              bhInsts := ds_cli.bhInsts.set i { ctx.bi with gs := some x.2 }
              instMeta := ds_cli.instMeta.set i ctx.im }), st_cli)) := by
  unfold cliDrvSM
  simp only [StateT.run_bind, StateT.run_get, pure_bind, ctx.hClean, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ctx.hbi_opt, ctx.him_opt, hq_bob, Bool.and_false, Bool.false_and, ctx.hgs_cli]
  rcases q with (((_ | _) | ⟨_ | _, _⟩) | ⟨_ | _, _⟩) | _
  all_goals try cases hq_bob
  all_goals dsimp only [cliStepLocalSM, bhSmDefaultWithSpqr]
  all_goals try simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals try split_ifs
  all_goals
    first
    | exact StateT.run_pure _ _
    | (unfold cliRunStdSM
       simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_liftM, StateT.run_set,
         StateT.run_pure, pure_bind, bind_assoc, bhMetaAfterSM, bhIsBobAcceptSMResp, Bool.and_false,
         Bool.false_eq_true, ↓reduceIte])

private theorem bhE2EStepLocalSm_clean_nonBob_run
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (ctx : CliActiveSmCtx hRel i) (sq : (SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hsq_bob : bhIsBobRecvSMQuery sq = false) :
    bhE2EStepLocalSm W.C W.Q.K qep decT encT σ_e2e i sq =
      if (match sq with
        | .inl (.inl (.inr (.A, c))) | .inl (.inr (.A, c)) => (bhDecodePreKeyMsgE c).isSome
        | _ => false) then
        pure ((none, none, none), σ_e2e)
      else
        (SM.oracleImplR (smModSch W.C W.Q.K ctx.d) (2 + 1) qep (cfgMod ℓ decT encT) sq).run ctx.gs_m >>=
          fun x => pure (bhPackSmResp sq x.1,
            { σ_e2e with
              insts := σ_e2e.insts.set i { ctx.d with gs := some x.2 }
              instMeta := σ_e2e.instMeta.set i ctx.im_e2e }) := by
  unfold bhE2EStepLocalSm
  simp only [ctx.hClean_e2e, ctx.hd_opt, ctx.hime_opt, ctx.hgs_m, hsq_bob, Bool.not_true, Bool.false_eq_true,
    Bool.and_false, Bool.false_and, ↓reduceIte, bhIsBobAcceptSMResp]
  rcases sq with (((_ | _) | ⟨_ | _, _⟩) | ⟨_ | _, _⟩) | _
  all_goals try cases hsq_bob
  all_goals simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]

theorem cliDrvSM_adapter_couplingRem_not_clean
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hDirty : bhDrvInstClean ds_cli i = false) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        q⟩)).run σ_ad).run σ_e2e) := by
  obtain ⟨h1, h2⟩ := cliDrvSM_early_eq run X W qep decT encT ext ki hRel i q (Or.inl hDirty)
  rw [h1, h2]
  exact cliAdapterStepCoupledRem_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i) hRem

theorem cliDrvSM_adapter_coupling_oob
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hOob : ds_cli.bhInsts.length ≤ i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        q⟩)).run σ_ad).run σ_e2e) := by
  obtain ⟨h1, h2⟩ := cliDrvSM_early_eq run X W qep decT encT ext ki hRel i q (Or.inr hOob)
  rw [h1, h2]
  exact cliAdapterStepCoupled_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i)

theorem cliDrvSM_adapter_couplingRem_oob
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) (hOob : ds_cli.bhInsts.length ≤ i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, q⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        q⟩)).run σ_ad).run σ_e2e) := by
  obtain ⟨h1, h2⟩ := cliDrvSM_early_eq run X W qep decT encT ext ki hRel i q (Or.inr hOob)
  rw [h1, h2]
  exact cliAdapterStepCoupledRem_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i) hRem

/-- SM corrupt step coupling. -/
theorem cliDrvSM_adapter_coupling_cr
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e) (i : ℕ) (p : Party) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inr p⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
        .inr p⟩)).run σ_ad).run σ_e2e) := by
  refine cliDrvSM_clean_dispatch run X W qep decT encT ext ki hRel i (.inr p)
    (fun h1 h2 => by
      rw [h1, h2]
      exact cliAdapterStepCoupled_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i))
    fun ctx => ?_
  have h_guard :
      (ctx.gs_cli.win || !ctx.gs_cli.corrAllowed p ||
        ((cfgCli ℓ decT encT).r1 && SM.inWindow ctx.gs_cli p) || !(cfgCli ℓ decT encT).corrOK ctx.gs_cli p) =
      (ctx.gs_m.win || !ctx.gs_m.corrAllowed p ||
        ((cfgMod ℓ decT encT).r1 && SM.inWindow ctx.gs_m p) || !(cfgMod ℓ decT encT).corrOK ctx.gs_m p) := by
    rw [ctx.h_win,
      show ctx.gs_cli.corrAllowed p = ctx.gs_m.corrAllowed p by
        unfold SM.GameState.corrAllowed
        rw [ctx.h_ch, ctx.h_comp,
          cliAdapterTrans_any_pos ctx.h_tr (fun pos => pos.sender == p.other && !ctx.gs_m.comp.contains pos)],
      show SM.inWindow ctx.gs_cli p = SM.inWindow ctx.gs_m p by simp [SM.inWindow, ctx.h_ep],
      show (cfgCli ℓ decT encT).corrOK ctx.gs_cli p = (cfgMod ℓ decT encT).corrOK ctx.gs_m p by
        dsimp [cfgCli, cfgMod, bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1,
          SM.noAliceCorrWhileAliceBelowEpoch10, noBobCorrInEpoch0, noBobCorrWhileAliceBelowEpoch10]
        rw [ctx.h_ep]]
    rfl
  rw [cliDrvSM_clean_nonBob_run run X W qep decT encT ext ctx (.inr p) rfl,
    cliComposedAdapterImplWith_cr_run, ctx.hinst_ad,
    bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx (.inr p) rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, SM.oracleImplR, QueryImpl.add_apply, SM.corrR,
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hG : (ctx.gs_m.win || !ctx.gs_m.corrAllowed p ||
      ((cfgMod ℓ decT encT).r1 && SM.inWindow ctx.gs_m p) || !(cfgMod ℓ decT encT).corrOK ctx.gs_m p) = true
  · simp only [h_guard.trans hG, hG, ↓reduceIte, StateT.run_pure, pure_bind, bhPackSmResp, ctx.he2e_same, ctx.hds_same]
    exact cliAdapterStepCoupled_ret none st_cli ds_cli σ_ad σ_e2e ctx.hR
  · simp only [Bool.not_eq_true] at hG
    have hacc_true : ctx.im.bobAccepted = true := by
      by_contra hn
      have hn' : (!ctx.im.bobAccepted) = true := by simpa using hn
      have hok : (cfgMod ℓ decT encT).corrOK ctx.gs_m p = false := by
        dsimp [cfgMod, configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1,
          SM.noAliceCorrWhileAliceBelowEpoch10, noBobCorrInEpoch0, noBobCorrWhileAliceBelowEpoch10]
        cases p with
        | A =>
          have := ctx.h_epA0 hn'
          simp [show ctx.gs_m.epoch .A < 10 by omega]
        | B => simp [ctx.h_epB0 hn']
      simp [hok] at hG
    have hst_p : ctx.gs_cli.st p = bhBinStateOfParty ctx.inst (ctx.gs_m.st p) := by
      cases p
      · exact ctx.h_stA
      · exact ctx.h_stB1 hacc_true
    simp only [h_guard.trans hG, hG, hst_p, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
      StateT.run_pure, pure_bind, bhPackSmResp]
    refine cliAdapterStepCoupled_ret _ st_cli _ σ_ad _ (ctx.updateSameAd _ _ ctx.im ctx.im_e2e ?_)
    have hna : ∀ {Q : Prop}, !ctx.im.bobAccepted → Q := fun hn => by
      rw [hacc_true] at hn
      cases hn
    exact { ctx.hInstRel with
      handshake_rel := by
        obtain ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, _⟩ := ctx.hInstRel.handshake_rel
        exact ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, fun _ _ _ _ _ h => hna h⟩
      gs_rel := by
        refine ⟨ctx.hb_eq, ?_⟩
        simp only [ctx.hCorr, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ctx.h_acc.symm, ctx.h_win, ctx.h_ep, ctx.h_idx, ctx.h_max, ctx.h_ch, ?_, ?_, ?_, ?_,
          ctx.h_tr, ctx.h_ppkA, ctx.h_ppkB, ctx.h_idA, ctx.h_ack0, ctx.h_epA0, ctx.h_epB0, ctx.h_trA0,
          fun hn => hna hn, fun hn => hna hn, ctx.h_epB1, ctx.h_stA, ctx.h_stB0, ctx.h_stB1, ctx.h_pA,
          ctx.h_pB, cliPartyActiveInv_mono ctx.h_actA (Nat.sub_le _ _),
          fun hb => cliPartyActiveInv_mono (ctx.h_actB hb) (Nat.sub_le _ _)⟩
        · simp [SM.GameState.afterCorr, SM.GameState.leak, ctx.h_comp,
            cliAdapterTrans_filter_map_pos ctx.h_tr (fun pos => pos.sender == p.other)]
        · simp [SM.GameState.afterCorr, SM.GameState.leak, ctx.h_ep, ctx.h_tL]
        · simp [SM.GameState.afterCorr, SM.GameState.leak, ctx.h_ep, ctx.h_tL, ctx.h_lk]
        · simp [SM.GameState.afterCorr, SM.GameState.leak, ctx.h_ep, ctx.h_cr] }

end EarlyAndCorrupt

/-! ## Per-entry `cliPqSend` and Alice `cliPqReceive` bridges -/

section SendAndRecvBridges
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
  {q_rem : ℕ} {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
  {inst : BHAdapterInstMeta S} {ack : Bool}

/-- Replacing a `PqParty`'s session ghost state with one having the same `party` and `session`
preserves `PqxdhPartyInSpecDomain`. -/
theorem wfPq_of_session_party_eq {d0 : PqParty} {x : RecordExtras} {g₁ g₂ : GhostState Bytes}
    (hwf : PqxdhPartyInSpecDomain W { d0 with session := some (x, g₁) })
    (hp : g₁.party = g₂.party) (hs : g₁.session = g₂.session) :
    PqxdhPartyInSpecDomain W { d0 with session := some (x, g₂) } := by
  refine ⟨?_, ?_, hwf.2.2⟩
  · intro x' g' hs'
    rcases Prod.mk.inj (Option.some.inj hs') with ⟨rfl, rfl⟩
    obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp₁, hlen₁⟩ := hwf.1 x g₁ rfl
    refine ⟨⟨g₀, hR₀, hp₀.trans hp, hs₀.trans hs⟩, hp.symm.trans hgp₁, ?_⟩
    simpa [encodeRecordUnderExtras, hs] using hlen₁
  · rw [show encodeDir W { d0 with session := some (x, g₂) } = encodeDir W { d0 with session := some (x, g₁) } by
      simp [encodeDir, encodeRecordUnderExtras, hs]]
    exact hwf.2.1

private theorem messageEncrypt_ok_cli_props (W : PEParams) (g : GhostState Bytes)
    (m : Bytes) (r : BitVec 512) (msg : SignalMessage) (s : SessionState Bytes)
    (hver : g.session.sessionVersion = 4)
    (hm : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).sendAddrs g.party) m (coinBytesVec64 r).toList g.session = (.ok msg, s)) :
    msg.serialized.length ≤ m.length + 300 ∧ msg.serialized ≠ [] ∧ msg.serialized.isEmpty = false ∧
    (∀ body, msg.serialized ≠ wireWhisper :: body) ∧ bhDecodePreKeyMsgE msg.serialized = none ∧
    s.pendingPreKey = g.session.pendingPreKey ∧ s.localIdentity = g.session.localIdentity ∧
    s.remoteIdentity = g.session.remoteIdentity := by
  have hbind : ∀ {σ α β : Type} (mx : Mut σ α) (f : α → Mut σ β) (st : σ),
      Mut.exec (mx >>= f) st = match Mut.exec mx st with
        | (.ok a, st') => Mut.exec (f a) st'
        | (.error e, st') => (.error e, st') := fun mx f st => by
    rcases h : mx st with ⟨_ | _, _⟩
    all_goals simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, StateT.run,
      ExceptT.run, Pure.pure, StateT.pure]
  have hliftE : ∀ {σ α : Type} (res : Except SignalProtocolError α) (st : σ),
      Mut.exec (liftE res : Mut σ α) st = (res, st) := fun res _ => by
    cases res
    all_goals rfl
  have hpure {σ α} (a : α) (st : σ) : Mut.exec (pure a : Mut σ α) st = (.ok a, st) := rfl
  have hthrow {σ α} (e : SignalProtocolError) (st : σ) : Mut.exec (throw e : Mut σ α) st = (.error e, st) := rfl
  have hget {σ} (st : σ) : Mut.exec (get : Mut σ σ) st = (.ok st, st) := rfl
  have hset {σ} (s' st : σ) : Mut.exec (set s' : Mut σ Unit) st = (.ok (), s') := rfl
  have hmodg {σ α} (f : σ → α × σ) (st : σ) : Mut.exec (modifyGet f : Mut σ α) st = (.ok (f st).1, (f st).2) := rfl
  rw [coinBytesVec64_toList] at hm
  unfold SessionState.messageEncrypt OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hm
  simp only [hbind, hget] at hm
  rcases hsc : g.session.senderChain with _ | sc
  · simp [hsc, hthrow] at hm
  simp only [hsc, hbind, hmodg, hget] at hm
  split_ifs at hm
  · simp [hthrow] at hm
  rcases hrem : g.session.remoteIdentity with _ | remote
  · simp [hrem, hthrow] at hm
  simp only [hrem, hpure] at hm
  unfold OutgoingTripleRatchet.encrypt OutgoingTripleRatchet.applyToSessionState at hm
  simp only [hbind, hget] at hm
  cases hpan : (pqxdhSpqrSession W).sendPanics g.session.pqRatchetState (coinBytes r) with
  | true => simp [hpan, hthrow] at hm
  | false =>
    simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hm
    rcases hs : (pqxdhSpqrSession W).send g.session.pqRatchetState (coinBytes r) with _ | ⟨pq', key, pm⟩
    · simp [hs, hthrow] at hm
    have hpmlen := spqrV1Send_msg_len_le W.C.F W.Q.K
      g.session.pqRatchetState r pq' key pm hs
    simp only [hs, hpure, hbind] at hm
    rcases hn : sc.chainKey.nextChainKey W.C.F with _ | next
    · simp [hn, hliftE] at hm
    simp only [hn, hliftE, hset, Prod.mk.injEq, Except.ok.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    have hct : ∀ k iv, (aesCbcEncrypt W.C.E k iv m).length = 16 * (m.length / 16 + 1) := fun _ _ => by
      have hblk : ∀ l : List (BitVec 128), (l.flatMap CBC.blockToBytesLE).length = 16 * l.length := fun l => by
        rw [List.length_flatMap, List.map_congr_left (g := fun _ => 16) fun b _ => by simp [CBC.blockToBytesLE],
          List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      exact (hblk _).trans (congrArg (16 * ·) (List.Vector.toList_length _))
    have had6 : (encodeBytesField 6 (g.session.encryptAddresses ((pqxdhSessionParams W).sendAddrs g.party))).length ≤
        56 := by
      unfold SessionState.encryptAddresses
      split_ifs
      · cases had : (pqxdhSessionParams W).sendAddrs g.party with
        | none => simp [encodeBytesField]
        | some ad =>
          have hlen36 : ad.length = 36 := by
            unfold pqxdhSessionParams Params.sendAddrs serializedPartyAddresses at had
            cases hp : g.party
            all_goals
              rw [hp] at had
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at had
              rcases had with ⟨_, _, _, _, rfl⟩
              simp [addrBytes]
          have := encodeBytesField_len_le 6 ad
          omega
      · simp [encodeBytesField]
    have hrk : sc.ratchetKey.publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
    have h5 : (encodeBytesField 5 (if pm.isEmpty then none else some pm)).length ≤ 20 + pm.length := by
      split
      · simp [encodeBytesField]
      · exact encodeBytesField_len_le 5 pm
    refine ⟨?_, List.cons_ne_nil _ _, rfl, ?_, ?_, rfl, rfl, rfl⟩
    · dsimp only [SignalMessage.new]
      rw [List.length_append]
      refine Nat.le_trans (Nat.add_le_add_left (List.length_take_le 8 _) _) ?_
      dsimp only [serializeContent, protoSignalCodec, encode]
      simp only [List.length_append, List.length_cons]
      set mk := (sc.chainKey.messageKeys W.C.F).generateKeys W.C.F key
      have := encodeBytesField_len_le 1 sc.ratchetKey.publicKey.serialize
      have := encodeUint32Field_len_le 2 (some sc.chainKey.index)
      have := encodeUint32Field_len_le 3 (some g.session.previousCounter)
      have := encodeBytesField_len_le 4 (aesCbcEncrypt W.C.E mk.cipherKey mk.iv m)
      have := hct mk.cipherKey mk.iv
      omega
    · intro body heq
      dsimp only [SignalMessage.new, serializeContent, BitVec.setWidth, SessionState.version, List.cons_append] at heq
      rw [hver] at heq
      exact absurd (List.cons.inj heq).1 (by decide)
    · dsimp only [SignalMessage.new, serializeContent, BitVec.setWidth, SessionState.version, List.cons_append]
      rw [hver]
      exact bhDecodePreKeyMsgE_head_ne _ _ (by decide)

private theorem cliPqAfter_expected_eq {W : PEParams} (p : Party) (inp : Inputs)
    (m : Option (Option (PqParty × Bytes)))
    (h : ∀ st out, m = some (some (st, out)) → st.party = p ∧ ∃ x g, st.session = some (x, g)) :
    cliPqAfter p (some (pqxdhExpectedOutcome W inp m)) =
      m.join.bind fun (st, out) =>
        st.session.map fun (x, g) => (encodeRecordUnderExtras (fun _ => x) g, out) := by
  change cliPqAfterSpec p _ = _
  rw [cliPqAfterSpec_pqObserve_eq W p _ _ h]
  rcases m with _ | _ | ⟨st, out⟩
  · rfl
  · rfl
  · obtain ⟨_, x, g, hs⟩ := h st out rfl
    simp [hs]

private theorem cliPqSend_party_adapter_props (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) (_hq_pos : 0 < q_rem)
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (p : Party) (g : GhostState Bytes) (m : Plain ℓ) (r : BitVec 512) (pos : SM.Pos)
    (hpos : pos.sender = p) (hParty : g.party = p)
    (hppk : g.session.pendingPreKey = match p with
      | .A => !ack
      | .B => false)
    (hidA : p = .A → g.session.localIdentity = d.idA) (hack0 : !im.bobAccepted → ack = false)
    (hRemP : g.session.remoteIdentity = some (match p with
      | .A => d.idB
      | .B => d.idA))
    (hAct : CliPartyActiveInv W (match p with
      | .A => cliPqDirA bi
      | .B => cliPqxdhDirBobAfterAccept bi (cliPqSigsOf st_cli bi))
      (match p with
      | .A => bhInstExtrasA inst
      | .B => bhInstExtrasB inst) g q_rem) :
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB
    let out_m := P_v1.send g m.toList r
    let s_bin := bhBinStateOfParty inst g
    let sigs := cliPqSigsOf st_cli bi
    let out_cli := cliPqSend run W (cliPqDirOf bi sigs s_bin) s_bin m.toList r
    out_cli.1 = bhBinStateOfParty inst out_m.1 ∧ out_cli.2 = cliWrapAdapterSend inst ack p out_m.2 ∧
    CliAdapterTransEntryRel im.bobAccepted d.sid d.hdr ⟨pos, m, out_cli.2⟩ ⟨pos, m, out_m.2⟩ ∧
    out_m.1.party = p ∧ out_m.1.session.pendingPreKey = g.session.pendingPreKey ∧
    out_m.1.session.localIdentity = g.session.localIdentity ∧
    out_m.1.session.remoteIdentity = some (match p with
      | .A => d.idB
      | .B => d.idA) ∧
    g.epoch ≤ out_m.1.epoch ∧
      CliPartyActiveInv W (match p with
        | .A => cliPqDirA bi
        | .B => cliPqxdhDirBobAfterAccept bi sigs)
        (match p with
        | .A => bhInstExtrasA inst
        | .B => bhInstExtrasB inst) out_m.1 (q_rem - 1) := by
  intro P_v1 out_m s_bin sigs out_cli
  set d0 : PqParty := match p with
    | .A => cliPqDirA bi
    | .B => cliPqxdhDirBobAfterAccept bi sigs
  set x : RecordExtras := match p with
    | .A => bhInstExtrasA inst
    | .B => bhInstExtrasB inst
  set k : IdentityKey := match p with
    | .A => d.idB
    | .B => d.idA
  set st : PqParty := { d0 with session := some (x, g) }
  have hP : d0.party = p ∧ d0.peerId = some k ∧ g.session.remoteIdentity = some k ∧ CliPartyActiveInv W d0 x g q_rem ∧
      s_bin = binStateOfUnderExtras (fun _ => x) g ∧ cliPqDirOf bi sigs s_bin = d0 := by
    cases p with
    | A =>
      refine ⟨rfl, congrArg some hInstRel.idB_eq.2.2.symm, hRemP, hAct, ?_, ?_⟩
      · simp only [s_bin, x, bhBinStateOfParty, hParty]
      · simp [cliPqDirOf, s_bin, bhBinStateOfParty, binStateOfUnderExtras, hParty, d0]
    | B =>
      obtain ⟨hp1, _, hpeer1, _⟩ := cliPqDirB1_props bi sigs
      refine ⟨hp1, ?_, hRemP, hAct, ?_, ?_⟩
      · simp only [d0, k, hpeer1, hInstRel.hdr_eq.1, ← hInstRel.idB_eq.2.1]
      · simp only [s_bin, x, bhBinStateOfParty, hParty]
      · simp [cliPqDirOf, s_bin, bhBinStateOfParty, binStateOfUnderExtras, hParty, d0,
          encodeRecordX_isEmpty_eq_false]
  obtain ⟨hd0_party, hd0_peer, hRemP', hAct', hs_bin_eq, hdirOf⟩ := hP
  have hmlen := m.toList_length
  have hm32 : m.toList.length < 2 ^ 32 := by omega
  have hinp : cliPqInputs W d0 s_bin.bytes (.send (partyAddress p.other)) [] (coinBytes r) m.toList =
      pqSendInputs W st m.toList (coinBytesVec64 r) := by
    rw [hs_bin_eq]
    unfold cliPqInputs pqSendInputs pqInputs binStateOfUnderExtras
    rw [show cliPqDirRaw W d0 (encodeRecordUnderExtras (fun _ => x) g) = encodeDir W st from
      cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d0 x g, coinBytesVec64_toList]
    dsimp only [st]
    rw [hd0_party]
  have hrun : run (pqSendInputs W st m.toList (coinBytesVec64 r)) =
      some (pqxdhExpectedOutcome W (pqSendInputs W st m.toList (coinBytesVec64 r))
        (pqSendModel W st m.toList (coinBytesVec64 r).toList)) := by
    simpa only [show ¬ m.toList.length > stdinCapBytes by
        unfold stdinCapBytes
        omega,
      show ¬ m.toList.length > maxPlaintextBytes by
        unfold maxPlaintextBytes
        omega, ↓reduceIte] using (hCli st hAct'.1).2.1 m.toList (coinBytesVec64 r) hm32
  have hSendEq : out_m = (pqxdhSessionParams W).send g m.toList (coinBytesVec64 r).toList := by
    change (paramsPqBIds W d.idA d.idB).send g m.toList r = _
    rw [paramsPqBIds_send_eq, ← paramsPqIds_idOfE W]
    unfold Params.send paramsPqIds Params.sendAddrs
    cases g.party
    all_goals rfl
  obtain ⟨⟨g₀, hR₀, _, hs₀⟩, _, _⟩ := hAct'.1.1 x g rfl
  have hver : g.session.sessionVersion = 4 := hs₀ ▸ (reachPq_invCli hR₀).sessionVersion_eq
  have hal_send := aligned_send_gen (pqxdhSessionParams W) g m.toList (coinBytesVec64 r).toList hAct'.2.2.1
  have hP_C : (pqxdhSessionParams W).C = W.C := rfl
  have hP_codec : (pqxdhSessionParams W).codec = protoSignalCodec := rfl
  have hP_spqr : (pqxdhSessionParams W).spqr = pqxdhSpqrSession W := rfl
  have hs_party : s_bin.party = p := by
    rw [hs_bin_eq]
    exact hParty
  rcases henc : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).sendAddrs g.party) m.toList (coinBytesVec64 r).toList g.session with ⟨err | msg, s⟩
  · have hout_m : out_m = (g, []) := by
      rw [hSendEq]
      unfold Params.send
      rw [hP_C, hP_codec, hP_spqr, henc]
    have hafter : cliPqAfter p (run (pqSendInputs W st m.toList (coinBytesVec64 r))) = none := by
      have hme : pqSendModel W st m.toList (coinBytesVec64 r).toList = none ∨
          pqSendModel W st m.toList (coinBytesVec64 r).toList = some none := by
        unfold pqSendModel
        dsimp only [st]
        rw [henc]
        cases err
        all_goals simp
      rcases hme with hme | hme
      all_goals
        rw [hrun, cliPqAfter_expected_eq p _ _ (fun _ _ hr => by
          rw [hme] at hr
          cases hr), hme]
        rfl
    have hout_cli : out_cli = (s_bin, []) := by
      unfold out_cli cliPqSend
      rw [hdirOf, hs_party, hinp, hafter]
    have hwire : cliWrapAdapterSend inst ack p [] = [] := by
      cases p
      · cases ack
        all_goals simp [cliWrapAdapterSend, SM.partyEnc, bhWrapSendOut]
      · simp [cliWrapAdapterSend, SM.partyEnc]
    rw [hout_cli, hout_m]
    refine ⟨rfl, hwire.symm, ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, hParty, rfl, rfl, hRemP', Nat.le_refl _, ?_⟩
    cases p
    all_goals exact cliPartyActiveInv_mono hAct' (Nat.sub_le _ _)
  · let st_raw : PqParty := { d0 with session := some (x, { g with session := s }) }
    let rawWire := if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session msg else
      wireWhisper :: msg.serialized
    have hmod : pqSendModel W st m.toList (coinBytesVec64 r).toList = some (some (st_raw, rawWire)) := by
      unfold pqSendModel
      dsimp only [st]
      rw [henc, hRemP']
      dsimp only
      rw [show (!st.trusts k) = false by simp [PqParty.trusts, st, hd0_peer]]
      simp only [Bool.false_eq_true, ↓reduceIte, rawWire, st_raw, ← hd0_peer]
    have hwf_raw := (wfPq_step_r3 (X := X) hAct'.1 (PqStep.send (X := X) m.toList (coinBytesVec64 r)
      st_raw rawWire hm32 hmod) (by simpa [lastResortUses, st_raw] using hAct'.2.1)).1
    have hafter : cliPqAfter p (run (pqSendInputs W st m.toList (coinBytesVec64 r))) =
        some (encodeRecordUnderExtras (fun _ => x) { g with session := s }, rawWire) := by
      rw [hrun, cliPqAfter_expected_eq p _ _ (fun _ _ hr => by
        rcases Prod.mk.inj (Option.some.inj (Option.some.inj (hmod ▸ hr))) with ⟨rfl, rfl⟩
        exact ⟨hd0_party, x, { g with session := s }, rfl⟩), hmod]
      rfl
    have hout_m_eq : out_m =
        ({ g with
           session := s
           epoch := if g.party.sendsIn g.epoch then g.epoch else g.epoch + 1 }, msg.serialized) := by
      rw [hSendEq]
      unfold Params.send
      rw [hP_C, hP_codec, hP_spqr, henc]
    have hep' : EpochGhost.ofGhost out_m.1 = s_bin.epochs.send p := by
      have h2 := hal_send.2
      rw [← hSendEq, hP_C, hP_codec, hP_spqr, henc] at h2
      simpa [hs_bin_eq, binStateOfUnderExtras, hParty, Except.isOk, Except.toBool] using h2
    have hout_cli_eq : out_cli = (bhBinStateOfParty inst out_m.1, rawWire) := by
      unfold out_cli cliPqSend
      rw [hdirOf, hs_party, hinp, hafter,
        show encodeRecordUnderExtras (fun _ => x) { g with session := s } =
            encodeRecordUnderExtras (fun _ => x) out_m.1 by
          rw [hout_m_eq]
          rfl,
        ← hep']
      unfold bhBinStateOfParty binStateOfUnderExtras
      rw [show out_m.1.party = p by
        rw [hout_m_eq]
        exact hParty]
      cases p
      all_goals rfl
    obtain ⟨hser_le, hser_ne, hser_emp, hser_no2, hser_no3, hs_ppk, hs_loc,
      hs_rem⟩ := messageEncrypt_ok_cli_props W g m.toList r msg s hver henc
    have hwf_out : PqxdhPartyInSpecDomain W { d0 with session := some (x, out_m.1) } :=
      wfPq_of_session_party_eq hwf_raw (by rw [hout_m_eq]) (by rw [hout_m_eq])
    have hser_bound : msg.serialized.length ≤ 1_000_300 ∧ msg.serialized.length + 2048 < 2 ^ 32 := by omega
    have hwire_rel : rawWire = cliWrapAdapterSend inst ack p msg.serialized ∧
        CliAdapterTransEntryRel im.bobAccepted d.sid d.hdr ⟨pos, m, rawWire⟩ ⟨pos, m, msg.serialized⟩ := by
      have hW_case : g.session.pendingPreKey = false → (p = .A → ack = true) →
          rawWire = cliWrapAdapterSend inst ack p msg.serialized ∧
          CliAdapterTransEntryRel im.bobAccepted d.sid d.hdr ⟨pos, m, rawWire⟩ ⟨pos, m, msg.serialized⟩ :=
        fun hpf hAack => by
          have h1 : rawWire = wireWhisper :: msg.serialized := by simp [rawWire, hpf]
          have h2 : cliWrapAdapterSend inst ack p msg.serialized = wireWhisper :: msg.serialized := by
            cases p
            · simp [cliWrapAdapterSend, SM.partyEnc, hAack rfl, hser_emp]
            · simp [cliWrapAdapterSend, SM.partyEnc, hser_emp]
          rw [h1, h2]
          refine ⟨rfl, rfl, rfl, Or.inr ⟨hser_ne, hser_no3, hser_no2, hser_bound,
            fun hA => ⟨?_, fun hnot =>
              False.elim (Bool.false_ne_true ((hack0 hnot).symm.trans (hAack (hpos.symm.trans hA))))⟩,
            fun hB => ?_⟩⟩
          · simp [bhWireInnerBytes, bhDecodePreKeyMsgE_wireWhisper]
          · cases p
            · exact Party.noConfusion (hpos.symm.trans hB)
            · rfl
      cases p with
      | B => exact hW_case hppk (fun h => Party.noConfusion h)
      | A =>
        cases ack with
        | true => exact hW_case (by simpa using hppk) (fun _ => rfl)
        | false =>
          have hfmb : firstMessageBody (bhInstExtrasA inst) g.session msg =
              (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr msg.serialized).bytes := by
            unfold firstMessageBody bhExpectedPreKeyMsg PreKeyMessageFields.bytes bhInstExtrasA
              PreKeySignalMessage.new SessionState.version
            rw [hver, hidA rfl, hInstRel.idB_eq.2.1, hInstRel.hdr_eq.2, hInstRel.sid_eq.2, bhIdKeyOf]
            rfl
          rw [show rawWire = wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr msg.serialized).bytes by
                simp [rawWire, x, hppk, hfmb],
              show cliWrapAdapterSend inst false .A msg.serialized =
                  wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr msg.serialized).bytes by
                simp [cliWrapAdapterSend, SM.partyEnc, bhWrapSendOut, hser_emp, hInstRel.aliceAcked_false,
                  bhAlicePreKeyMsgE, bhExpectedPreKeyMsg, hInstRel.sid_eq.2, hInstRel.hdr_eq.2]]
          refine ⟨rfl, rfl, rfl, Or.inr ⟨hser_ne, hser_no3, hser_no2, hser_bound,
            fun _ => ⟨?_, fun _ => rfl⟩,
            fun hB => Party.noConfusion (hpos.symm.trans hB)⟩⟩
          simp [bhWireInnerBytes, cliBhDecodePreKeyMsgE_wirePrekey, bhExpectedPreKeyMsg]
    have hActOut : CliPartyActiveInv W d0 x out_m.1 (q_rem - 1) := by
      refine ⟨hwf_out, ?_, hSendEq ▸ hal_send.1, pqLength_le_286196_of_wfPq hwf_out⟩
      simpa [lastResortUses] using hAct'.2.1
    rw [hout_cli_eq]
    rw [hout_m_eq] at hActOut ⊢
    refine ⟨rfl, hwire_rel.1, hwire_rel.2, hParty, hs_ppk, hs_loc, hs_rem.trans hRemP', ?_, ?_⟩
    · dsimp only
      split_ifs
      all_goals omega
    · cases p
      all_goals exact hActOut

end SendAndRecvBridges

theorem cliPqReceive_A_nonWhisper_eq_none {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams} (hCli : CliSpecPqxdh run X W)
    {q_rem : ℕ} (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (x : RecordExtras) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (hParty : g.party = .A) (hAct : CliPartyActiveInv W (cliPqDirA bi) x g q_rem)
    (hno : ¬ ((∃ body, c = wireWhisper :: body) ∧ c.length < 2 ^ 32)) :
    cliPqReceive run W ℓ bi sigs (binStateOfUnderExtras (fun _ => x) g) c rc = none := by
  unfold cliPqReceive
  cases hlen : cliPqLenOk c with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hc32 : c.length < 2 ^ 32 := by
      unfold cliPqLenOk shortCiphertext at hlen
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
      exact hlen.1
    rw [show (binStateOfUnderExtras (fun _ => x) g).party = .A from hParty]
    dsimp only
    cases hpk : (c.head? == some wirePrekey) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne3 : c.head? ≠ some wirePrekey := fun h => by
        rw [h] at hpk
        simp at hpk
      have hne2 : c.head? ≠ some wireWhisper := by
        rcases c with _ | ⟨_, body⟩
        · simp
        · intro h
          simp only [List.head?, Option.some.injEq] at h
          exact hno ⟨⟨body, congrArg (· :: body) h⟩, hc32⟩
      set st : PqParty := { cliPqDirA bi with session := some (x, g) }
      have hinp : cliPqInputs W (cliPqDirA bi) (encodeRecordUnderExtras (fun _ => x) g)
          (.recv (partyAddress Party.A.other)) [] (HMAC.keyToBytes32 rc) c = pqRecvInputs W st c rc := by
        unfold cliPqInputs pqRecvInputs pqInputs
        rw [show cliPqDirRaw W (cliPqDirA bi) (encodeRecordUnderExtras (fun _ => x) g) = encodeDir W st from
          cliPqDirRawSpec_encodeRecordX_eq_encodeDir W (cliPqDirA bi) x g]
        rfl
      unfold cliPqRecv cliPqDirOf binStateOfUnderExtras
      dsimp only
      rw [hParty]
      dsimp only
      rw [hinp, (hCli st hAct.1).2.2.2.2.1 c rc hc32 hne2 hne3]
      by_cases hc_cap : c.length > stdinCapBytes
      all_goals simp [hc_cap, cliPqAfter]

theorem cliPqReceive_A_nil_eq_none {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams} (hCli : CliSpecPqxdh run X W)
    {q_rem : ℕ} (bi : ModelDriverInstance S ℓ) (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (x : RecordExtras) (g : GhostState Bytes) (rc : BitVec 256)
    (hParty : g.party = .A) (hAct : CliPartyActiveInv W (cliPqDirA bi) x g q_rem) :
    cliPqReceive run W ℓ bi sigs (binStateOfUnderExtras (fun _ => x) g) [] rc = none :=
  cliPqReceive_A_nonWhisper_eq_none hCli bi sigs x g [] rc hParty hAct (by
    rintro ⟨⟨_, h⟩, _⟩
    cases h)

theorem cliPqReceive_A_whisper_props {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams} (hCli : CliSpecPqxdh run X W)
    {q_rem : ℕ} (_hq_pos : 0 < q_rem) {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {bi : ModelDriverInstance S ℓ} {d : BHModelInst S ℓ} {im im_e2e : ModelDriverInstanceMeta S}
    {inst : BHAdapterInstMeta S} {ack : Bool}
    (hInstRel : CliAdapterInstRel X W q_rem st_cli ds_cli bi d im im_e2e inst ack)
    (g : GhostState Bytes) (body : Bytes) (rc : BitVec 256)
    (hParty : g.party = .A) (hRemA : g.session.remoteIdentity = some d.idB)
    (hAct : CliPartyActiveInv W (cliPqDirA bi) (bhInstExtrasA inst) g q_rem)
    (hc32 : (wireWhisper :: body).length < 2 ^ 32) (hcap : (wireWhisper :: body).length ≤ stdinCapBytes) :
    let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) d.idA d.idB
    let x := bhInstExtrasA inst
    let sigs := cliPqSigsOf st_cli bi
    cliPqReceive run W ℓ bi sigs (binStateOfUnderExtras (fun _ => x) g) (wireWhisper :: body) rc =
      (P_v1.receive g body rc).map (fun (g', t', idx', pt') => (binStateOfUnderExtras (fun _ => x) g', t',
        idx', padOrTruncatePlain ℓ pt')) ∧
    (∀ g' t' idx' pt', P_v1.receive g body rc = some (g', t', idx', pt') →
      g'.party = .A ∧ g'.session.pendingPreKey = false ∧ g'.session.localIdentity = g.session.localIdentity ∧
      g'.session.remoteIdentity = some d.idB ∧ CliPartyActiveInv W (cliPqDirA bi) x g' (q_rem - 1)) := by
  intro P_v1 x sigs
  set d0 := cliPqDirA bi
  set st : PqParty := { d0 with session := some (x, g) }
  have hbody32 : body.length < 2 ^ 32 := by
    simp only [List.length_cons] at hc32
    omega
  have hpeer : d0.peerId = some d.idB := congrArg some hInstRel.idB_eq.2.2.symm
  have htrust : (!st.trusts d.idB) = false := by simp [PqParty.trusts, st, hpeer]
  obtain ⟨⟨g₀, hR₀, _, hs₀⟩, _, _⟩ := hAct.1.1 x g rfl
  have hinv₀ := reachPq_invCli hR₀
  have hchains : g.session.receiverChains.length ≤ maxReceiverChains := hs₀ ▸ hinv₀.receiverChains_len
  have hRecvEq : P_v1.receive g body rc = (pqxdhSessionParams W).receive g body rc := by
    change (paramsPqBIds W d.idA d.idB).receive g body rc = _
    rw [paramsPqBIds_receive_eq, ← paramsPqIds_idOfE W]
    unfold Params.receive paramsPqIds Params.expectedAddrs
    cases g.party
    all_goals rfl
  have hlenOk : cliPqLenOk (wireWhisper :: body) = true := by
    unfold cliPqLenOk shortCiphertext
    rw [bhDecodePreKeyMsgE_wireWhisper]
    simpa using hc32
  have hinp : cliPqInputs W (cliPqDirA bi) (encodeRecordUnderExtras (fun _ => x) g)
      (.recv (partyAddress Party.A.other)) [] (HMAC.keyToBytes32 rc) (wireWhisper :: body) =
      pqRecvInputs W st (wireWhisper :: body) rc := by
    unfold cliPqInputs pqRecvInputs pqInputs
    rw [show cliPqDirRaw W d0 (encodeRecordUnderExtras (fun _ => x) g) = encodeDir W st from
      cliPqDirRawSpec_encodeRecordX_eq_encodeDir W d0 x g]
    rfl
  have hrun : run (pqRecvInputs W st (wireWhisper :: body) rc) =
      some (pqxdhExpectedOutcome W (pqRecvInputs W st (wireWhisper :: body) rc)
        (pqRecvWhisperModel W st body rc)) := by
    simpa only [Nat.not_lt.mpr hcap, ↓reduceIte] using (hCli st hAct.1).2.2.1 body rc hbody32
  have hP_codec : (pqxdhSessionParams W).codec = protoSignalCodec := rfl
  have hP_C : (pqxdhSessionParams W).C = W.C := rfl
  have hP_spqr : (pqxdhSessionParams W).spqr = pqxdhSpqrSession W := rfl
  have hwire : bhWireInnerBytes (wireWhisper :: body) = some body := by
    simp [bhWireInnerBytes, bhDecodePreKeyMsgE_wireWhisper]
  have hNone : P_v1.receive g body rc = none →
      (pqRecvWhisperModel W st body rc = none ∨ pqRecvWhisperModel W st body rc = some none) →
      cliPqReceive run W ℓ bi sigs (binStateOfUnderExtras (fun _ => x) g) (wireWhisper :: body) rc = none :=
    fun _ hmn => by
      have hafter : cliPqAfter .A (run (pqRecvInputs W st (wireWhisper :: body) rc)) = none := by
        rcases hmn with hm | hm
        all_goals
          rw [hrun, cliPqAfter_expected_eq .A _ _ (fun _ _ hr => by
            rw [hm] at hr
            cases hr), hm]
          rfl
      unfold cliPqReceive cliPqRecv cliPqDirOf
      simp only [hlenOk, binStateOfUnderExtras, hParty, show ((wireWhisper :: body).head? == some wirePrekey) = false by
        simp [wireWhisper, wirePrekey], Bool.not_true, Bool.false_eq_true, ↓reduceIte, hinp, hafter, Option.map_none]
  rcases htry : SignalMessage.tryFrom protoSignalCodec body with _ | msg
  · have hrec : P_v1.receive g body rc = none := by
      rw [hRecvEq]
      unfold Params.receive
      rw [hP_codec, htry]
    refine ⟨?_, fun _ _ _ _ h => ?_⟩
    · simp [hNone hrec (Or.inr (by simp [pqRecvWhisperModel, st, htry])), hrec]
    · cases hrec.symm.trans h
  · rcases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session with ⟨err | pt, s⟩
    · have hrec : P_v1.receive g body rc = none := by
        rw [hRecvEq]
        unfold Params.receive
        rw [hP_codec, htry]
        dsimp only
        rw [hP_C, hP_spqr, hdec]
      refine ⟨?_, fun _ _ _ _ h => ?_⟩
      · have hmod_fail : pqRecvWhisperModel W st body rc = none ∨ pqRecvWhisperModel W st body rc = some none := by
          unfold pqRecvWhisperModel pqxdhSessionDecryptModel
          dsimp only [st]
          rw [htry]
          dsimp only
          rw [hdec]
          cases err
          all_goals simp
        simp [hNone hrec hmod_fail, hrec]
      · cases hrec.symm.trans h
    · have hs_rem : s.remoteIdentity = some d.idB := by
        have hvr := (tryDecryptFromRecord_sessionVersion_remoteIdentity
          W.C (pqxdhSpqrSession W) ((pqxdhSessionParams W).expectedAddrs g.party) msg .whisper rc g.session).2
        rw [hdec, hRemA] at hvr
        exact hvr
      let g_s : GhostState Bytes := { g with session := s }
      have hmod : pqRecvWhisperModel W st body rc = some (some ({ d0 with session := some (x, g_s) }, pt)) := by
        simp [pqRecvWhisperModel, pqxdhSessionDecryptModel, st, g_s, htry, hdec, hs_rem, hpeer, PqParty.trusts]
      obtain ⟨g', t', idx', hrec, hg'_s⟩ : ∃ g' t' idx', P_v1.receive g body rc = some (g', t', idx', pt) ∧
          g'.session = s := by
        rw [hRecvEq]
        unfold Params.receive
        rw [hP_codec, htry]
        dsimp only
        rw [hP_C, hP_spqr, hdec]
        exact ⟨_, _, _, rfl, rfl⟩
      have hrae := recv_aligned_and_epochs_gen (pqxdhSessionParams W) g body rc hAct.2.2.1 hchains msg
        (hP_codec ▸ htry) (g', t', idx', pt) (hRecvEq ▸ hrec)
      refine ⟨?_, fun g₁ t₁ idx₁ pt₁ hrcv => ?_⟩
      · have hafter : cliPqAfter .A (run (pqRecvInputs W st (wireWhisper :: body) rc)) =
            some (encodeRecordUnderExtras (fun _ => x) g_s, pt) := by
          rw [hrun, cliPqAfter_expected_eq .A _ _ (fun _ _ hr => by
            rcases Prod.mk.inj (Option.some.inj (Option.some.inj (hmod ▸ hr))) with ⟨rfl, rfl⟩
            exact ⟨show d0.party = .A from rfl, x, g_s, rfl⟩), hmod]
          rfl
        unfold cliPqReceive cliPqRecv cliPqDirOf
        simp only [hlenOk, binStateOfUnderExtras, hParty, show ((wireWhisper :: body).head? == some wirePrekey) = false
          by simp [wireWhisper, wirePrekey], Bool.not_true, Bool.false_eq_true, ↓reduceIte, hinp, hafter, hrec, hwire,
          htry, Option.map_some, hrae.2.2.1, ← hrae.2.2.2.1,
          show encodeRecordUnderExtras (fun _ => x) g_s = encodeRecordUnderExtras (fun _ => x) g' by
            simp [encodeRecordUnderExtras, g_s, hg'_s]]
        rw [show g'.party = .A from hrae.2.2.2.2.trans hParty]
      · rcases Prod.mk.inj (Option.some.inj (hrec.symm.trans hrcv)) with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hgp, hgppk, hgloc, _, _, hgAl, _, _⟩ :=
          paramsV1_receive_whisper_props W W.Q.K d.idA d.idB g body rc hrec
          (fun rc hrc mk hmk => (hs₀ ▸ hinv₀.receiverChains_inv) rc hrc |>.2.2.2 mk hmk)
          hchains hAct.2.2.1 (hs₀ ▸ reachPq_validState_cli hR₀) (by
            have := hAct.2.2.2
            omega)
        have hwf_raw := (wfPq_step_r3 (X := X) hAct.1 (PqStep.recvWhisper (X := X) body rc _ pt hbody32 hmod)
          (by simpa [lastResortUses] using hAct.2.1)).1
        have hwf_out := wfPq_of_session_party_eq hwf_raw hgp.symm hg'_s.symm
        refine ⟨hgp.trans hParty, hgppk, hgloc, (congrArg SessionState.remoteIdentity hg'_s).trans hs_rem,
          ⟨hwf_out, ?_, hgAl, pqLength_le_286196_of_wfPq hwf_out⟩⟩
        simpa [lastResortUses] using hAct.2.1

/-! ## SM transmit and challenge coupling -/

section EpMgmtAndSend
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}

/-- Agreement invariant preserved by `epMgmt` across coupled CLI and model SM states. -/
private structure EpMgmtRel (im : ModelDriverInstanceMeta S)
    (gs_cli s_cli : SM.GameState BinState (Plain ℓ) Bytes)
    (gs_m s_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes) : Prop where
  st_cli : s_cli.st = gs_cli.st
  st_m : s_m.st = gs_m.st
  tr_cli : s_cli.trans = gs_cli.trans
  tr_m : s_m.trans = gs_m.trans
  b : s_cli.b = s_m.b
  win : s_cli.win = s_m.win
  ep : s_cli.epoch = s_m.epoch
  idx : s_cli.idx = s_m.idx
  max : s_cli.maxAcc = s_m.maxAcc
  ch : s_cli.chall = s_m.chall
  comp : s_cli.comp = s_m.comp
  tL : s_cli.tL = s_m.tL
  lk : s_cli.leaks = s_m.leaks
  cr : s_cli.corrs = s_m.corrs
  epA0 : !im.bobAccepted → s_m.epoch .A ≤ 1
  epB0 : !im.bobAccepted → s_m.epoch .B = 0
  cpA0 : !im.bobAccepted → ∀ pos ∈ s_m.comp, pos.sender = .A
  tL0 : !im.bobAccepted → s_m.tL = none

private theorem epMgmt_rel_of_gs_rel {im : ModelDriverInstanceMeta S}
    {gs_cli : SM.GameState BinState (Plain ℓ) Bytes} {gs_m : SM.GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (qep : ℕ) (p : Party) (bad : Bool) (h0 : EpMgmtRel im gs_cli gs_cli gs_m gs_m)
    (hbob_of_B : p = .B → im.bobAccepted = true) :
    (gs_cli.epMgmt (2 + 1) qep p bad = none ∧ gs_m.epMgmt (2 + 1) qep p bad = none) ∨
    (∃ s_cli s_m, gs_cli.epMgmt (2 + 1) qep p bad = some s_cli ∧ gs_m.epMgmt (2 + 1) qep p bad = some s_m ∧
      EpMgmtRel im gs_cli s_cli gs_m s_m) := by
  have h_safeCh : gs_cli.safeCh (2 + 1) p = gs_m.safeCh (2 + 1) p := by
    simp [SM.GameState.safeCh, SM.healedBy, h0.tL, h0.ep]
  unfold SM.GameState.epMgmt SM.GameState.leak
  rw [h0.ep, h_safeCh]
  have hinc : ∀ (h1 : p.sendsIn (gs_m.epoch p + 1) = true),
      (!im.bobAccepted → Function.update gs_m.epoch p (gs_m.epoch p + 1) .A ≤ 1) ∧
      (!im.bobAccepted → Function.update gs_m.epoch p (gs_m.epoch p + 1) .B = 0) := fun h1 => by
    cases p with
    | A =>
      refine ⟨fun hnot => ?_, fun hnot => ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h0.epA0 hnot) with h0' | h1'
        · simp [Function.update, h0']
        · rw [h1'] at h1
          cases h1
      · simp [Function.update, h0.epB0 hnot]
    | B =>
      refine ⟨fun hnot => ?_, fun hnot => ?_⟩
      · exact Bool.noConfusion ((hbob_of_B rfl).symm.trans (by simpa using hnot))
      · exact Bool.noConfusion ((hbob_of_B rfl).symm.trans (by simpa using hnot))
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, h0.b, h0.win, rfl, ?_, h0.max, h0.ch, h0.comp,
      ?_, ?_, h0.cr, (hinc h1).1, (hinc h1).2, h0.cpA0, ?_⟩⟩
    · rw [h0.idx]
    · simp [h0.tL]
    · simp [h0.tL, h0.lk]
    · intro hnot
      exact False.elim (by simp [SM.GameState.safeCh, SM.healedBy, h0.tL0 hnot] at h3)
  · refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, h0.b, h0.win, ?_, ?_, h0.max, h0.ch,
      h0.comp, h0.tL, h0.lk, h0.cr, (hinc h1).1, (hinc h1).2, h0.cpA0, h0.tL0⟩⟩
    · simp [h0.ep]
    · rw [h0.idx]
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨gs_cli, gs_m, rfl, rfl, h0⟩

private def sendOrChallRun {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sch : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C) (qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (gs : SM.GameState St Msg C) (isChall : Bool) (p : Party) (m0 m1 : Msg) (r : Option (BitVec 512)) :
    ProbComp (Option C × SM.GameState St Msg C) :=
  if cfg.sendOK gs p && !gs.win then
    SM.samIfNec r >>= fun ⟨cns, bad⟩ =>
      pure (match gs.epMgmt (2 + 1) qep p bad with
        | none => (none, gs)
        | some s =>
          if isChall && (!(s.safeCh (2 + 1) p) || !(cfg.base.challAllowedIn (s.epoch p))) then (none, gs)
          else
            let m_send := if isChall then (cfg.base.challMsg (s.epoch p)).getD (if gs.b then m1 else m0) else m0
            let out := sch.sendPart.send (s.st p) m_send cns
            (some out.2, s.record (2 + 1) p out.1 ⟨⟨p, s.epoch p, s.idx p + 1⟩, m_send, out.2⟩ isChall))
  else pure (none, gs)

private theorem oracleImplR_send_or_chall_run {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sch : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C) (qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (gs : SM.GameState St Msg C) (isChall : Bool) (p : Party) (m0 m1 : Msg) (r : Option (BitVec 512)) :
    (match isChall with
      | false =>
        ((SM.oracleImplR sch (2 + 1) qep cfg (.inl (.inl (.inl (.inl (p, m0, r)))))).run gs :
          ProbComp (Option C × SM.GameState St Msg C))
      | true =>
        ((SM.oracleImplR sch (2 + 1) qep cfg (.inl (.inl (.inl (.inr (p, m0, m1, r)))))).run gs :
          ProbComp (Option C × SM.GameState St Msg C))) =
    sendOrChallRun sch qep cfg gs isChall p m0 m1 r := by
  unfold sendOrChallRun
  cases isChall
  all_goals
    dsimp [SM.oracleImplR, SM.transmitR, SM.transmitImpl, SM.challR, SM.challImpl]
    by_cases hs : cfg.sendOK gs p = true
    · by_cases hw : gs.win = true
      · simp [hs, hw]
      · simp only [hs, Bool.eq_false_iff.mpr hw, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_eq_true,
          ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
        congr 1
        funext ⟨cns, bad⟩
        cases gs.epMgmt 3 qep p bad with
        | none => simp [StateT.run_pure]
        | some s =>
          simp only [Bool.true_and]
          try split_ifs
          all_goals simp [StateT.run_set, StateT.run_pure]
    · simp [Bool.eq_false_iff.mpr hs]

end EpMgmtAndSend

section SendAndChallenge
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

/-- Unified transmit (`isChall = false`) and challenge (`isChall = true`) SM step coupling. -/
private theorem cliDrvSM_send_or_chall_core
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (isChall : Bool) (m0 m1 : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (match isChall with
       | false =>
         ((((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inl (p, m0, r))))⟩).run ds_cli).run st_cli) :
           ProbComp ((Option Bytes × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S))
       | true =>
         ((((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩).run ds_cli).run
           st_cli) : ProbComp ((Option Bytes × ModelDriverState S ℓ) × SignalPqxdh.KeyIndState S)))
      (match isChall with
       | false =>
         ((((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
           .inl (.inl (.inl (.inl (p, m0, r))))⟩)).run σ_ad).run σ_e2e) :
           ProbComp ((Option Bytes × CliAdapterState S) × BHE2EDrvState S ℓ))
       | true =>
         ((((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i,
           .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩)).run σ_ad).run σ_e2e) :
           ProbComp ((Option Bytes × CliAdapterState S) × BHE2EDrvState S ℓ))) := by
  let q : (cliGameSmSpec ℓ (BitVec 512)).Domain :=
    match isChall with
    | false => .inl (.inl (.inl (.inl (p, m0, r))))
    | true => .inl (.inl (.inl (.inr (p, m0, m1, r))))
  refine cliDrvSM_clean_dispatch run X W qep decT encT ext ki hRel i q
    (fun h1 h2 => by
      cases isChall
      all_goals
        dsimp only [q] at h1 h2 ⊢
        rw [h1, h2]
        exact cliAdapterStepCoupledRem_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i) hRem)
    fun ctx => ?_
  have hInstRem := hRem i ctx.hi_e2e ctx.hi_mb
  rw [← ctx.hd_def, ← ctx.him_def] at hInstRem
  have h_sendOK : (cfgCli ℓ decT encT).sendOK ctx.gs_cli p = (cfgMod ℓ decT encT).sendOK ctx.gs_m p := by
    dsimp [cfgCli, cfgMod, bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1, SM.noBobSendInEpoch0]
    rw [ctx.h_ep]
  suffices h_main : cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (sendOrChallRun (smCliSch run W st_cli ctx.bi) qep (cfgCli ℓ decT encT) ctx.gs_cli isChall p m0 m1 r >>=
        fun x => pure ((x.1,
          { ds_cli with
            bhInsts := ds_cli.bhInsts.set i { ctx.bi with gs := some x.2 }
            instMeta := ds_cli.instMeta.set i ctx.im }), st_cli))
      (sendOrChallRun (smModSch W.C W.Q.K ctx.d) qep (cfgMod ℓ decT encT) ctx.gs_m isChall p m0 m1 r >>=
        fun x => pure ((x.1.map (cliWrapAdapterSend ctx.inst (σ_ad.2.1 i) p), σ_ad),
          { σ_e2e with
            insts := σ_e2e.insts.set i { ctx.d with gs := some x.2 }
            instMeta := σ_e2e.instMeta.set i ctx.im_e2e })) by
    cases isChall with
    | false =>
      dsimp only
      rw [cliDrvSM_clean_nonBob_run run X W qep decT encT ext ctx _ rfl,
        cliComposedAdapterImplWith_tr_run, ctx.hinst_ad,
        bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx _ rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, bhPackSmResp, bind_assoc, pure_bind]
      rw [show (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT) _).run ctx.gs_cli = _
            from oracleImplR_send_or_chall_run _ qep _ ctx.gs_cli false p m0 m1 r,
          show (SM.oracleImplR (smModSch W.C W.Q.K ctx.d) (2 + 1) qep (cfgMod ℓ decT encT) _).run ctx.gs_m = _
            from oracleImplR_send_or_chall_run _ qep _ ctx.gs_m false p m0 m1 r]
      refine Eq.mpr (congrArg (cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1)) _) ?_)
        h_main
      refine congrArg (Bind.bind (m := ProbComp) _) ?_
      funext ⟨r0, _⟩
      cases r0
      all_goals rfl
    | true =>
      dsimp only
      rw [cliDrvSM_clean_nonBob_run run X W qep decT encT ext ctx _ rfl,
        cliComposedAdapterImplWith_ch_run, ctx.hinst_ad,
        bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx _ rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, bhPackSmResp, bind_assoc, pure_bind]
      rw [show (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT) _).run ctx.gs_cli = _
            from oracleImplR_send_or_chall_run _ qep _ ctx.gs_cli true p m0 m1 r,
          show (SM.oracleImplR (smModSch W.C W.Q.K ctx.d) (2 + 1) qep (cfgMod ℓ decT encT) _).run ctx.gs_m = _
            from oracleImplR_send_or_chall_run _ qep _ ctx.gs_m true p m0 m1 r]
      refine Eq.mpr (congrArg (cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1)) _) ?_)
        h_main
      refine congrArg (Bind.bind (m := ProbComp) _) ?_
      funext ⟨r0, _⟩
      cases r0
      all_goals rfl
  unfold sendOrChallRun
  rw [h_sendOK, ctx.h_win]
  cases hrun_ok : (cfgMod ℓ decT encT).sendOK ctx.gs_m p && !ctx.gs_m.win with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ctx.hds_same, ctx.he2e_same, Option.map_none]
    exact cliAdapterStepCoupledRem_ret _ _ _ _ _ ctx.hR hRem
  | true =>
    obtain ⟨h_sendOK_m, _⟩ := Bool.and_eq_true_iff.mp hrun_ok
    simp only [↓reduceIte, bind_assoc, pure_bind]
    have hbob_of_B : p = .B → ctx.im.bobAccepted = true := fun hpB => by
      subst hpB
      by_contra hbob
      have hepB0 := ctx.h_epB0 (by simpa using hbob)
      dsimp [cfgMod, configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1, SM.noBobSendInEpoch0] at h_sendOK_m
      simp [hepB0] at h_sendOK_m
    refine cliAdapterStepCoupledRem_bind_pure (SM.samIfNec r) _ _ fun ⟨cns, bad⟩ _ => ?_
    have h0 : EpMgmtRel ctx.im ctx.gs_cli ctx.gs_cli ctx.gs_m ctx.gs_m :=
      ⟨rfl, rfl, rfl, rfl, ctx.hb_eq, ctx.h_win, ctx.h_ep, ctx.h_idx, ctx.h_max, ctx.h_ch, ctx.h_comp, ctx.h_tL,
        ctx.h_lk, ctx.h_cr, ctx.h_epA0, ctx.h_epB0, ctx.h_cpA0, ctx.h_tL0⟩
    rcases epMgmt_rel_of_gs_rel qep p bad h0 hbob_of_B with ⟨hep_cli, hep_m⟩ | ⟨s_cli, s_m, hep_cli, hep_m, hs⟩
    · simp only [hep_cli, hep_m, ctx.hds_same, ctx.he2e_same, Option.map_none]
      exact ⟨trivial, ctx.hR, hRem⟩
    · rw [hep_cli, hep_m]
      dsimp only
      have hsafe_s : s_cli.safeCh (2 + 1) p = s_m.safeCh (2 + 1) p := by
        simp [SM.GameState.safeCh, SM.healedBy, hs.tL, hs.ep]
      have hcfg_eq : (cfgCli ℓ decT encT).base.challAllowedIn (s_cli.epoch p) =
            (cfgMod ℓ decT encT).base.challAllowedIn (s_m.epoch p) ∧
          (cfgCli ℓ decT encT).base.challMsg (s_cli.epoch p) =
            (cfgMod ℓ decT encT).base.challMsg (s_m.epoch p) := by
        dsimp [cfgCli, cfgMod, bhConfigSpkS, configRefuseEarlyBobCorr, configR1OnCurve]
        rw [hs.ep]
        exact ⟨rfl, rfl⟩
      rw [hsafe_s, hcfg_eq.1, hcfg_eq.2, ctx.hb_eq]
      by_cases hblock :
          (isChall && (!s_m.safeCh (2 + 1) p || !(cfgMod ℓ decT encT).base.challAllowedIn (s_m.epoch p))) = true
      · simp only [hblock, ↓reduceIte, ctx.hds_same, ctx.he2e_same, Option.map_none]
        exact ⟨trivial, ctx.hR, hRem⟩
      · simp only [Bool.eq_false_iff.mpr hblock, Bool.false_eq_true, ↓reduceIte, Option.map_some]
        let m_send :=
          if isChall then ((cfgMod ℓ decT encT).base.challMsg (s_m.epoch p)).getD (if ctx.gs_m.b then m1 else m0)
          else m0
        have hRem_m := hInstRem ctx.gs_m ctx.hgs_m (by simp [ctx.hCorr])
        have hpA_of_not_acc : !ctx.im.bobAccepted → p = .A := fun hnot => by
          cases p with
          | A => rfl
          | B =>
            rw [hbob_of_B rfl] at hnot
            cases hnot
        have hst_p : ctx.gs_cli.st p = bhBinStateOfParty ctx.inst (ctx.gs_m.st p) := by
          cases p
          · exact ctx.h_stA
          · exact ctx.h_stB1 (hbob_of_B rfl)
        have hSendProps := cliPqSend_party_adapter_props hCli hℓ hq_pos ctx.hInstRel p (ctx.gs_m.st p) m_send cns
          ⟨p, s_m.epoch p, s_m.idx p + 1⟩ rfl
          (by
            cases p
            · exact ctx.h_pA
            · exact ctx.h_pB)
          (by
            cases p
            · exact ctx.h_ppkA
            · exact ctx.h_ppkB)
          (fun hA => hA ▸ ctx.h_idA) ctx.h_ack0
          (by
            cases p
            · exact hRem_m.1
            · exact hRem_m.2 (hbob_of_B rfl))
          (by
            cases p
            · exact ctx.h_actA
            · exact ctx.h_actB (hbob_of_B rfl))
        set out_m := (smModSch W.C W.Q.K ctx.d).sendPart.send (s_m.st p) m_send cns
        set out_cli := (smCliSch run W st_cli ctx.bi).sendPart.send (s_cli.st p) m_send cns
        have hout_cli_eq : out_cli =
            cliPqSend run W (cliPqDirOf ctx.bi (cliPqSigsOf st_cli ctx.bi) (bhBinStateOfParty ctx.inst (ctx.gs_m.st p)))
              (bhBinStateOfParty ctx.inst (ctx.gs_m.st p)) m_send.toList cns := by
          dsimp only [out_cli, smCliSch, SMSchemeR.sendPart, cliPqScheme]
          rw [hs.st_cli, hst_p]
        have hout_m_eq : out_m =
            (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) ctx.d.idA ctx.d.idB).send
              (ctx.gs_m.st p) m_send.toList cns := by
          dsimp only [out_m, smModSch, SMSchemeR.sendPart, sessionSchemeFixedSpk]
          rw [hs.st_m]
        dsimp only at hSendProps
        rw [← hout_cli_eq, ← hout_m_eq] at hSendProps
        obtain ⟨hout1, hout2, hEntryRel, hp_out, hppk_out, hid_out, hrem_out, hep_out, hAct_out⟩ := hSendProps
        have hneBA : Party.B ≠ Party.A := by decide
        refine ⟨congrArg some hout2, ctx.updateSameAd _ _ ctx.im ctx.im_e2e ?_, ?_⟩
        · refine { ctx.hInstRel with
            handshake_rel := ?_
            gs_rel := ?_ }
          · obtain ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, h4⟩ := ctx.hInstRel.handshake_rel
            refine ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, fun _ _ hc₁ hm₁ hcorr₁ hacc₁ => ?_⟩
            cases hc₁
            cases hm₁
            rw [show (s_m.record (2 + 1) p out_m.1 ⟨⟨p, s_m.epoch p, s_m.idx p + 1⟩, m_send, out_m.2⟩
                isChall).st .B = ctx.gs_m.st .B by
              simp [SM.GameState.record, hs.st_m, hpA_of_not_acc hacc₁, Function.update, hneBA]]
            exact h4 ctx.gs_cli ctx.gs_m ctx.hgs_cli ctx.hgs_m hcorr₁ hacc₁
          · dsimp only
            refine ⟨hs.b, ?_⟩
            simp only [ctx.hCorr, Bool.false_eq_true, ↓reduceIte, SM.GameState.record, hs.st_cli, hs.st_m,
              hs.tr_cli, hs.tr_m, hs.ep, hs.idx, hsafe_s, hs.ch, hs.comp]
            refine ⟨ctx.h_acc.symm, hs.win, trivial, trivial, hs.max, trivial, trivial, hs.tL, hs.lk, hs.cr,
              .cons hEntryRel ctx.h_tr, ?_, ?_, ?_, ctx.h_ack0, hs.epA0, hs.epB0,
              fun hnot r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ hpA_of_not_acc hnot) (ctx.h_trA0 hnot r),
              ?hcpA0, hs.tL0, ?_, ?_, ?hstB0, ?_, ?_, ?_, ?_, ?_⟩
            case hcpA0 =>
              intro hnot pos hp
              split_ifs at hp
              · exact hs.cpA0 hnot pos hp
              · exact (List.mem_cons.mp hp).elim (fun h => h ▸ hpA_of_not_acc hnot) (hs.cpA0 hnot pos)
            case hstB0 =>
              intro hnot
              simp [hpA_of_not_acc hnot, Function.update, hneBA, ctx.h_stB0 hnot]
            all_goals cases p
            all_goals simp only [Function.update_self, Function.update_of_ne hneBA,
              Function.update_of_ne hneBA.symm]
            all_goals
              first
              | exact hppk_out.trans ctx.h_ppkA
              | exact ctx.h_ppkA
              | exact hppk_out.trans ctx.h_ppkB
              | exact ctx.h_ppkB
              | exact hid_out.trans ctx.h_idA
              | exact ctx.h_idA
              | exact ctx.h_epB1
              | exact fun hacc => Nat.lt_of_lt_of_le (ctx.h_epB1 hacc) hep_out
              | exact hout1
              | exact ctx.h_stA
              | exact fun _ => hout1
              | exact ctx.h_stB1
              | exact hp_out
              | exact ctx.h_pA
              | exact ctx.h_pB
              | exact hAct_out
              | exact cliPartyActiveInv_mono ctx.h_actA (Nat.sub_le _ _)
              | exact fun _ => hAct_out
              | exact fun hacc => cliPartyActiveInv_mono (ctx.h_actB hacc) (Nat.sub_le _ _)
        · refine cliAdapterDrvRemoteIdInv_update_inst hRem i _ _ _ _ fun _ hgs₁ _ => ?_
          cases hgs₁
          dsimp only [SM.GameState.record]
          rw [hs.st_m]
          cases p with
          | A =>
            simp only [Function.update_self, Function.update_of_ne hneBA]
            exact ⟨hrem_out, hRem_m.2⟩
          | B =>
            simp only [Function.update_self, Function.update_of_ne hneBA.symm]
            exact ⟨hRem_m.1, fun _ => hrem_out⟩

/-- SM transmit step coupling. -/
theorem cliDrvSM_adapter_couplingRem_tr (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (m : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p,
        m, r))))⟩)).run σ_ad).run σ_e2e) :=
  cliDrvSM_send_or_chall_core run X W qep decT encT ext ki hCli hℓ hRel hRem i p false m m r hq_pos

theorem cliDrvSM_adapter_coupling_tr (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (m : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inl (p, m, r))))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p,
        m, r))))⟩)).run σ_ad).run σ_e2e) :=
  (cliDrvSM_adapter_couplingRem_tr run X W qep decT encT ext ki hCli hℓ hRel hRem i p m r hq_pos).toStepCoupled

/-- SM challenge step coupling. -/
theorem cliDrvSM_adapter_couplingRem_ch (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p,
        m0, m1, r))))⟩)).run σ_ad).run σ_e2e) :=
  cliDrvSM_send_or_chall_core run X W qep decT encT ext ki hCli hℓ hRel hRem i p true m0 m1 r hq_pos

theorem cliDrvSM_adapter_coupling_ch (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e)
    (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (r : Option (BitVec 512)) (hq_pos : 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p,
        m0, m1, r))))⟩)).run σ_ad).run σ_e2e) :=
  (cliDrvSM_adapter_couplingRem_ch run X W qep decT encT ext ki hCli hℓ hRel hRem i p m0 m1 r hq_pos).toStepCoupled

end SendAndChallenge

/-! ## SM Alice deliver and inject coupling -/

section AliceDeliverAndInjectHelpers
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {bobAccepted : Bool} {sid : SignalPqxdh.SessionId S}
  {hdr : SignalPqxdh.HandshakeHdr}

private theorem cliAdapterTrans_find?_map_eq {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m)
    (f₁ f₂ : SM.Record (Plain ℓ) Bytes → Bool)
    (hf : ∀ r₁ r₂, CliAdapterTransEntryRel bobAccepted sid hdr r₁ r₂ → f₁ r₁ = f₂ r₂) :
    (trans_cli.find? f₁).map (fun r => (r.pos, r.msg)) = (trans_m.find? f₂).map (fun r => (r.pos, r.msg)) := by
  induction h with
  | nil => rfl
  | @cons r₁ r₂ _ _ hrel _ ih =>
    simp only [List.find?_cons, hf r₁ r₂ hrel]
    cases f₂ r₂
    · exact ih
    · simp [hrel.1, hrel.2.1]

private theorem cliAdapterTrans_find?_B_whisper {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (body : Bytes)
    (hbody : body ≠ []) :
    (trans_cli.find? (fun r => r.pos.sender == .B && decide (r.ct = wireWhisper :: body))).map (fun r => (r.pos,
      r.msg)) =
      (trans_m.find? (fun r => r.pos.sender == .B && decide (r.ct = body))).map (fun r => (r.pos, r.msg)) :=
  cliAdapterTrans_find?_map_eq h _ _ fun r₁ r₂ ⟨hpos, _, hct⟩ => by
    rw [hpos]
    cases hs : r₂.pos.sender with
    | A => rfl
    | B =>
      rcases hct with ⟨h1, h2⟩ | ⟨_, _, _, _, _, hB⟩
      · simp [h1, h2, Ne.symm hbody]
      · simp [hB (by rw [hpos, hs])]

private theorem cliAdapterTrans_find?_B_none {trans_cli trans_m : List (SM.Record (Plain ℓ) Bytes)}
    (h : List.Forall₂ (CliAdapterTransEntryRel bobAccepted sid hdr) trans_cli trans_m) (c : Bytes) (hc : c ≠ [])
    (hbad : ∀ body, c = wireWhisper :: body → body = [] ∨ (bhDecodePreKeyMsgE body).isSome) :
    trans_cli.find? (fun r => r.pos.sender == .B && decide (r.ct = c)) = none := by
  have hm := cliAdapterTrans_find?_map_eq h (fun r => r.pos.sender == .B && decide (r.ct = c)) (fun _ => false)
    fun r₁ r₂ hrel => Bool.eq_false_iff.mpr fun hm => by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      rcases hrel.2.2 with ⟨h1, _⟩ | ⟨hne, hdec, _, _, _, hB⟩
      · exact hc (hm.2 ▸ h1)
      · rcases hbad r₂.ct (by rw [← hm.2, hB hm.1]) with h0 | h0
        · exact hne h0
        · rw [hdec] at h0
          cases h0
  have hnil : trans_m.find? (fun _ => false) = none := List.find?_eq_none.mpr fun _ _ => by decide
  rw [hnil] at hm
  exact Option.map_eq_none_iff.mp hm

end AliceDeliverAndInjectHelpers

private theorem coupled_ite_bitvec256 {α β A B : Type} {c₁ c₂ : Bool}
    {a₀ : α} {b₀ : β} {D₁ : BitVec 256 → α} {D₂ : BitVec 256 → β}
    {F₁ : α → A} {F₂ : β → B} {Post : A → B → Prop} (hc : c₁ = c₂)
    (h0 : c₂ = true → Post (F₁ a₀) (F₂ b₀))
    (h1 : c₂ = false → ∀ rc, Post (F₁ (D₁ rc)) (F₂ (D₂ rc))) :
    ∃ μ : ProbComp (A × B),
      DEq (Prod.fst <$> μ)
        ((if c₁ then pure a₀ else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (D₁ rc))
          >>= fun x => pure (F₁ x)) ∧
      DEq (Prod.snd <$> μ)
        ((if c₂ then pure b₀ else ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (D₂ rc))
          >>= fun x => pure (F₂ x)) ∧
      ∀ x y, (x, y) ∈ support μ → Post x y := by
  subst hc
  cases hcm : c₁ with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    refine ⟨(fun rc => (F₁ (D₁ rc), F₂ (D₂ rc))) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)), ?_, ?_, ?_⟩
    · rw [Functor.map_map, map_eq_bind_pure_comp]
      rfl
    · rw [Functor.map_map, map_eq_bind_pure_comp]
      rfl
    · intro _ _ huv
      simp only [support_map, Set.mem_image, Prod.mk.injEq] at huv
      rcases huv with ⟨rc, _, rfl, rfl⟩
      exact h1 hcm rc
  | true =>
    simp only [↓reduceIte, pure_bind]
    refine ⟨pure (F₁ a₀, F₂ b₀), ?_, ?_, ?_⟩
    · rw [map_pure]
    · rw [map_pure]
    · intro _ _ huv
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩
      exact h0 hcm

/-- Generic deliver coupling combinator for `SM.oracleImplR` over coupled CLI and model schemes,
reducing both `cliAdapterStepCoupled` and `cliAdapterStepCoupledRem` goals to the noop, reject,
and accept postcondition obligations. -/
theorem cliAdapter_deliver_coupled_gen {Key₁ Key₂ St₁ St₂ Msg C A B : Type}
    [DecidableEq Msg] [DecidableEq C]
    {sch₁ : SMSchemeR Key₁ St₁ Msg (BitVec 512) (BitVec 256) C}
    {sch₂ : SMSchemeR Key₂ St₂ Msg (BitVec 512) (BitVec 256) C}
    {qep : ℕ} {cfg₁ : SM.ConfigR St₁ Msg C} {cfg₂ : SM.ConfigR St₂ Msg C}
    {p : Party} {c₁ c₂ : C}
    {gs₁ : SM.GameState St₁ Msg C} {gs₂ : SM.GameState St₂ Msg C}
    {F₁ : Option (SM.RecvResult Msg) × SM.GameState St₁ Msg C → A}
    {F₂ : Option (SM.RecvResult Msg) × SM.GameState St₂ Msg C → B}
    {Post : A → B → Prop}
    (hwin : gs₁.win = gs₂.win)
    (hfind : (gs₁.inTransit p.other c₁).map (fun r => (r.pos, r.msg)) =
      (gs₂.inTransit p.other c₂).map (fun r => (r.pos, r.msg)))
    (hmust₁ : ∀ r, cfg₁.must gs₁ p r = false) (hmust₂ : ∀ r, cfg₂.must gs₂ p r = false)
    (hNoop : Post (F₁ (none, gs₁)) (F₂ (none, gs₂)))
    (hStep : ∀ r₁ r₂ rc, gs₂.win = false → gs₁.inTransit p.other c₁ = some r₁ →
      gs₂.inTransit p.other c₂ = some r₂ → r₁.pos = r₂.pos →
      (sch₁.receive (gs₁.st p) c₁ rc = none ∧ sch₂.receive (gs₂.st p) c₂ rc = none ∧
        Post (F₁ (some .rejected, gs₁)) (F₂ (some .rejected, gs₂))) ∨
      (∃ st₁' st₂' t' i' m',
        sch₁.receive (gs₁.st p) c₁ rc = some (st₁', t', i', m') ∧
        sch₂.receive (gs₂.st p) c₂ rc = some (st₂', t', i', m') ∧
        Post (F₁ (some (.accepted t' i' (if gs₁.chall.contains r₁.pos then none else some m')),
            gs₁.accept p st₁' r₁.pos))
          (F₂ (some (.accepted t' i' (if gs₂.chall.contains r₂.pos then none else some m')),
            gs₂.accept p st₂' r₂.pos)))) :
    ∃ μ : ProbComp (A × B),
      DEq (Prod.fst <$> μ)
        ((SM.oracleImplR sch₁ (2 + 1) qep cfg₁ (.inl (.inl (.inr (p, c₁))))).run gs₁ >>= fun x => pure (F₁ x)) ∧
      DEq (Prod.snd <$> μ)
        ((SM.oracleImplR sch₂ (2 + 1) qep cfg₂ (.inl (.inl (.inr (p, c₂))))).run gs₂ >>= fun x => pure (F₂ x)) ∧
      ∀ x y, (x, y) ∈ support μ → Post x y := by
  have hcond : (gs₁.win || (gs₁.inTransit p.other c₁).isNone) =
      (gs₂.win || (gs₂.inTransit p.other c₂).isNone) := by
    have hn := congrArg Option.isNone hfind
    simp only [Option.isNone_map] at hn
    rw [hwin, hn]
  rw [show (SM.oracleImplR sch₁ (2 + 1) qep cfg₁ (.inl (.inl (.inr (p, c₁))))).run gs₁ = _ from
        stepR_deliver_eq _ _ _ _ _ _ _,
      show (SM.oracleImplR sch₂ (2 + 1) qep cfg₂ (.inl (.inl (.inr (p, c₂))))).run gs₂ = _ from
        stepR_deliver_eq _ _ _ _ _ _ _]
  refine coupled_ite_bitvec256 hcond (fun _ => hNoop) fun hf rc => ?_
  have hf₁ := hcond.trans hf
  rcases hr₂ : gs₂.inTransit p.other c₂ with _ | r₂
  · rw [hr₂] at hf
    simp at hf
  rcases hr₁ : gs₁.inTransit p.other c₁ with _ | r₁
  · rw [hr₁] at hf₁
    simp at hf₁
  have hpos : r₁.pos = r₂.pos := by
    have hpm := hfind
    rw [hr₁, hr₂] at hpm
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpm
    exact hpm.1
  have hw₂ : gs₂.win = false := (Bool.or_eq_false_iff.mp hf).1
  have hw₁ : gs₁.win = false := (Bool.or_eq_false_iff.mp hf₁).1
  rcases hStep r₁ r₂ rc hw₂ hr₁ hr₂ hpos with ⟨h1, h2, hP⟩ | ⟨st₁', st₂', t', i', m', h1, h2, hP⟩
  · simpa only [deliverRPure, hw₁, hw₂, hr₁, hr₂, hmust₁, hmust₂, h1, h2, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] using hP
  · simpa only [deliverRPure, hw₁, hw₂, hr₁, hr₂, hmust₁, hmust₂, h1, h2, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] using hP

/-- Generic inject coupling combinator for `SM.oracleImplR` over coupled CLI and model schemes,
factoring `injectR_run`, `injectPost`, `qep + 1 < t'`, `trivial`, and `injectFull` case splits
across `CliPqAdapterSmSendCorrA` and `CliPqAdapterSmBobSim`. -/
theorem cliAdapter_inject_coupled_gen {Key₁ Key₂ St₁ St₂ Msg C A B : Type}
    [DecidableEq Msg] [DecidableEq C]
    {sch₁ : SMSchemeR Key₁ St₁ Msg (BitVec 512) (BitVec 256) C}
    {sch₂ : SMSchemeR Key₂ St₂ Msg (BitVec 512) (BitVec 256) C}
    {qep : ℕ} {cfg₁ : SM.ConfigR St₁ Msg C} {cfg₂ : SM.ConfigR St₂ Msg C}
    {p : Party} {c₁ c₂ : C}
    {gs₁ : SM.GameState St₁ Msg C} {gs₂ : SM.GameState St₂ Msg C}
    {F₁ : Option (SM.RecvResult Msg) × SM.GameState St₁ Msg C → A}
    {F₂ : Option (SM.RecvResult Msg) × SM.GameState St₂ Msg C → B}
    {Post : A → B → Prop}
    (hcond : (gs₁.win || (gs₁.inTransit p.other c₁).isSome || !(gs₁.safeInj (2 + 1)) || !(cfg₁.injOK c₁)) =
      (gs₂.win || (gs₂.inTransit p.other c₂).isSome || !(gs₂.safeInj (2 + 1)) || !(cfg₂.injOK c₂)))
    (hfull_eq : ∀ t', cfg₁.base.injectFull t' = cfg₂.base.injectFull t')
    (htriv_eq : ∀ t' i', gs₁.trivial (2 + 1) ⟨p.other, t', i'⟩ = gs₂.trivial (2 + 1) ⟨p.other, t', i'⟩)
    (hNoop : Post (F₁ (none, gs₁)) (F₂ (none, gs₂)))
    (hRej : Post (F₁ (some .rejected, gs₁)) (F₂ (some .rejected, gs₂)))
    (hWin : (∃ rc, sch₂.receive (gs₂.st p) c₂ rc ≠ none) →
      Post (F₁ (some .rejected, { gs₁ with win := true })) (F₂ (some .rejected, { gs₂ with win := true })))
    (hStep : ∀ rc,
      (sch₁.receive (gs₁.st p) c₁ rc = none ∧ sch₂.receive (gs₂.st p) c₂ rc = none) ∨
      (∃ st₁' st₂' t' i' m',
        sch₁.receive (gs₁.st p) c₁ rc = some (st₁', t', i', m') ∧
        sch₂.receive (gs₂.st p) c₂ rc = some (st₂', t', i', m') ∧
        (gs₂.trivial (2 + 1) ⟨p.other, t', i'⟩ = true →
          Post (F₁ (some (.accepted t' i' (some m')), gs₁.accept p st₁' ⟨p.other, t', i'⟩))
            (F₂ (some (.accepted t' i' (some m')), gs₂.accept p st₂' ⟨p.other, t', i'⟩))))) :
    ∃ μ : ProbComp (A × B),
      DEq (Prod.fst <$> μ)
        ((SM.oracleImplR sch₁ (2 + 1) qep cfg₁ (.inl (.inr (p, c₁)))).run gs₁ >>= fun x => pure (F₁ x)) ∧
      DEq (Prod.snd <$> μ)
        ((SM.oracleImplR sch₂ (2 + 1) qep cfg₂ (.inl (.inr (p, c₂)))).run gs₂ >>= fun x => pure (F₂ x)) ∧
      ∀ x y, (x, y) ∈ support μ → Post x y := by
  rw [show (SM.oracleImplR sch₁ (2 + 1) qep cfg₁ (.inl (.inr (p, c₁)))).run gs₁ = _ from
        injectR_run _ _ _ _ _ _ _,
      show (SM.oracleImplR sch₂ (2 + 1) qep cfg₂ (.inl (.inr (p, c₂)))).run gs₂ = _ from
        injectR_run _ _ _ _ _ _ _]
  refine coupled_ite_bitvec256 hcond (fun _ => hNoop) fun _ rc => ?_
  rcases hStep rc with ⟨hr1, hr2⟩ | ⟨st₁', st₂', t', i', m', hr1, hr2, hAcc⟩
  · simpa only [injectPost, hr1, hr2] using hRej
  · simp only [injectPost, hr1, hr2, htriv_eq t' i', hfull_eq t']
    by_cases hq : qep + 1 < t'
    · simpa only [hq, ↓reduceIte] using hRej
    · simp only [hq, ↓reduceIte]
      by_cases htr : gs₂.trivial (2 + 1) ⟨p.other, t', i'⟩ = true
      · simpa only [htr, ↓reduceIte] using hAcc htr
      · simp only [htr, Bool.false_eq_true, ↓reduceIte]
        by_cases hfull : cfg₂.base.injectFull t' = true
        · simp only [hfull, ↓reduceIte]
          refine hWin ⟨rc, ?_⟩
          simp [hr2]
        · simpa only [hfull, Bool.false_eq_true, ↓reduceIte] using hRej

section AliceRecvHelpers
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}

private theorem cliAdapter_alice_whisper_recv
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams} {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
    {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
    {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}
    {hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e} {i : ℕ}
    (hCli : CliSpecPqxdh run X W) (ctx : CliActiveSmCtx hRel i)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (hq_i : 0 < qs_rem i)
    (body : Bytes) (rc : BitVec 256)
    (hc32 : (wireWhisper :: body).length < 2 ^ 32) (hcap : (wireWhisper :: body).length ≤ stdinCapBytes) :
    ((smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .A) (wireWhisper :: body) rc = none ∧
      (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .A) body rc = none) ∨
    (∃ g' t' i' m',
      (smCliSch run W st_cli ctx.bi).receive (ctx.gs_cli.st .A) (wireWhisper :: body) rc =
        some (binStateOfUnderExtras (fun _ => bhInstExtrasA ctx.inst) g', t', i', m') ∧
      (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .A) body rc = some (g', t', i', m') ∧
      ∀ pos, ctx.im.bobAccepted = true →
        let gs_cli' := ctx.gs_cli.accept .A (binStateOfUnderExtras (fun _ => bhInstExtrasA ctx.inst) g') pos
        let gs_m' := ctx.gs_m.accept .A g' pos
        CliAdapterDrvRel S ℓ X W b qStart (Function.update qs_rem i (qs_rem i - 1)) st_cli
          { ds_cli with
            bhInsts := ds_cli.bhInsts.set i { ctx.bi with gs := some gs_cli' }
            instMeta := ds_cli.instMeta.set i ctx.im }
          (σ_ad.1, (fun j => if j = i then true else σ_ad.2.1 j), σ_ad.2.2)
          { σ_e2e with
            insts := σ_e2e.insts.set i { ctx.d with gs := some gs_m' }
            instMeta := σ_e2e.instMeta.set i ctx.im_e2e } ∧
        CliAdapterDrvRemoteIdInv S ℓ
          { ds_cli with
            bhInsts := ds_cli.bhInsts.set i { ctx.bi with gs := some gs_cli' }
            instMeta := ds_cli.instMeta.set i ctx.im }
          { σ_e2e with
            insts := σ_e2e.insts.set i { ctx.d with gs := some gs_m' }
            instMeta := σ_e2e.instMeta.set i ctx.im_e2e }) := by
  have hInstRem := hRem i ctx.hi_e2e ctx.hi_mb
  rw [← ctx.hd_def, ← ctx.him_def] at hInstRem
  have hRem_m := hInstRem ctx.gs_m ctx.hgs_m (by simp [ctx.hCorr])
  obtain ⟨hrw, hpost⟩ := cliPqReceive_A_whisper_props hCli hq_i ctx.hInstRel (ctx.gs_m.st .A) body rc
    ctx.h_pA hRem_m.1 ctx.h_actA hc32 hcap
  dsimp only at hrw hpost
  rcases hP : (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F W.Q.K) ctx.d.idA ctx.d.idB).receive
      (ctx.gs_m.st .A) body rc with _ | ⟨g', t', i', pt'⟩
  · refine Or.inl ⟨?_, ?_⟩
    · show cliPqReceive _ _ _ _ _ _ _ _ = none
      rw [ctx.hbinA, hrw, hP]
      rfl
    · show Option.map _ _ = none
      rw [hP]
      rfl
  · refine Or.inr ⟨g', t', i', padOrTruncatePlain ℓ pt', ?_, ?_, ?_⟩
    · show cliPqReceive _ _ _ _ _ _ _ _ = _
      rw [ctx.hbinA, hrw, hP]
      rfl
    · show Option.map _ _ = _
      rw [hP]
      rfl
    · intro pos hBacc
      obtain ⟨hg'_party, hg'_ppk, hg'_id, hg'_rem, hg'_act⟩ := hpost g' t' i' pt' hP
      have hneBA : Party.B ≠ Party.A := by decide
      have hna : ∀ {Q : Prop}, !ctx.im.bobAccepted → Q := fun h => by
        rw [hBacc] at h
        cases h
      refine ⟨?_, ?_⟩
      · refine cliAdapterDrvRel_update_inst_ad hRel ctx.hi_cli _ _ ctx.im ctx.im_e2e ctx.inst true rfl ctx.hinst_ad
          (by simp) (fun _ _ => rfl) (fun k hk => by simp [hk]) ?_ (ctx.him_def ▸ ⟨rfl, rfl, rfl⟩)
        refine { ctx.hInstRel with
          handshake_rel := ?_
          gs_rel := ?_ }
        · obtain ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, _⟩ := ctx.hInstRel.handshake_rel
          exact ⟨bE, dk, ac, uI, bnd, tI, ss, h1, h2, h3, fun _ _ _ _ _ h => hna h⟩
        · dsimp only
          refine ⟨ctx.hb_eq, ?_⟩
          simp only [ctx.hCorr, Bool.false_eq_true, ↓reduceIte, SM.GameState.accept, SM.GameState.delete]
          refine ⟨ctx.h_acc.symm, ctx.h_win, ?_, ctx.h_idx, ?_, ?_, ?_, ctx.h_tL, ctx.h_lk, ctx.h_cr,
            cliAdapterTrans_filter_pos ctx.h_tr pos, ?_, ?_, ?_,
            fun h => hna h, fun h => hna h, fun h => hna h, fun h => hna h, fun h => hna h, fun h => hna h,
            ?_, ?_, fun h => hna h, ?_, ?_, ?_, ?_, ?_⟩
          · rw [ctx.h_ep]
          · rw [ctx.h_max]
          · rw [ctx.h_ch]
          · rw [ctx.h_comp]
          · simp [Function.update, hg'_ppk]
          · simp [Function.update, hneBA, ctx.h_ppkB]
          · simp [Function.update, hg'_id.trans ctx.h_idA]
          · intro hacc
            simp [Function.update, hneBA, ctx.h_epB1 hacc]
          · simp [Function.update, bhBinStateOfParty, hg'_party]
          · intro hacc
            simp [Function.update, hneBA, ctx.h_stB1 hacc]
          · simp [Function.update, hg'_party]
          · simp [Function.update, hneBA, ctx.h_pB]
          · rw [Function.update_self]
            exact hg'_act
          · intro hacc
            rw [Function.update_of_ne hneBA]
            exact cliPartyActiveInv_mono (ctx.h_actB hacc) (Nat.sub_le _ _)
      · refine cliAdapterDrvRemoteIdInv_update_inst hRem i _ _ _ _ fun _ hgs₁ _ => ?_
        cases hgs₁
        refine ⟨?_, ?_⟩
        · simp [SM.GameState.accept, SM.GameState.delete, Function.update, hg'_rem]
        · intro hacc
          simp [SM.GameState.accept, SM.GameState.delete, Function.update, hneBA, hRem_m.2 hacc]

end AliceRecvHelpers

section AliceRecvAndInject
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
  (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) (qep : ℕ)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
  (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (BHDrvM S ℓ))
  (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
  {b : Bool} {qStart : ℕ} {qs_rem : ℕ → ℕ}
  {st_cli : SignalPqxdh.KeyIndState S} {ds_cli : ModelDriverState S ℓ}
  {σ_ad : CliAdapterState S} {σ_e2e : BHE2EDrvState S ℓ}

/-- SM Alice deliver step coupling. -/
theorem cliDrvSM_adapter_couplingRem_dl_A (hCli : CliSpecPqxdh run X W)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.A, c)))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.A,
        c)))⟩)).run σ_ad).run σ_e2e) := by
  refine cliDrvSM_clean_dispatch run X W qep decT encT ext ki hRel i (.inl (.inl (.inr (.A, c))))
    (fun h1 h2 => by
      rw [h1, h2]
      exact cliAdapterStepCoupledRem_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i) hRem)
    fun ctx => ?_
  have hdec_nil : bhDecodePreKeyMsgE ([] : Bytes) = none := by
    unfold bhDecodePreKeyMsgE
    rfl
  rw [cliDrvSM_clean_nonBob_run run X W qep decT encT ext ctx (.inl (.inl (.inr (.A, c)))) rfl,
    cliComposedAdapterImplWith_dl_A_run]
  rcases c with _ | ⟨t, body⟩
  · dsimp only [bhSmDefaultWithSpqr]
    rw [bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx (.inl (.inl (.inr (.A, [])))) rfl]
    simp only [hdec_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, bhPackSmResp]
    refine cliAdapter_deliver_coupled_gen ctx.h_win
      (cliAdapterTrans_find?_map_eq ctx.h_tr _ _ fun r₁ r₂ ⟨hpos, _, hct⟩ => by
        rw [hpos]
        cases hs : r₂.pos.sender with
        | A => rfl
        | B =>
          rcases hct with ⟨h1, h2⟩ | ⟨hne, _, _, _, _, hB⟩
          · simp [h1, h2]
          · simp [hne, hB (by rw [hpos, hs])])
      (fun _ => rfl) (fun _ => rfl)
      (by
        simp only [ctx.hds_same, ctx.he2e_same]
        exact ⟨trivial, ctx.hR, hRem⟩)
      fun _ _ rc _ _ _ _ => ?_
    refine Or.inl ⟨?_, ?_, ?_⟩
    · dsimp only [smCliSch, cliPqScheme]
      rw [ctx.hbinA]
      exact cliPqReceive_A_nil_eq_none hCli ctx.bi _ _ _ rc ctx.h_pA ctx.h_actA
    · simp [sessionSchemeFixedSpk, params_receive_nil]
    · simp only [ctx.hds_same, ctx.he2e_same]
      exact ⟨trivial, ctx.hR, hRem⟩
  · dsimp only [bhSmDefaultWithSpqr]
    by_cases hgood : t = wireWhisper ∧ body ≠ [] ∧ (bhDecodePreKeyMsgE body).isSome = false
    · obtain ⟨rfl, hbne, hdb⟩ := hgood
      obtain ⟨b0, bs, rfl⟩ := List.exists_cons_of_ne_nil hbne
      have hdc : (bhDecodePreKeyMsgE (wireWhisper :: b0 :: bs)).isSome = false := by
        rw [bhDecodePreKeyMsgE_wireWhisper]
        rfl
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx (.inl (.inl (.inr (.A, b0 :: bs)))) rfl]
      simp only [hdc, hdb, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, bhPackSmResp]
      refine cliAdapter_deliver_coupled_gen ctx.h_win
        (cliAdapterTrans_find?_B_whisper ctx.h_tr (b0 :: bs) (List.cons_ne_nil _ _))
        (fun _ => rfl) (fun _ => rfl)
        (by
          simp only [cliAliceAdapterUpdate, ctx.hds_same, ctx.he2e_same]
          exact ⟨trivial, ctx.hR, hRem⟩)
        fun r_cli r_m rc _ _ hr_m hpos => ?_
      have hmem := List.mem_of_find?_eq_some hr_m
      have hsat := List.find?_some hr_m
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsat
      have hlenm := hsat.2 ▸ cliAdapterTrans_m_ct_len ctx.h_tr r_m hmem (hsat.2 ▸ List.cons_ne_nil _ _)
      rcases cliAdapter_alice_whisper_recv hCli ctx hRem (hq_pos ctx.hi_cli) (b0 :: bs) rc
          (by
            rw [List.length_cons]
            omega)
          (by
            unfold stdinCapBytes
            rw [List.length_cons]
            omega) with ⟨h1, h2⟩ | ⟨g', t', i', m', h1, h2, hupd⟩
      · refine Or.inl ⟨h1, h2, ?_⟩
        simp only [cliAliceAdapterUpdate, ctx.hds_same, ctx.he2e_same]
        exact ⟨trivial, ctx.hR, hRem⟩
      · refine Or.inr ⟨_, g', t', i', m', h1, h2, ?_⟩
        have hBacc : ctx.im.bobAccepted = true := by
          by_contra hn
          have := ctx.h_trA0 (by simpa using hn) r_m hmem
          rw [hsat.1] at this
          cases this
        obtain ⟨hRel', hRem'⟩ := hupd r_m.pos hBacc
        simp only [cliAliceAdapterUpdate, hpos]
        refine ⟨?_, hRel', hRem'⟩
        simp only [ctx.h_ch]
    · have hbad : ∀ body', t :: body = wireWhisper :: body' → body' = [] ∨ (bhDecodePreKeyMsgE body').isSome :=
        fun body' h => by
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          by_cases h0 : body = []
          · exact Or.inl h0
          · exact Or.inr (by
              by_contra h1
              have h1' : (bhDecodePreKeyMsgE body).isSome = false := by simpa using h1
              exact hgood ⟨rfl, h0, h1'⟩)
      have hcli_eq : (if (bhDecodePreKeyMsgE (t :: body)).isSome = true then pure ((none, ds_cli), st_cli)
          else (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT)
              (.inl (.inl (.inr (.A, t :: body))))).run ctx.gs_cli >>= fun x => pure ((x.1,
                { ds_cli with
                  bhInsts := ds_cli.bhInsts.set i { ctx.bi with gs := some x.2 }
                  instMeta := ds_cli.instMeta.set i ctx.im }), st_cli)) =
          pure ((none, ds_cli), st_cli) := by
        have hin : (ctx.gs_cli.win || (ctx.gs_cli.inTransit Party.A.other (t :: body)).isNone) = true := by
          simp only [SM.GameState.inTransit, Party.other,
            cliAdapterTrans_find?_B_none ctx.h_tr _ (List.cons_ne_nil _ _) hbad, Option.isNone_none, Bool.or_true]
        split_ifs
        · rfl
        · rw [show (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT)
              (.inl (.inl (.inr (.A, t :: body))))).run ctx.gs_cli = _ from stepR_deliver_eq _ _ _ _ _ _ _]
          simp only [hin, ↓reduceIte, pure_bind, ctx.hds_same]
      rw [hcli_eq]
      by_cases ht : t = wireWhisper
      · subst ht
        rcases body with _ | ⟨b0, bs⟩
        · simp only [beq_self_eq_true, ↓reduceIte]
          exact cliAdapterStepCoupledRem_ret _ _ _ _ _ ctx.hR hRem
        · have hdb := (hbad (b0 :: bs) rfl).resolve_left (List.cons_ne_nil _ _)
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx (.inl (.inl (.inr (.A, b0 :: bs)))) rfl]
          simp only [hdb, ↓reduceIte, pure_bind, cliAliceAdapterUpdate]
          exact cliAdapterStepCoupledRem_ret _ _ _ _ _ ctx.hR hRem
      · simp only [show (t == wireWhisper) = false by simpa using ht, Bool.false_eq_true, ↓reduceIte]
        exact cliAdapterStepCoupledRem_ret _ _ _ _ _ ctx.hR hRem

theorem cliDrvSM_adapter_coupling_dl_A (hCli : CliSpecPqxdh run X W)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inl (.inr (.A, c)))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.A,
        c)))⟩)).run σ_ad).run σ_e2e) :=
  (cliDrvSM_adapter_couplingRem_dl_A run X W qep decT encT ext ki hCli hRel hRem i c hq_pos).toStepCoupled

/-- SM Alice inject step coupling. -/
theorem cliDrvSM_adapter_couplingRem_ij_A (hCli : CliSpecPqxdh run X W)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.A, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inr (.A,
        c))⟩)).run σ_ad).run σ_e2e) := by
  refine cliDrvSM_clean_dispatch run X W qep decT encT ext ki hRel i (.inl (.inr (.A, c)))
    (fun h1 h2 => by
      rw [h1, h2]
      exact cliAdapterStepCoupledRem_ret _ _ _ _ _ (cliAdapterDrvRel_decrement_i hRel i) hRem)
    fun ctx => ?_
  have hInstRem := hRem i ctx.hi_e2e ctx.hi_mb
  rw [← ctx.hd_def, ← ctx.him_def] at hInstRem
  let cliIj (c_cli : Bytes) :=
    (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT) (.inl (.inr (.A, c_cli)))).run
      ctx.gs_cli >>= fun x => pure ((x.1,
        { ds_cli with
          bhInsts := ds_cli.bhInsts.set i { ctx.bi with gs := some x.2 }
          instMeta := ds_cli.instMeta.set i ctx.im }), st_cli)
  have hcli_noop : ∀ c_cli : Bytes, (cfgCli ℓ decT encT).injOK c_cli = false →
      cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1))
        (cliIj c_cli) (pure ((none, σ_ad), σ_e2e)) := fun _ hinj => by
    dsimp only [cliIj]
    rw [show (SM.oracleImplR (smCliSch run W st_cli ctx.bi) (2 + 1) qep (cfgCli ℓ decT encT)
          (.inl (.inr (.A, _)))).run ctx.gs_cli = _ from injectR_run _ _ _ _ _ _ _]
    simp only [hinj, Bool.not_false, Bool.or_true, ↓reduceIte, pure_bind, ctx.hds_same]
    exact cliAdapterStepCoupledRem_ret _ _ _ _ _ ctx.hR hRem
  have hDualRej : ∀ (body' mBody : Bytes) (updAd : Option (SM.RecvResult (Plain ℓ)) → CliAdapterState S),
      updAd none = σ_ad → updAd (some .rejected) = σ_ad →
      (wireWhisper :: body').length < 2 ^ 32 → (wireWhisper :: body').length ≤ stdinCapBytes →
      ctx.gs_cli.inTransit Party.A.other (wireWhisper :: body') = none →
      (cfgCli ℓ decT encT).injOK (wireWhisper :: body') = true →
      (cfgMod ℓ decT encT).injOK (wireWhisper :: mBody) = true →
      (∀ rc, (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .A) body' rc = none) →
      cliAdapterStepCoupledRem X W b qStart (Function.update qs_rem i (qs_rem i - 1)) (cliIj (wireWhisper :: body'))
        ((SM.oracleImplR (smModSch W.C W.Q.K ctx.d) (2 + 1) qep (cfgMod ℓ decT encT)
            (.inl (.inr (.A, wireWhisper :: mBody)))).run ctx.gs_m >>= fun x => pure ((x.1, updAd x.1),
          { σ_e2e with
            insts := σ_e2e.insts.set i { ctx.d with gs := some x.2 }
            instMeta := σ_e2e.instMeta.set i ctx.im_e2e })) :=
    fun body' mBody updAd huN huR hc32 hcap hinC hokC hokM hmodN => by
      have hrm_none : ∀ rc, (smModSch W.C W.Q.K ctx.d).receive (ctx.gs_m.st .A) (wireWhisper :: mBody) rc = none :=
        fun _ => by simp only [smModSch, sessionSchemeFixedSpk, params_receive_wireWhisper_cons, Option.map_none]
      refine cliAdapter_inject_coupled_gen
        (by rw [hinC, show ctx.gs_m.inTransit Party.A.other (wireWhisper :: mBody) = none from
          cliAdapterTrans_find?_m_ww_none ctx.h_tr _ _, hokC, hokM, ctx.hsafe, ctx.h_win])
        (fun _ => rfl) (ctx.htriv_eq Party.A.other)
        (by
          simp only [huN, ctx.hds_same, ctx.he2e_same]
          exact ⟨trivial, ctx.hR, hRem⟩)
        (by
          simp only [huR, ctx.hds_same, ctx.he2e_same]
          exact ⟨trivial, ctx.hR, hRem⟩)
        (fun ⟨rc, h⟩ => absurd (hrm_none rc) h)
        fun rc => ?_
      refine Or.inl ⟨?_, hrm_none rc⟩
      rcases cliAdapter_alice_whisper_recv hCli ctx hRem (hq_pos ctx.hi_cli) body' rc hc32 hcap with
        h | ⟨_, _, _, _, _, h2, _⟩
      · exact h.1
      · rw [hmodN rc] at h2
        cases h2
  rw [cliComposedAdapterImplWith_ij_A_run,
    cliDrvSM_clean_nonBob_run run X W qep decT encT ext ctx (.inl (.inr (.A, c))) rfl]
  dsimp only [bhSmDefaultWithSpqr]
  rcases c with _ | ⟨t, body⟩
  · have hdec : bhDecodePreKeyMsgE ([] : Bytes) = none := by
      unfold bhDecodePreKeyMsgE
      rfl
    simp only [List.head?_nil, reduceCtorEq, beq_iff_eq, ↓reduceIte]
    exact hcli_noop [] (by simp [cfgCli, bhConfigSpkS, bhInjOK, hdec])
  · by_cases ht : t = wireWhisper
    · subst ht
      have hdc := bhDecodePreKeyMsgE_wireWhisper body
      simp only [beq_self_eq_true, ↓reduceIte,
        show ((wireWhisper :: body).head? == some wirePrekey) = false by simp [wireWhisper, wirePrekey],
        Bool.false_eq_true]
      by_cases hcs : (decide ((wireWhisper :: body).length ≤ stdinCapBytes) &&
          shortCiphertext (wireWhisper :: body)) = true
      · simp only [hcs, ↓reduceIte]
        have hcap := of_decide_eq_true (Bool.and_eq_true_iff.mp hcs).1
        have hshort := (Bool.and_eq_true_iff.mp hcs).2
        have hc32 := of_decide_eq_true hshort
        rcases hdb : bhDecodePreKeyMsgE body with _ | mb
        · rcases body with _ | ⟨b0, bs⟩
          · simp only [List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true]
            rw [bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx
              (.inl (.inr (.A, [wireWhisper, wireWhisper]))) rfl]
            simp only [bhDecodePreKeyMsgE_wireWhisper, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              bind_assoc, pure_bind, bhPackSmResp]
            exact hDualRej [] [wireWhisper] (fun _ => σ_ad) rfl rfl hc32 hcap
              (cliAdapterTrans_find?_B_none ctx.h_tr _ (List.cons_ne_nil _ _)
                (fun _ h => Or.inl (List.cons.inj h).2.symm))
              (by simp [cfgCli, bhConfigSpkS, bhInjOK, stdinCapBytes, hdc, shortCiphertext, ratchetKeyAdmissible])
              (by simp [cfgMod, configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyAdmissible])
              (fun _ => by simp [smModSch, sessionSchemeFixedSpk, params_receive_nil])
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx (.inl (.inr (.A, b0 :: bs))) rfl]
            simp only [hdb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, bhPackSmResp]
            have hfind := cliAdapterTrans_find?_B_whisper ctx.h_tr (b0 :: bs) (List.cons_ne_nil _ _)
            refine cliAdapter_inject_coupled_gen
              (by
                have hs := congrArg Option.isSome hfind
                simp only [Option.isSome_map] at hs
                rw [ctx.h_win, show (ctx.gs_cli.inTransit Party.A.other (wireWhisper :: b0 :: bs)).isSome =
                    (ctx.gs_m.inTransit Party.A.other (b0 :: bs)).isSome from hs, ctx.hsafe,
                  show (cfgCli ℓ decT encT).injOK (wireWhisper :: b0 :: bs) = (cfgMod ℓ decT encT).injOK (b0 :: bs) by
                    simp only [cfgCli, cfgMod, bhConfigSpkS, bhInjOK, decide_eq_true hcap, hdc, hshort, Bool.true_and,
                      beq_self_eq_true, ↓reduceIte, configRefuseEarlyBobCorr, configR1OnCurve]])
              (fun _ => rfl) (ctx.htriv_eq Party.A.other)
              (by
                simp only [cliAliceAdapterUpdate, ctx.hds_same, ctx.he2e_same]
                exact ⟨trivial, ctx.hR, hRem⟩)
              (by
                simp only [cliAliceAdapterUpdate, ctx.hds_same, ctx.he2e_same]
                exact ⟨trivial, ctx.hR, hRem⟩)
              (fun _ => by
                simp only [cliAliceAdapterUpdate]
                refine ⟨trivial,
                  ctx.updateSameAd _ _ ctx.im ctx.im_e2e
                    (cliAdapterInstRel_set_win (cliAdapterInstRel_mono_q_rem ctx.hInstRel (Nat.sub_le _ 1))
                      ctx.hgs_cli ctx.hgs_m),
                  cliAdapterDrvRemoteIdInv_update_inst hRem i _ _ _ _ fun _ hgs₁ hnc => ?_⟩
                cases hgs₁
                exact hInstRem ctx.gs_m ctx.hgs_m hnc)
              fun rc => ?_
            rcases cliAdapter_alice_whisper_recv hCli ctx hRem (hq_pos ctx.hi_cli) (b0 :: bs) rc hc32 hcap with
              h | ⟨g', t', i', m', h1, h2, hupd⟩
            · exact Or.inl h
            · refine Or.inr ⟨_, g', t', i', m', h1, h2, fun htr => ?_⟩
              have hBacc : ctx.im.bobAccepted = true := by
                by_contra hn
                have hn' : (!ctx.im.bobAccepted) = true := by simpa using hn
                have h' := htr
                simp [SM.GameState.trivial, ctx.h_tL0 hn', SM.healedBy] at h'
                exact absurd (ctx.h_cpA0 hn' _ h') (by simp)
              obtain ⟨hRel', hRem'⟩ := hupd ⟨Party.A.other, t', i'⟩ hBacc
              simp only [cliAliceAdapterUpdate]
              exact ⟨trivial, hRel', hRem'⟩
        · obtain ⟨_, hhead⟩ := bhDecodePreKeyMsgE_eq_some_imp hdb
          rcases body with _ | ⟨b0, bs⟩
          · simp at hhead
          obtain rfl : b0 = wirePrekey := Option.some.inj hhead
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          rw [bhE2EStepLocalSm_clean_nonBob_run X W qep decT encT ctx
            (.inl (.inr (.A, wireWhisper :: wirePrekey :: bs))) rfl]
          simp only [bhDecodePreKeyMsgE_wireWhisper, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            bind_assoc, pure_bind, bhPackSmResp]
          exact hDualRej (wirePrekey :: bs) (wirePrekey :: bs) (cliAliceAdapterUpdate σ_ad i) rfl rfl hc32 hcap
            (cliAdapterTrans_find?_B_none ctx.h_tr _ (List.cons_ne_nil _ _) fun _ h =>
              Or.inr (by
                obtain ⟨-, rfl⟩ := List.cons.inj h
                rw [hdb]
                rfl))
            (by simp only [cfgCli, bhConfigSpkS, bhInjOK, decide_eq_true hcap, hdc, hshort, Bool.true_and,
              beq_self_eq_true, ↓reduceIte, ratchetKeyOnCurve_wirePrekey_cons])
            (by simp only [cfgMod, configRefuseEarlyBobCorr, configR1OnCurve, ratchetKeyOnCurve_wireWhisper_cons])
            (fun _ => by simp [smModSch, sessionSchemeFixedSpk, params_receive_wirePrekey_cons])
      · have hinj : (cfgCli ℓ decT encT).injOK (wireWhisper :: body) = false :=
          Bool.eq_false_iff.mpr fun h => hcs (by
            unfold cfgCli bhConfigSpkS bhInjOK at h
            dsimp only at h
            exact (Bool.and_eq_true_iff.mp h).1)
        simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ↓reduceIte]
        exact hcli_noop (wireWhisper :: body) hinj
    · have htb : (t == wireWhisper) = false := by simpa using ht
      simp only [htb, Bool.false_eq_true, ↓reduceIte]
      by_cases htp : (t == wirePrekey) = true
      · simp only [show ((t :: body).head? == some wirePrekey) = true by simp [beq_iff_eq.mp htp], ↓reduceIte]
        exact cliAdapterStepCoupledRem_ret _ _ _ _ _ ctx.hR hRem
      · have htpf : (t == wirePrekey) = false := by simpa using htp
        simp only [show ((t :: body).head? == some wirePrekey) = false by simpa using htpf,
          Bool.false_eq_true, ↓reduceIte]
        exact hcli_noop (t :: body) (by simp [cfgCli, bhConfigSpkS, bhInjOK,
          bhDecodePreKeyMsgE_head_ne t body (by simpa using htpf), htb, htpf])

theorem cliDrvSM_adapter_coupling_ij_A (hCli : CliSpecPqxdh run X W)
    (hRel : CliAdapterDrvRel S ℓ X W b qStart qs_rem st_cli ds_cli σ_ad σ_e2e)
    (hRem : CliAdapterDrvRemoteIdInv S ℓ ds_cli σ_e2e) (i : ℕ) (c : Bytes)
    (hq_pos : i < ds_cli.bhInsts.length → 0 < qs_rem i) :
    cliAdapterStepCoupled X W b qStart (Function.update qs_rem i (qs_rem i - 1))
      (((cliDrvSM S ℓ run W qep decT encT ext ⟨i, .inl (.inr (.A, c))⟩).run ds_cli).run st_cli)
      (((cliComposedAdapterImplWith (modelPrims X W) ki W.C W.Q.K qep decT encT (.inr ⟨i, .inl (.inr (.A,
        c))⟩)).run σ_ad).run σ_e2e) :=
  (cliDrvSM_adapter_couplingRem_ij_A run X W qep decT encT ext ki hCli hRel hRem i c hq_pos).toStepCoupled

end AliceRecvAndInject

end CryptoVerification.E2E
