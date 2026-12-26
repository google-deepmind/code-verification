/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import Computational.Tests.NonVacuity.UnboundedWins.ComposedAttack
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.CliKemFailCoupling
import Computational.Proofs.LibsignalCli.CliPqAdapterCoupling
import Computational.Proofs.LibsignalCli.CliPqAdapterSmStep
import Computational.Proofs.LibsignalCli.CliPqBadKemBound
import Computational.Proofs.LibsignalCli.CliPqKeyIndStep
import Computational.Proofs.LibsignalCli.CliPqRetainedDirEq
import Computational.Proofs.LibsignalCli.CliPqStartStep
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.Bias
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
import Computational.Proofs.LibsignalCli.Oom.Transfer
import Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256

/-!
# Unbounded-Adversary Non-Vacuity for Theorem 2 (`CliAdvantage` / `CliSecureStandardModel`)

**Checked by Lean.** Strictly `0`-TCB (`Computational/Tests/NonVacuity/`). Quantified over any
`elf : ElfImage` satisfying `CliPqxdhElfCorrect elf` (obeying the L4 decoupling guard: zero
transitive import of `CliElf`, `Main`, or `ElfHeadlinePq`).

Proves that a 5-query honest-send-coin adversary `cliEpoch1Adv` (`initPrin 0`, `genSPK 0 0`,
`initiateNoOPK 0 0 bnd`, `startDR (.sendNoOPK 0 0)`, `chall 0 (.A, plain0 ℓ, plain1 ℓ, none)`)
wins the live `keygen`-backed `libsignal-cli` multi-session experiment `CliAdvantage elf d A`
(used by `CliSecureStandardModel` and `CliSecureRandomOracleHkdf`) with distinguishing advantage at
least:

```
1 - (2 * δ_kem + 2 * kemDecapsFailureTermActive d.setup 3 δ_kem + 2 * SampleNttDivergenceProb elf d A)
```

where `δ_kem = ε_kyber + 2^-112`. The proof transports the 5-query epoch-1 model attack from
`ComposedAttack.bhE2EModelExp_epoch1_bias` backward across:
1. the exact `L_bh` + `wkgAdv` simulation equivalence on `cliEpoch1Adv` (both outer tag-3
   `PreKeySignalMessage` wrappings cancel via `bhDecodePreKeyMsgE_wirePrekey`, and the unused
   `randRegId` coin draw integrates out via `evalDist_bind_const`),
2. `CliPqAdapterCoupling.cliPqExp_boolDist_le_badKem` + `CliPqBadKemBound.two_mul_cliBadKemProb_modelPrims_le_kemCorrTermActive`
   (at `q_on = 3`),
3. `CliPqRetainedDirEq.cliPqxdhAdvantage_eq_proj` + `DirBridgeHopA3.hopA_keygen_to_projCoinLogged`,
4. `KeygenPatchRun.cliPqxdhExpFlaggedWithKeygen_agree` (in reverse via `Measure.boolDist_comm`).
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec MeasureTheory

namespace CryptoVerification.Tests.NonVacuity.UnboundedWins.CliAttack

open Arm64.Process (ElfImage)
open CryptoGames CryptoGames.LibsignalSM Ratchet.LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM CKA
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Abstract
open CryptoVerification.LibsignalCli.Readable (
  CliAdvantage KeygenDeployment SampleNttDivergenceProb
)
open CryptoVerification.SignalSession (
  CliPqxdhElfCorrect CliReachesSampleNttStuckKeygen CliRun CliSpecPqxdh CliSpecPqxdhKeygen
  cliRun realPEParams realPEParamsWithKeygen
)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  WkgState bv256LowU32 guardPromoteWkg shiftBundleDown shiftBundleUp shiftHdrUp
  stepWkgMirrorNonInit translateKeyIndQDown translateKeyIndRUp wkgAdv wkgAdv_perInstanceBounded
  wkgHandle wkgLiftUnif wkgWithInst
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3 (hopA_keygen_to_projCoinLogged)
open Computational.Proofs.LibsignalCli.CliKemFailCoupling (
  cliPqxdhExpFlagged_sendTapes_eq_projCoinLogged
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  cliPqExpProjCoinLogged sendTapesOfInputs
)
open Computational.Proofs.LibsignalCli.Oom.Faithful (cli_pq_exp_b_faithful_proof)
open Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun (
  cliPqxdhExpFlaggedWithKeygen_agree cliPqxdhExpFlaggedWithKeygen_faithful
  cliSpecDirReadEquiv_patchRunWithKeygen cliSpecPq_patchRunWithKeygen
  cliSpecPqxdhKeygen_patchRunWithKeygen patchRunWithKeygen patchRunWithKeygen_eq_of_not
)
open Computational.Proofs.LibsignalCli.Oom.Bias (boolBias_le_add_two_mul_of_boolDist_le)
open Computational.Proofs.LibsignalCli.Oom.Transfer (boolDist_fst_le_prEvent_of_agree)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519DecT_x25519EncT x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey
  x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses (
  encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
)
open CryptoVerification.Tests.NonVacuity.UnboundedWins.ProbHelpers
open CryptoVerification.Tests.NonVacuity.UnboundedWins.SessionAttack
open CryptoVerification.Tests.NonVacuity.UnboundedWins.ComposedAttack

/-! ## 5-query epoch-1 CLI adversary and query/honest-coin proofs -/

/-- 5-query epoch-1 unbounded adversary against the live `keygen`-backed CLI game
(`cliGameSpec S ℓ (BitVec 512)`): creates a self-session on principal `0`, calls
`chall 0 (.A, plain0 ℓ, plain1 ℓ, none)`, strips the canonical tag-3 `PreKeySignalMessage` wrapper
via `bhDecodePreKeyMsgE`, and runs `recoverEpoch1Bit` on the inner `SignalMessage`. -/
noncomputable def cliEpoch1Adv (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    CliGameAdversary S ℓ (BitVec 512) :=
  ⟨do
    let u0 : Fin S.N_id := ⟨0, hNid⟩
    let j0 : Fin S.N_recv := ⟨0, hNrecv⟩
    let i0 : Fin S.N_send_no_opk := ⟨0, hNsend⟩
    let r1 ← query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inr (.initPrin u0))))
    match r1 with
    | .initPrinResp ik0 _ =>
      let r2 ← query (spec := cliGameSpec S ℓ (BitVec 512)) (.inl (.inl (.inr (.genSPK u0 j0))))
      match r2 with
      | .bundleResp bnd =>
        let r3 ← query (spec := cliGameSpec S ℓ (BitVec 512))
          (.inl (.inl (.inr (.initiateNoOPK u0 i0 bnd))))
        match r3 with
        | .hdrResp hdr =>
          let r4 ← query (spec := cliGameSpec S ℓ (BitVec 512))
            (.inl (.inr (.startDR (.sendNoOPK u0 i0))))
          match r4 with
          | some 0 =>
            let w1? ← query (spec := cliGameSpec S ℓ (BitVec 512))
              (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩)
            let c1? := w1?.bind fun w1 => (bhDecodePreKeyMsgE w1).map PreKeyMessageFields.inner
            return recoverEpoch1Bit keygenPrimitives realPEParams.C realPEParams.Q.K
              x25519Dh x25519EncT ℓ ik0 bnd hdr c1?
          | _ => return false
        | _ => return false
      | _ => return false
    | _ => return false⟩

private theorem simulateQ_direct_query {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp

private theorem simulateQ_liftM_query {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (liftM (OracleSpec.query (spec := spec) q)) = impl q := by
  simp

private theorem run_monadLift_stateT {S α : Type} (m : ProbComp α) (s : S) :
    (monadLift m : StateT S ProbComp α).run s = m >>= fun a => pure (a, s) := rfl

private theorem isQueryBoundP_direct_query_bind {ι : Type} {spec : OracleSpec ι} {α : Type}
    (q : spec.Domain) (cont : spec.Range q → OracleComp spec α)
    (P_q : spec.Domain → Prop) [DecidablePred P_q] (n : ℕ) :
    (query (spec := spec) q >>= cont).IsQueryBoundP P_q n ↔
      (¬ P_q q ∨ 0 < n) ∧ ∀ u, (cont u).IsQueryBoundP P_q (if P_q q then n - 1 else n) :=
  isQueryBoundP_query_bind_iff P_q q cont n

private theorem isQueryBoundP_step_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P_q : spec.Domain → Prop} [DecidablePred P_q]
    (q : spec.Domain) (cont : spec.Range q → OracleComp spec α)
    (n m : ℕ) (_h0 : ¬ P_q q → n = 0) (h1 : P_q q → 1 ≤ n)
    (hcont : ∀ u, (cont u).IsQueryBoundP P_q m) :
    (query (spec := spec) q >>= cont).IsQueryBoundP P_q (n + m) := by
  rw [isQueryBoundP_direct_query_bind]
  by_cases hq : P_q q
  · have hn := h1 hq
    refine ⟨Or.inr (by omega), fun u => ?_⟩
    simp only [hq, ↓reduceIte]
    exact (hcont u).mono (by omega)
  · refine ⟨Or.inl hq, fun u => ?_⟩
    simp only [hq, ↓reduceIte]
    exact (hcont u).mono (by omega)

/-- `cliEpoch1Adv` satisfies `CliGameAdversaryPerInstanceBounded` for any budget with
`3 ≤ b.q_total`, `3 ≤ b.q_on`, `1 ≤ qStart`, and `1 ≤ qs 0`. -/
theorem cliEpoch1Adv_bounded (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqTot : 3 ≤ b.q_total) (hqOn : 3 ≤ b.q_on) (hqStart : 1 ≤ qStart) (hqs0 : 1 ≤ qs 0) :
    CliGameAdversaryPerInstanceBounded
      (cliEpoch1Adv S ℓ hNid hNrecv hNsend) b qStart qs := by
  have hSendTot : 1 ≤ S.N_send_tot := by
    unfold SignalPqxdh.Setup.N_send_tot SignalPqxdh.Setup.N_send_no_opk_tot
    have hmul : 1 ≤ S.N_id * S.N_send_no_opk := Nat.mul_pos hNid hNsend
    omega
  have hSumQs : 1 ≤ ∑ k ∈ Finset.range qStart, qs k := by
    have hmem : 0 ∈ Finset.range qStart := Finset.mem_range.mpr hqStart
    exact hqs0.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have hStep : ∀ (P_q : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred P_q]
      (n1 n2 n3 n4 n5 : ℕ)
      (h1 : ¬ P_q (.inl (.inl (.inr (.initPrin ⟨0, hNid⟩)))) → n1 = 0)
      (h2 : ¬ P_q (.inl (.inl (.inr (.genSPK ⟨0, hNid⟩ ⟨0, hNrecv⟩)))) → n2 = 0)
      (h3 : ∀ bnd, ¬ P_q (.inl (.inl (.inr (.initiateNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩ bnd)))) → n3 = 0)
      (h4 : ¬ P_q (.inl (.inr (.startDR (.sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩)))) → n4 = 0)
      (h5 : ¬ P_q (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩) → n5 = 0)
      (h1' : P_q (.inl (.inl (.inr (.initPrin ⟨0, hNid⟩)))) → 1 ≤ n1)
      (h2' : P_q (.inl (.inl (.inr (.genSPK ⟨0, hNid⟩ ⟨0, hNrecv⟩)))) → 1 ≤ n2)
      (h3' : ∀ bnd, P_q (.inl (.inl (.inr (.initiateNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩ bnd)))) → 1 ≤ n3)
      (h4' : P_q (.inl (.inr (.startDR (.sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩)))) → 1 ≤ n4)
      (h5' : P_q (.inr ⟨0, .inl (.inl (.inl (.inr (.A, plain0 ℓ, plain1 ℓ, none))))⟩) → 1 ≤ n5),
      (cliEpoch1Adv S ℓ hNid hNrecv hNsend).run.IsQueryBoundP P_q
        (n1 + n2 + n3 + n4 + n5) := by
    intro P_q _ n1 n2 n3 n4 n5 h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
    rw [show n1 + n2 + n3 + n4 + n5 = n1 + (n2 + (n3 + (n4 + (n5 + 0)))) by omega]
    unfold cliEpoch1Adv
    dsimp only
    refine isQueryBoundP_step_add _ _ n1 _ h1 h1' fun r1 => ?_
    cases r1 with
    | initPrinResp _ _ =>
      dsimp only
      refine isQueryBoundP_step_add _ _ n2 _ h2 h2' fun r2 => ?_
      cases r2 with
      | bundleResp bnd =>
        dsimp only
        refine isQueryBoundP_step_add _ _ n3 _ (h3 bnd) (h3' bnd) fun r3 => ?_
        cases r3 with
        | hdrResp hdr =>
          dsimp only
          refine isQueryBoundP_step_add _ _ n4 _ h4 h4' fun r4 => ?_
          cases r4 with
          | none => simp
          | some idx =>
            cases idx with
            | succ _ => simp
            | zero =>
              refine isQueryBoundP_step_add _ _ n5 _ h5 h5' fun _ => by simp
        | _ => simp
      | _ => simp
    | _ => simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hStep _ 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 0 0 1 0 0 (fun _ => rfl) (fun _ => rfl) (by simp) (fun _ => rfl)
      (fun _ => rfl) (by simp) (by simp) (fun _ _ => le_rfl) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 1 1 1 0 0 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 1 1 1 0 0 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (by simp) (by simp)).mono (by omega)
  · exact (hStep _ 0 0 0 1 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (by simp) (fun _ => rfl)
      (by simp) (by simp) (by simp) (fun _ => le_rfl) (by simp)).mono (by omega)
  · exact (hStep _ 0 0 0 0 1 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (by simp)
      (by simp) (by simp) (by simp) (by simp) (fun _ => le_rfl)).mono (by omega)
  · exact (hStep _ 0 0 0 1 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (by simp) (fun _ => rfl)
      (by simp) (by simp) (by simp) (fun _ => le_rfl) (by simp)).mono (by omega)
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact (hStep _ 0 0 0 0 1 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
        (by simp [bhIsInstQueryWithSpqr]) (by simp [bhIsInstQueryWithSpqr])
        (by simp [bhIsInstQueryWithSpqr]) (by simp [bhIsInstQueryWithSpqr])
        (by simp [bhIsInstQueryWithSpqr]) (fun _ => le_rfl)).mono (by omega)
    · have hne : (0 == k) = false := beq_false_of_ne (Ne.symm hk0)
      exact (hStep _ 0 0 0 0 0 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (by simp [bhIsInstQueryWithSpqr]) (by simp [bhIsInstQueryWithSpqr])
        (by simp [bhIsInstQueryWithSpqr]) (by simp [bhIsInstQueryWithSpqr])
        (by simp [bhIsInstQueryWithSpqr, hne])).mono (by omega)

/-- `cliEpoch1Adv` uses honest uniform SPQR send coins (`CliHonestSendCoins`). -/
theorem cliEpoch1Adv_honest (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    CliHonestSendCoins (cliEpoch1Adv S ℓ hNid hNrecv hNsend) := by
  unfold CliHonestSendCoins ComposedHonestSendCoins cliEpoch1Adv
  dsimp only
  rw [isQueryBoundP_direct_query_bind]
  refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r1 => ?_⟩
  cases r1 with
  | initPrinResp _ _ =>
    simp only [Nat.zero_sub, ite_self]
    rw [isQueryBoundP_direct_query_bind]
    refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r2 => ?_⟩
    cases r2 with
    | bundleResp _ =>
      simp only [Nat.zero_sub, ite_self]
      rw [isQueryBoundP_direct_query_bind]
      refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r3 => ?_⟩
      cases r3 with
      | hdrResp _ =>
        simp only [Nat.zero_sub, ite_self]
        rw [isQueryBoundP_direct_query_bind]
        refine ⟨Or.inl (by simp [composedChoosesCoins]), fun r4 => ?_⟩
        cases r4 with
        | none => simp
        | some idx =>
          cases idx with
          | succ _ => simp
          | zero =>
            simp only [Nat.zero_sub, ite_self]
            rw [isQueryBoundP_direct_query_bind]
            exact ⟨Or.inl (by simp [composedChoosesCoins]), fun _ => by simp⟩
      | _ => simp
    | _ => simp
  | _ => simp

/-! ## Exact `L_bh ∘ wkgAdv` equivalence to `epoch1TargetAdv` -/

private theorem shiftBundleDown_shiftBundleUp (b : SignalPqxdh.PreKeyBundleInput) :
    shiftBundleDown (shiftBundleUp b) = b := by
  cases b with
  | mk ikB spkId spkB spkSig opkB? pqspkId pqspkB pqspkSig =>
    unfold shiftBundleDown shiftBundleUp
    cases opkB? with
    | none => simp
    | some p => simp

private theorem realPEParamsWithKeygen_toUnreachedPrims_eq :
    realPEParamsWithKeygen.toUnreachedPrims realMathOracles =
      realUnreachedPrims _root_.CryptoGames.MLKEM.kyber1024KemKeyGen := rfl

private theorem keygenPrimitives_eq :
    keygenPrimitives =
      modelPrims (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams := rfl

private theorem bhShallowAdapterImpl_inl {S : SignalPqxdh.Setup} {ℓ : ℕ} (n : ℕ) :
    bhShallowAdapterImpl S ℓ (BitVec 512) (.inl n) =
      StateT.mk fun σ =>
        liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl n)) >>=
          pure ∘ fun a => (a, σ) := rfl

private theorem bhShallowAdapterImpl_inr {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (t : (bhGameSpec S ℓ (BitVec 512)).Domain) :
    bhShallowAdapterImpl S ℓ (BitVec 512) (.inr t) =
      StateT.mk fun σ => bhShallowAdapterGameStep t σ := rfl

private theorem cliE2EDrvImplWith_inl {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (n : ℕ) :
    cliE2EDrvImplWith P ki C K qep decT encT (.inl n) =
      (liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) :
        StateT (BHE2EDrvState S ℓ) ProbComp (Fin (n + 1))) := rfl

private theorem wkgHandle_initPrin {S : SignalPqxdh.Setup} {ℓ qStart : ℕ} (u : Fin S.N_id) :
    wkgHandle S ℓ qStart (.inl (.inl (.inr (.initPrin u)))) = (do
      let kr ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
        (.inl (.inl (.inr (.initPrin u)))))
      match kr with
      | .initPrinResp ikPk ikSignPk =>
          let r256 ← StateT.lift (wkgLiftUnif (S := S) (ℓ := ℓ) ($ᵗ BitVec 256 : ProbComp (BitVec 256)))
          let randReg := bv256LowU32 r256
          modify fun σ => { σ with prins := (u, ikPk, randReg) :: σ.prins }
          return .initPrinResp ikPk ikSignPk
      | _ => return translateKeyIndRUp kr) := rfl

private theorem wkgHandle_genSPK {S : SignalPqxdh.Setup} {ℓ qStart : ℕ}
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    wkgHandle S ℓ qStart (.inl (.inl (.inr (.genSPK u j)))) = (do
      let kq0 := translateKeyIndQDown (.genSPK u j)
      let kr0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
        (.inl (.inl (.inr kq0))))
      modify fun σ => stepWkgMirrorNonInit σ kq0 kr0
      return translateKeyIndRUp kr0) := rfl

private theorem wkgHandle_initiateNoOPK {S : SignalPqxdh.Setup} {ℓ qStart : ℕ}
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bnd : SignalPqxdh.PreKeyBundleInput) :
    wkgHandle S ℓ qStart (.inl (.inl (.inr (.initiateNoOPK u i bnd)))) = (do
      let kq0 := translateKeyIndQDown (.initiateNoOPK u i bnd)
      let kr0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
        (.inl (.inl (.inr kq0))))
      modify fun σ => stepWkgMirrorNonInit σ kq0 kr0
      return translateKeyIndRUp kr0) := rfl

private theorem wkgHandle_startDR {S : SignalPqxdh.Setup} {ℓ qStart : ℕ}
    (sid : SignalPqxdh.SessionId S) :
    wkgHandle S ℓ qStart (.inl (.inr (.startDR sid))) = (do
      let optIdx ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
        (.inl (.inr (.startDR sid))))
      match optIdx with
      | none => return none
      | some idx =>
          let σ ← get
          match guardPromoteWkg σ sid with
          | none => return some idx
          | some im =>
              set { σ with insts := fun j => if j = idx then some im else σ.insts j }
              return some idx) := rfl

private theorem wkgHandle_chall {S : SignalPqxdh.Setup} {ℓ qStart i : ℕ}
    (p : Party) (m0 m1 : Plain ℓ) (r : Option (BitVec 512)) :
    wkgHandle S ℓ qStart (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩) =
      wkgWithInst qStart i (none : Option Bytes) (fun _ im => do
        let optC0 ← StateT.lift (query (spec := cliGameSpec S ℓ (BitVec 512))
          (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, r))))⟩))
        match optC0 with
        | none => return none
        | some c0 =>
            if p == .B || im.aliceAcked then return some c0
            else
              match bhDecodePreKeyMsgE c0 with
              | some msg0 =>
                  return some (wirePrekey ::
                    (bhExpectedPreKeyMsg im.randRegIdA im.hdr1 msg0.inner).bytes)
              | none => return some c0) := rfl

private theorem simulateQ_adapter_wkgLiftUnif {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (f : QueryImpl (cliGameSpec S ℓ (BitVec 512)) (OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512))))
    (hf : ∀ n, f (.inl (.inl (.inl n))) = query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) (.inl n))
    (mx : ProbComp α) (σ_ad : CliAdapterState S) :
    (simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512))
      (simulateQ f (wkgLiftUnif (S := S) (ℓ := ℓ) mx))).run σ_ad =
    (fun x => (x, σ_ad)) <$> bhLiftP (G := bhTargetGameSpec S ℓ (BitVec 512)) mx := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simp [wkgLiftUnif, bhLiftP, simulateQ_pure]
  | query_bind n cont ih =>
    simp only [wkgLiftUnif, bhLiftP, simulateQ_bind, simulateQ_spec_query, simulateQ_direct_query,
      hf, bhShallowAdapterImpl_inl, bhFwdU, StateT.run_bind, StateT.run_mk, bind_assoc,
      map_eq_bind_pure_comp]
    refine bind_congr fun u => ?_
    simpa [wkgLiftUnif, bhLiftP, map_eq_bind_pure_comp] using ih u

private theorem simulateQ_e2e_bhLiftP {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt α : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mx : ProbComp α) (σ : BHE2EDrvState S ℓ) :
    (simulateQ (cliE2EDrvImplWith P ki C K qep decT encT)
      (bhLiftP (G := bhTargetGameSpec S ℓ (BitVec 512)) mx)).run σ =
    (fun x => (x, σ)) <$> mx := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simp [bhLiftP, simulateQ_pure]
  | query_bind n cont ih =>
    simp only [bhLiftP, bhFwdU, simulateQ_bind, simulateQ_spec_query, simulateQ_direct_query,
      cliE2EDrvImplWith_inl, StateT.run_bind, run_monadLift_stateT, bind_assoc, pure_bind,
      map_eq_bind_pure_comp]
    refine bind_congr fun u => ?_
    simpa [bhLiftP, map_eq_bind_pure_comp] using ih u

private theorem recoverEpoch1Bit_empty {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (ik0 : SignalPqxdh.Bytes) (bnd : SignalPqxdh.PreKeyBundleInput)
    (hdr : SignalPqxdh.HandshakeHdr) :
    recoverEpoch1Bit P C K Dh encT ℓ ik0 bnd hdr (some []) = false := by
  unfold recoverEpoch1Bit
  have hTry : (SignalMessage.tryFrom protoSignalCodec []).isOk = false := rfl
  dsimp only
  cases P.kemDecaps (bestKemSk P bnd.pqspkB) hdr.kemCt with
  | none => rfl
  | some ss =>
    cases h : SignalMessage.tryFrom protoSignalCodec [] with
    | error _ => rfl
    | ok m => rw [h] at hTry; cases hTry

private theorem recoverEpoch1Bit_shift {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (ik0 : SignalPqxdh.Bytes) (bnd : SignalPqxdh.PreKeyBundleInput)
    (hdr : SignalPqxdh.HandshakeHdr) (c1? : Option Bytes) :
    recoverEpoch1Bit P C K Dh encT ℓ ik0 (shiftBundleUp bnd) (shiftHdrUp hdr) c1? =
      recoverEpoch1Bit P C K Dh encT ℓ ik0 bnd hdr c1? := rfl

/-- Running `(L_bh x25519DecT x25519EncT).eval (cliGameAdversaryReassoc (wkgAdv S ℓ 1 cliEpoch1Adv))`
inside `cliE2EExpWithKi true` has the **exact same** output distribution as running
`epoch1TargetAdv` inside `bhE2EModelExp`. -/
private theorem cliE2EExpWithKi_wkg_epoch1_eq
    (S : SignalPqxdh.Setup) (ℓ qep : ℕ)
    (hNid : 1 ≤ S.N_id) (hNrecv : 1 ≤ S.N_recv) (hNsend : 1 ≤ S.N_send_no_opk) :
    let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
    let P := keygenPrimitives
    let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
    let A := cliEpoch1Adv S ℓ hNid hNrecv hNsend
    let B_A := (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
      (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ 1 A)) ()
    𝒟[cliE2EExpWithKi true S P ki realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT B_A] =
      𝒟[bhE2EModelExp P ki realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT
          (epoch1TargetAdv S X realPEParams x25519Dh x25519EncT ℓ hNid hNrecv hNsend)] := by
  intro X P ki A B_A
  let e2eImpl := cliE2EDrvImplWith (ℓ := ℓ) P ki realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT
  have hImplEq : bhE2EDrvImplWith P ki realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT =
      e2eImpl := rfl
  unfold cliE2EExpWithKi bhE2EModelExp
  rw [hImplEq]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool : ProbComp Bool) _ _ fun b _ => ?_
  let σ0 : BHE2EDrvState S ℓ := { b := b, st := SignalPqxdh.KeyIndState.empty S true }
  let u0 : Fin S.N_id := ⟨0, hNid⟩
  let j0 : Fin S.N_recv := ⟨0, hNrecv⟩
  let i0 : Fin S.N_send_no_opk := ⟨0, hNsend⟩
  let cont : Bool × BHE2EDrvState S ℓ → ProbComp Bool := fun ⟨b', σ⟩ =>
    if !allTestedSessionsFresh P σ.st then $ᵗ Bool else pure (b' == b || bhE2EDrvWon σ b)
  change 𝒟[(simulateQ e2eImpl B_A).run σ0 >>= cont] =
    𝒟[(simulateQ e2eImpl (epoch1TargetAdv S X realPEParams x25519Dh x25519EncT ℓ hNid hNrecv hNsend)).run σ0 >>= cont]
  dsimp only [B_A, L_bh, BhShallowRed.eval, wkgAdv, cliGameAdversaryReassoc, A, cliEpoch1Adv]
  unfold epoch1TargetAdv selfSessionPrefixTarget
  simp only [simulateQ_bind, simulateQ_direct_query, simulateQ_liftM_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp,
    wkgHandle_initPrin, bhShallowAdapterImpl_inr, bhShallowAdapterGameStep, bhShallowQueryTarget,
    bhShallowStepMirrorGuard, StateT.run_mk, StateT.run_lift, cliAdapterInitState]
  -- Query 1: `initPrin u0` on `σ0`
  have hInit1 :
      (e2eImpl (.inr (.inl (.inl (.initPrin u0))))).run σ0 =
      SignalPqxdh.sampleScalar32 >>= fun secIKA0 =>
        let ik0 := P.x25519Base secIKA0
        let uEntry : SignalPqxdh.PrincipalEntry :=
          { secIKA0 := secIKA0, ikAPk := ik0, secIKAsign := secIKA0, ikSignPk := ik0,
            corrupted := false }
        pure (SignalPqxdh.KeyIndResponse.initPrinResp ik0 ik0,
          { prins := [(u0, ik0)],
            st := { (SignalPqxdh.KeyIndState.empty S true) with principals := [(0, uEntry)] },
            b := b }) := by
    simp [e2eImpl, cliE2EDrvImplWith, bhDrvKiQueryOk, bhKiRefusedByInstMeta, bhE2EMirror,
      bhBaseMirror, ki, SignalPqxdh.pqxdhKeyIndImpl1KeyReal, SignalPqxdh.KeyIndState.empty, σ0,
      u0, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, monadLift_self,
      pure_bind]
  rw [hInit1, bind_assoc, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support SignalPqxdh.sampleScalar32 _ _ fun secIKA0 _ => ?_
  set ik0 := P.x25519Base secIKA0
  set uEntry : SignalPqxdh.PrincipalEntry :=
    { secIKA0 := secIKA0, ikAPk := ik0, secIKAsign := secIKA0, ikSignPk := ik0, corrupted := false }
  set σ1 : BHE2EDrvState S ℓ :=
    { prins := [(u0, ik0)],
      st := { (SignalPqxdh.KeyIndState.empty S true) with principals := [(0, uEntry)] },
      b := b }
  simp only [pure_bind, simulateQ_bind, simulateQ_direct_query, simulateQ_liftM_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, bind_assoc, wkgHandle_genSPK, bhShallowAdapterImpl_inr,
    bhShallowAdapterGameStep, bhShallowQueryTarget, bhShallowStepMirrorGuard, StateT.run_mk,
    StateT.run_lift, StateT.run_modify, bhBaseMirror]
  rw [simulateQ_adapter_wkgLiftUnif _ (fun _ => rfl), simulateQ_map, StateT.run_map, bind_map_left,
    simulateQ_e2e_bhLiftP, bind_map_left]
  -- Show the body after `r256 ← $ᵗ BitVec 256` equals the RHS independently of `r256`!
  refine (OracleComp.evalDist_bind_congr_of_support ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
    (fun _ => _)
    fun r256 _ => ?_).trans (OracleComp.evalDist_bind_const ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _)
  -- Query 2: `genSPK u0 j0`
  simp only [translateKeyIndQDown]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨r2, σ2⟩ hr2 => ?_
  cases r2 with
  | bundleResp bnd0_raw =>
    -- Query 3: `initiateNoOPK u0 i0 bnd0` (via `shiftBundleDown_shiftBundleUp`)
    simp only [pure_bind, simulateQ_bind, simulateQ_direct_query, simulateQ_liftM_query,
      StateT.run_bind, bind_assoc, wkgHandle_initiateNoOPK, translateKeyIndQDown, translateKeyIndRUp,
      stepWkgMirrorNonInit, bhShallowAdapterImpl_inr, bhShallowAdapterGameStep, bhShallowQueryTarget,
      bhShallowStepMirrorGuard, bhBaseMirror, StateT.run_mk, StateT.run_lift, StateT.run_modify]
    generalize hbd : shiftBundleDown (shiftBundleUp bnd0_raw) = bnd0
    have hbd' : bnd0 = bnd0_raw := hbd.symm.trans (shiftBundleDown_shiftBundleUp bnd0_raw)
    clear hbd
    subst hbd'
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨r3, σ3⟩ hr3 => ?_
    cases r3 with
    | hdrResp hdr0 =>
      -- Query 4: `startDR (.sendNoOPK u0 i0)`
      simp only [pure_bind, simulateQ_bind, simulateQ_direct_query, simulateQ_liftM_query,
        StateT.run_bind, bind_assoc, wkgHandle_startDR,
        bhShallowAdapterImpl_inr, bhShallowAdapterGameStep, bhShallowQueryTarget, StateT.run_mk,
        StateT.run_lift]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨r4, σ4⟩ _ => ?_
      cases r4 with
      | none => simp [simulateQ_pure]
      | some idx =>
        cases idx with
        | succ _ =>
          cases (bhShallowStepMirrorGuard _).2 <;>
          · simp only [simulateQ_pure, StateT.run_pure, StateT.run_bind, StateT.run_get,
              pure_bind]
            cases guardPromoteWkg _ _ <;> simp [simulateQ_pure]
        | zero =>
          have hBnd : bnd0.ikB = ik0 ∧ bnd0.opkB? = none ∧
              bnd0.spkId = UInt32.ofNat 0 ∧ bnd0.pqspkId = UInt32.ofNat 0 := by
            change (SignalPqxdh.KeyIndResponse.bundleResp bnd0, σ2) ∈
              support ((e2eImpl (.inr (.inl (.inl (.genSPK u0 j0))))).run σ1) at hr2
            dsimp only [e2eImpl, cliE2EDrvImplWith] at hr2
            simp only [StateT.run_bind, StateT.run_get, pure_bind, bhDrvKiQueryOk,
              bhKiRefusedByInstMeta, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              run_monadLift_stateT, StateT.run_set, StateT.run_pure,
              MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr2
            obtain ⟨_, ⟨⟨kr, st'⟩, hkr, rfl⟩, hEq⟩ := hr2
            injection hEq with hkrEq _
            subst hkrEq
            change (SignalPqxdh.KeyIndResponse.bundleResp bnd0, st') ∈
              support ((SignalPqxdh.pqxdhKeyIndImpl false S P (.genSPK u0 j0)).run σ1.st) at hkr
            unfold SignalPqxdh.pqxdhKeyIndImpl at hkr
            simp only [StateT.run_bind, StateT.run_get, pure_bind, σ1, uEntry, u0, j0,
              SignalPqxdh.KeyIndState.empty, List.any_nil, Bool.false_eq_true, ↓reduceIte,
              List.find?_cons_of_pos, beq_self_eq_true, run_monadLift_stateT, StateT.run_set,
              StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
              Set.mem_singleton_iff] at hkr
            obtain ⟨_, _, _, _, _, _, _, _, hEq2⟩ := hkr
            injection hEq2 with hBndEq _
            cases hBndEq
            exact ⟨rfl, rfl, rfl, rfl⟩
          have hHdr : hdr0.spkId = bnd0.spkId ∧ hdr0.pqspkId = bnd0.pqspkId := by
            change (SignalPqxdh.KeyIndResponse.hdrResp hdr0, σ3) ∈
              support ((e2eImpl (.inr (.inl (.inl (.initiateNoOPK u0 i0 bnd0))))).run σ2) at hr3
            dsimp only [e2eImpl, cliE2EDrvImplWith] at hr3
            simp only [StateT.run_bind, StateT.run_get, pure_bind, bhKiRefusedByInstMeta,
              Bool.false_eq_true, ↓reduceIte] at hr3
            split_ifs at hr3
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr3; cases hr3
            · simp only [StateT.run_bind, run_monadLift_stateT, StateT.run_set, StateT.run_pure,
                pure_bind, MonadAttach.mem_support_bind, support_pure,
                Set.mem_singleton_iff] at hr3
              obtain ⟨_, ⟨⟨kr, st'⟩, hkr, rfl⟩, hEq⟩ := hr3
              injection hEq with hkrEq _
              subst hkrEq
              change (SignalPqxdh.KeyIndResponse.hdrResp hdr0, st') ∈
                support ((SignalPqxdh.pqxdhKeyIndImpl false S P (.initiateNoOPK u0 i0 bnd0)).run σ2.st) at hkr
              unfold SignalPqxdh.pqxdhKeyIndImpl SignalPqxdh.runKeyIndInitiate at hkr
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hBnd.2.1,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hkr
              split_ifs at hkr
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr; cases hkr
              · cases hfp : σ2.st.principals.find? (fun x => x.1 == u0.val) <;>
                  (simp only [hfp, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr; cases hkr)
              · cases hfp : σ2.st.principals.find? (fun x => x.1 == u0.val) with
                | none =>
                  simp only [hfp, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr; cases hkr
                | some p =>
                  simp only [hfp, StateT.run_bind, run_monadLift_stateT, StateT.run_pure,
                    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hkr
                  obtain ⟨_, _, _, _, hkr⟩ := hkr
                  cases hkr
              · cases hfp : σ2.st.principals.find? (fun x => x.1 == u0.val) with
                | none =>
                  simp only [hfp, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr; cases hkr
                | some p =>
                  simp only [hfp, StateT.run_bind, run_monadLift_stateT,
                    MonadAttach.mem_support_bind] at hkr
                  obtain ⟨ek, _, km, _, hkr⟩ := hkr
                  cases henc : P.kemEncaps bnd0.pqspkB km.1 with
                  | none =>
                    simp only [henc, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr; cases hkr
                  | some q =>
                    simp only [henc, StateT.run_bind, run_monadLift_stateT,
                      MonadAttach.mem_support_bind] at hkr
                    obtain ⟨_, _, hkr⟩ := hkr
                    cases hpk : SignalPqxdh.keyIndPartnerRandKey? P _ _ with
                    | some drKeyRand =>
                      rw [hpk] at hkr
                      simp only [StateT.run_bind, StateT.run_set, pure_bind] at hkr
                      cases hfh : SignalPqxdh.findHonestPrincipal P _ bnd0.ikB with
                      | none =>
                        rw [hfh] at hkr
                        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr; cases hkr
                      | some _ =>
                        rw [hfh] at hkr
                        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr
                        injection hkr with hkrEq _
                        cases hkrEq
                        exact ⟨rfl, rfl⟩
                    | none =>
                      rw [hpk] at hkr
                      simp only [StateT.run_bind, run_monadLift_stateT, StateT.run_set,
                        MonadAttach.mem_support_bind, pure_bind] at hkr
                      obtain ⟨_, _, hkr⟩ := hkr
                      cases hfh : SignalPqxdh.findHonestPrincipal P _ bnd0.ikB with
                      | none =>
                        rw [hfh] at hkr
                        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr; cases hkr
                      | some _ =>
                        rw [hfh] at hkr
                        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hkr
                        injection hkr with hkrEq _
                        cases hkrEq
                        exact ⟨rfl, rfl⟩
          have hWkgGuard :
              guardPromoteWkg
                { prins := [(u0, ik0, bv256LowU32 r256)],
                  bundles := [((u0, j0), (bnd0.spkB, bnd0.pqspkB))],
                  sends := [(.sendNoOPK u0 i0, bnd0, hdr0)] }
                (.sendNoOPK u0 i0) =
              some { randRegIdA := bv256LowU32 r256, randRegIdB := bv256LowU32 r256,
                     bobRemoteRegId := bv256LowU32 r256, hdr1 := shiftHdrUp hdr0,
                     origRegIdA := BitVec.ofNat 32 0, hdr0 := hdr0,
                     bobAcc := false, aliceAcked := false } := by
            simp [guardPromoteWkg, hBnd.1, hBnd.2.1, hHdr.1, hHdr.2, hBnd.2.2.1, hBnd.2.2.2,
              bhInitRegId, bhDrvSessionInitPrin?, u0, j0]
          have hAdGuard :
              (bhShallowStepMirrorGuard
                (.inr ({ prins := [(u0, ik0)],
                         bundles := [((u0, j0), (bnd0.spkB, bnd0.pqspkB))],
                         sends := [(.sendNoOPK u0 i0, bnd0, hdr0)] },
                       .sendNoOPK u0 i0))).2 =
              some { sid := .sendNoOPK u0 i0, u_resp := u0, hdr := hdr0, idB := bnd0.ikB,
                     bobRemoteRegId := BitVec.ofNat 32 0 } := by
            simp [bhShallowStepMirrorGuard, bhBaseOpkOk, hBnd.1, hBnd.2.1, hHdr.1, hHdr.2,
              hBnd.2.2.1, hBnd.2.2.2, bhInitRegId, bhDrvSessionInitPrin?, u0, j0]
          -- Query 5: `chall 0 (.A, plain0 ℓ, plain1 ℓ, none)`
          dsimp only [u0, j0, i0] at hWkgGuard hAdGuard
          simp only [hWkgGuard, hAdGuard, pure_bind, simulateQ_bind, simulateQ_direct_query,
            simulateQ_liftM_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
            wkgHandle_chall, wkgWithInst, bhShallowAdapterImpl_inr, bhShallowAdapterGameStep,
            bhShallowQueryTarget, StateT.run_mk, StateT.run_lift, StateT.run_get, StateT.run_set,
            ↓reduceIte, show (!(0 < 1)) = false by decide, show (Party.A == Party.B) = false from rfl,
            Bool.false_or, Bool.false_eq_true]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨optCt, σ5⟩ _ => ?_
          have hXP : modelPrims X realPEParams = keygenPrimitives := rfl
          cases optCt with
          | none =>
            simp only [Function.comp_apply, simulateQ_pure, StateT.run_pure, pure_bind,
              Option.bind_none, hXP, recoverEpoch1Bit_shift]
          | some ct =>
            simp only [simulateQ_pure, StateT.run_pure, pure_bind,
              show SM.partyEnc Party.A = false from rfl, Bool.false_eq_true, ↓reduceIte]
            cases ct with
            | nil =>
              have hEmpty : bhWrapSendOut
                  { sid := .sendNoOPK u0 i0, u_resp := u0, hdr := hdr0, idB := bnd0.ikB,
                    bobRemoteRegId := BitVec.ofNat 32 0 } .A [] = [] := rfl
              dsimp only [u0, i0] at hEmpty
              simp only [hEmpty, bhDecodePreKeyMsgE, bhDecodePreKeyMsgERaw, Function.comp_apply,
                simulateQ_pure, StateT.run_pure, pure_bind, Option.bind_some, Option.map_none,
                hXP, recoverEpoch1Bit_shift, recoverEpoch1Bit_empty]
              rfl
            | cons hd tl =>
              set instA : BHAdapterInstMeta S :=
                { sid := .sendNoOPK ⟨0, hNid⟩ ⟨0, hNsend⟩, u_resp := ⟨0, hNid⟩, hdr := hdr0,
                  idB := bnd0.ikB, bobRemoteRegId := BitVec.ofNat 32 0 }
              have hWrap : bhWrapSendOut instA .A (hd :: tl) =
                  wirePrekey :: (bhAlicePreKeyMsgE instA (hd :: tl)).bytes := rfl
              have hInner1 : (bhAlicePreKeyMsgE instA (hd :: tl)).inner = hd :: tl := rfl
              simp only [hWrap, bhDecodePreKeyMsgE_wirePrekey, hInner1, Function.comp_apply,
                simulateQ_pure, StateT.run_pure, pure_bind,
                show (bhExpectedPreKeyMsg (bv256LowU32 r256) (shiftHdrUp hdr0) (hd :: tl)).inner =
                  hd :: tl from rfl,
                Option.bind_some, Option.map_some, hXP, recoverEpoch1Bit_shift]
    | _ => simp [simulateQ_pure]
  | _ => simp [translateKeyIndRUp, simulateQ_pure]

/-! ## Reverse transfer & live Theorem 2 non-vacuity bound -/

/-- Reverse `KeygenPatchRun` advantage transfer: since `boolDist` is symmetric, the patched
runner `run₀`'s advantage is bounded by the live runner `run`'s advantage plus twice the bad-input
flag probability under `run`. -/
private theorem cliPqWithKeygenAdvantage_patched_le (S : SignalPqxdh.Setup)
    {run run₀ : CliRun} (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512))
    {bad : CryptoVerification.SignalSession.Inputs → Prop}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) :
    CliPqxdhWithKeygenAdvantage S run₀ M W l qep decT encT A ≤
      CliPqxdhWithKeygenAdvantage S run M W l qep decT encT A +
        2 * CliPqxdhWithKeygenFlagProb S run M W l qep decT encT A bad := by
  unfold CliPqxdhWithKeygenAdvantage CliPqxdhWithKeygenFlagProb
  rw [← cliPqxdhExpFlaggedWithKeygen_faithful S run M W l qep decT encT A,
      ← cliPqxdhExpFlaggedWithKeygen_faithful S run₀ M W l qep decT encT A]
  have hDist :
      𝒟[Prod.fst <$> cliPqxdhExpFlaggedWithKeygen S run₀ M W l qep decT encT A].boolDist
        𝒟[Prod.fst <$> cliPqxdhExpFlaggedWithKeygen S run M W l qep decT encT A] ≤
      Pr{let z ← cliPqxdhExpFlaggedWithKeygen S run M W l qep decT encT A}[∃ i ∈ z.2, bad i] := by
    rw [Measure.boolDist_comm]
    exact boolDist_fst_le_prEvent_of_agree _ _ (fun z => ∃ i ∈ z.2, bad i)
      (fun p => cliPqxdhExpFlaggedWithKeygen_agree S M W l qep decT encT A hrun p)
  exact boolBias_le_add_two_mul_of_boolDist_le _ _ _ hDist

/-- **Unbounded-adversary non-vacuity for Theorem 2a/2b (`CliSecureStandardModel` /
`CliSecureRandomOracleHkdf` / `CliAdvantage`).**
Quantified over any `elf : ElfImage` satisfying `CliPqxdhElfCorrect elf` (L4-decoupled: zero
import of `CliElf` or `Main`) and any `d : KeygenDeployment` with `1 ≤ d.setup.N_id`,
`1 ≤ d.setup.N_send_no_opk`, `0 < d.msgLen`, `1 ≤ d.maxEpochs`, `3 ≤ d.queries.b.q_total`,
`3 ≤ d.queries.b.q_on`, `1 ≤ d.queries.qStart`, `1 ≤ d.queries.qs 0`, and the statistical Kyber
premises from Theorem 2: there exists a 5-query honest-send-coin adversary `A` satisfying
`d.queries.BoundsKeygenCli A` and `CliHonestSendCoins A` with:

`1 - (2 * δ_kem + 2 * kemDecapsFailureTermActive d.setup 3 δ_kem + 2 * SampleNttDivergenceProb elf d A) ≤ CliAdvantage elf d A`
where `δ_kem = ε_kyber + 2^-112`. -/
theorem cliAdvantage_unbounded_attack (elf : ElfImage) (hElf : CliPqxdhElfCorrect elf)
    (d : KeygenDeployment)
    (hNid : 1 ≤ d.setup.N_id) (hNsend : 1 ≤ d.setup.N_send_no_opk)
    (hℓpos : 0 < d.msgLen) (hqep : 1 ≤ d.maxEpochs)
    (hqTot : 3 ≤ d.queries.b.q_total) (hqOn : 3 ≤ d.queries.b.q_on)
    (hqStart : 1 ≤ d.queries.qStart) (hqs0 : 1 ≤ d.queries.qs 0)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← SignalPqxdh.sampleKemKeyGen keygenPrimitives; pure (pk == targetPk)] {true}
        ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (ε_kyber : ℝ≥0∞) (hKyberNoise : SignalPqxdh.KyberNoiseGap ε_kyber) :
    let δ_kem := ε_kyber + 1 / (2 : ℝ≥0∞) ^ 112
    ∃ A : CliGameAdversary d.setup d.msgLen (BitVec 512),
      d.queries.BoundsKeygenCli A ∧
      CliHonestSendCoins A ∧
      1 - (2 * δ_kem + 2 * SignalPqxdh.Security.kemDecapsFailureTermActive d.setup 3 δ_kem +
            2 * SampleNttDivergenceProb elf d A) ≤
        CliAdvantage elf d A := by
  intro δ_kem
  have hNrecv : 1 ≤ d.setup.N_recv := by rw [d.hSetup.2.1]
  let A := cliEpoch1Adv d.setup d.msgLen hNid hNrecv hNsend
  refine ⟨A,
    cliEpoch1Adv_bounded d.setup d.msgLen hNid hNrecv hNsend d.queries.b d.queries.qStart
      d.queries.qs hqTot hqOn hqStart hqs0,
    cliEpoch1Adv_honest d.setup d.msgLen hNid hNrecv hNsend, ?_⟩
  -- Discharge primitive well-formedness, Kyber δ-correctness, and session group/KEM laws.
  obtain ⟨hValid, hDelta⟩ :=
    Computational.Proofs.Kyber1024Delta.HeadlineProof.kyber1024_kem_delta_correct_proof
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let P := keygenPrimitives
  have hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P := by
    change SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X realPEParams)
    dsimp only [X]
    rw [realPEParamsWithKeygen_toUnreachedPrims_eq]
    exact Computational.Proofs.LibsignalCli.ConcreteX25519Prims.cryptoWellFormedPrimitivesδ_realUnreachedPrims
      _root_.CryptoGames.MLKEM.kyber1024KemKeyGen hValid hKemColl
  have hKemBin : SignalPqxdh.KemDeltaCorrect P δ_kem := by
    change SignalPqxdh.KemDeltaCorrect (modelPrims X realPEParams) δ_kem
    dsimp only [X]
    rw [realPEParamsWithKeygen_toUnreachedPrims_eq]
    exact hDelta ε_kyber hKyberNoise
  have hGroupKem := Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge.realSessionGroupAndKemOK d.hMsgLen
  -- Construct the total patched runner `run₀` agreeing with `cliRun elf` off `SampleNTT` divergence.
  let run := cliRun elf
  let exc6 := CliReachesSampleNttStuckKeygen elf
  let run₀ := patchRunWithKeygen exc6 run X realPEParams
  obtain ⟨hSpec5, _hNoMatch, hKg, hDir⟩ := hElf X
  have hImp : ∀ i, CryptoVerification.SignalSession.CliReachesSampleNttStuck elf i → exc6 i :=
    fun _ h => Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas.cliReachesSampleNttStuck_imp_keygen h
  have hCli₀ : CliSpecPqxdh run₀ X realPEParams := cliSpecPq_patchRunWithKeygen hImp hSpec5
  have hKg₀ : CliSpecPqxdhKeygen run₀ realPEParams := cliSpecPqxdhKeygen_patchRunWithKeygen hKg
  have hDir₀ : Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase.CliSpecDirReadEquivTotal run₀ realPEParams :=
    cliSpecDirReadEquiv_patchRunWithKeygen hImp hSpec5 hDir
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := realPEParams.Q.K) rfl
  have hD : ∀ k x, realPEParams.C.D k (realPEParams.C.E k x) = x :=
    LibsignalBinary.UntrustedSpecs.Crypto.Aes256.aes256Dec_aes256Enc
  have hInjEncT : Function.Injective x25519EncT := fun x y hxy =>
    Option.some.inj ((x25519DecT_x25519EncT x).symm.trans (hxy ▸ x25519DecT_x25519EncT y))
  -- Step 1: Model-side epoch-1 bias lower bound (`1 - 2 * δ_kem ≤ bias(cliE2EExpWithKi ... B_A)`).
  let bSmall : SignalPqxdh.QueryBudget := ⟨0, 0, 3, 3⟩
  let A_wkg := wkgAdv d.setup d.msgLen 1 A
  let B_A := (L_bh (S := d.setup) (ℓ := d.msgLen) (PQC := BitVec 512) x25519DecT x25519EncT).eval
    (fun _ => cliGameAdversaryReassoc A_wkg) ()
  have hA_small : CliGameAdversaryPerInstanceBounded A bSmall 1 (fun _ => 1) :=
    cliEpoch1Adv_bounded d.setup d.msgLen hNid hNrecv hNsend bSmall 1 (fun _ => 1)
      le_rfl le_rfl le_rfl le_rfl
  have hAwkg_small : CliGameAdversaryPerInstanceBounded A_wkg bSmall 1 (fun _ => 1) :=
    wkgAdv_perInstanceBounded hA_small
  have hModelBias :
      1 - 2 * δ_kem ≤
        𝒟[cliE2EExpWithKi true d.setup P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal d.setup P)
            realPEParams.C realPEParams.Q.K d.msgLen d.maxEpochs x25519DecT x25519EncT B_A].boolBias := by
    rw [cliE2EExpWithKi_wkg_epoch1_eq d.setup d.msgLen d.maxEpochs hNid hNrecv hNsend]
    exact bhE2EModelExp_epoch1_bias d.setup X realPEParams x25519Dh x25519EncPt x25519EncT
      x25519DecT d.msgLen d.maxEpochs CryptoGames.RFC7748.x25519Delta δ_kem
      hP.toWellFormedPrimitivesδ hKemBin hGroupKem hNid hNrecv hNsend hℓpos hqep
  -- Step 2: Reverse adapter coupling (`cliE2EExpWithKi` → `CliPqxdhAdvantageProj run₀ A_wkg`).
  have hKeyInd : CliKeyIndStepBridgeProp d.setup d.msgLen X realPEParams d.maxEpochs x25519DecT x25519EncT :=
    cliKeyIndStepBridgeProp_holds d.setup d.msgLen X realPEParams hK_tot hP d.maxEpochs x25519DecT x25519EncT
  have hStart : CliStartStepBridgeProp d.setup d.msgLen run₀ X realPEParams d.maxEpochs x25519DecT x25519EncT :=
    cliStartStepBridgeProp_holds d.setup d.msgLen run₀ X realPEParams hCli₀ hK_tot hP
      x25519Dh x25519EncPt x25519EncT x25519DecT d.maxEpochs d.hMsgLen
      x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT hInjEncT
      x25519EncT_ne_dummyKey x25519Dh_zero hD
  have hSm : CliSmStepBridgeProp d.setup d.msgLen run₀ X realPEParams d.maxEpochs x25519DecT x25519EncT :=
    cliSmStepBridgeProp_holds d.setup d.msgLen run₀ X realPEParams hCli₀ hK_tot hP
      x25519Dh x25519EncPt x25519EncT x25519DecT d.maxEpochs d.hMsgLen
      x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT hInjEncT
      x25519EncT_ne_dummyKey x25519Dh_zero hD
  have hAdapDist := cliPqExp_boolDist_le_badKem run₀ X realPEParams d.maxEpochs x25519DecT x25519EncT
    hKeyInd hStart hSm bSmall 1 (fun _ => 1) A_wkg hAwkg_small
  have hBadKem := two_mul_cliBadKemProb_modelPrims_le_kemCorrTermActive d.setup d.msgLen d.maxEpochs
    X run₀ realPEParams x25519DecT x25519EncT δ_kem hKemBin 3 A_wkg
    (by
      convert hAwkg_small.1.2.2.2.2.1 using 1
      funext q
      rcases q with ((_ | kq) | _) | _ <;> try rfl
      cases kq <;> rfl)
  have hModelToProj :
      𝒟[cliE2EExpWithKi true d.setup P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal d.setup P)
          realPEParams.C realPEParams.Q.K d.msgLen d.maxEpochs x25519DecT x25519EncT B_A].boolBias ≤
        CliPqxdhAdvantageProj d.setup run₀ X realPEParams d.msgLen d.maxEpochs x25519DecT x25519EncT A_wkg +
          2 * SignalPqxdh.Security.kemDecapsFailureTermActive d.setup 3 δ_kem := by
    unfold CliPqxdhAdvantageProj
    have hDistRev :
        𝒟[cliE2EExpWithKi true d.setup P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal d.setup P)
            realPEParams.C realPEParams.Q.K d.msgLen d.maxEpochs x25519DecT x25519EncT B_A].boolDist
          𝒟[cliPqExpProj d.setup run₀ X realPEParams d.msgLen d.maxEpochs x25519DecT x25519EncT A_wkg] ≤
        𝒟[cliRunBadKemExp d.setup P run₀ realPEParams d.msgLen d.maxEpochs x25519DecT x25519EncT A_wkg] {true} := by
      rw [Measure.boolDist_comm]
      exact hAdapDist
    exact (boolBias_le_add_two_mul_of_boolDist_le _ _ _ hDistRev).trans
      (add_le_add le_rfl hBadKem)
  -- Step 3: Exact equality `CliPqxdhAdvantageProj run₀ A_wkg = CliPqxdhWithKeygenAdvantage run₀ A`.
  have hProjEqKeygen :
      CliPqxdhAdvantageProj d.setup run₀ X realPEParams d.msgLen d.maxEpochs x25519DecT x25519EncT A_wkg =
        CliPqxdhWithKeygenAdvantage d.setup run₀ realMathOracles realPEParamsWithKeygen
          d.msgLen d.maxEpochs x25519DecT x25519EncT A := by
    rw [← cliPqxdhAdvantage_eq_proj d.setup run₀ X realPEParams d.msgLen d.maxEpochs x25519DecT
      x25519EncT A_wkg hCli₀ d.hMsgLen]
    have hHopA := hopA_keygen_to_projCoinLogged d.setup d.msgLen d.hSetup hP d.maxEpochs d.hMsgLen
      bSmall 1 (fun _ => 1) run₀ hCli₀ hKg₀ hDir₀ A hA_small
    have hFlagEq := cliPqxdhExpFlagged_sendTapes_eq_projCoinLogged d.setup run₀ X realPEParams
      d.msgLen d.maxEpochs x25519DecT x25519EncT A_wkg hCli₀ d.hMsgLen
    unfold CliPqxdhAdvantage CliPqxdhWithKeygenAdvantage
    rw [← cliPqxdhExpFlaggedWithKeygen_faithful d.setup run₀ realMathOracles realPEParamsWithKeygen
        d.msgLen d.maxEpochs x25519DecT x25519EncT A,
        ← cli_pq_exp_b_faithful_proof d.setup run₀ X realPEParams d.msgLen d.maxEpochs
        x25519DecT x25519EncT A_wkg]
    have hFst :
        (Prod.fst <$> cliPqxdhExpFlaggedWithKeygen d.setup run₀ realMathOracles realPEParamsWithKeygen
            d.msgLen d.maxEpochs x25519DecT x25519EncT A) =ᵈ
          (Prod.fst <$> cliPqxdhExpFlagged d.setup run₀ X realPEParams d.msgLen d.maxEpochs
            x25519DecT x25519EncT A_wkg) := by
      have h1 := hHopA.map Prod.fst
      rw [← hFlagEq] at h1
      simpa [Functor.map_map, Function.comp_def, Prod.map] using h1
    exact (congrArg MeasureTheory.Measure.boolBias hFst.evalDist_eq).symm
  -- Step 4: Reverse patch transfer (`CliPqxdhWithKeygenAdvantage run₀ A ≤ CliAdvantage elf d A + 2 * SampleNttDivergenceProb elf d A`).
  have hPatchRev :
      CliPqxdhWithKeygenAdvantage d.setup run₀ realMathOracles realPEParamsWithKeygen
          d.msgLen d.maxEpochs x25519DecT x25519EncT A ≤
        CliAdvantage elf d A + 2 * SampleNttDivergenceProb elf d A :=
    cliPqWithKeygenAdvantage_patched_le d.setup realMathOracles realPEParamsWithKeygen
      d.msgLen d.maxEpochs x25519DecT x25519EncT A
      (bad := CliKeygenExcusedAbort exc6 run)
      (fun i hi => (patchRunWithKeygen_eq_of_not (run := run) (X := X) hi).symm)
  -- Combine Steps 1–4!
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞)
      ≤ (1 - 2 * δ_kem) + 2 * δ_kem := le_tsub_add
    _ ≤ 𝒟[cliE2EExpWithKi true d.setup P (SignalPqxdh.pqxdhKeyIndImpl1KeyReal d.setup P)
          realPEParams.C realPEParams.Q.K d.msgLen d.maxEpochs x25519DecT x25519EncT B_A].boolBias +
          2 * δ_kem := add_le_add hModelBias le_rfl
    _ ≤ (CliPqxdhAdvantageProj d.setup run₀ X realPEParams d.msgLen d.maxEpochs x25519DecT
            x25519EncT A_wkg +
          2 * SignalPqxdh.Security.kemDecapsFailureTermActive d.setup 3 δ_kem) + 2 * δ_kem :=
          add_le_add hModelToProj le_rfl
    _ = (CliPqxdhWithKeygenAdvantage d.setup run₀ realMathOracles realPEParamsWithKeygen
            d.msgLen d.maxEpochs x25519DecT x25519EncT A +
          2 * SignalPqxdh.Security.kemDecapsFailureTermActive d.setup 3 δ_kem) + 2 * δ_kem := by
          rw [hProjEqKeygen]
    _ ≤ ((CliAdvantage elf d A + 2 * SampleNttDivergenceProb elf d A) +
          2 * SignalPqxdh.Security.kemDecapsFailureTermActive d.setup 3 δ_kem) + 2 * δ_kem :=
          add_le_add (add_le_add hPatchRev le_rfl) le_rfl
    _ = CliAdvantage elf d A +
          (2 * δ_kem + 2 * SignalPqxdh.Security.kemDecapsFailureTermActive d.setup 3 δ_kem +
            2 * SampleNttDivergenceProb elf d A) := by ac_rfl

end CryptoVerification.Tests.NonVacuity.UnboundedWins.CliAttack
