/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygenHndl
public import Computational.Proofs.Hndl.CompCli.Defs
import Computational.Proofs.LibsignalCli.Oom.Agree
import Computational.Proofs.LibsignalCli.Oom.Bias
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.LibsignalCli.Oom.Transfer
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# OOM Excused-Abort Transfer & `guardPostCorrCli` Equivalence for Keygen HNDL (`KeygenHndlOom`)

**Checked by Lean.** Establishes three foundational bridges for `cliPqHndlExpWithKeygen`:
1. **Flagged faithfulness & off-`bad` agreement (`cliPqxdhHndlExpFlaggedWithKeygen_faithful`,
   `cliPqxdhHndlExpFlaggedWithKeygen_agree`, `cliPqHndlWithKeygenAdvantage_le_add_badProb`):**
   direct HNDL counterpart of `KeygenPatchRun`'s OOM transfer, allowing `cliRun elf` to be
   replaced by `patchRunWithKeygen` up to `2 * CliPqxdhHndlWithKeygenFlagProb`.
2. **Post-compromise FS lockout equivalence (`cliPqxdhHndlExpFlaggedWithKeygen_eq_stdSm_guardPostCorrCli`):**
   running `A` against `cliDrvSMKeygenHndlM` (FS-only lockout) produces the exact same
   `(Bool × List Inputs)` distribution as running `guardPostCorrCli A` against standard
   `cliDrvSMKeygenM` (with `cliDrvKeygenHndlKiM`).
3. **Honest-send-coins preservation (`cliHonestSendCoins_guardPostCorrCli`):**
   `CliHonestSendCoins A → CliHonestSendCoins (guardPostCorrCli A)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.CompCli.KeygenHndlOom

open scoped ENNReal
open MeasureTheory (Measure lintegral_congr lintegral_indicator)
open OracleComp OracleSpec

open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoGames.SM (ConfigR GameState)
open CryptoVerification.SignalSession (CliRun Inputs Outcome)
open CryptoVerification.E2E (BHDrvMode Bytes CliGameAdversary CliHonestSendCoins
  CliPqxdhHndlWithKeygenAdvantage CliPqxdhHndlWithKeygenFlagProb KeygenCliDriverState
  KeygenCliDrvM KeygenCliDrvMT KeygenCliInst KeygenCliPartyState MathPqxdhOracles
  ModelDriverInstanceMeta PEParamsWithKeygen SMSchemeRM allTestedSessionsFreshHndl
  bhDecodePreKeyMsgE bhNoExtWithSpqr bhSmDefaultWithSpqr challRM cliDrvCtlKeygenM
  cliDrvImplKeygenHndlM cliDrvKeygenAcceptNoOpkM cliDrvKeygenAcceptOpkM cliDrvKeygenHndlKiM
  cliDrvKeygenInitiateM cliDrvKeygenKiM cliDrvKeygenStartM cliDrvSMKeygenHndlM cliDrvSMKeygenM
  cliGameDrSpec cliGameSmSpec cliGameSpec cliKeygenInitM cliKeygenLenOk cliKeygenReceiveM
  cliKeygenRunLogged cliKeygenRunPure cliKeygenSchemeM cliOracleImplRM cliPqHndlExpWithKeygen
  cliPqxdhHndlExpFlaggedWithKeygen cliRunStdSMKeygenM cliStepLocalSMKeygenM deliverRM
  injectRM keygenDriverSomeInstanceWon liftQueryImplStateT2 liftStateT modelPrimsWithKeygen
  runCliKeygenHndlDriver runCliKeygenHndlDriverLogged transmitRM)
open Computational.Proofs.LibsignalCli.Oom.Agree (GoodLog goodLog_append_iff)
open Computational.Proofs.LibsignalCli.Oom.Bias (boolBias_le_add_two_mul_of_boolDist_le)
open Computational.Proofs.LibsignalCli.Oom.Faithful (LogM forgetS1 forgetS1_bind forgetS1_get
  forgetS1_lift forgetS1_liftM_prob forgetS1_liftStateT forgetS1_pure forgetS1_run forgetS1_set
  forgetS2 forgetS2_add forgetS2_bind forgetS2_get forgetS2_ite forgetS2_lift forgetS2_liftM_prob
  forgetS2_pure forgetS2_run forgetS2_simulateQ forgetW forgetW_bind
  forgetW_liftM forgetW_map forgetW_pure instLawfulMonadWriterTList)
open Computational.Proofs.LibsignalCli.Oom.Transfer (boolDist_fst_le_prEvent_of_agree)
open Computational.Proofs.Hndl.CompCli.Defs (guardPostCorrCli guardPostCorrCliStep)

/-! ## 1. Flagged faithfulness (`cliPqxdhHndlExpFlaggedWithKeygen_faithful`) -/

@[simp] private theorem forgetS2_modify {σ₁ σ₂ : Type} (f : σ₁ → σ₁) :
    forgetS2 (modify f : StateT σ₁ (StateT σ₂ LogM) PUnit) = modify f := by
  ext s₁ s₂
  exact forgetW_pure (((), f s₁), s₂)

private theorem liftStateT_id {σ α : Type} (x : StateT σ ProbComp α) :
    liftStateT (n := ProbComp) x = x := by
  ext s; rfl

private theorem forgetW_cliKeygenRunLogged (run : CliRun) (i : Inputs) :
    forgetW (cliKeygenRunLogged run i) = cliKeygenRunPure run i := by
  simp [forgetW, cliKeygenRunLogged, cliKeygenRunPure, MonadWriter.tell]

private theorem forgetW_cliKeygenReceiveM (run : CliRun) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (s : KeygenCliPartyState) (c : List (BitVec 8))
    (rc : BitVec 256) :
    forgetW (cliKeygenReceiveM (cliKeygenRunLogged run) l regIdA hdr s c rc) =
      cliKeygenReceiveM (cliKeygenRunPure run) l regIdA hdr s c rc := by
  dsimp only [cliKeygenReceiveM]
  cases cliKeygenLenOk c
  · exact forgetW_pure _
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases s.bin.party
  · dsimp only
    split_ifs <;> simp [CryptoVerification.E2E.cliKeygenRecvM, forgetW_cliKeygenRunLogged]
  · dsimp only
    cases bhDecodePreKeyMsgE c <;>
      (dsimp only; split_ifs <;> simp [CryptoVerification.E2E.cliKeygenRecvM, forgetW_cliKeygenRunLogged])

private theorem forgetS1_cliOracleImplRM_cliKeygenSchemeM {Pt : Type}
    (run : CliRun) (l qep : Nat) (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (stA stB : KeygenCliPartyState) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    forgetS1 (cliOracleImplRM KeygenCliPartyState.bin
        (cliKeygenSchemeM (cliKeygenRunLogged run) l regIdA hdr stA stB) (2 + 1) qep
        (CryptoVerification.E2E.cliKeygenConfigSpkS (Msg := Plain l) decT encT) q) =
      cliOracleImplRM KeygenCliPartyState.bin
        (cliKeygenSchemeM (cliKeygenRunPure run) l regIdA hdr stA stB) (2 + 1) qep
        (CryptoVerification.E2E.cliKeygenConfigSpkS (Msg := Plain l) decT encT) q := by
  have hsend : ∀ s m coins,
      forgetW ((cliKeygenSchemeM (cliKeygenRunLogged run) l regIdA hdr stA stB).send s m coins) =
        (cliKeygenSchemeM (cliKeygenRunPure run) l regIdA hdr stA stB).send s m coins := by
    intro s m coins
    simp only [cliKeygenSchemeM, CryptoVerification.E2E.cliKeygenSendM, forgetW_map,
      forgetW_cliKeygenRunLogged]
  have hrecv : ∀ s c rc,
      forgetW ((cliKeygenSchemeM (cliKeygenRunLogged run) l regIdA hdr stA stB).receive s c rc) =
        (cliKeygenSchemeM (cliKeygenRunPure run) l regIdA hdr stA stB).receive s c rc :=
    fun s c rc => forgetW_cliKeygenReceiveM run l regIdA hdr s c rc
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change forgetS1 (transmitRM _ (2 + 1) qep _ (P, m, r)) = transmitRM _ (2 + 1) qep _ (P, m, r)
    unfold transmitRM
    simp only [forgetS1_bind, forgetS1_get]
    congr 1; funext s
    cases (CryptoVerification.E2E.cliKeygenConfigSpkS (Msg := Plain l) decT encT).sendOK s P
    · simp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win
    swap
    · simp
    simp only [Bool.false_eq_true, ↓reduceIte, forgetS1_bind, forgetS1_lift, forgetW_liftM]
    congr 1; funext ⟨_, bf⟩
    cases s.epMgmt (2 + 1) qep P bf <;> simp [hsend]
  · change forgetS1 (challRM _ (2 + 1) qep _ (P, m₀, m₁, r)) =
      challRM _ (2 + 1) qep _ (P, m₀, m₁, r)
    unfold challRM
    simp only [forgetS1_bind, forgetS1_get]
    congr 1; funext s
    cases (CryptoVerification.E2E.cliKeygenConfigSpkS (Msg := Plain l) decT encT).sendOK s P
    · simp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win
    swap
    · simp
    simp only [Bool.false_eq_true, ↓reduceIte, forgetS1_bind, forgetS1_lift, forgetW_liftM]
    congr 1; funext ⟨_, bf⟩
    cases s.epMgmt (2 + 1) qep P bf with
    | none => exact forgetS1_pure _
    | some s₁ =>
        dsimp only
        cases (!(s₁.safeCh (2 + 1) P) ||
          !((CryptoVerification.E2E.cliKeygenConfigSpkS (Msg := Plain l) decT encT).base.challAllowedIn
              (s₁.epoch P))) <;> simp [hsend]
  · change forgetS1 (deliverRM _ _ (P, c)) = deliverRM _ _ (P, c)
    unfold deliverRM
    simp only [forgetS1_bind, forgetS1_get]
    congr 1; funext s
    cases s.win
    swap
    · simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.inTransit P.other c
    · exact forgetS1_pure _
    dsimp only
    simp only [forgetS1_bind, forgetS1_lift, forgetW_liftM]
    congr 1; funext rc
    rw [hrecv]
    congr 1; funext out
    cases out <;> (dsimp only; split_ifs <;> simp)
  · change forgetS1 (injectRM _ (2 + 1) qep _ (P, c)) = injectRM _ (2 + 1) qep _ (P, c)
    unfold injectRM
    simp only [forgetS1_bind, forgetS1_get]
    congr 1; funext s
    cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj (2 + 1)) ||
        !((CryptoVerification.E2E.cliKeygenConfigSpkS (Msg := Plain l) decT encT).injOK c))
    swap
    · simp
    simp only [Bool.false_eq_true, ↓reduceIte, forgetS1_bind, forgetS1_lift, forgetW_liftM]
    congr 1; funext rc
    rw [hrecv]
    congr 1; funext out
    cases out <;> [exact forgetS1_pure _; (dsimp only; split_ifs <;> simp)]
  · exact forgetS1_liftStateT _

private theorem forgetS2_cliRunStdSMKeygenM (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes)
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    forgetS2 (cliRunStdSMKeygenM S l (cliKeygenRunLogged run) qep decT encT ds i bi im gs q) =
      cliRunStdSMKeygenM S l (cliKeygenRunPure run) qep decT encT ds i bi im gs q := by
  unfold cliRunStdSMKeygenM
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_lift, ← forgetS1_run,
    forgetS1_cliOracleImplRM_cliKeygenSchemeM]
  congr 1

private theorem forgetS2_cliDrvKeygenStartM (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (run : CliRun) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) :
    forgetS2 (cliDrvKeygenStartM S l P (cliKeygenRunLogged run) mode sid) =
      cliDrvKeygenStartM S l P (cliKeygenRunPure run) mode sid := by
  unfold cliDrvKeygenStartM
  simp only [forgetS2_bind, forgetS2_get]
  congr 1; funext ds
  split
  swap
  · exact forgetS2_pure _
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_get, forgetS1_liftM_prob]
  congr 1; funext _
  congr 1; funext ⟨resp1, _⟩
  cases resp1 <;> try exact forgetS2_pure _
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob]
  congr 1; funext ⟨resp2, _⟩
  cases resp2 <;> try exact forgetS2_pure _
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob]
  congr 1; funext _
  repeat (first | split_ifs | (split <;> try exact forgetS2_pure _))
  all_goals
    simp only [forgetS2_bind, forgetS2_lift, forgetS1_lift, cliKeygenInitM, forgetW_map,
      forgetW_cliKeygenRunLogged]
    congr 1; funext stA0?
    cases stA0? <;> [exact forgetS2_pure _; simp [SMSchemeRM.initState, cliKeygenSchemeM]]

private theorem forgetS2_cliDrvKeygenInitiateM (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id)
    (bundle : SignalPqxdh.PreKeyBundleInput) :
    forgetS2 (cliDrvKeygenInitiateM (M := LogM) S (l := l) P sid u bundle) =
      cliDrvKeygenInitiateM (M := ProbComp) S (l := l) P sid u bundle := by
  unfold cliDrvKeygenInitiateM
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
  congr 1; funext st
  rw [forgetS2_ite]
  refine ite_congr rfl (fun _ => forgetS2_pure _) fun _ => ?_
  cases st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact forgetS2_pure _
  | some p =>
  dsimp only
  rw [forgetS2_ite]
  refine ite_congr rfl (fun _ => forgetS2_pure _) fun _ => ?_
  rw [forgetS2_ite]
  refine ite_congr rfl (fun _ => forgetS2_pure _) fun _ => ?_
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob]
  congr 1; funext t_init
  rw [forgetS2_ite]
  refine ite_congr rfl (fun _ => forgetS2_pure _) fun _ => ?_
  cases P.kemEncaps bundle.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) with
  | none => exact forgetS2_pure _
  | some enc =>
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob]
  congr 1; funext ⟨_, _⟩
  cases SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with
  | some _ =>
      dsimp only
      simp only [forgetS2_bind, forgetS2_pure, forgetS2_lift, forgetS1_set, forgetS2_modify]
      cases SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;> simp
  | none =>
      dsimp only
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob, forgetS1_set, forgetS2_modify]
      congr 1; funext _
      cases SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB <;> simp

private theorem forgetS2_cliDrvKeygenAcceptOpkM (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : SignalPqxdh.HandshakeHdr) :
    forgetS2 (cliDrvKeygenAcceptOpkM (M := LogM) S (l := l) P k j o hdr) =
      cliDrvKeygenAcceptOpkM (M := ProbComp) S (l := l) P k j o hdr := by
  unfold cliDrvKeygenAcceptOpkM
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
  congr 1; funext st
  split_ifs <;> try exact forgetS2_pure _
  cases st.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact forgetS2_pure _
  | some _ =>
  dsimp only
  cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
  | none => exact forgetS2_pure _
  | some b =>
  dsimp only
  cases st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
  | none => exact forgetS2_pure _
  | some _ =>
  dsimp only
  split_ifs
  · exact forgetS2_pure _
  cases SignalPqxdh.Model.acceptKeys P _ with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  cases P.kemDecaps b.2.pqspkSk hdr.kemCt with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob, forgetS1_set, forgetS1_liftStateT,
    liftStateT_id]
  congr 1; funext ⟨_, _⟩
  cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk <;> simp

private theorem forgetS2_cliDrvKeygenAcceptNoOpkM (S : SignalPqxdh.Setup) {l : Nat}
    (P : SignalPqxdh.Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk)
    (hdr : SignalPqxdh.HandshakeHdr) :
    forgetS2 (cliDrvKeygenAcceptNoOpkM (M := LogM) S (l := l) P k j rIdx hdr) =
      cliDrvKeygenAcceptNoOpkM (M := ProbComp) S (l := l) P k j rIdx hdr := by
  unfold cliDrvKeygenAcceptNoOpkM
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
  congr 1; funext st
  split_ifs <;> try exact forgetS2_pure _
  cases st.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact forgetS2_pure _
  | some _ =>
  dsimp only
  cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
  | none => exact forgetS2_pure _
  | some b =>
  dsimp only
  cases SignalPqxdh.Model.acceptKeys P _ with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  cases P.kemDecaps b.2.pqspkSk hdr.kemCt with | none => exact forgetS2_pure _ | some _ =>
  dsimp only
  simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob, forgetS1_set, forgetS1_liftStateT,
    liftStateT_id]
  congr 1; funext ⟨_, _⟩
  cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk <;> simp

private theorem forgetS2_cliDrvKeygenHndlKiM (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (run : CliRun) (q : (SignalPqxdh.keyIndSpec S).Domain) :
    forgetS2 (cliDrvKeygenHndlKiM S l P (cliKeygenRunLogged run) q) =
      cliDrvKeygenHndlKiM S l P (cliKeygenRunPure run) q := by
  cases q with
  | revealDhSecrets =>
      simp only [cliDrvKeygenHndlKiM, forgetS2_lift, forgetS1_liftStateT, liftStateT_id]
  | testSession _ => exact forgetS2_pure _
  | initPrin _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
      congr 1; funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftM_prob, forgetS1_lift,
        forgetW_cliKeygenRunLogged]
      congr 1; funext _; congr 1; funext _
      repeat (split <;> try exact forgetS2_pure _)
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_set, forgetS2_modify, forgetS2_pure]
  | genSPK _ _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
      congr 1; funext _
      repeat (split <;> try exact forgetS2_pure _)
      simp only [forgetS2_bind, forgetS2_get]
      congr 1; funext _
      repeat (split <;> try exact forgetS2_pure _)
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_set, forgetS2_modify, forgetS2_pure]
  | genOPK _ _ _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_get]
      congr 1; funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_get]
      congr 1; funext _
      repeat (split <;> try exact forgetS2_pure _)
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_set, forgetS2_modify, forgetS2_pure]
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_get]
      congr 1; funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_cliDrvKeygenInitiateM, forgetS2_modify, forgetS2_pure]
  | acceptOPK _ _ _ _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_get]
      congr 1; funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_cliDrvKeygenAcceptOpkM, forgetS2_modify, forgetS2_pure]
  | acceptNoOPK _ _ _ _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_get]
      congr 1; funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_cliDrvKeygenAcceptNoOpkM, forgetS2_modify, forgetS2_pure]
  | roQuery _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_get, forgetS1_liftM_prob, forgetS1_set,
        forgetS2_pure]
  | corruptIK _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_get]
      congr 1; funext _
      split
      · exact forgetS2_pure _
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftStateT, liftStateT_id, forgetS2_modify,
        forgetS2_pure]
  | registerKey _ | revealSpkSk _ _ | revealSessionKey _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [forgetS2_bind, forgetS2_lift, forgetS1_liftStateT, liftStateT_id, forgetS2_modify,
        forgetS2_pure]

private theorem forgetS2_cliDrvSMKeygenM (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (run : CliRun) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l))
    (q : (cliGameDrSpec l (BitVec 512)).Domain) :
    forgetS2 (cliDrvSMKeygenM S l (cliKeygenRunLogged run) qep decT encT
        (liftQueryImplStateT2 (n := LogM) ext) q) =
      cliDrvSMKeygenM S l (cliKeygenRunPure run) qep decT encT ext q := by
  rcases q with ⟨i, sq⟩
  dsimp only [cliDrvSMKeygenM]
  simp only [forgetS2_bind, forgetS2_get]
  congr 1; funext ds
  split_ifs
  · exact forgetS2_pure _
  cases ds.insts[i]? with | none => exact forgetS2_pure _ | some bi =>
  cases ds.instMeta[i]? with | none => exact forgetS2_pure _ | some im =>
  dsimp only
  split_ifs
  · simp
  cases bi.gs with | none => simp | some gs =>
  rcases sq with (((_ | _) | ⟨p, _⟩) | ⟨p, _⟩) | _ <;>
    try exact forgetS2_cliRunStdSMKeygenM S l run qep decT encT ds i bi im gs _
  all_goals cases p <;> dsimp only [cliStepLocalSMKeygenM] <;> split_ifs <;>
    first | exact forgetS2_pure _
          | exact forgetS2_cliRunStdSMKeygenM S l run qep decT encT ds i bi im gs _
          | (rw [forgetS2_bind, forgetS2_cliRunStdSMKeygenM S l run qep decT encT ds i bi im gs _];
             simp only [forgetS2_pure])

private theorem forgetS2_cliDrvImplKeygenHndlM (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)) (mode : BHDrvMode S)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    forgetS2 (cliDrvImplKeygenHndlM S l P (cliKeygenRunLogged run) qep decT encT
        (liftQueryImplStateT2 (n := LogM) ext) mode t) =
      cliDrvImplKeygenHndlM S l P (cliKeygenRunPure run) qep decT encT ext mode t := by
  refine forgetS2_add
    (forgetS2_add (forgetS2_add
      (fun _ => by rw [QueryImpl.liftTarget_apply, QueryImpl.liftTarget_apply, forgetS2_liftM_prob])
      (forgetS2_cliDrvKeygenHndlKiM S l P run))
      (fun q => by cases q; exact forgetS2_cliDrvKeygenStartM S l P run mode _)) ?_ t
  intro ⟨i, sq⟩
  dsimp only [cliDrvSMKeygenHndlM]
  simp only [forgetS2_bind, forgetS2_get]
  congr 1; funext ds
  cases ds.insts[i]? with
  | none => exact forgetS2_cliDrvSMKeygenM S l run qep decT encT ext ⟨i, sq⟩
  | some bi =>
      dsimp only
      cases bi.gs with
      | none => exact forgetS2_cliDrvSMKeygenM S l run qep decT encT ext ⟨i, sq⟩
      | some gs =>
          dsimp only
          split_ifs
          · exact forgetS2_pure _
          · exact forgetS2_cliDrvSMKeygenM S l run qep decT encT ext ⟨i, sq⟩

/-- Projecting `cliPqxdhHndlExpFlaggedWithKeygen` onto its `Bool` outcome recovers
`cliPqHndlExpWithKeygen`. -/
theorem cliPqxdhHndlExpFlaggedWithKeygen_faithful (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) :
    𝒟[Prod.fst <$> cliPqxdhHndlExpFlaggedWithKeygen S run M W l qep decT encT A] =
      𝒟[cliPqHndlExpWithKeygen S run M W l qep decT encT A] := by
  apply congrArg evalDist
  change forgetW (do
    let P := modelPrimsWithKeygen M W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (runCliKeygenHndlDriverLogged S l P run qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b) A).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || keygenDriverSomeInstanceWon ds b)) =
    cliPqHndlExpWithKeygen S run M W l qep decT encT A
  unfold cliPqHndlExpWithKeygen runCliKeygenHndlDriver runCliKeygenHndlDriverLogged
  simp only [forgetW_bind, forgetW_liftM]
  congr 1; funext b
  rw [← forgetS1_run, ← forgetS2_run,
    forgetS2_simulateQ _ _
      (forgetS2_cliDrvImplKeygenHndlM S l (modelPrimsWithKeygen M W) run qep decT encT
        bhNoExtWithSpqr (fun _ _ _ _ _ => some b)) A.run]
  congr 1; funext ⟨⟨_, _⟩, _⟩
  split_ifs <;> simp

/-! ## 2. Off-`bad` agreement & advantage transfer -/

private def AgreeW (bad : Inputs → Prop) {α : Type} (m₁ m₂ : LogM α) : Prop :=
  ∀ p : α × List Inputs → Prop,
    Pr{let z ← m₁.run}[p z ∧ GoodLog bad z.2] = Pr{let z ← m₂.run}[p z ∧ GoodLog bad z.2]

private theorem AgreeW.refl {bad : Inputs → Prop} {α : Type} (m : LogM α) : AgreeW bad m m :=
  fun _ => rfl

private theorem AgreeW.map {bad : Inputs → Prop} {α β : Type} (f : α → β) {m₁ m₂ : LogM α}
    (hm : AgreeW bad m₁ m₂) : AgreeW bad (f <$> m₁) (f <$> m₂) := fun p => by
  simp only [WriterT.run_map, prEvent_map]
  exact hm fun x => p (f x.1, x.2)

private theorem AgreeW.runLogged {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (i : Inputs) :
    AgreeW bad (cliKeygenRunLogged run i) (cliKeygenRunLogged run₀ i) := fun p => by
  have hrunEq : ∀ r, (cliKeygenRunLogged r i).run = pure (r i, [i]) := fun _ => by
    simp [cliKeygenRunLogged, MonadWriter.tell]
  by_cases hi : bad i
  · rw [hrunEq, hrunEq,
      prEvent_eq_zero_of_forall_mem_support _ _
        (by intro z hz ⟨_, hg⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
            exact hg i (List.mem_singleton.mpr rfl) hi),
      prEvent_eq_zero_of_forall_mem_support _ _
        (by intro z hz ⟨_, hg⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
            exact hg i (List.mem_singleton.mpr rfl) hi)]
  · rw [hrunEq, hrunEq, hrun i hi]

private theorem AgreeW.bind {bad : Inputs → Prop} {α β : Type} {m₁ m₂ : LogM α}
    {k₁ k₂ : α → LogM β} (hm : AgreeW bad m₁ m₂) (hk : ∀ a, AgreeW bad (k₁ a) (k₂ a)) :
    AgreeW bad (m₁ >>= k₁) (m₂ >>= k₂) := by
  intro p
  simp only [WriterT.run_bind]
  let : MeasurableSpace (α × List Inputs) := ⊤
  let G : Set (α × List Inputs) := {x | GoodLog bad x.2}
  let F (k : α → LogM β) (x : α × List Inputs) : ℝ≥0∞ :=
    Pr{let z ← (fun (b, w₂) => (b, x.2 ++ w₂)) <$> (k x.1).run}[p z ∧ GoodLog bad z.2]
  have hF_eq (x : α × List Inputs) : F k₁ x = F k₂ x := by
    dsimp only [F]; rw [prEvent_map, prEvent_map,
      prEvent_congr _ _ (fun y => (p (y.1, x.2 ++ y.2) ∧ GoodLog bad x.2) ∧ GoodLog bad y.2)
        (fun y => by rw [goodLog_append_iff]; tauto),
      prEvent_congr ((k₂ x.1).run) _
        (fun y => (p (y.1, x.2 ++ y.2) ∧ GoodLog bad x.2) ∧ GoodLog bad y.2)
        (fun y => by rw [goodLog_append_iff]; tauto)]
    exact hk x.1 (fun y => p (y.1, x.2 ++ y.2) ∧ GoodLog bad x.2)
  have hF_ind (k : α → LogM β) (x : α × List Inputs) : F k x = G.indicator (F k) x := by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
    rw [Set.indicator_of_notMem hx]
    dsimp only [F]; rw [prEvent_map]
    exact prEvent_eq_zero_of_forall_not _ _ fun y ⟨_, hg⟩ =>
      hx ((goodLog_append_iff bad x.2 y.2).mp hg).1
  have hrestrict : 𝒟[m₁.run].restrict G = 𝒟[m₂.run].restrict G := Measure.ext fun A hA => by
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    change 𝒟[m₁.run] {z | z ∈ A ∧ GoodLog bad z.2} = 𝒟[m₂.run] {z | z ∈ A ∧ GoodLog bad z.2}
    rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    exact hm (· ∈ A)
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  change ∫⁻ x, F k₁ x ∂𝒟[m₁.run] = ∫⁻ x, F k₂ x ∂𝒟[m₂.run]
  calc ∫⁻ x, F k₁ x ∂𝒟[m₁.run]
      = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₁.run] :=
        lintegral_congr fun x => by rw [hF_eq x, ← hF_ind k₂ x]
    _ = ∫⁻ x, F k₂ x ∂(𝒟[m₁.run].restrict G) := lintegral_indicator MeasurableSet.of_discrete _
    _ = ∫⁻ x, F k₂ x ∂(𝒟[m₂.run].restrict G) := by rw [hrestrict]
    _ = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₂.run] := (lintegral_indicator MeasurableSet.of_discrete _).symm
    _ = ∫⁻ x, F k₂ x ∂𝒟[m₂.run] := lintegral_congr fun x => (hF_ind k₂ x).symm

private def AgreeS1 (bad : Inputs → Prop) {σ α : Type} (m₁ m₂ : StateT σ LogM α) : Prop :=
  ∀ s, AgreeW bad (m₁.run s) (m₂.run s)
private theorem AgreeS1.refl {bad : Inputs → Prop} {σ α : Type} (m : StateT σ LogM α) :
    AgreeS1 bad m m := fun _ => AgreeW.refl _
private theorem AgreeS1.bind {bad : Inputs → Prop} {σ α β : Type} {m₁ m₂ : StateT σ LogM α}
    {k₁ k₂ : α → StateT σ LogM β} (hm : AgreeS1 bad m₁ m₂)
    (hk : ∀ a, AgreeS1 bad (k₁ a) (k₂ a)) : AgreeS1 bad (m₁ >>= k₁) (m₂ >>= k₂) := fun s => by
  simp only [StateT.run_bind]; exact AgreeW.bind (hm s) fun x => hk x.1 x.2
private theorem AgreeS1.lift {bad : Inputs → Prop} {σ α : Type} {m₁ m₂ : LogM α}
    (hm : AgreeW bad m₁ m₂) :
    AgreeS1 bad (StateT.lift m₁ : StateT σ LogM α) (StateT.lift m₂ : StateT σ LogM α) := fun _ => by
  simp only [StateT.run_lift]; exact AgreeW.bind hm fun _ => AgreeW.refl _

private def AgreeS2 (bad : Inputs → Prop) {σ₁ σ₂ α : Type}
    (m₁ m₂ : StateT σ₁ (StateT σ₂ LogM) α) : Prop :=
  ∀ s₁, AgreeS1 bad (m₁.run s₁) (m₂.run s₁)
private theorem AgreeS2.refl {bad : Inputs → Prop} {σ₁ σ₂ α : Type}
    (m : StateT σ₁ (StateT σ₂ LogM) α) : AgreeS2 bad m m := fun _ => AgreeS1.refl _
private theorem AgreeS2.bind {bad : Inputs → Prop} {σ₁ σ₂ α β : Type}
    {m₁ m₂ : StateT σ₁ (StateT σ₂ LogM) α} {k₁ k₂ : α → StateT σ₁ (StateT σ₂ LogM) β}
    (hm : AgreeS2 bad m₁ m₂) (hk : ∀ a, AgreeS2 bad (k₁ a) (k₂ a)) :
    AgreeS2 bad (m₁ >>= k₁) (m₂ >>= k₂) := fun s₁ => by
  simp only [StateT.run_bind]; exact AgreeS1.bind (hm s₁) fun x => hk x.1 x.2
private theorem AgreeS2.lift2 {bad : Inputs → Prop} {σ₁ σ₂ α : Type} {m₁ m₂ : LogM α}
    (hm : AgreeW bad m₁ m₂) :
    AgreeS2 bad (StateT.lift (StateT.lift m₁) : StateT σ₁ (StateT σ₂ LogM) α)
      (StateT.lift (StateT.lift m₂)) := fun _ => by
  simp only [StateT.run_lift]; exact AgreeS1.bind (AgreeS1.lift hm) fun _ => AgreeS1.refl _
private theorem AgreeS2.ite {bad : Inputs → Prop} {σ₁ σ₂ α : Type} {c : Prop} [Decidable c]
    {t₁ t₂ e₁ e₂ : StateT σ₁ (StateT σ₂ LogM) α} (ht : AgreeS2 bad t₁ t₂) (he : AgreeS2 bad e₁ e₂) :
    AgreeS2 bad (if c then t₁ else e₁) (if c then t₂ else e₂) := by split_ifs <;> assumption
private theorem AgreeS2.add {bad : Inputs → Prop} {ι₁ ι₂ σ₁ σ₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {h₁ g₁ : QueryImpl spec₁ (StateT σ₁ (StateT σ₂ LogM))}
    {h₂ g₂ : QueryImpl spec₂ (StateT σ₁ (StateT σ₂ LogM))}
    (hh₁ : ∀ q, AgreeS2 bad (h₁ q) (g₁ q)) (hh₂ : ∀ q, AgreeS2 bad (h₂ q) (g₂ q))
    (q : (spec₁ + spec₂).Domain) : AgreeS2 bad ((h₁ + h₂) q) ((g₁ + g₂) q) := by
  rcases q with q₁ | q₂; exact hh₁ q₁; exact hh₂ q₂
private theorem AgreeS2.simulateQ {bad : Inputs → Prop} {ι σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (impl₁ impl₂ : QueryImpl spec (StateT σ₁ (StateT σ₂ LogM)))
    (himpl : ∀ t, AgreeS2 bad (impl₁ t) (impl₂ t)) {α : Type} (oa : OracleComp spec α) :
    AgreeS2 bad (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact AgreeS2.refl _
  | query_bind t _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
      exact AgreeS2.bind (himpl t) ih

private theorem agreeW_cliKeygenReceiveM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (l : Nat) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (s : KeygenCliPartyState) (c : List (BitVec 8))
    (rc : BitVec 256) :
    AgreeW bad (cliKeygenReceiveM (cliKeygenRunLogged run) l regIdA hdr s c rc)
      (cliKeygenReceiveM (cliKeygenRunLogged run₀) l regIdA hdr s c rc) := by
  dsimp only [cliKeygenReceiveM]
  cases cliKeygenLenOk c
  · exact AgreeW.refl _
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases s.bin.party
  · dsimp only
    split_ifs <;>
      first | exact AgreeW.refl _ | exact AgreeW.map _ (AgreeW.map _ (AgreeW.runLogged hrun _))
  · dsimp only
    cases bhDecodePreKeyMsgE c <;>
      (dsimp only; split_ifs <;>
        first | exact AgreeW.refl _ | exact AgreeW.map _ (AgreeW.map _ (AgreeW.runLogged hrun _)))

private theorem agreeS1_cliOracleImplRM {bad : Inputs → Prop} {Key St' St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (proj : St' → St) (sm₁ sm₂ : SMSchemeRM LogM Key St' Msg Coins RCoins C)
    (hsend : ∀ s m coins, AgreeW bad (sm₁.send s m coins) (sm₂.send s m coins))
    (hrecv : ∀ s c rc, AgreeW bad (sm₁.receive s c rc) (sm₂.receive s c rc))
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C) (q : (CryptoGames.SM.spec St Msg Coins C).Domain) :
    AgreeS1 bad (cliOracleImplRM proj sm₁ Δ qep cfg q) (cliOracleImplRM proj sm₂ Δ qep cfg q) := by
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change AgreeS1 bad (transmitRM sm₁ Δ qep cfg (P, m, r)) (transmitRM sm₂ Δ qep cfg (P, m, r))
    unfold transmitRM
    refine AgreeS1.bind (AgreeS1.refl _) fun s => ?_
    cases cfg.sendOK s P
    · exact AgreeS1.refl _
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win; swap; · exact AgreeS1.refl _
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine AgreeS1.bind (AgreeS1.refl _) fun ⟨_, bf⟩ => ?_
    cases s.epMgmt Δ qep P bf <;>
      [exact AgreeS1.refl _; exact AgreeS1.bind (AgreeS1.lift (hsend _ _ _)) fun _ => AgreeS1.refl _]
  · change AgreeS1 bad (challRM sm₁ Δ qep cfg (P, m₀, m₁, r)) (challRM sm₂ Δ qep cfg (P, m₀, m₁, r))
    unfold challRM
    refine AgreeS1.bind (AgreeS1.refl _) fun s => ?_
    cases cfg.sendOK s P
    · exact AgreeS1.refl _
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.win; swap; · exact AgreeS1.refl _
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine AgreeS1.bind (AgreeS1.refl _) fun ⟨_, bf⟩ => ?_
    cases s.epMgmt Δ qep P bf with
    | none => exact AgreeS1.refl _
    | some s₁ =>
        dsimp only
        cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
        swap; · exact AgreeS1.refl _
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact AgreeS1.bind (AgreeS1.lift (hsend _ _ _)) fun _ => AgreeS1.refl _
  · change AgreeS1 bad (deliverRM sm₁ cfg (P, c)) (deliverRM sm₂ cfg (P, c))
    unfold deliverRM
    refine AgreeS1.bind (AgreeS1.refl _) fun s => ?_
    cases s.win; swap; · exact AgreeS1.refl _
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.inTransit P.other c
    · exact AgreeS1.refl _
    dsimp only
    exact AgreeS1.bind (AgreeS1.refl _) fun _ =>
      AgreeS1.bind (AgreeS1.lift (hrecv _ _ _)) fun _ => AgreeS1.refl _
  · change AgreeS1 bad (injectRM sm₁ Δ qep cfg (P, c)) (injectRM sm₂ Δ qep cfg (P, c))
    unfold injectRM
    refine AgreeS1.bind (AgreeS1.refl _) fun s => ?_
    cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
    swap; · exact AgreeS1.refl _
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact AgreeS1.bind (AgreeS1.refl _) fun _ =>
      AgreeS1.bind (AgreeS1.lift (hrecv _ _ _)) fun _ => AgreeS1.refl _
  · exact AgreeS1.refl _

private theorem agreeS2_cliDrvSMKeygenM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l LogM))
    (q : (cliGameDrSpec l (BitVec 512)).Domain) :
    AgreeS2 bad (cliDrvSMKeygenM S l (cliKeygenRunLogged run) qep decT encT ext q)
      (cliDrvSMKeygenM S l (cliKeygenRunLogged run₀) qep decT encT ext q) := by
  rcases q with ⟨i, sq⟩
  dsimp only [cliDrvSMKeygenM]
  refine AgreeS2.bind (AgreeS2.refl _) fun ds => AgreeS2.ite (AgreeS2.refl _) ?_
  cases ds.insts[i]? with | none => exact AgreeS2.refl _ | some bi =>
  cases ds.instMeta[i]? with | none => exact AgreeS2.refl _ | some im =>
  dsimp only
  refine AgreeS2.ite (AgreeS2.refl _) ?_
  cases bi.gs with | none => exact AgreeS2.refl _ | some gs =>
  have hStd : ∀ q',
      AgreeS2 bad (cliRunStdSMKeygenM S l (cliKeygenRunLogged run) qep decT encT ds i bi im gs q')
        (cliRunStdSMKeygenM S l (cliKeygenRunLogged run₀) qep decT encT ds i bi im gs q') :=
    fun q' => by
      unfold cliRunStdSMKeygenM
      refine AgreeS2.bind (AgreeS2.lift2 ?_) fun _ => AgreeS2.refl _
      exact agreeS1_cliOracleImplRM KeygenCliPartyState.bin _ _
        (fun _ _ _ => AgreeW.map _ (AgreeW.runLogged hrun _))
        (agreeW_cliKeygenReceiveM hrun l bi.regIdA bi.hdr) (2 + 1) qep _ q' _
  rcases sq with (((_ | _) | ⟨p, _⟩) | ⟨p, _⟩) | _ <;> try exact hStd _
  · cases p <;> exact AgreeS2.ite (AgreeS2.refl _) (hStd _)
  · cases p <;>
      [exact AgreeS2.ite (AgreeS2.refl _) (hStd _);
       exact AgreeS2.ite (AgreeS2.bind (hStd _) fun _ => AgreeS2.refl _)
         (AgreeS2.ite (AgreeS2.refl _) (AgreeS2.ite (AgreeS2.refl _) (hStd _)))]

private theorem agreeS2_cliDrvImplKeygenHndlM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l LogM)) (mode : BHDrvMode S)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    AgreeS2 bad (cliDrvImplKeygenHndlM S l P (cliKeygenRunLogged run) qep decT encT ext mode t)
      (cliDrvImplKeygenHndlM S l P (cliKeygenRunLogged run₀) qep decT encT ext mode t) := by
  refine AgreeS2.add (AgreeS2.add (AgreeS2.add (fun _ => AgreeS2.refl _) ?_) ?_) ?_ t
  · intro q
    cases q with
    | initPrin _ =>
        dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
        refine AgreeS2.bind (AgreeS2.refl _) fun _ => AgreeS2.ite (AgreeS2.refl _) ?_
        exact AgreeS2.bind (AgreeS2.refl _) fun _ =>
          AgreeS2.bind (AgreeS2.lift2 (AgreeW.runLogged hrun _)) fun _ => AgreeS2.refl _
    | _ => exact AgreeS2.refl _
  · intro q
    cases q with | startDR sid =>
    unfold cliDrvCtlKeygenM cliDrvKeygenStartM
    refine AgreeS2.bind (AgreeS2.refl _) fun _ => ?_
    split; swap; · exact AgreeS2.refl _
    refine AgreeS2.bind (AgreeS2.refl _) fun _ => AgreeS2.bind (AgreeS2.refl _) fun ⟨resp1, _⟩ => ?_
    cases resp1 <;> try (dsimp only; with_reducible exact AgreeS2.refl _)
    dsimp only
    refine AgreeS2.bind (AgreeS2.refl _) fun ⟨resp2, _⟩ => ?_
    cases resp2 <;> try (dsimp only; with_reducible exact AgreeS2.refl _)
    dsimp only
    refine AgreeS2.bind (AgreeS2.refl _) fun _ => ?_
    repeat (first | (split_ifs <;> try (with_reducible exact AgreeS2.refl _))
                  | (split <;> try (with_reducible exact AgreeS2.refl _)))
    all_goals
      refine AgreeS2.bind (AgreeS2.lift2 (AgreeW.map _ (AgreeW.runLogged hrun _))) fun stA0? => ?_
      cases stA0? <;>
        [exact AgreeS2.refl _; (dsimp only [SMSchemeRM.initState, cliKeygenSchemeM]; exact AgreeS2.refl _)]
  · intro ⟨i, sq⟩
    dsimp only [cliDrvSMKeygenHndlM]
    refine AgreeS2.bind (AgreeS2.refl _) fun ds => ?_
    cases ds.insts[i]? with
    | none => exact agreeS2_cliDrvSMKeygenM hrun S l qep decT encT ext ⟨i, sq⟩
    | some bi =>
        dsimp only
        cases bi.gs with
        | none => exact agreeS2_cliDrvSMKeygenM hrun S l qep decT encT ext ⟨i, sq⟩
        | some gs =>
            dsimp only
            exact AgreeS2.ite (AgreeS2.refl _)
              (agreeS2_cliDrvSMKeygenM hrun S l qep decT encT ext ⟨i, sq⟩)

/-- Two runners agreeing off `bad` induce identical event probabilities on all `bad`-free logs in
`cliPqxdhHndlExpFlaggedWithKeygen`. -/
theorem cliPqxdhHndlExpFlaggedWithKeygen_agree (S : SignalPqxdh.Setup) {run run₀ : CliRun}
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512))
    {bad : Inputs → Prop} (hrun : ∀ i, ¬ bad i → run i = run₀ i)
    (p : Bool × List Inputs → Prop) :
    Pr{let z ← cliPqxdhHndlExpFlaggedWithKeygen S run M W l qep decT encT A}[
        p z ∧ ¬ (∃ i ∈ z.2, bad i)] =
      Pr{let z ← cliPqxdhHndlExpFlaggedWithKeygen S run₀ M W l qep decT encT A}[
        p z ∧ ¬ (∃ i ∈ z.2, bad i)] := by
  have hnot (z : Bool × List Inputs) : ¬ (∃ i ∈ z.2, bad i) ↔ GoodLog bad z.2 :=
    ⟨fun h i hi hb => h ⟨i, hi, hb⟩, fun hg ⟨i, hi, hb⟩ => hg i hi hb⟩
  rw [prEvent_congr _ _ (fun z => p z ∧ GoodLog bad z.2) (fun z => and_congr_right fun _ => hnot z),
      prEvent_congr _ _ (fun z => p z ∧ GoodLog bad z.2) (fun z => and_congr_right fun _ => hnot z)]
  unfold cliPqxdhHndlExpFlaggedWithKeygen runCliKeygenHndlDriverLogged
  refine AgreeW.bind (AgreeW.refl _) (fun b => AgreeW.bind
    (AgreeS2.simulateQ _ _ (agreeS2_cliDrvImplKeygenHndlM hrun S l (modelPrimsWithKeygen M W) qep
      decT encT (liftQueryImplStateT2 (n := LogM) bhNoExtWithSpqr) (fun _ _ _ _ _ => some b))
      A.run {} (SignalPqxdh.KeyIndState.empty S true))
    (fun _ => AgreeW.refl _)) p

/-- Clean off-`bad` advantage transfer for `cliPqHndlExpWithKeygen`. -/
theorem cliPqHndlWithKeygenAdvantage_le_add_badProb (S : SignalPqxdh.Setup)
    {run run₀ : CliRun} (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512))
    {bad : Inputs → Prop} (hrun : ∀ i, ¬ bad i → run i = run₀ i) :
    CliPqxdhHndlWithKeygenAdvantage S run M W l qep decT encT A ≤
      CliPqxdhHndlWithKeygenAdvantage S run₀ M W l qep decT encT A +
        2 * CliPqxdhHndlWithKeygenFlagProb S run M W l qep decT encT A bad := by
  unfold CliPqxdhHndlWithKeygenAdvantage CliPqxdhHndlWithKeygenFlagProb
  rw [← cliPqxdhHndlExpFlaggedWithKeygen_faithful S run M W l qep decT encT A,
      ← cliPqxdhHndlExpFlaggedWithKeygen_faithful S run₀ M W l qep decT encT A]
  exact boolBias_le_add_two_mul_of_boolDist_le _ _ _
    (boolDist_fst_le_prEvent_of_agree _ _ (fun z => ∃ i ∈ z.2, bad i)
      (fun p => cliPqxdhHndlExpFlaggedWithKeygen_agree S M W l qep decT encT A hrun p))

/-! ## 3. `guardPostCorrCli` equivalence for `cliDrvSMKeygenHndlM` & honest-send-coins preservation -/

/-- Keygen HNDL driver using standard `cliDrvSMKeygenM` (with `.revealDhSecrets` enabled on
`cliDrvKeygenHndlKiM`). -/
@[expose] def cliDrvImplKeygenHndlStdSmM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KeygenCliDrvMT S l M) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l M) +
    cliDrvKeygenHndlKiM S l P runM +
    cliDrvCtlKeygenM S l P runM mode +
    cliDrvSMKeygenM S l runM qep decT encT ext

/-- Input-logged keygen HNDL experiment with standard `cliDrvSMKeygenM`. -/
@[expose] def cliPqxdhHndlStdSmExpFlaggedWithKeygen (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ProbComp (Bool × List Inputs) :=
  WriterT.run do
    let P := modelPrimsWithKeygen M W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      ((simulateQ (cliDrvImplKeygenHndlStdSmM S l P (cliKeygenRunLogged run) qep decT encT
          (liftQueryImplStateT2 (n := WriterT (List Inputs) ProbComp)
            (bhNoExtWithSpqr : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l)))
          (fun _ _ _ _ _ => some b))
        A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || keygenDriverSomeInstanceWon ds b)

private def KgCorrSync {S : SignalPqxdh.Setup} {l : Nat}
    (corr : ℕ → Bool) (ds : KeygenCliDriverState S l) : Prop :=
  ∀ i, corr i = match ds.insts[i]? with
    | some bi => match bi.gs with | some gs => gs.tL.isSome | none => false
    | none => false

private theorem kgCorrSync_empty {S : SignalPqxdh.Setup} {l : Nat} :
    KgCorrSync (S := S) (l := l) (fun _ => false) {} := fun _ => by simp

private theorem kgCorrSync_append_init {S : SignalPqxdh.Setup} {l : Nat}
    {corr : ℕ → Bool} {ds : KeygenCliDriverState S l} (hSync : KgCorrSync corr ds)
    (bi : KeygenCliInst S l) (htL : ∀ gs, bi.gs = some gs → gs.tL = none)
    (im0 : ModelDriverInstanceMeta S) :
    KgCorrSync corr { ds with insts := ds.insts ++ [bi], instMeta := ds.instMeta ++ [im0] } := by
  intro j
  by_cases hlt : j < ds.insts.length
  · rw [List.getElem?_append_left hlt]; exact hSync j
  · have hnone : ds.insts[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
    have hcj : corr j = false := by simpa [hnone] using hSync j
    rw [hcj, List.getElem?_append_right (Nat.le_of_not_lt hlt)]
    cases hsub : j - ds.insts.length with
    | zero =>
        simp only [List.getElem?_cons_zero]
        cases hgs : bi.gs with
        | none => rfl
        | some gs => simp [htL gs hgs]
    | succ k => simp

private theorem kgCorrSync_set_gs {S : SignalPqxdh.Setup} {l : Nat}
    {corr : ℕ → Bool} {ds : KeygenCliDriverState S l} (hSync : KgCorrSync corr ds)
    {i : ℕ} {bi : KeygenCliInst S l} (hget : ds.insts[i]? = some bi)
    (gs' : GameState KeygenCliPartyState (Plain l) Bytes) (im' : ModelDriverInstanceMeta S) :
    KgCorrSync (Function.update corr i gs'.tL.isSome)
      { ds with insts := ds.insts.set i { bi with gs := some gs' },
                instMeta := ds.instMeta.set i im' } := by
  have hi : i < ds.insts.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
  intro j
  by_cases hji : j = i
  · subst hji; simp [Function.update, List.getElem?_set_self hi]
  · rw [Function.update_of_ne hji, List.getElem?_set_ne (Ne.symm hji)]; exact hSync j

private theorem epMgmt_tL_eq_none_kg {St Msg C : Type}
    (s s₁ : GameState St Msg C) (Δ qep : ℕ) (P : Party) (bad : Bool)
    (htL : s.tL = none) (h : s.epMgmt Δ qep P bad = some s₁) : s₁.tL = none := by
  simp only [GameState.epMgmt, GameState.safeCh, CryptoGames.SM.healedBy, htL, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> injection h with h' <;> subst h' <;> first | rfl | exact htL

private theorem cliOracleImplRM_nonCorr_tL_cont_kg {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] {Key St' St Msg Coins RCoins C γ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (proj : St' → St) (sm : SMSchemeRM M Key St' Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C)
    (qn : ((Party × Msg × Option Coins ⊕ Party × Msg × Msg × Option Coins) ⊕ Party × C) ⊕ Party × C)
    (gs : GameState St' Msg C) (htL : gs.tL = none)
    (k₁ k₂ : (CryptoGames.SM.spec St Msg Coins C).Range (.inl qn) × GameState St' Msg C → M γ)
    (hnonCorr : ∀ r gs', gs'.tL = none → k₁ (r, gs') = k₂ (r, gs')) :
    (((cliOracleImplRM proj sm Δ qep cfg (.inl qn)).run gs) >>= k₁) =
      (((cliOracleImplRM proj sm Δ qep cfg (.inl qn)).run gs) >>= k₂) := by
  rcases qn with ((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩
  · change ((transmitRM sm Δ qep cfg (P, m, r)).run gs >>= k₁) =
      ((transmitRM sm Δ qep cfg (P, m, r)).run gs >>= k₂)
    unfold transmitRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> try (simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL)
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun ⟨coins, bad⟩ => ?_)
    cases hep : gs.epMgmt Δ qep P bad with
    | none => simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    | some s₁ =>
        have htL1 := epMgmt_tL_eq_none_kg gs s₁ Δ qep P bad htL hep
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        exact congrArg (_ >>= ·) (funext fun _ => by
          simp only [StateT.run_set, StateT.run_pure, pure_bind]; exact hnonCorr _ _ htL1)
  · change ((challRM sm Δ qep cfg (P, m₀, m₁, r)).run gs >>= k₁) =
      ((challRM sm Δ qep cfg (P, m₀, m₁, r)).run gs >>= k₂)
    unfold challRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases h1 : (!cfg.sendOK gs P) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : gs.win = true
    · simp only [h2, ↓reduceIte, StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun ⟨coins, bad⟩ => ?_)
    cases hep : gs.epMgmt Δ qep P bad with
    | none => simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    | some s₁ =>
        have htL1 := epMgmt_tL_eq_none_kg gs s₁ Δ qep P bad htL hep
        dsimp only
        by_cases h3 : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P)) = true
        · simp only [h3, ↓reduceIte, StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
        simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_lift, bind_assoc, pure_bind]
        exact congrArg (_ >>= ·) (funext fun _ => by
          simp only [StateT.run_set, StateT.run_pure, pure_bind]; exact hnonCorr _ _ htL1)
  · change ((deliverRM sm cfg (P, c)).run gs >>= k₁) = ((deliverRM sm cfg (P, c)).run gs >>= k₂)
    unfold deliverRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    cases gs.inTransit P.other c with
    | none => simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    | some rec =>
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun out => ?_))
        cases out <;> (dsimp only; split_ifs <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind];
           exact hnonCorr _ _ htL))
  · change ((injectRM sm Δ qep cfg (P, c)).run gs >>= k₁) =
      ((injectRM sm Δ qep cfg (P, c)).run gs >>= k₂)
    unfold injectRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun out => ?_))
    cases out with
    | none =>
        simp only [StateT.run_pure, pure_bind]
        exact hnonCorr _ _ htL
    | some _ =>
        dsimp only
        split_ifs <;>
          (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind];
           exact hnonCorr _ _ htL)

private theorem cliOracleImplRM_corr_tL_cont_kg {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M]
    (hlift : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : M α) = pure a)
    {Key St' St Msg Coins RCoins C γ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (proj : St' → St) (sm : SMSchemeRM M Key St' Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C) (P : Party) (gs : GameState St' Msg C)
    (k₁ k₂ : Option St × GameState St' Msg C → M γ)
    (hcorr : ∀ r gs', gs'.tL.isSome = (gs.tL.isSome || r.isSome) → k₁ (r, gs') = k₂ (r, gs')) :
    (((cliOracleImplRM proj sm Δ qep cfg (.inr P)).run gs) >>= k₁) =
      (((cliOracleImplRM proj sm Δ qep cfg (.inr P)).run gs) >>= k₂) := by
  change ((liftM ((Option.map proj <$> CryptoGames.SM.corrR cfg P).run gs) : M _) >>= k₁) =
    ((liftM ((Option.map proj <$> CryptoGames.SM.corrR cfg P).run gs) : M _) >>= k₂)
  rw [StateT.run_map]
  unfold CryptoGames.SM.corrR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hcond :
    (gs.win || !(gs.corrAllowed P) || (cfg.r1 && CryptoGames.SM.inWindow gs P) || !(cfg.corrOK gs P)) = true
  · simp only [hcond, ↓reduceIte, StateT.run_pure, map_pure, Option.map_none, hlift, pure_bind]
    exact hcorr none gs (by simp)
  · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_set, StateT.run_pure, pure_bind, map_pure, Option.map_some, hlift]
    exact hcorr (some (proj (gs.st P))) (gs.afterCorr P) (by
      cases h : gs.tL <;> simp [CryptoGames.SM.GameState.afterCorr, CryptoGames.SM.GameState.leak, h])

private theorem keygenStateT_run_liftM {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] {S : SignalPqxdh.Setup} {α : Type}
    (x : ProbComp α) (st : SignalPqxdh.KeyIndState S) :
    ((liftM x : StateT (SignalPqxdh.KeyIndState S) M α).run st) =
      (liftM x : M α) >>= fun a => pure (a, st) := by
  simp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.run_lift]

private theorem keygenCliDrvMT_run_liftM {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] {S : SignalPqxdh.Setup} {l : ℕ} {α : Type}
    (x : ProbComp α) (ds : KeygenCliDriverState S l) (st : SignalPqxdh.KeyIndState S) :
    (((StateT.lift (liftM x) : KeygenCliDrvMT S l M α).run ds).run st) =
      (liftM x : M α) >>= fun a => pure ((a, ds), st) := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, keygenStateT_run_liftM,
    bind_assoc, pure_bind]

private theorem keygenCliDrvMT_run_liftM2 {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] {S : SignalPqxdh.Setup} {l : ℕ} {α : Type}
    (x : ProbComp α) (ds : KeygenCliDriverState S l) (st : SignalPqxdh.KeyIndState S) :
    (((liftM x : KeygenCliDrvMT S l M α).run ds).run st) =
      (liftM x : M α) >>= fun a => pure ((a, ds), st) := by
  simp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
    StateT.run_lift, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]

private theorem kgDrvKeygenHndlKiM_preserves_insts {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] {S : SignalPqxdh.Setup} {l : Nat} {γ : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome))
    (q : (SignalPqxdh.keyIndSpec S).Domain) (ds : KeygenCliDriverState S l)
    (st : SignalPqxdh.KeyIndState S)
    (k₁ k₂ : (SignalPqxdh.keyIndSpec S).Range q → KeygenCliDriverState S l →
      SignalPqxdh.KeyIndState S → M γ)
    (hk : ∀ r ds' st', ds'.insts = ds.insts → k₁ r ds' st' = k₂ r ds' st') :
    ((((cliDrvKeygenHndlKiM S l P runM q).run ds).run st) >>= fun z => k₁ z.1.1 z.1.2 z.2) =
      ((((cliDrvKeygenHndlKiM S l P runM q).run ds).run st) >>= fun z => k₂ z.1.1 z.1.2 z.2) := by
  have hPure : ∀ (r : (SignalPqxdh.keyIndSpec S).Range q) (st' : SignalPqxdh.KeyIndState S),
      (((pure r : KeygenCliDrvMT S l M _).run ds).run st' >>= fun z => k₁ z.1.1 z.1.2 z.2) =
        (((pure r : KeygenCliDrvMT S l M _).run ds).run st' >>= fun z => k₂ z.1.1 z.1.2 z.2) :=
    fun r st' => by simp only [StateT.run_pure, pure_bind]; exact hk r ds st' rfl
  have hMirr : ∀ (f : KeygenCliDriverState S l → KeygenCliDriverState S l)
      (hf : ∀ d, (f d).insts = d.insts)
      (r : (SignalPqxdh.keyIndSpec S).Range q) (st' : SignalPqxdh.KeyIndState S),
      ((((modify f >>= fun _ => pure r : KeygenCliDrvMT S l M _).run ds).run st') >>=
          fun z => k₁ z.1.1 z.1.2 z.2) =
        ((((modify f >>= fun _ => pure r : KeygenCliDrvMT S l M _).run ds).run st') >>=
          fun z => k₂ z.1.1 z.1.2 z.2) := fun f hf r st' => by
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
    exact hk r (f ds) st' (hf ds)
  have hMirrInsts : ∀ q' r' (d : KeygenCliDriverState S l),
      (CryptoVerification.E2E.keygenDrvMirror d q' r').insts = d.insts := fun q' r' d => by
    unfold CryptoVerification.E2E.keygenDrvMirror
    cases q' <;> cases r' <;> rfl
  have hInit : ∀ sid u bnd,
      ((((cliDrvKeygenInitiateM S P sid u bnd).run ds).run st) >>= fun z =>
          k₁ z.1.1 (CryptoVerification.E2E.keygenDrvMirror z.1.2 q z.1.1) z.2) =
        ((((cliDrvKeygenInitiateM S P sid u bnd).run ds).run st) >>= fun z =>
          k₂ z.1.1 (CryptoVerification.E2E.keygenDrvMirror z.1.2 q z.1.1) z.2) := by
    intro sid u bnd
    unfold cliDrvKeygenInitiateM
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
    split
    · simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
    | some p =>
      cases hf : SignalPqxdh.findHonestPrincipal P st.principals bnd.ikB <;> (
        dsimp only
        split
        · simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
        split
        · simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
        simp only [StateT.run_bind, keygenCliDrvMT_run_liftM, bind_assoc, pure_bind]
        refine congrArg (_ >>= ·) (funext fun t_init => ?_)
        split
        · simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
        cases P.kemEncaps bnd.pqspkB (CryptoVerification.E2E.tapeKemCoins t_init) with
        | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
        | some enc =>
          dsimp only; simp only [StateT.run_bind, keygenCliDrvMT_run_liftM, bind_assoc, pure_bind]
          refine congrArg (_ >>= ·) (funext fun ⟨_, _⟩ => ?_)
          cases SignalPqxdh.keyIndPartnerRandKey? P st.respSessions _ with
          | some _ =>
              dsimp only
              simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_modify,
                StateT.run_pure, pure_bind, bind_assoc]
              exact hk _ _ _ (hMirrInsts _ _ _)
          | none =>
              dsimp only
              simp only [StateT.run_bind, keygenCliDrvMT_run_liftM, bind_assoc, pure_bind]
              refine congrArg (_ >>= ·) (funext fun _ => ?_)
              simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_modify,
                StateT.run_pure, pure_bind]
              exact hk _ _ _ (hMirrInsts _ _ _))
  have hAccOpk : ∀ k j o hdr,
      ((((cliDrvKeygenAcceptOpkM S P k j o hdr).run ds).run st) >>= fun z =>
          k₁ z.1.1 (CryptoVerification.E2E.keygenDrvMirror z.1.2 q z.1.1) z.2) =
        ((((cliDrvKeygenAcceptOpkM S P k j o hdr).run ds).run st) >>= fun z =>
          k₂ z.1.1 (CryptoVerification.E2E.keygenDrvMirror z.1.2 q z.1.1) z.2) := by
    intro k j o hdr
    unfold cliDrvKeygenAcceptOpkM
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
    split_ifs <;> try (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _))
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
    | some _ =>
      dsimp only
      cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
      | some b =>
        dsimp only
        cases st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
        | some _ =>
          dsimp only
          split_ifs
          · simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
          cases SignalPqxdh.Model.acceptKeys P _ with
          | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
          | some _ =>
            dsimp only
            cases P.kemDecaps b.2.pqspkSk hdr.kemCt with
            | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
            | some _ =>
              dsimp only; simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
              refine congrArg (_ >>= ·) (funext fun ⟨_, _⟩ => ?_)
              simp only [StateT.run_set, 
                pure_bind]
              refine congrArg (_ >>= ·) (funext fun ⟨_, _⟩ => ?_)
              cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk <;>
                (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _))
  have hAccNoOpk : ∀ k j rIdx hdr,
      ((((cliDrvKeygenAcceptNoOpkM S P k j rIdx hdr).run ds).run st) >>= fun z =>
          k₁ z.1.1 (CryptoVerification.E2E.keygenDrvMirror z.1.2 q z.1.1) z.2) =
        ((((cliDrvKeygenAcceptNoOpkM S P k j rIdx hdr).run ds).run st) >>= fun z =>
          k₂ z.1.1 (CryptoVerification.E2E.keygenDrvMirror z.1.2 q z.1.1) z.2) := by
    intro k j rIdx hdr
    unfold cliDrvKeygenAcceptNoOpkM
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
    split_ifs <;> try (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _))
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
    | some _ =>
      dsimp only
      cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
      | some b =>
        dsimp only
        cases SignalPqxdh.Model.acceptKeys P _ with
        | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
        | some _ =>
          dsimp only
          cases P.kemDecaps b.2.pqspkSk hdr.kemCt with
          | none => simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _)
          | some _ =>
            dsimp only; simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
            refine congrArg (_ >>= ·) (funext fun ⟨_, _⟩ => ?_)
            simp only [StateT.run_set, 
              pure_bind]
            refine congrArg (_ >>= ·) (funext fun ⟨_, _⟩ => ?_)
            cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk <;>
              (simp only [StateT.run_pure, pure_bind]; exact hk _ _ _ (hMirrInsts _ _ _))
  cases q with
  | revealDhSecrets =>
      simp only [cliDrvKeygenHndlKiM, SignalPqxdh.pqxdhKeyIndImpl, StateT.run_lift,
        StateT.run_bind, StateT.run_pure, Bool.false_eq_true, ↓reduceIte,
        bind_assoc, pure_bind]
      exact congrArg (_ >>= ·) (funext fun ⟨r, st'⟩ => hk r ds st' rfl)
  | testSession _ => exact hPure .noneResp st
  | initPrin u =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, 
        pure_bind, bind_assoc]
      split_ifs; · exact hPure .noneResp st
      simp only [StateT.run_bind, StateT.run_lift, keygenStateT_run_liftM,
        pure_bind, bind_assoc]
      refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun o => ?_))
      repeat (split <;> try exact hPure .noneResp _)
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_modify,
        StateT.run_pure, pure_bind, bind_assoc]
      exact hk _ _ _ rfl
  | genSPK u j =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
      repeat (first | (split_ifs; · exact hPure .noneResp st) | (split <;> try exact hPure .noneResp st)
                    | simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc])
      simp only [StateT.run_set, StateT.run_modify,
        StateT.run_pure, pure_bind]
      exact hk _ _ _ (hMirrInsts _ _ _)
  | genOPK u j o =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc]
      repeat (first | (split_ifs; · exact hPure .noneResp st) | (split <;> try exact hPure .noneResp st)
                    | simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc])
      simp only [StateT.run_set, StateT.run_modify,
        StateT.run_pure, pure_bind]
      exact hk _ _ _ (hMirrInsts _ _ _)
  | initiateOPK u i bnd =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs; · exact hPure .noneResp st
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
      exact hInit (.sendOPK u i) u bnd
  | initiateNoOPK u i bnd =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs; · exact hPure .noneResp st
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
      exact hInit (.sendNoOPK u i) u bnd
  | acceptOPK k j o hdr =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs; · exact hPure .noneResp st
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
      exact hAccOpk k j o hdr
  | acceptNoOPK k j rIdx hdr =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs; · exact hPure .noneResp st
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
      exact hAccNoOpk k j rIdx hdr
  | roQuery _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind]
      exact congrArg (_ >>= ·) (funext fun ⟨_, _⟩ => hk _ ds _ rfl)
  | corruptIK u =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs; · exact hPure .noneResp st
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
        pure_bind]
      exact congrArg (_ >>= ·) (funext fun ⟨r, st'⟩ => hk r _ st' (hMirrInsts _ _ _))
  | registerKey _ | revealSpkSk _ _ | revealSessionKey _ =>
      dsimp only [cliDrvKeygenHndlKiM, cliDrvKeygenKiM]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc,
        pure_bind]
      exact congrArg (_ >>= ·) (funext fun ⟨r, st'⟩ => hk r _ st' (hMirrInsts _ _ _))

private theorem kgDrvKeygenStartM_corrSync {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] {S : SignalPqxdh.Setup} {l : Nat} {γ : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) (corr : ℕ → Bool) (ds : KeygenCliDriverState S l)
    (st : SignalPqxdh.KeyIndState S) (hSync : KgCorrSync corr ds)
    (k₁ k₂ : Option ℕ → KeygenCliDriverState S l → SignalPqxdh.KeyIndState S → M γ)
    (hk : ∀ r ds' st', KgCorrSync corr ds' → k₁ r ds' st' = k₂ r ds' st') :
    ((((cliDrvKeygenStartM S l P runM mode sid).run ds).run st) >>= fun z => k₁ z.1.1 z.1.2 z.2) =
      ((((cliDrvKeygenStartM S l P runM mode sid).run ds).run st) >>= fun z => k₂ z.1.1 z.1.2 z.2) := by
  have hNone : ∀ st',
      ((((pure none : KeygenCliDrvMT S l M (Option ℕ)).run ds).run st') >>= fun z => k₁ z.1.1 z.1.2 z.2) =
        ((((pure none : KeygenCliDrvMT S l M (Option ℕ)).run ds).run st') >>= fun z => k₂ z.1.1 z.1.2 z.2) :=
    fun st' => by simp only [StateT.run_pure, pure_bind]; exact hk none ds st' hSync
  unfold cliDrvKeygenStartM
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases CryptoVerification.E2E.keygenDrvGuard ds sid with
  | none => exact hNone st
  | some g =>
  rcases g with ⟨hdr, bnd, u_resp, j_resp⟩
  dsimp only
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, keygenStateT_run_liftM,
    bind_assoc, pure_bind]
  refine congrArg (_ >>= ·) (funext fun ⟨resp1, st1⟩ => ?_)
  cases resp1 <;> try exact hNone st
  dsimp only
  simp only [StateT.run_bind, StateT.run_lift, keygenStateT_run_liftM, bind_assoc, pure_bind]
  refine congrArg (_ >>= ·) (funext fun ⟨resp2, st2⟩ => ?_)
  cases resp2 <;> try exact hNone st
  dsimp only
  simp only [StateT.run_bind, StateT.run_lift, keygenStateT_run_liftM, bind_assoc, pure_bind]
  refine congrArg (_ >>= ·) (funext fun t_dr => ?_)
  split <;> try exact hNone st
  split <;> try exact hNone st
  split <;> try exact hNone st
  cases hdr.opkId? with
  | none =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      repeat (split <;> try exact hNone st)
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine congrArg (_ >>= ·) (funext fun stA0? => ?_)
      cases stA0? with
      | none => exact hNone st
      | some stA0 =>
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc,
            pure_bind]
          exact hk _ _ _ (kgCorrSync_append_init hSync _
            (fun gs hgs => by rcases Option.map_eq_some_iff.mp hgs with ⟨_, _, rfl⟩; rfl) _)
  | some opkId =>
      dsimp only
      by_cases h0 : (opkId.toNat == 0) = true
      · simp only [h0, ↓reduceIte, Bool.not_false]; exact hNone st
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        cases st2.opkEntries.find? (fun x => x.1 == (u_resp.val, j_resp.val, opkId.toNat - 1)) with
        | none => simp only [Bool.not_false, ↓reduceIte]; exact hNone st
        | some entry =>
            dsimp only
            simp only [Bool.not_not]
            by_cases hCons : entry.2.consumed = true
            · simp only [hCons, ↓reduceIte]; exact hNone st
            · simp only [hCons, Bool.false_eq_true, ↓reduceIte]
              repeat (split <;> try exact hNone st)
              simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
              refine congrArg (_ >>= ·) (funext fun stA0? => ?_)
              cases stA0? with
              | none => exact hNone st
              | some stA0 =>
                  simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
                    bind_assoc, pure_bind]
                  exact hk _ _ _ (kgCorrSync_append_init hSync _
                    (fun gs hgs => by rcases Option.map_eq_some_iff.mp hgs with ⟨_, _, rfl⟩; rfl) _)

private theorem guardPostCorrCli_run'_pass {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (q : (cliGameSpec S ℓ (BitVec 512)).Domain)
    (hq : match q with | .inr _ => False | _ => True)
    (mx : (cliGameSpec S ℓ (BitVec 512)).Range q → OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (corr : ℕ → Bool) :
    ((simulateQ guardPostCorrCliStep (liftM (OracleSpec.query q) >>= mx)).run' corr) =
      liftM (OracleSpec.query q) >>= fun r => (simulateQ guardPostCorrCliStep (mx r)).run' corr := by
  rcases q with ((u | kq) | cq) | sm
  · simp only [StateT.run', simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      guardPostCorrCliStep, monadLift_self, 
      ]
    rfl
  · simp only [StateT.run', simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      guardPostCorrCliStep, monadLift_self, 
      ]
    rfl
  · simp only [StateT.run', simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      guardPostCorrCliStep, monadLift_self, 
      ]
    rfl
  · exact False.elim hq

private theorem guardPostCorrCli_run'_smL {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (i : ℕ)
    (sqL : ((Party × Plain ℓ × Option (BitVec 512) ⊕ Party × Plain ℓ × Plain ℓ × Option (BitVec 512)) ⊕
        Party × Bytes) ⊕ Party × Bytes)
    (mx : (cliGameSpec S ℓ (BitVec 512)).Range (.inr (i, .inl sqL)) → OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (corr : ℕ → Bool) :
    ((simulateQ guardPostCorrCliStep
      (liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inl sqL))) >>= mx)).run' corr) =
      if corr i then (simulateQ guardPostCorrCliStep (mx (bhSmDefaultWithSpqr (.inl sqL)))).run' corr
      else liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inl sqL))) >>=
        fun r => (simulateQ guardPostCorrCliStep (mx r)).run' corr := by
  change Prod.fst <$> ((simulateQ guardPostCorrCliStep
    (liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inl sqL))) >>= mx)).run corr) = _
  rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, guardPostCorrCliStep,
    StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp only [StateT.run_pure, pure_bind]; rfl
  · simp only [StateT.run_lift, map_bind, bind_assoc, pure_bind]; rfl

private theorem guardPostCorrCli_run'_corr {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (i : ℕ) (P' : Party)
    (mx : (cliGameSpec S ℓ (BitVec 512)).Range (.inr (i, .inr P')) → OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
    (corr : ℕ → Bool) :
    ((simulateQ guardPostCorrCliStep
      (liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P'))) >>= mx)).run' corr) =
      liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P'))) >>=
        fun r => (simulateQ guardPostCorrCliStep (mx r)).run'
          (if r.isSome then Function.update corr i true else corr) := by
  change Prod.fst <$> ((simulateQ guardPostCorrCliStep
    (liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P'))) >>= mx)).run corr) = _
  rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, guardPostCorrCliStep,
    StateT.run_bind, StateT.run_lift, map_bind, bind_assoc, pure_bind]
  change (liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P'))) :
      OracleComp (cliGameSpec S ℓ (BitVec 512)) _) >>= _ =
    (liftM (OracleSpec.query (spec := cliGameSpec S ℓ (BitVec 512)) (.inr (i, .inr P'))) :
      OracleComp (cliGameSpec S ℓ (BitVec 512)) _) >>= _
  refine bind_congr fun r => ?_
  cases r <;> (simp [StateT.run', StateT.run_bind, StateT.run_modify, StateT.run_pure,
    map_eq_bind_pure_comp]; rfl)

private theorem bhAlignTransForBob_tL_kg {St Msg : Type} (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes) (gs : GameState St Msg Bytes) :
    (CryptoVerification.E2E.bhAlignTransForBob bobAcc regIdA hdr c gs).tL = gs.tL := by
  unfold CryptoVerification.E2E.bhAlignTransForBob
  split_ifs
  · rfl
  · cases CryptoVerification.E2E.bhPartneredInnerBytes true regIdA hdr c <;> rfl

private theorem cliDrvImplKeygenHndlM_unif {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S)
    (u : unifSpec.Domain) :
    cliDrvImplKeygenHndlM S l P runM qep decT encT ext mode (.inl (.inl (.inl u))) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l M) u := rfl

private theorem cliDrvImplKeygenHndlStdSmM_unif {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S)
    (u : unifSpec.Domain) :
    cliDrvImplKeygenHndlStdSmM S l P runM qep decT encT ext mode (.inl (.inl (.inl u))) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l M) u := rfl

private theorem cliDrvImplKeygenHndlM_ki {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S)
    (kq : (SignalPqxdh.keyIndSpec S).Domain) :
    cliDrvImplKeygenHndlM S l P runM qep decT encT ext mode (.inl (.inl (.inr kq))) =
      cliDrvKeygenHndlKiM S l P runM kq := rfl

private theorem cliDrvImplKeygenHndlStdSmM_ki {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S)
    (kq : (SignalPqxdh.keyIndSpec S).Domain) :
    cliDrvImplKeygenHndlStdSmM S l P runM qep decT encT ext mode (.inl (.inl (.inr kq))) =
      cliDrvKeygenHndlKiM S l P runM kq := rfl

private theorem cliDrvImplKeygenHndlM_ctl {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S)
    (cq : (CryptoVerification.E2E.bhDrCtlSpec S).Domain) :
    cliDrvImplKeygenHndlM S l P runM qep decT encT ext mode (.inl (.inr cq)) =
      cliDrvCtlKeygenM S l P runM mode cq := rfl

private theorem cliDrvImplKeygenHndlStdSmM_ctl {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S)
    (cq : (CryptoVerification.E2E.bhDrCtlSpec S).Domain) :
    cliDrvImplKeygenHndlStdSmM S l P runM qep decT encT ext mode (.inl (.inr cq)) =
      cliDrvCtlKeygenM S l P runM mode cq := rfl

private theorem cliDrvImplKeygenHndlM_inr {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S)
    (q : (cliGameDrSpec l (BitVec 512)).Domain) :
    cliDrvImplKeygenHndlM S l P runM qep decT encT ext mode (.inr q) =
      cliDrvSMKeygenHndlM S l runM qep decT encT ext q := rfl

private theorem cliDrvImplKeygenHndlStdSmM_inr {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S)
    (q : (cliGameDrSpec l (BitVec 512)).Domain) :
    cliDrvImplKeygenHndlStdSmM S l P runM qep decT encT ext mode (.inr q) =
      cliDrvSMKeygenM S l runM qep decT encT ext q := rfl

private theorem simulateQ_keygenHndl_eq_guardPostCorrCli {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M]
    (hlift : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : M α) = pure a)
    {S : SignalPqxdh.Setup} {l : Nat} {Pt α γ : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (oa : OracleComp (cliGameSpec S l (BitVec 512)) α) (corr : ℕ → Bool)
    (ds : KeygenCliDriverState S l) (st : SignalPqxdh.KeyIndState S) (hSync : KgCorrSync corr ds)
    (k : α → KeygenCliDriverState S l → SignalPqxdh.KeyIndState S → M γ) :
    ((((simulateQ (cliDrvImplKeygenHndlM S l P runM qep decT encT
          (liftQueryImplStateT2 (n := M) (bhNoExtWithSpqr : QueryImpl _ (KeygenCliDrvM S l))) mode)
        oa).run ds).run st) >>= fun z => k z.1.1 z.1.2 z.2) =
      ((((simulateQ (cliDrvImplKeygenHndlStdSmM S l P runM qep decT encT
            (liftQueryImplStateT2 (n := M) (bhNoExtWithSpqr : QueryImpl _ (KeygenCliDrvM S l))) mode)
          ((simulateQ guardPostCorrCliStep oa).run' corr)).run ds).run st) >>=
        fun z => k z.1.1 z.1.2 z.2) := by
  induction oa using OracleComp.inductionOn generalizing corr ds st with
  | pure a =>
      have hp : ((simulateQ guardPostCorrCliStep (pure a : OracleComp (cliGameSpec S l (BitVec 512)) α)).run' corr) =
          pure a := by
        rw [simulateQ_pure]
        change Prod.fst <$> ((pure a : StateT (ℕ → Bool) (OracleComp (cliGameSpec S l (BitVec 512))) α).run corr) =
          pure a
        simp [StateT.run_pure]
      rw [hp]
      simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
      rcases q with ((u | kq) | cq) | ⟨i, sq⟩
      · rw [guardPostCorrCli_run'_pass (.inl (.inl (.inl u))) trivial mx corr,
          simulateQ_query_bind, simulateQ_query_bind]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, StateT.run_bind,
          bind_assoc]
        rw [cliDrvImplKeygenHndlM_unif, cliDrvImplKeygenHndlStdSmM_unif]
        simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, keygenCliDrvMT_run_liftM2,
          bind_assoc, pure_bind]
        exact bind_congr fun r => ih r corr ds st hSync
      · rw [guardPostCorrCli_run'_pass (.inl (.inl (.inr kq))) trivial mx corr,
          simulateQ_query_bind, simulateQ_query_bind]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, StateT.run_bind,
          bind_assoc]
        rw [cliDrvImplKeygenHndlM_ki, cliDrvImplKeygenHndlStdSmM_ki]
        exact kgDrvKeygenHndlKiM_preserves_insts P runM kq ds st _ _ fun r ds' st' hInsts =>
          ih r corr ds' st' (fun j => by rw [hInsts]; exact hSync j)
      · cases cq with | startDR sid =>
        rw [guardPostCorrCli_run'_pass (.inl (.inr (.startDR sid))) trivial mx corr,
          simulateQ_query_bind, simulateQ_query_bind]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, StateT.run_bind,
          bind_assoc]
        rw [cliDrvImplKeygenHndlM_ctl, cliDrvImplKeygenHndlStdSmM_ctl]
        dsimp only [cliDrvCtlKeygenM]
        exact kgDrvKeygenStartM_corrSync P runM mode sid corr ds st hSync _ _ fun r ds' st' hS' =>
          ih r corr ds' st' hS'
      · rcases sq with sqL | P'
        · rw [guardPostCorrCli_run'_smL i sqL mx corr, simulateQ_query_bind]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, StateT.run_bind,
            bind_assoc]
          rw [cliDrvImplKeygenHndlM_inr]
          dsimp only [cliDrvSMKeygenHndlM]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          have hci := hSync i
          cases hinst : ds.insts[i]? with
          | none =>
              rw [hinst] at hci; dsimp only at hci
              simp only [hci, Bool.false_eq_true, ↓reduceIte, simulateQ_query_bind,
                OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, 
                StateT.run_bind, bind_assoc]
              rw [cliDrvImplKeygenHndlStdSmM_inr]
              dsimp only [cliDrvSMKeygenM]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hinst]
              split_ifs <;> (simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync)
          | some bi =>
              dsimp only
              rw [hinst] at hci; dsimp only at hci
              cases hgs : bi.gs with
              | none =>
                  dsimp only
                  rw [hgs] at hci; dsimp only at hci
                  simp only [hci, Bool.false_eq_true, ↓reduceIte, simulateQ_query_bind,
                    OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, 
                    StateT.run_bind, bind_assoc]
                  rw [cliDrvImplKeygenHndlStdSmM_inr]
                  dsimp only [cliDrvSMKeygenM]
                  simp only [StateT.run_bind, StateT.run_get, pure_bind, hinst]
                  split_ifs; · simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                  cases ds.instMeta[i]? with
                  | none => simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                  | some im =>
                      dsimp only; split_ifs
                      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                        exact ih _ corr _ st (fun j => hSync j)
                      · rw [hgs]; dsimp only
                        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                          bind_assoc, pure_bind]
                        exact bind_congr fun x => ih x.1.1 corr _ x.2 (fun j => hSync j)
              | some gs =>
                  dsimp only
                  rw [hgs] at hci; dsimp only at hci
                  cases htL : gs.tL with
                  | some _ =>
                      rw [htL] at hci; simp only [Option.isSome_some] at hci
                      simp only [hci, Option.isSome_some, Bool.not_false, Bool.and_self,
                        ↓reduceIte, StateT.run_pure, pure_bind]
                      exact ih (bhSmDefaultWithSpqr (.inl sqL)) corr ds st hSync
                  | none =>
                      rw [htL] at hci; simp only [Option.isSome_none] at hci
                      simp only [hci, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
                        ↓reduceIte, simulateQ_query_bind, OracleQuery.input_query,
                        OracleQuery.cont_query, monadLift_self, StateT.run_bind, bind_assoc]
                      rw [cliDrvImplKeygenHndlStdSmM_inr]
                      dsimp only [cliDrvSMKeygenM]
                      simp only [StateT.run_bind, StateT.run_get, pure_bind, hinst]
                      split_ifs
                      · simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                      cases ds.instMeta[i]? with
                      | none => simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                      | some im =>
                          dsimp only; split_ifs
                          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                            exact ih _ corr _ st (fun j => hSync j)
                          rw [hgs]; dsimp only
                          have hRunStd :
                              ((((cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl sqL)).run ds).run st) >>=
                                fun z => (((simulateQ (cliDrvImplKeygenHndlM S l P runM qep decT encT
                                  (liftQueryImplStateT2 (n := M) (bhNoExtWithSpqr : QueryImpl _ (KeygenCliDrvM S l))) mode)
                                  (mx z.1.1)).run z.1.2).run z.2) >>= fun z' => k z'.1.1 z'.1.2 z'.2) =
                              ((((cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl sqL)).run ds).run st) >>=
                                fun z => (((simulateQ (cliDrvImplKeygenHndlStdSmM S l P runM qep decT encT
                                  (liftQueryImplStateT2 (n := M) (bhNoExtWithSpqr : QueryImpl _ (KeygenCliDrvM S l))) mode)
                                  ((simulateQ guardPostCorrCliStep (mx z.1.1)).run' corr)).run z.1.2).run z.2) >>=
                                  fun z' => k z'.1.1 z'.1.2 z'.2) := by
                            unfold cliRunStdSMKeygenM
                            simp only [StateT.run_bind, StateT.run_lift, StateT.run_set,
                              StateT.run_pure, bind_assoc, pure_bind]
                            have htLIn : (match (Sum.inl sqL : (cliGameSmSpec l (BitVec 512)).Domain) with
                              | .inl (.inl (.inr (.B, c))) =>
                                  CryptoVerification.E2E.bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
                              | _ => gs).tL = none := by
                              rcases sqL with ((_ | _) | ⟨p, c⟩) | _ <;> try exact htL
                              cases p
                              · exact htL
                              · rw [bhAlignTransForBob_tL_kg]; exact htL
                            exact cliOracleImplRM_nonCorr_tL_cont_kg KeygenCliPartyState.bin _ (2 + 1) qep _ sqL _ htLIn _ _
                              fun r gsOut hOut => by
                                have hgs'tL : (match (Sum.inl sqL : (cliGameSmSpec l (BitVec 512)).Domain), (r, gsOut).1, (r, gsOut) with
                                  | .inl (.inl (.inr (.B, c))), some (.accepted _ _ _), _ =>
                                      match (match (Sum.inl sqL : (cliGameSmSpec l (BitVec 512)).Domain) with
                                          | .inl (.inl (.inr (.B, c))) =>
                                            CryptoVerification.E2E.bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
                                          | _ => gs).inTransit .A c with
                                      | some rMatched => { gsOut with trans := gs.trans.filter (fun rec => rec.pos != rMatched.pos) }
                                      | none => { gsOut with trans := gs.trans }
                                  | .inl (.inl (.inr (.B, _))), _, _ => { gsOut with trans := gs.trans }
                                  | _, _, _ => gsOut).tL = none := by
                                  rcases sqL with ((_ | _) | ⟨p, c⟩) | _ <;> try exact hOut
                                  cases p; · exact hOut
                                  cases r with
                                  | none => exact hOut
                                  | some rr =>
                                      cases rr <;> try exact hOut
                                      dsimp only; cases (CryptoVerification.E2E.bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs).inTransit .A c <;> exact hOut
                                refine ih r corr _ st ?_
                                have hU := kgCorrSync_set_gs hSync hinst
                                  (match (Sum.inl sqL : (cliGameSmSpec l (BitVec 512)).Domain), (r, gsOut).1, (r, gsOut) with
                                    | .inl (.inl (.inr (.B, c))), some (.accepted _ _ _), _ =>
                                        match (match (Sum.inl sqL : (cliGameSmSpec l (BitVec 512)).Domain) with
                                            | .inl (.inl (.inr (.B, c))) =>
                                              CryptoVerification.E2E.bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
                                            | _ => gs).inTransit .A c with
                                        | some rMatched => { gsOut with trans := gs.trans.filter (fun rec => rec.pos != rMatched.pos) }
                                        | none => { gsOut with trans := gs.trans }
                                    | .inl (.inl (.inr (.B, _))), _, _ => { gsOut with trans := gs.trans }
                                    | _, _, _ => gsOut)
                                  (CryptoVerification.E2E.keygenMetaAfterSM ds bi im (.inl sqL) r)
                                have hUpdEq : Function.update corr i false = corr := by
                                  funext j; by_cases hji : j = i
                                  · subst hji; simp [hci]
                                  · simp [Function.update_of_ne hji]
                                rw [hgs'tL, Option.isSome_none, hUpdEq] at hU
                                exact hU
                          rcases sqL with ((_ | _) | ⟨p, c⟩) | ⟨p, c⟩
                          · exact hRunStd
                          · exact hRunStd
                          · cases p <;> dsimp only [cliStepLocalSMKeygenM] <;> split_ifs
                            · simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                            · exact hRunStd
                            · simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                            · exact hRunStd
                          · cases p <;> dsimp only [cliStepLocalSMKeygenM]
                            · split_ifs
                              · simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                              · exact hRunStd
                            · split_ifs
                              · simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
                                unfold cliRunStdSMKeygenM
                                simp only [StateT.run_bind, StateT.run_lift, StateT.run_set,
                                  StateT.run_pure, bind_assoc, pure_bind]
                                exact cliOracleImplRM_nonCorr_tL_cont_kg KeygenCliPartyState.bin _ (2 + 1) qep _ _ gs htL _ _
                                  fun r gsOut hOut => by
                                    have hUpdEq : Function.update corr i false = corr := by
                                      funext j; by_cases hji : j = i
                                      · subst hji; simp [hci]
                                      · simp [Function.update_of_ne hji]
                                    have hSync' := kgCorrSync_set_gs hSync hinst gsOut
                                      (CryptoVerification.E2E.keygenMetaAfterSM ds bi im (.inl (.inr (.B, c))) r)
                                    rw [hOut, Option.isSome_none, hUpdEq] at hSync'
                                    exact ih _ corr _ st hSync'
                              · simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                              · simp only [StateT.run_pure, pure_bind]; exact ih _ corr ds st hSync
                              · exact hRunStd
        · rw [guardPostCorrCli_run'_corr i P' mx corr, simulateQ_query_bind, simulateQ_query_bind]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, StateT.run_bind,
            bind_assoc]
          rw [cliDrvImplKeygenHndlM_inr, cliDrvImplKeygenHndlStdSmM_inr]
          dsimp only [cliDrvSMKeygenHndlM]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          cases hinst : ds.insts[i]? with
          | none =>
              dsimp only [cliDrvSMKeygenM]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hinst]
              split_ifs <;>
                (simp only [StateT.run_pure, pure_bind, bhSmDefaultWithSpqr, 
                  ]; exact ih none corr ds st hSync)
          | some bi =>
              dsimp only
              cases hgs : bi.gs with
              | none =>
                  dsimp only [cliDrvSMKeygenM]
                  simp only [StateT.run_bind, StateT.run_get, pure_bind, hinst]
                  split_ifs
                  · simp only [StateT.run_pure, pure_bind, bhSmDefaultWithSpqr, 
                      ]
                    exact ih none corr ds st hSync
                  cases ds.instMeta[i]? with
                  | none =>
                      simp only [StateT.run_pure, pure_bind, bhSmDefaultWithSpqr, 
                        ]
                      exact ih none corr ds st hSync
                  | some im =>
                      dsimp only; split_ifs
                      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                          bhSmDefaultWithSpqr]
                        exact ih none corr _ st hSync
                      · rw [hgs]; dsimp only
                        have hNoExt : ((liftQueryImplStateT2 (n := M)
                            (bhNoExtWithSpqr : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvM S l))
                            (.inr P')).run ds).run st = pure ((none, ds), st) := by
                          dsimp only [liftQueryImplStateT2, bhNoExtWithSpqr, bhSmDefaultWithSpqr,
                            StateT.run, pure, StateT.pure]
                          exact hlift ((none, ds), st)
                        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                          pure_bind, hNoExt]
                        exact ih none corr _ st hSync
              | some gs =>
                  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [cliDrvSMKeygenM]
                  simp only [StateT.run_bind, StateT.run_get, pure_bind, hinst]
                  split_ifs
                  · simp only [StateT.run_pure, pure_bind, bhSmDefaultWithSpqr, 
                      ]
                    exact ih none corr ds st hSync
                  cases ds.instMeta[i]? with
                  | none =>
                      simp only [StateT.run_pure, pure_bind, bhSmDefaultWithSpqr, 
                        ]
                      exact ih none corr ds st hSync
                  | some im =>
                      dsimp only; split_ifs
                      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                          bhSmDefaultWithSpqr]
                        exact ih none corr _ st hSync
                      · rw [hgs]; dsimp only
                        have hci := hSync i
                        rw [hinst] at hci; dsimp only at hci
                        rw [hgs] at hci; dsimp only at hci
                        dsimp only [cliStepLocalSMKeygenM, cliRunStdSMKeygenM]
                        simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
                          bind_assoc, pure_bind]
                        exact cliOracleImplRM_corr_tL_cont_kg hlift KeygenCliPartyState.bin _ (2 + 1) qep _ P' gs _ _
                          fun r gsOut hOut => by
                            dsimp only
                            have hSync' := kgCorrSync_set_gs hSync hinst gsOut
                              (CryptoVerification.E2E.keygenMetaAfterSM ds bi im
                                (.inr P' : (cliGameSmSpec l (BitVec 512)).Domain) r)
                            have hCorrEq : Function.update corr i gsOut.tL.isSome =
                                if r.isSome then Function.update corr i true else corr := by
                              rw [hOut]
                              cases hr : r.isSome with
                              | true => simp
                              | false =>
                                  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                                  funext j; by_cases hji : j = i
                                  · subst hji; simp [hci]
                                  · simp [Function.update_of_ne hji]
                            rw [hCorrEq] at hSync'
                            exact ih r _ _ st hSync'

/-- Exact equivalence between `cliPqxdhHndlExpFlaggedWithKeygen` (FS-only lockout in
`cliDrvSMKeygenHndlM`) and `cliPqxdhHndlStdSmExpFlaggedWithKeygen` on `guardPostCorrCli A`. -/
theorem cliPqxdhHndlExpFlaggedWithKeygen_eq_stdSm_guardPostCorrCli
    (S : SignalPqxdh.Setup) (run : CliRun) (M : MathPqxdhOracles) (W : PEParamsWithKeygen)
    (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) :
    cliPqxdhHndlExpFlaggedWithKeygen S run M W l qep decT encT A =
      cliPqxdhHndlStdSmExpFlaggedWithKeygen S run M W l qep decT encT (guardPostCorrCli A) := by
  unfold cliPqxdhHndlExpFlaggedWithKeygen cliPqxdhHndlStdSmExpFlaggedWithKeygen
    runCliKeygenHndlDriverLogged guardPostCorrCli
  apply congrArg (WriterT.run (ω := List Inputs) (M := ProbComp))
  refine bind_congr (m := LogM) fun b => ?_
  exact simulateQ_keygenHndl_eq_guardPostCorrCli (M := LogM) (fun _ => rfl)
    (modelPrimsWithKeygen M W)
    (cliKeygenRunLogged run) qep decT encT (fun _ _ _ _ _ => some b) A.run (fun _ => false)
    {} (SignalPqxdh.KeyIndState.empty S true) kgCorrSync_empty
    (fun b' ds st =>
      if !allTestedSessionsFreshHndl (modelPrimsWithKeygen M W) st then
        liftM ($ᵗ Bool : ProbComp Bool)
      else return (b' == b || keygenDriverSomeInstanceWon ds b))

/-- `guardPostCorrCli` preserves `CliHonestSendCoins`. -/
theorem cliHonestSendCoins_guardPostCorrCli {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {A : CliGameAdversary S ℓ (BitVec 512)} (hHC : CliHonestSendCoins A) :
    CliHonestSendCoins (guardPostCorrCli A) := by
  have hAux : ∀ {α : Type} (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α) (corr : ℕ → Bool),
      oa.IsQueryBoundP (fun q => CryptoVerification.E2E.composedChoosesCoins q = true) 0 →
      ((simulateQ guardPostCorrCliStep oa).run' corr).IsQueryBoundP
        (fun q => CryptoVerification.E2E.composedChoosesCoins q = true) 0 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
        intro corr _
        have hp : ((simulateQ guardPostCorrCliStep (pure a : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)).run' corr) =
            pure a := by
          rw [simulateQ_pure]
          change Prod.fst <$> ((pure a : StateT (ℕ → Bool) (OracleComp (cliGameSpec S ℓ (BitVec 512))) α).run corr) =
            pure a
          simp [StateT.run_pure]
        rw [hp]
        exact isQueryBoundP_pure _ a 0
    | query_bind q mx ih =>
        intro corr hq
        rw [isQueryBoundP_query_bind_iff] at hq
        rcases q with ((u | kq) | cq) | ⟨i, sq⟩
        · rw [guardPostCorrCli_run'_pass (.inl (.inl (.inl u))) trivial mx corr,
            isQueryBoundP_query_bind_iff]
          have hF : CryptoVerification.E2E.composedChoosesCoins
              (S := S) (ℓ := ℓ) (St := CryptoVerification.E2E.BinState) (.inl (.inl (.inl u))) ≠ true := by
            simp [CryptoVerification.E2E.composedChoosesCoins]
          exact ⟨hq.1, fun r => by simpa [hF] using ih r corr (by simpa [hF] using hq.2 r)⟩
        · rw [guardPostCorrCli_run'_pass (.inl (.inl (.inr kq))) trivial mx corr,
            isQueryBoundP_query_bind_iff]
          have hF : CryptoVerification.E2E.composedChoosesCoins
              (S := S) (ℓ := ℓ) (St := CryptoVerification.E2E.BinState) (.inl (.inl (.inr kq))) ≠ true := by
            simp [CryptoVerification.E2E.composedChoosesCoins]
          exact ⟨hq.1, fun r => by simpa [hF] using ih r corr (by simpa [hF] using hq.2 r)⟩
        · rw [guardPostCorrCli_run'_pass (.inl (.inr cq)) trivial mx corr,
            isQueryBoundP_query_bind_iff]
          have hF : CryptoVerification.E2E.composedChoosesCoins
              (S := S) (ℓ := ℓ) (St := CryptoVerification.E2E.BinState) (.inl (.inr cq)) ≠ true := by
            simp [CryptoVerification.E2E.composedChoosesCoins]
          exact ⟨hq.1, fun r => by simpa [hF] using ih r corr (by simpa [hF] using hq.2 r)⟩
        · rcases sq with sqL | P'
          · rw [guardPostCorrCli_run'_smL i sqL mx corr]
            have hNot : CryptoVerification.E2E.composedChoosesCoins
                (S := S) (ℓ := ℓ) (St := CryptoVerification.E2E.BinState) (.inr (i, .inl sqL)) ≠ true :=
              hq.1.resolve_right (by omega)
            split_ifs
            · exact ih _ corr (by simpa [hNot] using hq.2 _)
            · rw [isQueryBoundP_query_bind_iff]
              exact ⟨Or.inl hNot, fun r => by simpa [hNot] using ih r corr (by simpa [hNot] using hq.2 r)⟩
          · rw [guardPostCorrCli_run'_corr i P' mx corr, isQueryBoundP_query_bind_iff]
            have hF : CryptoVerification.E2E.composedChoosesCoins
                (S := S) (ℓ := ℓ) (St := CryptoVerification.E2E.BinState) (.inr (i, .inr P')) ≠ true := by
              simp [CryptoVerification.E2E.composedChoosesCoins]
            exact ⟨hq.1, fun r => by simpa [hF] using ih r _ (by simpa [hF] using hq.2 r)⟩
  exact hAux A.run (fun _ => false) hHC

end Computational.Proofs.Hndl.CompCli.KeygenHndlOom
