/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import HNDL CLI experiment and TargetNoSmCorr appear in public theorems
public import Computational.Proofs.E2E.Dsl.CliAdapterCosted -- proof-setup: allow-public-import KiFreshKeys appears in public theorems
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 and cliAdapterHop1Atomic appear in public theorems
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import SessionHaltTracker and kemFailCoreTracker appear in public theorems
public import Computational.Proofs.SpecLemmas.Game.BhShallowHelpers -- proof-setup: allow-public-import L_bh appears in public theorems
import Computational.Proofs.Hndl.CompCli.AdapterRefinement
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.SmReachInv
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.E2E.BhAdapterIjHelpersV1Core

/-!
# HNDL Session-Tracked Adapter Equality (`HndlAdapterEq`)

Untrusted, proofs only (`Computational/Proofs/`).

Bridges the `w = 64`-safe Hop-1 DSL CLI adapter `cliDslBA_hop1 S ℓ b qStart (stripCliSmCorr A)`
directly into the HNDL session-tracked model experiment `bhE2EHndlExpWithKiSessionTracked`:

1. `kiFreshKeys_pqxdhKeyIndImpl1KeyHndl`: establishes `KiFreshKeys S (pqxdhKeyIndImpl1KeyHndl S P)`.
2. `targetNoSmCorr_cliDslBA_hop1_stripCliSmCorr`: proves `TargetNoSmCorr` on
   `cliDslBA_hop1 S ℓ b qStart (stripCliSmCorr A)`.
3. `bhE2EHndlExpWithKiSessionTracked_cliDslBA_hop1_eq_L_bh`: proves exact distribution equality
   between `cliDslBA_hop1` and `L_bh` under `bhE2EHndlExpWithKiSessionTracked` (with `.revealDhSecrets`
   enabled and `SM.corr` stripped).
4. `cliRun_hndl_refines_model_cliDslBA_hop1_excused`: plugs (3) directly into
   `AdapterRefinement.cliRun_hndl_refines_model_excused`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlAdapterEq

open scoped ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse KeyIndState Primitives QueryBudget Setup)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.Ratchet.LibsignalInst (dummyKey)
open _root_.CryptoGames.SM (GameState)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (CliRun CliSpecPqxdhOrExcusedAbort Inputs stdinCapBytes)
open CryptoVerification.E2E (BHAdapterInstMeta BHDRCtlQuery BHE2EDrvState BHE2ESmResp
  BHModelInst Bytes CliAdapterState CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliPqxdhExcusedAbort L_bh MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds ModelDriverBase PEParams
  SampledSessionKey UnreachedPqxdhPrimitives bhBaseMirror bhBinStateOfParty bhDecodePreKeyMsgE
  bhE2EFinishStartSpk bhE2EGuard bhE2EMirror bhExpectedPreKeyMsg bhGameSpec bhHdrOfPreKeyMsg
  bhInitRegId bhNoOpkRespPromoted bhShallowAdapterGameStep bhShallowAdapterImpl bhShallowAliceUpdate
  bhShallowBobUpdate bhShallowParsePreKey bhShallowQueryTarget bhShallowSplitWhisper
  bhShallowStepMirrorGuard bhShallowUpdateInstMeta bhShallowWrapWhisper bhTargetGameSpec
  bhUnpackSmResp bhWrapSendOut cliAdapterInitState cliGameAdversaryReassoc
  modelPrims shortCiphertext wirePrekey wireWhisper)
open CryptoVerification.E2E.Costed (E2EPureOp e2eAdapterCodec e2eAdapterIface e2eAdapterOps
  e2eEncodeSessionRecord e2ePureOps e2eRecordExtras e2eSig hdrV keyIndQT keyIndQdec keyIndQenc
  keyIndRT keyIndRdec keyIndRenc recvResultEnc recvResultT sidOfV sidT sidV smQenc smRdec)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Ty Var boolToParty
  partyToBool)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT adapterNoneSmRespExpr
  adapterPureOp boolToParty_partyToBool eval_adapterPureOp hdrOfV_hdrV)
open Computational.Proofs.E2E.Dsl.SmReachInv (DrvSmReachInv GameReachInv drvSmReachInv_empty
  drvSmReachInv_finishStartSpk gameReachInv_oracleImplR)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (KiFreshKeys cliAdapterChArm cliAdapterDlArm
  cliAdapterIjArm cliAdapterStateToV cliAdapterStateTy cliAdapterTrArm cliAliceUpdateStateExpr
  cliBobUpdateStateExpr cliToModelAdapterProg drvMirrorToV drvMirrorTy eval_and_capOkBytesExpr_checkShort_none
  eval_and_capOkBytesExpr_checkShort_some eval_capOkBytesExpr eval_guardPromoteExpr
  eval_isEmptyBytesExpr eval_stepBaseMirrorExpr e2eDecodePreKeyMsg_eq
  instMetaToV kiFreshKeys_pqxdhKeyIndImpl kiFreshKeys_pqxdhKeyIndImpl1KeyReal)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (cliQuery e2eBhAdapterCodec
  e2eBhAdapterIface)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (DrvMirrorBounded M_id_on M_on
  M_opk_on M_send_on M_spk_on cliAdapterHop1Atomic cliAdapterHop1Atomic_eval_eq
  cliAdapterHop1Handle cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch
  cliDslBA_hop1 guardPromoteHop1Expr stepBaseMirrorHop1Expr)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker
  bhE2ELocalStartSessionTracked bhE2EStepLocalSmSessionTracked oracleImplRSessionTracked)
open Computational.Proofs.Hndl.CompCli.Defs (CliFsGuarded CliKemFailProbHndl CliNoSmCorr
  CliPqxdhHndlAdvantage CliPqxdhHndlFlagProb TargetFsGuarded TargetNoSmCorr
  bhE2EHndlDrvImplWithSessionTracked bhE2EHndlExpWithKiSessionTracked bhHndlDrvKiQueryOk
  guardPostCorrCli isCliSmCorrQuery isTargetSmCorrQuery pqxdhKeyIndImpl1KeyHndl stripCliSmCorr)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (cliFsGuarded_guardPostCorrCli
  cliGameAdversaryPerInstanceBounded_guardPostCorrCli
  cliGameAdversaryPerInstanceBounded_stripCliSmCorr cliNoSmCorr_stripCliSmCorr)
open Computational.Proofs.Hndl.CompCli.AdapterRefinement (cliRun_hndl_refines_model_excused)

/-! ## §1. `KiFreshKeys` for `pqxdhKeyIndImpl1KeyHndl` & `TargetNoSmCorr` for `cliDslBA_hop1` -/

theorem kiFreshKeys_pqxdhKeyIndImpl1KeyHndl (S : Setup) (P : Primitives) :
    KiFreshKeys S (pqxdhKeyIndImpl1KeyHndl S P) where
  mono kq st kr st' h := by
    cases kq with
    | revealDhSecrets =>
        exact (kiFreshKeys_pqxdhKeyIndImpl false S P).mono .revealDhSecrets st kr st' h
    | _ => exact (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).mono _ st kr st' h
  initPrin_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).initPrin_fresh
  genSPK_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).genSPK_fresh
  genOPK_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).genOPK_fresh
  initiateOPK_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).initiateOPK_fresh
  initiateNoOPK_fresh := (kiFreshKeys_pqxdhKeyIndImpl1KeyReal S P).initiateNoOPK_fresh

/-- Structural no-`cr`-tag predicate on adapter `Comp` terms. -/
private def NoCrTag {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .sample _ _ => True
  | _, _, .query g _ => g ≠ .cr
  | _, _, .bind c k => NoCrTag c ∧ NoCrTag k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => NoCrTag c ∧ NoCrTag d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b => NoCrTag b
  | _, _, .consumeFirstM _ _ p _ => NoCrTag p
  | _, _, .foldM _ _ _ f => NoCrTag f

@[local simp] private theorem env_get_zero {S₀ : _root_.ReductionDsl.Sig}
    {Γ : List (Ty S₀)} {t : Ty S₀} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get Var.zero = x := rfl

@[local simp] private theorem env_get_succ {S₀ : _root_.ReductionDsl.Sig}
    {Γ : List (Ty S₀)} {t u : Ty S₀} (x : t.denote) (ρ : Env Γ) (v : Var Γ u) :
    (Env.cons x ρ).get (Var.succ v) = ρ.get v := rfl

private theorem isQueryBoundP_query_bind_iff' {ι : Type} {T : OracleSpec ι} {α : Type}
    (p : T.Domain → Prop) [DecidablePred p] (n : ℕ)
    (q : T.Domain) (mx : T.Range q → OracleComp T α) :
    (query (spec := T) q >>= mx).IsQueryBoundP p n ↔
      (¬ p q ∨ 0 < n) ∧ ∀ a, (mx a).IsQueryBoundP p (if p q then n - 1 else n) := by
  simpa [OracleSpec.query] using
    (OracleComp.isQueryBoundP_query_bind_iff (p := p) (n := n) (t := q) (mx := mx))

private theorem isQueryBoundP_step_of_false {ι : Type} {T : OracleSpec ι} {α : Type}
    {p : T.Domain → Prop} [DecidablePred p] {q : T.Domain} {n : ℕ} {mx : T.Range q → OracleComp T α}
    (h : (liftM (OracleSpec.query q) >>= mx).IsQueryBoundP p n) (hf : ¬ p q) (r : T.Range q) :
    (mx r).IsQueryBoundP p n := by
  rw [OracleComp.isQueryBoundP_query_bind_iff] at h
  have h2 := h.2 r
  simp only [hf, ↓reduceIte] at h2
  exact h2

private theorem isQueryBoundP_step_of_true {ι : Type} {T : OracleSpec ι} {α : Type}
    {p : T.Domain → Prop} [DecidablePred p] {q : T.Domain} {n : ℕ} {mx : T.Range q → OracleComp T α}
    (h : (liftM (OracleSpec.query q) >>= mx).IsQueryBoundP p n) (ht : p q) (r : T.Range q) :
    (mx r).IsQueryBoundP p (n - 1) := by
  rw [OracleComp.isQueryBoundP_query_bind_iff] at h
  have h2 := h.2 r
  simp only [ht, ↓reduceIte] at h2
  exact h2

private theorem targetNoSmCorr_liftP {S : Setup} {ℓ : ℕ} {α : Type} (p : ProbComp α) :
    TargetNoSmCorr ((e2eBhAdapterIface S ℓ).liftP p) := by
  unfold TargetNoSmCorr
  induction p using OracleComp.inductionOn with
  | pure _ => simp [_root_.ReductionDsl.Iface.liftP]
  | query_bind q mx ih =>
      simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [isQueryBoundP_query_bind_iff']
      refine ⟨Or.inl (by simp [isTargetSmCorrQuery]), fun a => ?_⟩
      have hF : isTargetSmCorrQuery (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inl q) = false := rfl
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact ih a

private theorem targetNoSmCorr_of_noCrTag {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ t)
      (ρ : Env Γ), NoCrTag c → TargetNoSmCorr (c.eval ρ)
  | _, _, .ret _, _, _ => by
      unfold TargetNoSmCorr; simp [Comp.eval]
  | _, _, .sample _ _, _, _ => by
      dsimp only [Comp.eval]
      exact targetNoSmCorr_liftP _
  | _, _, .query g e, ρ, hg => by
      unfold TargetNoSmCorr
      cases g with
      | cr => exact absurd rfl hg
      | ki | ctl | tr | ch | dl | ij =>
          simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp]
          rw [OracleComp.isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp [isTargetSmCorrQuery]),
            fun _ => OracleComp.isQueryBoundP_pure _ _ _⟩
  | _, _, .bind c k, ρ, h => by
      obtain ⟨hc, hk⟩ := h
      unfold TargetNoSmCorr
      simpa [Comp.eval] using OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
        (targetNoSmCorr_of_noCrTag c ρ hc) (fun a _ => targetNoSmCorr_of_noCrTag k (.cons a ρ) hk)
  | _, _, .ite b c d, ρ, h => by
      obtain ⟨hc, hd⟩ := h
      dsimp only [Comp.eval]
      split_ifs
      · exact targetNoSmCorr_of_noCrTag c ρ hc
      · exact targetNoSmCorr_of_noCrTag d ρ hd
  | _, _, .caseOpt e n s, ρ, h => by
      obtain ⟨hn, hs⟩ := h
      dsimp only [Comp.eval]
      cases e.eval ρ with
      | none => exact targetNoSmCorr_of_noCrTag n ρ hn
      | some a => exact targetNoSmCorr_of_noCrTag s (.cons a ρ) hs
  | _, _, .caseSum e l r, ρ, h => by
      obtain ⟨hl, hr⟩ := h
      dsimp only [Comp.eval]
      cases e.eval ρ with
      | inl a => exact targetNoSmCorr_of_noCrTag l (.cons a ρ) hl
      | inr b => exact targetNoSmCorr_of_noCrTag r (.cons b ρ) hr
  | _, _, .iter n e body, ρ, hb => by
      dsimp only [Comp.eval]
      have hAux : ∀ k acc, TargetNoSmCorr (_root_.ReductionDsl.iterM (fun a => body.eval (.cons a ρ)) k acc) := by
        intro k
        induction k with
        | zero => intro acc; unfold TargetNoSmCorr; simp [_root_.ReductionDsl.iterM]
        | succ k ih =>
            intro acc
            unfold TargetNoSmCorr
            simpa [_root_.ReductionDsl.iterM] using OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
              (targetNoSmCorr_of_noCrTag body (.cons acc ρ) hb) (fun a _ => ih a)
      exact hAux n (e.eval ρ)
  | _, _, .findM n e body, ρ, hb => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs, TargetNoSmCorr (_root_.ReductionDsl.findML (fun x => body.eval (.cons x ρ)) xs) := by
        intro xs
        induction xs with
        | nil => unfold TargetNoSmCorr; simp [_root_.ReductionDsl.findML]
        | cons x xs ih =>
            unfold TargetNoSmCorr
            simpa [_root_.ReductionDsl.findML] using OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
              (targetNoSmCorr_of_noCrTag body (.cons x ρ) hb)
              (fun b _ => by
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ih
                · simp only [↓reduceIte]
                  exact OracleComp.isQueryBoundP_pure _ _ 0)
      exact hAux ((e.eval ρ).take n)
  | _, _, .anyM n e body, ρ, hb => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs, TargetNoSmCorr (_root_.ReductionDsl.anyML (fun x => body.eval (.cons x ρ)) xs) := by
        intro xs
        induction xs with
        | nil => unfold TargetNoSmCorr; simp [_root_.ReductionDsl.anyML]
        | cons x xs ih =>
            unfold TargetNoSmCorr
            simpa [_root_.ReductionDsl.anyML] using OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
              (targetNoSmCorr_of_noCrTag body (.cons x ρ) hb)
              (fun b _ => by
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ih
                · simp only [↓reduceIte]
                  exact OracleComp.isQueryBoundP_pure _ _ 0)
      exact hAux ((e.eval ρ).take n)
  | _, _, .mapM n e body, ρ, hb => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs, TargetNoSmCorr (_root_.ReductionDsl.mapML (fun x => body.eval (.cons x ρ)) xs) := by
        intro xs
        induction xs with
        | nil => unfold TargetNoSmCorr; simp [_root_.ReductionDsl.mapML]
        | cons x xs ih =>
            unfold TargetNoSmCorr
            simpa [_root_.ReductionDsl.mapML] using OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
              (targetNoSmCorr_of_noCrTag body (.cons x ρ) hb)
              (fun y _ => OracleComp.isQueryBoundP_bind (n := 0) (m := 0) ih
                (fun ys _ => OracleComp.isQueryBoundP_pure _ _ 0))
      exact hAux ((e.eval ρ).take n)
  | _, _, .consumeFirstM n e p mk, ρ, hp => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs, TargetNoSmCorr
          (_root_.ReductionDsl.consumeFirstML (fun x => p.eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs) := by
        intro xs
        induction xs with
        | nil => unfold TargetNoSmCorr; simp [_root_.ReductionDsl.consumeFirstML]
        | cons x xs ih =>
            unfold TargetNoSmCorr
            simpa [_root_.ReductionDsl.consumeFirstML] using OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
              (targetNoSmCorr_of_noCrTag p (.cons x ρ) hp)
              (fun b _ => by
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact (OracleComp.isQueryBoundP_map_iff _ _ _).2 ih
                · simp only [↓reduceIte]
                  exact OracleComp.isQueryBoundP_pure _ _ 0)
      exact hAux ((e.eval ρ).take n)
  | _, _, .foldM n e init f, ρ, hf => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs acc, TargetNoSmCorr
          (_root_.ReductionDsl.foldML (fun x acc => f.eval (.cons x (.cons acc ρ))) acc xs) := by
        intro xs
        induction xs with
        | nil => intro acc; unfold TargetNoSmCorr; simp [_root_.ReductionDsl.foldML]
        | cons x xs ih =>
            intro acc
            unfold TargetNoSmCorr
            simpa [_root_.ReductionDsl.foldML] using OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
              (targetNoSmCorr_of_noCrTag f (.cons x (.cons acc ρ)) hf) (fun acc' _ => ih acc')
      exact hAux ((e.eval ρ).take n) (init.eval ρ)

/-- Composing `cliDslBA_hop1` with `stripCliSmCorr A` unconditionally satisfies `TargetNoSmCorr`. -/
theorem targetNoSmCorr_cliDslBA_hop1_stripCliSmCorr (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) :
    TargetNoSmCorr (cliDslBA_hop1 S ℓ b qStart (stripCliSmCorr A)) := by
  unfold cliDslBA_hop1
  rw [cliAdapterHop1Atomic_eval_eq]
  have hNoCorr : (cliGameAdversaryReassoc (stripCliSmCorr A)).IsQueryBoundP
      (fun q => (match q with | .inr (.inr ⟨_, .inr _⟩) => true | _ => false) = true) 0 := by
    have hA0 := cliNoSmCorr_stripCliSmCorr A
    unfold CliNoSmCorr at hA0
    unfold cliGameAdversaryReassoc
    generalize (stripCliSmCorr A).run = oa at hA0 ⊢
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rw [OracleComp.isQueryBoundP_query_bind_iff] at hA0
        rcases q with ((u | kq) | cq) | ⟨i, sq⟩
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map]
          rw [isQueryBoundP_query_bind_iff']
          refine ⟨Or.inl (by simp), fun a => ?_⟩
          have hF : isCliSmCorrQuery (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inl (.inl (.inl u))) = false := rfl
          have hNext := hA0.2 a
          simp only [hF, Bool.false_eq_true, ↓reduceIte] at hNext
          simpa using ih a hNext
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map]
          rw [isQueryBoundP_query_bind_iff']
          refine ⟨Or.inl (by simp), fun a => ?_⟩
          have hF : isCliSmCorrQuery (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inl (.inl (.inr kq))) = false := rfl
          have hNext := hA0.2 a
          simp only [hF, Bool.false_eq_true, ↓reduceIte] at hNext
          simpa using ih a hNext
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map]
          rw [isQueryBoundP_query_bind_iff']
          refine ⟨Or.inl (by simp), fun a => ?_⟩
          have hF : isCliSmCorrQuery (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inl (.inr cq)) = false := rfl
          have hNext := hA0.2 a
          simp only [hF, Bool.false_eq_true, ↓reduceIte] at hNext
          simpa using ih a hNext
        · rcases sq with sqL | sqR
          · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map]
            rw [isQueryBoundP_query_bind_iff']
            refine ⟨Or.inl (by simp), fun a => ?_⟩
            have hF : isCliSmCorrQuery (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inr ⟨i, .inl sqL⟩) = false := rfl
            have hNext := hA0.2 a
            simp only [hF, Bool.false_eq_true, ↓reduceIte] at hNext
            simpa using ih a hNext
          · exact absurd rfl (hA0.1.resolve_right (by omega))
  have hKiNoCr : NoCrTag (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT) := by
    simp [cliAdapterKiOrCtlArmHop1, cliQuery, NoCrTag]
  have hTrNoCr : NoCrTag (cliAdapterTrArm S ℓ x25519DecT x25519EncT) := by
    simp [cliAdapterTrArm, cliQuery, NoCrTag]
  have hChNoCr : NoCrTag (cliAdapterChArm S ℓ x25519DecT x25519EncT) := by
    simp [cliAdapterChArm, cliQuery, NoCrTag]
  have hDlNoCr : NoCrTag (cliAdapterDlArm S ℓ x25519DecT x25519EncT) := by
    simp [cliAdapterDlArm, cliQuery, NoCrTag]
  have hIjNoCr : NoCrTag (cliAdapterIjArm S ℓ x25519DecT x25519EncT) := by
    simp [cliAdapterIjArm, cliQuery, NoCrTag]
  have hStepNoCr : ∀ (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
      (s : (cliAdapterStateTy S ℓ).denote),
      (∀ i p, t ≠ .inr ⟨i, .inr p⟩) →
      TargetNoSmCorr ((_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
        (I := e2eBhAdapterIface S ℓ)
        (cliAdapterHop1Handle S ℓ b qStart x25519DecT x25519EncT) (.inr t)).run s) := by
    intro t s hne
    dsimp only [_root_.ReductionDsl.handlerImpl]
    unfold TargetNoSmCorr
    refine OracleComp.isQueryBoundP_bind (n := 0) (m := 0) ?_
      (fun _ _ => OracleComp.isQueryBoundP_pure _ _ 0)
    rcases t with (kq | cq) | ⟨i, (((tr | ch) | dl) | ij) | cr⟩
    · dsimp only [cliAdapterHop1Handle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
      exact targetNoSmCorr_of_noCrTag _ _ hKiNoCr
    · dsimp only [cliAdapterHop1Handle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
      exact targetNoSmCorr_of_noCrTag _ _ hKiNoCr
    · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smQenc]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        exact targetNoSmCorr_of_noCrTag _ _ hTrNoCr
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact OracleComp.isQueryBoundP_pure _ _ 0
    · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smQenc]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        exact targetNoSmCorr_of_noCrTag _ _ hChNoCr
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact OracleComp.isQueryBoundP_pure _ _ 0
    · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smQenc]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        exact targetNoSmCorr_of_noCrTag _ _ hDlNoCr
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact OracleComp.isQueryBoundP_pure _ _ 0
    · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smQenc]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        exact targetNoSmCorr_of_noCrTag _ _ hIjNoCr
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact OracleComp.isQueryBoundP_pure _ _ 0
    · exact absurd rfl (hne i cr)
  have hLoop : ∀ (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool)
      (s : (cliAdapterStateTy S ℓ).denote),
      oa.IsQueryBoundP
        (fun q => (match q with | .inr (.inr ⟨_, .inr _⟩) => true | _ => false) = true) 0 →
      TargetNoSmCorr ((simulateQ (_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
        (I := e2eBhAdapterIface S ℓ)
        (cliAdapterHop1Handle S ℓ b qStart x25519DecT x25519EncT)) oa).run s) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro s _; unfold TargetNoSmCorr; simp
    | query_bind q mx ih =>
        intro s hQ
        rw [OracleComp.isQueryBoundP_query_bind_iff] at hQ
        rcases q with u | t
        · unfold TargetNoSmCorr
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, StateT.run_bind, _root_.ReductionDsl.handlerImpl,
            StateT.run_lift, e2eBhAdapterIface, e2eAdapterIface,
            bind_assoc, pure_bind]
          rw [isQueryBoundP_query_bind_iff']
          refine ⟨Or.inl (by simp [isTargetSmCorrQuery]), fun a => ?_⟩
          have hF : isTargetSmCorrQuery (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inl u) = false := rfl
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          exact ih a s (by simpa using hQ.2 a)
        · have hne : ∀ i p, t ≠ .inr ⟨i, .inr p⟩ := by
            intro i p h; subst h; exact absurd rfl (hQ.1.resolve_right (by omega))
          unfold TargetNoSmCorr
          simp only [simulateQ_query_bind, StateT.run_bind]
          exact OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
            (hStepNoCr t s hne) (fun p _ => ih p.1 p.2 (by
              have hF : (match (Sum.inr t : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain) with
                | .inr (.inr ⟨_, .inr _⟩) => true | _ => false) = false := by
                rcases t with _ | ⟨i, sq⟩
                · rfl
                · rcases sq with _ | _
                  · rfl
                  · exact absurd rfl (hne i _)
              simpa [hF] using hQ.2 p.1))
  dsimp only [CostedReduction.eval, CostedReduction.impl, cliAdapterHop1Prog, cliToModelAdapterProg,
    Comp.eval, Expr.eval, Env.get]
  simp only [pure_bind]
  exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
    (hLoop _ _ hNoCorr) (fun _ _ => OracleComp.isQueryBoundP_pure _ _ 0))

private def TargetFsGuardedWith {S : Setup} {ℓ : ℕ} {PQC α : Type}
    (Post : (ℕ → Bool) → α → Prop) :
    (ℕ → Bool) → OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α → Prop
  | corr, .pure a => Post corr a
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      TargetFsGuardedWith Post corr (k none) ∧
        ∀ st, TargetFsGuardedWith Post (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, TargetFsGuardedWith Post corr (k r)
    | _ => ∀ r, TargetFsGuardedWith Post corr (k r)

private theorem targetFsGuarded_iff_with_loc {S : Setup} {ℓ : ℕ} {PQC α : Type}
    {corr : ℕ → Bool} {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α} :
    TargetFsGuarded corr oa ↔ TargetFsGuardedWith (fun _ _ => True) corr oa := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => rfl
  | query_bind q k ih =>
    rcases q with _ | ((_ | _) | ⟨i, _ | _⟩)
    · exact forall_congr' fun _ => ih _
    · exact forall_congr' fun _ => ih _
    · exact forall_congr' fun _ => ih _
    · exact and_congr Iff.rfl (forall_congr' fun _ => ih _)
    · exact and_congr (ih none) (forall_congr' fun _ => ih _)

private theorem targetFsGuardedWith_bind_loc {S : Setup} {ℓ : ℕ} {PQC α β : Type}
    {P : (ℕ → Bool) → α → Prop} {Q : (ℕ → Bool) → β → Prop}
    {corr : ℕ → Bool} {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α}
    {f : α → OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) β}
    (hoa : TargetFsGuardedWith P corr oa)
    (hf : ∀ c a, P c a → TargetFsGuardedWith Q c (f a)) :
    TargetFsGuardedWith Q corr (oa >>= f) := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => simpa using hf corr a hoa
  | query_bind q k ih =>
    rcases q with _ | ((_ | _) | ⟨i, _ | _⟩)
    · exact fun r => ih r (hoa r)
    · exact fun r => ih r (hoa r)
    · exact fun r => ih r (hoa r)
    · exact ⟨hoa.1, fun r => ih r (hoa.2 r)⟩
    · exact ⟨ih none hoa.1, fun st => ih (some st) (hoa.2 st)⟩

private theorem targetFsGuardedWith_liftP_loc {S : Setup} {ℓ : ℕ} {α : Type}
    (corr : ℕ → Bool) (p : ProbComp α) :
    TargetFsGuardedWith (fun c' _ => c' = corr) corr ((e2eBhAdapterIface S ℓ).liftP p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_pure]; rfl
  | query_bind q mx ih =>
      simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map]
      exact fun r => ih r

private def NoSmTag {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)},
      Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .sample _ _ => True
  | _, _, .query g _ => g = .ki ∨ g = .ctl
  | _, _, .bind c k => NoSmTag c ∧ NoSmTag k
  | _, _, .ite _ c d => NoSmTag c ∧ NoSmTag d
  | _, _, .caseOpt _ n s => NoSmTag n ∧ NoSmTag s
  | _, _, .caseSum _ l r => NoSmTag l ∧ NoSmTag r
  | _, _, .iter _ _ b => NoSmTag b
  | _, _, .findM _ _ b => NoSmTag b
  | _, _, .anyM _ _ b => NoSmTag b
  | _, _, .mapM _ _ b => NoSmTag b
  | _, _, .consumeFirstM _ _ p _ => NoSmTag p
  | _, _, .foldM _ _ _ f => NoSmTag f

private theorem targetFsGuardedWith_of_noSmTag {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (corr : ℕ → Bool) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ t)
      (ρ : Env Γ), NoSmTag c →
      TargetFsGuardedWith (fun c' _ => c' = corr) corr (c.eval ρ)
  | _, _, .ret _, _, _ => rfl
  | _, _, .sample _ _, _, _ => targetFsGuardedWith_liftP_loc corr _
  | _, _, .query g e, ρ, hg => by
      rcases hg with rfl | rfl <;>
        (simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp];
         exact fun _ => rfl)
  | _, _, .bind c k, ρ, h =>
      targetFsGuardedWith_bind_loc (targetFsGuardedWith_of_noSmTag corr c ρ h.1)
        (fun c' a hc' => hc' ▸ targetFsGuardedWith_of_noSmTag corr k (.cons a ρ) h.2)
  | _, _, .ite b c d, ρ, h => by
      dsimp only [Comp.eval]; split_ifs
      · exact targetFsGuardedWith_of_noSmTag corr c ρ h.1
      · exact targetFsGuardedWith_of_noSmTag corr d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [Comp.eval]; cases e.eval ρ with
      | none => exact targetFsGuardedWith_of_noSmTag corr n ρ h.1
      | some a => exact targetFsGuardedWith_of_noSmTag corr s (.cons a ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [Comp.eval]; cases e.eval ρ with
      | inl a => exact targetFsGuardedWith_of_noSmTag corr l (.cons a ρ) h.1
      | inr b => exact targetFsGuardedWith_of_noSmTag corr r (.cons b ρ) h.2
  | _, _, .iter n e body, ρ, hb => by
      dsimp only [Comp.eval]
      have hAux : ∀ k acc, TargetFsGuardedWith (fun c' _ => c' = corr) corr
          (_root_.ReductionDsl.iterM (fun a => body.eval (.cons a ρ)) k acc) := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
            intro acc
            exact targetFsGuardedWith_bind_loc (targetFsGuardedWith_of_noSmTag corr body (.cons acc ρ) hb)
              (fun c' a hc' => hc' ▸ ih a)
      exact hAux n (e.eval ρ)
  | _, _, .findM n e body, ρ, hb => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs, TargetFsGuardedWith (fun c' _ => c' = corr) corr
          (_root_.ReductionDsl.findML (fun x => body.eval (.cons x ρ)) xs) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
            exact targetFsGuardedWith_bind_loc (targetFsGuardedWith_of_noSmTag corr body (.cons x ρ) hb)
              (fun c' b hc' => by subst hc'; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact ih; rfl)
      exact hAux ((e.eval ρ).take n)
  | _, _, .anyM n e body, ρ, hb => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs, TargetFsGuardedWith (fun c' _ => c' = corr) corr
          (_root_.ReductionDsl.anyML (fun x => body.eval (.cons x ρ)) xs) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
            exact targetFsGuardedWith_bind_loc (targetFsGuardedWith_of_noSmTag corr body (.cons x ρ) hb)
              (fun c' b hc' => by subst hc'; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact ih; rfl)
      exact hAux ((e.eval ρ).take n)
  | _, _, .mapM n e body, ρ, hb => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs, TargetFsGuardedWith (fun c' _ => c' = corr) corr
          (_root_.ReductionDsl.mapML (fun x => body.eval (.cons x ρ)) xs) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
            exact targetFsGuardedWith_bind_loc (targetFsGuardedWith_of_noSmTag corr body (.cons x ρ) hb)
              (fun c' _ hc' => by subst hc'; exact targetFsGuardedWith_bind_loc ih (fun c'' _ hc'' => hc''))
      exact hAux ((e.eval ρ).take n)
  | _, _, .consumeFirstM n e p mk, ρ, hp => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs, TargetFsGuardedWith (fun c' _ => c' = corr) corr
          (_root_.ReductionDsl.consumeFirstML (fun x => p.eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
            exact targetFsGuardedWith_bind_loc (targetFsGuardedWith_of_noSmTag corr p (.cons x ρ) hp)
              (fun c' b hc' => by
                subst hc'
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact targetFsGuardedWith_bind_loc ih (fun c'' _ hc'' => hc'')
                · simp only [↓reduceIte]; rfl)
      exact hAux ((e.eval ρ).take n)
  | _, _, .foldM n e init f, ρ, hf => by
      dsimp only [Comp.eval]
      have hAux : ∀ xs acc, TargetFsGuardedWith (fun c' _ => c' = corr) corr
          (_root_.ReductionDsl.foldML (fun x acc => f.eval (.cons x (.cons acc ρ))) acc xs) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro acc
            exact targetFsGuardedWith_bind_loc (targetFsGuardedWith_of_noSmTag corr f (.cons x (.cons acc ρ)) hf)
              (fun c' a hc' => hc' ▸ ih a)
      exact hAux ((e.eval ρ).take n) (init.eval ρ)

private def OnlyNonCorrSmEnv {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (i : ℕ) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)},
      Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ t → Env Γ → Prop
  | _, _, .ret _, _ => True
  | _, _, .sample _ _, _ => True
  | _, _, .query g e, ρ =>
      match g with
      | .ki => True
      | .ctl => True
      | .tr | .ch | .dl | .ij => (e.eval ρ).1 = i
      | .cr => False
  | _, _, .bind c k, ρ =>
      match c with
      | .ret e => OnlyNonCorrSmEnv i k (.cons (e.eval ρ) ρ)
      | _ => OnlyNonCorrSmEnv i c ρ ∧ ∀ a, OnlyNonCorrSmEnv i k (.cons a ρ)
  | _, _, .ite _ c d, ρ => OnlyNonCorrSmEnv i c ρ ∧ OnlyNonCorrSmEnv i d ρ
  | _, _, .caseOpt _ n s, ρ => OnlyNonCorrSmEnv i n ρ ∧ ∀ a, OnlyNonCorrSmEnv i s (.cons a ρ)
  | _, _, .caseSum _ l r, ρ =>
      (∀ a, OnlyNonCorrSmEnv i l (.cons a ρ)) ∧ (∀ b, OnlyNonCorrSmEnv i r (.cons b ρ))
  | _, _, .iter _ _ _, _ => False
  | _, _, .findM _ _ _, _ => False
  | _, _, .anyM _ _ _, _ => False
  | _, _, .mapM _ _ _, _ => False
  | _, _, .consumeFirstM _ _ _ _, _ => False
  | _, _, .foldM _ _ _ _, _ => False

private theorem targetFsGuardedWith_of_onlyNonCorrSmEnv {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (corr : ℕ → Bool) (i : ℕ) (hi : corr i = false)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ) Γ t)
    (ρ : Env Γ) (h : OnlyNonCorrSmEnv i c ρ) :
    TargetFsGuardedWith (fun c' _ => c' = corr) corr (c.eval ρ) := by
  induction c with
  | ret _ => rfl
  | sample _ _ => exact targetFsGuardedWith_liftP_loc corr _
  | query g e =>
      cases g with
      | ki =>
          simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp]
          exact fun _ => rfl
      | ctl =>
          simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp]
          exact fun _ => rfl
      | tr | ch | dl | ij =>
          simp only [Comp.eval, e2eBhAdapterIface, e2eAdapterIface, map_eq_bind_pure_comp]
          exact ⟨by rw [h]; exact hi, fun _ => rfl⟩
      | cr => exact False.elim h
  | bind c k ihc ihk =>
      cases c with
      | ret e =>
          dsimp only [Comp.eval]; rw [pure_bind]
          exact ihk (.cons (e.eval ρ) ρ) h
      | _ =>
          exact targetFsGuardedWith_bind_loc (ihc ρ h.1)
            (fun c' a hc' => hc' ▸ ihk (.cons a ρ) (h.2 a))
  | ite b c d ihc ihd =>
      dsimp only [Comp.eval]; split_ifs
      · exact ihc ρ h.1
      · exact ihd ρ h.2
  | caseOpt e n s ihn ihs =>
      dsimp only [Comp.eval]; cases e.eval ρ with
      | none => exact ihn ρ h.1
      | some a => exact ihs (.cons a ρ) (h.2 a)
  | caseSum e l r ihl ihr =>
      dsimp only [Comp.eval]; cases e.eval ρ with
      | inl a => exact ihl (.cons a ρ) (h.1 a)
      | inr b => exact ihr (.cons b ρ) (h.2 b)
  | iter _ _ _ _ => exact False.elim h
  | findM _ _ _ _ => exact False.elim h
  | anyM _ _ _ _ => exact False.elim h
  | mapM _ _ _ _ => exact False.elim h
  | consumeFirstM _ _ _ _ _ => exact False.elim h
  | foldM _ _ _ _ _ => exact False.elim h

private def BhFsGuardedLoc {S : Setup} {ℓ : ℕ} {PQC α : Type} :
    (ℕ → Bool) → OracleComp (unifSpec + bhGameSpec S ℓ PQC) α → Prop
  | _, .pure _ => True
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      BhFsGuardedLoc corr (k none) ∧
        ∀ st, BhFsGuardedLoc (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, BhFsGuardedLoc corr (k r)
    | _ => ∀ r, BhFsGuardedLoc corr (k r)

private theorem bhFsGuardedLoc_cliGameAdversaryReassoc {S : Setup} {ℓ : ℕ} {PQC : Type}
    {corr : ℕ → Bool} {A : CliGameAdversary S ℓ PQC} (hA : CliFsGuarded corr A.run) :
    BhFsGuardedLoc corr (cliGameAdversaryReassoc A) := by
  unfold cliGameAdversaryReassoc
  generalize A.run = oa at hA ⊢
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure _ => trivial
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((qu | qk) | qc) | ⟨i, sq | qp⟩
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inl qu)) : OracleComp _ _) >>= _)
      exact fun r => ih r (hA r)
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inl (.inl qk)))) : OracleComp _ _) >>= _)
      exact fun r => ih r (hA r)
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inl (.inr qc)))) : OracleComp _ _) >>= _)
      exact fun r => ih r (hA r)
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inr ⟨i, .inl sq⟩))) : OracleComp _ _) >>= _)
      exact ⟨hA.1, fun r => ih r (hA.2 r)⟩
    · change BhFsGuardedLoc corr ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inr ⟨i, .inr qp⟩))) : OracleComp _ _) >>= _)
      exact ⟨ih none hA.1, fun st => ih (some st) (hA.2 st)⟩

/-- Composing `cliDslBA_hop1` with `guardPostCorrCli A` unconditionally satisfies
`TargetFsGuarded (fun _ => false)`. -/
theorem targetFsGuarded_cliDslBA_hop1_guardPostCorrCli (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart : ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) :
    TargetFsGuarded (fun _ => false) (cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)) := by
  unfold cliDslBA_hop1
  rw [cliAdapterHop1Atomic_eval_eq]
  have hKiNoSm : NoSmTag (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT) := by
    simp [cliAdapterKiOrCtlArmHop1, cliQuery, NoSmTag]
  have hStep : ∀ (corr : ℕ → Bool) (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
      (s : (cliAdapterStateTy S ℓ).denote),
      (match t with | .inr ⟨i, .inl _⟩ => corr i = false | _ => True) →
      TargetFsGuardedWith
        (fun c' p => match t with
          | .inr ⟨i, .inr _⟩ =>
            (p.1 = none → c' = corr) ∧ (p.1.isSome = true → c' = Function.update corr i true)
          | _ => c' = corr)
        corr
        ((_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
          (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHop1Handle S ℓ b qStart x25519DecT x25519EncT) (.inr t)).run s) := by
    intro corr t s ht
    have hqNonCorr : ∀ {α : Type} (q : (bhTargetGameSpec S ℓ (BitVec 512)).Domain)
        (hq : match q with | .inr ⟨i, .inl _⟩ => corr i = false | .inr ⟨_, .inr _⟩ => False | _ => True)
        (k : (bhTargetGameSpec S ℓ (BitVec 512)).Range q →
          OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
        (hk : ∀ r, TargetFsGuardedWith (fun c' _ => c' = corr) corr (k r)),
        TargetFsGuardedWith (fun c' _ => c' = corr) corr
          ((liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr q)) : OracleComp _ _) >>= k) := by
      intro α q hq k hk
      rcases q with (kq | cq) | ⟨i, sq | qp⟩
      · exact hk
      · exact hk
      · exact ⟨hq, hk⟩
      · exact False.elim hq
    dsimp only [_root_.ReductionDsl.handlerImpl]
    rcases t with (kq | cq) | ⟨i, (((⟨p, m, optR⟩ | ⟨p, m0, m1, optR⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p⟩
    · refine targetFsGuardedWith_bind_loc ?_ (fun c' _ hc' => hc')
      dsimp only [cliAdapterHop1Handle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
      exact targetFsGuardedWith_of_noSmTag corr _ _ hKiNoSm
    · refine targetFsGuardedWith_bind_loc ?_ (fun c' _ hc' => hc')
      dsimp only [cliAdapterHop1Handle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
      exact targetFsGuardedWith_of_noSmTag corr _ _ hKiNoSm
    · refine targetFsGuardedWith_bind_loc (P := fun c' _ => c' = corr) ?_ (fun c' _ hc' => hc')
      dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, cliAdapterTrArm, cliQuery,
        Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface,
        e2eAdapterIface, smQenc]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        cases s.1 i with
        | none => rfl
        | some inst =>
            simp only [bind_map_left]
            exact hqNonCorr _ ht _ fun x => by cases x <;> rfl
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · refine targetFsGuardedWith_bind_loc (P := fun c' _ => c' = corr) ?_ (fun c' _ hc' => hc')
      dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, cliAdapterChArm, cliQuery,
        Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface,
        e2eAdapterIface, smQenc]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        cases s.1 i with
        | none => rfl
        | some inst =>
            simp only [bind_map_left]
            exact hqNonCorr _ ht _ fun x => by cases x <;> rfl
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · refine targetFsGuardedWith_bind_loc (P := fun c' _ => c' = corr) ?_ (fun c' _ hc' => hc')
      by_cases hlt : i < qStart
      · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval,
          Expr.v0, Expr.v1, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
        simp only [hlt, decide_true, ↓reduceIte]
        exact targetFsGuardedWith_of_onlyNonCorrSmEnv corr i ht
          (cliAdapterDlArm S ℓ x25519DecT x25519EncT) _
          (by simp [cliAdapterDlArm, cliQuery, OnlyNonCorrSmEnv, Expr.eval,
                Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
                env_get_zero, env_get_succ])
      · dsimp only [cliAdapterHop1Handle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
          env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
        simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · refine targetFsGuardedWith_bind_loc (P := fun c' _ => c' = corr) ?_ (fun c' _ hc' => hc')
      by_cases hlt : i < qStart
      · dsimp only [cliAdapterHop1Handle, cliAdapterSmDispatch, Comp.eval, Expr.eval,
          Expr.v0, Expr.v1, env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
        simp only [hlt, decide_true, ↓reduceIte]
        exact targetFsGuardedWith_of_onlyNonCorrSmEnv corr i ht
          (cliAdapterIjArm S ℓ x25519DecT x25519EncT) _
          (by simp [cliAdapterIjArm, cliQuery, OnlyNonCorrSmEnv, Expr.eval,
                Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5, Expr.v6,
                env_get_zero, env_get_succ])
      · dsimp only [cliAdapterHop1Handle, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
          env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec]
        simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · dsimp only [StateT.run, StateT.mk, cliAdapterHop1Handle, cliAdapterSmDispatch, adapterCrArm,
        Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5,
        env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface,
        e2eAdapterIface, smQenc, adapterNoneSmRespExpr]
      by_cases hlt : i < qStart
      · simp only [hlt, decide_true, ↓reduceIte]
        cases s.1 i with
        | none =>
            simp only [pure_bind, smRdec, Option.map]
            exact ⟨fun _ => rfl, fun h => by simp at h⟩
        | some inst =>
            simp only [map_eq_bind_pure_comp, bind_assoc]
            change TargetFsGuardedWith _ corr
              ((liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
                (.inr (.inr ⟨i, .inr (boolToParty (partyToBool p))⟩))) : OracleComp _ _) >>= _)
            exact ⟨by simp only [smRdec, Option.map]; exact ⟨fun _ => rfl, fun h => by simp at h⟩,
              fun g => by
                simp only [smRdec, Option.map]
                exact ⟨fun h => (nomatch h), fun _ => rfl⟩⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind, smRdec, Option.map]
        exact ⟨fun _ => rfl, fun h => by simp at h⟩
  have hLoop : ∀ (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool)
      (corr : ℕ → Bool) (s : (cliAdapterStateTy S ℓ).denote),
      BhFsGuardedLoc corr oa →
      TargetFsGuardedWith (fun _ _ => True) corr
        ((simulateQ (_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
          (I := e2eBhAdapterIface S ℓ)
          (cliAdapterHop1Handle S ℓ b qStart x25519DecT x25519EncT)) oa).run s) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; trivial
    | query_bind q mx ih =>
        intro corr s hoa
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        rcases q with u | t
        · simp only [_root_.ReductionDsl.handlerImpl, StateT.run_lift, e2eBhAdapterIface,
            e2eAdapterIface, bind_assoc, pure_bind]
          change TargetFsGuardedWith _ corr
            ((liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inl u)) : OracleComp _ _) >>= _)
          exact fun r => ih r corr s (hoa r)
        · rcases t with (kq | cq) | ⟨i, sq | qp⟩
          · exact targetFsGuardedWith_bind_loc (hStep corr (.inl (.inl kq)) s trivial)
              fun c' p hp => hp ▸ ih p.1 corr p.2 (hoa p.1)
          · exact targetFsGuardedWith_bind_loc (hStep corr (.inl (.inr cq)) s trivial)
              fun c' p hp => hp ▸ ih p.1 corr p.2 (hoa p.1)
          · exact targetFsGuardedWith_bind_loc (hStep corr (.inr ⟨i, .inl sq⟩) s hoa.1)
              fun c' p hp => hp ▸ ih p.1 corr p.2 (hoa.2 p.1)
          · refine targetFsGuardedWith_bind_loc (hStep corr (.inr ⟨i, .inr qp⟩) s trivial)
              fun c' p hp => ?_
            rcases p with ⟨r, s'⟩
            cases r with
            | none => rw [hp.1 rfl]; exact ih none corr s' hoa.1
            | some bs => rw [hp.2 (by simp)]; exact ih (some bs) (Function.update corr i true) s' (hoa.2 bs)
  dsimp only [CostedReduction.eval, CostedReduction.impl, cliAdapterHop1Prog, cliToModelAdapterProg,
    Comp.eval, Expr.eval, Env.get]
  simp only [pure_bind]
  rw [targetFsGuarded_iff_with_loc]
  exact targetFsGuardedWith_bind_loc
    (hLoop _ _ _ (bhFsGuardedLoc_cliGameAdversaryReassoc (cliFsGuarded_guardPostCorrCli A)))
    (fun _ _ _ => trivial)

/-! ## §2. Send-Wire Properties & `DrvNoWhisperTrans` for Session-Tracked SM -/

private theorem versionByte_ne_wireWhisper (v : BitVec 8) :
    CryptoGames.LibsignalSession.versionByte v ≠ wireWhisper := by
  have hAll : ∀ w : BitVec 8, CryptoGames.LibsignalSession.versionByte w ≠ wireWhisper := by decide
  exact hAll v

private theorem mut_exec_bind {σ α β : Type} (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    (m >>= f).exec s =
      match m.exec s with
      | (.error e, s') => (.error e, s')
      | (.ok a, s') => (f a).exec s' := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  rw [ExceptT.run_bind, StateT.run_bind]
  cases m.run.run s with
  | mk res _ => cases res <;> rfl

private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) :
    (pure a : CryptoGames.LibsignalSession.Mut σ α).exec s = (.ok a, s) := rfl

private theorem mut_exec_get {σ : Type} (s : σ) :
    (get : CryptoGames.LibsignalSession.Mut σ σ).exec s = (.ok s, s) := rfl

private theorem mut_exec_set {σ : Type} (s' s : σ) :
    (set s' : CryptoGames.LibsignalSession.Mut σ Unit).exec s = (.ok (), s') := rfl

private theorem mut_exec_throw {σ α : Type} (e : CryptoGames.LibsignalSession.SignalProtocolError)
    (s : σ) :
    (throw e : CryptoGames.LibsignalSession.Mut σ α).exec s = (.error e, s) := rfl

private theorem mut_exec_liftE {σ α : Type}
    (r : Except CryptoGames.LibsignalSession.SignalProtocolError α) (s : σ) :
    (CryptoGames.LibsignalSession.liftE r : CryptoGames.LibsignalSession.Mut σ α).exec s =
      (r, s) := by
  cases r <;> rfl

private theorem fixedSpk_send_wire_props (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (ℓ : ℕ) (spkCoins : BitVec 256) (g : GhostState Bytes) (pt : Plain ℓ) (r : BitVec 512) :
    let ct := (CryptoVerification.E2E.sessionSchemeFixedSpk
      (CryptoVerification.E2E.paramsIdsWithSpqr C
        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
      ℓ spkCoins).send g pt r |>.2
    ct.length ≤ 32 * (ℓ / 32) + 450 ∧ ∀ rest, ct ≠ wireWhisper :: rest := by
  dsimp only [CryptoVerification.E2E.sessionSchemeFixedSpk, CryptoGames.LibsignalSession.Params.send,
    CryptoGames.LibsignalSession.SessionState.messageEncrypt]
  cases hfrom :
      CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState.exec g.session with
  | mk resFrom taken =>
    cases resFrom with
    | error _ => exact ⟨by simp, fun _ h => nomatch h⟩
    | ok o0 =>
      dsimp only
      let P0 := CryptoVerification.E2E.paramsIdsWithSpqr C
        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB
      cases henc :
          (CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt P0.C P0.codec P0.spqr
            pt.toList (g.session.encryptAddresses (P0.sendAddrs g.party)) r).exec o0 with
      | mk resEnc o1 =>
        cases resEnc with
        | error _ => exact ⟨by simp, fun _ h => nomatch h⟩
        | ok msg =>
          dsimp only
          unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt at henc
          rw [mut_exec_bind, mut_exec_get] at henc
          dsimp only at henc
          cases hpan : P0.spqr.sendPanics o0.pqrState r
          · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc
            cases hsp : P0.spqr.send o0.pqrState r with
            | none => rw [hsp, mut_exec_throw] at henc; cases henc
            | some triple =>
              rcases triple with ⟨newPq, pqKey, pqMsg⟩
              rw [hsp] at henc; dsimp only at henc
              rw [mut_exec_bind, mut_exec_liftE] at henc
              cases hnext : o0.senderChainKey.nextChainKey P0.C.F with
              | error _ => rw [hnext] at henc; cases henc
              | ok ckNext =>
                rw [hnext] at henc; dsimp only at henc
                rw [mut_exec_bind, mut_exec_set] at henc; dsimp only at henc
                rw [mut_exec_pure] at henc
                injection henc with hok _; injection hok with hmsg; rw [← hmsg]
                have hct :
                    (CryptoGames.LibsignalSession.aesCbcEncrypt C.E
                      ((o0.senderChainKey.messageKeys C.F).generateKeys C.F pqKey).cipherKey
                      ((o0.senderChainKey.messageKeys C.F).generateKeys C.F pqKey).iv
                      pt.toList).length ≤ 32 * (ℓ / 32 + 2) := by
                  rw [Computational.Proofs.E2E.Dsl.ClampsLossless.aesCbcEncrypt_length_eq]; omega
                have hpq : pqMsg.length ≤ 96 :=
                  Computational.Proofs.E2E.Dsl.SmReachInvParty.spqrV1Send_pqMsg_length_le_96
                    C.F K o0.pqrState r hsp
                have haddr :
                    ∀ a ∈ g.session.encryptAddresses (P0.sendAddrs g.party), a.length ≤ 128 := by
                  intro a ha
                  unfold CryptoGames.LibsignalSession.SessionState.encryptAddresses at ha
                  cases hp : g.session.pendingPreKey with
                  | false => simp [hp] at ha
                  | true =>
                    simp only [hp, ↓reduceIte] at ha
                    cases hgP : g.party <;> {
                      rw [hgP] at ha
                      exact Computational.Proofs.E2E.Dsl.SmReachInvParty.serializedPartyAddresses_length_le_128
                        _ _ _ a ha
                    }
                refine ⟨Computational.Proofs.E2E.Dsl.ClampsLossless.signalMsgNew_serialized_length_le
                  C.F o0.sessionVersion _ _ o0.senderRatchetKey.publicKey o0.senderChainKey.index
                  o0.previousCounter _ o0.localIdentityKey o0.remoteIdentityKey pqMsg hct hpq haddr,
                  ?_⟩
                intro rest hcons
                dsimp only [CryptoGames.LibsignalSession.SignalMessage.new,
                  CryptoGames.LibsignalSession.serializeContent, List.cons_append] at hcons
                exact versionByte_ne_wireWhisper o0.sessionVersion (List.cons.inj hcons).1
          · simp only [hpan, ↓reduceIte] at henc
            try rw [mut_exec_bind] at henc
            rw [mut_exec_throw] at henc; cases henc

private def DrvNoWhisperTrans {S : Setup} {ℓ : ℕ} (σ : BHE2EDrvState S ℓ) : Prop :=
  ∀ d ∈ σ.insts, ∀ gs ∈ d.gs, ∀ rec_ ∈ gs.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest

private theorem inTransit_wireWhisper_isSome_eq_false {ℓ : ℕ}
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (h : ∀ rec_ ∈ gs.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest)
    (P : Party) (rest : Bytes) :
    (gs.inTransit P (wireWhisper :: rest)).isSome = false := by
  cases hfind : gs.inTransit P (wireWhisper :: rest) with
  | none => rfl
  | some rec_ =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
      exact False.elim (h rec_ hmem rest hpred.2)

private theorem bhDecodePreKeyMsgE_wireWhisper_cons (rest : Bytes) :
    bhDecodePreKeyMsgE (wireWhisper :: rest) = none := by
  unfold bhDecodePreKeyMsgE wireWhisper wirePrekey
  split <;> rfl

private theorem bhE2ELocalStartSessionTracked_props {τ : Type} {S : Setup} {ℓ : ℕ}
    (initTrack : SampledSessionKey → τ)
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (bMode? : Option Bool)
    {σH : BHE2EDrvState S ℓ × List τ} (hNW : DrvNoWhisperTrans σH.1)
    (hReach : DrvSmReachInv C K σH.1)
    (sid : SignalPqxdh.SessionId S) {out : Option ℕ × (BHE2EDrvState S ℓ × List τ)}
    (hout : out ∈ support (bhE2ELocalStartSessionTracked initTrack ki C K bMode? σH sid)) :
    out.2.1.toModelDriverBase = σH.1.toModelDriverBase ∧
    DrvNoWhisperTrans out.2.1 ∧
    DrvSmReachInv C K out.2.1 ∧
    (out.1 = none → out.2.1.insts.length = σH.1.insts.length) ∧
    (∀ idx, out.1 = some idx → idx = σH.1.insts.length ∧
      out.2.1.insts.length = σH.1.insts.length + 1) ∧
    (σH.1.st.principals.map Prod.fst ⊆ out.2.1.st.principals.map Prod.fst ∧
     σH.1.st.spkBundles.map Prod.fst ⊆ out.2.1.st.spkBundles.map Prod.fst ∧
     σH.1.st.opkEntries.map Prod.fst ⊆ out.2.1.st.opkEntries.map Prod.fst ∧
     σH.1.st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
       out.2.1.st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) := by
  unfold bhE2ELocalStartSessionTracked at hout
  dsimp only at hout
  split at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout
    exact ⟨rfl, hNW, hReach, fun _ => rfl, fun _ h => (by cases h),
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩⟩
  · simp only [mem_support_bind_iff] at hout
    rcases hout with ⟨⟨kr1, st1⟩, h1, hout⟩
    have hm1 := hKi.mono _ σH.1.st kr1 st1 h1
    cases kr1 with
    | drKeyResp dk =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨kr2, st2⟩, h2, ac, -, rfl⟩
      have hm2 := hKi.mono _ st1 kr2 st2 h2
      have hMono : σH.1.st.principals.map Prod.fst ⊆ st2.principals.map Prod.fst ∧
          σH.1.st.spkBundles.map Prod.fst ⊆ st2.spkBundles.map Prod.fst ∧
          σH.1.st.opkEntries.map Prod.fst ⊆ st2.opkEntries.map Prod.fst ∧
          σH.1.st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
            st2.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid :=
        ⟨fun _ hx => hm2.1 (hm1.1 hx), fun _ hx => hm2.2.1 (hm1.2.1 hx),
         fun _ hx => hm2.2.2.1 (hm1.2.2.1 hx), fun _ hx => hm2.2.2.2 (hm1.2.2.2 hx)⟩
      have hReach2 : DrvSmReachInv C K (bhE2EFinishStartSpk C K bMode? { σH.1 with st := st2 } sid (.drKeyResp dk) kr2 ac).2 :=
        drvSmReachInv_finishStartSpk C K bMode? (σ := { σH.1 with st := st2 }) hReach sid (.drKeyResp dk) kr2 ac
      revert hReach2
      dsimp only [bhE2EFinishStartSpk]
      split
      · split_ifs
        · intro hReach2
          refine ⟨rfl, ?_, hReach2, fun h => (by cases h), fun idx h => (by cases h; simp), hMono⟩
          intro d hd gs hgs rec_ hrec
          rw [List.mem_append, List.mem_singleton] at hd
          rcases hd with hd | rfl
          · exact hNW d hd gs hgs rec_ hrec
          · cases bMode? with
            | none => simp at hgs
            | some b => simp at hgs; subst hgs; simp [CryptoGames.SM.initState] at hrec
        · intro hReach2
          exact ⟨rfl, hNW, hReach2, fun _ => rfl, fun _ h => (by cases h), hMono⟩
      · intro hReach2
        exact ⟨rfl, hNW, hReach2, fun _ => rfl, fun _ h => (by cases h), hMono⟩
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout
      exact ⟨rfl, hNW, hReach, fun _ => rfl, fun _ h => (by cases h), hm1⟩

private theorem liftStateT_run_state {σ τ α : Type} (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((CryptoVerification.E2E.liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr =
      (m.run s >>= fun x => pure (x, tr)) := by
  change (StateT.lift (m.run s) : StateT τ ProbComp (α × σ)).run tr = _
  simp [StateT.run_lift]

private theorem deliverRM_smSchemeTrackState_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : CryptoGames.SMSchemeR Key St Msg Coins RCoins C) (cfg : CryptoGames.SM.ConfigR St Msg C)
    (q : Party × C) :
    CryptoVerification.E2E.deliverRM
      (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState (τ := τ) sm) cfg q =
      CryptoVerification.E2E.liftStateT (CryptoGames.SM.deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state]
  unfold CryptoVerification.E2E.deliverRM CryptoGames.SM.deliverR
    Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
  cases s.inTransit P.other c with
  | none => simp
  | some r =>
    dsimp only
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind]
    congr 1; funext rc
    cases sm.receive (s.st P) c rc with
    | none => split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]
    | some x =>
      rcases x with ⟨st', t', i', m'⟩
      dsimp only
      split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]

private theorem injectRM_smSchemeTrackState_eq {Key St Msg Coins RCoins C τ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (sm : CryptoGames.SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ)
    (cfg : CryptoGames.SM.ConfigR St Msg C) :
    CryptoVerification.E2E.injectRM
      (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState (τ := τ) sm)
      Δ qep cfg =
      fun q => CryptoVerification.E2E.liftStateT (CryptoGames.SM.injectR sm Δ qep cfg q) := by
  funext ⟨P, c⟩; ext s tr
  rw [liftStateT_run_state]
  unfold CryptoVerification.E2E.injectRM CryptoGames.SM.injectR
    Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c)) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, StateT.run_bind,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc]
  congr 1; funext rc
  cases sm.receive (s.st P) c rc with
  | none => simp
  | some x =>
    rcases x with ⟨st', t', i', m'⟩
    dsimp only
    split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]

private theorem oracleImplRSessionTracked_preserves_noWhisp {τ : Type} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (spkCoins : BitVec 256) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {gs gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    {tr tr' : τ} {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q}
    (hNW : ∀ rec_ ∈ gs.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest)
    (hout : ((r, gs'), tr') ∈ support
      (((oracleImplRSessionTracked T
        (CryptoVerification.E2E.sessionSchemeFixedSpk
          (CryptoVerification.E2E.paramsIdsWithSpqr C
            (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
          ℓ spkCoins)
        (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) q).run gs).run tr)) :
    ∀ rec_ ∈ gs'.trans, ∀ rest, rec_.ct ≠ wireWhisper :: rest := by
  have hRec : ∀ (s1 : GameState (GhostState Bytes) (Plain ℓ) Bytes) (P : Party) stNew rec_ ch,
      (∀ r0 ∈ s1.trans, ∀ rest, r0.ct ≠ wireWhisper :: rest) →
      (∀ rest, rec_.ct ≠ wireWhisper :: rest) →
      ∀ r0 ∈ (s1.record (2 + 1) P stNew rec_ ch).trans, ∀ rest, r0.ct ≠ wireWhisper :: rest := by
    intro s1 P stNew rec_ ch h1 h2 r0 hr0
    simp only [GameState.record, List.mem_cons] at hr0
    rcases hr0 with rfl | hr0
    · exact h2
    · exact h1 r0 hr0
  have hEp : ∀ {P bad s1}, gs.epMgmt (2 + 1) qep P bad = some s1 →
      ∀ r0 ∈ s1.trans, ∀ rest, r0.ct ≠ wireWhisper :: rest := by
    intro P bad s1 hep
    unfold GameState.epMgmt at hep
    split_ifs at hep <;> cases hep <;> exact hNW
  rcases q with (((⟨P, m, optR⟩ | ⟨P, m0, m1, optR⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · -- tr
    change _ ∈ support (((Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked
      T _ (2 + 1) qep _ (P, m, optR)).run gs).run tr) at hout
    unfold Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout
    · simp [StateT.run_pure] at hout; obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
    · simp [StateT.run_pure] at hout; obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
        bind_assoc, pure_bind, mem_support_bind_iff] at hout
      rcases hout with ⟨⟨coins, bad⟩, -, hout⟩
      cases hep : gs.epMgmt (2 + 1) qep P bad with
      | none => simp [hep, StateT.run_pure] at hout; obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
      | some s1 =>
          have hLiftRun : ∀ (f : τ → ProbComp (Bool × τ))
              (k : Bool → StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) (Option Bytes))
              (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (t : τ),
              ((StateT.lift f >>= k).run s).run t = (f t >>= fun p => ((k p.1).run s).run p.2) :=
            fun _ _ _ _ => by simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]; rfl
          simp only [hep] at hout
          rw [hLiftRun] at hout
          rcases hOn : T.onSend s1 P coins tr with ⟨isB, trHalt, mkOk⟩
          simp only [hOn, pure_bind] at hout
          cases isB
          · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
              pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
            obtain ⟨⟨_, rfl⟩, _⟩ := hout
            exact hRec s1 P _ _ false (hEp hep) (fixedSpk_send_wire_props C K idA idB ℓ spkCoins (s1.st P) m coins).2
          · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
            obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
  · -- ch
    change _ ∈ support (((Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked
      T _ (2 + 1) qep _ (P, m0, m1, optR)).run gs).run tr) at hout
    unfold Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    by_cases hSend : (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT).sendOK gs P = false
    · simp [hSend, StateT.run_pure] at hout; obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
    · have hSendT : (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT).sendOK gs P = true :=
        Bool.eq_true_of_not_eq_false hSend
      simp only [hSendT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
      by_cases hWin : gs.win = true
      · simp [hWin, StateT.run_pure] at hout; obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
      · simp only [hWin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hout
        rcases hout with ⟨⟨coins, bad⟩, -, hout⟩
        cases hep : gs.epMgmt (2 + 1) qep P bad with
        | none => simp [hep, StateT.run_pure] at hout; obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
        | some s1 =>
            simp only [hep] at hout
            by_cases hSafe : (!(s1.safeCh (2 + 1) P) ||
                !(CryptoVerification.E2E.configRefuseEarlyBobCorr (St := GhostState Bytes)
                    (Msg := Plain ℓ) decT encT).base.challAllowedIn (s1.epoch P)) = true
            · simp [hSafe, StateT.run_pure] at hout; obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
            · have hLiftRun : ∀ (f : τ → ProbComp (Bool × τ))
                  (k : Bool → StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) (Option Bytes))
                  (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (t : τ),
                  ((StateT.lift f >>= k).run s).run t = (f t >>= fun p => ((k p.1).run s).run p.2) :=
                fun _ _ _ _ => by simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]; rfl
              simp only [hSafe, Bool.false_eq_true, ↓reduceIte] at hout
              rw [hLiftRun] at hout
              rcases hOn : T.onSend s1 P coins tr with ⟨isB, trHalt, mkOk⟩
              simp only [hOn, pure_bind] at hout
              cases isB
              · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                  pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
                obtain ⟨⟨_, rfl⟩, _⟩ := hout
                exact hRec s1 P _ _ true (hEp hep)
                  (fixedSpk_send_wire_props C K idA idB ℓ spkCoins (s1.st P) _ coins).2
              · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
                obtain ⟨⟨_, rfl⟩, _⟩ := hout; exact hNW
  · -- dl
    let sch := CryptoVerification.E2E.sessionSchemeFixedSpk
      (CryptoVerification.E2E.paramsIdsWithSpqr C
        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
      ℓ spkCoins
    change _ ∈ support (((Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked
      T sch (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) (P, c)).run gs).run tr) at hout
    unfold Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked at hout
    dsimp only at hout
    rw [deliverRM_smSchemeTrackState_eq] at hout
    simp only [StateT.run_bind, StateT.run_get, liftStateT_run_state, bind_assoc, pure_bind,
      mem_support_bind_iff] at hout
    rcases hout with ⟨⟨res0, s0⟩, hdl, hout⟩
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure] at hout
    dsimp only [StateT.run] at hout
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨_, rfl, hEq⟩
    obtain ⟨h1, _⟩ := Prod.mk.inj hEq
    obtain ⟨_, hgsEq⟩ := Prod.mk.inj h1
    subst hgsEq
    unfold CryptoGames.SM.deliverR at hdl
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hdl
    split_ifs at hdl
    · simp [StateT.run_pure] at hdl; obtain ⟨_, hEqs⟩ := hdl; rw [hEqs]; exact hNW
    · cases hfind : gs.inTransit P.other c with
      | none => simp [hfind, StateT.run_pure] at hdl; obtain ⟨_, hEqs⟩ := hdl; rw [hEqs]; exact hNW
      | some rec_ =>
          simp only [hfind, StateT.run_bind, StateT.run_monadLift, monadLift_self,
            bind_assoc, pure_bind, mem_support_bind_iff] at hdl
          rcases hdl with ⟨rc, -, hdl⟩
          cases hrcv : sch.receive (gs.st P) c rc with
          | none =>
              simp only [hrcv] at hdl
              split_ifs at hdl
              · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hdl
                obtain ⟨_, hEqs⟩ := hdl; rw [hEqs]; exact hNW
              · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hdl
                obtain ⟨_, hEqs⟩ := hdl; rw [hEqs]; exact hNW
          | some quad =>
              rcases quad with ⟨st', t', i', m'⟩
              simp only [hrcv] at hdl
              split_ifs at hdl <;> {
                simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hdl
                obtain ⟨_, hEqs⟩ := hdl; rw [hEqs]
                intro r0 hr0
                have : r0 ∈ gs.trans := by
                  simp only [GameState.accept, GameState.delete, List.mem_filter] at hr0
                  exact hr0.1
                exact hNW r0 this
              }
  · -- ij
    let sch := CryptoVerification.E2E.sessionSchemeFixedSpk
      (CryptoVerification.E2E.paramsIdsWithSpqr C
        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
      ℓ spkCoins
    change _ ∈ support (((CryptoVerification.E2E.injectRM
      (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState (τ := τ) sch)
      (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) (P, c)).run gs).run tr) at hout
    rw [injectRM_smSchemeTrackState_eq, liftStateT_run_state] at hout
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨⟨res0, s0⟩, hij, hEq⟩
    cases hEq
    unfold CryptoGames.SM.injectR at hij
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hij
    split_ifs at hij
    · simp [StateT.run_pure] at hij; obtain ⟨_, hEqs⟩ := hij; rw [hEqs]; exact hNW
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
        bind_assoc, pure_bind, mem_support_bind_iff] at hij
      rcases hij with ⟨rc, -, hij⟩
      cases hrcv : sch.receive (gs.st P) c rc with
      | none => simp [hrcv, StateT.run_pure] at hij; obtain ⟨_, hEqs⟩ := hij; rw [hEqs]; exact hNW
      | some quad =>
          rcases quad with ⟨st', t', i', m'⟩
          simp only [hrcv] at hij
          split_ifs at hij
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hij
            obtain ⟨_, hEqs⟩ := hij; rw [hEqs]; exact hNW
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hij
            obtain ⟨_, hEqs⟩ := hij; rw [hEqs]
            intro r0 hr0
            have : r0 ∈ gs.trans := by
              simp only [GameState.accept, GameState.delete, List.mem_filter] at hr0
              exact hr0.1
            exact hNW r0 this
          · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hij
            obtain ⟨_, hEqs⟩ := hij; rw [hEqs]; exact hNW
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hij
            obtain ⟨_, hEqs⟩ := hij; rw [hEqs]; exact hNW
  · -- cr
    change _ ∈ support (((CryptoVerification.E2E.liftStateT
      (CryptoGames.SM.corrR (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
        (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) P) :
      StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) _).run gs).run tr) at hout
    rw [liftStateT_run_state] at hout
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    rcases hout with ⟨⟨res0, s0⟩, hcr, hEq⟩
    cases hEq
    unfold CryptoGames.SM.corrR at hcr
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hcr
    split_ifs at hcr <;>
      (simp [StateT.run_set, StateT.run_pure] at hcr;
       obtain ⟨_, hEqs⟩ := hcr; rw [hEqs]; exact hNW)

private theorem oracleImplRSessionTracked_preserves_gameReachInv {τ : Type} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (spkCoins : BitVec 256) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {gs gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    {r : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range q}
    {tr tr' : τ} (hG : GameReachInv C K gs)
    (hout : ((r, gs'), tr') ∈ support
      (((oracleImplRSessionTracked T
        (CryptoVerification.E2E.sessionSchemeFixedSpk
          (CryptoVerification.E2E.paramsIdsWithSpqr C
            (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
          ℓ spkCoins)
        (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) q).run gs).run tr)) :
    GameReachInv C K gs' := by
  let sch := CryptoVerification.E2E.sessionSchemeFixedSpk
    (CryptoVerification.E2E.paramsIdsWithSpqr C
      (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
    ℓ spkCoins
  let cfg := CryptoVerification.E2E.configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
  have hOf : ((r, gs') ∈ support ((CryptoGames.SM.oracleImplR sch (2 + 1) qep cfg q).run gs)) ∨ gs' = gs := by
    rcases q with (((⟨P, m, optR⟩ | ⟨P, m0, m1, optR⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
    · change _ ∈ support (((Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked
        T sch (2 + 1) qep cfg (P, m, optR)).run gs).run tr) at hout
      unfold Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked at hout
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
      split_ifs at hout with h1 h2
      · simp [StateT.run_pure] at hout; exact Or.inr hout.1.2
      · simp [StateT.run_pure] at hout; exact Or.inr hout.1.2
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
          bind_assoc, pure_bind, mem_support_bind_iff] at hout
        rcases hout with ⟨⟨coins, bad⟩, hS, hout⟩
        cases hep : gs.epMgmt (2 + 1) qep P bad with
        | none => simp [hep, StateT.run_pure] at hout; exact Or.inr hout.1.2
        | some s1 =>
            have hLiftRun : ∀ (f : τ → ProbComp (Bool × τ))
                (k : Bool → StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) (Option Bytes))
                (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (t : τ),
                ((StateT.lift f >>= k).run s).run t = (f t >>= fun p => ((k p.1).run s).run p.2) :=
              fun _ _ _ _ => by simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]; rfl
            simp only [hep] at hout
            rw [hLiftRun] at hout
            rcases hOn : T.onSend s1 P coins tr with ⟨isB, trHalt, mkOk⟩
            simp only [hOn, pure_bind] at hout
            cases isB
            · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
              obtain ⟨⟨rfl, rfl⟩, _⟩ := hout
              left
              change _ ∈ support ((CryptoGames.SM.transmitR sch (2 + 1) qep cfg (P, m, optR)).run gs)
              unfold CryptoGames.SM.transmitR CryptoGames.SM.transmitImpl
              simp only [StateT.run_bind, StateT.run_get, pure_bind, h1, h2, ↓reduceIte,
                Bool.false_eq_true, StateT.run_monadLift, monadLift_self, bind_assoc,
                mem_support_bind_iff]
              exact ⟨(coins, bad), hS, by simp [hep, StateT.run_set]; exact ⟨rfl, rfl⟩⟩
            · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
              exact Or.inr hout.1.2
    · change _ ∈ support (((Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked
        T sch (2 + 1) qep cfg (P, m0, m1, optR)).run gs).run tr) at hout
      unfold Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked at hout
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
      by_cases hSend : cfg.sendOK gs P = false
      · simp [hSend, StateT.run_pure] at hout; exact Or.inr hout.1.2
      · have hSendT : cfg.sendOK gs P = true := Bool.eq_true_of_not_eq_false hSend
        simp only [hSendT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
        by_cases hWin : gs.win = true
        · simp [hWin, StateT.run_pure] at hout; exact Or.inr hout.1.2
        · simp only [hWin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hout
          rcases hout with ⟨⟨coins, bad⟩, hS, hout⟩
          cases hep : gs.epMgmt (2 + 1) qep P bad with
          | none => simp [hep, StateT.run_pure] at hout; exact Or.inr hout.1.2
          | some s1 =>
              simp only [hep] at hout
              by_cases hSafe : (!(s1.safeCh (2 + 1) P) || !cfg.base.challAllowedIn (s1.epoch P)) = true
              · simp [hSafe, StateT.run_pure] at hout; exact Or.inr hout.1.2
              · have hLiftRun : ∀ (f : τ → ProbComp (Bool × τ))
                    (k : Bool → StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) (Option Bytes))
                    (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (t : τ),
                    ((StateT.lift f >>= k).run s).run t = (f t >>= fun p => ((k p.1).run s).run p.2) :=
                  fun _ _ _ _ => by simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]; rfl
                simp only [hSafe, Bool.false_eq_true, ↓reduceIte] at hout
                rw [hLiftRun] at hout
                rcases hOn : T.onSend s1 P coins tr with ⟨isB, trHalt, mkOk⟩
                simp only [hOn, pure_bind] at hout
                cases isB
                · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                    pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
                  obtain ⟨⟨rfl, rfl⟩, _⟩ := hout
                  left
                  change _ ∈ support ((CryptoGames.SM.challR sch (2 + 1) qep cfg (P, m0, m1, optR)).run gs)
                  unfold CryptoGames.SM.challR CryptoGames.SM.challImpl
                  simp only [StateT.run_bind, StateT.run_get, pure_bind, hSendT, hWin,
                    Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift,
                    monadLift_self, bind_assoc, mem_support_bind_iff]
                  exact ⟨(coins, bad), hS, by simp [hep, hSafe, StateT.run_set]; exact ⟨rfl, rfl⟩⟩
                · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
                  exact Or.inr hout.1.2
    · change _ ∈ support (((Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked
        T sch cfg (P, c)).run gs).run tr) at hout
      unfold Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.deliverRSessionTracked at hout
      dsimp only at hout
      rw [deliverRM_smSchemeTrackState_eq] at hout
      simp only [StateT.run_bind, StateT.run_get, liftStateT_run_state, bind_assoc, pure_bind,
        mem_support_bind_iff] at hout
      rcases hout with ⟨⟨res0, s0⟩, hdl, hout⟩
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure] at hout
      dsimp only [StateT.run] at hout
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨_, rfl, hEq⟩
      obtain ⟨h1, _⟩ := Prod.mk.inj hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact Or.inl hdl
    · change _ ∈ support (((CryptoVerification.E2E.injectRM
        (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState (τ := τ) sch)
        (2 + 1) qep cfg (P, c)).run gs).run tr) at hout
      rw [injectRM_smSchemeTrackState_eq, liftStateT_run_state] at hout
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨res0, s0⟩, hij, hEq⟩
      obtain ⟨h1, _⟩ := Prod.mk.inj hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact Or.inl hij
    · change _ ∈ support (((CryptoVerification.E2E.liftStateT
        (CryptoGames.SM.corrR (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) cfg P) :
        StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) _).run gs).run tr) at hout
      rw [liftStateT_run_state] at hout
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨res0, s0⟩, hcr, hEq⟩
      obtain ⟨h1, _⟩ := Prod.mk.inj hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact Or.inl hcr
  rcases hOf with hmem | rfl
  · exact gameReachInv_oracleImplR C K idA idB ℓ (2 + 1) qep spkCoins cfg q hG hmem
  · exact hG

private theorem bhE2EStepLocalSmSessionTracked_props {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σH : BHE2EDrvState S ℓ × List τ} (hNW : DrvNoWhisperTrans σH.1)
    (hReach : DrvSmReachInv C K σH.1)
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {sr : BHE2ESmResp ℓ} {σH' : BHE2EDrvState S ℓ × List τ}
    (hout : (sr, σH') ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    σH'.1.toModelDriverBase = σH.1.toModelDriverBase ∧
    σH'.1.st = σH.1.st ∧
    σH'.1.insts.length = σH.1.insts.length ∧
    DrvNoWhisperTrans σH'.1 ∧
    DrvSmReachInv C K σH'.1 := by
  unfold bhE2EStepLocalSmSessionTracked at hout
  have hpure : (sr, σH') ∈ support (pure (f := ProbComp) (((none, none, none) : BHE2ESmResp ℓ), σH)) →
      σH'.1.toModelDriverBase = σH.1.toModelDriverBase ∧ σH'.1.st = σH.1.st ∧
      σH'.1.insts.length = σH.1.insts.length ∧ DrvNoWhisperTrans σH'.1 ∧ DrvSmReachInv C K σH'.1 := by
    intro h; simp only [support_pure, Set.mem_singleton_iff] at h
    cases h; exact ⟨rfl, rfl, rfl, hNW, hReach⟩
  by_cases hcl : !CryptoVerification.E2E.bhE2EDrvInstClean σH.1 i
  · simp only [hcl, ↓reduceIte] at hout; exact hpure hout
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hout
    cases hd : σH.1.insts[i]? with
    | none => simp only [hd] at hout; exact hpure hout
    | some d =>
      cases him : σH.1.instMeta[i]? with
      | none => simp only [hd, him] at hout; exact hpure hout
      | some im =>
        simp only [hd, him] at hout
        by_cases hbob : (!im.bobAccepted && CryptoVerification.E2E.bhIsBobRecvSMQuery sq &&
            CryptoVerification.E2E.bhE2EInstIkACorr σH.1 d) = true
        · simp only [hbob, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout
          cases hout; exact ⟨rfl, rfl, rfl, hNW, hReach⟩
        · simp only [hbob, Bool.false_eq_true, ↓reduceIte] at hout
          cases hgs : d.gs with
          | none => simp only [hgs] at hout; exact hpure hout
          | some gs =>
            simp only [hgs] at hout
            have hrun : ∀ q', (sr, σH') ∈ support (do
                let tr₀ := (σH.2[i]?).getD (T.init default)
                let ((r, gs'), tr') ←
                  ((oracleImplRSessionTracked T
                    (CryptoVerification.E2E.sessionSchemeFixedSpk
                      (CryptoVerification.E2E.paramsIdsWithSpqr C
                        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
                        d.idA d.idB) ℓ d.spkCoins)
                    (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT)
                    q').run gs).run tr₀
                let accepted := CryptoVerification.E2E.bhIsBobAcceptSMResp q' r
                let im' := if !im.bobAccepted && accepted then
                    ({ im with
                      bobAccepted := true,
                      ikACorrAtAccept := CryptoVerification.E2E.bhE2EInstIkACorr σH.1 d })
                  else im
                let σ1 := ({ σH.1 with
                  insts := σH.1.insts.set i { d with gs := some gs' },
                  instMeta := σH.1.instMeta.set i im' })
                return (CryptoVerification.E2E.bhPackSmResp q' r, (σ1, σH.2.set i tr'))) →
                σH'.1.toModelDriverBase = σH.1.toModelDriverBase ∧ σH'.1.st = σH.1.st ∧
                σH'.1.insts.length = σH.1.insts.length ∧ DrvNoWhisperTrans σH'.1 ∧
                DrvSmReachInv C K σH'.1 := by
              intro q' hr
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
              rcases hr with ⟨⟨⟨r, gs'⟩, tr'⟩, hor, hEq⟩
              cases hEq
              have hlen : i < σH.1.insts.length := by
                by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hd; cases hd
              refine ⟨rfl, rfl, List.length_set, ?_, ?_⟩
              · intro d' hd' gs0 hgs0 rec_ hrec
                have hNWgs := oracleImplRSessionTracked_preserves_noWhisp T C K d.idA d.idB
                  d.spkCoins qep decT encT q' (hNW d (List.mem_of_getElem? hd) gs hgs) hor
                rw [List.mem_iff_getElem?] at hd'
                obtain ⟨k, hk⟩ := hd'
                by_cases hki : k = i
                · subst k; rw [List.getElem?_set_self hlen] at hk; cases hk; cases hgs0
                  exact hNWgs rec_ hrec
                · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
                  exact hNW d' (List.mem_of_getElem? hk) gs0 hgs0 rec_ hrec
              · intro d' hd' gs0 hgs0
                have hRgs := oracleImplRSessionTracked_preserves_gameReachInv T C K d.idA d.idB
                  d.spkCoins qep decT encT q' (hReach d (List.mem_of_getElem? hd) gs hgs) hor
                rw [List.mem_iff_getElem?] at hd'
                obtain ⟨k, hk⟩ := hd'
                by_cases hki : k = i
                · subst k; rw [List.getElem?_set_self hlen] at hk; cases hk; cases hgs0
                  exact hRgs
                · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
                  exact hReach d' (List.mem_of_getElem? hk) gs0 hgs0
            rcases sq with (((_ | _) | ⟨pDl, cDl⟩) | ⟨pIj, cIj⟩) | _
            · exact hrun _ hout
            · exact hrun _ hout
            · cases pDl
              · dsimp only at hout; split_ifs at hout
                · exact hpure hout
                · exact hrun _ hout
              · dsimp only at hout; split_ifs at hout
                · cases hdec : bhDecodePreKeyMsgE cDl
                  · rw [hdec] at hout; exact hpure hout
                  · rw [hdec] at hout; dsimp only at hout; split_ifs at hout
                    · exact hrun _ hout
                    · exact hpure hout
                · cases hdec : bhDecodePreKeyMsgE cDl
                  · rw [hdec] at hout; exact hrun _ hout
                  · rw [hdec] at hout; dsimp only at hout; split_ifs at hout
                    · exact hrun _ hout
                    · exact hpure hout
            · cases pIj
              · dsimp only at hout; split_ifs at hout
                · exact hpure hout
                · exact hrun _ hout
              · dsimp only at hout; split_ifs at hout
                · exact hpure hout
                · cases hdec : bhDecodePreKeyMsgE cIj
                  · rw [hdec] at hout; exact hrun _ hout
                  · rw [hdec] at hout; dsimp only at hout; split_ifs at hout
                    · exact hrun _ hout
                    · exact hpure hout
            · exact hrun _ hout

private theorem encodeSessionRecord_instMetaToV_eq_loc
    {S : Setup} {ℓ : ℕ} {C : Crypto} {K : MlKem}
    (inst : BHAdapterInstMeta S) (g : GhostState Bytes)
    (hg : Computational.Proofs.E2E.Dsl.SmReachInvParty.PartyReachInv C K g) :
    e2eEncodeSessionRecord (ℓ := ℓ) ((instMetaToV (ℓ := ℓ) inst).1, g) =
      bhBinStateOfParty inst g := by
  dsimp only [instMetaToV]
  rw [hg.encodeSessionRecord_lossless]
  unfold bhBinStateOfParty CryptoVerification.E2E.binStateOfUnderExtras
    CryptoVerification.E2E.encodeRecordUnderExtras e2eRecordExtras
  rw [hdrOfV_hdrV]
  cases g.party <;> rfl

private theorem bhE2EStepLocalSmSessionTracked_cr_partyReachInv {τ : Type} {S : Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σH : BHE2EDrvState S ℓ × List τ} (hReach : DrvSmReachInv C K σH.1)
    (i : ℕ) (p : Party)
    {r1 : Option Bytes} {r2 : Option (CryptoGames.SM.RecvResult (Plain ℓ))}
    {g : GhostState Bytes} {σH' : BHE2EDrvState S ℓ × List τ}
    (hout : ((r1, r2, some g), σH') ∈
      support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inr p))) :
    Computational.Proofs.E2E.Dsl.SmReachInvParty.PartyReachInv C K g := by
  unfold bhE2EStepLocalSmSessionTracked at hout
  by_cases hcl : !CryptoVerification.E2E.bhE2EDrvInstClean σH.1 i
  · simp [hcl] at hout
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hout
    cases hd : σH.1.insts[i]? with
    | none => simp [hd] at hout
    | some d =>
      cases him : σH.1.instMeta[i]? with
      | none => simp [hd, him] at hout
      | some im =>
        simp only [hd, him] at hout
        by_cases hbob : (!im.bobAccepted &&
            CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512) (.inr p) &&
            CryptoVerification.E2E.bhE2EInstIkACorr σH.1 d) = true
        · simp [hbob] at hout
        · simp only [hbob, Bool.false_eq_true, ↓reduceIte] at hout
          cases hgs : d.gs with
          | none => simp [hgs] at hout
          | some gs =>
            simp only [hgs, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
            rcases hout with ⟨⟨⟨r, gs'⟩, tr'⟩, hcr, hEq⟩
            have hrEq : r = some g := by
              have hfst := (Prod.mk.inj hEq).1
              dsimp only [CryptoVerification.E2E.bhPackSmResp] at hfst
              exact (Prod.mk.inj (Prod.mk.inj hfst).2).2.symm
            subst hrEq
            have hgsInv := hReach d (List.mem_of_getElem? hd) gs hgs
            change _ ∈ support (((CryptoVerification.E2E.liftStateT
              (CryptoGames.SM.corrR (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes)
                (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT) p) :
              StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) _).run gs).run
              ((σH.2[i]?).getD (T.init default))) at hcr
            rw [liftStateT_run_state] at hcr
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hcr
            rcases hcr with ⟨⟨r0, s0⟩, hcr0, hEq0⟩
            obtain ⟨h1, _⟩ := Prod.mk.inj hEq0
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            unfold CryptoGames.SM.corrR at hcr0
            simp only [StateT.run_bind, StateT.run_get, pure_bind] at hcr0
            by_cases href : gs.win || !gs.corrAllowed p ||
                ((CryptoVerification.E2E.configRefuseEarlyBobCorr
                  (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).r1 &&
                  CryptoGames.SM.inWindow gs p) ||
                !(CryptoVerification.E2E.configRefuseEarlyBobCorr
                  (St := GhostState Bytes) (Msg := Plain ℓ) decT encT).corrOK gs p
            · simp [href, StateT.run_pure] at hcr0
            · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
                Option.some.injEq] at hcr0
              rcases hcr0 with ⟨rfl, _⟩
              exact hgsInv.party p

private theorem bhE2EStepLocalSmSessionTracked_tr_len_le {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (p : Party) (m : Plain ℓ) (optR : Option (BitVec 512))
    {ct : Bytes} {r2 : Option (CryptoGames.SM.RecvResult (Plain ℓ))}
    {r3 : Option (GhostState Bytes)} {σH' : BHE2EDrvState S ℓ × List τ}
    (hout : ((some ct, r2, r3), σH') ∈ support
      (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (.inl (.inl (.inl (.inl (p, m, optR))))))) :
    ct.length ≤ 32 * (ℓ / 32) + 450 := by
  unfold bhE2EStepLocalSmSessionTracked at hout
  by_cases hcl : !CryptoVerification.E2E.bhE2EDrvInstClean σH.1 i
  · simp [hcl] at hout
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hout
    cases hd : σH.1.insts[i]? with
    | none => simp [hd] at hout
    | some d =>
      cases him : σH.1.instMeta[i]? with
      | none => simp [hd, him] at hout
      | some im =>
        simp only [hd, him] at hout
        by_cases hbob : (!im.bobAccepted &&
            CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512)
              (.inl (.inl (.inl (.inl (p, m, optR))))) &&
            CryptoVerification.E2E.bhE2EInstIkACorr σH.1 d) = true
        · simp [hbob] at hout
        · simp only [hbob, Bool.false_eq_true, ↓reduceIte] at hout
          cases hgs : d.gs with
          | none => simp [hgs] at hout
          | some gs =>
            simp only [hgs, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
            rcases hout with ⟨⟨⟨r, gs'⟩, tr'⟩, htr, hEq⟩
            have hr : r = some ct := (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm
            subst hr
            change _ ∈ support (((Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked
              T _ (2 + 1) qep _ (p, m, optR)).run gs).run ((σH.2[i]?).getD (T.init default))) at htr
            unfold Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.transmitRSessionTracked at htr
            simp only [StateT.run_bind, StateT.run_get, pure_bind] at htr
            split_ifs at htr
            · simp [StateT.run_pure] at htr
            · simp [StateT.run_pure] at htr
            · simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
                bind_assoc, pure_bind, mem_support_bind_iff] at htr
              rcases htr with ⟨⟨coins, bad⟩, -, htr⟩
              cases hep : gs.epMgmt (2 + 1) qep p bad with
              | none => simp [hep, StateT.run_pure] at htr
              | some s1 =>
                  have hLiftRun : ∀ (f : τ → ProbComp (Bool × τ))
                      (k : Bool → StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) (Option Bytes))
                      (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (t : τ),
                      ((StateT.lift f >>= k).run s).run t = (f t >>= fun p => ((k p.1).run s).run p.2) :=
                    fun _ _ _ _ => by simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]; rfl
                  simp only [hep] at htr
                  rw [hLiftRun] at htr
                  rcases hOn : T.onSend s1 p coins ((σH.2[i]?).getD (T.init default)) with ⟨isB, trHalt, mkOk⟩
                  simp only [hOn, pure_bind] at htr
                  cases isB
                  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                      pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at htr
                    obtain ⟨⟨hEqCt, _⟩, _⟩ := htr
                    cases hEqCt
                    exact (fixedSpk_send_wire_props C K d.idA d.idB ℓ d.spkCoins (s1.st p) m coins).1
                  · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
                      reduceCtorEq, false_and] at htr

private theorem bhE2EStepLocalSmSessionTracked_ch_len_le {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ)
    (p : Party) (m0 m1 : Plain ℓ) (optR : Option (BitVec 512))
    {ct : Bytes} {r2 : Option (CryptoGames.SM.RecvResult (Plain ℓ))}
    {r3 : Option (GhostState Bytes)} {σH' : BHE2EDrvState S ℓ × List τ}
    (hout : ((some ct, r2, r3), σH') ∈ support
      (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (.inl (.inl (.inl (.inr (p, m0, m1, optR))))))) :
    ct.length ≤ 32 * (ℓ / 32) + 450 := by
  unfold bhE2EStepLocalSmSessionTracked at hout
  by_cases hcl : !CryptoVerification.E2E.bhE2EDrvInstClean σH.1 i
  · simp [hcl] at hout
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hout
    cases hd : σH.1.insts[i]? with
    | none => simp [hd] at hout
    | some d =>
      cases him : σH.1.instMeta[i]? with
      | none => simp [hd, him] at hout
      | some im =>
        simp only [hd, him] at hout
        by_cases hbob : (!im.bobAccepted &&
            CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512)
              (.inl (.inl (.inl (.inr (p, m0, m1, optR))))) &&
            CryptoVerification.E2E.bhE2EInstIkACorr σH.1 d) = true
        · simp [hbob] at hout
        · simp only [hbob, Bool.false_eq_true, ↓reduceIte] at hout
          cases hgs : d.gs with
          | none => simp [hgs] at hout
          | some gs =>
            simp only [hgs, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
            rcases hout with ⟨⟨⟨r, gs'⟩, tr'⟩, htr, hEq⟩
            have hr : r = some ct := (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm
            subst hr
            change _ ∈ support (((Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked
              T _ (2 + 1) qep _ (p, m0, m1, optR)).run gs).run ((σH.2[i]?).getD (T.init default))) at htr
            unfold Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.challRSessionTracked at htr
            simp only [StateT.run_bind, StateT.run_get, pure_bind] at htr
            by_cases hSend : (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT).sendOK gs p = false
            · simp [hSend, StateT.run_pure] at htr
            · have hSendT : (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT).sendOK gs p = true :=
                Bool.eq_true_of_not_eq_false hSend
              simp only [hSendT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htr
              by_cases hWin : gs.win = true
              · simp [hWin, StateT.run_pure] at htr
              · simp only [hWin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                  StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at htr
                rcases htr with ⟨⟨coins, bad⟩, -, htr⟩
                cases hep : gs.epMgmt (2 + 1) qep p bad with
                | none => simp [hep, StateT.run_pure] at htr
                | some s1 =>
                    simp only [hep] at htr
                    by_cases hSafe : (!(s1.safeCh (2 + 1) p) ||
                        !(CryptoVerification.E2E.configRefuseEarlyBobCorr (St := GhostState Bytes)
                            (Msg := Plain ℓ) decT encT).base.challAllowedIn (s1.epoch p)) = true
                    · simp [hSafe, StateT.run_pure] at htr
                    · have hLiftRun : ∀ (f : τ → ProbComp (Bool × τ))
                          (k : Bool → StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT τ ProbComp) (Option Bytes))
                          (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (t : τ),
                          ((StateT.lift f >>= k).run s).run t = (f t >>= fun p => ((k p.1).run s).run p.2) :=
                        fun _ _ _ _ => by simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]; rfl
                      simp only [hSafe, Bool.false_eq_true, ↓reduceIte] at htr
                      rw [hLiftRun] at htr
                      rcases hOn : T.onSend s1 p coins ((σH.2[i]?).getD (T.init default)) with ⟨isB, trHalt, mkOk⟩
                      simp only [hOn, pure_bind] at htr
                      cases isB
                      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                          pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at htr
                        obtain ⟨⟨hEqCt, _⟩, _⟩ := htr
                        cases hEqCt
                        exact (fixedSpk_send_wire_props C K d.idA d.idB ℓ d.spkCoins (s1.st p) _ coins).1
                      · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
                          reduceCtorEq, false_and] at htr

private theorem bhE2EStepLocalSmSessionTracked_ij_wireWhisper_irrel {τ : Type} {S : Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σH : BHE2EDrvState S ℓ × List τ} (hNoWhisp : DrvNoWhisperTrans σH.1)
    (i : ℕ) (P : Party) (r₁ r₂ : Bytes) :
    bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (P, wireWhisper :: r₁))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (P, wireWhisper :: r₂))) := by
  unfold bhE2EStepLocalSmSessionTracked
  by_cases hcl : !CryptoVerification.E2E.bhE2EDrvInstClean σH.1 i
  · simp [hcl]
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    cases hd : σH.1.insts[i]? with
    | none => rfl
    | some d =>
      cases him : σH.1.instMeta[i]? with
      | none => rfl
      | some im =>
        have hBobEq :
            CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512)
              (.inl (.inr (P, wireWhisper :: r₁))) =
            CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512)
              (.inl (.inr (P, wireWhisper :: r₂))) := by
          cases P <;> rfl
        simp only [hBobEq]
        by_cases hbob : (!im.bobAccepted &&
            CryptoVerification.E2E.bhIsBobRecvSMQuery (ℓ := ℓ) (PQC := BitVec 512)
              (.inl (.inr (P, wireWhisper :: r₂))) &&
            CryptoVerification.E2E.bhE2EInstIkACorr σH.1 d) = true
        · simp [hbob]
        · simp only [hbob, Bool.false_eq_true, ↓reduceIte]
          cases hgs : d.gs with
          | none => rfl
          | some gs =>
            have hgsNW := hNoWhisp d (List.mem_of_getElem? hd) gs hgs
            let tr₀ := (σH.2[i]?).getD (T.init default)
            have hRunEq :
                ((oracleImplRSessionTracked T
                  (CryptoVerification.E2E.sessionSchemeFixedSpk
                    (CryptoVerification.E2E.paramsIdsWithSpqr C
                      (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
                      d.idA d.idB) ℓ d.spkCoins)
                  (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT)
                  (.inl (.inr (P, wireWhisper :: r₁)))).run gs).run tr₀ =
                ((oracleImplRSessionTracked T
                  (CryptoVerification.E2E.sessionSchemeFixedSpk
                    (CryptoVerification.E2E.paramsIdsWithSpqr C
                      (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
                      d.idA d.idB) ℓ d.spkCoins)
                  (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT)
                  (.inl (.inr (P, wireWhisper :: r₂)))).run gs).run tr₀ := by
              have hLift : ∀ c : Bytes,
                  ((oracleImplRSessionTracked T
                    (CryptoVerification.E2E.sessionSchemeFixedSpk
                      (CryptoVerification.E2E.paramsIdsWithSpqr C
                        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
                        d.idA d.idB) ℓ d.spkCoins)
                    (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT)
                    (.inl (.inr (P, c)))).run gs).run tr₀ =
                  (fun p => (p, tr₀)) <$>
                    (CryptoGames.SM.injectR
                      (CryptoVerification.E2E.sessionSchemeFixedSpk
                        (CryptoVerification.E2E.paramsIdsWithSpqr C
                          (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
                          d.idA d.idB) ℓ d.spkCoins)
                      (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT)
                      (P, c)).run gs := fun c => by
                change ((CryptoVerification.E2E.injectRM
                  (Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.smSchemeTrackState (τ := τ)
                    (CryptoVerification.E2E.sessionSchemeFixedSpk
                      (CryptoVerification.E2E.paramsIdsWithSpqr C
                        (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K)
                        d.idA d.idB) ℓ d.spkCoins))
                  (2 + 1) qep (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT)
                  (P, c)).run gs).run tr₀ = _
                rw [injectRM_smSchemeTrackState_eq, liftStateT_run_state, map_eq_bind_pure_comp]
                rfl
              rw [hLift, hLift]
              congr 1
              rw [CryptoVerification.E2E.BhAdapterIjHelpersV1.injectR_run,
                CryptoVerification.E2E.BhAdapterIjHelpersV1.injectR_run]
              have htr1 := inTransit_wireWhisper_isSome_eq_false hgsNW P.other r₁
              have htr2 := inTransit_wireWhisper_isSome_eq_false hgsNW P.other r₂
              have hok1 : (CryptoVerification.E2E.configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ)
                  decT encT).injOK (wireWhisper :: r₁) = true :=
                CryptoVerification.E2E.BhAdapterIjHelpersV1.ratchetKeyOnCurve_wireWhisper_cons
                  (Pt := Pt) CryptoVerification.LibsignalProtoCodec.protoSignalCodec decT encT r₁
              have hok2 : (CryptoVerification.E2E.configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ)
                  decT encT).injOK (wireWhisper :: r₂) = true :=
                CryptoVerification.E2E.BhAdapterIjHelpersV1.ratchetKeyOnCurve_wireWhisper_cons
                  (Pt := Pt) CryptoVerification.LibsignalProtoCodec.protoSignalCodec decT encT r₂
              rw [htr1, htr2, hok1, hok2]
              cases (gs.win || false || !gs.safeInj (2 + 1) || !true)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                congr 1; funext rc
                dsimp only [CryptoVerification.E2E.BhAdapterIjHelpersV1.injectPost,
                  CryptoVerification.E2E.sessionSchemeFixedSpk]
                rw [CryptoVerification.E2E.BhAdapterIjHelpersV1.params_receive_wireWhisper_cons,
                  CryptoVerification.E2E.BhAdapterIjHelpersV1.params_receive_wireWhisper_cons]
              · rfl
            cases P
            · dsimp only
              rw [bhDecodePreKeyMsgE_wireWhisper_cons, bhDecodePreKeyMsgE_wireWhisper_cons]
              simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
              dsimp only [tr₀] at hRunEq; rw [hRunEq]
              rfl
            · dsimp only
              by_cases hba : (!im.bobAccepted) = true
              · simp [hba]
              · simp only [hba, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
                rw [bhDecodePreKeyMsgE_wireWhisper_cons, bhDecodePreKeyMsgE_wireWhisper_cons]
                dsimp only
                dsimp only [tr₀] at hRunEq; rw [hRunEq]
                rfl

private theorem bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq {τ : Type} {S : Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {σH : BHE2EDrvState S ℓ × List τ} (hNoWhisp : DrvNoWhisperTrans σH.1)
    (i : ℕ) (P : Party) (y : Bytes) :
    bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (.inl (.inr (P, E2EPureOp.eval ℓ .wrapWhisperWire y))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (.inl (.inr (P, bhShallowWrapWhisper y))) := by
  cases y with
  | nil => rfl
  | cons b bs =>
    simp only [E2EPureOp.eval, bhShallowWrapWhisper, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m, hm⟩ : ∃ m, 32 * (2 * (ℓ / 32) + 26) = m + 1 :=
      ⟨32 * (2 * (ℓ / 32) + 26) - 1, by omega⟩
    rw [hm, List.take_succ_cons]
    exact bhE2EStepLocalSmSessionTracked_ij_wireWhisper_irrel T C K qep decT encT hNoWhisp i P _ (b :: bs)

/-! ## §3. Mirror Invariant & Clamped Hop-1 Expression Equalities -/

private def initSidToSum? {S : Setup} :
    SignalPqxdh.SessionId S →
      Option ((Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk))
  | .sendOPK u i => some (.inl (u, i))
  | .sendNoOPK u i => some (.inr (u, i))
  | .recvOPK .. | .recvNoOPK .. => none

private theorem initSidToSum?_inj {S : Setup} {s₁ s₂ : SignalPqxdh.SessionId S}
    {y : (Fin S.N_id × Fin S.N_send_opk) ⊕ (Fin S.N_id × Fin S.N_send_no_opk)}
    (h₁ : initSidToSum? s₁ = some y) (h₂ : initSidToSum? s₂ = some y) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [initSidToSum?] at h₁ h₂
  · rcases Sum.inl.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩; rfl
  · cases h₁.trans h₂.symm
  · cases h₁.trans h₂.symm
  · rcases Sum.inr.inj (h₁.trans h₂.symm) with ⟨rfl, rfl⟩; rfl

private structure MirrorKiInv {S : Setup} (d : ModelDriverBase S) (st : KeyIndState S) : Prop where
  prins_sub : ∀ u, u ∈ d.prins.map Prod.fst → u.val ∈ st.principals.map Prod.fst
  prins_nodup : (d.prins.map Prod.fst).Nodup
  bundles_sub : ∀ p, p ∈ d.bundles.map Prod.fst → (p.1.val, p.2.val) ∈ st.spkBundles.map Prod.fst
  bundles_nodup : (d.bundles.map Prod.fst).Nodup
  opks_sub : ∀ p, p ∈ d.opks.map Prod.fst → (p.1.val, p.2.1.val, p.2.2.val) ∈ st.opkEntries.map Prod.fst
  opks_nodup : (d.opks.map Prod.fst).Nodup
  sends_sub : ∀ sid, sid ∈ d.sends.map Prod.fst → sid ∈ st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid
  sends_nodup : (d.sends.map Prod.fst).Nodup
  sends_init : ∀ sid, sid ∈ d.sends.map Prod.fst → (initSidToSum? sid).isSome = true

private theorem mirrorKiInv_empty {S : Setup} (st : KeyIndState S) :
    MirrorKiInv ({} : ModelDriverBase S) st where
  prins_sub := fun _ h => nomatch h
  prins_nodup := List.nodup_nil
  bundles_sub := fun _ h => nomatch h
  bundles_nodup := List.nodup_nil
  opks_sub := fun _ h => nomatch h
  opks_nodup := List.nodup_nil
  sends_sub := fun _ h => nomatch h
  sends_nodup := List.nodup_nil
  sends_init := fun _ h => nomatch h

private theorem mirrorKiInv_mono {S : Setup} {d : ModelDriverBase S} {st st' : KeyIndState S}
    (h : MirrorKiInv d st)
    (hm : st.principals.map Prod.fst ⊆ st'.principals.map Prod.fst ∧
          st.spkBundles.map Prod.fst ⊆ st'.spkBundles.map Prod.fst ∧
          st.opkEntries.map Prod.fst ⊆ st'.opkEntries.map Prod.fst ∧
          st.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid ⊆
            st'.sessions.map SignalPqxdh.KeyIndInitiatorEntry.sid) :
    MirrorKiInv d st' where
  prins_sub u hu := hm.1 (h.prins_sub u hu)
  prins_nodup := h.prins_nodup
  bundles_sub p hp := hm.2.1 (h.bundles_sub p hp)
  bundles_nodup := h.bundles_nodup
  opks_sub p hp := hm.2.2.1 (h.opks_sub p hp)
  opks_nodup := h.opks_nodup
  sends_sub s hs := hm.2.2.2 (h.sends_sub s hs)
  sends_nodup := h.sends_nodup
  sends_init := h.sends_init

private theorem mirrorKiInv_lengths {S : Setup} {d : ModelDriverBase S} {st : KeyIndState S}
    (h : MirrorKiInv d st) :
    d.prins.length ≤ S.N_id ∧ d.bundles.length ≤ S.N_spk_tot ∧
    d.opks.length ≤ S.N_opk_tot ∧ d.sends.length ≤ S.N_send_tot := by
  have h1 : d.prins.length ≤ S.N_id := by
    have := h.prins_nodup.length_le_card
    simpa [Fintype.card_fin] using this
  have h2 : d.bundles.length ≤ S.N_spk_tot := by
    have := h.bundles_nodup.length_le_card
    simpa [SignalPqxdh.Setup.N_spk_tot, Fintype.card_prod, Fintype.card_fin] using this
  have h3 : d.opks.length ≤ S.N_opk_tot := by
    have := h.opks_nodup.length_le_card
    simpa [SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_spk_tot, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_assoc] using this
  have h4 : d.sends.length ≤ S.N_send_tot := by
    have hnd : ((d.sends.map Prod.fst).filterMap initSidToSum?).Nodup := by
      have hsub : ∀ l : List (SignalPqxdh.SessionId S), l.Nodup → (l.filterMap initSidToSum?).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
            intro hl
            rw [List.nodup_cons] at hl
            cases hx : initSidToSum? x with
            | none => simp [hx, ih hl.2]
            | some y =>
                simp only [List.filterMap_cons, hx, List.nodup_cons]
                refine ⟨fun hmem => ?_, ih hl.2⟩
                rw [List.mem_filterMap] at hmem
                obtain ⟨z, hz, hzy⟩ := hmem
                exact hl.1 (initSidToSum?_inj hx hzy ▸ hz)
      exact hsub _ h.sends_nodup
    have hlen : ((d.sends.map Prod.fst).filterMap initSidToSum?).length = d.sends.length := by
      have haux : ∀ l : List (SignalPqxdh.SessionId S),
          (∀ s ∈ l, (initSidToSum? s).isSome = true) → (l.filterMap initSidToSum?).length = l.length := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro hxs
            cases hx : initSidToSum? x with
            | none => have := hxs x List.mem_cons_self; simp [hx] at this
            | some y =>
                simp [hx, ih fun s hs => hxs s (List.mem_cons_of_mem _ hs)]
      simpa using haux (d.sends.map Prod.fst) h.sends_init
    have hcard := hnd.length_le_card
    rw [hlen] at hcard
    simpa [SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_send_opk_tot,
      SignalPqxdh.Setup.N_send_no_opk_tot, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin] using hcard
  exact ⟨h1, h2, h3, h4⟩

private theorem mirrorKiInv_bhBaseMirror {S : Setup}
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) {d : ModelDriverBase S} {st st' : KeyIndState S}
    (h : MirrorKiInv d st) (kq : KeyIndQuery S) (kr : KeyIndResponse)
    (hsup : (kr, st') ∈ support ((ki kq).run st)) :
    MirrorKiInv (bhBaseMirror d kq kr) st' := by
  have hm := hKi.mono kq st kr st' hsup
  have h' := mirrorKiInv_mono h hm
  cases kq with
  | initPrin u =>
      cases kr with
      | initPrinResp ikPk sPk =>
          obtain ⟨hnot, hin⟩ := hKi.initPrin_fresh u st ikPk sPk st' hsup
          refine ⟨fun v hv => ?_, ?_, h'.bundles_sub, h'.bundles_nodup, h'.opks_sub,
            h'.opks_nodup, h'.sends_sub, h'.sends_nodup, h'.sends_init⟩
          · simp only [bhBaseMirror, List.map_cons, List.mem_cons] at hv
            rcases hv with rfl | hv
            · exact hin
            · exact h'.prins_sub v hv
          · simp only [bhBaseMirror, List.map_cons, List.nodup_cons]
            exact ⟨fun hmem => hnot (h.prins_sub u hmem), h.prins_nodup⟩
      | _ => exact h'
  | genSPK u j =>
      cases kr with
      | bundleResp bnd =>
          obtain ⟨hnot, hin⟩ := hKi.genSPK_fresh u j st bnd st' hsup
          refine ⟨h'.prins_sub, h'.prins_nodup, fun p hp => ?_, ?_, h'.opks_sub, h'.opks_nodup,
            h'.sends_sub, h'.sends_nodup, h'.sends_init⟩
          · simp only [bhBaseMirror, List.map_cons, List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hin
            · exact h'.bundles_sub p hp
          · simp only [bhBaseMirror, List.map_cons, List.nodup_cons]
            exact ⟨fun hmem => hnot (h.bundles_sub (u, j) hmem), h.bundles_nodup⟩
      | _ => exact h'
  | genOPK u j o =>
      cases kr with
      | pkResp pk =>
          obtain ⟨hnot, hin⟩ := hKi.genOPK_fresh u j o st pk st' hsup
          refine ⟨h'.prins_sub, h'.prins_nodup, h'.bundles_sub, h'.bundles_nodup, fun p hp => ?_, ?_,
            h'.sends_sub, h'.sends_nodup, h'.sends_init⟩
          · simp only [bhBaseMirror, List.map_cons, List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hin
            · exact h'.opks_sub p hp
          · simp only [bhBaseMirror, List.map_cons, List.nodup_cons]
            exact ⟨fun hmem => hnot (h.opks_sub (u, j, o) hmem), h.opks_nodup⟩
      | _ => exact h'
  | initiateOPK u i bnd =>
      cases kr with
      | hdrResp hdr =>
          obtain ⟨hnot, hin⟩ := hKi.initiateOPK_fresh u i bnd st hdr st' hsup
          refine ⟨h'.prins_sub, h'.prins_nodup, h'.bundles_sub, h'.bundles_nodup, h'.opks_sub,
            h'.opks_nodup, fun s hs => ?_, ?_, fun s hs => ?_⟩
          · simp only [bhBaseMirror, List.map_cons, List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact hin
            · exact h'.sends_sub s hs
          · simp only [bhBaseMirror, List.map_cons, List.nodup_cons]
            exact ⟨fun hmem => hnot (h.sends_sub (.sendOPK u i) hmem), h.sends_nodup⟩
          · simp only [bhBaseMirror, List.map_cons, List.mem_cons] at hs
            rcases hs with rfl | hs
            · rfl
            · exact h.sends_init s hs
      | _ => exact h'
  | initiateNoOPK u i bnd =>
      cases kr with
      | hdrResp hdr =>
          obtain ⟨hnot, hin⟩ := hKi.initiateNoOPK_fresh u i bnd st hdr st' hsup
          refine ⟨h'.prins_sub, h'.prins_nodup, h'.bundles_sub, h'.bundles_nodup, h'.opks_sub,
            h'.opks_nodup, fun s hs => ?_, ?_, fun s hs => ?_⟩
          · simp only [bhBaseMirror, List.map_cons, List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact hin
            · exact h'.sends_sub s hs
          · simp only [bhBaseMirror, List.map_cons, List.nodup_cons]
            exact ⟨fun hmem => hnot (h.sends_sub (.sendNoOPK u i) hmem), h.sends_nodup⟩
          · simp only [bhBaseMirror, List.map_cons, List.mem_cons] at hs
            rcases hs with rfl | hs
            · rfl
            · exact h.sends_init s hs
      | _ => exact h'
  | corruptIK _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _
  | roQuery _ | revealSessionKey _ | registerKey _ | revealSpkSk _ _ | revealDhSecrets =>
      exact h'

private theorem eval_stepBaseMirrorHop1Expr_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (b : QueryBudget) {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ decT encT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ decT encT) Γ keyIndRT)
    (d : ModelDriverBase S) (ρ : Env Γ)
    (hdrv : drv.eval ρ = drvMirrorToV (ℓ := ℓ) d)
    (h1 : (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))).prins.length ≤ M_id_on S b)
    (h2 : (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))).bundles.length ≤ M_spk_on S b)
    (h3 : (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))).opks.length ≤ M_opk_on S b)
    (h4 : (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))).sends.length ≤ M_send_on S b) :
    (stepBaseMirrorHop1Expr S b drv kq kr).eval ρ =
      drvMirrorToV (ℓ := ℓ)
        (bhBaseMirror d (keyIndQdec (ℓ := ℓ) (kq.eval ρ)) (keyIndRdec (ℓ := ℓ) (kr.eval ρ))) := by
  have hstep := eval_stepBaseMirrorExpr drv kq kr d ρ hdrv
  rw [← hstep]
  unfold stepBaseMirrorHop1Expr Computational.Proofs.E2E.Dsl.CliAdapterCosted.stepBaseMirrorExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    env_get_zero, env_get_succ]
  rw [hdrv]
  rcases hkq : kq.eval ρ with
      u | (u | (⟨u, j⟩ | (⟨u, j, o⟩ | (⟨u, i, bnd⟩ | (⟨u, i, bnd⟩ | rest)))))
  · rcases hkr : kr.eval ρ with _ | (⟨ik, _⟩ | (pk | (_ | (bn | (hd | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at h1
    dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h1 ⊢
    rw [List.take_of_length_le (by simp at h1 ⊢; omega)]
  · rfl
  · rcases hkr : kr.eval ρ with _ | (⟨ik, _⟩ | (pk | (_ | (bn | (hd | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at h2
    dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h2 ⊢
    rw [List.take_of_length_le (by simp at h2 ⊢; omega)]
  · rcases hkr : kr.eval ρ with _ | (⟨ik, _⟩ | (pk | (_ | (bn | (hd | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at h3
    dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h3 ⊢
    rw [List.take_of_length_le (by simp at h3 ⊢; omega)]
  · rcases hkr : kr.eval ρ with _ | (⟨ik, _⟩ | (pk | (_ | (bn | (hd | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at h4
    dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h4 ⊢
    rw [List.take_of_length_le (by simp at h4 ⊢; omega)]
  · rcases hkr : kr.eval ρ with _ | (⟨ik, _⟩ | (pk | (_ | (bn | (hd | (_ | (_ | (_ | (_ | _))))))))) <;>
      try rfl
    rw [hkq, hkr] at h4
    dsimp only [drvMirrorToV, keyIndQdec, keyIndRdec, bhBaseMirror] at h4 ⊢
    rw [List.take_of_length_le (by simp at h4 ⊢; omega)]
  · rcases rest with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl

private theorem eval_guardPromoteHop1Expr_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (b : QueryBudget) {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ decT encT) Γ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ decT encT) Γ (sidT S))
    (d : ModelDriverBase S) (ρ : Env Γ)
    (hdrv : drv.eval ρ = drvMirrorToV (ℓ := ℓ) d)
    (h1 : d.prins.length ≤ M_id_on S b)
    (h2 : d.bundles.length ≤ M_spk_on S b)
    (h3 : d.opks.length ≤ M_opk_on S b)
    (h4 : d.sends.length ≤ M_send_on S b) :
    (guardPromoteHop1Expr S b drv sid).eval ρ =
      ((bhShallowStepMirrorGuard
        (.inr (d, sidOfV (ℓ := ℓ) (sid.eval ρ)))).2).map (instMetaToV (ℓ := ℓ)) := by
  have hS1 : d.prins.length ≤ S.N_id := le_trans h1 (Nat.min_le_right _ _)
  have hS2 : d.bundles.length ≤ S.N_spk_tot := le_trans h2 (Nat.min_le_right _ _)
  have hS3 : d.opks.length ≤ S.N_opk_tot := le_trans h3 (Nat.min_le_right _ _)
  have hS4 : d.sends.length ≤ S.N_send_tot := le_trans h4 (Nat.min_le_right _ _)
  rw [← eval_guardPromoteExpr drv sid d ρ hdrv hS1 hS2 hS3 hS4]
  unfold guardPromoteHop1Expr Computational.Proofs.E2E.Dsl.CliAdapterCosted.guardPromoteExpr
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
  rw [hdrv]
  have hb1 : (drvMirrorToV (ℓ := ℓ) d).1.length ≤ M_id_on S b := by simp [drvMirrorToV]; omega
  have hb2 : (drvMirrorToV (ℓ := ℓ) d).2.1.length ≤ M_spk_on S b := by simp [drvMirrorToV]; omega
  have hb3 : (drvMirrorToV (ℓ := ℓ) d).2.2.1.length ≤ M_opk_on S b := by simp [drvMirrorToV]; omega
  have hb4 : (drvMirrorToV (ℓ := ℓ) d).2.2.2.length ≤ M_send_on S b := by simp [drvMirrorToV]; omega
  have hn1 : (drvMirrorToV (ℓ := ℓ) d).1.length ≤ S.N_id := hb1.trans (Nat.min_le_right _ _)
  have hn2 : (drvMirrorToV (ℓ := ℓ) d).2.1.length ≤ S.N_spk_tot := hb2.trans (Nat.min_le_right _ _)
  have hn3 : (drvMirrorToV (ℓ := ℓ) d).2.2.1.length ≤ S.N_opk_tot := hb3.trans (Nat.min_le_right _ _)
  have hn4 : (drvMirrorToV (ℓ := ℓ) d).2.2.2.length ≤ S.N_send_tot := hb4.trans (Nat.min_le_right _ _)
  rw [List.take_of_length_le hb4, List.take_of_length_le hn4]
  cases List.find? _ (drvMirrorToV (ℓ := ℓ) d).2.2.2 with
  | none => rfl
  | some sbh =>
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      rw [List.take_of_length_le hb2, List.take_of_length_le hn2]
      cases List.find? _ (drvMirrorToV (ℓ := ℓ) d).2.1 with
      | none => rfl
      | some _ =>
          simp only [List.take_of_length_le hb1, List.take_of_length_le hn1]
          cases sbh.2.1.2.2.2.2.1 with
          | none => rfl
          | some _ => simp only [List.take_of_length_le hb3, List.take_of_length_le hn3]

/-! ## §4. Direct Session-Tracked Coupling (`cliAdapterHop1Prog` = `L_bh`) -/

private structure HndlTrackInv {τ : Type} {S : Setup} {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (b : QueryBudget) (qStart : ℕ) (usedOn usedStart : ℕ)
    (s_ad : CliAdapterState S) (σH : BHE2EDrvState S ℓ × List τ) : Prop where
  no_ack : ∀ k inst, s_ad.1 k = some inst → inst.aliceAcked = false
  drv_eq : s_ad.2.2 = σH.1.toModelDriverBase
  mirror_ki : MirrorKiInv s_ad.2.2 σH.1.st
  no_whisp : DrvNoWhisperTrans σH.1
  reach : DrvSmReachInv C K σH.1
  lens_le : σH.1.toModelDriverBase.prins.length ≤ usedOn ∧
            σH.1.toModelDriverBase.bundles.length ≤ usedOn ∧
            σH.1.toModelDriverBase.opks.length ≤ usedOn ∧
            σH.1.toModelDriverBase.sends.length ≤ usedOn
  insts_le : σH.1.insts.length ≤ usedStart
  s_none_ge : ∀ j, σH.1.insts.length ≤ j → s_ad.1 j = none

private theorem wrapSendWire_eq_of_len_le {S : Setup} {ℓ : ℕ}
    (inst : BHAdapterInstMeta S) (hAck : inst.aliceAcked = false)
    (bParty ackFlag : Bool) {ct : Bytes} (hct : ct.length ≤ 32 * (ℓ / 32) + 450) :
    (if bParty then E2EPureOp.eval ℓ .wrapWhisperWire ct
     else if ackFlag then E2EPureOp.eval ℓ .wrapWhisperWire ct
     else E2EPureOp.eval ℓ .wrapPreKeyWire
       (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, ct))) =
    (if bParty then bhShallowWrapWhisper ct
     else if ackFlag then bhShallowWrapWhisper ct
     else bhWrapSendOut inst .A ct) := by
  have hw : E2EPureOp.eval ℓ .wrapWhisperWire ct =
      (if ct.isEmpty then [] else wireWhisper :: ct) :=
    Computational.Proofs.E2E.Dsl.ClampsLossless.e2ePureOps_eval_wrapWhisperWire_lossless
      ℓ ct (by omega)
  cases bParty
  · cases ackFlag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change (e2ePureOps ℓ).eval .wrapPreKeyWire (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, ct)) =
        bhWrapSendOut inst .A ct
      rw [Computational.Proofs.E2E.Dsl.ClampsLossless.e2ePureOps_eval_wrapPreKeyWire_lossless
        ℓ (bhInitRegId inst.sid) (hdrV (ℓ := ℓ) inst.hdr) ct (by omega)]
      dsimp only [bhWrapSendOut, CryptoVerification.E2E.bhAlicePreKeyMsgE]
      rw [hdrOfV_hdrV, hAck]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, bhShallowWrapWhisper]; exact hw
  · simp only [↓reduceIte, bhShallowWrapWhisper]; exact hw

private theorem splitWhisperWire_eval_eq {ℓ : ℕ} (c : Bytes) :
    E2EPureOp.eval ℓ .splitWhisperWire c = bhShallowSplitWhisper c := by
  cases c <;> rfl

private theorem parsePreKeyWire_eval_eq (ℓ : ℕ) (c : Bytes) :
    E2EPureOp.eval ℓ .parsePreKeyWire c =
      (bhDecodePreKeyMsgE c).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)) := by
  change (e2ePureOps ℓ).eval .parsePreKeyWire c = _
  rw [Computational.Proofs.E2E.Dsl.ClampsLossless.e2ePureOps_eval_parsePreKeyWire_lossless,
    e2eDecodePreKeyMsg_eq]
  rfl

private theorem bh_split_wrapWhisperWire (y : Bytes) :
    bhShallowSplitWhisper (bhShallowWrapWhisper y) = if y.isEmpty then none else some y := by
  cases y with
  | nil => rfl
  | cons b bs =>
      simp only [bhShallowWrapWhisper, bhShallowSplitWhisper, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

private theorem partneredInnerBytes_isSome_eq_updateInstMeta_fst {S : Setup} {ℓ : ℕ}
    (inst : BHAdapterInstMeta S) (c : Bytes) (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hm : bhDecodePreKeyMsgE c = some m) :
    (match E2EPureOp.eval ℓ .partneredInnerBytes
        (inst.bobAccepted, (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, c))) with
     | none => false
     | some _ => true) =
      (bhShallowUpdateInstMeta inst false false c).1 := by
  dsimp only [E2EPureOp.eval, bhShallowUpdateInstMeta]
  rw [Computational.Proofs.E2E.Dsl.ClampsLossless.e2ePartneredInnerBytes_lossless,
    e2eDecodePreKeyMsg_eq, hdrOfV_hdrV, hm]
  cases inst.bobAccepted
  · dsimp only [Bool.not_false, ↓reduceIte]
    have hExp : CryptoVerification.E2E.Costed.e2eExpectedPreKeyMsg (bhInitRegId inst.sid)
        inst.hdr m.inner = bhExpectedPreKeyMsg (bhInitRegId inst.sid) inst.hdr m.inner := rfl
    rw [hExp]
    cases (c == wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId inst.sid) inst.hdr m.inner).bytes) <;> rfl
  · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hHdr : CryptoVerification.E2E.Costed.e2eHdrOfPreKeyMsg m = bhHdrOfPreKeyMsg m := rfl
    rw [hHdr]
    cases (bhHdrOfPreKeyMsg m == inst.hdr) <;> rfl

private theorem comp_eval_ite_of_eq {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {v : Bool}
    (hb : b.eval ρ = v) :
    (Comp.ite b c d).eval ρ = (if v then c.eval ρ else d.eval ρ) := by
  rw [Comp.eval, hb]

private theorem comp_eval_caseOpt_of_eq {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {ι : Type}
    {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))}
    {t u : Ty (e2eSig ℓ)} {e : Expr O Γ (.opt t)} {n : Comp O I Γ u}
    {s : Comp O I (t :: Γ) u} {ρ : Env Γ} {v : Option t.denote}
    (he : e.eval ρ = v) :
    (Comp.caseOpt e n s).eval ρ =
      Option.casesOn v (n.eval ρ) (fun x => s.eval (.cons x ρ)) := by
  rw [Comp.eval, he]; cases v <;> rfl

private theorem eval_adapterPureOp {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (op : E2EPureOp)
    (arg : Expr (e2eAdapterOps ℓ decT encT) Γ ((e2ePureOps ℓ).dom op)) (ρ : Env Γ) :
    (adapterPureOp op arg).eval ρ = E2EPureOp.eval ℓ op (arg.eval ρ) := rfl

private def aliceUpdV {S : Setup} {ℓ : ℕ}
    (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote)
    (sV : (cliAdapterStateTy S ℓ).denote) (i : ℕ) : (cliAdapterStateTy S ℓ).denote :=
  match v with
  | none => sV
  | some (.inl _) => sV
  | some (.inr _) => (sV.1, ((fun j => if j = i then true else sV.2.1 j), sV.2.2))

private def bobUpdV {S : Setup} {ℓ : ℕ}
    (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote)
    (sV : (cliAdapterStateTy S ℓ).denote) (i : ℕ)
    (instV : (adapterInstMetaT (ℓ := ℓ)).denote) (mRegId : BitVec 32) :
    (cliAdapterStateTy S ℓ).denote :=
  match v with
  | none => sV
  | some (.inl _) => sV
  | some (.inr _) =>
      let newBobRem := if !instV.2 then mRegId else instV.1.2.2.1
      let newInst := ((instV.1.1, (instV.1.2.1, (newBobRem, instV.1.2.2.2))), true)
      ((fun j => if j = i then some newInst else sV.1 j), sV.2)

private theorem eval_cliAliceUpdateStateExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (cliAdapterStateTy S ℓ))
    (idxVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) .nat)
    (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote) (ρ : Env Γ) :
    (cliAliceUpdateStateExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT) σVar idxVar).eval
        (.cons v ρ) =
      aliceUpdV v ((Expr.var (O := e2eAdapterOps ℓ decT encT) σVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) idxVar).eval (.cons v ρ)) := by
  rcases v with _ | ⟨_ | _⟩ <;> rfl

private theorem eval_cliBobUpdateStateExpr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (σVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (cliAdapterStateTy S ℓ))
    (idxVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) .nat)
    (instVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) (adapterInstMetaT (ℓ := ℓ)))
    (mRegIdVar : Var (.opt (recvResultT (ℓ := ℓ)) :: Γ) CryptoVerification.E2E.Costed.U32)
    (v : (Ty.opt (recvResultT (ℓ := ℓ))).denote) (ρ : Env Γ) :
    (cliBobUpdateStateExpr (S := S) (ℓ := ℓ) (decT := decT) (encT := encT)
        σVar idxVar instVar mRegIdVar).eval (.cons v ρ) =
      bobUpdV v ((Expr.var (O := e2eAdapterOps ℓ decT encT) σVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) idxVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) instVar).eval (.cons v ρ))
        ((Expr.var (O := e2eAdapterOps ℓ decT encT) mRegIdVar).eval (.cons v ρ)) := by
  rcases v with _ | ⟨_ | _⟩ <;> rfl

private theorem aliceUpd_stateToV {S : Setup} {ℓ : ℕ}
    (optR : Option (CryptoGames.SM.RecvResult (Plain ℓ)))
    (s_ad : CliAdapterState S) (i : ℕ) :
    aliceUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i =
      cliAdapterStateToV (ℓ := ℓ) (bhShallowAliceUpdate s_ad i optR) := by
  rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩ <;> rfl

private theorem bobUpd_stateToV {S : Setup} {ℓ : ℕ}
    (optR : Option (CryptoGames.SM.RecvResult (Plain ℓ)))
    (s_ad : CliAdapterState S) (i : ℕ) (inst : BHAdapterInstMeta S)
    (c : Bytes) (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hm : bhDecodePreKeyMsgE c = some m) :
    bobUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i
        (instMetaToV (ℓ := ℓ) inst) m.regId =
      cliAdapterStateToV (ℓ := ℓ) (bhShallowBobUpdate s_ad i inst c optR) := by
  rcases optR with _ | ⟨⟩ | ⟨_, _, _⟩
  · rfl
  · rfl
  · dsimp only [Option.map, recvResultEnc, bobUpdV, bhShallowBobUpdate,
      bhShallowUpdateInstMeta, cliAdapterStateToV, instMetaToV]
    rw [hm]; congr 1; funext j; by_cases hji : j = i <;> simp [hji]

private theorem hndlTrackInv_of_sm_step {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad s_ad' : CliAdapterState S} {σH σH' : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (hNoAck' : ∀ k inst, s_ad'.1 k = some inst → inst.aliceAcked = false)
    (hDrv' : s_ad'.2.2 = s_ad.2.2)
    (hNone' : ∀ j, σH.1.insts.length ≤ j → s_ad'.1 j = none)
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {sr : BHE2ESmResp ℓ}
    (hout : (sr, σH') ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    HndlTrackInv C K b qStart usedOn usedStart s_ad' σH' := by
  obtain ⟨hBaseEq, hStEq, hInstLen, hNW', hReach'⟩ :=
    bhE2EStepLocalSmSessionTracked_props T C K qep decT encT hInv.no_whisp hInv.reach i sq hout
  refine ⟨hNoAck', by rw [hDrv', hInv.drv_eq, hBaseEq], by rw [hDrv', hStEq]; exact hInv.mirror_ki,
    hNW', hReach', by rw [hBaseEq]; exact hInv.lens_le, by rw [hInstLen]; exact hInv.insts_le,
    fun j hj => hNone' j (hInstLen ▸ hj)⟩

private theorem probComp_bind_eq_map_bind {α β γ : Type}
    (p : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ) (h : γ → β)
    (hfg : ∀ a ∈ support p, f a = h <$> g a) :
    p >>= f = h <$> (p >>= g) := by
  rw [map_bind]
  exact bind_congr_of_forall_mem_support p hfg

/-- Step-level coupling predicate for `cliAdapterHop1Prog` vs `L_bh` under
`bhE2EHndlDrvImplWithSessionTracked`. -/
private def HndlStepCoupled {τ : Type} {S : Setup} {ℓ : ℕ} {α : Type}
    (C : Crypto) (K : MlKem) (b : QueryBudget) (qStart usedOn' usedStart' : ℕ)
    (c_hon : ProbComp ((α × (cliAdapterStateTy S ℓ).denote) × (BHE2EDrvState S ℓ × List τ)))
    (c_ref : ProbComp ((α × CliAdapterState S) × (BHE2EDrvState S ℓ × List τ))) : Prop :=
  c_hon = (fun p => ((p.1.1, cliAdapterStateToV (ℓ := ℓ) p.1.2), p.2)) <$> c_ref ∧
  ∀ out ∈ support c_ref, HndlTrackInv C K b qStart usedOn' usedStart' out.1.2 out.2

private def EvalArmHndlHon {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
    (c_hon : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      ((e2eBhAdapterCodec S ℓ).R.denote × (cliAdapterStateTy S ℓ).denote))
    (σH : BHE2EDrvState S ℓ × List τ) :
    ProbComp (((bhGameSpec S ℓ (BitVec 512)).Range t × (cliAdapterStateTy S ℓ).denote) ×
      (BHE2EDrvState S ℓ × List τ)) :=
  (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
    (c_hon >>= fun p => pure ((e2eBhAdapterCodec S ℓ).rdec t p.1, p.2))).run σH

private def EvalArmHndlRef {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : (bhGameSpec S ℓ (BitVec 512)).Domain)
    (c_ref : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      ((bhGameSpec S ℓ (BitVec 512)).Range t × CliAdapterState S))
    (σH : BHE2EDrvState S ℓ × List τ) :
    ProbComp (((bhGameSpec S ℓ (BitVec 512)).Range t × CliAdapterState S) ×
      (BHE2EDrvState S ℓ × List τ)) :=
  (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) c_ref).run σH

private theorem run_hndlDrv_sm {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) :
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
      (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inr ⟨i, sq⟩))))).run σH =
    (fun p => (bhUnpackSmResp sq p.1, p.2)) <$>
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq := by
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    bhE2EHndlDrvImplWithSessionTracked, StateT.run_bind, StateT.run_get, StateT.run_monadLift,
    monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp]
  rfl

private theorem run_hndlDrv_sm_target {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) :
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
      (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512) (.inr ⟨i, sq⟩))).run σH =
    (fun p => (bhUnpackSmResp sq p.1, p.2)) <$>
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq :=
  run_hndlDrv_sm T P ki C K qep decT encT i sq σH

private theorem leaf_hndl_ret_none {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    {t : (bhGameSpec S ℓ (BitVec 512)).Domain} {v : (bhGameSpec S ℓ (BitVec 512)).Range t}
    (hv : (e2eBhAdapterCodec S ℓ).rdec t (.inr (none, (none, none))) = v) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT t
        (pure (.inr (none, (none, none)), cliAdapterStateToV (ℓ := ℓ) s_ad)) σH)
      (EvalArmHndlRef T P ki C K qep decT encT t (pure (v, s_ad)) σH) := by
  subst hv
  unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure, support_pure,
    Set.mem_singleton_iff]
  exact ⟨trivial, fun _ h => by subst h; exact hInv⟩

private theorem leaf_hndl_dl_keep {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (c : Bytes) (bFlag : Bool) (cQ : Bytes)
    (hb : boolToParty bFlag = p) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩)
        (do let optR ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inl (.inr (boolToParty bFlag, cQ)))⟩)))
            pure (.inr (none, (optR.map (recvResultEnc (ℓ := ℓ)), none)),
              cliAdapterStateToV (ℓ := ℓ) s_ad)) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩)
        (do let optR ← bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
              (.inr ⟨i, .inl (.inl (.inr (p, cQ)))⟩)
            return (optR, s_ad)) σH) := by
  subst hb
  unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    run_hndlDrv_sm, run_hndlDrv_sm_target, bind_map_left]
  refine ⟨?_, ?_⟩
  · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨sr, σH'⟩ _ => ?_
    simp only [map_pure, bhUnpackSmResp, smRdec]
    cases sr.2.1 with
    | none => rfl
    | some rr => cases rr <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    rintro out ⟨⟨sr, σH'⟩, hout, rfl⟩
    exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
      hInv.no_ack rfl hInv.s_none_ge i _ hout

private theorem leaf_hndl_dl_alice_ack {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (c body : Bytes) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)
        (do let optR ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inl (.inr (.A, body)))⟩)))
            pure (.inr (none, (optR.map (recvResultEnc (ℓ := ℓ)), none)),
              aliceUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i)) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.A, c)))⟩)
        (do let optR ← bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
              (.inr ⟨i, .inl (.inl (.inr (.A, body)))⟩)
            return (optR, bhShallowAliceUpdate s_ad i optR)) σH) := by
  unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    run_hndlDrv_sm, run_hndlDrv_sm_target, bind_map_left]
  refine ⟨?_, ?_⟩
  · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨sr, σH'⟩ _ => ?_
    simp only [map_pure, bhUnpackSmResp, smRdec]
    cases sr.2.1 with
    | none => rfl
    | some rr => cases rr <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    rintro out ⟨⟨sr, σH'⟩, hout, rfl⟩
    have hA : (∀ k inst, (bhShallowAliceUpdate s_ad i sr.2.1).1 k = some inst → inst.aliceAcked = false) ∧
        (bhShallowAliceUpdate s_ad i sr.2.1).2.2 = s_ad.2.2 ∧
        (∀ j, σH.1.insts.length ≤ j → (bhShallowAliceUpdate s_ad i sr.2.1).1 j = none) := by
      rcases sr.2.1 with _ | ⟨⟩ | ⟨_, _, _⟩ <;> exact ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩
    exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
      hA.1 hA.2.1 hA.2.2 i _ hout

private theorem leaf_hndl_dl_bob_upd {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (c : Bytes) {inst : BHAdapterInstMeta S} (hInst : s_ad.1 i = some inst)
    {m : CryptoVerification.E2E.PreKeyMessageFields} (hm : bhDecodePreKeyMsgE c = some m) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)
        (do let optR ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)))
            pure (.inr (none, (optR.map (recvResultEnc (ℓ := ℓ)), none)),
              bobUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i
                (instMetaToV (ℓ := ℓ) inst) m.regId)) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)
        (do let optR ← bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
              (.inr ⟨i, .inl (.inl (.inr (.B, c)))⟩)
            return (optR, bhShallowBobUpdate s_ad i inst c optR)) σH) := by
  unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    run_hndlDrv_sm, run_hndlDrv_sm_target, bind_map_left]
  refine ⟨?_, ?_⟩
  · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨sr, σH'⟩ _ => ?_
    simp only [map_pure, bhUnpackSmResp, bobUpd_stateToV _ _ _ _ _ _ hm, smRdec]
    cases sr.2.1 with
    | none => rfl
    | some rr => cases rr <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    rintro out ⟨⟨sr, σH'⟩, hout, rfl⟩
    have hiLt : i < σH.1.insts.length := by
      by_contra hge
      have := hInv.s_none_ge i (Nat.le_of_not_lt hge)
      rw [hInst] at this; cases this
    have hB : (∀ k inst0, (bhShallowBobUpdate s_ad i inst c sr.2.1).1 k = some inst0 →
          inst0.aliceAcked = false) ∧
        (bhShallowBobUpdate s_ad i inst c sr.2.1).2.2 = s_ad.2.2 ∧
        (∀ j, σH.1.insts.length ≤ j → (bhShallowBobUpdate s_ad i inst c sr.2.1).1 j = none) := by
      rcases sr.2.1 with _ | ⟨⟩ | ⟨_, _, _⟩
      · exact ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩
      · exact ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩
      · refine ⟨fun k inst0 hk => ?_, rfl, fun j hj => ?_⟩
        · dsimp only [bhShallowBobUpdate] at hk
          split_ifs at hk with hki
          · cases hk; simp [bhShallowUpdateInstMeta, hInv.no_ack i inst hInst]
          · exact hInv.no_ack k inst0 hk
        · have hne : j ≠ i := by omega
          simp [bhShallowBobUpdate, hne, hInv.s_none_ge j hj]
    exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
      hB.1 hB.2.1 hB.2.2 i _ hout

private theorem leaf_hndl_ij_discard {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    {t : (bhGameSpec S ℓ (BitVec 512)).Domain} {v : (bhGameSpec S ℓ (BitVec 512)).Range t}
    (hv : (e2eBhAdapterCodec S ℓ).rdec t (.inr (none, (none, none))) = v)
    (i : ℕ) (bFlag : Bool) (cHon cRef : Bytes)
    (hStepEq : bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (.inl (.inr (boolToParty bFlag, cHon))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i
        (.inl (.inr (boolToParty bFlag, cRef)))) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT t
        (do let _ ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inr (boolToParty bFlag, cHon))⟩)))
            pure (.inr (none, (none, none)), cliAdapterStateToV (ℓ := ℓ) s_ad)) σH)
      (EvalArmHndlRef T P ki C K qep decT encT t
        (do let _ ← bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
              (.inr ⟨i, .inl (.inr (boolToParty bFlag, cRef))⟩)
            return (v, s_ad)) σH) := by
  subst hv
  unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    run_hndlDrv_sm, run_hndlDrv_sm_target, bind_map_left, hStepEq]
  refine ⟨?_, ?_⟩
  · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨sr, σH'⟩ _ => ?_
    simp only [map_pure]
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    rintro out ⟨⟨sr, σH'⟩, hout, rfl⟩
    exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
      hInv.no_ack rfl hInv.s_none_ge i _ hout

private theorem leaf_hndl_ij_keep {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (c : Bytes) (bFlag : Bool) (cHon cRef : Bytes)
    (hb : boolToParty bFlag = p)
    (hStepEq : bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (p, cHon))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (p, cRef)))) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inr (p, c))⟩)
        (do let optR ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inr (boolToParty bFlag, cHon))⟩)))
            pure (.inr (none, (optR.map (recvResultEnc (ℓ := ℓ)), none)),
              cliAdapterStateToV (ℓ := ℓ) s_ad)) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inr (p, c))⟩)
        (do let optR ← bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
              (.inr ⟨i, .inl (.inr (p, cRef))⟩)
            return (optR, s_ad)) σH) := by
  subst hb
  unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    run_hndlDrv_sm, run_hndlDrv_sm_target, bind_map_left, hStepEq]
  refine ⟨?_, ?_⟩
  · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨sr, σH'⟩ _ => ?_
    simp only [map_pure, bhUnpackSmResp, smRdec]
    cases sr.2.1 with
    | none => rfl
    | some rr => cases rr <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    rintro out ⟨⟨sr, σH'⟩, hout, rfl⟩
    exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
      hInv.no_ack rfl hInv.s_none_ge i _ hout

private theorem leaf_hndl_ij_alice_ack {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (c cHon cRef : Bytes)
    (hStepEq : bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (.A, cHon))) =
      bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i (.inl (.inr (.A, cRef)))) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inr (.A, c))⟩)
        (do let optR ← liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query
              (.inr (.inr ⟨i, .inl (.inr (.A, cHon))⟩)))
            pure (.inr (none, (optR.map (recvResultEnc (ℓ := ℓ)), none)),
              aliceUpdV (optR.map (recvResultEnc (ℓ := ℓ))) (cliAdapterStateToV (ℓ := ℓ) s_ad) i)) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inr (.A, c))⟩)
        (do let optR ← bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
              (.inr ⟨i, .inl (.inr (.A, cRef))⟩)
            return (optR, bhShallowAliceUpdate s_ad i optR)) σH) := by
  unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    run_hndlDrv_sm, run_hndlDrv_sm_target, bind_map_left, hStepEq]
  refine ⟨?_, ?_⟩
  · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨sr, σH'⟩ _ => ?_
    simp only [map_pure, bhUnpackSmResp, smRdec]
    cases sr.2.1 with
    | none => rfl
    | some rr => cases rr <;> rfl
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
    rintro out ⟨⟨sr, σH'⟩, hout, rfl⟩
    have hA : (∀ k inst, (bhShallowAliceUpdate s_ad i sr.2.1).1 k = some inst → inst.aliceAcked = false) ∧
        (bhShallowAliceUpdate s_ad i sr.2.1).2.2 = s_ad.2.2 ∧
        (∀ j, σH.1.insts.length ≤ j → (bhShallowAliceUpdate s_ad i sr.2.1).1 j = none) := by
      rcases sr.2.1 with _ | ⟨⟩ | ⟨_, _, _⟩ <;> exact ⟨hInv.no_ack, rfl, hInv.s_none_ge⟩
    exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
      hA.1 hA.2.1 hA.2.2 i _ hout

/-- Out-of-range SM query (`i ≥ σH.1.insts.length`, `s_ad.1 i = none`): `L_bh` returns `none`
with unchanged state under `bhE2EHndlDrvImplWithSessionTracked`, matching `cliAdapterHop1Handle`'s
`idx < qStart` guard! -/
private theorem lbh_sm_out_of_range {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ} {i : ℕ}
    (hsNone : s_ad.1 i = none) (hInstNone : σH.1.insts[i]? = none)
    (sq : (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain) :
    EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, sq⟩)
      (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) s_ad) σH =
      pure (((e2eBhAdapterCodec S ℓ).rdec (.inr ⟨i, sq⟩) (.inr (none, (none, none))), s_ad), σH) := by
  have hStepNone : ∀ sq', bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq' =
      pure ((none, none, none), σH) := fun sq' => by
    unfold bhE2EStepLocalSmSessionTracked
    dsimp only
    split_ifs <;> simp [hInstNone]
  have hRunDl : ∀ p' c',
      (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
        (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
          (.inr (i, .inl (.inl (.inr (p', c'))))))).run σH = pure (none, σH) := fun p' c' => by
    rw [run_hndlDrv_sm_target, hStepNone]; rfl
  have hRunIj : ∀ p' c',
      (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
        (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := BitVec 512)
          (.inr (i, .inl (.inr (p', c')))))).run σH = pure (none, σH) := fun p' c' => by
    rw [run_hndlDrv_sm_target, hStepNone]; rfl
  unfold EvalArmHndlRef bhShallowAdapterGameStep
  rcases sq with (((⟨p, m, optR⟩ | ⟨p, m0, m1, optR⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · simp [hsNone, smRdec]
  · simp [hsNone, smRdec]
  · cases p
    · dsimp only
      cases bhShallowSplitWhisper c with
      | none =>
          dsimp only
          cases bhShallowSplitWhisper (bhShallowWrapWhisper c) with
          | none => simp [hRunDl, smRdec]
          | some _ => simp [smRdec]
      | some body =>
          dsimp only
          cases bhShallowSplitWhisper (bhShallowWrapWhisper body) with
          | none => simp [smRdec]
          | some body' => simp [hRunDl, bhShallowAliceUpdate, smRdec]
    · simp [hsNone, smRdec]
  · cases p
    · dsimp only
      cases bhShallowSplitWhisper c with
      | none => simp [smRdec]
      | some body =>
          dsimp only
          split_ifs
          · cases bhShallowParsePreKey body with
            | none =>
                dsimp only
                cases bhShallowSplitWhisper (bhShallowWrapWhisper body) with
                | none => simp [hRunIj, smRdec]
                | some body' => simp [hRunIj, bhShallowAliceUpdate, smRdec]
            | some _ => simp [hRunIj, bhShallowAliceUpdate, smRdec]
          · simp [smRdec]
    · dsimp only
      cases bhShallowSplitWhisper c with
      | none =>
          dsimp only
          cases bhShallowParsePreKey c with
          | none => simp [hRunIj, smRdec]
          | some _ =>
              dsimp only
              split_ifs
              · simp [hsNone, hRunIj, smRdec]
              · simp [hRunIj, smRdec]
      | some body =>
          dsimp only
          split_ifs
          · cases bhShallowParsePreKey body with
            | none =>
                dsimp only
                cases bhShallowSplitWhisper (bhShallowWrapWhisper body) with
                | none => simp [hRunIj, smRdec]
                | some _ => simp [hRunIj, smRdec]
            | some _ => simp [hRunIj, smRdec]
          · simp [hRunIj, smRdec]
  · simp [hsNone, smRdec]

private theorem bhE2EHndl_step_tr {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (m : Plain ℓ) (optR : Option (BitVec 512)) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, optR))))⟩)
        ((cliAdapterTrArm S ℓ decT encT).eval
          (.cons (partyToBool p, (m, optR))
            (.cons (i, smQenc (St := CryptoVerification.E2E.BinState) (.inl (.inl (.inl (.inl (p, m, optR))))))
              (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                (.cons (.inr (i, smQenc (St := CryptoVerification.E2E.BinState) (.inl (.inl (.inl (.inl (p, m, optR))))))) .nil))))) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, optR))))⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inl (.inl (p, m, optR))))⟩) s_ad) σH) := by
  dsimp only [cliAdapterTrArm, cliQuery, bhShallowAdapterGameStep,
    Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  cases hInst : s_ad.1 i with
  | none =>
      have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by
        simp [cliAdapterStateToV, hInst]
      rw [hInstV]
      exact leaf_hndl_ret_none T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl
  | some inst =>
      have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
        simp [cliAdapterStateToV, hInst]
      rw [hInstV]
      unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
      cases p with
      | A =>
          dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            e2eBhAdapterIface, e2eAdapterIface, partyToBool, boolToParty]
          simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind,
            run_hndlDrv_sm, run_hndlDrv_sm_target]
          refine ⟨?_, ?_⟩
          · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨optCt, r2, r3⟩, σH'⟩ hout => ?_
            cases optCt with
            | none =>
                dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr,
                  env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
                simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
                rfl
            | some ct =>
                have hlen := bhE2EStepLocalSmSessionTracked_tr_len_le T C K qep decT encT σH i .A m optR hout
                have hw := wrapSendWire_eq_of_len_le (ℓ := ℓ) inst (hInv.no_ack i inst hInst)
                  false (s_ad.2.1 i) hlen
                dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp,
                  env_get_zero, env_get_succ, instMetaToV, cliAdapterStateToV,
                  e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
                simp only [simulateQ_pure, StateT.run_pure, map_pure]
                exact congrArg (fun wire => (pure ((some wire, cliAdapterStateToV (ℓ := ℓ) s_ad), σH') : ProbComp _)) hw
          · simp only [mem_support_bind_iff]
            rintro out ⟨⟨⟨optCt, r2, r3⟩, σH'⟩, hout, hEq⟩
            cases optCt <;> {
              dsimp only [bhUnpackSmResp] at hEq
              simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hEq
              subst hEq
              exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
                hInv.no_ack rfl hInv.s_none_ge i _ hout
            }
      | B =>
          dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            e2eBhAdapterIface, e2eAdapterIface, partyToBool, boolToParty]
          simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind,
            run_hndlDrv_sm, run_hndlDrv_sm_target]
          refine ⟨?_, ?_⟩
          · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨optCt, r2, r3⟩, σH'⟩ hout => ?_
            cases optCt with
            | none =>
                dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr,
                  env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
                simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
                rfl
            | some ct =>
                have hlen := bhE2EStepLocalSmSessionTracked_tr_len_le T C K qep decT encT σH i .B m optR hout
                have hw := wrapSendWire_eq_of_len_le (ℓ := ℓ) inst (hInv.no_ack i inst hInst)
                  true (s_ad.2.1 i) hlen
                simp only [↓reduceIte] at hw
                dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp,
                  env_get_zero, env_get_succ, instMetaToV, cliAdapterStateToV,
                  e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
                simp only [simulateQ_pure, StateT.run_pure, map_pure]
                exact congrArg (fun wire => (pure ((some wire, cliAdapterStateToV (ℓ := ℓ) s_ad), σH') : ProbComp _)) hw
          · simp only [mem_support_bind_iff]
            rintro out ⟨⟨⟨optCt, r2, r3⟩, σH'⟩, hout, hEq⟩
            cases optCt <;> {
              dsimp only [bhUnpackSmResp] at hEq
              simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hEq
              subst hEq
              exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
                hInv.no_ack rfl hInv.s_none_ge i _ hout
            }

private theorem bhE2EHndl_step_ch {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (m0 m1 : Plain ℓ) (optR : Option (BitVec 512)) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩)
        ((cliAdapterChArm S ℓ decT encT).eval
          (.cons (partyToBool p, (m0, (m1, optR)))
            (.cons (.inl (partyToBool p, (m0, (m1, optR))))
              (.cons (i, smQenc (St := CryptoVerification.E2E.BinState) (.inl (.inl (.inl (.inr (p, m0, m1, optR))))))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inr (i, smQenc (St := CryptoVerification.E2E.BinState) (.inl (.inl (.inl (.inr (p, m0, m1, optR))))))) .nil)))))) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inl (.inr (p, m0, m1, optR))))⟩) s_ad) σH) := by
  dsimp only [cliAdapterChArm, cliQuery, bhShallowAdapterGameStep,
    Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
  cases hInst : s_ad.1 i with
  | none =>
      have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by
        simp [cliAdapterStateToV, hInst]
      rw [hInstV]
      exact leaf_hndl_ret_none T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl
  | some inst =>
      have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
        simp [cliAdapterStateToV, hInst]
      rw [hInstV]
      unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
      cases p with
      | A =>
          dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ,
            Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
            e2eBhAdapterIface, e2eAdapterIface, partyToBool, boolToParty]
          simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind,
            run_hndlDrv_sm, run_hndlDrv_sm_target]
          refine ⟨?_, ?_⟩
          · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨optCt, r2, r3⟩, σH'⟩ hout => ?_
            cases optCt with
            | none =>
                dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr,
                  env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
                simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
                rfl
            | some ct =>
                have hlen := bhE2EStepLocalSmSessionTracked_ch_len_le T C K qep decT encT σH i .A m0 m1 optR hout
                have hw := wrapSendWire_eq_of_len_le (ℓ := ℓ) inst (hInv.no_ack i inst hInst)
                  false (s_ad.2.1 i) hlen
                dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp,
                  env_get_zero, env_get_succ, instMetaToV, cliAdapterStateToV,
                  e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
                simp only [simulateQ_pure, StateT.run_pure, map_pure]
                exact congrArg (fun wire => (pure ((some wire, cliAdapterStateToV (ℓ := ℓ) s_ad), σH') : ProbComp _)) hw
          · simp only [mem_support_bind_iff]
            rintro out ⟨⟨⟨optCt, r2, r3⟩, σH'⟩, hout, hEq⟩
            cases optCt <;> {
              dsimp only [bhUnpackSmResp] at hEq
              simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hEq
              subst hEq
              exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
                hInv.no_ack rfl hInv.s_none_ge i _ hout
            }
      | B =>
          dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ,
            Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
            e2eBhAdapterIface, e2eAdapterIface, partyToBool, boolToParty]
          simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind,
            run_hndlDrv_sm, run_hndlDrv_sm_target]
          refine ⟨?_, ?_⟩
          · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨optCt, r2, r3⟩, σH'⟩ hout => ?_
            cases optCt with
            | none =>
                dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr,
                  env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
                simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
                rfl
            | some ct =>
                have hlen := bhE2EStepLocalSmSessionTracked_ch_len_le T C K qep decT encT σH i .B m0 m1 optR hout
                have hw := wrapSendWire_eq_of_len_le (ℓ := ℓ) inst (hInv.no_ack i inst hInst)
                  true (s_ad.2.1 i) hlen
                simp only [↓reduceIte] at hw
                dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp,
                  env_get_zero, env_get_succ, instMetaToV, cliAdapterStateToV,
                  e2eBhAdapterCodec, e2eAdapterCodec, smRdec]
                simp only [simulateQ_pure, StateT.run_pure, map_pure]
                exact congrArg (fun wire => (pure ((some wire, cliAdapterStateToV (ℓ := ℓ) s_ad), σH') : ProbComp _)) hw
          · simp only [mem_support_bind_iff]
            rintro out ⟨⟨⟨optCt, r2, r3⟩, σH'⟩, hout, hEq⟩
            cases optCt <;> {
              dsimp only [bhUnpackSmResp] at hEq
              simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hEq
              subst hEq
              exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
                hInv.no_ack rfl hInv.s_none_ge i _ hout
            }

set_option linter.unusedSimpArgs false in
private theorem bhE2EHndl_step_dl {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (c : Bytes) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩)
        ((cliAdapterDlArm S ℓ decT encT).eval
          (.cons (partyToBool p, c) (.cons (.inl (partyToBool p, c)) (.cons (.inr (.inl (partyToBool p, c)))
            (.cons (i, smQenc (St := CryptoVerification.E2E.BinState) (.inl (.inl (.inr (p, c)))))
              (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                (.cons (.inr (i, smQenc (St := CryptoVerification.E2E.BinState) (.inl (.inl (.inr (p, c)))))) .nil))))))) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inl (.inr (p, c)))⟩) s_ad) σH) := by
  cases p
  · simp (config := { failIfUnchanged := false }) only [cliAdapterDlArm, cliQuery,
      bhShallowAdapterGameStep, partyToBool, Comp.eval, Expr.eval, eval_adapterPureOp,
      env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      Bool.false_eq_true, ite_true, ite_false]
    rw [splitWhisperWire_eval_eq c]
    cases hSplit : bhShallowSplitWhisper c with
    | none =>
        simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
          env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
          eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
        cases hcEmp : c.isEmpty
        · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_true,
            ite_false, Comp.eval, Expr.eval, adapterNoneSmRespExpr,
            env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
          exact leaf_hndl_ret_none T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl
        · simp (config := { failIfUnchanged := false }) only [ite_true, ite_false, Comp.eval,
            Expr.eval, e2eBhAdapterIface, e2eAdapterIface,
            env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
          exact leaf_hndl_dl_keep T P ki C K qep b qStart usedOn usedStart decT encT hInv i .A c false c rfl
    | some body =>
        simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
          env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
          eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
        cases hbEmp : body.isEmpty
        · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_true,
            ite_false, Comp.eval, Expr.eval, eval_cliAliceUpdateStateExpr, e2eBhAdapterIface,
            e2eAdapterIface, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            Expr.v4, Expr.v5, Expr.v6, boolToParty, pure_bind]
          exact leaf_hndl_dl_alice_ack T P ki C K qep b qStart usedOn usedStart decT encT hInv i c body
        · simp (config := { failIfUnchanged := false }) only [ite_true, ite_false, Comp.eval,
            Expr.eval, adapterNoneSmRespExpr,
            env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
          exact leaf_hndl_ret_none T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl
  · simp (config := { failIfUnchanged := false }) only [cliAdapterDlArm, cliQuery,
      bhShallowAdapterGameStep, partyToBool, Comp.eval, Expr.eval, env_get_zero, env_get_succ,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, ite_true, ite_false]
    cases hInst : s_ad.1 i with
    | none =>
        have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by
          simp [cliAdapterStateToV, hInst]
        rw [hInstV]
        exact leaf_hndl_ret_none T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl
    | some inst =>
        have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
          simp [cliAdapterStateToV, hInst]
        rw [hInstV]
        simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval, eval_adapterPureOp,
          bhShallowParsePreKey, env_get_zero, env_get_succ,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
        rw [parsePreKeyWire_eval_eq]
        cases hm : bhDecodePreKeyMsgE c with
        | none =>
            simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval,
              eval_adapterPureOp, env_get_zero, env_get_succ,
              Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
            rw [splitWhisperWire_eval_eq c]
            cases hSplit : bhShallowSplitWhisper c with
            | none =>
                simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
                  eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface,
                  env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
                exact leaf_hndl_ij_discard T P ki C K qep b qStart usedOn usedStart decT encT hInv
                  rfl i true (E2EPureOp.eval ℓ .wrapWhisperWire c) (bhShallowWrapWhisper c)
                  (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B c)
            | some body =>
                simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
                  eval_adapterPureOp, bhShallowParsePreKey, env_get_zero, env_get_succ,
                  Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
                rw [parsePreKeyWire_eval_eq]
                cases hmBody : bhDecodePreKeyMsgE body with
                | none =>
                    simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval,
                      env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
                      eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
                    cases hbEmp : body.isEmpty
                    · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_true,
                        ite_false, Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface,
                        env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
                      exact leaf_hndl_dl_keep T P ki C K qep b qStart usedOn usedStart decT encT
                        hInv i .B c true body rfl
                    · simp (config := { failIfUnchanged := false }) only [ite_true, ite_false,
                        Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr,
                        e2eBhAdapterIface, e2eAdapterIface, env_get_zero, env_get_succ,
                        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
                      exact leaf_hndl_ij_discard T P ki C K qep b qStart usedOn usedStart decT encT
                        hInv rfl i true (E2EPureOp.eval ℓ .wrapWhisperWire body) (bhShallowWrapWhisper body)
                        (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B body)
                | some mBody =>
                    simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval,
                      adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface,
                      env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
                    exact leaf_hndl_ij_discard T P ki C K qep b qStart usedOn usedStart decT encT
                      hInv rfl i true c c rfl
        | some m =>
            simp (config := { failIfUnchanged := false }) only [Option.map, Comp.eval, Expr.eval,
              env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
              eval_isEmptyBytesExpr, bh_split_wrapWhisperWire]
            cases hmEmp : m.inner.isEmpty
            · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_true,
                ite_false, Comp.eval, Expr.eval, eval_cliBobUpdateStateExpr, e2eBhAdapterIface,
                e2eAdapterIface, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                Expr.v4, Expr.v5, Expr.v6, boolToParty, pure_bind]
              exact leaf_hndl_dl_bob_upd T P ki C K qep b qStart usedOn usedStart decT encT
                hInv i c hInst hm
            · simp (config := { failIfUnchanged := false }) only [ite_true, ite_false, Comp.eval,
                Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface,
                e2eAdapterIface, env_get_zero, env_get_succ,
                Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
              exact leaf_hndl_ij_discard T P ki C K qep b qStart usedOn usedStart decT encT
                hInv rfl i true (E2EPureOp.eval ℓ .wrapWhisperWire m.inner) (bhShallowWrapWhisper m.inner)
                (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B m.inner)

set_option linter.unusedSimpArgs false in
private theorem bhE2EHndl_step_ij {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) (c : Bytes) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inl (.inr (p, c))⟩)
        ((cliAdapterIjArm S ℓ decT encT).eval
          (.cons (partyToBool p, c) (.cons (.inl (partyToBool p, c))
            (.cons (.inr (.inl (partyToBool p, c))) (.cons (.inr (.inr (.inl (partyToBool p, c))))
              (.cons (i, smQenc (St := CryptoVerification.E2E.BinState) (.inl (.inr (p, c))))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inr (i, smQenc (St := CryptoVerification.E2E.BinState) (.inl (.inr (p, c))))) .nil)))))))) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inl (.inr (p, c))⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inl (.inr (p, c))⟩) s_ad) σH) := by
  cases p
  · dsimp only [cliAdapterIjArm, cliQuery, bhShallowAdapterGameStep, partyToBool]
    rw [comp_eval_ite_of_eq (v := false) (by dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v0])]
    simp only [Bool.false_eq_true, ite_false]
    rw [comp_eval_caseOpt_of_eq (v := bhShallowSplitWhisper c)
      (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0]; exact splitWhisperWire_eval_eq c)]
    cases hSplit : bhShallowSplitWhisper c with
    | none =>
        simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
          adapterNoneSmRespExpr, env_get_zero, env_get_succ, Expr.v0, Expr.v5]
        exact leaf_hndl_ret_none T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl
    | some body =>
        dsimp only
        rw [comp_eval_ite_of_eq (v := decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
          (by rw [eval_and_capOkBytesExpr_checkShort_none]; rfl)]
        cases hShort : (decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
        · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false,
            Comp.eval, Expr.eval, adapterNoneSmRespExpr, env_get_zero, env_get_succ, Expr.v6]
          exact leaf_hndl_ret_none T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl
        · simp only [ite_true]
          rw [comp_eval_caseOpt_of_eq
            (v := (bhDecodePreKeyMsgE body).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)))
            (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0]; exact parsePreKeyWire_eval_eq ℓ body)]
          dsimp (config := { failIfUnchanged := false }) only [bhShallowParsePreKey]
          cases hmBody : bhDecodePreKeyMsgE body with
          | none =>
              dsimp (config := { failIfUnchanged := false }) only [Option.map]
              rw [bh_split_wrapWhisperWire]
              rw [comp_eval_ite_of_eq (v := body.isEmpty)
                (by simp only [eval_isEmptyBytesExpr, Expr.eval, env_get_zero, env_get_succ, Expr.v0])]
              cases hbEmp : body.isEmpty
              · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false,
                  Comp.eval, Expr.eval, eval_cliAliceUpdateStateExpr, e2eBhAdapterIface,
                  e2eAdapterIface, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v5, boolToParty, pure_bind]
                exact leaf_hndl_ij_alice_ack T P ki C K qep b qStart usedOn usedStart decT encT
                  hInv i c body body rfl
              · simp (config := { failIfUnchanged := false }) only [ite_true, Comp.eval,
                  Expr.eval, eval_adapterPureOp, e2eBhAdapterIface, e2eAdapterIface,
                  env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v5]
                exact leaf_hndl_ij_keep T P ki C K qep b qStart usedOn usedStart decT encT hInv i .A c false
                  (E2EPureOp.eval ℓ .wrapWhisperWire c) (bhShallowWrapWhisper c) rfl
                  (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .A c)
          | some mBody =>
              dsimp (config := { failIfUnchanged := false }) only [Option.map]
              simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
                eval_adapterPureOp, eval_cliAliceUpdateStateExpr, e2eBhAdapterIface, e2eAdapterIface,
                env_get_zero, env_get_succ, Expr.v0, Expr.v2, Expr.v6, boolToParty, pure_bind]
              exact leaf_hndl_ij_alice_ack T P ki C K qep b qStart usedOn usedStart decT encT hInv i c
                (E2EPureOp.eval ℓ .wrapWhisperWire body) (bhShallowWrapWhisper body)
                (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .A body)
  · dsimp only [cliAdapterIjArm, cliQuery, bhShallowAdapterGameStep, partyToBool]
    rw [comp_eval_ite_of_eq (v := true) (by dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v0])]
    simp only [ite_true]
    rw [comp_eval_caseOpt_of_eq (v := bhShallowSplitWhisper c)
      (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0]; exact splitWhisperWire_eval_eq c)]
    cases hSplit : bhShallowSplitWhisper c with
    | none =>
        rw [comp_eval_caseOpt_of_eq
          (v := (bhDecodePreKeyMsgE c).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)))
          (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0]; exact parsePreKeyWire_eval_eq ℓ c)]
        dsimp (config := { failIfUnchanged := false }) only [bhShallowParsePreKey]
        cases hm : bhDecodePreKeyMsgE c with
        | none =>
            dsimp (config := { failIfUnchanged := false }) only [Option.map]
            simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
              eval_adapterPureOp, adapterNoneSmRespExpr, e2eBhAdapterIface, e2eAdapterIface,
              env_get_zero, env_get_succ, Expr.v0, Expr.v4, Expr.v6]
            exact leaf_hndl_ij_discard T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl i true
              (E2EPureOp.eval ℓ .wrapWhisperWire c) (bhShallowWrapWhisper c)
              (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B c)
        | some m =>
            dsimp (config := { failIfUnchanged := false }) only [Option.map]
            rw [comp_eval_ite_of_eq
              (v := decide (c.length ≤ stdinCapBytes) && shortCiphertext c &&
                decide (m.inner.length + 2048 < 2 ^ 32))
              (by rw [eval_and_capOkBytesExpr_checkShort_some]; rfl)]
            cases hCapShort : (decide (c.length ≤ stdinCapBytes) && shortCiphertext c &&
                decide (m.inner.length + 2048 < 2 ^ 32))
            · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false,
                Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr,
                e2eBhAdapterIface, e2eAdapterIface, env_get_zero, env_get_succ, Expr.v1, Expr.v5]
              exact leaf_hndl_ij_discard T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl i true
                (E2EPureOp.eval ℓ .wrapWhisperWire c) (bhShallowWrapWhisper c)
                (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B c)
            · simp only [ite_true]
              cases hInst : s_ad.1 i with
              | none =>
                  have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by
                    simp [cliAdapterStateToV, hInst]
                  rw [comp_eval_caseOpt_of_eq (v := none)
                    (by dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v5, Expr.v6]; exact hInstV)]
                  simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
                    e2eBhAdapterIface, e2eAdapterIface, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v5]
                  exact leaf_hndl_ij_keep T P ki C K qep b qStart usedOn usedStart decT encT
                    hInv i .B c true c c rfl rfl
              | some inst =>
                  have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
                    simp [cliAdapterStateToV, hInst]
                  rw [comp_eval_caseOpt_of_eq (v := some (instMetaToV (ℓ := ℓ) inst))
                    (by dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v5, Expr.v6]; exact hInstV)]
                  dsimp only
                  rw [bh_split_wrapWhisperWire]
                  rw [comp_eval_ite_of_eq (v := m.inner.isEmpty)
                    (by simp only [eval_isEmptyBytesExpr, Expr.eval, env_get_zero, env_get_succ, Expr.v1])]
                  cases hmEmp : m.inner.isEmpty
                  · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false,
                      Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface,
                      env_get_zero, env_get_succ, Expr.v0, Expr.v2, Expr.v6]
                    exact leaf_hndl_ij_keep T P ki C K qep b qStart usedOn usedStart decT encT
                      hInv i .B c true c c rfl rfl
                  · simp only [ite_true]
                    rw [comp_eval_ite_of_eq (v := (bhShallowUpdateInstMeta inst false false c).1)
                      (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ,
                            Expr.v0, Expr.v2, instMetaToV]
                          rw [← partneredInnerBytes_isSome_eq_updateInstMeta_fst (ℓ := ℓ) inst c m hm]
                          cases E2EPureOp.eval ℓ .partneredInnerBytes
                            (inst.bobAccepted, (bhInitRegId inst.sid, (hdrV (ℓ := ℓ) inst.hdr, c))) <;> rfl)]
                    cases hEqHdr : (bhShallowUpdateInstMeta inst false false c).1
                    · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false,
                        Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface,
                        env_get_zero, env_get_succ, Expr.v0, Expr.v2, Expr.v6]
                      exact leaf_hndl_ij_keep T P ki C K qep b qStart usedOn usedStart decT encT
                        hInv i .B c true c c rfl rfl
                    · simp (config := { failIfUnchanged := false }) only [ite_true, Comp.eval,
                        Expr.eval, eval_adapterPureOp, e2eBhAdapterIface, e2eAdapterIface,
                        env_get_zero, env_get_succ, Expr.v0, Expr.v2, Expr.v6]
                      exact leaf_hndl_ij_keep T P ki C K qep b qStart usedOn usedStart decT encT hInv i .B c true
                        (E2EPureOp.eval ℓ .wrapWhisperWire c) (bhShallowWrapWhisper c) rfl
                        (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B c)
    | some body =>
        dsimp only
        rw [comp_eval_ite_of_eq (v := decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
          (by rw [eval_and_capOkBytesExpr_checkShort_none]; rfl)]
        cases hShort : (decide (c.length ≤ stdinCapBytes) && shortCiphertext c)
        · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false,
            Comp.eval, Expr.eval, eval_adapterPureOp, adapterNoneSmRespExpr,
            e2eBhAdapterIface, e2eAdapterIface, env_get_zero, env_get_succ, Expr.v1, Expr.v5]
          exact leaf_hndl_ij_discard T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl i true
            (E2EPureOp.eval ℓ .wrapWhisperWire c) (bhShallowWrapWhisper c)
            (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B c)
        · simp only [ite_true]
          rw [comp_eval_caseOpt_of_eq
            (v := (bhDecodePreKeyMsgE body).map fun m => (m.regId, (hdrV (ℓ := ℓ) (bhHdrOfPreKeyMsg m), m.inner)))
            (by dsimp only [Expr.eval, eval_adapterPureOp, env_get_zero, env_get_succ, Expr.v0]; exact parsePreKeyWire_eval_eq ℓ body)]
          dsimp (config := { failIfUnchanged := false }) only [bhShallowParsePreKey]
          cases hmBody : bhDecodePreKeyMsgE body with
          | none =>
              dsimp (config := { failIfUnchanged := false }) only [Option.map]
              rw [bh_split_wrapWhisperWire]
              rw [comp_eval_ite_of_eq (v := body.isEmpty)
                (by simp only [eval_isEmptyBytesExpr, Expr.eval, env_get_zero, env_get_succ, Expr.v0])]
              cases hbEmp : body.isEmpty
              · simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ite_false,
                  Comp.eval, Expr.eval, e2eBhAdapterIface, e2eAdapterIface,
                  env_get_zero, env_get_succ, Expr.v0, Expr.v5]
                exact leaf_hndl_ij_keep T P ki C K qep b qStart usedOn usedStart decT encT
                  hInv i .B c true body body rfl rfl
              · simp (config := { failIfUnchanged := false }) only [ite_true, Comp.eval,
                  Expr.eval, eval_adapterPureOp, e2eBhAdapterIface, e2eAdapterIface,
                  env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v5]
                exact leaf_hndl_ij_keep T P ki C K qep b qStart usedOn usedStart decT encT hInv i .B c true
                  (E2EPureOp.eval ℓ .wrapWhisperWire c) (bhShallowWrapWhisper c) rfl
                  (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B c)
          | some mBody =>
              dsimp (config := { failIfUnchanged := false }) only [Option.map]
              simp (config := { failIfUnchanged := false }) only [Comp.eval, Expr.eval,
                eval_adapterPureOp, e2eBhAdapterIface, e2eAdapterIface,
                env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v6]
              exact leaf_hndl_ij_keep T P ki C K qep b qStart usedOn usedStart decT encT hInv i .B c true
                (E2EPureOp.eval ℓ .wrapWhisperWire body) (bhShallowWrapWhisper body) rfl
                (bhE2EStepLocalSmSessionTracked_ij_wrapWhisperWire_eq T C K qep decT encT hInv.no_whisp i .B body)

private def bhIsNonRoQuery {S : Setup} {ℓ : ℕ}
    (q : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  match q with
  | .inr (.inl (.inl kq)) => !(kq matches .roQuery _)
  | _ => false

private def bhIsCtlQuery {S : Setup} {ℓ : ℕ}
    (q : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  match q with
  | .inr (.inl (.inr _)) => true
  | _ => false

private def bhIsCrQuery {S : Setup} {ℓ : ℕ}
    (q : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain) : Bool :=
  match q with
  | .inr (.inr ⟨_, .inr _⟩) => true
  | _ => false

private theorem run_hndlDrv_ki {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (kq : KeyIndQuery S) :
    (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
      (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inl kq)))))).run σH =
    (if !bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq then
      pure (.noneResp, σH)
    else if CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq then
      pure (.noneResp, σH)
    else
      (fun p => (p.1, (bhE2EMirror { σH.1 with st := p.2 } kq p.1, σH.2))) <$>
        ((ki kq).run σH.1.st)) := by
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    bhE2EHndlDrvImplWithSessionTracked, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases h1 : (!bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : CryptoVerification.E2E.bhKiRefusedByInstMeta σH.1.instMeta kq = true
    · simp only [h2, ↓reduceIte, StateT.run_pure]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, map_eq_bind_pure_comp,
        Function.comp_def, bind_assoc, pure_bind]

private theorem bhE2EHndl_step_cr {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (b : QueryBudget) (qStart usedOn usedStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {s_ad : CliAdapterState S} {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HndlTrackInv C K b qStart usedOn usedStart s_ad σH)
    (i : ℕ) (p : Party) :
    HndlStepCoupled C K b qStart usedOn usedStart
      (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, .inr p⟩)
        ((adapterCrArm S ℓ BHDRCtlQuery.startDR
            (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart (S := S)) decT encT
            (drvMirrorTy S ℓ)).eval
          (.cons (partyToBool p) (.cons (.inr (partyToBool p)) (.cons (.inr (.inr (partyToBool p)))
            (.cons (.inr (.inr (.inr (partyToBool p))))
              (.cons (i, smQenc (St := CryptoVerification.E2E.BinState) (.inr p))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inr (i, smQenc (St := CryptoVerification.E2E.BinState) (.inr p))) .nil)))))))) σH)
      (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, .inr p⟩)
        (bhShallowAdapterGameStep (.inr ⟨i, .inr p⟩) s_ad) σH) := by
  dsimp only [adapterCrArm, bhShallowAdapterGameStep,
    Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5]
  cases hInst : s_ad.1 i with
  | none =>
      have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = none := by
        simp [cliAdapterStateToV, hInst]
      rw [hInstV]
      exact leaf_hndl_ret_none T P ki C K qep b qStart usedOn usedStart decT encT hInv rfl
  | some inst =>
      have hInstV : (cliAdapterStateToV (ℓ := ℓ) s_ad).1 i = some (instMetaToV (ℓ := ℓ) inst) := by
        simp [cliAdapterStateToV, hInst]
      rw [hInstV]
      unfold HndlStepCoupled EvalArmHndlHon EvalArmHndlRef
      dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2,
        Expr.v5, e2eBhAdapterIface, e2eAdapterIface]
      have hbp : SpecLemmas.Reductions.E2E.CompositionCostedTables.boolToParty (partyToBool p) = p := by
        cases p <;> rfl
      rw [hbp]
      simp only [bind_assoc, bind_map_left, simulateQ_bind, StateT.run_bind,
        run_hndlDrv_sm, run_hndlDrv_sm_target]
      refine ⟨?_, ?_⟩
      · refine probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨r1, r2, optG⟩, σH'⟩ hout => ?_
        cases optG with
        | none =>
            dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, adapterNoneSmRespExpr,
              env_get_zero, env_get_succ, e2eBhAdapterCodec, e2eAdapterCodec, smRdec, Option.map]
            simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
        | some g =>
            have hg := bhE2EStepLocalSmSessionTracked_cr_partyReachInv T C K qep decT encT
              hInv.reach i p hout
            have hEnc := encodeSessionRecord_instMetaToV_eq_loc (ℓ := ℓ) inst g hg
            dsimp only [bhUnpackSmResp, Comp.eval, Expr.eval, eval_adapterPureOp, E2EPureOp.eval,
              env_get_zero, env_get_succ, Expr.v0, Expr.v2, e2eBhAdapterCodec, e2eAdapterCodec,
              smRdec, Option.map]
            simp only [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
            rw [hEnc]
            rfl
      · simp only [mem_support_bind_iff]
        rintro out ⟨⟨⟨r1, r2, optG⟩, σH'⟩, hout, hEq⟩
        cases optG <;> {
          dsimp only [bhUnpackSmResp] at hEq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hEq
          subst hEq
          exact hndlTrackInv_of_sm_step T C K qep b qStart usedOn usedStart decT encT hInv
            hInv.no_ack rfl hInv.s_none_ge i _ hout
        }

/-- Core inductive coupling of `cliAdapterHop1Prog` and `L_bh` under
`bhE2EHndlDrvImplWithSessionTracked` (with `.revealDhSecrets` and real `SM.corr` enabled). -/
private theorem simulateQ_hndl_hop1_eq_L_bh {τ : Type} {S : Setup} {ℓ : ℕ} {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (P : Primitives)
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool) :
    ∀ {usedOn mOn usedStart mStart : ℕ} {s_ad : CliAdapterState S}
      {σH : BHE2EDrvState S ℓ × List τ},
      HndlTrackInv C K b qStart usedOn usedStart s_ad σH →
      usedOn + mOn ≤ M_on b →
      oa.IsQueryBoundP (fun q => bhIsNonRoQuery q = true) mOn →
      usedStart + mStart ≤ qStart →
      oa.IsQueryBoundP (fun q => bhIsCtlQuery q = true) mStart →
      (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
          ((simulateQ (_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
              (I := e2eBhAdapterIface S ℓ)
              (cliAdapterHop1Handle S ℓ b qStart decT encT)) oa).run
            (cliAdapterStateToV (ℓ := ℓ) s_ad))).run σH =
        (fun p => ((p.1.1, cliAdapterStateToV (ℓ := ℓ) p.1.2), p.2)) <$>
          (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
            ((simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512)) oa).run s_ad)).run σH := by
  let isNonRo : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain → Prop :=
    fun q => bhIsNonRoQuery q = true
  let isCtl : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain → Prop :=
    fun q => bhIsCtlQuery q = true
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro _ _ _ _ s_ad σH _ _ _ _ _
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
      intro usedOn mOn usedStart mStart s_ad σH hInv hOnLe hqOn hSLe hqCtl
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
      rcases q with u | ((kq | cq) | ⟨i, sq⟩)
      · -- `.inl u` (uniform coin)
        have hOn' : ∀ x, (mx x).IsQueryBoundP isNonRo mOn :=
          isQueryBoundP_step_of_false hqOn (by simp [isNonRo, bhIsNonRoQuery])
        have hCtl' : ∀ x, (mx x).IsQueryBoundP isCtl mStart :=
          isQueryBoundP_step_of_false hqCtl (by simp [isCtl, bhIsCtlQuery])
        simp only [_root_.ReductionDsl.handlerImpl, bhShallowAdapterImpl, StateT.run_lift,
          StateT.run_mk, e2eBhAdapterIface, e2eAdapterIface, CryptoVerification.E2E.bhFwdU,
          map_bind]
        exact congrArg (query (spec := unifSpec) u >>= ·) (funext fun x =>
          ih x hInv hOnLe (hOn' x) hSLe (hCtl' x))
      · -- `.inr (.inl (.inl kq))` (`KeyIndQuery`, including `.revealDhSecrets`!)
        have hCtl' : ∀ r, (mx r).IsQueryBoundP isCtl mStart :=
          isQueryBoundP_step_of_false hqCtl (by simp [isCtl, bhIsCtlQuery])
        have hKiRun := run_hndlDrv_ki T P ki C K qep decT encT σH kq
        by_cases hRo : ∃ sec, kq = .roQuery sec
        · rcases hRo with ⟨sec, rfl⟩
          have hOn' : ∀ r, (mx r).IsQueryBoundP isNonRo mOn :=
            isQueryBoundP_step_of_false hqOn (by simp [isNonRo, bhIsNonRoQuery])
          have hIsRo : (isRoQueryExpr (O := e2eAdapterOps ℓ decT encT)
              (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
                (e2eBhAdapterCodec S ℓ).Q]) (.var .zero)).eval
              (.cons (keyIndQenc (.roQuery sec)) (.cons (.inl (keyIndQenc (.roQuery sec)))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inl (.inl (keyIndQenc (.roQuery sec)))) .nil)))) = true := rfl
          dsimp only [_root_.ReductionDsl.handlerImpl, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
            cliQuery, bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget,
            e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface, e2eAdapterIface,
            Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v3]
          rw [Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc]
          simp only [StateT.run_mk, hIsRo, ↓reduceIte, bind_assoc, pure_bind, bind_map_left,
            simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            Computational.Proofs.E2E.Dsl.TablesHonest.keyIndRdec_keyIndRenc, hKiRun]
          have hRoMir : ∀ kr, bhShallowStepMirrorGuard (.inl (s_ad.2.2, .roQuery sec, kr)) = (s_ad.2.2, none) :=
            fun _ => rfl
          refine probComp_bind_eq_map_bind _ _ _ _ fun p hm => ?_
          rcases p with ⟨kr, σH'⟩
          have hSub : HndlTrackInv C K b qStart usedOn usedStart s_ad σH' := by
            split_ifs at hm
            · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact hInv
            · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact hInv
            · simp only [support_map, Set.mem_image] at hm
              obtain ⟨⟨kr2, st2⟩, hki, hEq⟩ := hm; cases hEq
              exact ⟨hInv.no_ack, hInv.drv_eq,
                mirrorKiInv_bhBaseMirror hKi hInv.mirror_ki (.roQuery sec) kr2 hki,
                hInv.no_whisp, hInv.reach, hInv.lens_le, hInv.insts_le, hInv.s_none_ge⟩
          dsimp only [hRoMir]
          exact ih kr hSub hOnLe (hOn' kr) hSLe (hCtl' kr)
        · have hOn1 : isNonRo (.inr (.inl (.inl kq))) := by
            cases kq with
            | roQuery sec => exact absurd ⟨sec, rfl⟩ hRo
            | _ => rfl
          have hqOn' := hqOn
          rw [OracleComp.isQueryBoundP_query_bind_iff] at hqOn'
          have hm1 : 1 ≤ mOn := hqOn'.1.resolve_left (not_not.mpr hOn1)
          have hOn' : ∀ r, (mx r).IsQueryBoundP isNonRo (mOn - 1) :=
            isQueryBoundP_step_of_true hqOn hOn1
          have hRoF : (isRoQueryExpr (O := e2eAdapterOps ℓ decT encT)
              (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
                (e2eBhAdapterCodec S ℓ).Q]) (.var .zero)).eval
              (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
                (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                  (.cons (.inl (.inl (keyIndQenc kq))) .nil)))) = false := by
            cases kq with
            | roQuery sec => exact absurd ⟨sec, rfl⟩ hRo
            | _ => rfl
          dsimp only [_root_.ReductionDsl.handlerImpl, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
            cliQuery, bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget,
            e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface, e2eAdapterIface,
            Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v3]
          rw [Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc]
          simp only [StateT.run_mk, hRoF, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
            bind_map_left, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            Computational.Proofs.E2E.Dsl.TablesHonest.keyIndRdec_keyIndRenc, hKiRun]
          refine probComp_bind_eq_map_bind _ _ _ _ fun p hm => ?_
          rcases p with ⟨kr, σH'⟩
          have hBaseStep : ∀ (d : ModelDriverBase S) kq kr,
              (bhBaseMirror d kq kr).prins.length ≤ d.prins.length + 1 ∧
              (bhBaseMirror d kq kr).bundles.length ≤ d.bundles.length + 1 ∧
              (bhBaseMirror d kq kr).opks.length ≤ d.opks.length + 1 ∧
              (bhBaseMirror d kq kr).sends.length ≤ d.sends.length + 1 := by
            intro d kq0 kr0; cases kq0 <;> cases kr0 <;> simp [bhBaseMirror]
          have hSub : HndlTrackInv C K b qStart (usedOn + 1) usedStart
              (s_ad.1, (s_ad.2.1, bhBaseMirror s_ad.2.2 kq kr)) σH' := by
            have hNoneSame : bhBaseMirror s_ad.2.2 kq .noneResp = s_ad.2.2 := by
              cases kq <;> rfl
            split_ifs at hm
            · simp at hm; obtain ⟨rfl, rfl⟩ := hm
              rw [hNoneSame]
              exact ⟨hInv.no_ack, hInv.drv_eq, hInv.mirror_ki, hInv.no_whisp, hInv.reach,
                ⟨by have := hInv.lens_le.1; omega, by have := hInv.lens_le.2.1; omega,
                 by have := hInv.lens_le.2.2.1; omega, by have := hInv.lens_le.2.2.2; omega⟩,
                hInv.insts_le, hInv.s_none_ge⟩
            · simp at hm; obtain ⟨rfl, rfl⟩ := hm
              rw [hNoneSame]
              exact ⟨hInv.no_ack, hInv.drv_eq, hInv.mirror_ki, hInv.no_whisp, hInv.reach,
                ⟨by have := hInv.lens_le.1; omega, by have := hInv.lens_le.2.1; omega,
                 by have := hInv.lens_le.2.2.1; omega, by have := hInv.lens_le.2.2.2; omega⟩,
                hInv.insts_le, hInv.s_none_ge⟩
            · simp only [support_map, Set.mem_image] at hm
              obtain ⟨⟨kr2, st2⟩, hki, hEq⟩ := hm; cases hEq
              have hB := hBaseStep σH.1.toModelDriverBase kq kr2
              have hMirEq : (bhE2EMirror { σH.1 with st := st2 } kq kr2).toModelDriverBase =
                  bhBaseMirror σH.1.toModelDriverBase kq kr2 := by
                cases kq <;> cases kr2 <;> rfl
              have hInstEq : (bhE2EMirror { σH.1 with st := st2 } kq kr2).insts = σH.1.insts := by
                cases kq <;> cases kr2 <;> rfl
              have hStEq' : (bhE2EMirror { σH.1 with st := st2 } kq kr2).st = st2 := by
                cases kq <;> cases kr2 <;> rfl
              refine ⟨hInv.no_ack, by rw [hMirEq, hInv.drv_eq],
                by rw [hStEq']; exact mirrorKiInv_bhBaseMirror hKi hInv.mirror_ki kq kr2 hki,
                fun d hd => hInv.no_whisp d (hInstEq ▸ hd),
                fun d hd => hInv.reach d (hInstEq ▸ hd),
                ⟨by rw [hMirEq]; have := hInv.lens_le.1; omega,
                 by rw [hMirEq]; have := hInv.lens_le.2.1; omega,
                 by rw [hMirEq]; have := hInv.lens_le.2.2.1; omega,
                 by rw [hMirEq]; have := hInv.lens_le.2.2.2; omega⟩,
                by rw [hInstEq]; exact hInv.insts_le,
                fun j hj => hInv.s_none_ge j (hInstEq ▸ hj)⟩
          obtain ⟨hL1, hL2, hL3, hL4⟩ := mirrorKiInv_lengths hSub.mirror_ki
          dsimp only at hL1 hL2 hL3 hL4
          have hM1 : (bhBaseMirror σH.1.toModelDriverBase kq kr).prins.length ≤ M_id_on S b := by
            unfold M_id_on
            have h1 := hSub.lens_le.1
            have h2 := hSub.drv_eq
            dsimp only at h2
            rw [← hInv.drv_eq]; rw [← h2] at h1; omega
          have hM2 : (bhBaseMirror σH.1.toModelDriverBase kq kr).bundles.length ≤ M_spk_on S b := by
            unfold M_spk_on
            have h1 := hSub.lens_le.2.1
            have h2 := hSub.drv_eq
            dsimp only at h2
            rw [← hInv.drv_eq]; rw [← h2] at h1; omega
          have hM3 : (bhBaseMirror σH.1.toModelDriverBase kq kr).opks.length ≤ M_opk_on S b := by
            unfold M_opk_on
            have h1 := hSub.lens_le.2.2.1
            have h2 := hSub.drv_eq
            dsimp only at h2
            rw [← hInv.drv_eq]; rw [← h2] at h1; omega
          have hM4 : (bhBaseMirror σH.1.toModelDriverBase kq kr).sends.length ≤ M_send_on S b := by
            unfold M_send_on
            have h1 := hSub.lens_le.2.2.2
            have h2 := hSub.drv_eq
            dsimp only at h2
            rw [← hInv.drv_eq]; rw [← h2] at h1; omega
          have hStepM :
              (stepBaseMirrorHop1Expr S b (decT := decT) (encT := encT)
                (Γ := [keyIndRT, keyIndQT S, .sum (keyIndQT S) (sidT S),
                  cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
                (.snd (.snd .v3)) .v1 .v0).eval
                (.cons (keyIndRenc kr) (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
                  (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                    (.cons (.inl (.inl (keyIndQenc kq))) .nil))))) =
              drvMirrorToV (ℓ := ℓ) (bhBaseMirror σH.1.toModelDriverBase kq kr) := by
            rw [eval_stepBaseMirrorHop1Expr_eq b _ _ _ σH.1.toModelDriverBase _
              (by dsimp [Expr.eval, env_get_zero, env_get_succ, Expr.v3, cliAdapterStateToV]; exact congrArg _ hInv.drv_eq)
              (by dsimp [Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1]
                  rw [Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc,
                    Computational.Proofs.E2E.Dsl.TablesHonest.keyIndRdec_keyIndRenc]; exact hM1)
              (by dsimp [Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1]
                  rw [Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc,
                    Computational.Proofs.E2E.Dsl.TablesHonest.keyIndRdec_keyIndRenc]; exact hM2)
              (by dsimp [Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1]
                  rw [Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc,
                    Computational.Proofs.E2E.Dsl.TablesHonest.keyIndRdec_keyIndRenc]; exact hM3)
              (by dsimp [Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1]
                  rw [Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc,
                    Computational.Proofs.E2E.Dsl.TablesHonest.keyIndRdec_keyIndRenc]; exact hM4)]
            dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1]
            rw [Computational.Proofs.E2E.Dsl.TablesHonest.keyIndQdec_keyIndQenc,
              Computational.Proofs.E2E.Dsl.TablesHonest.keyIndRdec_keyIndRenc]
          have hStEq :
              ((cliAdapterStateToV (ℓ := ℓ) s_ad).1,
                ((cliAdapterStateToV (ℓ := ℓ) s_ad).2.1,
                  drvMirrorToV (ℓ := ℓ) (bhBaseMirror σH.1.toModelDriverBase kq kr))) =
              cliAdapterStateToV (ℓ := ℓ)
                (s_ad.1, (s_ad.2.1, (bhShallowStepMirrorGuard (.inl (s_ad.2.2, kq, kr))).1)) := by
            simp [cliAdapterStateToV, bhShallowStepMirrorGuard, hInv.drv_eq]
          dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v3] at hStepM ⊢
          rw [hStepM, hStEq]
          exact ih kr (usedOn := usedOn + 1) (mOn := mOn - 1) hSub (by omega) (hOn' kr)
            hSLe (hCtl' kr)
      · -- `.inr (.inl (.inr cq))` (`startDR sid`)
        cases cq with
        | startDR sid =>
          have hOn' : ∀ r, (mx r).IsQueryBoundP isNonRo mOn :=
            isQueryBoundP_step_of_false hqOn (by simp [isNonRo, bhIsNonRoQuery])
          have hqCtl' := hqCtl
          rw [OracleComp.isQueryBoundP_query_bind_iff] at hqCtl'
          have hmS : 1 ≤ mStart := hqCtl'.1.resolve_left (not_not.mpr rfl)
          have hCtl' : ∀ r, (mx r).IsQueryBoundP isCtl (mStart - 1) :=
            isQueryBoundP_step_of_true hqCtl rfl
          obtain ⟨hL1, hL2, hL3, hL4⟩ := mirrorKiInv_lengths hInv.mirror_ki
          have hM1 : σH.1.toModelDriverBase.prins.length ≤ M_id_on S b := by
            unfold M_id_on; have := hInv.lens_le.1; rw [← hInv.drv_eq] at *; omega
          have hM2 : σH.1.toModelDriverBase.bundles.length ≤ M_spk_on S b := by
            unfold M_spk_on; have := hInv.lens_le.2.1; rw [← hInv.drv_eq] at *; omega
          have hM3 : σH.1.toModelDriverBase.opks.length ≤ M_opk_on S b := by
            unfold M_opk_on; have := hInv.lens_le.2.2.1; rw [← hInv.drv_eq] at *; omega
          have hM4 : σH.1.toModelDriverBase.sends.length ≤ M_send_on S b := by
            unfold M_send_on; have := hInv.lens_le.2.2.2; rw [← hInv.drv_eq] at *; omega
          have hCtlRun :
              (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
                (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inr (.startDR sid))))))).run σH =
              bhE2ELocalStartSessionTracked T.init ki C K (some σH.1.b) σH sid := by
            simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
              bhE2EHndlDrvImplWithSessionTracked, StateT.run_bind, StateT.run_get,
              StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
          dsimp only [_root_.ReductionDsl.handlerImpl, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
            cliQuery, bhShallowAdapterImpl, bhShallowAdapterGameStep, bhShallowQueryTarget,
            e2eBhAdapterCodec, e2eAdapterCodec, e2eBhAdapterIface, e2eAdapterIface,
            Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart,
            Comp.eval, Expr.eval, env_get_zero, env_get_succ,
            Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
          rw [Computational.Proofs.E2E.Dsl.TablesHonest.sidOfV_sidV]
          simp only [StateT.run_mk, bind_assoc, pure_bind, bind_map_left, simulateQ_bind,
            simulateQ_pure, StateT.run_bind, StateT.run_pure, hCtlRun]
          refine probComp_bind_eq_map_bind _ _ _ _ fun p hout => ?_
          rcases p with ⟨optIdx, σH'⟩
          obtain ⟨hBase', hNW', hReach', hNoneLen, hSomeLen, hStMono⟩ :=
            bhE2ELocalStartSessionTracked_props T.init hKi C K (some σH.1.b) hInv.no_whisp hInv.reach sid hout
          dsimp only at hBase' hNW' hReach' hNoneLen hSomeLen hStMono
          cases optIdx with
          | none =>
              dsimp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v3]
              simp only [pure_bind, simulateQ_pure, StateT.run_pure]
              have hSub : HndlTrackInv C K b qStart usedOn (usedStart + 1) s_ad σH' :=
                ⟨hInv.no_ack, by rw [hBase']; exact hInv.drv_eq,
                 mirrorKiInv_mono hInv.mirror_ki hStMono, hNW', hReach',
                 by rw [hBase']; exact hInv.lens_le,
                 by rw [hNoneLen rfl]; have := hInv.insts_le; omega,
                 fun j hj => hInv.s_none_ge j (by rw [hNoneLen rfl] at hj; exact hj)⟩
              exact ih none (usedStart := usedStart + 1) (mStart := mStart - 1)
                hSub hOnLe (hOn' none) (by omega) (hCtl' none)
          | some idx =>
              have hGrd :
                  (guardPromoteHop1Expr S b (decT := decT) (encT := encT)
                    (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S),
                      cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
                    (.snd (.snd .v4)) .v2).eval
                    (.cons idx (.cons (some idx) (.cons (sidV sid) (.cons (.inr (sidV sid))
                      (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                        (.cons (.inl (.inr (sidV sid))) .nil)))))) =
                  ((bhShallowStepMirrorGuard (.inr (s_ad.2.2, sid))).2).map (instMetaToV (ℓ := ℓ)) := by
                rw [eval_guardPromoteHop1Expr_eq b _ _ σH.1.toModelDriverBase _
                  (by dsimp [Expr.eval, env_get_zero, env_get_succ, Expr.v4, cliAdapterStateToV]; exact congrArg _ hInv.drv_eq)
                  hM1 hM2 hM3 hM4]
                dsimp only [Expr.eval, env_get_zero, env_get_succ, Expr.v2]
                rw [Computational.Proofs.E2E.Dsl.TablesHonest.sidOfV_sidV, hInv.drv_eq]
              dsimp only [Comp.eval, Expr.v4, Expr.v2] at hGrd ⊢
              rw [hGrd]
              obtain ⟨hIdxEq, hLenEq⟩ := hSomeLen idx rfl
              cases hOpt : (bhShallowStepMirrorGuard (.inr (s_ad.2.2, sid))).2 with
              | none =>
                  dsimp only [Option.map, Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v4]
                  simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                  have hSub : HndlTrackInv C K b qStart usedOn (usedStart + 1) s_ad σH' :=
                    ⟨hInv.no_ack, by rw [hBase']; exact hInv.drv_eq,
                     mirrorKiInv_mono hInv.mirror_ki hStMono, hNW', hReach',
                     by rw [hBase']; exact hInv.lens_le,
                     by rw [hLenEq]; have := hInv.insts_le; omega,
                     fun j hj => hInv.s_none_ge j (by omega)⟩
                  exact ih (some idx) (usedStart := usedStart + 1) (mStart := mStart - 1)
                    hSub hOnLe (hOn' (some idx)) (by omega) (hCtl' (some idx))
              | some inst =>
                  have hStateEq :
                      (Expr.pair (O := e2eAdapterOps ℓ decT encT)
                          (Γ := [adapterInstMetaT, .nat, .opt .nat, sidT S,
                            .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
                          (.tset (.fst .v5) .v1 (.some .v0)) (.snd .v5)).eval
                        (.cons (instMetaToV (ℓ := ℓ) inst) (.cons idx (.cons (some idx) (.cons (sidV sid)
                          (.cons (.inr (sidV sid)) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                            (.cons (.inl (.inr (sidV sid))) .nil))))))) =
                      cliAdapterStateToV (ℓ := ℓ)
                        ((fun j => if j = idx then some inst else s_ad.1 j), s_ad.2) := by
                    simp only [Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v5,
                      cliAdapterStateToV]
                    congr 1; funext j; split_ifs <;> rfl
                  dsimp only [Option.map, Comp.eval]
                  simp only [pure_bind, simulateQ_pure, StateT.run_pure]
                  have hInstAck : inst.aliceAcked = false := by
                    dsimp only [bhShallowStepMirrorGuard] at hOpt
                    split at hOpt
                    · cases hOpt
                    · split at hOpt
                      · cases hOpt
                      · split_ifs at hOpt; cases hOpt
                        rfl
                  have hSub : HndlTrackInv C K b qStart usedOn (usedStart + 1)
                      ((fun j => if j = idx then some inst else s_ad.1 j), s_ad.2) σH' :=
                    ⟨fun k inst0 hk => by
                       dsimp only at hk
                       split_ifs at hk with hki
                       · cases hk; exact hInstAck
                       · exact hInv.no_ack k inst0 hk,
                     by rw [hBase']; exact hInv.drv_eq,
                     mirrorKiInv_mono hInv.mirror_ki hStMono, hNW', hReach',
                     by rw [hBase']; exact hInv.lens_le,
                     by rw [hLenEq]; have := hInv.insts_le; omega,
                     fun j hj => by
                       have hne : j ≠ idx := by omega
                       simp [hne, hInv.s_none_ge j (by omega)]⟩
                  have hIh := ih (some idx) (usedStart := usedStart + 1) (mStart := mStart - 1)
                    hSub hOnLe (hOn' (some idx)) (by omega) (hCtl' (some idx))
                  change (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
                      ((simulateQ (_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
                          (I := e2eBhAdapterIface S ℓ)
                          (cliAdapterHop1Handle S ℓ b qStart decT encT))
                        (mx (some idx))).run
                        ((Expr.pair (O := e2eAdapterOps ℓ decT encT)
                            (Γ := [adapterInstMetaT, .nat, .opt .nat, sidT S,
                              .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ, (e2eBhAdapterCodec S ℓ).Q])
                            (.tset (.fst .v5) .v1 (.some .v0)) (.snd .v5)).eval
                          (.cons (instMetaToV (ℓ := ℓ) inst) (.cons idx (.cons (some idx) (.cons (sidV sid)
                            (.cons (.inr (sidV sid)) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                              (.cons (.inl (.inr (sidV sid))) .nil)))))))))).run σH' = _
                  rw [hStateEq]
                  exact hIh
      · -- `.inr (.inr ⟨i, sq⟩)` (`SM` query, including real `cr`!)
        have hOn' : ∀ r, (mx r).IsQueryBoundP isNonRo mOn :=
          isQueryBoundP_step_of_false hqOn (by simp [isNonRo, bhIsNonRoQuery])
        have hCtl' : ∀ r, (mx r).IsQueryBoundP isCtl mStart :=
          isQueryBoundP_step_of_false hqCtl (by simp [isCtl, bhIsCtlQuery])
        by_cases hlt : i < qStart
        · have hCoup :
              HndlStepCoupled C K b qStart usedOn usedStart
                (EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, sq⟩)
                  ((cliAdapterSmDispatch S ℓ decT encT).eval
                    (.cons (i, smQenc (St := CryptoVerification.E2E.BinState) sq) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                      (.cons (.inr (i, smQenc (St := CryptoVerification.E2E.BinState) sq)) .nil)))) σH)
                (EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, sq⟩)
                  (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) s_ad) σH) := by
            rcases sq with (((⟨p, m, optR⟩ | ⟨p, m0, m1, optR⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
            · exact bhE2EHndl_step_tr T P ki C K qep b qStart usedOn usedStart decT encT hInv i p m optR
            · exact bhE2EHndl_step_ch T P ki C K qep b qStart usedOn usedStart decT encT hInv i p m0 m1 optR
            · exact bhE2EHndl_step_dl T P ki C K qep b qStart usedOn usedStart decT encT hInv i p c
            · exact bhE2EHndl_step_ij T P ki C K qep b qStart usedOn usedStart decT encT hInv i p c
            · exact bhE2EHndl_step_cr T P ki C K qep b qStart usedOn usedStart decT encT hInv i p
          have hHonEq :
              (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
                ((_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
                  (I := e2eBhAdapterIface S ℓ)
                  (cliAdapterHop1Handle S ℓ b qStart decT encT) (.inr (.inr ⟨i, sq⟩))).run
                  (cliAdapterStateToV (ℓ := ℓ) s_ad))).run σH =
              EvalArmHndlHon T P ki C K qep decT encT (.inr ⟨i, sq⟩)
                ((cliAdapterSmDispatch S ℓ decT encT).eval
                  (.cons (i, smQenc (St := CryptoVerification.E2E.BinState) sq) (.cons (cliAdapterStateToV (ℓ := ℓ) s_ad)
                    (.cons (.inr (i, smQenc (St := CryptoVerification.E2E.BinState) sq)) .nil)))) σH := by
            unfold EvalArmHndlHon
            dsimp only [_root_.ReductionDsl.handlerImpl, cliAdapterHop1Handle, e2eBhAdapterCodec,
              e2eAdapterCodec, Comp.eval, Expr.eval, env_get_zero, env_get_succ, Expr.v0, Expr.v1]
            simp only [hlt, decide_true, ↓reduceIte, StateT.run_mk]
          have hRefEq :
              (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
                ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i, sq⟩))).run s_ad)).run σH =
              EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, sq⟩)
                (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) s_ad) σH := rfl
          rw [hHonEq, hRefEq, hCoup.1, bind_map_left]
          exact probComp_bind_eq_map_bind _ _ _ _ fun ⟨⟨u, s_ad'⟩, σH'⟩ hout =>
            ih u (hCoup.2 _ hout) hOnLe (hOn' u) hSLe (hCtl' u)
        · -- `i ≥ qStart`: both sides return `none` with unchanged state!
          have hiGe : σH.1.insts.length ≤ i := by have := hInv.insts_le; omega
          have hsNone : s_ad.1 i = none := hInv.s_none_ge i hiGe
          have hInstNone : σH.1.insts[i]? = none := List.getElem?_eq_none hiGe
          have hRefOor := lbh_sm_out_of_range T P ki C K qep decT encT hsNone hInstNone sq
          have hHonOor :
              (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
                ((_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
                  (I := e2eBhAdapterIface S ℓ)
                  (cliAdapterHop1Handle S ℓ b qStart decT encT) (.inr (.inr ⟨i, sq⟩))).run
                  (cliAdapterStateToV (ℓ := ℓ) s_ad))).run σH =
              pure (((e2eBhAdapterCodec S ℓ).rdec (.inr ⟨i, sq⟩) (.inr (none, (none, none))),
                cliAdapterStateToV (ℓ := ℓ) s_ad), σH) := by
            dsimp only [_root_.ReductionDsl.handlerImpl, cliAdapterHop1Handle, adapterNoneSmRespExpr,
              e2eBhAdapterCodec, e2eAdapterCodec, Comp.eval, Expr.eval,
              env_get_zero, env_get_succ, Expr.v0, Expr.v1]
            simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_mk,
              pure_bind, simulateQ_pure, StateT.run_pure]
          have hRefEq :
              (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT)
                ((bhShallowAdapterImpl S ℓ (BitVec 512) (.inr (.inr ⟨i, sq⟩))).run s_ad)).run σH =
              EvalArmHndlRef T P ki C K qep decT encT (.inr ⟨i, sq⟩)
                (bhShallowAdapterGameStep (.inr ⟨i, sq⟩) s_ad) σH := rfl
          rw [hHonOor, hRefEq, hRefOor, pure_bind, pure_bind]
          simpa using ih _ hInv hOnLe (hOn' _) hSLe (hCtl' _)

/-- **Exact `bhE2EHndlExpWithKiSessionTracked` equality between `cliAdapterHop1Atomic` and `L_bh`**
on any `A` satisfying `CliGameAdversaryPerInstanceBounded A b qStart qs` (in particular
`guardPostCorrCli A`), for any `KiFreshKeys S ki`. -/
theorem bhE2EHndlExpWithKiSessionTracked_cliAdapterHop1Atomic_eq_L_bh {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : Setup) (P : Primitives)
    {ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (KeyIndState S) ProbComp)}
    (hKi : KiFreshKeys S ki) (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT
        ((cliAdapterHop1Atomic S ℓ b qStart decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) =
      bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
          (fun _ => cliGameAdversaryReassoc A) ()) := by
  rw [cliAdapterHop1Atomic_eval_eq]
  let B := cliGameAdversaryReassoc A
  have hLift : ∀ {P1 : (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)).Domain → Prop}
      [DecidablePred P1]
      {P2 : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain → Prop}
      [DecidablePred P2] {k : ℕ}
      (oa : OracleComp (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)) Bool),
      (∀ q, P2 (match q with
        | .inl (.inl (.inl n)) => .inl n
        | .inl (.inl (.inr kq)) => .inr (.inl (.inl kq))
        | .inl (.inr cq) => .inr (.inl (.inr cq))
        | .inr dq => .inr (.inr dq)) → P1 q) →
      oa.IsQueryBoundP P1 k →
      (cliGameAdversaryReassoc ⟨oa⟩).IsQueryBoundP P2 k := by
    intro P1 _ P2 _ k oa hImp hB
    unfold cliGameAdversaryReassoc
    induction oa using OracleComp.inductionOn generalizing k with
    | pure _ => simp
    | query_bind q mx ih =>
        rw [OracleComp.isQueryBoundP_query_bind_iff] at hB
        have hStep : ∀ (q1 : (CryptoVerification.E2E.cliGameSpec S ℓ (BitVec 512)).Domain)
            (q2 : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Domain)
            (f : (unifSpec + bhGameSpec S ℓ (BitVec 512)).Range q2 →
              OracleComp (unifSpec + bhGameSpec S ℓ (BitVec 512)) Bool),
            (P2 q2 → P1 q1) →
            (¬ P1 q1 ∨ 0 < k) →
            (∀ r, (f r).IsQueryBoundP P2 (if P1 q1 then k - 1 else k)) →
            (query (spec := unifSpec + bhGameSpec S ℓ (BitVec 512)) q2 >>= f).IsQueryBoundP P2 k := by
          intro q1 q2 f hI h1 h2
          rw [isQueryBoundP_query_bind_iff']
          refine ⟨?_, fun r => ?_⟩
          · by_cases hp : P2 q2
            · exact Or.inr (h1.resolve_left (not_not.mpr (hI hp)))
            · exact Or.inl hp
          · by_cases hp : P2 q2
            · have hp1 := hI hp
              have hr := h2 r; simp only [hp1, ↓reduceIte] at hr; simp only [hp, ↓reduceIte]; exact hr
            · simp only [hp, ↓reduceIte]
              by_cases hp1 : P1 q1
              · have hr := h2 r; simp only [hp1, ↓reduceIte] at hr; exact hr.mono (Nat.sub_le _ _)
              · have hr := h2 r; simp only [hp1, ↓reduceIte] at hr; exact hr
        rcases q with ((n | kq) | cq) | dq
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map]
          exact hStep (.inl (.inl (.inl n))) (.inl n) _ (hImp (.inl (.inl (.inl n)))) hB.1
            (fun r => ih r (hB.2 r))
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map]
          exact hStep (.inl (.inl (.inr kq))) (.inr (.inl (.inl kq))) _
            (hImp (.inl (.inl (.inr kq)))) hB.1 (fun r => ih r (hB.2 r))
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map]
          exact hStep (.inl (.inr cq)) (.inr (.inl (.inr cq))) _
            (hImp (.inl (.inr cq))) hB.1 (fun r => ih r (hB.2 r))
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map]
          exact hStep (.inr dq) (.inr (.inr dq)) _
            (hImp (.inr dq)) hB.1 (fun r => ih r (hB.2 r))
  have hOnRe : B.IsQueryBoundP (fun q => bhIsNonRoQuery q = true) (M_on b) := by
    by_cases hle : b.q_on ≤ b.q_total
    · rw [show M_on b = b.q_on from Nat.min_eq_left hle]
      refine hLift A.run (fun q hq => ?_) hA.1.2.2.2.2.1
      rcases q with ((_ | kq) | _) | _ <;> simp [bhIsNonRoQuery] at hq ⊢
      cases kq <;> simp at hq ⊢
    · rw [show M_on b = b.q_total from Nat.min_eq_right (Nat.le_of_not_ge hle)]
      refine hLift A.run (fun q hq => ?_) hA.1.2.2.2.1
      rcases q with ((_ | kq) | _) | _ <;> simp [bhIsNonRoQuery] at hq ⊢
  have hCtlRe : B.IsQueryBoundP (fun q => bhIsCtlQuery q = true) qStart := by
    refine hLift A.run (fun q hq => ?_) hA.2.1
    rcases q with ((_ | _) | _) | _ <;> simp [bhIsCtlQuery] at hq ⊢
  have hHopEval :
      (cliAdapterHop1Prog S ℓ b qStart decT encT).eval (fun _ => B) () =
        Prod.fst <$>
          ((simulateQ (_root_.ReductionDsl.handlerImpl (C := e2eBhAdapterCodec S ℓ)
            (I := e2eBhAdapterIface S ℓ)
            (cliAdapterHop1Handle S ℓ b qStart decT encT)) B).run
            (cliAdapterStateToV (ℓ := ℓ) (cliAdapterInitState S))) := by
    dsimp [CostedReduction.eval, CostedReduction.impl, cliAdapterHop1Prog, cliToModelAdapterProg,
      Comp.eval, Expr.eval, Env.get, cliAdapterInitState, cliAdapterStateToV, drvMirrorToV]
    simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl
  have hRefEval :
      (L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval (fun _ => B) () =
        Prod.fst <$> ((simulateQ (bhShallowAdapterImpl S ℓ (BitVec 512)) B).run (cliAdapterInitState S)) := by
    dsimp [CryptoVerification.E2E.BhShallowRed.eval, L_bh]
    simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  unfold bhE2EHndlExpWithKiSessionTracked
  refine bind_congr fun bBit => ?_
  have hInitInv : HndlTrackInv (τ := τ) (ℓ := ℓ) C K b qStart 0 0 (cliAdapterInitState S)
      ({ b := bBit, st := KeyIndState.empty S secb }, []) :=
    ⟨(fun _ _ h => nomatch h), rfl, mirrorKiInv_empty _, (fun _ hd => nomatch hd),
     (fun _ hd => nomatch hd), ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl, (fun _ _ => rfl)⟩
  have hSim := simulateQ_hndl_hop1_eq_L_bh T P hKi C K qep b qStart decT encT B
    hInitInv (Nat.zero_add _).le hOnRe (Nat.zero_add _).le hCtlRe
  rw [hHopEval, hRefEval]
  simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, hSim, bind_assoc, pure_bind]

/-- Specialization of `bhE2EHndlExpWithKiSessionTracked_cliAdapterHop1Atomic_eq_L_bh` to
`cliDslBA_hop1` and `pqxdhKeyIndImpl1KeyHndl` on `guardPostCorrCli A`. -/
theorem bhE2EHndlExpWithKiSessionTracked_cliDslBA_hop1_eq_L_bh {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (secb : Bool) (S : Setup) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    bhE2EHndlExpWithKiSessionTracked T secb S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep
        x25519DecT x25519EncT (cliDslBA_hop1 S ℓ b qStart (guardPostCorrCli A)) =
      bhE2EHndlExpWithKiSessionTracked T secb S P (pqxdhKeyIndImpl1KeyHndl S P) C K qep
        x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()) :=
  bhE2EHndlExpWithKiSessionTracked_cliAdapterHop1Atomic_eq_L_bh T secb S P
    (kiFreshKeys_pqxdhKeyIndImpl1KeyHndl S P) C K qep x25519DecT x25519EncT b qStart qs
    (guardPostCorrCli A) (cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA)

/-- **Direct Lemma-4 HNDL refinement at `cliDslBA_hop1` (with excused aborts and real FS):**
plugs `bhE2EHndlExpWithKiSessionTracked_cliDslBA_hop1_eq_L_bh` into
`AdapterRefinement.cliRun_hndl_refines_model_excused`. -/
theorem cliRun_hndl_refines_model_cliDslBA_hop1_excused
    (S : Setup) (ℓ : ℕ)
    (exc : Inputs → Prop) (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hCli : CliSpecPqxdhOrExcusedAbort exc run X W)
    (hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds W.Q.K)
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X W))
    (δ_kem : ℝ≥0∞) (hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X W) δ_kem)
    (Dh : DHFun (BitVec 256) X25519Pt) (encPt : X25519Pt → Bytes)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hDh : Dh.Commutes) (hX : CryptoGames.Ratchet.LibsignalInst.X25519RealizesDh W.C Dh encPt x25519EncT)
    (hdec : ∀ T, x25519DecT (x25519EncT T) = some T)
    (hdum : ∀ T, x25519EncT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hD : ∀ k x, W.C.D k (W.C.E k x) = x)
    (b_bud : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b_bud qStart qs) :
    let P := modelPrims X W
    let B_A := cliDslBA_hop1 S ℓ b_bud qStart (guardPostCorrCli A)
    CliPqxdhHndlAdvantage S run X W ℓ qep x25519DecT x25519EncT A ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.C.F W.Q.K) true S P
          (pqxdhKeyIndImpl1KeyHndl S P) W.C W.Q.K qep x25519DecT x25519EncT B_A].boolBias +
        SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
        2 * CliKemFailProbHndl S run X W ℓ qep x25519DecT x25519EncT A +
        2 * CliPqxdhHndlFlagProb S run X W ℓ qep x25519DecT x25519EncT A
          (CliPqxdhExcusedAbort exc run W) := by
  intro P B_A
  have hRef := Computational.Proofs.Hndl.CompCli.AdapterRefinement.cliRun_hndl_refines_model_excused
    S ℓ exc run X W hCli hK_tot hP δ_kem hKemBin
    Dh encPt x25519EncT x25519DecT qep hℓ hDh hX hdec hdum hz hD b_bud qStart qs A hA
  have hEq := bhE2EHndlExpWithKiSessionTracked_cliDslBA_hop1_eq_L_bh
    (kemFailCoreTracker W.C.F W.Q.K) true S P W.C W.Q.K qep b_bud qStart qs A hA
  dsimp only [P, B_A] at hEq ⊢
  rw [hEq]
  exact hRef

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlAdapterEq
