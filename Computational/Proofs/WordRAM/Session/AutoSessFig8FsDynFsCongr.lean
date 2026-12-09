/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds and wrapFsRAMReds appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynFsMapsAt appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsWF_pub and fsWF_slot appear in public theorem signatures
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.ReductionDsl.OpQueryPad  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Compile.TwoStage  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
public import Computational.Proofs.WordRAM.Session.DynFsTransfer  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.FsCongrInst  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.FsQueryCaps  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXQ
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
public import Computational.Proofs.WordRAM.Session.WireSurjIso  -- proof-setup: allow-public-import used in shared dynamic FS congruence signatures

/-!
# Shared Dynamic FS Simulation & Congruence Bridges (`Session/AutoSessFig8FsDynFsCongr`)

**Not trusted.** Deduplicated shared bridge lemmas, `DynFsAdv1SimW`, `DynRam*CongrOK`, and
renaming/default helpers shared across `DynFsCongr1Stage`, `DynFsCongrCoin2`, and `DynFsCongrClose`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsCongr

open Classical OracleComp OracleSpec
open scoped ENNReal
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.FsAtomicOps (idKeyLitExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest OpQTbl RestQ TEmbed inlRed2_eval1 inlRed2_eval2 liftC liftRed liftRed2 simulateQ_liftC_eval simulateQ_liftRed_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb coinWireBij fsCov padRestC padRestL sessDomIn)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ GuardedQueriesWithin WireQueriesWithin answersInSInvQ_comp_wireBridge compQFit compileRedB phaseOKG_coup phaseOKG_of_genOKC simulateQ_ansGuard_run_qinv wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (TargetAnswersInSInvQ compileRed2B tGuard tGuard_elim_stateful)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard gsupp numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC reSampI reSampR reSampR2 totalCost_reSampR totalCost_reSampR2 totalQueries_reSampR totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif eval_reSampC eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA unguard unguard_compose)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS capQ_eq_self run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (tyFlat)
open Computational.Proofs.WordRAM.Session.DynFsTransfer (compReq_elimDynPhases_fs_le elimDynFinish1_transfer elimDynFinish2_transfer elimDynHandlePre_transfer elimDynHandle_transfer elimDynInit_transfer elimDynResume_transfer niceIterC twoStageRed_run_of_phase_map)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (maxLIdsC_eq_zero_of_noLIds pureOpEmbFs)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps dynInTy elimDynRed2 instDynRed2 noLIdsC pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsCovAdv fsCovCoin fsLiftRest1 fsLiftRest2 fsPadIface fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsOtherXMax fsRatchet2StageRC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsEMF fsOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum RedGenOKSum)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (fsTblAdv_advCls0_false fsTblAdv_one_le_cost liftC_queries_base_eq liftC_queries_op_le_cost liftRed2_advCls_queryBound wBase wOp)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR evalTwoStage1_reSampR2 evalTwoStage1_reSampR2_coin fsCoinBijR fsCoinPadIfaceR fsLiftCoin2R fsSampFn slotOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch allTargetQueries_fsLiftRest2_isLeft compXB_le_dynX_of_fsOpB fsSiteD redHoles2NYBT_fsRatchet_dyn)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst)
open Computational.Proofs.WordRAM.Session.FsSimW (AllTargetQueries ReachOK2QYT RedHoles2NYBT RedHolesRBG compileRed2B_bind_eq_optNYT compileRedB_eval_eqR_stateful_q_gen encAnsPred targetQueriesWithin_tGuard_of_all)
open Computational.Proofs.WordRAM.Session.FsWireSurj (coinOnlyBaseIface_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire liftRestRed2 liftRestRed_eval)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (ansOK_fsTbl_simAdv ansOK_fsTbl_simCoin coin_bridgeCompat padWireSurj pad_bridgeCompat)
open Computational.Proofs.WordRAM.Session.LiftCompileSess2 (simulateQ_liftRestRed2_run)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW ImplWFit PrgEq advCoin)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj WireSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoVerification.E2E.RAM (FsPubG SessPrimArgs SlotG advCls advDflt advWire advWire2 coinCls coinDflt coinWire2 fsQ gameOf runAdv runAdv2 runCoin2 sessionRAMTimeMax)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (evalTwoStage1)
open _root_.MainSecurity (BitCodec GameWireCodec OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow TwoStageRAMTransducer TwoStageWireSpec capDec evalRAMPhase stepFuel unifBridge)
open _root_.ReductionDsl (AtomicPureOp BV256 Comp CostedReduction Env Expr GameCodec Iface Ops Sig TwoStageCostedReduction Ty Var atomicFsOps atomicSig coinOnlyBaseIface fsaeadRatchetCodec liftRen)
open _root_.SessionPrim (SessPrimQuery sessPrimSpec)

/-! ## §1. Local DSL & Word-RAM Simulation and Congruence Bridges -/

section LocalCongrAndSimBridges

private theorem wireQueriesWithin_map_iff_local {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {α β : Type} (f : α → β) {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → ℕ}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem : ℕ, WireQueriesWithin I Q wt (f <$> oa) rem ↔ WireQueriesWithin I Q wt oa rem := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; simp [WireQueriesWithin]
  | query_bind q mx ih =>
    intro rem; rcases q with u | ⟨g, x⟩ <;> simp only [map_bind, WireQueriesWithin, construct_query_bind]
    · exact forall_congr' fun v => ih v rem
    · exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun y => ih y _

private theorem mem_support_of_simulateQ_state_local {ι : Type} {sp : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl sp (StateT σ ProbComp)) (Z : OracleComp sp α) :
    ∀ (s : σ) (p : α × σ), p ∈ support ((simulateQ impl Z).run s) → p.1 ∈ support Z := by
  induction Z using OracleComp.inductionOn with
  | pure a =>
    intro s p hp; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp ⊢
    exact congrArg Prod.fst hp
  | query_bind i mx ih =>
    intro s p hp
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff] at hp
    obtain ⟨⟨u, s₁⟩, _, hp'⟩ := hp; rw [mem_support_bind_iff]; exact ⟨u, by simp, ih u s₁ p hp'⟩

private theorem simulateQ_inl_eq_liftM {ιW : Type} (W : OracleSpec ιW) {α : Type} (p : ProbComp α) :
    simulateQ (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p =
      (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih => simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr fun u => ih u

private theorem support_simulateQ_liftM_probComp {ιW : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {α : Type} (oa : ProbComp α) :
    ∀ (s : σ), Inv s → ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
      q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2 := by
  rw [← simulateQ_inl_eq_liftM W oa]
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs q hq; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq ⊢
    subst hq; exact ⟨rfl, hs⟩
  | query_bind n k ih =>
    intro s hs q hq
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, support_bind, Set.mem_iUnion, exists_prop] at hq ⊢
    obtain ⟨z, hz, hqk⟩ := hq; obtain ⟨hq1, hq2⟩ := ih z.1 z.2 (hFit.coin_inv n s hs z hz) q hqk
    exact ⟨⟨z.1, by simp, hq1⟩, hq2⟩

open Classical in
theorem coup_support_of_implA_q_local {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → ℕ) (rem : ℕ) {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ ProbComp)) (Inv : ℕ → σ → Prop)
    (hA : AnswersInSInvQ impl Q wt A Inv) {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (hQY : GuardedQueriesWithin I A Q wt rem Y) {s : σ} (hs : Inv rem s)
    {p : α × σ} (hp : p ∈ support ((simulateQ impl X).run s)) :
    ∃ y : β, y ∈ gsupp I A Y ∧ (y, p.2) ∈ support ((simulateQ impl Y).run s) ∧ Rel p.1 y := by
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J₀, hJ1, hJ2, hJR⟩ := hC
  have hProj : ∀ {γ : Type} (f : α × β → γ) {Z : OracleComp (unifSpec + wireSpec I) γ},
      f <$> J₀ = OptionT.lift (simulateQ (implA I A) Z) →
      Option.map f <$> J₀.run = some <$> simulateQ (implA I A) Z := fun {γ} f {Z} h => by
    have h' := congrArg OptionT.run h; rw [OptionT.run_map, OptionT.run_lift] at h'; rw [h']; simp [map_eq_bind_pure_comp]
  have h1 := hProj Prod.fst hJ1; have h2 := hProj Prod.snd hJ2
  let keep : Option (α × β) → Option (α × β) | some xy => if Rel xy.1 xy.2 then some xy else none | none => none
  have hJ0_keep : keep <$> J₀.run = J₀.run := by
    rw [map_eq_bind_pure_comp]
    refine (bind_congr_of_forall_mem_support J₀.run fun o ho => ?_).trans (bind_pure J₀.run)
    rcases o with _ | xy
    · have hnone : (none : Option β) ∈ support (Option.map Prod.snd <$> J₀.run) :=
        by rw [support_map, Set.mem_image]; exact ⟨none, ho, rfl⟩
      rw [h2, support_map, Set.mem_image] at hnone; obtain ⟨_, -, hc⟩ := hnone; cases hc
    · simp [keep, hJR xy ho]
  let J₁ : OracleComp (unifSpec + wireSpec I) (Option (α × β)) := Option.join <$> (simulateQ (unguard I A) J₀.run).run
  have hJoinMap : ∀ {γ₁ γ₂ : Type} (f : γ₁ → γ₂) (Z),
      Option.join <$> (simulateQ (unguard I A) (Option.map f <$> Z)).run =
        Option.map f <$> (Option.join <$> (simulateQ (unguard I A) Z).run) := fun f Z => by
    rw [simulateQ_map, OptionT.run_map, Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun oo => by rcases oo with _ | (_ | _) <;> rfl)
  have hJoinSome : ∀ {γ : Type} (Z : OracleComp (unifSpec + wireSpec I) γ),
      Option.join <$> (simulateQ (unguard I A) (some <$> simulateQ (implA I A) Z)).run =
        (simulateQ (ansGuard I A) Z).run := fun Z => by
    rw [simulateQ_map, OptionT.run_map, Functor.map_map,
      show (fun a : Option _ => (Option.map some a).join) = id from funext fun o => by cases o <;> rfl, id_map]
    exact congrArg OptionT.run (by rw [← QueryImpl.simulateQ_compose, unguard_compose A])
  have hJ1_fst : Option.map Prod.fst <$> J₁ = (simulateQ (ansGuard I A) X).run := by dsimp only [J₁]; rw [← hJoinMap, h1, hJoinSome]
  have hJ1_snd : Option.map Prod.snd <$> J₁ = (simulateQ (ansGuard I A) Y).run := by dsimp only [J₁]; rw [← hJoinMap, h2, hJoinSome]
  have hJ1_keep : keep <$> J₁ = J₁ := by
    dsimp only [J₁]; conv_rhs => rw [← hJ0_keep]
    rw [simulateQ_map, OptionT.run_map, Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun oo => by rcases oo with _ | (_ | xy) <;> simp [Option.join, keep])
  have hQX : GuardedQueriesWithin I A Q wt rem X := by
    unfold GuardedQueriesWithin; rw [← hJ1_fst]
    exact (wireQueriesWithin_map_iff_local (Option.map Prod.fst) J₁ rem).mpr
      ((wireQueriesWithin_map_iff_local (Option.map Prod.snd) J₁ rem).mp (hJ1_snd ▸ hQY))
  have hSimX := simulateQ_ansGuard_run_qinv impl Q wt A Inv hA X hQX s hs
  have hSimY := simulateQ_ansGuard_run_qinv impl Q wt A Inv hA Y hQY s hs
  rw [← hJ1_fst, simulateQ_map, StateT.run_map] at hSimX; rw [← hJ1_snd, simulateQ_map, StateT.run_map] at hSimY
  have hpX : (some p.1, p.2) ∈ support ((fun q : Option (α × β) × σ => (q.1.map Prod.fst, q.2)) <$>
      (simulateQ impl J₁).run s) := by rw [hSimX, support_map, Set.mem_image]; exact ⟨p, hp, rfl⟩
  rw [support_map, Set.mem_image] at hpX
  obtain ⟨⟨_ | ⟨x', y⟩, s'⟩, hoJ1, hoeq⟩ := hpX
  · cases hoeq
  · simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at hoeq; obtain ⟨rfl, rfl⟩ := hoeq
    have hRel : Rel p.1 y := by
      have hk : (some (p.1, y), p.2) ∈ support ((simulateQ impl (keep <$> J₁)).run s) := by rwa [hJ1_keep]
      rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hk
      obtain ⟨⟨_ | xy, _⟩, -, hk'⟩ := hk
      · simp [keep] at hk'
      · simp only [keep, Prod.mk.injEq] at hk'
        split_ifs at hk' with hR
        · obtain ⟨hxy, -⟩ := hk'; cases hxy; exact hR
        · cases hk'.1
    have hySim : (some y, p.2) ∈ support ((fun q => (some q.1, q.2)) <$> (simulateQ impl Y).run s) := by
      rw [← hSimY, support_map, Set.mem_image]; exact ⟨(some (p.1, y), p.2), hoJ1, rfl⟩
    have hyGsupp : y ∈ gsupp I A Y :=
      mem_support_of_simulateQ_state_local impl (simulateQ (ansGuard I A) Y).run s (some y, p.2)
        (by rw [← hJ1_snd, simulateQ_map, StateT.run_map, support_map, Set.mem_image]; exact ⟨(some (p.1, y), p.2), hoJ1, rfl⟩)
    rw [support_map, Set.mem_image] at hySim
    obtain ⟨⟨y', s''⟩, hy', hyeq⟩ := hySim
    simp only [Prod.mk.injEq, Option.some.injEq] at hyeq; obtain ⟨rfl, rfl⟩ := hyeq
    exact ⟨y', hyGsupp, hy', hRel⟩

theorem support_capChalS_of_queryBound_local {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) {σ α : Type}
    (impl : QueryImpl T (StateT σ ProbComp)) (Z : OracleComp T α) :
    ∀ (m b : Fin k → ℕ) (s : σ),
      (∀ j, IsQueryBoundP Z (fun i => ps j i = true) (m j)) → (∀ j, m j ≤ b j) →
      ∀ p ∈ support ((simulateQ (capChalS ps d impl) Z).run (b, s)),
        (p.1, p.2.2) ∈ support ((simulateQ impl Z).run s) ∧ ∀ j, b j - m j ≤ p.2.1 j := by
  induction Z using OracleComp.inductionOn with
  | pure a =>
    intro m b s _ _ p hp; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp ⊢
    subst hp; exact ⟨rfl, fun j => Nat.sub_le (b j) (m j)⟩
  | query_bind i mx ih =>
    intro m b s hQB hmb p hp; rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query] at hp
    have hnb : ¬ ∃ j, ps j i = true ∧ b j = 0 := fun ⟨j, hj, hb0⟩ => by
      rcases ((isQueryBoundP_query_bind_iff _ i mx (m j)).1 (hQB j)).1 with hn | hpos
      · exact hn hj
      · have := hmb j; omega
    change p ∈ support ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, (b, s))
      else (fun q => (q.1, (capDec ps i b, q.2))) <$> (impl i).run s) >>=
        fun q => (simulateQ (capChalS ps d impl) (mx q.1)).run q.2) at hp
    simp only [hnb, ↓reduceIte, bind_map_left, mem_support_bind_iff] at hp
    obtain ⟨⟨u, s₁⟩, hu, hp'⟩ := hp
    let m' : Fin k → ℕ := fun j => if ps j i = true then m j - 1 else m j
    obtain ⟨hsupp, hrem⟩ := ih u m' (capDec ps i b) s₁
      (fun j => by have h2 := ((isQueryBoundP_query_bind_iff _ i mx (m j)).1 (hQB j)).2 u
                   dsimp only [m']; by_cases hj : ps j i = true <;> simp [hj] at h2 ⊢ <;> exact h2)
      (fun j => by dsimp only [m', capDec]; have := hmb j; by_cases hj : ps j i = true <;> simp [hj] <;> omega)
      p hp'
    refine ⟨by rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff]; exact ⟨(u, s₁), hu, hsupp⟩,
      fun j => ?_⟩
    have hr := hrem j; have hm_le := hmb j; dsimp only [m', capDec] at hr
    by_cases hj : ps j i = true
    · rcases ((isQueryBoundP_query_bind_iff _ i mx (m j)).1 (hQB j)).1 with hn | hpos
      · exact absurd hj hn
      · simp only [hj, ↓reduceIte] at hr; omega
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hr; omega

private theorem map_simulateQ_capChalS_punit {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) {α : Type} (impl : QueryImpl T ProbComp) (Z : OracleComp T α) :
    ∀ b : Fin k → ℕ,
      (fun q => (q.1, q.2.1)) <$>
        (simulateQ (capChalS ps d (fun i (s : PUnit) => (fun u => (u, s)) <$> impl i)) Z).run (b, ()) =
      (simulateQ (capChal ps d impl) Z).run b := by
  induction Z using OracleComp.inductionOn with
  | pure _ => intro _; simp
  | query_bind i mx ih =>
    intro b; simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
    change (if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, (b, ()))
      else (fun q => (q.1, (capDec ps i b, q.2))) <$> (fun u => (u, ())) <$> impl i) >>= _ =
      (if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b) else (fun u => (u, capDec ps i b)) <$> impl i) >>= _
    split_ifs with h
    · simp only [pure_bind]; exact ih (d i) b
    · simp only [Functor.map_map, bind_map_left]; exact bind_congr fun u => ih u (capDec ps i b)

private theorem map_fst_simulateQ_lift {ι : Type} {T : OracleSpec ι} {α : Type}
    (impl : QueryImpl T ProbComp) (Z : OracleComp T α) :
    Prod.fst <$> StateT.run (simulateQ (r := StateT PUnit ProbComp) (fun i s => (fun u => (u, s)) <$> impl i) Z) () =
      simulateQ impl Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind i mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
    change ((fun u => (u, ())) <$> impl i) >>= _ = _; simp only [bind_map_left]; exact bind_congr fun u => ih u

theorem support_capChal_of_queryBound_local {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) {α : Type} (impl : QueryImpl T ProbComp) (Z : OracleComp T α) :
    ∀ (m b : Fin k → ℕ),
      (∀ j, IsQueryBoundP Z (fun i => ps j i = true) (m j)) → (∀ j, m j ≤ b j) →
      ∀ p ∈ support ((simulateQ (capChal ps d impl) Z).run b),
        p.1 ∈ support (simulateQ impl Z) ∧ ∀ j, b j - m j ≤ p.2 j := by
  intro m b hQB hmb p hp
  rw [← map_simulateQ_capChalS_punit ps d impl Z b, support_map, Set.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, h2⟩ := support_capChalS_of_queryBound_local ps d (fun i (s : PUnit) => (fun u => (u, s)) <$> impl i) Z m b () hQB hmb q hq
  exact ⟨by rw [← map_fst_simulateQ_lift impl Z, support_map, Set.mem_image]; exact ⟨(q.1, q.2.2), h1, rfl⟩, h2⟩

private theorem withOpQ_fwdU_qb {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {sp : OracleSpec ι'}
    {O : Ops S} (I : Iface S T) (Emb : TEmbed T (unifSpec + sp)) (tbl : OpQTbl O (unifSpec + sp))
    (P : (unifSpec + sp).Domain → Prop) [DecidablePred P] (hnp : ∀ n, ¬ P (.inl n))
    (hFwd : ∀ n, simulateQ Emb.impl (I.fwdU n) = liftM ((unifSpec + sp).query (.inl n))) (n : ℕ) :
    IsQueryBoundP ((withOpQ I Emb tbl (noStbl I)).fwdU n) P 0 := by
  show IsQueryBoundP (simulateQ Emb.impl (I.fwdU n)) P 0
  rw [hFwd n]
  change IsQueryBoundP (liftM ((unifSpec + sp).query (.inl n)) >>= pure) P 0
  rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (hnp n), fun _ => trivial⟩

theorem liftC_advCls_comp_queryBound_local {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (htbl : ∀ o (hs : (tbl o).isSome = true) x, advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (hIU : ∀ n, I.fwdU n = (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    ∀ j : Fin 2, IsQueryBoundP ((liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) c).eval ρ)
      (fun i => advCls ℓ Pt ιW j i = true) (![c.queries (fun _ => 1) (fun _ => 0), c.cost] j) := by
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  have hfwd := fun j => withOpQ_fwdU_qb I Emb tbl (fun i => advCls ℓ Pt ιW j i = true)
    (fun _ => by fin_cases j <;> simp [advCls]) (fun n => by rw [hIU n, simulateQ_query]; rfl)
  intro j; fin_cases j
  · refine (Comp.queryBound_eval (fun i => advCls ℓ Pt ιW 0 i = true) (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) ?_ (hfwd 0)
      (liftC I Emb tbl (noStbl I) c) ρ).mono (Nat.le_of_eq (liftC_queries_base_eq I Emb tbl (fun _ => 1) c))
    rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' hp
    · change advCls ℓ Pt ιW 0 (((tbl o).get hs).q x') = true at hp; rw [htbl o hs x'] at hp; cases hp
    · cases hs
    · simp
  · refine (Comp.queryBound_eval (fun i => advCls ℓ Pt ιW 1 i = true) (wOp I Emb tbl (noStbl I)) (fun _ => 0) ?_ (hfwd 1)
      (liftC I Emb tbl (noStbl I) c) ρ).mono (liftC_queries_op_le_cost I Emb tbl hc1 c)
    rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' hp
    · simp
    · cases hs
    · change advCls ℓ Pt ιW 1 (Emb.emb (I.enc g x')) = true at hp
      rcases h : I.enc g x' with n | t <;> simp [h, Emb, TEmbed.mid, advCls] at hp

theorem liftC_coinCls_comp_queryBound_local {ℓ : ℕ} {Pt : Type} {S : Sig} {O : Ops S} {I : Iface S unifSpec}
    (hEmpty : I.Tag → False) (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hIU : ∀ n, I.fwdU n = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    ∀ j : Fin 1, IsQueryBoundP ((liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) c).eval ρ)
      (fun i => coinCls ℓ Pt j i = true) (![c.cost] j) := fun j => by
  fin_cases j
  let Emb := coinEmb (sessPrimSpec ℓ Pt)
  refine (Comp.queryBound_eval (fun i => coinCls ℓ Pt 0 i = true) (wOp I Emb tbl (noStbl I)) (fun _ => 0) ?_
    (withOpQ_fwdU_qb I Emb tbl (fun i => coinCls ℓ Pt 0 i = true) (fun _ => by simp [coinCls]) (fun n => by rw [hIU n, simulateQ_query]; rfl))
    (liftC I Emb tbl (noStbl I) c) ρ).mono (liftC_queries_op_le_cost I Emb tbl hc1 c)
  rintro (⟨_, _⟩ | ⟨_, hs⟩ | g) _ _
  · simp
  · cases hs
  · exact (hEmpty g).elim

theorem liftC_advCls_reSampC_queryBound {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)} (f : SampFn I)
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (htbl : ∀ o (hs : (tbl o).isSome = true) x, advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (hIU : ∀ n, I.fwdU n = (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl (reSampI I f)) (reSampC f c)).eval ρ)
      (fun i => advCls ℓ Pt ιW j i = true) (![c.queries (fun _ => 1) (fun _ => 0), c.cost] j) := by
  have h := liftC_advCls_comp_queryBound_local (I := reSampI I f) tbl hc1 htbl
    (show ∀ n, (reSampI I f).fwdU n = _ from hIU) (reSampC f c) ρ
  have hq : (reSampC f c).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) := queries_reSampC f (fun _ => 1) (fun _ => 0) c
  rwa [hq, cost_reSampC f c] at h

theorem liftC_coinCls_reSampC_queryBound {ℓ : ℕ} {Pt : Type} {S : Sig} {O : Ops S} {I : Iface S unifSpec}
    (f : SampFn I) (hEmpty : I.Tag → False) (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hIU : ∀ n, I.fwdU n = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    ∀ j : Fin 1, IsQueryBoundP
      ((liftC (reSampI I f) (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl (reSampI I f)) (reSampC f c)).eval ρ)
      (fun i => coinCls ℓ Pt j i = true) (![c.cost] j) := by
  have h := liftC_coinCls_comp_queryBound_local (I := reSampI I f) hEmpty tbl hc1
    (show ∀ n, (reSampI I f).fwdU n = _ from hIU) (reSampC f c) ρ
  rwa [cost_reSampC f c] at h

theorem liftC_advCls_zero_queryBound {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hIU : ∀ n, I.fwdU n = (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ)
    (h0 : (liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) c).queries (fun _ => 1) (fun _ => 0) = 0) :
    ∀ j : Fin 2, IsQueryBoundP ((liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) c).eval ρ)
      (fun i => advCls ℓ Pt ιW j i = true) (![0, 0] j) := fun j => by
  have hb := Comp.queryBound_eval (fun i => advCls ℓ Pt ιW j i = true) (fun _ => 1) (fun _ => 0) (fun _ _ _ => Nat.le_refl 1)
    (withOpQ_fwdU_qb I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (fun i => advCls ℓ Pt ιW j i = true)
      (fun _ => by fin_cases j <;> simp [advCls]) (fun n => by rw [hIU n, simulateQ_query]; rfl))
    (liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) c) ρ
  rw [h0] at hb; fin_cases j <;> exact hb

theorem liftC_coinCls_zero_queryBound {ℓ : ℕ} {Pt : Type} {S : Sig} {O : Ops S} {I : Iface S unifSpec}
    (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hIU : ∀ n, I.fwdU n = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ)
    (h0 : (liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) c).queries (fun _ => 1) (fun _ => 0) = 0) :
    ∀ j : Fin 1, IsQueryBoundP ((liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) c).eval ρ)
      (fun i => coinCls ℓ Pt j i = true) (![0] j) := fun j => by
  fin_cases j
  have hb := Comp.queryBound_eval (fun i => coinCls ℓ Pt 0 i = true) (fun _ => 1) (fun _ => 0) (fun _ _ _ => Nat.le_refl 1)
    (withOpQ_fwdU_qb I (coinEmb (sessPrimSpec ℓ Pt)) tbl (fun i => coinCls ℓ Pt 0 i = true)
      (fun _ => by simp [coinCls]) (fun n => by rw [hIU n, simulateQ_query]; rfl))
    (liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) c) ρ
  rwa [h0] at hb

private theorem simAdv_prim_fit_local2 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hLiftProb : ∀ {α : Type} (oa : ProbComp α) (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {pq : SessPrimQuery ℓ Pt} (hi : i = .inr (.inl pq))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α} {A_pred : α → Prop}
    (hPrim : ∀ u ∈ support (P.simAdv W i), A_pred (dec u)) {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) : A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi; have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl
  rw [hsim] at hq hPrim; obtain ⟨hq1, hq2⟩ := hLiftProb (P.impl pq) s hs q hq; exact ⟨hPrim q.1 hq1, hq2⟩

private theorem simAdv_chal_fit_local2 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain}
    (hi : i = .inr (.inr t)) {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α} {ansBack : W.Range t → α}
    (hdec : HEq dec ansBack) {A_pred : α → Prop} (hChal : ∀ y : W.Range t, WFit t y → A_pred (ansBack y))
    {s : σ} (hs : Inv s) {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) : A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi; cases hdec
  have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
  rw [hsim, simulateQ_spec_query] at hq; obtain ⟨hwf, hinv⟩ := hFit.chal_fit t s hs q hq; exact ⟨hChal q.1 hwf, hinv⟩

theorem answersInSInvQ_fsCapChalS_adv2 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {ιW : Type}
    {W : OracleSpec ιW} [∀ t, Inhabited (W t)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {Q : ∀ g : (fsPadIface ℓ Pt P.C P.encT W I).Tag, ((fsPadIface ℓ Pt P.C P.encT W I).dom g).denote → Prop}
    {A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I)}
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x'))))
    (hPrimInl : ∀ o x', Q (.inl (.inl o)) x' →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inl (.inl o)) x')),
        A (.inl (.inl o)) x' ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inl (.inl o)) x' u))
    (hPrimRest : ∀ r x', Q (.inr r) x' →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inr r) x')),
        A (.inr r) x' ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inr r) x' u))
    (hChal : ∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop} (hFit : ImplWFit WFit impl Inv) :
    let J := fsPadIface ℓ Pt P.C P.encT W I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    AnswersInSInvQ (I := J) (chal ∘ₛ wireBridge J) Q (fun _ => 0) A (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let J := fsPadIface ℓ Pt P.C P.encT W I
  refine answersInSInvQ_comp_wireBridge (I := J) (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W))
    Q (fun _ => 0) A (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) ?_ ?_
  · intro _ u bs hbs p hp
    have hfwd : J.fwdU u = (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
        OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _; rw [hIU u]; simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd, simulateQ_spec_query] at hp
    have hnc : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 := by
      rintro ⟨j, hj, -⟩; fin_cases j <;> simp [advCls] at hj
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 then pure (advDflt ℓ Pt W (.inl u), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (.inl u) bs.1, q.2))) <$> ((impl ∘ₛ P.simAdv W) (.inl u)).run bs.2)) at hp
    simp only [hnc, ↓reduceIte, support_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; rw [QueryImpl.apply_compose] at hq
    change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run bs.2) at hq
    rw [simulateQ_spec_query] at hq; exact hFit.coin_inv u bs.2 hbs q hq
  · intro _ g' x' bs _ hqx hbs p hp
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (J.enc g' x') = true ∧ bs.1 j = 0 then pure (advDflt ℓ Pt W (J.enc g' x'), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (J.enc g' x') bs.1, q.2))) <$> ((impl ∘ₛ P.simAdv W) (J.enc g' x')).run bs.2)) at hp
    split_ifs at hp with hblk
    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨hdflt g' x' hqx, hbs⟩
    · rw [support_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; rw [QueryImpl.apply_compose] at hq
      rcases g' with (o | (⟨_, h⟩ | g₀)) | r
      · exact simAdv_prim_fit_local2 P (fun oa => support_simulateQ_liftM_probComp hFit oa)
          ((fsCovAdv ℓ Pt P.C P.encT W).q_eq o.1 o.2 x') (hPrimInl o x' hqx) hbs hq
      · exact nomatch h
      · have he : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _; rw [hI.enc_eq g₀ x']; rfl
        exact simAdv_chal_fit_local2 P hFit he ((fsPadSurj ℓ Pt P.C P.encT W I hI).dec_heq (.inl (.inr (.inr g₀))) x')
          (hChal g₀ x' hqx) hbs hq
      · exact simAdv_prim_fit_local2 P (fun oa => support_simulateQ_liftM_probComp hFit oa) rfl (hPrimRest r x' hqx) hbs hq

theorem answersInSInvQ_fsCapChal_coin2 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {w : ℕ} {hw : 0 < w}
    {Q : ∀ g : (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).Tag, ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dom g).denote → Prop}
    {A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)}
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' (coinDflt ℓ Pt ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x'))))
    (himpl : ∀ g' x', Q g' x' →
      ∀ u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')),
        A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u)) :
    let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
    let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin
    AnswersInSInvQ (I := Jc) (chal ∘ₛ wireBridge Jc) Q (fun _ => 0) A (fun _ (_ : Fin 1 → ℕ) => True) := by
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  refine answersInSInvQ_comp_wireBridge (I := Jc) (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin)
    Q (fun _ => 0) A (fun _ (_ : Fin 1 → ℕ) => True) (fun _ _ _ _ _ _ => trivial) ?_
  intro _ g' x' b _ hqx _ p hp
  change p ∈ support (if ∃ j, coinCls ℓ Pt j (Jc.enc g' x') = true ∧ b j = 0 then pure (coinDflt ℓ Pt (Jc.enc g' x'), b)
    else (fun u => (u, capDec (coinCls ℓ Pt) (Jc.enc g' x') b)) <$> P.simCoin (Jc.enc g' x')) at hp
  split_ifs at hp with hblk
  · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨hdflt g' x' hqx, trivial⟩
  · rw [support_map] at hp; obtain ⟨u, hu, rfl⟩ := hp; exact ⟨himpl g' x' hqx u hu, trivial⟩

theorem guardedQueriesWithin_map_local {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → Nat} {α β : Type} (f : α → β)
    (Z : OracleComp (unifSpec + wireSpec I) α) (rem : Nat) (h : GuardedQueriesWithin I A Q wt rem Z) :
    GuardedQueriesWithin I A Q wt rem (f <$> Z) := by
  unfold GuardedQueriesWithin at h ⊢; rw [simulateQ_map, OptionT.run_map]
  exact (wireQueriesWithin_map_iff_local (Option.map f) _ rem).mpr h

theorem eval_reSampC_probComp_local {S : Sig} {O : Ops S} {I₀ : Iface S unifSpec}
    (f₀ : SampFn I₀) (hf : ∀ s x, f₀ s x =ᵈ I₀.smp.samp s x)
    (hIU : ∀ n, I₀.fwdU n = (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I₀ Γ t) (ρ : Env Γ) : (reSampC f₀ c).eval ρ =ᵈ c.eval ρ := by
  have hc : ∀ n, simulateQ (QueryImpl.id' unifSpec) (I₀.fwdU n) =ᵈ $[0..n] := fun n => by
    rw [hIU n, simulateQ_id']; exact EvalDistEq.refl _
  simpa only [simulateQ_id'] using (eval_reSampC f₀ hf c ρ).probComp (QueryImpl.id' unifSpec) hc

theorem comp_queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) : c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]

theorem evalRAMPhase_transport_chal {S : Sig} {ι' : Type} {sp : OracleSpec ι'} {J : Iface S (unifSpec + sp)} {σ : Type}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    (e : WireTransport.WireIso (wireSpec J) sp) (chal₀ : QueryImpl (unifSpec + sp) (StateT σ ProbComp))
    (hcompat : ∀ q, simulateQ (MainSecurity.unifBridge sp).toQueryImpl (e.impl q) = wireBridge J q)
    {w r : ℕ} (prog : MainSecurity.RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs_in : List Bool) :
    simulateQ (chal₀ ∘ₛ (MainSecurity.unifBridge sp).toQueryImpl)
      (MainSecurity.evalRAMPhase (spec := sp) w RAMMacros.none prog fuel snap bs_in) =
    simulateQ (chal₀ ∘ₛ wireBridge J)
      (MainSecurity.evalRAMPhase (spec := wireSpec J) w RAMMacros.none prog fuel snap bs_in) := by
  have hChalEq : (chal₀ ∘ₛ (MainSecurity.unifBridge sp).toQueryImpl) ∘ₛ e.impl = chal₀ ∘ₛ wireBridge J := funext fun q => by
    change simulateQ (chal₀ ∘ₛ (MainSecurity.unifBridge sp).toQueryImpl) (e.impl q) = _
    rw [QueryImpl.simulateQ_compose]; exact congrArg (simulateQ chal₀) (hcompat q)
  rw [WireTransport.evalRAMPhase_transport e, ← QueryImpl.simulateQ_compose, hChalEq]

private theorem phase_step_support_core {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I_mid : Iface S T} {Rt : RestQ S T} {σ : Type}
    (chal₀ : QueryImpl T (StateT σ ProbComp)) (Inv : ℕ → σ → Prop)
    (A : AnsPred (Iface.addRest I_mid Rt)) (Q : ∀ g, ((Iface.addRest I_mid Rt).dom g).denote → Prop)
    (hAnsChal : AnswersInSInvQ (chal₀ ∘ₛ wireBridge (Iface.addRest I_mid Rt)) Q (fun _ => 0) A Inv)
    {ΓD ΓS : List (Ty S)} {tD tS : Ty S}
    (cD : Comp O (Iface.addRest I_mid Rt) ΓD tD) (ρD : Env ΓD)
    (cMid : Comp O I_mid ΓS tS) (ρS : Env ΓS) (fMap : tS.denote → tD.denote)
    (hEv : cD.eval ρD = fMap <$> (Comp.inlR I_mid Rt cMid).eval ρS)
    {α γ : Type} {Rel : α → γ → Prop} (m : tD.denote → γ)
    {X : OracleComp (unifSpec + wireSpec (Iface.addRest I_mid Rt)) α}
    (hC : Coup Rel (simulateQ (liftImpl (implA _ A)) X) (simulateQ (liftImpl (implA _ A)) (m <$> wireEval cD ρD)))
    (hQFit : compQFit A Q cD ρD) {s : σ} (hs : Inv 0 s)
    {p : α × σ} (hp : p ∈ support ((simulateQ (chal₀ ∘ₛ wireBridge (Iface.addRest I_mid Rt)) X).run s)) :
    ∃ yS : tS.denote,
      m (fMap yS) ∈ gsupp (Iface.addRest I_mid Rt) A (m <$> wireEval cD ρD) ∧
      (yS, p.2) ∈ support ((simulateQ chal₀ (cMid.eval ρS)).run s) ∧ Rel p.1 (m (fMap yS)) := by
  have hQW : GuardedQueriesWithin _ A Q (fun _ => 0) 0 (m <$> wireEval cD ρD) :=
    guardedQueriesWithin_map_local m _ 0 (by have h1 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) cD ρD hQFit
                                             rwa [comp_queries_zero] at h1)
  obtain ⟨y, hgsupp, hqRaw, hRel⟩ := coup_support_of_implA_q_local A Q (fun _ => 0) 0 _ Inv hAnsChal hC hQW hs hp
  rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hqRaw
  obtain ⟨⟨yD, s₁⟩, hRawW, hEq1⟩ := hqRaw; simp only [Prod.mk.injEq] at hEq1; obtain ⟨rfl, rfl⟩ := hEq1
  rw [QueryImpl.simulateQ_compose, wireBridge_sound] at hRawW
  change (yD, p.2) ∈ support ((simulateQ chal₀ (cD.eval ρD)).run s) at hRawW
  rw [hEv, Comp.inlR_eval] at hRawW; erw [simulateQ_map, StateT.run_map] at hRawW
  rw [support_map, Set.mem_image] at hRawW
  obtain ⟨⟨yS, s₂⟩, hqS, hEq2⟩ := hRawW; simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl⟩ := hEq2
  exact ⟨yS, hgsupp, hqS, hRel⟩

theorem phase_step_adv_support {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {ιW : Type} {W : OracleSpec ιW} [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hCoin : I.fwdU = advCoin W)
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hcW : CoinUnif (advCoin W) impl) (A : AnsPred (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)))
    (Q : ∀ g' : (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).Tag, ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).dom g').denote → Prop)
    (hAnsChal : AnswersInSInvQ
      (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ wireBridge (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)))
      Q (fun _ => 0) A (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2))
    {ΓD ΓS : List (Ty (atomicSig ℓ Pt))} {tD tS : Ty (atomicSig ℓ Pt)}
    (cD : Comp (atomicFsOps ℓ Pt P.C P.encT) (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) ΓD tD) (ρD : Env ΓD)
    (cS : Comp (atomicFsOps ℓ Pt P.C P.encT) I ΓS tS) (ρS : Env ΓS) (fMap : tS.denote → tD.denote)
    (hEv : cD.eval ρD = fMap <$>
      (Comp.inlR (withOpQ (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)))
        (padRestL ℓ Pt W fsCov)
        (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f))
          (reSampC f cS))).eval ρS)
    {α γ : Type} {Rel : α → γ → Prop} (m : tD.denote → γ)
    {X : OracleComp (unifSpec + wireSpec (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))) α}
    (hC : Coup Rel (simulateQ (liftImpl (implA (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) A)) X)
      (simulateQ (liftImpl (implA (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) A)) (m <$> wireEval cD ρD)))
    (hQFit : compQFit A Q cD ρD) (qv : Fin 2 → ℕ)
    (hQB : ∀ j : Fin 2, IsQueryBoundP
      ((liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f cS)).eval ρS)
      (fun i => advCls ℓ Pt ιW j i = true) (qv j))
    {bs : (Fin 2 → ℕ) × σ} (hmb : ∀ j : Fin 2, qv j ≤ bs.1 j) (hInvS : Inv bs.2) {p : α × ((Fin 2 → ℕ) × σ)}
    (hp : p ∈ support ((simulateQ
      (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ wireBridge (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))) X).run bs)) :
    ∃ yS : tS.denote,
      m (fMap yS) ∈ gsupp (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) A (m <$> wireEval cD ρD) ∧
      (yS, p.2.2) ∈ support ((simulateQ impl (cS.eval ρS)).run bs.2) ∧
      (∀ j : Fin 2, bs.1 j - qv j ≤ p.2.1 j) ∧ Rel p.1 (m (fMap yS)) := by
  obtain ⟨yS, hgsupp, hqS, hRel⟩ := phase_step_support_core _ (fun _ bs' => Inv bs'.2) A Q hAnsChal cD ρD _ ρS fMap hEv m hC hQFit hInvS hp
  obtain ⟨hSim, hRem⟩ := support_capChalS_of_queryBound_local (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) _ qv bs.1 bs.2 hQB hmb (yS, p.2) hqS
  rw [QueryImpl.simulateQ_compose, simulateQ_liftC_eval (ansOK_fsTbl_simAdv P W (reSampI I f))] at hSim
  have hDeq : (simulateQ impl ((reSampC f cS).eval ρS)).run bs.2 =ᵈ (simulateQ impl (cS.eval ρS)).run bs.2 := by
    have hd := eval_reSampC f hf cS ρS; rw [hCoin] at hd; exact hd σ impl hcW bs.2
  rw [OracleComp.support_eq_of_evalDistEq hDeq] at hSim; exact ⟨yS, hgsupp, hSim, hRem, hRel⟩

theorem phase_step_coin_support {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
    (Q : ∀ g' : (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).Tag, ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dom g').denote → Prop)
    (hAnsChal : AnswersInSInvQ
      (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ wireBridge (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
      Q (fun _ => 0) A (fun _ (_ : Fin 1 → ℕ) => True))
    {ΓD ΓS : List (Ty (atomicSig ℓ Pt))} {tD tS : Ty (atomicSig ℓ Pt)}
    (cD : Comp (atomicFsOps ℓ Pt P.C P.encT) (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) ΓD tD) (ρD : Env ΓD)
    (cS : Comp (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) ΓS tS) (ρS : Env ΓS) (fMap : tS.denote → tD.denote)
    (hEv : cD.eval ρD = fMap <$>
      (Comp.inlR (withOpQ (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)))
        (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw) cS))).eval ρS)
    {α γ : Type} {Rel : α → γ → Prop} (m : tD.denote → γ)
    {X : OracleComp (unifSpec + wireSpec (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)) α}
    (hC : Coup Rel (simulateQ (liftImpl (implA (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) A)) X)
      (simulateQ (liftImpl (implA (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) A)) (m <$> wireEval cD ρD)))
    (hQFit : compQFit A Q cD ρD) (qv : Fin 1 → ℕ)
    (hQB : ∀ j : Fin 1, IsQueryBoundP
      ((liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
        (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)) (reSampC (fsSampFn ℓ Pt w hw) cS)).eval ρS)
      (fun i => coinCls ℓ Pt j i = true) (qv j))
    {b : Fin 1 → ℕ} (hmb : ∀ j : Fin 1, qv j ≤ b j) {p : α × (Fin 1 → ℕ)}
    (hp : p ∈ support ((simulateQ
      (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ wireBridge (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)) X).run b)) :
    ∃ yS : tS.denote,
      m (fMap yS) ∈ gsupp (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) A (m <$> wireEval cD ρD) ∧
      yS ∈ support (cS.eval ρS) ∧ (∀ j : Fin 1, b j - qv j ≤ p.2 j) ∧ Rel p.1 (m (fMap yS)) := by
  obtain ⟨yS, hgsupp, hqS, hRel⟩ := phase_step_support_core _ (fun _ _ => True) A Q hAnsChal cD ρD _ ρS fMap hEv m hC hQFit trivial hp
  obtain ⟨hSim, hRem⟩ := support_capChal_of_queryBound_local (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin _ qv b hQB hmb (yS, p.2) hqS
  rw [simulateQ_liftC_eval (ansOK_fsTbl_simCoin P (coinOnlyBaseIfaceR ℓ Pt w hw)),
    OracleComp.support_eq_of_evalDistEq (eval_reSampC_probComp_local (fsSampFn ℓ Pt w hw) (atomicSampR_deq w hw)
      (FsWireSurj.coinOnlyBaseIface_fwdU ℓ Pt) cS ρS)] at hSim
  exact ⟨yS, hgsupp, hSim, hRem, hRel⟩

section LocalFsSimWHelpers
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}

private theorem dec_cast_mem_support {S : Sig} {ι : Type} {T : OracleSpec ι} (J : Iface S T)
    {ι' : Type} {spec' : OracleSpec ι'} {A : AnsPred J} (impl : QueryImpl T (OracleComp spec'))
    {g' : J.Tag} {x' : (J.dom g').denote} {i : ι} (he : J.enc g' x' = i) {u : T i} (hu : u ∈ support (impl i))
    (h : ∀ v ∈ support (impl (J.enc g' x')), A g' x' (J.dec g' x' v)) : A g' x' (J.dec g' x' (he ▸ u)) := by
  subst he; exact h u hu

private theorem chal_cast_ansBack {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW} {α : Type}
    {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain} (he : i = .inr (.inr t))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α} {ansBack : W.Range t → α} (hdec : HEq dec ansBack)
    {y : W.Range t} {P_a : α → Prop} (hy : P_a (ansBack y)) : P_a (dec (he ▸ y)) := by
  subst he; cases hdec; exact hy

private theorem bind_eval1_eq_evalTwoStage1 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut .unit .unit out) (fuel : ℕ) {d₁ d₂ : aOut.denote}
    (hd : d₁ = d₂) (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (R.eval1 A x fuel d₁ >>= fun o => R.eval2 o.2 () fuel d₁) = evalTwoStage1 R fuel d₂ A x := by
  subst hd; unfold evalTwoStage1; exact bind_congr fun ⟨_, _⟩ => rfl

omit [BitCodec Pt] in
private theorem targetAnswersInSInvQ_fsAdv2 (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW} [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I) {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {QT : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain → Prop} {A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I)}
    (hdflt : ∀ g' x', QT ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x') →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x'))))
    (hPrim : ∀ g' x', QT ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x') →
      (∃ pq, (fsPadIface ℓ Pt P.C P.encT W I).enc g' x' = .inr (.inl pq)) →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')),
        A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' u))
    (hChal : ∀ g₀ x', QT (.inr (.inr (hI.toQ g₀ x'))) →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop} (hFit : ImplWFit WFit impl Inv) :
    let J := fsPadIface ℓ Pt P.C P.encT W I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    TargetAnswersInSInvQ chal QT (fun _ => 0) (encAnsPred J A) (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let J := fsPadIface ℓ Pt P.C P.encT W I; dsimp only; intro _ i bs _ hqi hbs p hp
  change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j i = true ∧ bs.1 j = 0 then pure (advDflt ℓ Pt W i, bs)
    else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) i bs.1, q.2))) <$> ((impl ∘ₛ P.simAdv W) i).run bs.2)) at hp
  split_ifs at hp with hblk
  · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact ⟨fun g' x' he => by subst he; exact hdflt g' x' hqi, hbs⟩
  · rw [support_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; rw [QueryImpl.apply_compose] at hq
    rcases i with n | (pq | t)
    · change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl n)))).run bs.2) at hq
      rw [simulateQ_spec_query] at hq
      exact ⟨fun g' x' he => (by rw [(fsPadSurj ℓ Pt P.C P.encT W I hI).enc_eq g' x'] at he; cases he), hFit.coin_inv n bs.2 hbs q hq⟩
    · have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl; rw [hsim] at hq
      obtain ⟨hq1, hq2⟩ := support_simulateQ_liftM_probComp hFit (P.impl pq) bs.2 hbs q hq
      exact ⟨fun g' x' he => dec_cast_mem_support J (P.simAdv W) he (by rwa [hsim]) (hPrim g' x' (he.symm ▸ hqi) ⟨pq, he⟩), hq2⟩
    · have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
      rw [hsim, simulateQ_spec_query] at hq; obtain ⟨hwf, hinv⟩ := hFit.chal_fit t bs.2 hbs q hq
      refine ⟨fun g' x' he => ?_, hinv⟩
      rcases g' with (o | (⟨_, h⟩ | g₀)) | r
      · change ((fsTblAdv ℓ Pt P.C P.encT W o.1).get o.2).q x' = .inr (.inr t) at he
        rw [(fsCovAdv ℓ Pt P.C P.encT W).q_eq o.1 o.2 x'] at he; cases he
      · exact nomatch h
      · have he0 : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _; rw [hI.enc_eq g₀ x']; rfl
        have ht : hI.toQ g₀ x' = t := by rw [he0] at he; injection he with he'; injection he'
        subst ht; exact chal_cast_ansBack he ((fsPadSurj ℓ Pt P.C P.encT W I hI).dec_heq (.inl (.inr (.inr g₀))) x') (hChal g₀ x' hqi q.1 hwf)
      · change (.inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x'⟩) : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) = .inr (.inr t) at he; cases he

private theorem reSampR2_guard_chDone_zero {Pr : Prop} [Decidable Pr]
    {S : Sig} {O : Ops S} {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} {f : SampFn I} {E : TEmbed T T'} {tbl : OpQTbl O T'} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : ReductionDsl.Expr O [] aIn) (dR : ReductionDsl.Expr O [] Cd.R)
    (dCh : ReductionDsl.Expr O [] ch) (dOut : ReductionDsl.Expr O [] out)
    (wt : (withOpQ (reSampI I f) E tbl (noStbl (reSampI I f))).Tag → ℕ)
    (h1 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f R.chDone)).queries wt (fun _ => 0) = 0)
    (h2 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampC f (dummyTwoStageRed (I := I) (C := Cd) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
        dAIn dR dCh dOut).chDone)).queries wt (fun _ => 0) = 0) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampR2 f (guardTwoStageRed Pr R dAIn dR dCh dOut)).chDone).queries wt (fun _ => 0) = 0 := by
  by_cases hP : Pr
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut = R by simp [guardTwoStageRed, hP]]; exact h1
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut = dummyTwoStageRed dAIn dR dCh dOut by simp [guardTwoStageRed, hP]]; exact h2

theorem reSampR_totalQueries_le {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} (I : Iface S T) (f : SampFn I)
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out)
    {q B : Nat} (h : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ B) :
    (reSampR f R).totalQueries (fun _ => 1) (fun _ => 0) q ≤ B := (totalQueries_reSampR f R (fun _ => 1) (fun _ => 0) q).trans_le h

theorem reSampR_totalCost_le {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} (I : Iface S T) (f : SampFn I)
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out)
    {q B : Nat} (h : R.totalCost q ≤ B) : (reSampR f R).totalCost q ≤ B := (totalCost_reSampR f R q).trans_le h

private theorem reSampR2_totalQueries_le {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} (I : Iface S T) (f : SampFn I)
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {q B : Nat} (h : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ B) :
    (reSampR2 f R).totalQueries (fun _ => 1) (fun _ => 0) q ≤ B := (totalQueries_reSampR2 f R (fun _ => 1) (fun _ => 0) q).trans_le h

theorem reSampR2_totalCost_le {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} (I : Iface S T) (f : SampFn I)
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {q B : Nat} (h : R.totalCost q ≤ B) : (reSampR2 f R).totalCost q ≤ B := (totalCost_reSampR2 f R q).trans_le h

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
theorem prgRedZeroR_chDone_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey} {w : ℕ} {hw : 0 < w} (qR m : ℕ) (wt) :
    (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw) ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedZero m)).chDone).queries
      wt (fun _ => 0) = 0 := reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
theorem prgRedAuthR_chDone_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey} {w : ℕ} {hw : 0 < w} (qR m : ℕ) (wt) :
    (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw) ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedAuth m)).chDone).queries
      wt (fun _ => 0) = 0 := reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
theorem multiRedR_chDone_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey} {w : ℕ} {hw : 0 < w} (qR : ℕ) (la : Bool) (wt) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw) ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRed la)).chDone).queries
      wt (fun _ => 0) = 0 := reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
theorem multiRedAuthR_chDone_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey} {w : ℕ} {hw : 0 < w} (qR : ℕ) (la : Bool) (wt) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw) ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRedAuth la)).chDone).queries
      wt (fun _ => 0) = 0 := reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem liftRestRed2_advCls_bound {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {P : SessPrimArgs ℓ Pt} {qOut cc qF : ℕ}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit .bool}
    (X : OracleComp (unifSpec + G) Bool)
    (h : ∀ j, IsQueryBoundP (evalTwoStage1
        (liftRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl I) R) qF false (fun _ => X) ())
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j)) :
    ∀ j, IsQueryBoundP ((fsLiftRest2 ℓ Pt P.C P.encT W I R).eval1 (fun _ => X) () qF false >>= fun o =>
        (fsLiftRest2 ℓ Pt P.C P.encT W I R).eval2 o.2 () qF false)
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j) := fun j => by
  simpa only [evalTwoStage1, fsLiftRest2, LiftCompileJ.liftRestRed2, inlRed2_eval1, inlRed2_eval2] using h j

private theorem twoStage_run_tGuard_eq {S : Sig} {O : Ops S} {ι' κ : Type} {sp : OracleSpec ι'}
    {J : Iface S (unifSpec + sp)} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn : Ty S}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    {B w qF : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    {E : Compile.ExprCompile.ExtCode O} {EC : Compile.CompCompile.ExtCodeC O J}
    (RD_lift : TwoStageCostedReduction O J G Cd rIn .unit .bool .unit .unit .bool)
    (rc : Compile.CompileRed2.RedCode2)
    (ws : TwoStageWireSpec G sp sp (unifSpec + sp) rIn.denote Unit Unit Unit Bool Bool)
    (hIso : WireTransport.WireIso (wireSpec J) sp)
    (hCompat : ∀ q, simulateQ ws.bridge₁.toQueryImpl (hIso.impl q) = (wireBridgeT J).toQueryImpl q)
    (hBrEq : ws.bridge₂ = ws.bridge₁) (hDef : ws.cAOut.defaultVal = false)
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → RD_lift.σ.denote → Prop}
    {InvP : G.Domain → RAMSnapshot numRegs → RD_lift.π.denote → RD_lift.σ.denote → Prop}
    {Reach1 Reach2 : ℕ → RD_lift.σ.denote → Prop}
    {ReachP : G.Domain → RD_lift.π.denote → RD_lift.σ.denote → Prop}
    {xIn : rIn.denote}
    (hh : RedHoles2NYBT B w RAMMacros.none enc A Q_in (fun _ => True) E EC RD_lift rc
      (ws.withBridges (wireBridgeT J) (wireBridgeT J)) Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF xIn)
    (hB : 28 ≤ B) (hwB : 23 * w + 30 ≤ 128 * B)
    {X : OracleComp (unifSpec + G) Bool} (hG : AllGameQueries Q_in X)
    {QT : (unifSpec + sp).Domain → Prop}
    (hQTD : AllTargetQueries QT (RD_lift.eval1 (fun _ => X) xIn qF false >>= fun o => RD_lift.eval2 o.2 () qF false))
    {σ : Type} (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) (Inv : ℕ → σ → Prop)
    (hTargAns : TargetAnswersInSInvQ chal QT (fun _ => 0) (encAnsPred J A) Inv)
    {s₀ : σ} (hs₀ : Inv 0 s₀) :
    let Rram := compileRed2B B w E EC RD_lift rc
    (simulateQ chal (Rram.eval1 w RAMMacros.none ws (fun _ => X) xIn qF >>= fun o =>
        Rram.eval2 w RAMMacros.none ws o.2 () qF)).run s₀ =
      (simulateQ chal (RD_lift.eval1 (fun _ => X) xIn qF false >>= fun o =>
        RD_lift.eval2 o.2 () qF false)).run s₀ := by
  intro Rram
  have h1 := eval1_transport hIso (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := Rram) (wd := w)
    (M := RAMMacros.none) (w := ws) hCompat (fun _ => X) xIn qF
  have h2 := fun mid y => eval2_transport hIso (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := Rram) (wd := w)
    (M := RAMMacros.none) (w := ws) (hBrEq ▸ hCompat) mid y qF
  have hGuard0 := compileRed2B_bind_eq_optNYT RD_lift rc (ws.withBridges (wireBridgeT J) (wireBridgeT J))
    Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF xIn hh hB hwB (wireBridgeT_toQueryImpl J) (wireBridgeT_toQueryImpl J)
    (tGuard (unifSpec + sp) (encAnsPred J A)) (FsSimW.answersInOpt_tGuard_encAnsPred J A)
    (fun _ => X) (fun _ => hG) (fun _ => pure ()) (fun _ _ _ => trivial)
  simp only [pure_bind] at hGuard0
  rw [show (ws.withBridges (wireBridgeT J) (wireBridgeT J)).cAOut.defaultVal = false from hDef] at hGuard0
  simp only [h1, h2]
  exact tGuard_elim_stateful chal QT (fun _ => 0) (encAnsPred J A) Inv 0 hTargAns false hGuard0
    (targetQueriesWithin_tGuard_of_all QT (encAnsPred J A) _ hQTD) s₀ hs₀

end LocalFsSimWHelpers

structure DynFsAdv1SimW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt)
    {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (idA idB : IdentityKey) (w qF qOut cc : ℕ)
    (cd : FsAdv1Code ℓ Pt P.C P.encT W I)
    (RD : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd (dynInTy .unit) .unit .bool .bool)
    (RS : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  eval_eq : ∀ Adv,
    (fsLiftRest1 ℓ Pt P.C P.encT W I RD).eval Adv ((idA, idB), ()) =
      (fsLiftRest1 ℓ Pt P.C P.encT W I RS).eval Adv ()
  sim : ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I))
      (Q_in : G.Domain → Prop)
      (Q : ∀ g' : (fsPadIface ℓ Pt P.C P.encT W I).Tag,
        ((fsPadIface ℓ Pt P.C P.encT W I).dom g').denote → Prop)
      (InvN : ℕ → RAMSnapshot numRegs → RD.σ.denote → Prop)
      (Reach : ℕ → RD.σ.denote → Prop),
    @FsSimW.RedHolesRBG _ _ _ _ (fsPadIface ℓ Pt P.C P.encT W I) _ G Cd (dynInTy .unit) .unit
      .bool .bool (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in cd.E cd.EC (fsLiftRest1 ℓ Pt P.C P.encT W I RD)
      cd.rc ((advWire ℓ Pt W g ((defaultIdKey, defaultIdKey), ()) ()).withBridge
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W I)))
      InvN Reach ((idA, idB), ()) qF ∧
    compQFit A Q (fsLiftRest1 ℓ Pt P.C P.encT W I RD).init (.cons ((idA, idB), ()) .nil) ∧
    (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
      compQFit A Q (fsLiftRest1 ℓ Pt P.C P.encT W I RD).handle
        (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ n s b, n ≤ qF → Reach n s →
      compQFit A Q (fsLiftRest1 ℓ Pt P.C P.encT W I RD).finish (.cons s (.cons b .nil))) ∧
    (∀ g' x', Q g' x' →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')))) ∧
    (∀ o x', Q (.inl (.inl o)) x' →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inl (.inl o)) x')),
        A (.inl (.inl o)) x' ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inl (.inl o)) x' u)) ∧
    (∀ r x', Q (.inr r) x' →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inr r) x')),
        A (.inr r) x' ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inr r) x' u)) ∧
    (∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y)) ∧
    (∀ X, K_in X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X ∧
      ∀ j, IsQueryBoundP
        ((liftRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl I)
            RS).eval (fun _ => X) ())
        (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j))

theorem DynFsAdv1SimW.advEqW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop} {idA idB : IdentityKey} {w qF qOut cc : ℕ}
    {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    {RD : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd (dynInTy .unit) .unit .bool .bool}
    {RS : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (hs : DynFsAdv1SimW P WFit hI g K_in idA idB w qF qOut cc cd (reSampR f RD) (reSampR f RS))
    {X : OracleComp (unifSpec + G) Bool} (hX : K_in X) :
    AdvEqW WFit
      (runAdv P W g ((defaultIdKey, defaultIdKey), ()) () w qF qOut cc
        (cd.compile ℓ Pt P.C P.encT w (reSampR f RD)) (fun _ => X) ((idA, idB), ()))
      (RS.eval (fun _ => X) ()) := by
  let J := fsPadIface ℓ Pt P.C P.encT W (reSampI I f)
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
  let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
  obtain ⟨hB, hwB, hEvalEq, enc, A, Q_in, Q, InvN, Reach, hh, hQi, hQs, hQf, hdflt, hPrimInl, hPrimRest, hChal, hK⟩ := hs
  obtain ⟨hQ, hG, hY⟩ := hK X hX
  let RD_lift : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) J G Cd (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f RD)
  let RS_lift : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) J G Cd .unit .unit .bool .bool :=
    fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f RS)
  have hEvalEq' : RD_lift.eval (fun _ => X) xU = RS_lift.eval (fun _ => X) () := hEvalEq (fun _ => X)
  have hXwire := compileJ_eval_wire (J := J) (B := cd.B) (w := w) (M := RAMMacros.none) (E := cd.E) (EC := cd.EC)
    RD_lift cd.rc (WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI))
    (advWire ℓ Pt W g dU ()) (pad_bridgeCompat hI hIU) (fun _ => X) xU qF
  have hRS_eval1 : RS_lift.eval (fun _ => X) () =
      (liftRed (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampR f RS)).eval (fun _ => X) () :=
    liftRestRed_eval (I := reSampI I f) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := fsTblAdv ℓ Pt P.C P.encT W) (stbl := noStbl (reSampI I f)) (Rt := padRestL ℓ Pt W fsCov) (reSampR f RS) (fun _ => X) ()
  have hcap_dsl := capQ_eq_self (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W) (RD_lift.eval (fun _ => X) xU)
    fun j => by rw [hEvalEq', hRS_eval1]; exact hY j
  have hsim_dsl : simulateQ (P.simAdv W) (RD_lift.eval (fun _ => X) xU) = (reSampR f RS).eval (fun _ => X) () := by
    rw [hEvalEq']; exact (congrArg (simulateQ (P.simAdv W)) hRS_eval1).trans
      (simulateQ_liftRed_eval (ansOK_fsTbl_simAdv P W (reSampI I f)) (reSampR f RS) (fun _ => X) ())
  have hdeq : AdvEqW WFit ((reSampR f RS).eval (fun _ => X) ()) (RS.eval (fun _ => X) ()) :=
    AdvEq.toAdvEqW (by unfold AdvEq; rw [← hCoin]; exact eval_reSampR f hf RS (fun _ => X) ())
  intro σ impl Inv hc hFit s₀ hs₀
  have hCore := compileRedB_eval_eqR_stateful_q_gen RD_lift cd.rc _ InvN Reach xU qF 0 Q
    (fun _ => 0) (fun _ => 0) hh hB hwB (wireBridgeT_toQueryImpl J) hQi hQs hQf
    (by simp [CostedReduction.totalQueries, comp_queries_zero]) (fun _ => X) (fun _ => hQ) (fun _ => hG)
    (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)) (fun _ bs => Inv bs.2)
    (answersInSInvQ_fsCapChalS_adv2 P hI hIU hdflt hPrimInl hPrimRest hChal hFit) (![qOut, cc], s₀) hs₀
  have hstep : (simulateQ impl (runAdv P W g dU () w qF qOut cc (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xU)).run s₀ =
      (simulateQ impl ((reSampR f RS).eval (fun _ => X) ())).run s₀ := by
    unfold runAdv; rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ, hXwire]
    exact (congrArg ((fun p => (p.1, p.2.2)) <$> ·) hCore).trans (by rw [← run_simulateQ_capQ, hcap_dsl, QueryImpl.simulateQ_compose, hsim_dsl])
  change (simulateQ impl (runAdv P W g dU () w qF qOut cc (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xU)).run s₀ =ᵈ _
  rw [hstep]; exact hdeq σ impl Inv hc hFit s₀ hs₀

theorem dynFsAdv2_advEqW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {idA idB : IdentityKey} {w qF qOut cc : ℕ} {cd : FsAdv2Code ℓ Pt P.C P.encT W (reSampI I f)}
    {RD : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd (dynInTy .unit) .unit .bool .unit .unit .bool}
    {RS : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit .bool}
    (hπD : RD.π = .unit) (hπS : RS.π = .unit) (proj : RS.σ.denote → RD.σ.denote)
    (hInitEv : (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).init.eval (.cons ((idA, idB), ()) .nil) =
      (fun p => (p.1, proj p.2)) <$> (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).init.eval (.cons () .nil))
    (hPreEv : ∀ s qv, (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).handlePre.eval (.cons (proj s) (.cons qv .nil)) =
      (fun o : (Cd.R.denote × RS.σ.denote) ⊕ (Unit × RS.π.denote × RS.σ.denote) =>
        match o with | .inl (r, s') => .inl (r, proj s') | .inr (c, pv, s') => .inr (c, (hπD.trans hπS.symm) ▸ pv, proj s')) <$>
        (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).handlePre.eval (.cons s (.cons qv .nil)))
    (hCDEv : ∀ s b, (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).chDone.eval (.cons (proj s) (.cons b .nil)) =
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).chDone.eval (.cons s (.cons b .nil)))
    (hResEv : ∀ s (pv : RS.π.denote) y,
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).resume.eval (.cons (proj s) (.cons ((hπD.trans hπS.symm) ▸ pv) (.cons y .nil))) =
      (fun p => (p.1, proj p.2)) <$> (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).resume.eval (.cons s (.cons pv (.cons y .nil))))
    (hPostEv : ∀ s qv, (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).handlePost.eval (.cons (proj s) (.cons qv .nil)) =
      (fun p => (p.1, proj p.2)) <$> (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).handlePost.eval (.cons s (.cons qv .nil)))
    (hFinEv : ∀ s b y, (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).finish.eval (.cons (proj s) (.cons b (.cons y .nil))) =
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)).finish.eval (.cons s (.cons b (.cons y .nil))))
    (hB : 28 ≤ cd.B) (hwB : 23 * w + 30 ≤ 128 * cd.B)
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))} {Q_in : G.Domain → Prop}
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).σ.denote → Prop}
    {InvP : G.Domain → RAMSnapshot numRegs → (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).π.denote →
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).σ.denote → Prop}
    {Reach1 Reach2 : ℕ → (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).σ.denote → Prop}
    {ReachP : G.Domain → (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).π.denote →
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)).σ.denote → Prop}
    (hh : @FsSimW.RedHoles2NYBT _ _ _ _ (fsPadIface ℓ Pt P.C P.encT W (reSampI I f)) _ G Cd
      (dynInTy .unit) .unit .bool .unit .unit .bool
      (fsPadSurj ℓ Pt P.C P.encT W (reSampI I f) hI).domCodec (fsPadSurj ℓ Pt P.C P.encT W (reSampI I f) hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in (fun _ => True) cd.E cd.EC
      (fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)) cd.rc
      ((advWire2 ℓ Pt W g ((defaultIdKey, defaultIdKey), ()) ()).withBridges
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))) (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W (reSampI I f))))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF ((idA, idB), ()))
    (hdflt : ∀ g' x', g'.isLeft = true →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).dec g' x' (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).enc g' x'))))
    (hPrimInl : ∀ o x', ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).enc (.inl (.inl o)) x')),
      A (.inl (.inl o)) x' ((fsPadIface ℓ Pt P.C P.encT W (reSampI I f)).dec (.inl (.inl o)) x' u))
    (hChal : ∀ g₀ x', ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {X : OracleComp (unifSpec + G) Bool} (hG : AllGameQueries Q_in X)
    (hChDone0 : ∀ wt', (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f RS.chDone)).queries wt' (fun _ => 0) = 0)
    (hPost0 : ∀ wt', (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f RS.handlePost)).queries wt' (fun _ => 0) = 0)
    (hqOut : RS.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut) (hcc : RS.totalCost qF ≤ cc) :
    AdvEqW WFit
      (runAdv2 P W g ((defaultIdKey, defaultIdKey), ()) () w qF qOut cc
        (cd.compile ℓ Pt P.C P.encT w (reSampR2 f RD)) (fun _ => X) ((idA, idB), ()))
      (CryptoVerification.LibsignalSession.evalTwoStage1 RS qF false (fun _ => X) ()) := by
  let J := fsPadIface ℓ Pt P.C P.encT W (reSampI I f)
  let QT : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain → Prop := fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  let dU : (IdentityKey × IdentityKey) × Unit := ((defaultIdKey, defaultIdKey), ())
  let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
  let RD_lift : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) J G Cd (dynInTy .unit) .unit .bool .unit .unit .bool :=
    fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RD)
  let RS_lift : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) J G Cd .unit .unit .bool .unit .unit .bool :=
    fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f RS)
  have hUnitSub : ∀ a b : RD.π.denote, a = b := by rw [hπD]; intro ⟨⟩ ⟨⟩; rfl
  have hRunEq' : (RD_lift.eval1 (fun _ => X) xU qF false >>= fun o => RD_lift.eval2 o.2 () qF false) =
      (RS_lift.eval1 (fun _ => X) () qF false >>= fun o => RS_lift.eval2 o.2 () qF false) :=
    twoStageRed_run_of_phase_map RD_lift RS_lift (hπD.trans hπS.symm) proj xU () hInitEv
      (fun s qv => (hPreEv s qv).trans (congrArg (· <$> _) (funext fun o => by
        rcases o with ⟨r, s'⟩ | ⟨c, pv, s'⟩
        · rfl
        · exact congrArg (fun x => Sum.inr (c, x, proj s')) (hUnitSub _ _))))
      hCDEv (fun s pv y => (congrArg (fun x => RD_lift.resume.eval (.cons (proj s) (.cons x (.cons y .nil)))) (hUnitSub _ _)).trans (hResEv s pv y))
      hPostEv hFinEv (fun _ => X) () qF qF false
  have hQTD : AllTargetQueries QT (RD_lift.eval1 (fun _ => X) xU qF false >>= fun o => RD_lift.eval2 o.2 () qF false) := by
    rw [hRunEq']; exact allTargetQueries_fsLiftRest2_isLeft (I := reSampI I f) (show ∀ u, (reSampI I f).fwdU u = _ from hIU) (reSampR2 f RS) X qF
  have hY := liftRestRed2_advCls_bound X (liftRed2_advCls_queryBound (I := reSampI I f) _
    (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W)
    (show ∀ u, (reSampI I f).fwdU u = _ from hIU) (reSampR2 f RS) hChDone0 hPost0
    (reSampR2_totalQueries_le I f RS hqOut) (reSampR2_totalCost_le I f RS hcc) (fun _ => X) ())
  have hPrim' : ∀ g' x', QT (J.enc g' x') → (∃ pq, J.enc g' x' = .inr (.inl pq)) →
      ∀ u ∈ support (P.simAdv W (J.enc g' x')), A g' x' (J.dec g' x' u) := fun g' x' hq hpq u hu => by
    have hLeft := hq g' x' rfl
    rcases g' with (o | (⟨_, hs⟩ | g₀)) | r
    · exact hPrimInl o x' u hu
    · exact nomatch hs
    · obtain ⟨pq, heq⟩ := hpq
      have he : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
        change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb ((reSampI I f).enc g₀ x') = _; rw [hI.enc_eq g₀ x']; rfl
      rw [he] at heq; cases heq
    · exact Bool.noConfusion hLeft
  let hIso := WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI)
  have hCompat : ∀ q, simulateQ (advWire2 ℓ Pt W g dU ()).bridge₁.toQueryImpl (hIso.impl q) = (wireBridgeT J).toQueryImpl q := fun q => by
    dsimp only [advWire2, hIso]; rw [pad_bridgeCompat (c := fsCovAdv ℓ Pt P.C P.encT W) hI hIU q, wireBridgeT_toQueryImpl]
  have hcap_dsl := capQ_eq_self (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W)
    (RD_lift.eval1 (fun _ => X) xU qF false >>= fun o => RD_lift.eval2 o.2 () qF false)
    fun j => by rw [hRunEq']; exact hY j
  have hsim_dsl : simulateQ (P.simAdv W) (RD_lift.eval1 (fun _ => X) xU qF false >>= fun o => RD_lift.eval2 o.2 () qF false) =
      evalTwoStage1 (reSampR2 f RS) qF false (fun _ => X) () := by
    rw [hRunEq']
    exact (simulateQ_liftRestRed2_run (ansOK_fsTbl_simAdv P W (reSampI I f)) (reSampR2 f RS) (fun _ => X) () qF qF () false).trans
      (bind_eval1_eq_evalTwoStage1 _ qF rfl _ _)
  have hdeq : AdvEqW WFit (evalTwoStage1 (reSampR2 f RS) qF false (fun _ => X) ()) (evalTwoStage1 RS qF false (fun _ => X) ()) :=
    AdvEq.toAdvEqW (by unfold AdvEq; rw [← hCoin]; exact evalTwoStage1_reSampR2 f hf RS qF false (fun _ => X) ())
  intro σ impl Inv hc hFit s₀ hs₀
  have hCore := twoStage_run_tGuard_eq RD_lift cd.rc (advWire2 ℓ Pt W g dU ()) hIso hCompat rfl rfl hh hB hwB hG hQTD
    (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)) (fun _ bs => Inv bs.2)
    (targetAnswersInSInvQ_fsAdv2 P hI (fun g' x' hq => hdflt g' x' (hq g' x' rfl)) hPrim' (fun g₀ x' _ y hwf => hChal g₀ x' y hwf) hFit)
    (s₀ := (![qOut, cc], s₀)) hs₀
  have hstep : (simulateQ impl (runAdv2 P W g dU () w qF qOut cc (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xU)).run s₀ =
      (simulateQ impl (evalTwoStage1 (reSampR2 f RS) qF false (fun _ => X) ())).run s₀ := by
    unfold runAdv2; rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ]
    exact (congrArg ((fun p => (p.1, p.2.2)) <$> ·) hCore).trans (by rw [← run_simulateQ_capQ, hcap_dsl, QueryImpl.simulateQ_compose, hsim_dsl])
  change (simulateQ impl (runAdv2 P W g dU () w qF qOut cc (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xU)).run s₀ =ᵈ _
  rw [hstep]; exact hdeq σ impl Inv hc hFit s₀ hs₀

theorem dynFsCoin2_prgEq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {κ : Type} {G : OracleSpec κ} {g : GameWireCodec G}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {idA idB : IdentityKey} {w : ℕ} {hw : 0 < w} {qF cc : ℕ}
    {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {RD : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool}
    {RS : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (hB : 28 ≤ cd.B) (hwB : 23 * w + 30 ≤ 128 * cd.B)
    (hRunEq : ∀ Adv rc,
      ((fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).eval1 Adv ((idA, idB), rc) qF false >>=
        fun o => (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).eval2 o.2 () qF false) =
      ((fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)).eval1 Adv rc qF false >>=
        fun o => (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)).eval2 o.2 () qF false))
    {Q_in : G.Domain → Prop} {X : OracleComp (unifSpec + G) Bool} (hG : AllGameQueries Q_in X)
    (hSim : ∀ rc : BitVec 256 × BitVec 256,
      ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
        (A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)) (QT : (unifSpec + sessPrimSpec ℓ Pt).Domain → Prop)
        (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).σ.denote → Prop)
        (InvP : G.Domain → RAMSnapshot numRegs → (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).π.denote →
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).σ.denote → Prop)
        (Reach1 Reach2 : ℕ → (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).σ.denote → Prop)
        (ReachP : G.Domain → (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).π.denote →
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)).σ.denote → Prop),
        @FsSimW.RedHoles2NYBT _ _ _ _ (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) _ G Cd
          (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool
          (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
          cd.B w RAMMacros.none enc A Q_in (fun _ => True) cd.E cd.EC
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)) cd.rc
          ((coinWire2 ℓ Pt g ((defaultIdKey, defaultIdKey), rc) ()).withBridges
            (wireBridgeT (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)) (wireBridgeT (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)))
          Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF ((idA, idB), rc) ∧
        (∀ g' x', QT ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x') →
          A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' (coinDflt ℓ Pt ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')))) ∧
        (∀ g' x', QT ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x') →
          ∀ u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')),
            A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u)) ∧
        AllTargetQueries QT
          ((fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)).eval1 (fun _ => X) rc qF false >>= fun o =>
            (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)).eval2 o.2 () qF false) ∧
        ∀ j, IsQueryBoundP (CryptoVerification.LibsignalSession.evalTwoStage1
            (Computational.Proofs.ReductionDsl.OpQuery.liftRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
              (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)) (reSampR2 (fsSampFn ℓ Pt w hw) RS))
            qF false (fun _ => X) rc) (fun i => coinCls ℓ Pt j i = true) (![cc] j)) :
    PrgEq
      (fun rc => runCoin2 P g ((defaultIdKey, defaultIdKey), rc) () w qF cc
        (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw) RD)) (fun _ => X) ((idA, idB), rc))
      (fun rc => CryptoVerification.LibsignalSession.evalTwoStage1 RS qF false (fun _ => X) rc) := by
  intro rc
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  let _ := (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)).domCodec
  let _ := (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)).pairCodec
  let dRC : (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256) := ((defaultIdKey, defaultIdKey), rc)
  let xRC : (dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)).denote := ((idA, idB), rc)
  obtain ⟨enc, A, QT, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hh, hdflt, himpl, hQT, hY⟩ := hSim rc
  let RD_lift : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) Jc G Cd (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool :=
    fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RD)
  let RS_lift : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) Jc G Cd (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
    fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) RS)
  have hRunEq' : (RD_lift.eval1 (fun _ => X) xRC qF false >>= fun o => RD_lift.eval2 o.2 () qF false) =
      (RS_lift.eval1 (fun _ => X) rc qF false >>= fun o => RS_lift.eval2 o.2 () qF false) := hRunEq (fun _ => X) rc
  let hIso := WireIso.ofBij (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw))
  have hCompat : ∀ q, simulateQ (coinWire2 ℓ Pt g dRC ()).bridge₁.toQueryImpl (hIso.impl q) = (wireBridgeT Jc).toQueryImpl q := fun q => by
    dsimp only [coinWire2, hIso]
    rw [coin_bridgeCompat (c := fsCovCoin ℓ Pt P.C P.encT) (I := coinOnlyBaseIfaceR ℓ Pt w hw) (FsWireSurj.coinOnlyBaseIface_fwdU ℓ Pt) q, wireBridgeT_toQueryImpl]
  let RS_mid := liftRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
    (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)) (reSampR2 (fsSampFn ℓ Pt w hw) RS)
  have hRS_eval : (RS_lift.eval1 (fun _ => X) rc qF false >>= fun o => RS_lift.eval2 o.2 () qF false) = evalTwoStage1 RS_mid qF false (fun _ => X) rc :=
    (congrArg₂ Bind.bind (inlRed2_eval1 (Rt := padRestC ℓ Pt fsCov) RS_mid (fun _ => X) rc qF false)
      (funext fun o => inlRed2_eval2 (Rt := padRestC ℓ Pt fsCov) RS_mid o.2 () qF false)).trans (bind_eval1_eq_evalTwoStage1 _ qF rfl _ _)
  have hcap_dsl := capQ_eq_self (coinCls ℓ Pt) ![cc] (coinDflt ℓ Pt)
    (RD_lift.eval1 (fun _ => X) xRC qF false >>= fun o => RD_lift.eval2 o.2 () qF false)
    fun j => by rw [hRunEq', hRS_eval]; exact hY j
  have hsim_coin : simulateQ P.simCoin (RD_lift.eval1 (fun _ => X) xRC qF false >>= fun o => RD_lift.eval2 o.2 () qF false) =
      evalTwoStage1 (reSampR2 (fsSampFn ℓ Pt w hw) RS) qF false (fun _ => X) rc := by
    rw [hRunEq']
    exact (simulateQ_liftRestRed2_run (ansOK_fsTbl_simCoin P (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw) RS) (fun _ => X) rc qF qF () false).trans (bind_eval1_eq_evalTwoStage1 _ qF rfl _ _)
  have hTargAns : TargetAnswersInSInvQ (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin)
      QT (fun _ => 0) (encAnsPred Jc A) (fun _ (_ : Fin 1 → ℕ) => True) := by
    intro _ i b _ hqi _ p hp
    change p ∈ support (if ∃ j, coinCls ℓ Pt j i = true ∧ b j = 0 then pure (coinDflt ℓ Pt i, b)
      else (fun u => (u, capDec (coinCls ℓ Pt) i b)) <$> P.simCoin i) at hp
    split_ifs at hp with hblk
    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨fun g' x' he => by subst he; exact hdflt g' x' hqi, trivial⟩
    · rw [support_map] at hp; obtain ⟨u, hu, rfl⟩ := hp; exact ⟨fun g' x' he => by subst he; exact himpl g' x' hqi u hu, trivial⟩
  have hCore := twoStage_run_tGuard_eq RD_lift cd.rc (coinWire2 ℓ Pt g dRC ()) hIso hCompat rfl rfl hh hB hwB hG
    (hRunEq'.symm ▸ hQT) (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin) (fun _ _ => True) hTargAns (s₀ := ![cc]) trivial
  have hrun_eq : runCoin2 P g dRC () w qF cc (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xRC =
      evalTwoStage1 (reSampR2 (fsSampFn ℓ Pt w hw) RS) qF false (fun _ => X) rc := by
    unfold runCoin2; rw [simulateQ_capQ, StateT.run'_eq]
    exact (congrArg (Prod.fst <$> ·) hCore).trans (by rw [← StateT.run'_eq, ← simulateQ_capQ, hcap_dsl, hsim_coin])
  change runCoin2 P g dRC () w qF cc (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xRC =ᵈ _
  rw [hrun_eq]
  exact evalTwoStage1_reSampR2_coin (fsSampFn ℓ Pt w hw) (atomicSampR_deq w hw) (FsWireSurj.coinOnlyBaseIface_fwdU ℓ Pt) RS qF false (fun _ => X) rc

/-! ### §2B.5c. Zero-Private-Access Dynamic RAM Congruence (`DynRam*CongrOK`) & `prependConstIds*` Transfer -/

@[expose] def DynRamAdv1CongrOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιG ιW : Type} (P : SessPrimArgs ℓ Pt)
    (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop) {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (g : GameWireCodec G) (idA idB : IdentityKey) (w qF qOut cc : ℕ)
    (R_ram : MainSecurity.OracleRAMTransducer) : Prop :=
  ∀ {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
      (MainSecurity.unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    ∃ LInv : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop,
      (∀ fuel snap b s u q, LInv fuel snap (b, s) → q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv fuel snap (b, q.2)) ∧
      (∀ s₀, Inv s₀ → ∀ p ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
            R_ram.initP R_ram.tInit (RAMSnapshot.empty R_ram.r) (BitCodec.encode ((idA, idB), ())))).run (![qOut, cc], s₀)),
          LInv qF p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
            R_ram.handleP (MainSecurity.stepFuel w R_ram.tStep R_ram.tStepK g t) snap (g.encQ t))).run bs),
          WF_in t (g.decR t p.1.1) ∧ LInv fuel' p.1.2 p.2)

@[expose] def DynRamAdv2CongrOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιG ιW : Type} (P : SessPrimArgs ℓ Pt)
    (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop) {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (g : GameWireCodec G) (idA idB : IdentityKey) (w qF qOut cc : ℕ)
    (R_ram : MainSecurity.TwoStageRAMTransducer) : Prop :=
  ∀ {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
      (MainSecurity.unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    ∃ (LInv1 LInv2 : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop),
      (∀ fuel snap b s u q, LInv1 fuel snap (b, s) → q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv1 fuel snap (b, q.2)) ∧
      (∀ fuel snap b s u q, LInv2 fuel snap (b, s) → q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv2 fuel snap (b, q.2)) ∧
      (∀ s₀, Inv s₀ → ∀ p ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
            R_ram.initP R_ram.tInit (RAMSnapshot.empty R_ram.r) (BitCodec.encode ((idA, idB), ())))).run (![qOut, cc], s₀)),
          LInv1 qF p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv1 (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
            R_ram.handlePreP (MainSecurity.stepFuel w R_ram.tPre R_ram.tPreK g t) snap (g.encQ t))).run bs),
          match p.1.1 with
          | true :: _ => ∀ r ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
                R_ram.resumeP R_ram.tRes p.1.2 [])).run p.2), WF_in t (g.decR t r.1.1) ∧ LInv2 qF r.1.2 r.2
          | false :: respBits => WF_in t (g.decR t respBits) ∧ LInv1 fuel' p.1.2 p.2
          | [] => WF_in t (g.decR t []) ∧ LInv1 fuel' p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv2 (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
            R_ram.handlePostP (MainSecurity.stepFuel w R_ram.tPost R_ram.tPostK g t) snap (g.encQ t))).run bs),
          WF_in t (g.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)

@[expose] def DynRamCoin2CongrOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιG : Type} (P : SessPrimArgs ℓ Pt)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop) (Q_in : G.Domain → Prop)
    (g : GameWireCodec G) (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (w qF cc : ℕ) (R_ram : MainSecurity.TwoStageRAMTransducer) : Prop :=
  let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
    (MainSecurity.unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
  ∃ (LInv1 LInv2 : ℕ → RAMSnapshot R_ram.r → (Fin 1 → ℕ) → Prop),
    (∀ p ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
          R_ram.initP R_ram.tInit (RAMSnapshot.empty R_ram.r) (BitCodec.encode ((idA, idB), rc)))).run ![cc]),
      LInv1 qF p.1.2 p.2) ∧
    (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap b, LInv1 (fuel' + 1) snap b →
      ∀ p ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
          R_ram.handlePreP (MainSecurity.stepFuel w R_ram.tPre R_ram.tPreK g t) snap (g.encQ t))).run b),
        match p.1.1 with
        | true :: _ => ∀ r ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
              R_ram.resumeP R_ram.tRes p.1.2 [])).run p.2), WF_in t (g.decR t r.1.1) ∧ LInv2 qF r.1.2 r.2
        | false :: respBits => WF_in t (g.decR t respBits) ∧ LInv1 fuel' p.1.2 p.2
        | [] => WF_in t (g.decR t []) ∧ LInv1 fuel' p.1.2 p.2) ∧
    (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap b, LInv2 (fuel' + 1) snap b →
      ∀ p ∈ support ((simulateQ chal (MainSecurity.evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
          R_ram.handlePostP (MainSecurity.stepFuel w R_ram.tPost R_ram.tPostK g t) snap (g.encQ t))).run b),
        WF_in t (g.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)

private theorem support_evalRAMPhase_of_map_data {ι : Type} {sp : OracleSpec ι} {σ : Type}
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r : ℕ}
    {m₁ m₂ : OracleComp (unifSpec + sp) (List Bool × RAMSnapshot r)}
    (hmap : ((fun res => (res.1, res.2.data)) <$> m₁) = ((fun res => (res.1, res.2.data)) <$> m₂))
    {s : σ} {p : (List Bool × RAMSnapshot r) × σ} (hp : p ∈ support ((simulateQ chal m₁).run s)) :
    ∃ p₀ ∈ support ((simulateQ chal m₂).run s), p₀.1.1 = p.1.1 ∧ p₀.1.2.data = p.1.2.data ∧ p₀.2 = p.2 := by
  have hm : ((p.1.1, p.1.2.data), p.2) ∈ support ((simulateQ chal ((fun res => (res.1, res.2.data)) <$> m₁)).run s) := by
    rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image]; exact ⟨p, hp, rfl⟩
  rw [hmap, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hm
  obtain ⟨p₀, hp₀, heq⟩ := hm; simp only [Prod.mk.injEq] at heq; exact ⟨p₀, hp₀, heq.1.1, heq.1.2, heq.2⟩

private theorem prependBits_init_transfer {ι : Type} {sp : OracleSpec ι} {σ α : Type}
    [BitCodec α] [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r w : ℕ} (hr : 6 ≤ r) (hw : 64 ≤ w)
    (idA idB : IdentityKey) (x : α) (hxLen : (BitCodec.encode x).length ≤ 512) (initP : RAMProgram r) (tInit : ℕ)
    {L : RAMSnapshot r → σ → Prop} {s : σ}
    (hInit : ∀ p₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none initP tInit
        (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), x)))).run s), L p₀.1.2 p₀.2)
    {p : (List Bool × RAMSnapshot r) × σ}
    (hp : p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        (PrependConstIds.prependBitsPrelude hr w (BitCodec.encode (idA, idB)) PrependConstIds.prependMaxXWords ++
          PrependConstIds.shiftPC (PrependConstIds.prependBitsPrelude hr w (BitCodec.encode (idA, idB)) PrependConstIds.prependMaxXWords).length initP)
        ((PrependConstIds.prependBitsPrelude hr w (BitCodec.encode (idA, idB)) PrependConstIds.prependMaxXWords).length + tInit)
        (RAMSnapshot.empty r) (BitCodec.encode x))).run s)) :
    ∃ snap₀ : RAMSnapshot r, p.1.2.data = snap₀.data ∧ L snap₀ p.2 := by
  have hw0 : 0 < w := by omega
  have hData := PrependConstIds.evalRAMPhase_prependBitsPrelude_data_eq (spec := sp) hr hw RAMMacros.none
    (BitCodec.encode (idA, idB)) (BitCodec.encode x) PrependConstIds.prependMaxXWords initP tInit
    (by simp only [MainSecurity.wordsFor, Nat.ne_of_gt hw0, ↓reduceIte, PrependConstIds.prependMaxXWords]
        exact (Nat.div_le_div_right (by omega : (BitCodec.encode x).length + w - 1 ≤ 64 * w + (w - 1))).trans
          (by rw [Nat.add_comm _ (w - 1), Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]))
    (by rw [encode_idKeyPair_length]; exact lt_of_lt_of_le (by omega : 512 + (BitCodec.encode x).length < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw))
    (by rw [encode_idKeyPair_length]; have hqW : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by omega)
        unfold MainSecurity.Fits PrependConstIds.prependMaxXWords
        exact lt_of_lt_of_le (by omega : 2 + 512 / w + 64 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw))
  obtain ⟨p₀, hp₀, _, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal hData hp
  exact ⟨p₀.1.2, hd₀.symm, hbs₀ ▸ hInit p₀ hp₀⟩

private theorem prependBits_twoStage_pre_transfer {ι ιG : Type} {sp : OracleSpec ι} {G : OracleSpec ιG} {σ : Type}
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)] (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp))
    {r w qF : ℕ} {g : GameWireCodec G} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {LInv1 LInv2 : ℕ → RAMSnapshot r → σ → Prop}
    (handlePreP resumeP : RAMProgram r) (tPre : ℕ) (tPreK : List ℕ) (tRes fuel' : ℕ) (t : G.Domain)
    {snap snap₀ : RAMSnapshot r} {s : σ} (hd : snap.data = snap₀.data)
    (hPre : ∀ p₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none handlePreP (stepFuel w tPre tPreK g t) snap₀ (g.encQ t))).run s),
      match p₀.1.1 with
      | true :: _ => ∀ r₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none resumeP tRes p₀.1.2 [])).run p₀.2),
          WF_in t (g.decR t r₀.1.1) ∧ LInv2 qF r₀.1.2 r₀.2
      | false :: respBits => WF_in t (g.decR t respBits) ∧ LInv1 fuel' p₀.1.2 p₀.2
      | [] => WF_in t (g.decR t []) ∧ LInv1 fuel' p₀.1.2 p₀.2)
    {p : (List Bool × RAMSnapshot r) × σ}
    (hp : p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none handlePreP (stepFuel w tPre tPreK g t) snap (g.encQ t))).run s)) :
    match p.1.1 with
    | true :: _ => ∀ r' ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none resumeP tRes p.1.2 [])).run p.2),
        WF_in t (g.decR t r'.1.1) ∧ ∃ snap₁, r'.1.2.data = snap₁.data ∧ LInv2 qF snap₁ r'.2
    | false :: respBits => WF_in t (g.decR t respBits) ∧ ∃ snap₁, p.1.2.data = snap₁.data ∧ LInv1 fuel' snap₁ p.2
    | [] => WF_in t (g.decR t []) ∧ ∃ snap₁, p.1.2.data = snap₁.data ∧ LInv1 fuel' snap₁ p.2 := by
  obtain ⟨p₀, hp₀, hout, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal
    (PrependConstIds.evalRAMPhase_data_congr (spec := sp) w RAMMacros.none handlePreP (stepFuel w tPre tPreK g t) hd (g.encQ t)) hp
  have hp0' := hPre p₀ hp₀; rw [hout] at hp0'
  rcases hbits : p.1.1 with _ | ⟨_ | _, tl⟩ <;> rw [hbits] at hp0'
  · exact ⟨hp0'.1, p₀.1.2, hd₀.symm, hbs₀ ▸ hp0'.2⟩
  · exact ⟨hp0'.1, p₀.1.2, hd₀.symm, hbs₀ ▸ hp0'.2⟩
  · intro r' hr'
    obtain ⟨r₀, hr₀, hrout, hdr₀, hrbs₀⟩ := support_evalRAMPhase_of_map_data chal
      (PrependConstIds.evalRAMPhase_data_congr (spec := sp) w RAMMacros.none resumeP tRes hd₀.symm []) hr'
    obtain ⟨hwf, hL2⟩ := hp0' r₀ (hbs₀ ▸ hr₀)
    exact ⟨hrout ▸ hwf, r₀.1.2, hdr₀.symm, hrbs₀ ▸ hL2⟩

private theorem prependBits_step_transfer {ι ιG : Type} {sp : OracleSpec ι} {G : OracleSpec ιG} {σ : Type}
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)] (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp))
    {r w : ℕ} {g : GameWireCodec G} {WF_in : ∀ t : G.Domain, G.Range t → Prop} {L : RAMSnapshot r → σ → Prop}
    (prog : RAMProgram r) (fuel : ℕ) (t : G.Domain) {snap snap₀ : RAMSnapshot r} {s : σ} (hd : snap.data = snap₀.data)
    (hStep : ∀ p₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none prog fuel snap₀ (g.encQ t))).run s),
      WF_in t (g.decR t p₀.1.1) ∧ L p₀.1.2 p₀.2)
    {p : (List Bool × RAMSnapshot r) × σ}
    (hp : p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none prog fuel snap (g.encQ t))).run s)) :
    WF_in t (g.decR t p.1.1) ∧ ∃ snap₁, p.1.2.data = snap₁.data ∧ L snap₁ p.2 := by
  obtain ⟨p₀, hp₀, hout, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal
    (PrependConstIds.evalRAMPhase_data_congr (spec := sp) w RAMMacros.none prog fuel hd (g.encQ t)) hp
  obtain ⟨hwf, hL'⟩ := hStep p₀ hp₀; exact ⟨hout ▸ hwf, p₀.1.2, hd₀.symm, hbs₀ ▸ hL'⟩

private theorem prependConstIds2_eq_of_hr (w : ℕ) (bs : List Bool) (R_ram : TwoStageRAMTransducer) (hr : 6 ≤ R_ram.r) :
    PrependConstIds.prependConstIds2 w bs R_ram =
      let pre := PrependConstIds.prependBitsPrelude hr w bs PrependConstIds.prependMaxXWords
      { r := R_ram.r, initP := pre ++ PrependConstIds.shiftPC pre.length R_ram.initP,
        handlePreP := R_ram.handlePreP, chDoneP := R_ram.chDoneP, resumeP := R_ram.resumeP,
        handlePostP := R_ram.handlePostP, finishP := R_ram.finishP, tInit := pre.length + R_ram.tInit,
        tPre := R_ram.tPre, tCD := R_ram.tCD, tRes := R_ram.tRes, tPost := R_ram.tPost,
        tFin := R_ram.tFin, tPreK := R_ram.tPreK, tPostK := R_ram.tPostK } := by
  simp [PrependConstIds.prependConstIds2, hr]

theorem ramAdv1CongrOK_of_dyn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG ιW : Type} {P : SessPrimArgs ℓ Pt} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {G : OracleSpec ιG} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {g : GameWireCodec G} {idA idB : IdentityKey} {w qF qOut cc : ℕ} (hw : 64 ≤ w)
    {R_ram : MainSecurity.OracleRAMTransducer} (hr : 6 ≤ R_ram.r)
    (hDyn : DynRamAdv1CongrOK P W WFit WF_in Q_in g idA idB w qF qOut cc R_ram) :
    FsCongrInst.RamAdv1CongrOK P W WFit WF_in Q_in g w qF qOut cc
      (PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB)) R_ram) := by
  intro σ impl Inv hc hFit; obtain ⟨LInv, hCoin, hInit, hStep⟩ := hDyn impl Inv hc hFit
  have hPreEq : PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB)) R_ram =
      let pre := PrependConstIds.prependBitsPrelude hr w (BitCodec.encode (idA, idB)) PrependConstIds.prependMaxXWords
      { r := R_ram.r, initP := pre ++ PrependConstIds.shiftPC pre.length R_ram.initP,
        handleP := R_ram.handleP, finishP := R_ram.finishP, tInit := pre.length + R_ram.tInit,
        tStep := R_ram.tStep, tFin := R_ram.tFin, tStepK := R_ram.tStepK } := by
    simp [PrependConstIds.prependConstIds, hr]
  rw [hPreEq]
  exact ⟨fun fuel snap bs => ∃ snap₀ : RAMSnapshot R_ram.r, snap.data = snap₀.data ∧ LInv fuel snap₀ bs,
    fun fuel snap b s u q ⟨snap₀, hd, hL⟩ hq => ⟨snap₀, hd, hCoin fuel snap₀ b s u q hL hq⟩,
    fun s₀ hs₀ _ hp => prependBits_init_transfer _ hr hw idA idB () (by simp [encode_unit_length]) R_ram.initP R_ram.tInit (hInit s₀ hs₀) hp,
    fun fuel' hlt t ht _ bs ⟨_, hd, hL⟩ _ hp => prependBits_step_transfer _ R_ram.handleP _ t hd (hStep fuel' hlt t ht _ bs hL) hp⟩

theorem ramAdv2CongrOK_of_dyn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG ιW : Type} {P : SessPrimArgs ℓ Pt} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {G : OracleSpec ιG} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {g : GameWireCodec G} {idA idB : IdentityKey} {w qF qOut cc : ℕ} (hw : 64 ≤ w)
    {R_ram : MainSecurity.TwoStageRAMTransducer} (hr : 6 ≤ R_ram.r)
    (hDyn : DynRamAdv2CongrOK P W WFit WF_in Q_in g idA idB w qF qOut cc R_ram) :
    FsCongrInst.RamAdv2CongrOK P W WFit WF_in Q_in g w qF qOut cc
      (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB)) R_ram) := by
  intro σ impl Inv hc hFit; obtain ⟨LInv1, LInv2, hCoin1, hCoin2, hInit, hPre, hPost⟩ := hDyn impl Inv hc hFit
  rw [prependConstIds2_eq_of_hr w (BitCodec.encode (idA, idB)) R_ram hr]
  exact ⟨fun fuel snap bs => ∃ snap₀ : RAMSnapshot R_ram.r, snap.data = snap₀.data ∧ LInv1 fuel snap₀ bs,
    fun fuel snap bs => ∃ snap₀ : RAMSnapshot R_ram.r, snap.data = snap₀.data ∧ LInv2 fuel snap₀ bs,
    fun fuel snap b s u q ⟨snap₀, hd, hL⟩ hq => ⟨snap₀, hd, hCoin1 fuel snap₀ b s u q hL hq⟩,
    fun fuel snap b s u q ⟨snap₀, hd, hL⟩ hq => ⟨snap₀, hd, hCoin2 fuel snap₀ b s u q hL hq⟩,
    fun s₀ hs₀ _ hp => prependBits_init_transfer _ hr hw idA idB () (by simp [encode_unit_length]) R_ram.initP R_ram.tInit (hInit s₀ hs₀) hp,
    fun fuel' hlt t ht _ bs ⟨_, hd, hL⟩ _ hp =>
      prependBits_twoStage_pre_transfer _ R_ram.handlePreP R_ram.resumeP R_ram.tPre R_ram.tPreK R_ram.tRes fuel' t hd (hPre fuel' hlt t ht _ bs hL) hp,
    fun fuel' hlt t ht _ bs ⟨_, hd, hL⟩ _ hp => prependBits_step_transfer _ R_ram.handlePostP _ t hd (hPost fuel' hlt t ht _ bs hL) hp⟩

theorem ramCoin2CongrOK_of_dyn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιG : Type} {P : SessPrimArgs ℓ Pt} {G : OracleSpec ιG} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {g : GameWireCodec G} {idA idB : IdentityKey} {rc : BitVec 256 × BitVec 256}
    {w qF cc : ℕ} (hw : 64 ≤ w) {R_ram : MainSecurity.TwoStageRAMTransducer} (hr : 6 ≤ R_ram.r)
    (hDyn : DynRamCoin2CongrOK P WF_in Q_in g idA idB rc w qF cc R_ram) :
    FsCongrInst.RamCoin2CongrOK P WF_in Q_in g rc w qF cc
      (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB)) R_ram) := by
  obtain ⟨LInv1, LInv2, hInit, hPre, hPost⟩ := hDyn
  rw [prependConstIds2_eq_of_hr w (BitCodec.encode (idA, idB)) R_ram hr]
  have hRcLen : (BitCodec.encode rc).length ≤ 512 := by
    change (BitCodec.encode rc.1 ++ BitCodec.encode rc.2).length ≤ 512
    rw [List.length_append, encode_bitVec_length, encode_bitVec_length]
  exact ⟨fun fuel snap b => ∃ snap₀ : RAMSnapshot R_ram.r, snap.data = snap₀.data ∧ LInv1 fuel snap₀ b,
    fun fuel snap b => ∃ snap₀ : RAMSnapshot R_ram.r, snap.data = snap₀.data ∧ LInv2 fuel snap₀ b,
    fun _ hp => prependBits_init_transfer _ hr hw idA idB rc hRcLen R_ram.initP R_ram.tInit hInit hp,
    fun fuel' hlt t ht _ b ⟨_, hd, hL⟩ _ hp =>
      prependBits_twoStage_pre_transfer _ R_ram.handlePreP R_ram.resumeP R_ram.tPre R_ram.tPreK R_ram.tRes fuel' t hd (hPre fuel' hlt t ht _ b hL) hp,
    fun fuel' hlt t ht _ b ⟨_, hd, hL⟩ _ hp => prependBits_step_transfer _ R_ram.handlePostP _ t hd (hPost fuel' hlt t ht _ b hL) hp⟩

/-! #### Dynamic Phase-Coupling Congruence Bridges -/

theorem dynRamAdv1CongrOK_of_sim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_dsl : G.Domain → Prop}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G} {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {idA idB : IdentityKey} {w qF qOut cc : ℕ} {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    {RD : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd (dynInTy .unit) .unit .bool .bool}
    {RS : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (proj : RS.σ.denote → RD.σ.denote)
    (hInitEv : (fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f RD)).init.eval (.cons ((idA, idB), ()) .nil) =
      (fun p => (p.1, proj p.2)) <$> (fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f RS)).init.eval (.cons () .nil))
    (hStepEv : ∀ s qv, (fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f RD)).handle.eval (.cons (proj s) (.cons qv .nil)) =
      (fun p => (p.1, proj p.2)) <$> (fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f RS)).handle.eval (.cons s (.cons qv .nil)))
    (hs : DynFsAdv1SimW P WFit hI g K_in idA idB w qF qOut cc cd (reSampR f RD) (reSampR f RS))
    (hKDsl : ∀ X, K_in X → AllGameQueries Q_dsl X) (hFitR : OuterDFCongrW.DslRedWFit WFit WF_in Q_dsl qF RS)
    (hqOut : RS.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut) (hcc : RS.totalCost qF ≤ cc) :
    ∃ Q_ram : G.Domain → Prop, (∀ X, K_in X → AllGameQueries Q_ram X) ∧
      DynRamAdv1CongrOK P W WFit WF_in Q_ram g idA idB w qF qOut cc (cd.compile ℓ Pt P.C P.encT w (reSampR f RD)) := by
  let J := fsPadIface ℓ Pt P.C P.encT W (reSampI I f)
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  obtain ⟨hB, hwB, _, enc, A, Q_in, Q, InvN, Reach, hh, hQi, hQs, _, hdflt, hPrimInl, hPrimRest, hChal, hK⟩ := hs
  refine ⟨fun t => Q_in t ∧ Q_dsl t, fun X hX => FsSim1Inst.allGameQueries_and (hK X hX).2.1 (hKDsl X hX), ?_⟩
  intro σ impl Inv hcW hFit; obtain ⟨InvR, hInvRCoin, hInvRInit, hInvRStep⟩ := hFitR.step_fit hFit
  let RD_lift := fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f RD)
  let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
  let chal₀ := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  have hPhaseEq := fun {r : ℕ} prog fuel snap bs_in =>
    evalRAMPhase_transport_chal (J := J) (WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI)) chal₀
      (pad_bridgeCompat (c := fsCovAdv ℓ Pt P.C P.encT W) hI (show ∀ u, (reSampI I f).fwdU u = _ from hIU)) (w := w) (r := r) prog fuel snap bs_in
  have hAnsChal := answersInSInvQ_fsCapChalS_adv2 P hI hIU hdflt hPrimInl hPrimRest hChal hFit
  let s0 := RS.handle.queries (fun _ => 1) (fun _ => 0); let s1 := RS.handle.cost
  let i0 := RS.init.queries (fun _ => 1) (fun _ => 0); let i1 := RS.init.cost
  have hiqOut : i0 + qF * s0 ≤ qOut := by dsimp only [CostedReduction.totalQueries, i0, s0] at hqOut ⊢; omega
  have hicc : i1 + qF * s1 ≤ cc := by
    have hmul := Nat.mul_le_mul_left qF ((Nat.le_add_right s1 Cd.codecCost).trans (le_max_right I.uCost _))
    dsimp only [CostedReduction.totalCost, i1, s1] at hcc hmul ⊢; omega
  obtain ⟨XI, gI, hXIb⟩ := hh.gInit hB hwB; obtain ⟨XS, gS, hXSb⟩ := hh.gStep hB hwB
  refine ⟨fun fuel snap bs => Inv bs.2 ∧ fuel * s0 ≤ bs.1 0 ∧ fuel * s1 ≤ bs.1 1 ∧
      ∃ sR : RS.σ.denote, InvN fuel snap (proj sR) ∧ Reach fuel (proj sR) ∧ InvR fuel sR bs.2, ?_, ?_, ?_⟩
  · intro fuel snap b s u q ⟨hInvS, hb0, hb1, sR, hInvN, hRch, hInvR⟩ hq
    have hq' : q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run s) := hq
    rw [simulateQ_spec_query] at hq'
    exact ⟨hFit.coin_inv u s hInvS q hq', hb0, hb1, sR, hInvN, hRch, hInvRCoin fuel u sR s q hInvR hInvS hq⟩
  · intro s₀ hs₀ p hp
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc).initP
        (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc).tInit (RAMSnapshot.empty _)
        ((advWire ℓ Pt W g ((defaultIdKey, defaultIdKey), ()) ()).cIn.encode xU))).run (![qOut, cc], s₀)) at hp
    rw [hPhaseEq] at hp
    obtain ⟨q₀, hgsupp, hSimInit, hRemInit, _, hInvN0⟩ := phase_step_adv_support (P := P) hf hCoin hcW
      A Q hAnsChal RD_lift.init (.cons xU .nil) RS.init (.cons () .nil) (fun q => (q.1, proj q.2)) hInitEv id
      (phaseOK_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _ (phaseOK_of_genOKC gI cd.rc.init hh.reqInit _ _ _ hXIb _ _ hh.dsInit hh.fitsInit) (implA J A) (answersIn_implA A))
      hQi ![i0, i1] (liftC_advCls_reSampC_queryBound f (fsTblAdv ℓ Pt P.C P.encT W) (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W) hIU RS.init (.cons () .nil))
      (fun j => by fin_cases j <;> simp <;> omega) hs₀ hp
    rw [id_map] at hgsupp; obtain ⟨hInvR0, hInvS1⟩ := hInvRInit s₀ hs₀ (q₀, p.2.2) hSimInit
    have hb0' := hRemInit 0; have hb1' := hRemInit 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0' hb1'
    exact ⟨hInvS1, by omega, by omega, q₀.2, hInvN0, hh.reachInit _ hgsupp, hInvR0⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap bs ⟨hInvS, hb0, hb1, sR, hInvN, hRch, hInvR⟩ p hp
    dsimp only [FsAdv1Code.compile] at snap p hp ⊢
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc).handleP
        (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc).tStep snap (g.encQ t))).run bs) at hp
    rw [hPhaseEq] at hp
    let ρS : Env [RS.σ, Cd.Q] := .cons sR (.cons (Cd.qenc t) .nil)
    have hs0m : (fuel' + 1) * s0 = fuel' * s0 + s0 := Nat.succ_mul fuel' s0
    have hs1m : (fuel' + 1) * s1 = fuel' * s1 + s1 := Nat.succ_mul fuel' s1
    obtain ⟨⟨ans, sR'⟩, hgsupp, hSimStep, hRemStep, hDecEq, hInvN'⟩ := phase_step_adv_support (P := P) hf hCoin hcW
      A Q hAnsChal RD_lift.handle (.cons (proj sR) (.cons (Cd.qenc t) .nil)) RS.handle ρS (fun q => (q.1, proj q.2))
      (hStepEv sR (Cd.qenc t)) id
      (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _ (phaseOKG_of_genOKC gS cd.rc.step hh.reqStep _ _ _
        (hXSb fuel' t snap (proj sR) hlt ht_in hInvN hRch) _ _ (hh.dsStep fuel' t snap (proj sR) hlt ht_in hInvN hRch)
        (hh.fitsStep fuel' t snap (proj sR) hlt ht_in hInvN hRch)) (implA J A) (answersIn_implA A))
      (hQs fuel' t (proj sR) hlt ht_in hRch) ![s0, s1]
      (liftC_advCls_reSampC_queryBound f (fsTblAdv ℓ Pt P.C P.encT W) (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W) hIU RS.handle ρS)
      (fun j => by fin_cases j <;> simp <;> omega) hInvS hp
    rw [id_map] at hgsupp
    have hImplSupp : ((Cd.rdec t ans, sR'), p.2.2) ∈ support ((simulateQ impl ((RS.impl (.inr t)).run sR)).run bs.2) := by
      change _ ∈ support ((simulateQ impl (RS.handle.eval ρS >>= fun q => pure (Cd.rdec t q.1, q.2))).run bs.2)
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      exact ⟨((ans, sR'), p.2.2), hSimStep, by rw [simulateQ_pure, StateT.run_pure, support_pure]; rfl⟩
    obtain ⟨hWF_ans, hInvR', hInvS'⟩ := hInvRStep fuel' hlt t ht_dsl sR bs.2 hInvR hInvS _ hImplSupp
    have hb0' := hRemStep 0; have hb1' := hRemStep 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0' hb1'
    exact ⟨(show g.decR t p.1.1 = Cd.rdec t ans from hDecEq) ▸ hWF_ans, hInvS', by omega, by omega,
      sR', hInvN', hh.reachStep fuel' (proj sR) hlt hRch t ht_in _ hgsupp, hInvR'⟩

end LocalCongrAndSimBridges

theorem fsTblAdv_pure_false {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} {ιW : Type}
    (W : OracleSpec ιW) (p : AtomicPureOp) :
    (fsTblAdv ℓ Pt C encT W ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false := by cases p <;> rfl

theorem fsTblCoin_pure_false {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} (p : AtomicPureOp) :
    (fsTblCoin ℓ Pt C encT ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false := by cases p <;> rfl

@[expose, reducible] def tyInhabB {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base (.fin 0) | .base .ghostSt | .base .binSt => false
  | .base _ | .unit | .bool | .nat | .opt _ | .list _ => true
  | .prod a b | .sum a b => tyInhabB a && tyInhabB b
  | .tbl a => tyInhabB a

@[expose] def tyDflt {ℓ : ℕ} {Pt : Type} [Inhabited Pt] (encT : Pt → PublicKey) :
    (t : Ty (atomicSig ℓ Pt)) → tyInhabB t = true → t.denote
  | .base (.pbytes _), _ => [] | .base .pu32, _ => 0 | .base (.bytes _), _ => []
  | .base .u8, _ => 0 | .base .u32, _ => 0 | .base .u64, _ => 0
  | .base .bv128, _ => 0 | .base .bv256, _ => 0 | .base .bv512, _ => 0
  | .base (.fin 0), h | .base .ghostSt, h | .base .binSt, h => nomatch h
  | .base (.fin (_ + 1)), _ => ⟨0, Nat.zero_lt_succ _⟩ | .base .pk, _ => encT default
  | .base .idKey, _ => defaultIdKey | .base .plain, _ => ReductionDsl.AtomicPureOp.eval ℓ Pt .plainDefault ()
  | .base .pt, _ => default | .unit, _ => () | .bool, _ => false | .nat, _ => 0
  | .prod a b, h => (tyDflt encT a (Bool.and_eq_true_iff.mp h).1, tyDflt encT b (Bool.and_eq_true_iff.mp h).2)
  | .sum a _, h => .inl (tyDflt encT a (Bool.and_eq_true_iff.mp h).1)
  | .opt _, _ => none | .list _, _ => [] | .tbl a, h => fun _ => tyDflt encT a h

@[expose] def dUnitE {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    Expr (atomicFsOps ℓ Pt C encT) [.unit] (dynInTy .unit) :=
  .pair (.pair (idKeyLitExpr ℓ Pt C encT defaultIdKey) (idKeyLitExpr ℓ Pt C encT defaultIdKey)) .unit

private theorem env_liftRen_get {S : Sig} {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u}
    {ρ₁ : Env Γ} {ρ₂ : Env Δ} (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v)
    {a : Ty S} (x : a.denote) ⦃u⦄ (w : Var (a :: Γ) u) :
    (Env.cons x ρ₂).get (liftRen ξ w) = (Env.cons x ρ₁).get w := by
  cases w with | zero => rfl | succ w' => exact hξ w'

theorem comp_renameM_eval_gen_local {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} (c : Comp O' I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) : (c.renameM ξ).eval ρ₂ = c.eval ρ₁ := by
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e => dsimp only [Comp.renameM, Comp.eval]; rw [Expr.renameM_eval e hξ]
  | bind c k ihc ihk => simp only [Comp.renameM, Comp.eval, ihc hξ]; exact bind_congr fun x => ihk (env_liftRen_get hξ x)
  | ite b c d ihc ihd => simp only [Comp.renameM, Comp.eval, Expr.renameM_eval b hξ]; cases b.eval ρ₁ <;> [exact ihd hξ; exact ihc hξ]
  | caseOpt e n s ihn ihs =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | none => exact ihn hξ | some v => exact ihs (env_liftRen_get hξ v)
  | caseSum e l r ihl ihr =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | inl v => exact ihl (env_liftRen_get hξ v) | inr v => exact ihr (env_liftRen_get hξ v)
  | iter K e body ih | findM K e body ih | anyM K e body ih | mapM K e body ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]; congr 1; funext x; exact ih (env_liftRen_get hξ x)
  | consumeFirstM K l p mk ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]; congr 1
    · funext x; exact ih (env_liftRen_get hξ x)
    · funext x; exact Expr.renameM_eval mk (env_liftRen_get hξ x)
  | foldM K l z f ih =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    congr 1; funext x acc; exact ih (env_liftRen_get (env_liftRen_get hξ acc) x)

/-! ### §2. Shared Parametric Dynamic 2-Stage Simulation-Hole Builder (`dynFs2_simRC_gen`) -/

section SharedDynFs2SimRC

attribute [local irreducible] gsupp wireEval Comp.eval

theorem dynFs2_simRC_gen {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I_src : Iface (atomicSig ℓ Pt) T) (f : SampFn I_src)
    (Emb : TEmbed T T') (tbl : OpQTbl (atomicFsOps ℓ Pt C encT) T')
    (hTblPure : ∀ p, (tbl ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false) (Rt : RestQ (atomicSig ℓ Pt) T')
    (sc : SampCode (Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt))
    (qc : QueryCode (Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt))
    [BitCodec (Σ g : (Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt).Tag,
      ((Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt).dom g).denote)]
    [BitCodec (Σ qy : (Σ g : (Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt).Tag,
      ((Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt).dom g).denote),
      (wireSpec (Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt)).Range qy)]
    (A : AnsPred (Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt)) (hFin : GsuppFiniteAll _ A)
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec (dynInTy rIn).denote] (hrIn : (dynInTy rIn).NoTbl)
    (haIn : adm ℓ Pt (dynInTy rIn) = true) (hfIn : tyFlat (dynInTy rIn) = true) (hDesIn : flatDesConst (dynInTy rIn) ≤ 2048)
    (xIn : rIn.denote) (hxInFit : ValFitsW w (aEnc ℓ Pt) rIn xIn)
    (hxInLen : (BitCodec.encode (((idA, idB), xIn) : (dynInTy rIn).denote)).length ≤ 1024)
    (hxInEnc : BitCodec.encode (((idA, idB), xIn) : (dynInTy rIn).denote) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy rIn) (adm_noTbl (dynInTy rIn) haIn)) ((idA, idB), xIn))
    (σ : Ty (atomicSig ℓ Pt)) (sDflt : σ.denote)
    (R_ext : TwoStageCostedReduction (DynIdBase.dynExtOps (atomicFsOps ℓ Pt C encT))
      I_src (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hσ : R_ext.σ = σ) (hπ : R_ext.π = .unit)
    (hNoNice : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handlePre = true ∧ noLIdsC R_ext.chDone = true ∧
      noLIdsC R_ext.resume = true ∧ noLIdsC R_ext.handlePost = true ∧ noLIdsC R_ext.finish = true ∧
      niceIterC (pureOpLiftFs ℓ Pt C encT) tbl R_ext.init = true ∧ niceIterC (pureOpLiftFs ℓ Pt C encT) tbl R_ext.handlePre = true ∧
      niceIterC (pureOpLiftFs ℓ Pt C encT) tbl R_ext.chDone = true ∧ niceIterC (pureOpLiftFs ℓ Pt C encT) tbl R_ext.resume = true ∧
      niceIterC (pureOpLiftFs ℓ Pt C encT) tbl R_ext.handlePost = true ∧ niceIterC (pureOpLiftFs ℓ Pt C encT) tbl R_ext.finish = true)
    (ws : MainSecurity.TwoStageWireSpec (FsPubG Pt ℓ)
      (wireSpec (Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt))
      (wireSpec (Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt))
      T' (dynInTy rIn).denote Unit Unit Unit Bool Bool)
    (hws_cIn1 : ws.cIn₁.encode ((idA, idB), xIn) = BitCodec.encode (((idA, idB), xIn) : (dynInTy rIn).denote))
    (hws_cAIn : ∀ bs, bs = [] → ws.cAIn.decodeOut bs = ()) (hws_cAOut : ∀ b, ws.cAOut.encode b = [b])
    (hws_cCh : ∀ bs, bs = [] → ws.cCh.decodeOut bs = ()) (hws_cIn2 : ∀ y : Unit, ws.cIn₂.encode y = [])
    (hws_cOut : ∀ b, ws.cOut.decodeOut [b] = b) (hws_encQ : ∀ t, ws.game.encQ t = BitCodec.encode t)
    (hws_decR : ∀ t bs, ws.game.decR t bs = (gameOf (FsPubG Pt ℓ)).decR t bs)
    (Reach1 Reach2 : ℕ → R_ext.σ.denote → Prop) (ReachP : (FsPubG Pt ℓ).Domain → R_ext.π.denote → R_ext.σ.denote → Prop)
    (hR1Fit : ∀ k s, Reach1 k s → ValFitsW w (aEnc ℓ Pt) R_ext.σ s)
    (hR2Fit : ∀ k s, Reach2 k s → ValFitsW w (aEnc ℓ Pt) R_ext.σ s)
    (hRPFit : ∀ t pv s, ReachP t pv s → ValFitsW w (aEnc ℓ Pt) R_ext.σ s)
    (hGen : RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) A
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) (asmExtCodeC sc qc concreteCompMapCfmCode)
      (liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))))
    (hOps0 : ∀ iA iB, Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt (reSampR2 f (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB R_ext))))
    (hReq0 :
      let RL0 := liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt (reSampR2 f (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext))
      let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w); let EC := asmExtCodeC sc qc concreteCompMapCfmCode
      compReq E EC RL0.init ≤ 2 ^ 14 ∧ compReq E EC RL0.handlePre ≤ 2 ^ 14 ∧ compReq E EC RL0.chDone ≤ 2 ^ 14 ∧
      compReq E EC RL0.resume ≤ 2 ^ 14 ∧ compReq E EC RL0.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL0.finish ≤ 2 ^ 14)
    (hCost0 :
      let RL0 := liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt (reSampR2 f (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext))
      RL0.init.cost ≤ 5 * (500 + fsQ q) ∧ RL0.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
      RL0.chDone.cost ≤ 50 ∧ RL0.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧ RL0.handlePost.cost ≤ 100 ∧ RL0.finish.cost ≤ 500)
    {QInit : Env [rIn] → (Unit × R_ext.σ.denote) → Prop}
    {QPre : ℕ → (FsPubG Pt ℓ).Domain → Env [R_ext.σ, (fsaeadRatchetCodec ℓ Pt).Q] →
      (((fsaeadRatchetCodec ℓ Pt).R.denote × R_ext.σ.denote) ⊕ (Unit × R_ext.π.denote × R_ext.σ.denote)) → Prop}
    {BPre : ℕ}
    (hPh0 :
      let RL0 := liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt (reSampR2 f (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext))
      let sd := fsSiteD (w := w) (asmExtCodeC sc qc concreteCompMapCfmCode)
      SessOK w (aEnc ℓ Pt) A sd (fun ρ => ρ = .cons xIn .nil) RL0.init QInit (fsOtherXMax ℓ n q) ∧
      (∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → Reach1 (k + 1) s →
        SessOK w (aEnc ℓ Pt) A sd (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL0.handlePre (QPre k t) BPre) ∧
      (∀ s b, SessOK w (aEnc ℓ Pt) A sd (fun ρ => ρ = .cons s (.cons b .nil)) RL0.chDone (fun _ _ => True) (fsOtherXMax ℓ n q)) ∧
      (∀ t pv s y, PubQIn Pt ℓ w n t → ReachP t pv s →
        SessOK w (aEnc ℓ Pt) A sd (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL0.resume
          (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1) (fsOtherXMax ℓ n q)) ∧
      (∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → Reach2 (k + 1) s →
        SessOK w (aEnc ℓ Pt) A sd (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL0.handlePost
          (fun _ v => v.1 = .inl none) (fsOtherXMax ℓ n q)) ∧
      (∀ s b y, SessOK w (aEnc ℓ Pt) A sd (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL0.finish (fun _ _ => True) (fsOtherXMax ℓ n q)))
    (hPreOut : ∀ k t ρ r0 s0, QPre k t ρ (.inl (r0, s0)) → RatchetTagMatch t r0 ∧ RatchetSizeOK ℓ (fsQ q) r0)
    (hxPre : ∀ iA iB,
      let RL0 := liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt (reSampR2 f (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB R_ext))
      ∃ XP, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) (asmExtCodeC sc qc concreteCompMapCfmCode) RL0.handlePre XP ∧
        (iA = idA → iB = idB → ∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → Reach1 (k + 1) s →
          XP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q))
    (hReach0 : ReachOK2QYT (liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt
        (reSampR2 f (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext)))
      A (PubQIn Pt ℓ w n) (fun _ : Unit => True) Reach1 Reach2 ReachP (fsQ q) (fsQ q) xIn) :
    let hw0 := pos_of_ramWordWindow hWin
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w); let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let RL_dyn := liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    ∃ Inv1 Inv2 InvP Reach1D Reach2D ReachPD,
      RedHoles2NYBT 35 w RAMMacros.none (aEnc ℓ Pt) A (PubQIn Pt ℓ w n) (fun _ => True) E EC RL_dyn
        (fsRatchet2StageRC (dynInTy rIn) hrIn w hw0 n q E EC RL_dyn) ws Inv1 Inv2 InvP Reach1D Reach2D ReachPD (fsQ q) (fsQ q) ((idA, idB), xIn) := by
  rcases R_ext with ⟨σ', π', rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  dsimp only at hσ hπ; subst hσ; subst hπ; intro hw0 E EC RL_dyn
  have hw64 : 64 ≤ w := hWin.1
  let J := Iface.addRest (withOpQ (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f))) Rt
  let Q : ∀ g' : J.Tag, (J.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let emb := pureOpEmbFs ℓ Pt C encT
  let RL0_at := fun iA iB => liftRestRed2 (reSampI I_src f) Emb tbl (noStbl (reSampI I_src f)) Rt
    (reSampR2 f (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB ⟨σ', .unit, rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩))
  obtain ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK⟩ := hPh0
  have hTrI := elimDynInit_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rInit_ext xIn
  have hTrPre := fun s qv => elimDynHandlePre_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rPre_ext s qv
  have hTrCD := fun s b => elimDynFinish1_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rCD_ext s b
  have hTrRes := fun s pv y => elimDynResume_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rRes_ext s pv y
  have hTrPost := fun s qv => elimDynHandle_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rPost_ext s qv
  have hTrFin := fun s b y => elimDynFinish2_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rFin_ext s b y
  have hReqPh := compReq_elimDynPhases_fs_le hw64 C encT I_src f Emb tbl hTblPure Rt sc qc idA idB
  have hReqD := And.intro ((hReqPh.1 rInit_ext hNoNice.1).trans (Nat.add_le_add hReq0.1 (by decide : 32 ≤ 64)))
    (And.intro ((hReqPh.2.2.2.1 rPre_ext hNoNice.2.1).trans (Nat.add_le_add hReq0.2.1 (by decide : 32 ≤ 64)))
    (And.intro ((hReqPh.2.2.1 rCD_ext hNoNice.2.2.1).trans (Nat.add_le_add hReq0.2.2.1 (by decide : 32 ≤ 64)))
    (And.intro ((hReqPh.2.2.2.2.1 rRes_ext hNoNice.2.2.2.1).trans (Nat.add_le_add hReq0.2.2.2.1 (by decide : 32 ≤ 64)))
    (And.intro ((hReqPh.2.1 rPost_ext hNoNice.2.2.2.2.1).trans (Nat.add_le_add hReq0.2.2.2.2.1 (by decide : 32 ≤ 64)))
     ((hReqPh.2.2.2.2.2 rFin_ext hNoNice.2.2.2.2.2.1).trans (Nat.add_le_add hReq0.2.2.2.2.2 (by decide : 32 ≤ 64)))))))
  have qDflt := tyDflt encT (fsaeadRatchetCodec ℓ Pt).Q rfl
  have hCostD : RL_dyn.init.cost ≤ 5 * (500 + fsQ q) + 100 ∧ RL_dyn.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 100 ∧
      RL_dyn.chDone.cost ≤ 150 ∧ RL_dyn.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 100 ∧
      RL_dyn.handlePost.cost ≤ 200 ∧ RL_dyn.finish.cost ≤ 600 := by
    have c1 := hTrI.2.2.2.1; have c2 := (hTrPre sDflt qDflt).2.2.2.1; have c3 := (hTrCD sDflt false).2.2.2.1
    have c4 := (hTrRes sDflt () ()).2.2.2.1; have c5 := (hTrPost sDflt qDflt).2.2.2.1; have c6 := (hTrFin sDflt false ()).2.2.2.1
    rw [maxLIdsC_eq_zero_of_noLIds _ hNoNice.1] at c1; rw [maxLIdsC_eq_zero_of_noLIds _ hNoNice.2.1] at c2
    rw [maxLIdsC_eq_zero_of_noLIds _ hNoNice.2.2.1] at c3; rw [maxLIdsC_eq_zero_of_noLIds _ hNoNice.2.2.2.1] at c4
    rw [maxLIdsC_eq_zero_of_noLIds _ hNoNice.2.2.2.2.1] at c5; rw [maxLIdsC_eq_zero_of_noLIds _ hNoNice.2.2.2.2.2.1] at c6
    simp only [Nat.mul_zero, Nat.add_zero] at c1 c2 c3 c4 c5 c6
    exact ⟨c1.trans (Nat.add_le_add hCost0.1 (by decide)), c2.trans (Nat.add_le_add hCost0.2.1 (by decide)),
      c3.trans ((Nat.add_le_add_right hCost0.2.2.1 32).trans (by decide)), c4.trans (Nat.add_le_add hCost0.2.2.2.1 (by decide)),
      c5.trans ((Nat.add_le_add_right hCost0.2.2.2.2.1 32).trans (by decide)), c6.trans ((Nat.add_le_add_right hCost0.2.2.2.2.2 32).trans (by decide))⟩
  let Reach1D : ℕ → RL_dyn.σ.denote → Prop := fun k sd => Reach1 k sd.1 ∧ sd.2 = (idA, idB)
  let Reach2D : ℕ → RL_dyn.σ.denote → Prop := fun k sd => Reach2 k sd.1 ∧ sd.2 = (idA, idB)
  let ReachPD : (FsPubG Pt ℓ).Domain → RL_dyn.π.denote → RL_dyn.σ.denote → Prop := fun t pv sd => ReachP t pv sd.1 ∧ sd.2 = (idA, idB)
  have hReachD : ReachOK2QYT RL_dyn A (PubQIn Pt ℓ w n) (fun _ : Unit => True) Reach1D Reach2D ReachPD (fsQ q) (fsQ q) ((idA, idB), xIn) :=
    { rInit := fun v hv => by rcases hTrI.1 ▸ hv with ⟨⟨_, _⟩, hm0, rfl⟩; exact ⟨hReach0.rInit _ hm0, rfl⟩
      rPre := fun k sd hk hsd t ht v hv => by
        rcases sd with ⟨s, ids⟩; rcases hsd with ⟨hs, rfl⟩; rcases (hTrPre s _).1 ▸ hv with ⟨o0, hm0, rfl⟩
        have hp0 := hReach0.rPre k s hk hs t ht o0 hm0; rcases o0 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact ⟨hp0, rfl⟩
      rCD := fun k sd hk hsd => ⟨hReach0.rCD k sd.1 hk hsd.1, hsd.2⟩
      rRes := fun t pv sd ht hsd y hy v hv => by
        rcases sd with ⟨s, ids⟩; rcases hsd with ⟨hs, rfl⟩; rcases (hTrRes s pv y).1 ▸ hv with ⟨⟨_, _⟩, hm0, rfl⟩
        exact ⟨hReach0.rRes t pv s ht hs y hy _ hm0, rfl⟩
      rPost := fun k sd hk hsd t ht v hv => by
        rcases sd with ⟨s, ids⟩; rcases hsd with ⟨hs, rfl⟩; rcases (hTrPost s _).1 ▸ hv with ⟨⟨_, _⟩, hm0, rfl⟩
        exact ⟨hReach0.rPost k s hk hs t ht _ hm0, rfl⟩ }
  have hxbI := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).init (hOps0 iA iB).1
  have hxbCD := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).chDone (hOps0 iA iB).2.2.1
  have hxbRes := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).resume (hOps0 iA iB).2.2.2.1
  have hxbPost := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).handlePost (hOps0 iA iB).2.2.2.2.1
  have hxbFin := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).finish (hOps0 iA iB).2.2.2.2.2
  obtain ⟨Inv1, Inv2, InvP, hh⟩ := redHoles2NYBT_fsRatchet_dyn (J := J) hPtF (dynInTy rIn) hrIn haIn hfIn hDesIn
    w hWin n qep q hℓ hW EC RL_dyn ws ((idA, idB), xIn) hws_cIn1 hws_cAIn hws_cAOut hws_cCh hws_cIn2 hws_cOut hws_encQ hws_decR
    ⟨valFitsW_idsT (by omega) idA idB, hxInFit⟩ hxInLen hxInEnc Reach1D Reach2D ReachPD hGen hReqD hCostD
    ⟨_, hTrI.2.2.2.2.2.2.2 hNoNice.1 hNoNice.2.2.2.2.2.2.1 _ (fun iA iB => CompXBSum.of_compXB (hxbI iA iB).choose_spec.1),
      ((hxbI idA idB).choose_spec.2 _).trans (hInitOK.dyn (.cons xIn .nil) rfl ⟨hxInFit, trivial⟩)⟩
    ⟨_, (hTrPre sDflt qDflt).2.2.2.2.2 hNoNice.2.1 hNoNice.2.2.2.2.2.2.2.1 _ (fun iA iB => (hxPre iA iB).choose_spec.1),
      by rintro k t ⟨s, ids⟩ ht hk ⟨hs, rfl⟩; exact (hxPre idA idB).choose_spec.2 rfl rfl k t s ht hk hs⟩
    ⟨_, (hTrCD sDflt false).2.2.2.2.2.2.2 hNoNice.2.2.1 hNoNice.2.2.2.2.2.2.2.2.1 _ (fun iA iB => CompXBSum.of_compXB (hxbCD iA iB).choose_spec.1),
      by rintro k ⟨s, ids⟩ b _ ⟨hs, rfl⟩; exact ((hxbCD idA idB).choose_spec.2 _).trans ((hCDOK s b).dyn _ rfl ⟨hR1Fit k s hs, trivial, trivial⟩)⟩
    ⟨_, (hTrRes sDflt () ()).2.2.2.2.2 hNoNice.2.2.2.1 hNoNice.2.2.2.2.2.2.2.2.2.1 _ (fun iA iB => CompXBSum.of_compXB (hxbRes iA iB).choose_spec.1),
      by rintro t pv ⟨s, ids⟩ y ht ⟨hs, rfl⟩; exact ((hxbRes idA idB).choose_spec.2 _).trans ((hResOK t pv s y ht hs).dyn _ rfl ⟨hRPFit t pv s hs, trivial, trivial, trivial⟩)⟩
    ⟨_, (hTrPost sDflt qDflt).2.2.2.2.2.2.2 hNoNice.2.2.2.2.1 hNoNice.2.2.2.2.2.2.2.2.2.2.1 _ (fun iA iB => CompXBSum.of_compXB (hxbPost iA iB).choose_spec.1),
      by rintro k t ⟨s, ids⟩ ht hk ⟨hs, rfl⟩; exact ((hxbPost idA idB).choose_spec.2 _).trans ((hPostOK k t s ht hk hs).dyn _ rfl ⟨hR2Fit (k + 1) s hs, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩)⟩
    ⟨_, (hTrFin sDflt false ()).2.2.2.2.2 hNoNice.2.2.2.2.2.1 hNoNice.2.2.2.2.2.2.2.2.2.2.2 _ (fun iA iB => CompXBSum.of_compXB (hxbFin iA iB).choose_spec.1),
      by rintro k ⟨s, ids⟩ b y _ ⟨hs, rfl⟩; exact ((hxbFin idA idB).choose_spec.2 _).trans ((hFinOK s b y).dyn _ rfl ⟨hR2Fit k s hs, trivial, trivial, trivial⟩)⟩
    ⟨hTrI.2.1 hxInFit (hInitOK.fits (.cons xIn .nil) rfl ⟨hxInFit, trivial⟩),
      by rintro k t ⟨s, ids⟩ ht hk ⟨hs, rfl⟩; exact (hTrPre s _).2.1 (hR1Fit (k + 1) s hs) (valFitsW_qenc_of_pubQIn hWin hℓ hW ht) ((hPreOK k t s ht hk hs).fits _ rfl ⟨hR1Fit (k + 1) s hs, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩),
      by rintro k ⟨s, ids⟩ b _ ⟨hs, rfl⟩; exact (hTrCD s b).2.1 (hR1Fit k s hs) trivial ((hCDOK s b).fits _ rfl ⟨hR1Fit k s hs, trivial, trivial⟩),
      by rintro t pv ⟨s, ids⟩ y ht ⟨hs, rfl⟩; exact (hTrRes s pv y).2.1 (hRPFit t pv s hs) trivial trivial ((hResOK t pv s y ht hs).fits _ rfl ⟨hRPFit t pv s hs, trivial, trivial, trivial⟩),
      by rintro k t ⟨s, ids⟩ ht hk ⟨hs, rfl⟩; exact (hTrPost s _).2.1 (hR2Fit (k + 1) s hs) (valFitsW_qenc_of_pubQIn hWin hℓ hW ht) ((hPostOK k t s ht hk hs).fits _ rfl ⟨hR2Fit (k + 1) s hs, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩),
      by rintro k ⟨s, ids⟩ b y _ ⟨hs, rfl⟩; exact (hTrFin s b y).2.1 (hR2Fit k s hs) trivial trivial ((hFinOK s b y).fits _ rfl ⟨hR2Fit k s hs, trivial, trivial, trivial⟩)⟩
    (by rintro k t ⟨s, ids⟩ r0 sd' ht hk ⟨hs, rfl⟩ hv
        rcases (hTrPre s _).1 ▸ hv with ⟨⟨r1, s1⟩ | _, hm0, heq⟩
        · cases heq; exact hPreOut k t _ r1 s1 ((hPreOK k t s ht hk hs).post _ rfl ⟨hR1Fit (k + 1) s hs, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩ (.inl (r1, s1)) hm0)
        · cases heq)
    (by rintro t pv ⟨s, ids⟩ y v ht ⟨hs, rfl⟩ hv; rcases (hTrRes s pv y).1 ▸ hv with ⟨⟨r0, s0⟩, hm0, rfl⟩
        exact (hResOK t pv s y ht hs).post _ rfl ⟨hRPFit t pv s hs, trivial, trivial, trivial⟩ (r0, s0) hm0)
    (by rintro k t ⟨s, ids⟩ v ht hk ⟨hs, rfl⟩ hv; rcases (hTrPost s _).1 ▸ hv with ⟨⟨r0, s0⟩, hm0, rfl⟩
        exact (hPostOK k t s ht hk hs).post _ rfl ⟨hR2Fit (k + 1) s hs, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩ (r0, s0) hm0)
    hReachD
  exact ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩

end SharedDynFs2SimRC

end Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsCongr
