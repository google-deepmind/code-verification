/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.SpecLemmas.Game.BhShallowHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.CliKemFailCouplingHopAAux -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.Oom.Agree -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Relabel.GameEq
import Computational.Proofs.LibsignalCli.CliPqRetainedDirEq
import Computational.Proofs.LibsignalCli.Oom.Bias
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.LibsignalCli.Oom.Transfer
import Computational.Proofs.SpecLemmas.Game.StatementPq
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# HNDL CLI OOM Transfer, `L_bh` Query Bounds, and Hop A Send-Coin Projection

Proves three foundational bridges for the post-quantum HNDL CLI game (`cliPqHndlExp`):
1. **`stripCliSmCorr` & `L_bh` structural bounds:** running `A` against `cliHndlDrvImplM` (which
   refuses SM `corr-P`) is identical to running `stripCliSmCorr A` against standard `Dir.cliDrvSMM`,
   and the shallow wire adapter `L_bh` preserves both `CliGameAdversaryPerInstanceBounded`
   (`targetAdvPerInstanceBounded_L_bh`) and `CliNoSmCorr` (`targetNoSmCorr_L_bh_stripCliSmCorr`).
2. **HNDL OOM faithfulness, off-`bad` agreement, and advantage transfer:**
   `cliPqHndlExpFlagged_faithful`, `cliPqHndlExpFlagged_agree`,
   `cliPqHndlAdvantage_le_add_kemFail_and_badProb`, and `cliPqHndlAdvantage_le_add_kemFail`.
3. **Hop A send-coin log projection:** `cliPqHndlExpFlagged_sendTapes_eq_projCoinLogged`,
   equating `sendTapesOfInputs`-projected input logs of `cliPqHndlExpFlagged` to
   `coinBytes`-mapped send-coin logs of `cliPqHndlExpProjCoinLogged`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory (Measure lintegral_congr lintegral_indicator)
open OracleComp OracleSpec

open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoGames.SM (ConfigR GameState)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.SignalSession (CliRun CliSpecPqxdh Inputs PqParty)
open CryptoVerification.E2E (BHDrvM BHDrvMode BinState Bytes CliAdapterState CliDriverState
  CliDrvM CliDrvMT CliGameAdversary CliGameAdversaryPerInstanceBounded CliPartyDirInv CliPartyState
  CliRetainedStateInv L_bh ModelDriverInstance ModelDriverInstanceMeta PEParams SMSchemeRM
  UnreachedPqxdhPrimitives appendInitiateTape bhAlignTransForBob bhConfigSpkS bhDecodePreKeyMsgE
  bhDrvGuard bhDrvInstClean bhDrvInstClean_projCliDrv bhDrvKeyInd bhDrvKeyInd_step_proj
  bhGameSpec bhIdKeyOf bhInstIkACorrupted bhIsBobRecvSMQuery bhIsInstQueryWithSpqr bhLiftCli
  bhLiftCliM bhMetaAfterSM bhNoExtWithSpqr bhPartneredInTransitA bhPartneredInnerBytes
  bhShallowAdapterGameStep bhShallowAdapterImpl bhShallowQueryTarget bhSmDefaultWithSpqr
  bhTargetGameSpec challRM cliCoinsTape? cliConfigSpkS cliDrvStart_step_proj
  cliGameAdversaryReassoc cliGameDrSpec cliGameSmSpec cliGameSpec cliMapGameState cliOracleImplR_step
  cliOracleImplRM cliPartyStateB0 cliPqLenOk cliPqSend_dir_eq_proj cliPqSigsOf
  cliRetainedStateInv_init cliRetainedStateInv_of_spkLookup
  cliRunLogged cliRunPure deliverRM driverSomeInstanceWon driverSomeInstanceWon_projCliDrv injectRM
  liftQueryImplStateT2 liftStateT mkBundleEStrict mkKeysEStrict mkMeEStrict modelPrims oracleImplRM
  projCliDrv projInsts smSchemeCoinLogged transmitRM)
open CryptoVerification.E2E.Dir (cliDrvCtl cliDrvCtlM cliDrvImpl cliDrvImplM cliDrvSMM cliDrvStart
  cliDrvStartM cliPqInitM cliPqReceive cliPqReceiveM cliPqRecvM cliPqScheme cliPqSchemeM cliPqSend
  cliPqSendM cliRunStdSMM cliStepLocalSMM)
open CryptoVerification.E2E.Relabel.GameEq (epMgmt_st_trans mapSt mapSt_b mapSt_epMgmt
  mapSt_epoch mapSt_idx mapSt_inTransit mapSt_record mapSt_safeCh mapSt_st mapSt_win)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (BHDrvMCoinLogged CoinLogM
  cliDrvSMCoinLogged cliRunStdSMCoinLogged cliStepLocalSMCoinLogged sendTapesOfInputs
  sendTapesOfInputs_append sendTapesOfInputs_nil)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingHopAAux (dirDrvSMCoinLogged
  dirRunStdSMCoinLogged dirStepLocalSMCoinLogged)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhClassifyTarget)
open Computational.Proofs.LibsignalCli.Oom.Agree (GoodLog goodLog_append_iff)
open Computational.Proofs.LibsignalCli.Oom.Bias (boolBias_le_add_two_mul_of_boolDist_le)
open Computational.Proofs.LibsignalCli.Oom.Faithful (LogM cliDrvImplM_forgetS2 forgetS1_run
  forgetS2 forgetS2_bhLiftCliM forgetS2_run forgetS2_simulateQ forgetW forgetW_bind forgetW_liftM
  forgetW_pure instLawfulMonadWriterTList)
open Computational.Proofs.LibsignalCli.Oom.Transfer (boolDist_fst_le_add_prEvent_of_agree)
open Computational.Proofs.Hndl.CompCli.Defs (CliFsGuarded CliKemFailProbHndl
  CliKemFailProbHndlFullPcs CliNoSmCorr CliPqxdhHndlAdvantage CliPqxdhHndlFlagProb
  CliPqxdhHndlFullPcsAdvantage CliPqxdhHndlFullPcsFlagProb TargetFsGuarded TargetNoSmCorr
  allTestedSessionsFreshHndl bhHndlDrvKeyInd cliHndlDrvImpl cliHndlDrvImplCoinLogged
  cliHndlDrvImplM cliHndlDrvSMM cliHndlFullPcsDrvImplM cliPqHndlExp cliPqHndlExpFlagged
  cliPqHndlExpProjCoinLogged cliPqHndlFullPcsExp cliPqHndlFullPcsExpFlagged
  cliPqHndlFullPcsExpProjCoinLogged guardPostCorrCli guardPostCorrCliStep isCliSmCorrQuery
  isTargetSmCorrQuery runCliHndlDriver runCliHndlDriverLogged stripCliSmCorr)

namespace Computational.Proofs.Hndl.CompCli.HndlOomHopA

/-! ## 1. `guardPostCorrCli` equivalence, `FsGuarded`, and `L_bh` query-bound preservation -/

/-- HNDL monadic CLI driver with standard `Dir.cliDrvSMM` (identical to `cliHndlFullPcsDrvImplM`;
used both directly for full-PCS HNDL and after guarding post-compromise non-`corr` queries via
`guardPostCorrCli`). -/
@[expose] def cliHndlDrvImplStdSmM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option CryptoVerification.SignalSession.Outcome))
    (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvMT S l M)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (CliDrvMT S l M) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S l M) +
    (fun q => bhLiftCliM (M := M) (bhHndlDrvKeyInd S l P false q)) +
    cliDrvCtlM S l P runM W mode + cliDrvSMM S l runM qep decT encT ext

/-- `ProbComp` specialization of `cliHndlDrvImplStdSmM`. -/
@[expose] def cliHndlDrvImplStdSm (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (CliDrvM S l) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvM S l) +
    (fun q => bhLiftCli (bhHndlDrvKeyInd S l P false q)) +
    cliDrvCtlM S l P (cliRunPure run) W mode + cliDrvSMM S l (cliRunPure run) qep decT encT ext

def CorrSync {S : SignalPqxdh.Setup} {l : Nat}
    (corr : ℕ → Bool) (ds : CliDriverState S l) : Prop :=
  ∀ i, corr i = match ds.instGs[i]? with
    | some (some gs) => gs.tL.isSome
    | _ => false

private theorem corrSync_empty {S : SignalPqxdh.Setup} {l : Nat} :
    CorrSync (S := S) (l := l) (fun _ => false) {} := fun _ => by simp

private theorem corrSync_append_init {S : SignalPqxdh.Setup} {l : Nat}
    {corr : ℕ → Bool} {ds : CliDriverState S l} (hSync : CorrSync corr ds)
    (gsDir : Option (GameState CliPartyState (Plain l) Bytes))
    (htL : ∀ gs, gsDir = some gs → gs.tL = none)
    (bhInsts' : List (ModelDriverInstance S l)) (instMeta' : List (ModelDriverInstanceMeta S)) :
    CorrSync corr { ds with bhInsts := bhInsts', instMeta := instMeta',
                            instGs := ds.instGs ++ [gsDir] } := by
  intro j
  by_cases hlt : j < ds.instGs.length
  · rw [List.getElem?_append_left hlt]
    exact hSync j
  · have hnone : ds.instGs[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
    have hcj : corr j = false := by simpa [hnone] using hSync j
    rw [hcj, List.getElem?_append_right (Nat.le_of_not_lt hlt)]
    cases hsub : j - ds.instGs.length with
    | zero =>
      cases gsDir with
      | none => rfl
      | some gs => simp [htL gs rfl]
    | succ k => simp

private theorem corrSync_set_instGs {S : SignalPqxdh.Setup} {l : Nat}
    {corr : ℕ → Bool} {ds : CliDriverState S l} (hSync : CorrSync corr ds)
    {i : ℕ} {gs gs' : GameState CliPartyState (Plain l) Bytes}
    (hget : ds.instGs[i]? = some (some gs))
    (bhInsts' : List (ModelDriverInstance S l)) (instMeta' : List (ModelDriverInstanceMeta S)) :
    CorrSync (Function.update corr i gs'.tL.isSome)
      { ds with bhInsts := bhInsts', instMeta := instMeta',
                instGs := ds.instGs.set i (some gs') } := by
  have hi : i < ds.instGs.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
  intro j
  by_cases hji : j = i
  · subst hji
    simp [Function.update, List.getElem?_set_self hi]
  · rw [Function.update_of_ne hji, List.getElem?_set_ne (Ne.symm hji)]
    exact hSync j

private theorem epMgmt_tL_eq_none_hndl {St Msg C : Type}
    (s s₁ : GameState St Msg C) (Δ qep : ℕ) (P : Party) (bad : Bool)
    (htL : s.tL = none) (h : s.epMgmt Δ qep P bad = some s₁) : s₁.tL = none := by
  simp only [GameState.epMgmt, GameState.safeCh, CryptoGames.SM.healedBy, htL, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> injection h with h' <;> subst h' <;> first | rfl | exact htL

private def StepCorrSync {M : Type → Type} [Monad M] {S : SignalPqxdh.Setup} {l : Nat}
    {α : Type} (m : CliDrvMT S l M α) (ds : CliDriverState S l) (st : SignalPqxdh.KeyIndState S)
    (nextCorr : α → ℕ → Bool) : Prop :=
  ∀ {γ : Type} (k₁ k₂ : α → CliDriverState S l → SignalPqxdh.KeyIndState S → M γ),
    (∀ a ds' st', CorrSync (nextCorr a) ds' → k₁ a ds' st' = k₂ a ds' st') →
    (((m.run ds).run st) >>= fun z => k₁ z.1.1 z.1.2 z.2) =
      (((m.run ds).run st) >>= fun z => k₂ z.1.1 z.1.2 z.2)

private theorem StepCorrSync.pure {M : Type → Type} [Monad M] [LawfulMonad M]
    {S : SignalPqxdh.Setup} {l : Nat} {α : Type} (a : α)
    (ds : CliDriverState S l) (st : SignalPqxdh.KeyIndState S)
    (nextCorr : α → ℕ → Bool) (h : CorrSync (nextCorr a) ds) :
    StepCorrSync (pure a : CliDrvMT S l M α) ds st nextCorr := by
  intro γ k₁ k₂ hk
  simp only [StateT.run_pure, pure_bind]
  exact hk a ds st h

private theorem StepCorrSync.of_bind_const {M : Type → Type} [Monad M] [LawfulMonad M]
    {S : SignalPqxdh.Setup} {l : Nat} {α β : Type} (p : M β)
    (f : β → CliDrvMT S l M α) (ds : CliDriverState S l) (st : SignalPqxdh.KeyIndState S)
    (nextCorr : α → ℕ → Bool)
    (hf : ∀ x, StepCorrSync (f x) ds st nextCorr) :
    StepCorrSync ((StateT.lift (StateT.lift p) : CliDrvMT S l M β) >>= f) ds st nextCorr := by
  intro γ k₁ k₂ hk
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact congrArg (p >>= ·) (funext fun x => hf x k₁ k₂ hk)

private theorem StepCorrSync.of_lift1_bind {M : Type → Type} [Monad M] [LawfulMonad M]
    {S : SignalPqxdh.Setup} {l : Nat} {α β : Type}
    (p : StateT (SignalPqxdh.KeyIndState S) M β)
    (f : β → CliDrvMT S l M α) (ds : CliDriverState S l) (st : SignalPqxdh.KeyIndState S)
    (nextCorr : α → ℕ → Bool)
    (hf : ∀ x st', StepCorrSync (f x) ds st' nextCorr) :
    StepCorrSync ((StateT.lift p : CliDrvMT S l M β) >>= f) ds st nextCorr := by
  intro γ k₁ k₂ hk
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact congrArg (p.run st >>= ·) (funext fun ⟨x, st'⟩ => hf x st' k₁ k₂ hk)

private theorem cliDrvMT_run_liftM_prob {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] {S : SignalPqxdh.Setup} {l : Nat} {α : Type}
    (p : ProbComp α) (ds : CliDriverState S l) (st : SignalPqxdh.KeyIndState S) :
    (((liftM p : CliDrvMT S l M α).run ds).run st) =
      (liftM p : M α) >>= fun a => pure ((a, ds), st) := by
  show ((StateT.lift (StateT.lift (liftM p : M α))).run ds).run st = _
  simp [StateT.run_lift, StateT.run_bind, map_eq_bind_pure_comp]

private theorem stepCorrSync_cliDrvStartM {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option CryptoVerification.SignalSession.Outcome))
    (W : PEParams) (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S)
    {corr : ℕ → Bool} {ds : CliDriverState S l} (hSync : CorrSync corr ds)
    (st : SignalPqxdh.KeyIndState S) :
    StepCorrSync (cliDrvStartM S l P runM W mode sid) ds st (fun _ => corr) := by
  intro γ k₁ k₂ hk
  unfold cliDrvStartM
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases bhDrvGuard ds.toModelDriverState sid with
  | none =>
    simp only [StateT.run_pure, pure_bind]
    exact hk none ds st hSync
  | some g =>
    rcases g with ⟨hdr, bnd, u_resp, j_resp⟩
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun r1 => ?_)
    rcases r1 with ⟨⟨resp1, st1⟩, st_1⟩
    cases resp1 <;> try (dsimp only; simp only [StateT.run_pure, pure_bind]; exact hk none ds st_1 hSync)
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun r2 => ?_)
    rcases r2 with ⟨⟨resp2, st2⟩, st_2⟩
    cases resp2 <;> try (dsimp only; simp only [StateT.run_pure, pure_bind]; exact hk none ds st_2 hSync)
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun ⟨t_dr, st_3⟩ => ?_)
    cases ds.initTapes.find? (fun (s, _, _, _) => s == sid) with
    | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
    | some it =>
      rcases it with ⟨_, u_init, _, t_init⟩
      dsimp only
      cases st2.principals.find? (fun (idx, _) => idx == u_init.val) with
      | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
      | some ip =>
        rcases ip with ⟨_, initPrinEntry⟩
        dsimp only
        cases st2.principals.find? (fun (idx, _) => idx == u_resp.val) with
        | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
        | some rp =>
          rcases rp with ⟨_, respPrinEntry⟩
          dsimp only
          cases st2.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
          | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
          | some spk =>
            rcases spk with ⟨_, respSpkEntry⟩
            dsimp only
            let tailM : SignalPqxdh.KeyIndState S → Option (Option (ℕ × SignalPqxdh.Bytes)) →
                CliDrvMT S l M (Option ℕ) :=
              fun st' opkSk? => do
                let some opkOpt := opkSk? | return none
                let some meA := mkMeEStrict u_init.val initPrinEntry.secIKA0 | return none
                let some meB := mkMeEStrict u_resp.val respPrinEntry.secIKA0 | return none
                let some keysB := mkKeysEStrict j_resp.val respSpkEntry opkOpt | return none
                let some bundleE := mkBundleEStrict u_resp.val bnd | return none
                let dA : PqParty :=
                  { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB),
                    session := none, signed := [], oneTime := [], kyberOneTime := [],
                    kyberLastResort := [] }
                let some stA0 ←
                  StateT.lift (StateT.lift (cliPqInitM runM W dA bundleE
                    (appendInitiateTape t_init t_dr)))
                  | return none
                let stB0Bin : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                let bi0 : ModelDriverInstance S l :=
                  { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                    meA := meA, meB := meB, keysB := keysB, stA0 := stA0.bin, stB0 := stB0Bin, gs := none }
                let stB0 := cliPartyStateB0 W bi0 (cliPqSigsOf st2 bi0)
                let scheme := cliPqSchemeM runM l bi0 stA0 stB0
                let gsDir :=
                  (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB ‹_›).map
                    (fun b => scheme.initState () b)
                let gs := gsDir.map (cliMapGameState CliPartyState.bin)
                let bi : ModelDriverInstance S l := { bi0 with gs := gs }
                let im0 : ModelDriverInstanceMeta S :=
                  { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
                StateT.lift (set st')
                set { ds with bhInsts := ds.bhInsts ++ [bi], instMeta := ds.instMeta ++ [im0],
                              instGs := ds.instGs ++ [gsDir] }
                return some ds.bhInsts.length
            have htail : ∀ st' opkSk?,
                (((tailM st' opkSk?).run ds).run st_3 >>= fun z => k₁ z.1.1 z.1.2 z.2) =
                (((tailM st' opkSk?).run ds).run st_3 >>= fun z => k₂ z.1.1 z.1.2 z.2) := by
              intro st' opkSk?
              dsimp only [tailM]
              cases opkSk? with
              | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
              | some opkOpt =>
                dsimp only
                cases mkMeEStrict u_init.val initPrinEntry.secIKA0 with
                | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
                | some meA =>
                  dsimp only
                  cases mkMeEStrict u_resp.val respPrinEntry.secIKA0 with
                  | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
                  | some meB =>
                    dsimp only
                    cases mkKeysEStrict j_resp.val respSpkEntry opkOpt with
                    | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
                    | some keysB =>
                      dsimp only
                      cases mkBundleEStrict u_resp.val bnd with
                      | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
                      | some bundleE =>
                        dsimp only
                        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
                        refine congrArg (_ >>= ·) (funext fun stA0? => ?_)
                        cases stA0? with
                        | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
                        | some stA0 =>
                          simp only [StateT.run_bind, StateT.run_lift, StateT.run_set,
                            StateT.run_pure, pure_bind]
                          refine hk _ _ st' (corrSync_append_init hSync _ (fun gs hgs => ?_) _ _)
                          rcases Option.map_eq_some_iff.mp hgs with ⟨b, _, rfl⟩
                          rfl
            cases hdr.opkId? with
            | none => exact htail st2 (some none)
            | some opkId =>
              dsimp only
              cases st2.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat)) with
              | none => simp only [StateT.run_pure, pure_bind]; exact hk none ds st_3 hSync
              | some oe =>
                dsimp only
                by_cases hcons : (!oe.2.consumed) = true
                · simp only [hcons, ↓reduceIte]
                  exact htail
                    { st2 with opkEntries := st2.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) =>
                        if idx == (u_resp.val, j_resp.val, opkId.toNat) then (idx, { e with consumed := true })
                        else (idx, e)) }
                    (some (some (opkId.toNat, oe.2.opkSk)))
                · simp only [hcons, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
                  exact hk none ds st_3 hSync

private theorem cliOracleImplRM_nonCorr_tL_cont {M : Type → Type} [Monad M] [LawfulMonad M]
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
    split_ifs
    · simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    · simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine congrArg (_ >>= ·) (funext fun ⟨coins, bad⟩ => ?_)
      cases hep : gs.epMgmt Δ qep P bad with
      | none => simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
      | some s₁ =>
        have htL1 := epMgmt_tL_eq_none_hndl gs s₁ Δ qep P bad htL hep
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine congrArg (_ >>= ·) (funext fun sc => ?_)
        simp only [StateT.run_set, StateT.run_pure, pure_bind]
        exact hnonCorr _ _ htL1
  · change ((challRM sm Δ qep cfg (P, m₀, m₁, r)).run gs >>= k₁) =
      ((challRM sm Δ qep cfg (P, m₀, m₁, r)).run gs >>= k₂)
    unfold challRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases h1 : (!cfg.sendOK gs P) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : gs.win = true
      · simp only [h2, ↓reduceIte, StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
      · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine congrArg (_ >>= ·) (funext fun ⟨coins, bad⟩ => ?_)
        cases hep : gs.epMgmt Δ qep P bad with
        | none => simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
        | some s₁ =>
          have htL1 := epMgmt_tL_eq_none_hndl gs s₁ Δ qep P bad htL hep
          dsimp only
          by_cases h3 : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P)) = true
          · simp only [h3, ↓reduceIte, StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
          · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte,
              StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
            refine congrArg (_ >>= ·) (funext fun sc => ?_)
            simp only [StateT.run_set, StateT.run_pure, pure_bind]
            exact hnonCorr _ _ htL1
  · change ((deliverRM sm cfg (P, c)).run gs >>= k₁) =
      ((deliverRM sm cfg (P, c)).run gs >>= k₂)
    unfold deliverRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    · cases gs.inTransit P.other c with
      | none => simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
      | some rec =>
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine congrArg (_ >>= ·) (funext fun rc => ?_)
        refine congrArg (_ >>= ·) (funext fun out => ?_)
        cases out with
        | none =>
          dsimp only
          by_cases hdw : (cfg.base.deliverWin && cfg.must gs P rec) = true
          · simp only [hdw, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            exact hnonCorr _ _ htL
          · simp only [Bool.eq_false_iff.mpr hdw, Bool.false_eq_true, ↓reduceIte,
              StateT.run_pure, pure_bind]
            exact hnonCorr _ _ htL
        | some val =>
          rcases val with ⟨st', t', i', m'⟩
          dsimp only
          by_cases hdw : (cfg.base.deliverWin && cfg.must gs P rec &&
              !decide ((t', i', m') = (rec.pos.epoch, rec.pos.idx, rec.msg))) = true
          · simp only [hdw, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            exact hnonCorr _ _ htL
          · simp only [Bool.eq_false_iff.mpr hdw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              StateT.run_set, StateT.run_pure, pure_bind]
            exact hnonCorr _ _ htL
  · change ((injectRM sm Δ qep cfg (P, c)).run gs >>= k₁) =
      ((injectRM sm Δ qep cfg (P, c)).run gs >>= k₂)
    unfold injectRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine congrArg (_ >>= ·) (funext fun rc => ?_)
      refine congrArg (_ >>= ·) (funext fun out => ?_)
      cases out with
      | none => simp only [StateT.run_pure, pure_bind]; exact hnonCorr _ gs htL
      | some val =>
        rcases val with ⟨st', t', i', m'⟩
        dsimp only
        by_cases h1 : qep + 1 < t'
        · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hnonCorr _ _ htL
        · simp only [h1, ↓reduceIte]
          by_cases h2 : gs.trivial Δ { sender := P.other, epoch := t', idx := i' } = true
          · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            exact hnonCorr _ _ htL
          · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : cfg.base.injectFull t' = true
            · simp only [h3, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
              exact hnonCorr _ _ htL
            · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte,
                StateT.run_pure, pure_bind]
              exact hnonCorr _ _ htL

private theorem cliOracleImplRM_corr_tL_cont {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] (hlift : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : M α) = pure a)
    {Key St' St Msg Coins RCoins C γ : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (proj : St' → St) (sm : SMSchemeRM M Key St' Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C)
    (P : Party) (gs : GameState St' Msg C)
    (k₁ k₂ : Option St × GameState St' Msg C → M γ)
    (hnone : ∀ gs', gs'.tL = gs.tL → k₁ (none, gs') = k₂ (none, gs'))
    (hsome : ∀ st gs', gs'.tL.isSome = true → k₁ (some st, gs') = k₂ (some st, gs')) :
    (((cliOracleImplRM proj sm Δ qep cfg (.inr P)).run gs) >>= k₁) =
      (((cliOracleImplRM proj sm Δ qep cfg (.inr P)).run gs) >>= k₂) := by
  change ((liftM ((Option.map proj <$> CryptoGames.SM.corrR cfg P).run gs) : M _) >>= k₁) =
    ((liftM ((Option.map proj <$> CryptoGames.SM.corrR cfg P).run gs) : M _) >>= k₂)
  rw [StateT.run_map]
  unfold CryptoGames.SM.corrR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hcond : (gs.win || !(gs.corrAllowed P) || (cfg.r1 && CryptoGames.SM.inWindow gs P) || !(cfg.corrOK gs P)) = true
  · simp only [hcond, ↓reduceIte, StateT.run_pure, map_pure, Option.map_none, hlift, pure_bind]
    exact hnone gs rfl
  · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_set, StateT.run_pure, pure_bind, map_pure, Option.map_some, hlift]
    exact hsome (proj (gs.st P)) (gs.afterCorr P) rfl

private theorem bhAlignTransForBob_tL {St Msg : Type} (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes) (gs : GameState St Msg Bytes) :
    (bhAlignTransForBob bobAcc regIdA hdr c gs).tL = gs.tL := by
  unfold bhAlignTransForBob
  split_ifs
  · rfl
  · cases bhPartneredInnerBytes true regIdA hdr c <;> rfl

private theorem simulateQ_oc_query_hndl {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp [OracleSpec.query]

private theorem stepCorrSync_cliRunStdSMM {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] (hlift : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : M α) = pure a)
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option CryptoVerification.SignalSession.Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {corr : ℕ → Bool} {ds : CliDriverState S l} (hSync : CorrSync corr ds)
    (st : SignalPqxdh.KeyIndState S)
    (i : ℕ) (bi : ModelDriverInstance S l) (im : ModelDriverInstanceMeta S)
    (gs : GameState CliPartyState (Plain l) Bytes)
    (hget : ds.instGs[i]? = some (some gs))
    (sq : (cliGameSmSpec l (BitVec 512)).Domain)
    (hpre : ∀ qn, sq = .inl qn → gs.tL = none) :
    StepCorrSync (cliRunStdSMM S l runM qep decT encT ds i bi im gs sq) ds st
      (fun r => match sq with
        | .inl _ => corr
        | .inr _ => if r.isSome then Function.update corr i true else corr) := by
  cases sq with
  | inl qn =>
    intro γ k₁ k₂ hk
    unfold cliRunStdSMM
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    have htL : gs.tL = none := hpre qn rfl
    have hgsIn_tL : (match (Sum.inl qn : (cliGameSmSpec l (BitVec 512)).Domain) with
        | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs
        | _ => gs).tL = none := by
      rcases qn with ((_ | _) | ⟨p, c⟩) | _ <;> try exact htL
      cases p
      · exact htL
      · rw [bhAlignTransForBob_tL]; exact htL
    refine cliOracleImplRM_nonCorr_tL_cont CliPartyState.bin _ (2 + 1) qep _ qn _ hgsIn_tL _ _
      fun r gsOut htLOut => ?_
    simp only [StateT.run_set, StateT.run_pure, pure_bind]
    have hci : corr i = false := by
      have h1 := hSync i
      rw [hget] at h1
      simpa [htL] using h1
    have hfin : ∀ (gsF : GameState CliPartyState (Plain l) Bytes), gsF.tL = none →
        CorrSync corr
          { ds with
            bhInsts := ds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin gsF) },
            instMeta := ds.instMeta.set i (bhMetaAfterSM ds.toModelDriverState bi im (.inl qn) r),
            instGs := ds.instGs.set i (some gsF) } := by
      intro gsF hF
      have hupd : Function.update corr i gsF.tL.isSome = corr := by
        rw [hF, Option.isSome_none, ← hci, Function.update_eq_self]
      have hcs := corrSync_set_instGs (gs' := gsF) hSync hget
        (ds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin gsF) })
        (ds.instMeta.set i (bhMetaAfterSM ds.toModelDriverState bi im (.inl qn) r))
      rwa [hupd] at hcs
    refine hk r _ st ?_
    refine hfin _ ?_
    rcases qn with ((_ | _) | ⟨p, c⟩) | _ <;> try exact htLOut
    cases p with
    | A => exact htLOut
    | B =>
      cases r with
      | none => exact htLOut
      | some rr =>
        cases rr with
        | rejected => exact htLOut
        | accepted _ _ _ =>
          dsimp only
          cases (bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs).inTransit .A c <;>
            exact htLOut
  | inr P =>
    intro γ k₁ k₂ hk
    unfold cliRunStdSMM
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine cliOracleImplRM_corr_tL_cont hlift CliPartyState.bin _ (2 + 1) qep _ P gs _ _
      (fun gsOut htLOut => ?_) (fun stOut gsOut htLOut => ?_)
    · simp only [StateT.run_set, StateT.run_pure, pure_bind]
      have hci : corr i = gsOut.tL.isSome := by
        have h1 := hSync i
        rw [hget] at h1
        simpa [htLOut] using h1
      have hupd : Function.update corr i gsOut.tL.isSome = corr := by
        rw [← hci, Function.update_eq_self]
      refine hk none _ st ?_
      have hcs := corrSync_set_instGs (gs' := gsOut) hSync hget
        (ds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin gsOut) })
        (ds.instMeta.set i (bhMetaAfterSM (PQC := BitVec 512) ds.toModelDriverState bi im (.inr P) none))
      rw [hupd] at hcs
      simpa using hcs
    · simp only [StateT.run_set, StateT.run_pure, pure_bind]
      refine hk (some stOut) _ st ?_
      have hcs := corrSync_set_instGs (gs' := gsOut) hSync hget
        (ds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin gsOut) })
        (ds.instMeta.set i (bhMetaAfterSM (PQC := BitVec 512) ds.toModelDriverState bi im (.inr P) (some stOut)))
      rw [htLOut] at hcs
      simpa using hcs

private theorem stepCorrSync_cliStepLocalSMM {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] (hlift : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : M α) = pure a)
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option CryptoVerification.SignalSession.Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {corr : ℕ → Bool} {ds : CliDriverState S l} (hSync : CorrSync corr ds)
    (st : SignalPqxdh.KeyIndState S)
    (i : ℕ) (bi : ModelDriverInstance S l) (im : ModelDriverInstanceMeta S)
    (gs : GameState CliPartyState (Plain l) Bytes)
    (hget : ds.instGs[i]? = some (some gs))
    (sq : (cliGameSmSpec l (BitVec 512)).Domain)
    (hpre : ∀ qn, sq = .inl qn → gs.tL = none) :
    StepCorrSync (cliStepLocalSMM S l runM qep decT encT ds i bi im gs sq) ds st
      (fun r => match sq with
        | .inl _ => corr
        | .inr _ => if r.isSome then Function.update corr i true else corr) := by
  rcases sq with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | P
  · exact stepCorrSync_cliRunStdSMM hlift S l runM qep decT encT hSync st i bi im gs hget _ hpre
  · exact stepCorrSync_cliRunStdSMM hlift S l runM qep decT encT hSync st i bi im gs hget _ hpre
  · cases p
    · dsimp only [cliStepLocalSMM]
      split_ifs
      · exact StepCorrSync.pure none ds st _ hSync
      · exact stepCorrSync_cliRunStdSMM hlift S l runM qep decT encT hSync st i bi im gs hget _ hpre
    · dsimp only [cliStepLocalSMM]
      split_ifs
      · exact StepCorrSync.pure none ds st _ hSync
      · exact stepCorrSync_cliRunStdSMM hlift S l runM qep decT encT hSync st i bi im gs hget _ hpre
  · cases p
    · dsimp only [cliStepLocalSMM]
      split_ifs
      · exact StepCorrSync.pure none ds st _ hSync
      · exact stepCorrSync_cliRunStdSMM hlift S l runM qep decT encT hSync st i bi im gs hget _ hpre
    · dsimp only [cliStepLocalSMM]
      split_ifs
      · exact StepCorrSync.pure none ds st _ hSync
      · exact StepCorrSync.pure none ds st _ hSync
      · exact stepCorrSync_cliRunStdSMM hlift S l runM qep decT encT hSync st i bi im gs hget _ hpre
  · exact stepCorrSync_cliRunStdSMM hlift S l runM qep decT encT hSync st i bi im gs hget _ hpre

theorem simulateQ_cliHndlDrvImplM_eq_guardPostCorrCli {M : Type → Type} [Monad M] [LawfulMonad M]
    [MonadLiftT ProbComp M] (hlift : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : M α) = pure a)
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option CryptoVerification.SignalSession.Outcome))
    (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvMT S l M))
    (hext : ∀ q ds st, ((ext q).run ds).run st = pure ((bhSmDefaultWithSpqr q, ds), st))
    (mode : BHDrvMode S)
    {α : Type} (oa : OracleComp (cliGameSpec S l (BitVec 512)) α)
    (corr : ℕ → Bool) (ds : CliDriverState S l) (st : SignalPqxdh.KeyIndState S)
    (hSync : CorrSync corr ds) :
    ((simulateQ (cliHndlDrvImplM S l P runM W qep decT encT ext mode) oa).run ds).run st =
      ((simulateQ (cliHndlDrvImplStdSmM S l P runM W qep decT encT ext mode)
        ((simulateQ guardPostCorrCliStep oa).run' corr)).run ds).run st := by
  induction oa using OracleComp.inductionOn generalizing corr ds st with
  | pure a =>
    simp [StateT.run'_eq, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    conv_rhs => rw [StateT.run'_eq, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    conv_lhs => rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind]
    rcases q with ((qu | qk) | qc) | ⟨i, qs⟩
    · dsimp only [guardPostCorrCliStep]
      rw [StateT.run_lift, bind_assoc, simulateQ_bind, simulateQ_oc_query_hndl,
        StateT.run_bind, StateT.run_bind]
      change (((liftM (query (spec := unifSpec) qu : ProbComp _) : CliDrvMT S l M _).run ds).run st >>= _) =
        (((liftM (query (spec := unifSpec) qu : ProbComp _) : CliDrvMT S l M _).run ds).run st >>= _)
      rw [cliDrvMT_run_liftM_prob, bind_assoc, bind_assoc]
      refine congrArg (_ >>= ·) (funext fun r => ?_)
      simp only [pure_bind]
      simpa only [StateT.run'_eq] using ih r corr ds st hSync
    · dsimp only [guardPostCorrCliStep]
      rw [StateT.run_lift, bind_assoc, simulateQ_bind, simulateQ_oc_query_hndl,
        StateT.run_bind, StateT.run_bind]
      change (((bhLiftCliM (M := M) (bhHndlDrvKeyInd S l P false qk)).run ds).run st >>= _) =
        (((bhLiftCliM (M := M) (bhHndlDrvKeyInd S l P false qk)).run ds).run st >>= _)
      unfold bhLiftCliM
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind]
      refine congrArg (_ >>= ·) (funext fun ⟨⟨r, mds'⟩, st'⟩ => ?_)
      have hSync' : CorrSync corr { ds with toModelDriverState := mds' } := hSync
      simpa only [StateT.run'_eq] using ih r corr { ds with toModelDriverState := mds' } st' hSync'
    · cases qc with
      | startDR sid =>
        dsimp only [guardPostCorrCliStep]
        rw [StateT.run_lift, bind_assoc, simulateQ_bind, simulateQ_oc_query_hndl,
          StateT.run_bind, StateT.run_bind]
        exact stepCorrSync_cliDrvStartM S l P runM W mode sid hSync st
          (fun r ds' st' => ((simulateQ (cliHndlDrvImplM S l P runM W qep decT encT ext mode) (k r)).run ds').run st')
          (fun r ds' st' => ((simulateQ (cliHndlDrvImplStdSmM S l P runM W qep decT encT ext mode)
            (pure (r, corr) >>= fun a => (fun x => x.1) <$> (simulateQ guardPostCorrCliStep (k a.1)).run a.2)).run ds').run st')
          fun r ds' st' hSync' => by
            simp only [pure_bind]
            simpa only [StateT.run'_eq] using ih r corr ds' st' hSync'
    · rcases qs with qn | qp
      · dsimp only [guardPostCorrCliStep]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        have hci := hSync i
        by_cases hc : corr i = true
        · simp only [hc, ↓reduceIte, StateT.run_pure, pure_bind]
          rw [hc] at hci
          cases hget : ds.instGs[i]? with
          | none => simp [hget] at hci
          | some gsOpt =>
            cases gsOpt with
            | none => simp [hget] at hci
            | some gs =>
              rw [hget] at hci
              have hStep : ((cliHndlDrvImplM S l P runM W qep decT encT ext mode
                  (.inr ⟨i, .inl qn⟩)).run ds).run st =
                  pure ((bhSmDefaultWithSpqr (.inl qn), ds), st) := by
                simp only [cliHndlDrvImplM, cliHndlDrvSMM, QueryImpl.add_apply_inr, StateT.run_bind,
                  StateT.run_get, pure_bind, hget, ← hci, Bool.not_false, Bool.true_and, ↓reduceIte,
                  StateT.run_pure]
              rw [hStep, pure_bind]
              simpa only [StateT.run'_eq] using ih (bhSmDefaultWithSpqr (.inl qn)) corr ds st hSync
        · have hcF : corr i = false := Bool.eq_false_iff.mpr hc
          simp only [hcF, Bool.false_eq_true, ↓reduceIte, StateT.run_lift, bind_assoc,
            simulateQ_bind, simulateQ_oc_query_hndl, StateT.run_bind, pure_bind]
          change (((cliHndlDrvSMM S l runM qep decT encT ext ⟨i, .inl qn⟩).run ds).run st >>= _) =
            (((cliDrvSMM S l runM qep decT encT ext ⟨i, .inl qn⟩).run ds).run st >>= _)
          unfold cliHndlDrvSMM cliDrvSMM
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          rw [hcF] at hci
          cases hget : ds.instGs[i]? with
          | none =>
            dsimp only
            split_ifs
            · simp only [StateT.run_pure, pure_bind]
              simpa only [StateT.run'_eq] using ih _ corr ds st hSync
            · cases ds.bhInsts[i]? with
              | none =>
                simp only [StateT.run_pure, pure_bind]
                simpa only [StateT.run'_eq] using ih _ corr ds st hSync
              | some bi =>
                cases ds.instMeta[i]? with
                | none =>
                  simp only [StateT.run_pure, pure_bind]
                  simpa only [StateT.run'_eq] using ih _ corr ds st hSync
                | some im =>
                  dsimp only
                  split_ifs
                  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    simpa only [StateT.run'_eq] using ih _ corr _ st (by exact hSync)
                  · simp only [StateT.run_bind, hext, pure_bind, StateT.run_set, StateT.run_pure]
                    simpa only [StateT.run'_eq] using ih _ corr _ st (by exact hSync)
          | some gsOpt =>
            cases gsOpt with
            | none =>
              dsimp only
              split_ifs
              · simp only [StateT.run_pure, pure_bind]
                simpa only [StateT.run'_eq] using ih _ corr ds st hSync
              · cases ds.bhInsts[i]? with
                | none =>
                  simp only [StateT.run_pure, pure_bind]
                  simpa only [StateT.run'_eq] using ih _ corr ds st hSync
                | some bi =>
                  cases ds.instMeta[i]? with
                  | none =>
                    simp only [StateT.run_pure, pure_bind]
                    simpa only [StateT.run'_eq] using ih _ corr ds st hSync
                  | some im =>
                    dsimp only
                    split_ifs
                    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                      simpa only [StateT.run'_eq] using ih _ corr _ st (by exact hSync)
                    · simp only [StateT.run_bind, hext, pure_bind, StateT.run_set, StateT.run_pure]
                      simpa only [StateT.run'_eq] using ih _ corr _ st (by exact hSync)
            | some gs =>
              rw [hget] at hci
              have htL : gs.tL = none := by cases h : gs.tL <;> simp [h] at hci; rfl
              simp only [← hci, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · simp only [StateT.run_pure, pure_bind]
                simpa only [StateT.run'_eq] using ih _ corr ds st hSync
              · cases ds.bhInsts[i]? with
                | none =>
                  simp only [StateT.run_pure, pure_bind]
                  simpa only [StateT.run'_eq] using ih _ corr ds st hSync
                | some bi =>
                  cases ds.instMeta[i]? with
                  | none =>
                    simp only [StateT.run_pure, pure_bind]
                    simpa only [StateT.run'_eq] using ih _ corr ds st hSync
                  | some im =>
                    dsimp only
                    split_ifs
                    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                      simpa only [StateT.run'_eq] using ih _ corr _ st (by exact hSync)
                    · exact stepCorrSync_cliStepLocalSMM hlift S l runM qep decT encT hSync st i bi im gs
                        hget (.inl qn) (fun _ _ => htL)
                        (fun r ds' st' => ((simulateQ (cliHndlDrvImplM S l P runM W qep decT encT ext mode) (k r)).run ds').run st')
                        (fun r ds' st' => ((simulateQ (cliHndlDrvImplStdSmM S l P runM W qep decT encT ext mode)
                          ((fun x => x.1) <$> (simulateQ guardPostCorrCliStep (k r)).run corr)).run ds').run st')
                        fun r ds' st' hSync' => by
                          simpa only [StateT.run'_eq] using ih r corr ds' st' hSync'
      · dsimp only [guardPostCorrCliStep]
        rw [StateT.run_bind, StateT.run_lift, bind_assoc, bind_assoc]
        simp_rw [pure_bind]
        rw [simulateQ_bind, simulateQ_oc_query_hndl, StateT.run_bind, StateT.run_bind]
        change (((cliHndlDrvSMM S l runM qep decT encT ext ⟨i, .inr qp⟩).run ds).run st >>= _) =
          (((cliDrvSMM S l runM qep decT encT ext ⟨i, .inr qp⟩).run ds).run st >>= _)
        unfold cliHndlDrvSMM cliDrvSMM
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        have hPost : ∀ (r : Option BinState) (ds' : CliDriverState S l) (st' : SignalPqxdh.KeyIndState S),
            CorrSync (if r.isSome then Function.update corr i true else corr) ds' →
            ((simulateQ (cliHndlDrvImplM S l P runM W qep decT encT ext mode) (k r)).run ds').run st' =
            ((simulateQ (cliHndlDrvImplStdSmM S l P runM W qep decT encT ext mode)
              (do
                let p ← ((if r.isSome = true then do
                    modify fun (c : ℕ → Bool) => Function.update c i true
                    pure r
                  else pure r) : StateT (ℕ → Bool) (OracleComp (cliGameSpec S l (BitVec 512))) _).run corr
                (fun (x : α × (ℕ → Bool)) => x.1) <$> (simulateQ guardPostCorrCliStep (k p.1)).run p.2)).run ds').run st' := by
          intro r ds' st' hSync'
          cases r with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
              pure_bind] at hSync' ⊢
            simpa only [StateT.run'_eq] using ih none corr ds' st' hSync'
          | some binSt =>
            simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind, StateT.run_modify,
              StateT.run_pure, pure_bind] at hSync' ⊢
            simpa only [StateT.run'_eq] using ih (some binSt) (Function.update corr i true) ds' st' hSync'
        cases hget : ds.instGs[i]? with
        | none =>
          dsimp only
          split_ifs
          · simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
          · cases ds.bhInsts[i]? with
            | none => simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
            | some bi =>
              cases ds.instMeta[i]? with
              | none => simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
              | some im =>
                dsimp only
                split_ifs
                · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                  exact hPost none _ st (by exact hSync)
                · simp only [StateT.run_bind, hext, pure_bind, StateT.run_set, StateT.run_pure]
                  exact hPost none _ st (by exact hSync)
        | some gsOpt =>
          cases gsOpt with
          | none =>
            dsimp only
            split_ifs
            · simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
            · cases ds.bhInsts[i]? with
              | none => simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
              | some bi =>
                cases ds.instMeta[i]? with
                | none => simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
                | some im =>
                  dsimp only
                  split_ifs
                  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    exact hPost none _ st (by exact hSync)
                  · simp only [StateT.run_bind, hext, pure_bind, StateT.run_set, StateT.run_pure]
                    exact hPost none _ st (by exact hSync)
          | some gs =>
            simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
            · cases ds.bhInsts[i]? with
              | none => simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
              | some bi =>
                cases ds.instMeta[i]? with
                | none => simp only [StateT.run_pure, pure_bind]; exact hPost none ds st hSync
                | some im =>
                  dsimp only
                  split_ifs
                  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                    exact hPost none _ st (by exact hSync)
                  · exact stepCorrSync_cliStepLocalSMM hlift S l runM qep decT encT hSync st i bi im gs
                      hget (.inr qp) (fun _ h => by cases h)
                      (fun r ds' st' => ((simulateQ (cliHndlDrvImplM S l P runM W qep decT encT ext mode) (k r)).run ds').run st')
                      (fun r ds' st' => ((simulateQ (cliHndlDrvImplStdSmM S l P runM W qep decT encT ext mode)
                        (do
                          let p ← ((if r.isSome = true then do
                              modify fun (c : ℕ → Bool) => Function.update c i true
                              pure r
                            else pure r) : StateT (ℕ → Bool) (OracleComp (cliGameSpec S l (BitVec 512))) _).run corr
                          (fun (x : α × (ℕ → Bool)) => x.1) <$> (simulateQ guardPostCorrCliStep (k p.1)).run p.2)).run ds').run st')
                      hPost

theorem simulateQ_cliHndlDrvImpl_eq_guardPostCorrCli (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l))
    (hext : ∀ q ds st, ((ext q).run ds).run st = pure ((bhSmDefaultWithSpqr q, ds), st))
    (mode : BHDrvMode S)
    {α : Type} (oa : OracleComp (cliGameSpec S l (BitVec 512)) α)
    (corr : ℕ → Bool) (ds : CliDriverState S l) (st : SignalPqxdh.KeyIndState S)
    (hSync : CorrSync corr ds) :
    ((simulateQ (cliHndlDrvImpl S l P run W qep decT encT ext mode) oa).run ds).run st =
      ((simulateQ (cliHndlDrvImplStdSm S l P run W qep decT encT ext mode)
        ((simulateQ guardPostCorrCliStep oa).run' corr)).run ds).run st :=
  simulateQ_cliHndlDrvImplM_eq_guardPostCorrCli (fun _ => rfl) S l P (cliRunPure run) W qep decT encT ext hext
    mode oa corr ds st hSync

theorem cliPqHndlExp_eq_fullPcs_guardPostCorrCli (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) :
    cliPqHndlExp S run X W l qep decT encT A =
      cliPqHndlFullPcsExp S run X W l qep decT encT (guardPostCorrCli A) := by
  unfold cliPqHndlExp cliPqHndlFullPcsExp runCliHndlDriver guardPostCorrCli
  dsimp only
  refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun b => ?_)
  rw [simulateQ_cliHndlDrvImpl_eq_guardPostCorrCli S l (modelPrims X W) run W qep decT encT
    bhNoExtWithSpqr (fun _ _ _ => rfl) (fun _ _ _ _ _ => some b) A.run (fun _ => false) {}
    (SignalPqxdh.KeyIndState.empty S true) corrSync_empty]
  rfl

theorem cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) :
    cliPqHndlExpFlagged S run X W l qep decT encT A =
      cliPqHndlFullPcsExpFlagged S run X W l qep decT encT (guardPostCorrCli A) := by
  unfold cliPqHndlExpFlagged cliPqHndlFullPcsExpFlagged runCliHndlDriverLogged guardPostCorrCli
  dsimp only
  refine congrArg ((liftM ($ᵗ Bool : ProbComp Bool) : LogM Bool) >>= ·) (funext fun b => ?_)
  have hext : ∀ q ds st,
      (((liftQueryImplStateT2 (m := ProbComp) (n := LogM)
          (bhNoExtWithSpqr : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l)) q).run ds).run st) =
        pure ((bhSmDefaultWithSpqr q, ds), st) := fun _ _ _ => rfl
  have hlift : ∀ {α : Type} (a : α), (liftM (pure a : ProbComp α) : LogM α) = pure a := fun _ => by
    ext; simp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
  rw [simulateQ_cliHndlDrvImplM_eq_guardPostCorrCli hlift S l (modelPrims X W) (cliRunLogged run) W qep
    decT encT _ hext (fun _ _ _ _ _ => some b) A.run (fun _ => false) {}
    (SignalPqxdh.KeyIndState.empty S true) corrSync_empty]
  rfl

theorem cliFsGuarded_guardPostCorrCli {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (A : CliGameAdversary S ℓ PQC) :
    CliFsGuarded (fun _ => false) (guardPostCorrCli A).run := by
  have hgen : ∀ {α : Type} (oa : OracleComp (cliGameSpec S ℓ PQC) α) (c : ℕ → Bool),
      CliFsGuarded c ((simulateQ guardPostCorrCliStep oa).run' c) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro c
      simp only [StateT.run'_eq, simulateQ_pure, StateT.run_pure, map_pure]
      trivial
    | query_bind q k ih =>
      intro c
      rw [StateT.run'_eq, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rcases q with ((qu | qk) | qc) | ⟨i, qs⟩
      · dsimp only [guardPostCorrCliStep]
        rw [StateT.run_lift, bind_assoc]
        change CliFsGuarded c (OracleComp.queryBind (.inl (.inl (.inl qu))) fun r =>
          pure (r, c) >>= fun a => (fun x => x.1) <$> (simulateQ guardPostCorrCliStep (k a.1)).run a.2)
        intro r
        dsimp only
        rw [pure_bind]
        simpa only [StateT.run'_eq] using ih r c
      · dsimp only [guardPostCorrCliStep]
        rw [StateT.run_lift, bind_assoc]
        change CliFsGuarded c (OracleComp.queryBind (.inl (.inl (.inr qk))) fun r =>
          pure (r, c) >>= fun a => (fun x => x.1) <$> (simulateQ guardPostCorrCliStep (k a.1)).run a.2)
        intro r
        dsimp only
        rw [pure_bind]
        simpa only [StateT.run'_eq] using ih r c
      · dsimp only [guardPostCorrCliStep]
        rw [StateT.run_lift, bind_assoc]
        change CliFsGuarded c (OracleComp.queryBind (.inl (.inr qc)) fun r =>
          pure (r, c) >>= fun a => (fun x => x.1) <$> (simulateQ guardPostCorrCliStep (k a.1)).run a.2)
        intro r
        dsimp only
        rw [pure_bind]
        simpa only [StateT.run'_eq] using ih r c
      · rcases qs with qn | qp
        · dsimp only [guardPostCorrCliStep]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          by_cases hc : c i = true
          · simp only [hc, ↓reduceIte, StateT.run_pure, pure_bind]
            simpa only [StateT.run'_eq] using ih (bhSmDefaultWithSpqr (.inl qn)) c
          · have hcF : c i = false := Bool.eq_false_iff.mpr hc
            simp only [hcF, Bool.false_eq_true, ↓reduceIte, StateT.run_lift, bind_assoc]
            change CliFsGuarded c (OracleComp.queryBind (.inr ⟨i, .inl qn⟩) fun r =>
              pure (r, c) >>= fun a => (fun x => x.1) <$> (simulateQ guardPostCorrCliStep (k a.1)).run a.2)
            refine ⟨hcF, fun r => ?_⟩
            dsimp only
            rw [pure_bind]
            simpa only [StateT.run'_eq] using ih r c
        · dsimp only [guardPostCorrCliStep]
          simp only [StateT.run_bind, StateT.run_lift, bind_assoc]
          change CliFsGuarded c (OracleComp.queryBind (.inr ⟨i, .inr qp⟩) fun r =>
            pure (r, c) >>= fun a =>
              ((if a.1.isSome = true then do
                  modify fun (c' : ℕ → Bool) => Function.update c' i true
                  pure a.1
                else pure a.1) : StateT (ℕ → Bool) (OracleComp (cliGameSpec S ℓ PQC)) _).run a.2 >>=
              fun a' =>
                (fun x => x.1) <$> (simulateQ guardPostCorrCliStep (k a'.1)).run a'.2)
          refine ⟨?_, fun st => ?_⟩
          · simp only [pure_bind, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
            simpa only [StateT.run'_eq] using ih none c
          · simp only [pure_bind, Option.isSome_some, ↓reduceIte, StateT.run_bind, StateT.run_modify,
              StateT.run_pure]
            simpa only [StateT.run'_eq] using ih (some st) (Function.update c i true)
  exact hgen A.run (fun _ => false)

theorem isQueryBoundP_guardPostCorrCli {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type}
    (P_q : (cliGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_q]
    (oa : OracleComp (cliGameSpec S ℓ PQC) α) :
    ∀ (n : ℕ) (c : ℕ → Bool), oa.IsQueryBoundP P_q n →
      IsQueryBoundP ((simulateQ guardPostCorrCliStep oa).run' c) P_q n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n c _
    simp only [StateT.run'_eq, simulateQ_pure, StateT.run_pure, map_pure]
    exact isQueryBoundP_pure _ _ n
  | query_bind q k ih =>
    intro n c hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [StateT.run'_eq, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases q with ((qu | qk) | qc) | ⟨i, qs⟩
    · dsimp only [guardPostCorrCliStep]
      rw [StateT.run_lift, bind_assoc]
      change IsQueryBoundP ((liftM ((cliGameSpec S ℓ PQC).query _) : OracleComp _ _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨hq.1, fun a => ?_⟩
      rw [pure_bind]
      simpa only [StateT.run'_eq] using ih a _ c (hq.2 a)
    · dsimp only [guardPostCorrCliStep]
      rw [StateT.run_lift, bind_assoc]
      change IsQueryBoundP ((liftM ((cliGameSpec S ℓ PQC).query _) : OracleComp _ _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨hq.1, fun a => ?_⟩
      rw [pure_bind]
      simpa only [StateT.run'_eq] using ih a _ c (hq.2 a)
    · dsimp only [guardPostCorrCliStep]
      rw [StateT.run_lift, bind_assoc]
      change IsQueryBoundP ((liftM ((cliGameSpec S ℓ PQC).query _) : OracleComp _ _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨hq.1, fun a => ?_⟩
      rw [pure_bind]
      simpa only [StateT.run'_eq] using ih a _ c (hq.2 a)
    · rcases qs with qn | qp
      · dsimp only [guardPostCorrCliStep]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hc : c i = true
        · simp only [hc, ↓reduceIte, StateT.run_pure, pure_bind]
          have h := ih (bhSmDefaultWithSpqr (.inl qn)) _ c (hq.2 (bhSmDefaultWithSpqr (.inl qn)))
          rw [StateT.run'_eq] at h
          split_ifs at h with hp
          · exact h.mono (Nat.sub_le n 1)
          · exact h
        · have hcF : c i = false := Bool.eq_false_iff.mpr hc
          simp only [hcF, Bool.false_eq_true, ↓reduceIte, StateT.run_lift, bind_assoc]
          change IsQueryBoundP ((liftM ((cliGameSpec S ℓ PQC).query _) : OracleComp _ _) >>= _) _ _
          rw [isQueryBoundP_query_bind_iff]
          refine ⟨hq.1, fun a => ?_⟩
          rw [pure_bind]
          simpa only [StateT.run'_eq] using ih a _ c (hq.2 a)
      · dsimp only [guardPostCorrCliStep]
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc]
        change IsQueryBoundP ((liftM ((cliGameSpec S ℓ PQC).query _) : OracleComp _ _) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨hq.1, fun r => ?_⟩
        cases r with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          simpa only [StateT.run'_eq] using ih none _ c (hq.2 none)
        | some st =>
          simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, pure_bind]
          simpa only [StateT.run'_eq] using ih (some st) _ (Function.update c i true) (hq.2 (some st))

theorem cliGameAdversaryPerInstanceBounded_guardPostCorrCli
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    {A : CliGameAdversary S ℓ PQC} {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliGameAdversaryPerInstanceBounded (guardPostCorrCli A) b qStart qs := by
  rcases hA with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
  exact ⟨⟨isQueryBoundP_guardPostCorrCli _ A.run _ _ h1,
          isQueryBoundP_guardPostCorrCli _ A.run _ _ h2,
          isQueryBoundP_guardPostCorrCli _ A.run _ _ h3,
          isQueryBoundP_guardPostCorrCli _ A.run _ _ h4,
          isQueryBoundP_guardPostCorrCli _ A.run _ _ h5,
          isQueryBoundP_guardPostCorrCli _ A.run _ _ h6,
          isQueryBoundP_guardPostCorrCli _ A.run _ _ h7⟩,
         isQueryBoundP_guardPostCorrCli _ A.run _ _ h8,
         fun k hk => isQueryBoundP_guardPostCorrCli _ A.run _ _ (h9 k hk)⟩

theorem cliNoSmCorr_stripCliSmCorr {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (A : CliGameAdversary S ℓ PQC) : CliNoSmCorr (stripCliSmCorr A) := by
  unfold CliNoSmCorr stripCliSmCorr
  dsimp only
  induction A.run using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure]
    exact isQueryBoundP_pure _ _ 0
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((qu | qk) | qc) | ⟨i, qs⟩
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [isCliSmCorrQuery]), fun a => ih a⟩
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [isCliSmCorrQuery]), fun a => ih a⟩
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp [isCliSmCorrQuery]), fun a => ih a⟩
    · rcases qs with qn | qp
      · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [isCliSmCorrQuery]), fun a => ih a⟩
      · simpa only [pure_bind] using ih none

theorem isQueryBoundP_stripCliSmCorr {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type}
    (P_q : (cliGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_q]
    (oa : OracleComp (cliGameSpec S ℓ PQC) α) :
    ∀ n, oa.IsQueryBoundP P_q n →
      IsQueryBoundP (simulateQ
        (fun (q : (cliGameSpec S ℓ PQC).Domain) => match q with
          | .inr ⟨_, .inr _⟩ => (pure none : OracleComp (cliGameSpec S ℓ PQC) _)
          | q => query (spec := cliGameSpec S ℓ PQC) q)
        oa) P_q n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _
    simp only [simulateQ_pure]
    exact isQueryBoundP_pure _ _ n
  | query_bind q k ih =>
    intro n hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((qu | qk) | qc) | ⟨i, qs⟩
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun a => ih a _ (hq.2 a)⟩
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun a => ih a _ (hq.2 a)⟩
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨hq.1, fun a => ih a _ (hq.2 a)⟩
    · rcases qs with qn | qp
      · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨hq.1, fun a => ih a _ (hq.2 a)⟩
      · simp only [pure_bind]
        have h := ih none _ (hq.2 none)
        split_ifs at h with hp
        · exact h.mono (Nat.sub_le n 1)
        · exact h

theorem cliGameAdversaryPerInstanceBounded_stripCliSmCorr
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    {A : CliGameAdversary S ℓ PQC} {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliGameAdversaryPerInstanceBounded (stripCliSmCorr A) b qStart qs := by
  rcases hA with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
  exact ⟨⟨isQueryBoundP_stripCliSmCorr _ A.run _ h1,
          isQueryBoundP_stripCliSmCorr _ A.run _ h2,
          isQueryBoundP_stripCliSmCorr _ A.run _ h3,
          isQueryBoundP_stripCliSmCorr _ A.run _ h4,
          isQueryBoundP_stripCliSmCorr _ A.run _ h5,
          isQueryBoundP_stripCliSmCorr _ A.run _ h6,
          isQueryBoundP_stripCliSmCorr _ A.run _ h7⟩,
         isQueryBoundP_stripCliSmCorr _ A.run _ h8,
         fun k hk => isQueryBoundP_stripCliSmCorr _ A.run _ (h9 k hk)⟩

private theorem isQueryBoundP_bhShallowQueryTarget
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (P_tgt : (unifSpec + bhTargetGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_tgt]
    (q : (bhTargetGameSpec S ℓ PQC).Domain) {n : ℕ} (h : P_tgt (.inr q) → 1 ≤ n) :
    (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := PQC) q).IsQueryBoundP P_tgt n := by
  unfold bhShallowQueryTarget
  rw [isQueryBoundP_query_iff]
  intro hp
  have h1 := h hp
  omega

private theorem isQueryBoundP_bhShallowQueryTarget_bind_pure
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type}
    (P_tgt : (unifSpec + bhTargetGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_tgt]
    (q : (bhTargetGameSpec S ℓ PQC).Domain)
    (f : (bhTargetGameSpec S ℓ PQC).Range q → α)
    {n : ℕ} (h : P_tgt (.inr q) → 1 ≤ n) :
    (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := PQC) q >>= fun r => pure (f r)).IsQueryBoundP
      P_tgt n := by
  simpa only [Nat.add_zero] using isQueryBoundP_bind
    (isQueryBoundP_bhShallowQueryTarget P_tgt q h)
    (fun r _ => isQueryBoundP_pure P_tgt (f r) 0)

private theorem bhShallowAdapterGameStep_isQueryBoundP
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (p_bh : (bhGameSpec S ℓ PQC).Domain → Bool)
    (P_tgt : (unifSpec + bhTargetGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_tgt]
    (hki : ∀ kq, P_tgt (.inr (.inl (.inl kq))) → p_bh (.inl (.inl kq)) = true)
    (hctl : ∀ sid, P_tgt (.inr (.inl (.inr (.startDR sid)))) → p_bh (.inl (.inr (.startDR sid))) = true)
    (hsm_noncorr : ∀ i sq₁ sq₂,
      (∀ p, sq₁ ≠ .inr p) → (∀ p, sq₂ ≠ .inr p) →
      P_tgt (.inr (.inr ⟨i, sq₂⟩)) → p_bh (.inr ⟨i, sq₁⟩) = true)
    (hsm_corr : ∀ i p, P_tgt (.inr (.inr ⟨i, .inr p⟩)) → p_bh (.inr ⟨i, .inr p⟩) = true)
    (t : (bhGameSpec S ℓ PQC).Domain) (σ : CliAdapterState S) :
    (bhShallowAdapterGameStep (S := S) (ℓ := ℓ) (PQC := PQC) t σ).IsQueryBoundP
      P_tgt (if p_bh t = true then 1 else 0) := by
  have hpure : ∀ (x : (bhGameSpec S ℓ PQC).Range t × CliAdapterState S),
      (pure x : OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) _).IsQueryBoundP
        P_tgt (if p_bh t = true then 1 else 0) := fun x => isQueryBoundP_pure P_tgt x _
  have hqt : ∀ (q : (bhTargetGameSpec S ℓ PQC).Domain)
      (f : (bhTargetGameSpec S ℓ PQC).Range q → (bhGameSpec S ℓ PQC).Range t × CliAdapterState S),
      (P_tgt (.inr q) → p_bh t = true) →
      (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := PQC) q >>= fun r => pure (f r)).IsQueryBoundP
        P_tgt (if p_bh t = true then 1 else 0) := fun q f himp =>
    isQueryBoundP_bhShallowQueryTarget_bind_pure P_tgt q f fun h => by
      simp [himp h]
  have hqt_bind : ∀ (q : (bhTargetGameSpec S ℓ PQC).Domain)
      (k : (bhTargetGameSpec S ℓ PQC).Range q →
        OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) ((bhGameSpec S ℓ PQC).Range t × CliAdapterState S)),
      (P_tgt (.inr q) → p_bh t = true) →
      (∀ r, (k r).IsQueryBoundP P_tgt 0) →
      (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := PQC) q >>= k).IsQueryBoundP
        P_tgt (if p_bh t = true then 1 else 0) := fun q k himp hk => by
    simpa only [Nat.add_zero] using isQueryBoundP_bind
      (isQueryBoundP_bhShallowQueryTarget (n := if p_bh t = true then 1 else 0) P_tgt q
        (fun h => by simp [himp h]))
      (fun r _ => hk r)
  rcases t with (kq | cq) | ⟨instIdx, sq⟩
  · exact hqt _ _ (hki kq)
  · cases cq with
    | startDR sid =>
      dsimp only [bhShallowAdapterGameStep]
      exact hqt_bind _ _ (hctl sid) fun optIdx => by
        cases optIdx with
        | none => exact isQueryBoundP_pure P_tgt _ 0
        | some idx => dsimp only; split <;> exact isQueryBoundP_pure P_tgt _ 0
  · rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · dsimp only [bhShallowAdapterGameStep]
      cases σ.1 instIdx with
      | none => exact hpure _
      | some inst =>
        exact hqt_bind _ _ (hsm_noncorr instIdx _ _ (by simp) (by simp)) fun optCt => by
          cases optCt <;> exact isQueryBoundP_pure P_tgt _ 0
    · dsimp only [bhShallowAdapterGameStep]
      cases σ.1 instIdx with
      | none => exact hpure _
      | some inst =>
        exact hqt_bind _ _ (hsm_noncorr instIdx _ _ (by simp) (by simp)) fun optCt => by
          cases optCt <;> exact isQueryBoundP_pure P_tgt _ 0
    · cases p <;>
        (dsimp only [bhShallowAdapterGameStep]
         repeat (first | exact hpure _ | exact hqt _ _ (hsm_noncorr instIdx _ _ (by simp) (by simp)) | split))
    · cases p <;>
        (dsimp only [bhShallowAdapterGameStep]
         repeat (first | exact hpure _ | exact hqt _ _ (hsm_noncorr instIdx _ _ (by simp) (by simp)) | split))
    · dsimp only [bhShallowAdapterGameStep]
      cases σ.1 instIdx with
      | none => exact hpure _
      | some inst =>
        exact hqt_bind _ _ (hsm_corr instIdx p) fun optG => by
          cases optG <;> exact isQueryBoundP_pure P_tgt _ 0

private theorem isQueryBoundP_simulateQ_bhShallowAdapterImpl
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type}
    (p_bh : (bhGameSpec S ℓ PQC).Domain → Bool)
    (P_tgt : (unifSpec + bhTargetGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_tgt]
    (hunif : ∀ n, ¬ P_tgt (.inl n))
    (hstep : ∀ t σ, (bhShallowAdapterGameStep (S := S) (ℓ := ℓ) (PQC := PQC) t σ).IsQueryBoundP
      P_tgt (if p_bh t = true then 1 else 0))
    (oa : OracleComp (unifSpec + bhGameSpec S ℓ PQC) α) :
    ∀ (n : ℕ) (σ : CliAdapterState S),
      oa.IsQueryBoundP (fun q => (match q with | .inl _ => false | .inr t => p_bh t) = true) n →
      ((simulateQ (bhShallowAdapterImpl S ℓ PQC) oa).run σ).IsQueryBoundP P_tgt n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n σ _
    simp only [simulateQ_pure, StateT.run_pure]
    exact isQueryBoundP_pure _ _ n
  | query_bind q k ih =>
    intro n σ hq
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases q with
    | inl m =>
      have hfst : ((bhShallowAdapterImpl S ℓ PQC (.inl m)).run σ).IsQueryBoundP P_tgt 0 := by
        change IsQueryBoundP (liftM ((unifSpec + bhTargetGameSpec S ℓ PQC).query (.inl m)) >>=
            fun u => pure (u, σ)) P_tgt 0
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (hunif m), fun u =>
          isQueryBoundP_pure (spec := unifSpec + bhTargetGameSpec S ℓ PQC) P_tgt (u, σ) 0⟩
      have hcont : ∀ p ∈ support ((bhShallowAdapterImpl S ℓ PQC (.inl m)).run σ),
          ((simulateQ (bhShallowAdapterImpl S ℓ PQC) (k p.1)).run p.2).IsQueryBoundP P_tgt n := by
        intro p _
        have h := hq.2 p.1
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ih p.1 n p.2 h
      simpa only [Nat.zero_add] using isQueryBoundP_bind hfst hcont
    | inr t =>
      have hfst := hstep t σ
      change IsQueryBoundP (bhShallowAdapterGameStep t σ >>=
          fun p => (simulateQ (bhShallowAdapterImpl S ℓ PQC) (k p.1)).run p.2) P_tgt n
      cases ht : p_bh t with
      | true =>
        simp only [ht, ↓reduceIte] at hfst
        have hpos : 0 < n := by
          rcases hq.1 with hnt | hgt
          · exact absurd ht hnt
          · exact hgt
        have hcont : ∀ p ∈ support (bhShallowAdapterGameStep t σ),
            ((simulateQ (bhShallowAdapterImpl S ℓ PQC) (k p.1)).run p.2).IsQueryBoundP P_tgt (n - 1) := by
          intro p _
          have h := hq.2 p.1
          simp only [ht, ↓reduceIte] at h
          exact ih p.1 (n - 1) p.2 h
        have hsum : 1 + (n - 1) = n := by omega
        simpa only [hsum] using isQueryBoundP_bind hfst hcont
      | false =>
        simp only [ht, Bool.false_eq_true, ↓reduceIte] at hfst
        have hcont : ∀ p ∈ support (bhShallowAdapterGameStep t σ),
            ((simulateQ (bhShallowAdapterImpl S ℓ PQC) (k p.1)).run p.2).IsQueryBoundP P_tgt n := by
          intro p _
          have h := hq.2 p.1
          simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
          exact ih p.1 n p.2 h
        simpa only [Nat.zero_add] using isQueryBoundP_bind hfst hcont

private theorem isQueryBoundP_cliGameAdversaryReassoc_of
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (P_cli : (cliGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_cli]
    (p_bh : (bhGameSpec S ℓ PQC).Domain → Bool)
    (hki : ∀ kq, p_bh (.inl (.inl kq)) = true → P_cli (.inl (.inl (.inr kq))))
    (hctl : ∀ cq, p_bh (.inl (.inr cq)) = true → P_cli (.inl (.inr cq)))
    (hsm : ∀ dq, p_bh (.inr dq) = true → P_cli (.inr dq))
    (A : CliGameAdversary S ℓ PQC) {n : ℕ} (hA : A.run.IsQueryBoundP P_cli n) :
    (cliGameAdversaryReassoc A).IsQueryBoundP
      (fun q => (match q with | .inl _ => false | .inr t => p_bh t) = true) n := by
  unfold cliGameAdversaryReassoc
  let reassocImpl : QueryImpl (cliGameSpec S ℓ PQC) (OracleComp (unifSpec + bhGameSpec S ℓ PQC)) :=
    fun q => match q with
      | .inl (.inl (.inl n)) => query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inl n)
      | .inl (.inl (.inr kq)) => query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inl (.inl kq)))
      | .inl (.inr cq) => query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inl (.inr cq)))
      | .inr dq => query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inr dq))
  suffices ∀ (oa : OracleComp (cliGameSpec S ℓ PQC) Bool) (m : ℕ), oa.IsQueryBoundP P_cli m →
      (simulateQ reassocImpl oa).IsQueryBoundP
        (fun q => (match q with | .inl _ => false | .inr t => p_bh t) = true) m from
    this A.run n hA
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro m _
    simp only [simulateQ_pure]
    exact isQueryBoundP_pure _ _ m
  | query_bind q k ih =>
    intro m hm
    rw [isQueryBoundP_query_bind_iff] at hm
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((qu | qk) | qc) | dq
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp), fun a => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := hm.2 a
      split_ifs at h with hc
      · exact (ih a _ h).mono (Nat.sub_le m 1)
      · exact ih a _ h
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨by rcases hm.1 with hnc | hgt; exact Or.inl (fun hb => hnc (hki qk hb)); exact Or.inr hgt,
        fun a => ?_⟩
      have h := hm.2 a
      by_cases hb : p_bh (.inl (.inl qk)) = true
      · have hc := hki qk hb
        simp only [hb, ↓reduceIte]
        simp only [hc, ↓reduceIte] at h
        exact ih a _ h
      · simp only [hb]
        by_cases hc : P_cli (.inl (.inl (.inr qk)))
        · simp only [hc, ↓reduceIte] at h
          exact (ih a _ h).mono (Nat.sub_le m 1)
        · simp only [hc, ↓reduceIte] at h
          exact ih a _ h
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨by rcases hm.1 with hnc | hgt; exact Or.inl (fun hb => hnc (hctl qc hb)); exact Or.inr hgt,
        fun a => ?_⟩
      have h := hm.2 a
      by_cases hb : p_bh (.inl (.inr qc)) = true
      · have hc := hctl qc hb
        simp only [hb, ↓reduceIte]
        simp only [hc, ↓reduceIte] at h
        exact ih a _ h
      · simp only [hb]
        by_cases hc : P_cli (.inl (.inr qc))
        · simp only [hc, ↓reduceIte] at h
          exact (ih a _ h).mono (Nat.sub_le m 1)
        · simp only [hc, ↓reduceIte] at h
          exact ih a _ h
    · change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨by rcases hm.1 with hnc | hgt; exact Or.inl (fun hb => hnc (hsm dq hb)); exact Or.inr hgt,
        fun a => ?_⟩
      have h := hm.2 a
      by_cases hb : p_bh (.inr dq) = true
      · have hc := hsm dq hb
        simp only [hb, ↓reduceIte]
        simp only [hc, ↓reduceIte] at h
        exact ih a _ h
      · simp only [hb]
        by_cases hc : P_cli (.inr dq)
        · simp only [hc, ↓reduceIte] at h
          exact (ih a _ h).mono (Nat.sub_le m 1)
        · simp only [hc, ↓reduceIte] at h
          exact ih a _ h

private theorem isQueryBoundP_L_bh_of_preserved
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (P_cli : (cliGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_cli]
    (p_bh : (bhGameSpec S ℓ PQC).Domain → Bool)
    (P_tgt : (unifSpec + bhTargetGameSpec S ℓ PQC).Domain → Prop) [DecidablePred P_tgt]
    (hunif : ∀ n, ¬ P_tgt (.inl n))
    (hki_re : ∀ kq, p_bh (.inl (.inl kq)) = true → P_cli (.inl (.inl (.inr kq))))
    (hctl_re : ∀ cq, p_bh (.inl (.inr cq)) = true → P_cli (.inl (.inr cq)))
    (hsm_re : ∀ dq, p_bh (.inr dq) = true → P_cli (.inr dq))
    (hki : ∀ kq, P_tgt (.inr (.inl (.inl kq))) → p_bh (.inl (.inl kq)) = true)
    (hctl : ∀ sid, P_tgt (.inr (.inl (.inr (.startDR sid)))) → p_bh (.inl (.inr (.startDR sid))) = true)
    (hsm_noncorr : ∀ i sq₁ sq₂,
      (∀ p, sq₁ ≠ .inr p) → (∀ p, sq₂ ≠ .inr p) →
      P_tgt (.inr (.inr ⟨i, sq₂⟩)) → p_bh (.inr ⟨i, sq₁⟩) = true)
    (hsm_corr : ∀ i p, P_tgt (.inr (.inr ⟨i, .inr p⟩)) → p_bh (.inr ⟨i, .inr p⟩) = true)
    (A : CliGameAdversary S ℓ PQC) {n : ℕ} (hA : A.run.IsQueryBoundP P_cli n) :
    ((L_bh (S := S) (ℓ := ℓ) (PQC := PQC) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP P_tgt n := by
  dsimp only [CryptoVerification.E2E.BhShallowRed.eval, L_bh]
  simp only [pure_bind]
  have hsim := isQueryBoundP_simulateQ_bhShallowAdapterImpl p_bh P_tgt hunif
    (bhShallowAdapterGameStep_isQueryBoundP p_bh P_tgt hki hctl hsm_noncorr hsm_corr)
    (cliGameAdversaryReassoc A) n (CryptoVerification.E2E.cliAdapterInitState S)
    (isQueryBoundP_cliGameAdversaryReassoc_of P_cli p_bh hki_re hctl_re hsm_re A hA)
  simpa only [Nat.add_zero] using isQueryBoundP_bind hsim (fun x _ => isQueryBoundP_pure P_tgt x.1 0)

/-- The shallow adapter `L_bh` preserves `CliNoSmCorr` as `TargetNoSmCorr`. -/
theorem targetNoSmCorr_L_bh {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {A : CliGameAdversary S ℓ PQC} (hNoCorr : CliNoSmCorr A) :
    TargetNoSmCorr ((L_bh (S := S) (ℓ := ℓ) (PQC := PQC) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()) := by
  let p_bh : (bhGameSpec S ℓ PQC).Domain → Bool := fun t =>
    match t with
    | .inr ⟨_, .inr _⟩ => true
    | _ => false
  exact isQueryBoundP_L_bh_of_preserved decT encT
    (fun q => isCliSmCorrQuery q = true) p_bh (fun q => isTargetSmCorrQuery q = true)
    (fun _ => by simp [isTargetSmCorrQuery])
    (fun _ h => by simp [p_bh] at h)
    (fun _ h => by simp [p_bh] at h)
    (fun ⟨_, sq⟩ h => by rcases sq with _ | _ <;> simp [p_bh, isCliSmCorrQuery] at h ⊢)
    (fun _ h => by simp [isTargetSmCorrQuery] at h)
    (fun _ h => by simp [isTargetSmCorrQuery] at h)
    (fun _ _ sq₂ _ h2 h => by
      rcases sq₂ with _ | p
      · simp [isTargetSmCorrQuery] at h
      · exact absurd rfl (h2 p))
    (fun _ _ _ => rfl)
    A hNoCorr

/-- Composing `L_bh` with `stripCliSmCorr A` unconditionally satisfies `TargetNoSmCorr`. -/
theorem targetNoSmCorr_L_bh_stripCliSmCorr {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ PQC) :
    TargetNoSmCorr ((L_bh (S := S) (ℓ := ℓ) (PQC := PQC) decT encT).eval
      (fun _ => cliGameAdversaryReassoc (stripCliSmCorr A)) ()) :=
  targetNoSmCorr_L_bh decT encT (cliNoSmCorr_stripCliSmCorr A)

private def TargetFsGuardedWith {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type}
    (P : (ℕ → Bool) → α → Prop) :
    (ℕ → Bool) → OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α → Prop
  | corr, .pure a => P corr a
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      TargetFsGuardedWith P corr (k none) ∧
        ∀ st, TargetFsGuardedWith P (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, TargetFsGuardedWith P corr (k r)
    | _ => ∀ r, TargetFsGuardedWith P corr (k r)

private theorem targetFsGuarded_iff_with {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type}
    (corr : ℕ → Bool) (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α) :
    TargetFsGuarded corr oa ↔ TargetFsGuardedWith (fun _ _ => True) corr oa := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => rfl
  | query_bind q k ih =>
    rcases q with _ | ((_ | _) | ⟨i, sq | P⟩)
    · exact forall_congr' fun r => ih r corr
    · exact forall_congr' fun r => ih r corr
    · exact forall_congr' fun r => ih r corr
    · exact and_congr_right fun _ => forall_congr' fun r => ih r corr
    · exact and_congr (ih none corr) (forall_congr' fun st => ih (some st) (Function.update corr i true))

private theorem targetFsGuardedWith_bind {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α β : Type}
    {P : (ℕ → Bool) → α → Prop} {Q : (ℕ → Bool) → β → Prop}
    {corr : ℕ → Bool} {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α}
    {f : α → OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) β}
    (hoa : TargetFsGuardedWith P corr oa)
    (hf : ∀ c a, P c a → TargetFsGuardedWith Q c (f a)) :
    TargetFsGuardedWith Q corr (oa >>= f) := by
  induction oa using OracleComp.inductionOn generalizing corr with
  | pure a => simpa using hf corr a hoa
  | query_bind q k ih =>
    rw [bind_assoc]
    rcases q with _ | ((_ | _) | ⟨i, sq | P⟩)
    · exact fun r => ih r (hoa r)
    · exact fun r => ih r (hoa r)
    · exact fun r => ih r (hoa r)
    · exact ⟨hoa.1, fun r => ih r (hoa.2 r)⟩
    · exact ⟨ih none hoa.1, fun st => ih (some st) (hoa.2 st)⟩

private def BhFsGuarded {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC α : Type} :
    (ℕ → Bool) → OracleComp (unifSpec + bhGameSpec S ℓ PQC) α → Prop
  | _, .pure _ => True
  | corr, .queryBind q k =>
    match q with
    | .inr (.inr ⟨i, .inr _⟩) =>
      BhFsGuarded corr (k none) ∧
        ∀ st, BhFsGuarded (Function.update corr i true) (k (some st))
    | .inr (.inr ⟨i, .inl _⟩) =>
      corr i = false ∧ ∀ r, BhFsGuarded corr (k r)
    | _ => ∀ r, BhFsGuarded corr (k r)

private theorem bhFsGuarded_cliGameAdversaryReassoc {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    {corr : ℕ → Bool} {A : CliGameAdversary S ℓ PQC} (hA : CliFsGuarded corr A.run) :
    BhFsGuarded corr (cliGameAdversaryReassoc A) := by
  unfold cliGameAdversaryReassoc
  let reassocImpl : QueryImpl (cliGameSpec S ℓ PQC) (OracleComp (unifSpec + bhGameSpec S ℓ PQC)) :=
    fun q => match q with
      | .inl (.inl (.inl n)) => query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inl n)
      | .inl (.inl (.inr kq)) => query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inl (.inl kq)))
      | .inl (.inr cq) => query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inl (.inr cq)))
      | .inr dq => query (spec := unifSpec + bhGameSpec S ℓ PQC) (.inr (.inr dq))
  suffices ∀ (oa : OracleComp (cliGameSpec S ℓ PQC) Bool) (c : ℕ → Bool),
      CliFsGuarded c oa → BhFsGuarded c (simulateQ reassocImpl oa) from this A.run corr hA
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro c _; trivial
  | query_bind q k ih =>
    intro c hoa
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((qu | qk) | qc) | ⟨i, sq | qp⟩
    · change BhFsGuarded c ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inl qu)) : OracleComp _ _) >>= _)
      exact fun r => ih r c (hoa r)
    · change BhFsGuarded c ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inl (.inl qk)))) : OracleComp _ _) >>= _)
      exact fun r => ih r c (hoa r)
    · change BhFsGuarded c ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inl (.inr qc)))) : OracleComp _ _) >>= _)
      exact fun r => ih r c (hoa r)
    · change BhFsGuarded c ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inr ⟨i, .inl sq⟩))) : OracleComp _ _) >>= _)
      exact ⟨hoa.1, fun r => ih r c (hoa.2 r)⟩
    · change BhFsGuarded c ((liftM ((unifSpec + bhGameSpec S ℓ PQC).query (.inr (.inr ⟨i, .inr qp⟩))) : OracleComp _ _) >>= _)
      exact ⟨ih none c hoa.1, fun st => ih (some st) (Function.update c i true) (hoa.2 st)⟩

private theorem bhShallowAdapterGameStep_targetFsGuardedWith {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {PQC : Type} (corr : ℕ → Bool) (σ : CliAdapterState S) :
    (∀ (t : (bhGameSpec S ℓ PQC).Domain),
      (match t with | .inr ⟨i, .inl _⟩ => corr i = false | _ => True) →
      TargetFsGuardedWith
        (fun c' p => match t with
          | .inr ⟨i, .inr _⟩ =>
            (p.1 = none → c' = corr) ∧ (p.1.isSome = true → c' = Function.update corr i true)
          | _ => c' = corr)
        corr (bhShallowAdapterGameStep (S := S) (ℓ := ℓ) (PQC := PQC) t σ)) := by
  have hqt_same : ∀ {α : Type} (q : (bhTargetGameSpec S ℓ PQC).Domain)
      (hq : match q with | .inr ⟨i, .inl _⟩ => corr i = false | .inr ⟨_, .inr _⟩ => False | _ => True)
      (k : (bhTargetGameSpec S ℓ PQC).Range q →
        OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) α)
      (hk : ∀ r, TargetFsGuardedWith (fun c' _ => c' = corr) corr (k r)),
      TargetFsGuardedWith (fun c' _ => c' = corr) corr
        (bhShallowQueryTarget (S := S) (ℓ := ℓ) (PQC := PQC) q >>= k) := by
    intro α q hq k hk
    change TargetFsGuardedWith _ corr
      ((liftM ((unifSpec + bhTargetGameSpec S ℓ PQC).query (.inr q)) : OracleComp _ _) >>= k)
    rcases q with (kq | cq) | ⟨i, sq | qp⟩
    · exact hk
    · exact hk
    · exact ⟨hq, hk⟩
    · exact False.elim hq
  intro t ht
  rcases t with (kq | cq) | ⟨instIdx, sq⟩
  · exact hqt_same (.inl (.inl kq)) trivial _ (fun _ => rfl)
  · cases cq with
    | startDR sid =>
      dsimp only [bhShallowAdapterGameStep]
      exact hqt_same (.inl (.inr (.startDR sid))) trivial _ fun optIdx => by
        cases optIdx with
        | none => rfl
        | some _ => dsimp only; split <;> rfl
  · rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · dsimp only [bhShallowAdapterGameStep]
      cases σ.1 instIdx with
      | none => rfl
      | some inst =>
        exact hqt_same _ ht _ fun optCt => by cases optCt <;> rfl
    · dsimp only [bhShallowAdapterGameStep]
      cases σ.1 instIdx with
      | none => rfl
      | some inst =>
        exact hqt_same _ ht _ fun optCt => by cases optCt <;> rfl
    · cases p <;>
        (dsimp only [bhShallowAdapterGameStep]
         repeat (first | rfl | exact hqt_same _ ht _ (fun _ => rfl) | split))
    · cases p <;>
        (dsimp only [bhShallowAdapterGameStep]
         repeat (first | rfl | exact hqt_same _ ht _ (fun _ => rfl) | split))
    · dsimp only [bhShallowAdapterGameStep]
      cases σ.1 instIdx with
      | none => exact ⟨fun _ => rfl, fun h => by simp at h⟩
      | some inst =>
        change TargetFsGuardedWith _ corr
          ((liftM ((unifSpec + bhTargetGameSpec S ℓ PQC).query (.inr (.inr ⟨instIdx, .inr p⟩))) :
            OracleComp _ _) >>= _)
        exact ⟨⟨fun _ => rfl, fun h => by simp at h⟩,
               fun g => ⟨fun h => (nomatch h), fun _ => rfl⟩⟩

/-- The shallow adapter `L_bh` preserves `CliFsGuarded` as `TargetFsGuarded`, forwarding real
`corr-P` queries while preserving per-instance Forward-Secrecy guarding. -/
theorem targetFsGuarded_L_bh {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {corr : ℕ → Bool} {A : CliGameAdversary S ℓ PQC} (hFs : CliFsGuarded corr A.run) :
    TargetFsGuarded corr ((L_bh (S := S) (ℓ := ℓ) (PQC := PQC) decT encT).eval
      (fun _ => cliGameAdversaryReassoc A) ()) := by
  have hsim : ∀ {α : Type} (oa : OracleComp (unifSpec + bhGameSpec S ℓ PQC) α)
      (c : ℕ → Bool) (σ : CliAdapterState S),
      BhFsGuarded c oa →
      TargetFsGuardedWith (fun _ _ => True) c
        ((simulateQ (bhShallowAdapterImpl S ℓ PQC) oa).run σ) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro c σ _
      simp only [simulateQ_pure, StateT.run_pure]
      trivial
    | query_bind q k ih =>
      intro c σ hoa
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      cases q with
      | inl m =>
        change TargetFsGuardedWith _ c
          (((query (spec := unifSpec + bhTargetGameSpec S ℓ PQC) (.inl m) :
              OracleComp (unifSpec + bhTargetGameSpec S ℓ PQC) _) >>= fun u => pure (u, σ)) >>=
            fun p => (simulateQ (bhShallowAdapterImpl S ℓ PQC) (k p.1)).run p.2)
        rw [bind_assoc]
        change TargetFsGuardedWith _ c
          (OracleComp.queryBind (.inl m) fun u =>
            pure (u, σ) >>= fun p => (simulateQ (bhShallowAdapterImpl S ℓ PQC) (k p.1)).run p.2)
        intro u
        dsimp only
        rw [pure_bind]
        exact ih u c σ (hoa u)
      | inr t =>
        change TargetFsGuardedWith _ c (bhShallowAdapterGameStep t σ >>= _)
        rcases t with (kq | cq) | ⟨i, sq | qp⟩
        · refine targetFsGuardedWith_bind
            (bhShallowAdapterGameStep_targetFsGuardedWith c σ (.inl (.inl kq)) trivial)
            fun c' p hp => ?_
          rw [hp]
          exact ih p.1 c p.2 (hoa p.1)
        · refine targetFsGuardedWith_bind
            (bhShallowAdapterGameStep_targetFsGuardedWith c σ (.inl (.inr cq)) trivial)
            fun c' p hp => ?_
          rw [hp]
          exact ih p.1 c p.2 (hoa p.1)
        · refine targetFsGuardedWith_bind
            (bhShallowAdapterGameStep_targetFsGuardedWith c σ (.inr ⟨i, .inl sq⟩) hoa.1)
            fun c' p hp => ?_
          rw [hp]
          exact ih p.1 c p.2 (hoa.2 p.1)
        · refine targetFsGuardedWith_bind
            (bhShallowAdapterGameStep_targetFsGuardedWith c σ (.inr ⟨i, .inr qp⟩) trivial)
            fun c' p hp => ?_
          rcases p with ⟨r, σ'⟩
          cases r with
          | none =>
            rw [hp.1 rfl]
            exact ih none c σ' hoa.1
          | some binSt =>
            rw [hp.2 (by simp)]
            exact ih (some binSt) (Function.update c i true) σ' (hoa.2 binSt)
  dsimp only [CryptoVerification.E2E.BhShallowRed.eval, L_bh]
  simp only [pure_bind]
  rw [targetFsGuarded_iff_with]
  refine targetFsGuardedWith_bind
    (hsim (cliGameAdversaryReassoc A) corr (CryptoVerification.E2E.cliAdapterInitState S)
      (bhFsGuarded_cliGameAdversaryReassoc hFs))
    (fun _ _ _ => trivial)

/-- Composing `L_bh` with `guardPostCorrCli A` unconditionally satisfies
`TargetFsGuarded (fun _ => false)`. -/
theorem targetFsGuarded_L_bh_guardPostCorrCli {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ PQC) :
    TargetFsGuarded (fun _ => false) ((L_bh (S := S) (ℓ := ℓ) (PQC := PQC) decT encT).eval
      (fun _ => cliGameAdversaryReassoc (guardPostCorrCli A)) ()) :=
  targetFsGuarded_L_bh decT encT (cliFsGuarded_guardPostCorrCli A)

/-- The shallow adapter `L_bh` preserves all 9 per-category and per-instance bounds of
`CliGameAdversaryPerInstanceBounded` into `TargetAdvPerInstanceBounded`. -/
theorem targetAdvPerInstanceBounded_L_bh {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {A : CliGameAdversary S ℓ (BitVec 512)} {b : SignalPqxdh.QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ}
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    TargetAdvPerInstanceBounded
      ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
        (fun _ => cliGameAdversaryReassoc A) ()) b qStart qs := by
  rcases hA with ⟨⟨hRo, hInit, hAcc, hTot, hOn, hCtlS, hDrTot⟩, hCtlQ, hInst⟩
  have hKiCase : ∀ (pKi : SignalPqxdh.KeyIndQuery S → Bool) (P_cli : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop)
      [DecidablePred P_cli] {n : ℕ},
      (∀ kq, pKi kq = true → P_cli (.inl (.inl (.inr kq)))) →
      A.run.IsQueryBoundP P_cli n →
      ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
        (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
        (fun q => bhClassifyTarget pKi (fun _ => false) (fun _ => false) q = true) n := by
    intro pKi P_cli _ n himp hB
    let p_bh : (bhGameSpec S ℓ (BitVec 512)).Domain → Bool := fun t =>
      match t with | .inl (.inl kq) => pKi kq | _ => false
    exact isQueryBoundP_L_bh_of_preserved decT encT P_cli p_bh _
      (fun _ => by simp [bhClassifyTarget])
      (fun kq h => himp kq h)
      (fun _ h => by simp [p_bh] at h)
      (fun _ h => by simp [p_bh] at h)
      (fun kq h => by simpa [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly, p_bh] using h)
      (fun _ h => by simp [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h)
      (fun _ _ _ _ _ h => by simp [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h)
      (fun _ _ h => by simp [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h)
      A hB
  have hCtlCase : ∀ (P_cli : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop)
      [DecidablePred P_cli] {n : ℕ},
      (∀ cq, P_cli (.inl (.inr cq))) →
      A.run.IsQueryBoundP P_cli n →
      ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
        (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
        (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true) n := by
    intro P_cli _ n himp hB
    let p_bh : (bhGameSpec S ℓ (BitVec 512)).Domain → Bool := fun t =>
      match t with | .inl (.inr _) => true | _ => false
    exact isQueryBoundP_L_bh_of_preserved decT encT P_cli p_bh _
      (fun _ => by simp [bhClassifyTarget])
      (fun _ h => by simp [p_bh] at h)
      (fun cq _ => himp cq)
      (fun _ h => by simp [p_bh] at h)
      (fun _ h => by simp [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h)
      (fun _ _ => rfl)
      (fun _ _ _ _ _ h => by simp [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h)
      (fun _ _ h => by simp [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h)
      A hB
  have hSmCase : ∀ (pSm : ℕ → Bool) (P_cli : (cliGameSpec S ℓ (BitVec 512)).Domain → Prop)
      [DecidablePred P_cli] {n : ℕ},
      (∀ dq, pSm dq.1 = true → P_cli (.inr dq)) →
      A.run.IsQueryBoundP P_cli n →
      ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) decT encT).eval
        (fun _ => cliGameAdversaryReassoc A) ()).IsQueryBoundP
        (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) pSm q = true) n := by
    intro pSm P_cli _ n himp hB
    let p_bh : (bhGameSpec S ℓ (BitVec 512)).Domain → Bool := fun t =>
      match t with | .inr dq => pSm dq.1 | _ => false
    exact isQueryBoundP_L_bh_of_preserved decT encT P_cli p_bh _
      (fun _ => by simp [bhClassifyTarget])
      (fun _ h => by simp [p_bh] at h)
      (fun _ h => by simp [p_bh] at h)
      (fun dq h => himp dq h)
      (fun _ h => by simp [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h)
      (fun _ h => by simp [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly] at h)
      (fun _ _ _ _ _ h => by simpa [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly, p_bh] using h)
      (fun _ _ h => by simpa [bhClassifyTarget, Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly, p_bh] using h)
      A hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hKiCase _ _ (fun kq h => by cases kq <;> simp at h ⊢) hRo
  · exact hKiCase _ _ (fun kq h => by cases kq <;> simp at h ⊢) hInit
  · exact hKiCase _ _ (fun kq h => by cases kq <;> simp at h ⊢) hAcc
  · exact hKiCase _ _ (fun _ _ => rfl) hTot
  · exact hKiCase _ _ (fun kq h => by cases kq <;> simp at h ⊢) hOn
  · exact hCtlCase _ (fun _ => rfl) hCtlS
  · exact hCtlCase _ (fun _ => rfl) hCtlQ
  · exact hSmCase _ _ (fun _ _ => rfl) hDrTot
  · intro k hk
    exact hSmCase _ _ (fun ⟨i, _⟩ h => by simp [bhIsInstQueryWithSpqr]; simpa using h) (hInst k hk)

/-! ## 2. HNDL OOM faithfulness, off-`bad` agreement, and advantage transfer -/

private theorem cliHndlDrvImplStdSmM_forgetS2 (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l)) (mode : BHDrvMode S)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    forgetS2 (cliHndlDrvImplStdSmM S l P (cliRunLogged run) W qep decT encT
        (liftQueryImplStateT2 (n := LogM) ext) mode t) =
      cliHndlDrvImplStdSm S l P run W qep decT encT ext mode t := by
  rcases t with ((qu | qk) | qc) | dq
  · exact cliDrvImplM_forgetS2 S l P run W qep decT encT ext mode (.inl (.inl (.inl qu)))
  · exact forgetS2_bhLiftCliM (bhHndlDrvKeyInd S l P false qk)
  · exact cliDrvImplM_forgetS2 S l P run W qep decT encT ext mode (.inl (.inr qc))
  · exact cliDrvImplM_forgetS2 S l P run W qep decT encT ext mode (.inr dq)

/-- Projecting away the `List Inputs` log of `cliPqHndlFullPcsExpFlagged` recovers
`cliPqHndlFullPcsExp`. -/
theorem cliPqHndlFullPcsExpFlagged_faithful {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) :
    𝒟[Prod.fst <$> cliPqHndlFullPcsExpFlagged S run X W l qep decT encT A] =
      𝒟[cliPqHndlFullPcsExp S run X W l qep decT encT A] := by
  apply congrArg evalDist
  change forgetW (do
    let P := modelPrims X W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      ((simulateQ (cliHndlDrvImplStdSmM S l P (cliRunLogged run) W qep decT encT
          (liftQueryImplStateT2 (m := ProbComp) (n := LogM)
            (bhNoExtWithSpqr : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvM S l)))
          (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || driverSomeInstanceWon ds.toModelDriverState b)) = _
  unfold cliPqHndlFullPcsExp
  simp only [forgetW_bind, forgetW_liftM]
  congr 1; funext b
  rw [← forgetS1_run, ← forgetS2_run,
    forgetS2_simulateQ _ _ (cliHndlDrvImplStdSmM_forgetS2 S l (modelPrims X W) run W qep decT encT
      bhNoExtWithSpqr (fun _ _ _ _ _ => some b))]
  congr 1; funext ⟨⟨b', ds⟩, st⟩
  split_ifs <;> simp

/-- Projecting away the `List Inputs` log of `cliPqHndlExpFlagged` recovers `cliPqHndlExp`. -/
theorem cliPqHndlExpFlagged_faithful {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) :
    𝒟[Prod.fst <$> cliPqHndlExpFlagged S run X W l qep decT encT A] =
      𝒟[cliPqHndlExp S run X W l qep decT encT A] := by
  rw [cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli, cliPqHndlExp_eq_fullPcs_guardPostCorrCli]
  exact cliPqHndlFullPcsExpFlagged_faithful S run X W l qep decT encT (guardPostCorrCli A)

private def AgreeW (bad : Inputs → Prop) {α : Type} (m₁ m₂ : LogM α) : Prop :=
  ∀ p : α × List Inputs → Prop,
    Pr{let z ← m₁.run}[p z ∧ GoodLog bad z.2] =
      Pr{let z ← m₂.run}[p z ∧ GoodLog bad z.2]

private theorem AgreeW.refl {bad : Inputs → Prop} {α : Type} (m : LogM α) : AgreeW bad m m :=
  fun _ => rfl

private theorem AgreeW.map {bad : Inputs → Prop} {α β : Type} (f : α → β) {m₁ m₂ : LogM α}
    (hm : AgreeW bad m₁ m₂) : AgreeW bad (f <$> m₁) (f <$> m₂) := by
  intro p
  simp only [WriterT.run_map, prEvent_map]
  exact hm fun x => p (f x.1, x.2)

private theorem AgreeW.cliRunLogged {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (i : Inputs) :
    AgreeW bad (CryptoVerification.E2E.cliRunLogged run i) (CryptoVerification.E2E.cliRunLogged run₀ i) := by
  intro p
  have hrun_eq (r : CliRun) : (CryptoVerification.E2E.cliRunLogged r i).run = pure (r i, [i]) := by
    simp [CryptoVerification.E2E.cliRunLogged, MonadWriter.tell]
  by_cases hi : bad i
  · rw [hrun_eq, hrun_eq]
    rw [prEvent_eq_zero_of_forall_mem_support _ _ (by
          intro z hz ⟨_, hg⟩
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact hg i (List.mem_singleton.mpr rfl) hi),
      prEvent_eq_zero_of_forall_mem_support _ _ (by
          intro z hz ⟨_, hg⟩
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact hg i (List.mem_singleton.mpr rfl) hi)]
  · rw [hrun_eq, hrun_eq, hrun i hi]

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
    dsimp only [F]
    rw [prEvent_map, prEvent_map,
      prEvent_congr _ _ (fun y => (p (y.1, x.2 ++ y.2) ∧ GoodLog bad x.2) ∧ GoodLog bad y.2)
        (fun y => by rw [goodLog_append_iff]; tauto),
      prEvent_congr ((k₂ x.1).run) _
        (fun y => (p (y.1, x.2 ++ y.2) ∧ GoodLog bad x.2) ∧ GoodLog bad y.2)
        (fun y => by rw [goodLog_append_iff]; tauto)]
    exact hk x.1 (fun y => p (y.1, x.2 ++ y.2) ∧ GoodLog bad x.2)
  have hF_ind (k : α → LogM β) (x : α × List Inputs) : F k x = G.indicator (F k) x := by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      dsimp only [F]
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_not _ _ fun y ⟨_, hg⟩ =>
        hx ((goodLog_append_iff bad x.2 y.2).mp hg).1
  have hrestrict : 𝒟[m₁.run].restrict G = 𝒟[m₂.run].restrict G := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    change 𝒟[m₁.run] {z | z ∈ A ∧ GoodLog bad z.2} = 𝒟[m₂.run] {z | z ∈ A ∧ GoodLog bad z.2}
    rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    exact hm (· ∈ A)
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  change ∫⁻ x, F k₁ x ∂𝒟[m₁.run] = ∫⁻ x, F k₂ x ∂𝒟[m₂.run]
  calc ∫⁻ x, F k₁ x ∂𝒟[m₁.run]
      = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₁.run] :=
          lintegral_congr fun x => by rw [hF_eq x, ← hF_ind k₂ x]
    _ = ∫⁻ x, F k₂ x ∂(𝒟[m₁.run].restrict G) :=
          lintegral_indicator MeasurableSet.of_discrete _
    _ = ∫⁻ x, F k₂ x ∂(𝒟[m₂.run].restrict G) := by rw [hrestrict]
    _ = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₂.run] :=
          (lintegral_indicator MeasurableSet.of_discrete _).symm
    _ = ∫⁻ x, F k₂ x ∂𝒟[m₂.run] :=
          lintegral_congr fun x => (hF_ind k₂ x).symm

private theorem AgreeW.bind_same {bad : Inputs → Prop} {α β : Type} (m : LogM α)
    {k₁ k₂ : α → LogM β} (hk : ∀ a, AgreeW bad (k₁ a) (k₂ a)) :
    AgreeW bad (m >>= k₁) (m >>= k₂) :=
  AgreeW.bind (AgreeW.refl m) hk

private def AgreeS1 (bad : Inputs → Prop) {σ α : Type} (m₁ m₂ : StateT σ LogM α) : Prop :=
  ∀ s, AgreeW bad (m₁.run s) (m₂.run s)

private theorem AgreeS1.refl {bad : Inputs → Prop} {σ α : Type} (m : StateT σ LogM α) :
    AgreeS1 bad m m :=
  fun _ => AgreeW.refl _

private theorem AgreeS1.bind {bad : Inputs → Prop} {σ α β : Type}
    {m₁ m₂ : StateT σ LogM α} {k₁ k₂ : α → StateT σ LogM β}
    (hm : AgreeS1 bad m₁ m₂) (hk : ∀ a, AgreeS1 bad (k₁ a) (k₂ a)) :
    AgreeS1 bad (m₁ >>= k₁) (m₂ >>= k₂) :=
  fun s => by simp only [StateT.run_bind]; exact AgreeW.bind (hm s) fun x => hk x.1 x.2

private theorem AgreeS1.bind_same {bad : Inputs → Prop} {σ α β : Type}
    (m : StateT σ LogM α) {k₁ k₂ : α → StateT σ LogM β}
    (hk : ∀ a, AgreeS1 bad (k₁ a) (k₂ a)) :
    AgreeS1 bad (m >>= k₁) (m >>= k₂) :=
  AgreeS1.bind (AgreeS1.refl m) hk

private theorem AgreeS1.lift {bad : Inputs → Prop} {σ α : Type} {m₁ m₂ : LogM α}
    (hm : AgreeW bad m₁ m₂) :
    AgreeS1 bad (StateT.lift m₁ : StateT σ LogM α) (StateT.lift m₂ : StateT σ LogM α) :=
  fun _ => by simp only [StateT.run_lift]; exact AgreeW.bind hm fun _ => AgreeW.refl _

private def AgreeS2 (bad : Inputs → Prop) {σ₁ σ₂ α : Type}
    (m₁ m₂ : StateT σ₁ (StateT σ₂ LogM) α) : Prop :=
  ∀ s₁, AgreeS1 bad (m₁.run s₁) (m₂.run s₁)

private theorem AgreeS2.refl {bad : Inputs → Prop} {σ₁ σ₂ α : Type}
    (m : StateT σ₁ (StateT σ₂ LogM) α) : AgreeS2 bad m m :=
  fun _ => AgreeS1.refl _

private theorem AgreeS2.pure {bad : Inputs → Prop} {σ₁ σ₂ α : Type} (x : α) :
    AgreeS2 bad (pure x : StateT σ₁ (StateT σ₂ LogM) α) (pure x) :=
  AgreeS2.refl _

private theorem AgreeS2.bind {bad : Inputs → Prop} {σ₁ σ₂ α β : Type}
    {m₁ m₂ : StateT σ₁ (StateT σ₂ LogM) α}
    {k₁ k₂ : α → StateT σ₁ (StateT σ₂ LogM) β}
    (hm : AgreeS2 bad m₁ m₂) (hk : ∀ a, AgreeS2 bad (k₁ a) (k₂ a)) :
    AgreeS2 bad (m₁ >>= k₁) (m₂ >>= k₂) :=
  fun s₁ => by simp only [StateT.run_bind]; exact AgreeS1.bind (hm s₁) fun x => hk x.1 x.2

private theorem AgreeS2.bind_same {bad : Inputs → Prop} {σ₁ σ₂ α β : Type}
    (m : StateT σ₁ (StateT σ₂ LogM) α)
    {k₁ k₂ : α → StateT σ₁ (StateT σ₂ LogM) β}
    (hk : ∀ a, AgreeS2 bad (k₁ a) (k₂ a)) :
    AgreeS2 bad (m >>= k₁) (m >>= k₂) :=
  AgreeS2.bind (AgreeS2.refl m) hk

private theorem AgreeS2.lift {bad : Inputs → Prop} {σ₁ σ₂ α : Type} {m₁ m₂ : StateT σ₂ LogM α}
    (hm : AgreeS1 bad m₁ m₂) :
    AgreeS2 bad (StateT.lift m₁ : StateT σ₁ (StateT σ₂ LogM) α) (StateT.lift m₂) :=
  fun _ => by simp only [StateT.run_lift]; exact AgreeS1.bind hm fun _ => AgreeS1.refl _

private theorem AgreeS2.lift2 {bad : Inputs → Prop} {σ₁ σ₂ α : Type} {m₁ m₂ : LogM α}
    (hm : AgreeW bad m₁ m₂) :
    AgreeS2 bad (StateT.lift (StateT.lift m₁) : StateT σ₁ (StateT σ₂ LogM) α)
      (StateT.lift (StateT.lift m₂)) :=
  AgreeS2.lift (AgreeS1.lift hm)

private theorem AgreeS2.ite {bad : Inputs → Prop} {σ₁ σ₂ α : Type} {c : Prop} [Decidable c]
    {t₁ t₂ e₁ e₂ : StateT σ₁ (StateT σ₂ LogM) α}
    (ht : AgreeS2 bad t₁ t₂) (he : AgreeS2 bad e₁ e₂) :
    AgreeS2 bad (if c then t₁ else e₁) (if c then t₂ else e₂) := by
  split_ifs <;> assumption

private theorem AgreeS2.add {bad : Inputs → Prop} {ι₁ ι₂ σ₁ σ₂ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {h₁ g₁ : QueryImpl spec₁ (StateT σ₁ (StateT σ₂ LogM))}
    {h₂ g₂ : QueryImpl spec₂ (StateT σ₁ (StateT σ₂ LogM))}
    (hh₁ : ∀ q, AgreeS2 bad (h₁ q) (g₁ q)) (hh₂ : ∀ q, AgreeS2 bad (h₂ q) (g₂ q))
    (q : (spec₁ + spec₂).Domain) :
    AgreeS2 bad ((h₁ + h₂) q) ((g₁ + g₂) q) := by
  rcases q with q₁ | q₂
  · exact hh₁ q₁
  · exact hh₂ q₂

private theorem AgreeS2.simulateQ {bad : Inputs → Prop} {ι σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (impl₁ impl₂ : QueryImpl spec (StateT σ₁ (StateT σ₂ LogM)))
    (himpl : ∀ t, AgreeS2 bad (impl₁ t) (impl₂ t)) {α : Type}
    (oa : OracleComp spec α) :
    AgreeS2 bad (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact AgreeS2.refl _
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact AgreeS2.bind (himpl t) ih

private theorem agreeW_cliPqReceiveM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (l : Nat)
    {S : SignalPqxdh.Setup} {l' : Nat} (bi : ModelDriverInstance S l')
    (s : CliPartyState) (c : List (BitVec 8)) (rc : BitVec 256) :
    AgreeW bad (cliPqReceiveM (cliRunLogged run) l bi s c rc)
      (cliPqReceiveM (cliRunLogged run₀) l bi s c rc) := by
  dsimp only [cliPqReceiveM]
  cases cliPqLenOk c with
  | false => exact AgreeW.refl _
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases s.bin.party with
    | A =>
      dsimp only
      split_ifs
      · exact AgreeW.refl _
      · exact AgreeW.map _ (AgreeW.map _ (AgreeW.cliRunLogged hrun _))
    | B =>
      dsimp only
      cases bhDecodePreKeyMsgE c with
      | none =>
        dsimp only
        split_ifs
        · exact AgreeW.refl _
        · exact AgreeW.map _ (AgreeW.map _ (AgreeW.cliRunLogged hrun _))
        · exact AgreeW.refl _
      | some _ =>
        dsimp only
        split_ifs
        · exact AgreeW.map _ (AgreeW.map _ (AgreeW.cliRunLogged hrun _))
        · exact AgreeW.refl _
        · exact AgreeW.map _ (AgreeW.map _ (AgreeW.cliRunLogged hrun _))
        · exact AgreeW.refl _

private theorem agreeS1_cliOracleImplRM {bad : Inputs → Prop} {Key St' St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (proj : St' → St)
    (sm₁ sm₂ : SMSchemeRM LogM Key St' Msg Coins RCoins C)
    (hsend : ∀ s m coins, AgreeW bad (sm₁.send s m coins) (sm₂.send s m coins))
    (hrecv : ∀ s c rc, AgreeW bad (sm₁.receive s c rc) (sm₂.receive s c rc))
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C) (q : (CryptoGames.SM.spec St Msg Coins C).Domain) :
    AgreeS1 bad (cliOracleImplRM proj sm₁ Δ qep cfg q) (cliOracleImplRM proj sm₂ Δ qep cfg q) := by
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change AgreeS1 bad (transmitRM sm₁ Δ qep cfg (P, m, r)) (transmitRM sm₂ Δ qep cfg (P, m, r))
    unfold transmitRM
    refine AgreeS1.bind_same _ fun s => ?_
    cases cfg.sendOK s P with
    | false => exact AgreeS1.refl _
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases s.win with
      | true => exact AgreeS1.refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine AgreeS1.bind_same _ fun ⟨coins, bf⟩ => ?_
        cases s.epMgmt Δ qep P bf with
        | none => exact AgreeS1.refl _
        | some _ => exact AgreeS1.bind (AgreeS1.lift (hsend _ _ _)) fun _ => AgreeS1.refl _
  · change AgreeS1 bad (challRM sm₁ Δ qep cfg (P, m₀, m₁, r)) (challRM sm₂ Δ qep cfg (P, m₀, m₁, r))
    unfold challRM
    refine AgreeS1.bind_same _ fun s => ?_
    cases cfg.sendOK s P with
    | false => exact AgreeS1.refl _
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases s.win with
      | true => exact AgreeS1.refl _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine AgreeS1.bind_same _ fun ⟨coins, bf⟩ => ?_
        cases s.epMgmt Δ qep P bf with
        | none => exact AgreeS1.refl _
        | some s₁ =>
          dsimp only
          cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) with
          | true => exact AgreeS1.refl _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact AgreeS1.bind (AgreeS1.lift (hsend _ _ _)) fun _ => AgreeS1.refl _
  · change AgreeS1 bad (deliverRM sm₁ cfg (P, c)) (deliverRM sm₂ cfg (P, c))
    unfold deliverRM
    refine AgreeS1.bind_same _ fun s => ?_
    cases s.win with
    | true => exact AgreeS1.refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases s.inTransit P.other c with
      | none => exact AgreeS1.refl _
      | some _ =>
        dsimp only
        refine AgreeS1.bind_same _ fun _ => ?_
        exact AgreeS1.bind (AgreeS1.lift (hrecv _ _ _)) fun _ => AgreeS1.refl _
  · change AgreeS1 bad (injectRM sm₁ Δ qep cfg (P, c)) (injectRM sm₂ Δ qep cfg (P, c))
    unfold injectRM
    refine AgreeS1.bind_same _ fun s => ?_
    cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c)) with
    | true => exact AgreeS1.refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine AgreeS1.bind_same _ fun _ => ?_
      exact AgreeS1.bind (AgreeS1.lift (hrecv _ _ _)) fun _ => AgreeS1.refl _
  · exact AgreeS1.refl _

private theorem agreeS2_cliRunStdSMM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : CliDriverState S l) (i : Nat) (bi : ModelDriverInstance S l)
    (im : ModelDriverInstanceMeta S) (gs : GameState CliPartyState (Plain l) (List (BitVec 8)))
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    AgreeS2 bad (cliRunStdSMM S l (cliRunLogged run) qep decT encT ds i bi im gs q)
      (cliRunStdSMM S l (cliRunLogged run₀) qep decT encT ds i bi im gs q) := by
  unfold cliRunStdSMM
  refine AgreeS2.bind (AgreeS2.lift2 ?_) fun _ => AgreeS2.refl _
  exact agreeS1_cliOracleImplRM CliPartyState.bin _ _
    (fun s m rs => AgreeW.map _ (AgreeW.cliRunLogged hrun _))
    (fun s c rc => agreeW_cliPqReceiveM hrun l bi s c rc)
    (2 + 1) qep _ q _

private theorem agreeS2_cliStepLocalSMM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (qep : Nat) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : CliDriverState S l) (i : Nat) (bi : ModelDriverInstance S l)
    (im : ModelDriverInstanceMeta S) (gs : GameState CliPartyState (Plain l) (List (BitVec 8)))
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    AgreeS2 bad (cliStepLocalSMM S l (cliRunLogged run) qep decT encT ds i bi im gs q)
      (cliStepLocalSMM S l (cliRunLogged run₀) qep decT encT ds i bi im gs q) := by
  rcases q with (((_ | _) | ⟨p, _⟩) | ⟨p, _⟩) | _
  · exact agreeS2_cliRunStdSMM hrun S l qep decT encT ds i bi im gs _
  · exact agreeS2_cliRunStdSMM hrun S l qep decT encT ds i bi im gs _
  · cases p
    · exact AgreeS2.ite (AgreeS2.pure _)
        (agreeS2_cliRunStdSMM hrun S l qep decT encT ds i bi im gs _)
    · exact AgreeS2.ite (AgreeS2.pure _)
        (agreeS2_cliRunStdSMM hrun S l qep decT encT ds i bi im gs _)
  · cases p
    · exact AgreeS2.ite (AgreeS2.pure _)
        (agreeS2_cliRunStdSMM hrun S l qep decT encT ds i bi im gs _)
    · exact AgreeS2.ite (AgreeS2.pure _)
        (AgreeS2.ite (AgreeS2.pure _)
          (agreeS2_cliRunStdSMM hrun S l qep decT encT ds i bi im gs _))
  · exact agreeS2_cliRunStdSMM hrun S l qep decT encT ds i bi im gs _

private theorem agreeS2_cliDrvStartM {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (S : SignalPqxdh.Setup) (l : Nat)
    (P : SignalPqxdh.Primitives) (W : PEParams) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) :
    AgreeS2 bad (cliDrvStartM S l P (cliRunLogged run) W mode sid)
      (cliDrvStartM S l P (cliRunLogged run₀) W mode sid) := by
  unfold cliDrvStartM
  refine AgreeS2.bind_same _ fun ds => ?_
  cases bhDrvGuard ds.toModelDriverState sid with
  | none => exact AgreeS2.pure _
  | some g =>
    rcases g with ⟨hdr, bnd, u_resp, j_resp⟩
    dsimp only
    refine AgreeS2.bind_same _ fun _ => ?_
    refine AgreeS2.bind_same _ fun r1 => ?_
    rcases r1 with ⟨resp1, st1⟩
    cases resp1 <;> try (dsimp only; with_reducible exact AgreeS2.pure _)
    dsimp only
    refine AgreeS2.bind_same _ fun r2 => ?_
    rcases r2 with ⟨resp2, st⟩
    cases resp2 <;> try (dsimp only; with_reducible exact AgreeS2.pure _)
    dsimp only
    refine AgreeS2.bind_same _ fun t_dr => ?_
    cases ds.initTapes.find? (fun (s, _, _, _) => s == sid) with
    | none => exact AgreeS2.pure _
    | some it =>
      rcases it with ⟨_, u_init, _, t_init⟩
      dsimp only
      cases st.principals.find? (fun (idx, _) => idx == u_init.val) with
      | none => exact AgreeS2.pure _
      | some ip =>
        rcases ip with ⟨_, initPrinEntry⟩
        dsimp only
        cases st.principals.find? (fun (idx, _) => idx == u_resp.val) with
        | none => exact AgreeS2.pure _
        | some rp =>
          rcases rp with ⟨_, respPrinEntry⟩
          dsimp only
          cases st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
          | none => exact AgreeS2.pure _
          | some spk =>
            rcases spk with ⟨_, respSpkEntry⟩
            dsimp only
            have htail : ∀ (opkSk? : Option (Option (Nat × SignalPqxdh.Bytes)))
                (st' : SignalPqxdh.KeyIndState S),
                AgreeS2 bad ((do
                  let some opkOpt := opkSk? | return none
                  let some meA := mkMeEStrict u_init.val initPrinEntry.secIKA0 | return none
                  let some meB := mkMeEStrict u_resp.val respPrinEntry.secIKA0 | return none
                  let some keysB := mkKeysEStrict j_resp.val respSpkEntry opkOpt | return none
                  let some bundleE := mkBundleEStrict u_resp.val bnd | return none
                  let dA : PqParty :=
                    { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB),
                      session := none, signed := [], oneTime := [], kyberOneTime := [],
                      kyberLastResort := [] }
                  let some stA0 ←
                    StateT.lift (StateT.lift (cliPqInitM (cliRunLogged run) W dA bundleE
                      (appendInitiateTape t_init t_dr)))
                    | return none
                  let stB0Bin : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                  let bi0 : ModelDriverInstance S l :=
                    { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                      meA := meA, meB := meB, keysB := keysB, stA0 := stA0.bin, stB0 := stB0Bin, gs := none }
                  let stB0 := cliPartyStateB0 W bi0 (cliPqSigsOf st bi0)
                  let scheme := cliPqSchemeM (cliRunLogged run) l bi0 stA0 stB0
                  let gsDir :=
                    (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB ‹_›).map
                      (fun b => scheme.initState () b)
                  let gs := gsDir.map (cliMapGameState CliPartyState.bin)
                  let bi : ModelDriverInstance S l := { bi0 with gs := gs }
                  let im0 : ModelDriverInstanceMeta S :=
                    { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
                  StateT.lift (set st')
                  set { ds with bhInsts := ds.bhInsts ++ [bi], instMeta := ds.instMeta ++ [im0],
                                instGs := ds.instGs ++ [gsDir] }
                  return some ds.bhInsts.length) : CliDrvMT S l LogM (Option Nat)) ((do
                  let some opkOpt := opkSk? | return none
                  let some meA := mkMeEStrict u_init.val initPrinEntry.secIKA0 | return none
                  let some meB := mkMeEStrict u_resp.val respPrinEntry.secIKA0 | return none
                  let some keysB := mkKeysEStrict j_resp.val respSpkEntry opkOpt | return none
                  let some bundleE := mkBundleEStrict u_resp.val bnd | return none
                  let dA : PqParty :=
                    { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB),
                      session := none, signed := [], oneTime := [], kyberOneTime := [],
                      kyberLastResort := [] }
                  let some stA0 ←
                    StateT.lift (StateT.lift (cliPqInitM (cliRunLogged run₀) W dA bundleE
                      (appendInitiateTape t_init t_dr)))
                    | return none
                  let stB0Bin : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                  let bi0 : ModelDriverInstance S l :=
                    { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                      meA := meA, meB := meB, keysB := keysB, stA0 := stA0.bin, stB0 := stB0Bin, gs := none }
                  let stB0 := cliPartyStateB0 W bi0 (cliPqSigsOf st bi0)
                  let scheme := cliPqSchemeM (cliRunLogged run₀) l bi0 stA0 stB0
                  let gsDir :=
                    (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB ‹_›).map
                      (fun b => scheme.initState () b)
                  let gs := gsDir.map (cliMapGameState CliPartyState.bin)
                  let bi : ModelDriverInstance S l := { bi0 with gs := gs }
                  let im0 : ModelDriverInstanceMeta S :=
                    { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
                  StateT.lift (set st')
                  set { ds with bhInsts := ds.bhInsts ++ [bi], instMeta := ds.instMeta ++ [im0],
                                instGs := ds.instGs ++ [gsDir] }
                  return some ds.bhInsts.length) : CliDrvMT S l LogM (Option Nat)) := by
              intro opkSk? st'
              cases opkSk? with
              | none => exact AgreeS2.pure _
              | some opkOpt =>
                dsimp only
                cases mkMeEStrict u_init.val initPrinEntry.secIKA0 with
                | none => exact AgreeS2.pure _
                | some meA =>
                  dsimp only
                  cases mkMeEStrict u_resp.val respPrinEntry.secIKA0 with
                  | none => exact AgreeS2.pure _
                  | some meB =>
                    dsimp only
                    cases mkKeysEStrict j_resp.val respSpkEntry opkOpt with
                    | none => exact AgreeS2.pure _
                    | some keysB =>
                      dsimp only
                      cases mkBundleEStrict u_resp.val bnd with
                      | none => exact AgreeS2.pure _
                      | some bundleE =>
                        dsimp only
                        refine AgreeS2.bind
                          (AgreeS2.lift2 (AgreeW.map _ (AgreeW.cliRunLogged hrun _)))
                          fun stA0? => ?_
                        cases stA0? with
                        | none => exact AgreeS2.pure _
                        | some stA0 =>
                          dsimp only [SMSchemeRM.initState, cliPqSchemeM]
                          exact AgreeS2.refl _
            cases hdr.opkId? with
            | none => simp only [pure_bind]; exact htail (some none) st
            | some opkId =>
              dsimp only
              cases st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat)) with
              | none => simp only [pure_bind]; exact htail none st
              | some oe =>
                dsimp only
                cases hcon : oe.2.consumed with
                | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]; exact htail none st
                | false => simp only [Bool.not_false, ↓reduceIte, pure_bind]; exact htail (some (some (opkId.toNat, oe.2.opkSk))) _

private theorem cliHndlDrvImplStdSmM_agree {bad : Inputs → Prop} {run run₀ : CliRun}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (W : PEParams) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (CliDrvMT S l LogM)) (mode : BHDrvMode S)
    (t : (cliGameSpec S l (BitVec 512)).Domain) :
    AgreeS2 bad (cliHndlDrvImplStdSmM S l P (cliRunLogged run) W qep decT encT ext mode t)
      (cliHndlDrvImplStdSmM S l P (cliRunLogged run₀) W qep decT encT ext mode t) := by
  refine AgreeS2.add (AgreeS2.add (AgreeS2.add (fun _ => AgreeS2.refl _) (fun _ => AgreeS2.refl _)) ?_) ?_ t
  · intro q
    cases q with
    | startDR sid => exact agreeS2_cliDrvStartM hrun S l P W mode sid
  · intro ⟨i, sq⟩
    dsimp only [cliDrvSMM]
    refine AgreeS2.bind_same _ fun ds => ?_
    refine AgreeS2.ite (AgreeS2.pure _) ?_
    cases ds.bhInsts[i]? with
    | none => exact AgreeS2.pure _
    | some bi =>
      cases ds.instMeta[i]? with
      | none => exact AgreeS2.pure _
      | some im =>
        dsimp only
        refine AgreeS2.ite (AgreeS2.refl _) ?_
        cases ds.instGs[i]? with
        | none => exact AgreeS2.refl _
        | some gsOpt =>
          cases gsOpt with
          | none => exact AgreeS2.refl _
          | some gs => exact agreeS2_cliStepLocalSMM hrun S l qep decT encT ds i bi im gs sq

/-- `cliPqHndlFullPcsExpFlagged` agrees on every `GoodLog bad` event when `run` and `run₀` agree
off `bad`. -/
theorem cliPqHndlFullPcsExpFlagged_agree (S : SignalPqxdh.Setup) {run run₀ : CliRun}
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) {bad : Inputs → Prop}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (p : Bool × List Inputs → Prop) :
    Pr{let z ← cliPqHndlFullPcsExpFlagged S run X W l qep decT encT A}[p z ∧ GoodLog bad z.2] =
      Pr{let z ← cliPqHndlFullPcsExpFlagged S run₀ X W l qep decT encT A}[p z ∧ GoodLog bad z.2] := by
  unfold cliPqHndlFullPcsExpFlagged
  refine AgreeW.bind_same _ (fun b => ?_) p
  exact AgreeW.bind
    (AgreeS2.simulateQ _ _
      (cliHndlDrvImplStdSmM_agree hrun S l (modelPrims X W) W qep decT encT
        (liftQueryImplStateT2 (n := LogM) bhNoExtWithSpqr) (fun _ _ _ _ _ => some b))
      _ {} (SignalPqxdh.KeyIndState.empty S true))
    (fun _ => AgreeW.refl _)

/-- `cliPqHndlExpFlagged` agrees on every `GoodLog bad` event when `run` and `run₀` agree off `bad`. -/
theorem cliPqHndlExpFlagged_agree (S : SignalPqxdh.Setup) {run run₀ : CliRun}
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) {bad : Inputs → Prop}
    (hrun : ∀ i, ¬ bad i → run i = run₀ i) (p : Bool × List Inputs → Prop) :
    Pr{let z ← cliPqHndlExpFlagged S run X W l qep decT encT A}[p z ∧ GoodLog bad z.2] =
      Pr{let z ← cliPqHndlExpFlagged S run₀ X W l qep decT encT A}[p z ∧ GoodLog bad z.2] := by
  rw [cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli,
    cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli]
  exact cliPqHndlFullPcsExpFlagged_agree S X W l qep decT encT (guardPostCorrCli A) hrun p

/-- Bounds `CliPqxdhHndlFullPcsAdvantage` at `run` via a halted experiment at `run₀` with a single
union bound over `CliKemFailProbHndlFullPcs` and `CliPqxdhHndlFullPcsFlagProb`. -/
theorem cliPqHndlFullPcsAdvantage_le_add_kemFail_and_badProb (S : SignalPqxdh.Setup)
    {run run₀ : CliRun} (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512))
    (exp_H : ProbComp Bool) (δ_extra : ℝ≥0∞)
    {bad : Inputs → Prop} (hrun : ∀ i, ¬ bad i → run i = run₀ i)
    (hH : ∀ b : Bool,
      Pr{let z ← cliPqHndlFullPcsExpFlagged S run₀ X W l qep decT encT A}[
        z.1 = b ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
          𝒟[exp_H] {b} + δ_extra) :
    CliPqxdhHndlFullPcsAdvantage S run X W l qep decT encT A ≤
      𝒟[exp_H].boolBias + 2 * δ_extra +
        2 * CliKemFailProbHndlFullPcs S run X W l qep decT encT A +
        2 * CliPqxdhHndlFullPcsFlagProb S run X W l qep decT encT A bad := by
  unfold CliPqxdhHndlFullPcsAdvantage CliKemFailProbHndlFullPcs CliPqxdhHndlFullPcsFlagProb
  rw [← cliPqHndlFullPcsExpFlagged_faithful S run X W l qep decT encT A]
  have hdist :
      (𝒟[Prod.fst <$> cliPqHndlFullPcsExpFlagged S run X W l qep decT encT A]).boolDist 𝒟[exp_H] ≤
        δ_extra +
          Pr{let z ← cliPqHndlFullPcsExpFlagged S run X W l qep decT encT A}[
            W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true] +
          Pr{let z ← cliPqHndlFullPcsExpFlagged S run X W l qep decT encT A}[∃ i ∈ z.2, bad i] := by
    refine boolDist_fst_le_add_prEvent_of_agree
      (cliPqHndlFullPcsExpFlagged S run X W l qep decT encT A)
      (cliPqHndlFullPcsExpFlagged S run₀ X W l qep decT encT A)
      exp_H
      (fun z => W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)
      (fun z => ∃ i ∈ z.2, bad i)
      δ_extra (fun p => ?_) hH
    have hnot (z : Bool × List Inputs) : ¬ (∃ i ∈ z.2, bad i) ↔ GoodLog bad z.2 :=
      ⟨fun h i hi hb => h ⟨i, hi, hb⟩, fun hg ⟨i, hi, hb⟩ => hg i hi hb⟩
    rw [prEvent_congr _ _ (fun z => p z ∧ GoodLog bad z.2)
          (fun z => and_congr_right fun _ => hnot z),
        prEvent_congr _ _ (fun z => p z ∧ GoodLog bad z.2)
          (fun z => and_congr_right fun _ => hnot z)]
    exact cliPqHndlFullPcsExpFlagged_agree S X W l qep decT encT A hrun p
  refine (boolBias_le_add_two_mul_of_boolDist_le _ _ _ hdist).trans ?_
  simp only [mul_add]
  exact le_of_eq (by ac_rfl)

/-- Bounds `CliPqxdhHndlAdvantage` at `run` via a halted experiment at `run₀` with a single union
bound over `CliKemFailProbHndl` and `CliPqxdhHndlFlagProb`. -/
theorem cliPqHndlAdvantage_le_add_kemFail_and_badProb (S : SignalPqxdh.Setup) {run run₀ : CliRun}
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512))
    (exp_H : ProbComp Bool) (δ_extra : ℝ≥0∞)
    {bad : Inputs → Prop} (hrun : ∀ i, ¬ bad i → run i = run₀ i)
    (hH : ∀ b : Bool,
      Pr{let z ← cliPqHndlExpFlagged S run₀ X W l qep decT encT A}[
        z.1 = b ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
          𝒟[exp_H] {b} + δ_extra) :
    CliPqxdhHndlAdvantage S run X W l qep decT encT A ≤
      𝒟[exp_H].boolBias + 2 * δ_extra +
        2 * CliKemFailProbHndl S run X W l qep decT encT A +
        2 * CliPqxdhHndlFlagProb S run X W l qep decT encT A bad := by
  unfold CliPqxdhHndlAdvantage CliKemFailProbHndl CliPqxdhHndlFlagProb
  rw [cliPqHndlExp_eq_fullPcs_guardPostCorrCli, cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli]
  exact cliPqHndlFullPcsAdvantage_le_add_kemFail_and_badProb S X W l qep decT encT
    (guardPostCorrCli A) exp_H δ_extra hrun
    (fun b => by rw [← cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli]; exact hH b)

/-- Specialization of `cliPqHndlFullPcsAdvantage_le_add_kemFail_and_badProb` with no excused aborts. -/
theorem cliPqHndlFullPcsAdvantage_le_add_kemFail (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512))
    (exp_H : ProbComp Bool) (δ_extra : ℝ≥0∞)
    (hH : ∀ b : Bool,
      Pr{let z ← cliPqHndlFullPcsExpFlagged S run X W l qep decT encT A}[
        z.1 = b ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
          𝒟[exp_H] {b} + δ_extra) :
    CliPqxdhHndlFullPcsAdvantage S run X W l qep decT encT A ≤
      𝒟[exp_H].boolBias + 2 * δ_extra +
        2 * CliKemFailProbHndlFullPcs S run X W l qep decT encT A := by
  have h := cliPqHndlFullPcsAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run)
    X W l qep decT encT A exp_H δ_extra (bad := fun _ => False) (fun _ _ => rfl) hH
  have hzero : CliPqxdhHndlFullPcsFlagProb S run X W l qep decT encT A (fun _ => False) = 0 := by
    unfold CliPqxdhHndlFullPcsFlagProb
    exact prEvent_eq_zero_of_forall_not _ _ (by rintro _ ⟨_, _, hf⟩; exact hf)
  simpa only [hzero, mul_zero, add_zero] using h

/-- Specialization of `cliPqHndlAdvantage_le_add_kemFail_and_badProb` with no excused aborts. -/
theorem cliPqHndlAdvantage_le_add_kemFail (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512))
    (exp_H : ProbComp Bool) (δ_extra : ℝ≥0∞)
    (hH : ∀ b : Bool,
      Pr{let z ← cliPqHndlExpFlagged S run X W l qep decT encT A}[
        z.1 = b ∧ ¬ (W.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
          𝒟[exp_H] {b} + δ_extra) :
    CliPqxdhHndlAdvantage S run X W l qep decT encT A ≤
      𝒟[exp_H].boolBias + 2 * δ_extra +
        2 * CliKemFailProbHndl S run X W l qep decT encT A := by
  have h := cliPqHndlAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run)
    X W l qep decT encT A exp_H δ_extra (bad := fun _ => False) (fun _ _ => rfl) hH
  have hzero : CliPqxdhHndlFlagProb S run X W l qep decT encT A (fun _ => False) = 0 := by
    unfold CliPqxdhHndlFlagProb
    exact prEvent_eq_zero_of_forall_not _ _ (by rintro _ ⟨_, _, hf⟩; exact hf)
  simpa only [hzero, mul_zero, add_zero] using h

/-! ## 3. Hop A: send-coin log projection to `cliPqHndlExpProjCoinLogged` -/

/-- Retained-directory send-coin-logged HNDL CLI driver. -/
@[expose] def dirHndlDrvImplCoinLogged (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (CliDrvM S ℓ)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S ℓ (BitVec 512)) (CliDrvMT S ℓ CoinLogM) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S ℓ CoinLogM) +
    liftQueryImplStateT2 (n := CoinLogM) (fun q => bhLiftCli (bhHndlDrvKeyInd S ℓ P false q)) +
    liftQueryImplStateT2 (n := CoinLogM) (cliDrvCtl S ℓ P run W mode) +
    dirDrvSMCoinLogged S ℓ run qep decT encT (liftQueryImplStateT2 (n := CoinLogM) ext)

/-- Retained-directory counterpart of `cliPqHndlFullPcsExpProjCoinLogged` over `CoinLogM`
(running `A` directly without guarding post-compromise queries). -/
@[expose] def dirPqHndlFullPcsExpCoinLogged (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  WriterT.run do
    let P := modelPrims X W
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let ((b', ds), st) ←
      (((simulateQ (dirHndlDrvImplCoinLogged S ℓ P run W qep decT encT bhNoExtWithSpqr
          (fun _ _ _ _ _ => some b)) A.run).run {}).run
        (SignalPqxdh.KeyIndState.empty S true))
    if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
    else return (b' == b || driverSomeInstanceWon ds.toModelDriverState b)

/-- Retained-directory counterpart of `cliPqHndlExpProjCoinLogged` over `CoinLogM`. -/
@[expose] def dirPqHndlExpCoinLogged (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ProbComp (Bool × List (BitVec 512)) :=
  dirPqHndlFullPcsExpCoinLogged S run X W ℓ qep decT encT (guardPostCorrCli A)

private abbrev ByteLogM : Type → Type := WriterT (List (List (BitVec 8))) ProbComp

private def mapLogW {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂)
    (m : WriterT (List ω₁) ProbComp α) : WriterT (List ω₂) ProbComp α :=
  WriterT.mk (Prod.map id φ <$> m.run)

private theorem mapLogW_pure {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) (a : α) :
    mapLogW φ (pure a) = pure a := by
  show (mapLogW φ (pure a)).run = (pure a : WriterT (List ω₂) ProbComp α).run
  simp [mapLogW, hnil]

private theorem mapLogW_map {ω₁ ω₂ α β : Type} (φ : List ω₁ → List ω₂) (f : α → β)
    (m : WriterT (List ω₁) ProbComp α) :
    mapLogW φ (f <$> m) = f <$> mapLogW φ m := by
  show (mapLogW φ (f <$> m)).run = (f <$> mapLogW φ m).run
  simp [mapLogW, Functor.map_map]

private theorem mapLogW_bind {ω₁ ω₂ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys)
    (m : WriterT (List ω₁) ProbComp α) (k : α → WriterT (List ω₁) ProbComp β) :
    mapLogW φ (m >>= k) = mapLogW φ m >>= fun a => mapLogW φ (k a) := by
  show (mapLogW φ (m >>= k)).run = (mapLogW φ m >>= fun a => mapLogW φ (k a)).run
  simp [mapLogW, map_eq_bind_pure_comp, bind_assoc, happ]

private theorem mapLogW_liftM {ω₁ ω₂ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = [])
    (c : ProbComp α) :
    mapLogW φ (liftM c) = liftM c := by
  show (mapLogW φ (liftM c)).run = (liftM c : WriterT (List ω₂) ProbComp α).run
  dsimp [mapLogW, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp [Functor.map_map, hnil]

private def mapLogS1 {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (m : StateT σ (WriterT (List ω₁) ProbComp) α) :
    StateT σ (WriterT (List ω₂) ProbComp) α :=
  fun s => mapLogW φ (m.run s)

private theorem mapLogS1_run {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (m : StateT σ (WriterT (List ω₁) ProbComp) α) (s : σ) :
    (mapLogS1 φ m).run s = mapLogW φ (m.run s) := rfl

private theorem mapLogS1_pure {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = [])
    (a : α) :
    mapLogS1 φ (pure a : StateT σ (WriterT (List ω₁) ProbComp) α) = pure a := by
  ext s; exact mapLogW_pure φ hnil (a, s)

private theorem mapLogS1_map {ω₁ ω₂ σ α β : Type} (φ : List ω₁ → List ω₂) (f : α → β)
    (m : StateT σ (WriterT (List ω₁) ProbComp) α) :
    mapLogS1 φ (f <$> m) = f <$> mapLogS1 φ m := by
  ext s; simp only [mapLogS1_run, StateT.run_map, mapLogW_map]

private theorem mapLogS1_bind {ω₁ ω₂ σ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys)
    (m : StateT σ (WriterT (List ω₁) ProbComp) α)
    (k : α → StateT σ (WriterT (List ω₁) ProbComp) β) :
    mapLogS1 φ (m >>= k) = mapLogS1 φ m >>= fun a => mapLogS1 φ (k a) := by
  ext s; simp only [mapLogS1_run, StateT.run_bind, mapLogW_bind φ happ]

private theorem mapLogS1_get {ω₁ ω₂ σ : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) :
    mapLogS1 φ (get : StateT σ (WriterT (List ω₁) ProbComp) σ) = get := by
  ext s; exact mapLogW_pure φ hnil (s, s)

private theorem mapLogS1_set {ω₁ ω₂ σ : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = [])
    (s' : σ) :
    mapLogS1 φ (set s' : StateT σ (WriterT (List ω₁) ProbComp) PUnit) = set s' := by
  ext s; exact mapLogW_pure φ hnil ((), s')

private theorem mapLogS1_lift {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (m : WriterT (List ω₁) ProbComp α) :
    mapLogS1 φ (StateT.lift m : StateT σ (WriterT (List ω₁) ProbComp) α) =
      StateT.lift (mapLogW φ m) := by
  ext s
  simp only [mapLogS1_run, StateT.run_lift, bind_pure_comp, mapLogW_map]

private theorem mapLogS1_liftM_prob {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (hnil : φ [] = []) (c : ProbComp α) :
    mapLogS1 φ (liftM c : StateT σ (WriterT (List ω₁) ProbComp) α) = liftM c := by
  change mapLogS1 φ (StateT.lift (liftM c)) = StateT.lift (liftM c)
  rw [mapLogS1_lift, mapLogW_liftM φ hnil]

private theorem mapLogS1_liftStateT {ω₁ ω₂ σ α : Type} (φ : List ω₁ → List ω₂)
    (hnil : φ [] = []) (x : StateT σ ProbComp α) :
    mapLogS1 φ (liftStateT (n := WriterT (List ω₁) ProbComp) x) =
      liftStateT (n := WriterT (List ω₂) ProbComp) x := by
  ext s; exact mapLogW_liftM φ hnil (x s)

private def mapLogS2 {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂)
    (m : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) :
    StateT σ₁ (StateT σ₂ (WriterT (List ω₂) ProbComp)) α :=
  fun s₁ => mapLogS1 φ (m.run s₁)

private theorem mapLogS2_run {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂)
    (m : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) (s₁ : σ₁) :
    (mapLogS2 φ m).run s₁ = mapLogS1 φ (m.run s₁) := rfl

private theorem mapLogS2_pure {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂)
    (hnil : φ [] = []) (a : α) :
    mapLogS2 φ (pure a : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) = pure a := by
  ext s₁ s₂; exact mapLogW_pure φ hnil ((a, s₁), s₂)

private theorem mapLogS2_map {ω₁ ω₂ σ₁ σ₂ α β : Type} (φ : List ω₁ → List ω₂) (f : α → β)
    (m : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) :
    mapLogS2 φ (f <$> m) = f <$> mapLogS2 φ m := by
  ext s₁ s₂; simp only [mapLogS2_run, StateT.run_map, mapLogS1_map]

private theorem mapLogS2_bind {ω₁ ω₂ σ₁ σ₂ α β : Type} (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys)
    (m : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α)
    (k : α → StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) β) :
    mapLogS2 φ (m >>= k) = mapLogS2 φ m >>= fun a => mapLogS2 φ (k a) := by
  ext s₁ s₂; simp only [mapLogS2_run, StateT.run_bind, mapLogS1_bind φ happ]

private theorem mapLogS2_get {ω₁ ω₂ σ₁ σ₂ : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = []) :
    mapLogS2 φ (get : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) σ₁) = get := by
  ext s₁ s₂; exact mapLogW_pure φ hnil ((s₁, s₁), s₂)

private theorem mapLogS2_set {ω₁ ω₂ σ₁ σ₂ : Type} (φ : List ω₁ → List ω₂) (hnil : φ [] = [])
    (s₁' : σ₁) :
    mapLogS2 φ (set s₁' : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) PUnit) = set s₁' := by
  ext s₁ s₂; exact mapLogW_pure φ hnil (((), s₁'), s₂)

private theorem mapLogS2_lift {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂)
    (m : StateT σ₂ (WriterT (List ω₁) ProbComp) α) :
    mapLogS2 φ (StateT.lift m : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) =
      StateT.lift (mapLogS1 φ m) := by
  ext s₁ s₂
  simp only [mapLogS2_run, StateT.run_lift, bind_pure_comp, mapLogS1_map]

private theorem mapLogS2_liftM_prob {ω₁ ω₂ σ₁ σ₂ α : Type} (φ : List ω₁ → List ω₂)
    (hnil : φ [] = []) (c : ProbComp α) :
    mapLogS2 φ (liftM c : StateT σ₁ (StateT σ₂ (WriterT (List ω₁) ProbComp)) α) = liftM c := by
  change mapLogS2 φ (StateT.lift (liftM c)) = StateT.lift (liftM c)
  rw [mapLogS2_lift, mapLogS1_liftM_prob φ hnil]

private theorem mapLogS2_liftQueryImplStateT2 {ι ω₁ ω₂ σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (φ : List ω₁ → List ω₂) (hnil : φ [] = [])
    (h : QueryImpl spec (StateT σ₁ (StateT σ₂ ProbComp))) (q : spec.Domain) :
    mapLogS2 φ (liftQueryImplStateT2 (n := WriterT (List ω₁) ProbComp) h q) =
      liftQueryImplStateT2 (n := WriterT (List ω₂) ProbComp) h q := by
  ext s₁ s₂; exact mapLogW_liftM φ hnil (((h q).run s₁).run s₂)

private def mapLogScheme {ω₁ ω₂ Key St Msg Coins RCoins C : Type}
    (φ : List ω₁ → List ω₂)
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St Msg Coins RCoins C) :
    SMSchemeRM (WriterT (List ω₂) ProbComp) Key St Msg Coins RCoins C where
  initA := sm.initA
  initB := sm.initB
  send s m rs := mapLogW φ (sm.send s m rs)
  receive s c rc := mapLogW φ (sm.receive s c rc)

private theorem mapLogS1_cliOracleImplRM {ω₁ ω₂ Key St' St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (φ : List ω₁ → List ω₂)
    (happ : ∀ xs ys, φ (xs ++ ys) = φ xs ++ φ ys) (hnil : φ [] = [])
    (proj : St' → St)
    (sm : SMSchemeRM (WriterT (List ω₁) ProbComp) Key St' Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St' Msg C)
    (q : (CryptoGames.SM.spec St Msg Coins C).Domain) :
    mapLogS1 φ (cliOracleImplRM proj sm Δ qep cfg q) =
      cliOracleImplRM proj (mapLogScheme φ sm) Δ qep cfg q := by
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | q₅
  · change mapLogS1 φ (transmitRM sm Δ qep cfg (P, m, r)) =
      transmitRM (mapLogScheme φ sm) Δ qep cfg (P, m, r)
    unfold transmitRM
    simp only [mapLogS1_bind φ happ, mapLogS1_get φ hnil]
    congr 1; funext s
    cases cfg.sendOK s P
    · simp [mapLogS1_pure φ hnil]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases s.win
      · simp only [Bool.false_eq_true, ↓reduceIte, mapLogS1_bind φ happ, mapLogS1_lift,
          mapLogW_liftM φ hnil]
        congr 1; funext ⟨coins, bad⟩
        cases s.epMgmt Δ qep P bad with
        | none => exact mapLogS1_pure φ hnil _
        | some _ =>
          simp [mapLogScheme, mapLogS1_bind φ happ, mapLogS1_lift, mapLogS1_map, mapLogS1_set φ hnil]
      · simp [mapLogS1_pure φ hnil]
  · change mapLogS1 φ (challRM sm Δ qep cfg (P, m₀, m₁, r)) =
      challRM (mapLogScheme φ sm) Δ qep cfg (P, m₀, m₁, r)
    unfold challRM
    simp only [mapLogS1_bind φ happ, mapLogS1_get φ hnil]
    congr 1; funext s
    cases cfg.sendOK s P
    · simp [mapLogS1_pure φ hnil]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases s.win
      · simp only [Bool.false_eq_true, ↓reduceIte, mapLogS1_bind φ happ, mapLogS1_lift,
          mapLogW_liftM φ hnil]
        congr 1; funext ⟨coins, bad⟩
        cases s.epMgmt Δ qep P bad with
        | none => exact mapLogS1_pure φ hnil _
        | some s₁ =>
          dsimp only
          cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
          · simp [mapLogScheme, mapLogS1_bind φ happ, mapLogS1_lift, mapLogS1_map,
              mapLogS1_set φ hnil]
          · simp [mapLogS1_pure φ hnil]
      · simp [mapLogS1_pure φ hnil]
  · change mapLogS1 φ (deliverRM sm cfg (P, c)) = deliverRM (mapLogScheme φ sm) cfg (P, c)
    unfold deliverRM
    simp only [mapLogS1_bind φ happ, mapLogS1_get φ hnil]
    congr 1; funext s
    cases s.win
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases s.inTransit P.other c with
      | none => exact mapLogS1_pure φ hnil _
      | some _ =>
        dsimp only
        simp only [mapLogS1_bind φ happ, mapLogS1_lift, mapLogW_liftM φ hnil]
        congr 1; funext rc
        dsimp only [mapLogScheme]
        congr 1; funext out
        cases out with
        | none =>
          dsimp only
          split_ifs
          · rw [mapLogS1_bind φ happ, mapLogS1_set φ hnil]
            exact congrArg _ (funext fun _ => mapLogS1_pure φ hnil _)
          · exact mapLogS1_pure φ hnil _
        | some x =>
          rcases x with ⟨st', t', i', m'⟩
          dsimp only
          split_ifs <;>
            (rw [mapLogS1_bind φ happ, mapLogS1_set φ hnil]
             exact congrArg _ (funext fun _ => mapLogS1_pure φ hnil _))
    · simp [mapLogS1_pure φ hnil]
  · change mapLogS1 φ (injectRM sm Δ qep cfg (P, c)) =
      injectRM (mapLogScheme φ sm) Δ qep cfg (P, c)
    unfold injectRM
    simp only [mapLogS1_bind φ happ, mapLogS1_get φ hnil]
    congr 1; funext s
    cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c))
    · simp only [Bool.false_eq_true, ↓reduceIte, mapLogS1_bind φ happ, mapLogS1_lift,
        mapLogW_liftM φ hnil]
      congr 1; funext rc
      dsimp only [mapLogScheme]
      congr 1; funext out
      cases out with
      | none => exact mapLogS1_pure φ hnil _
      | some x =>
        rcases x with ⟨st', t', i', m'⟩
        dsimp only
        split_ifs
        · exact mapLogS1_pure φ hnil _
        · rw [mapLogS1_bind φ happ, mapLogS1_set φ hnil]
          exact congrArg _ (funext fun _ => mapLogS1_pure φ hnil _)
        · rw [mapLogS1_bind φ happ, mapLogS1_set φ hnil]
          exact congrArg _ (funext fun _ => mapLogS1_pure φ hnil _)
        · exact mapLogS1_pure φ hnil _
    · simp [mapLogS1_pure φ hnil]
  · exact mapLogS1_liftStateT φ hnil _

private theorem mapLogScheme_cliPqSchemeM_eq (run : CliRun) (ℓ : ℕ)
    {S : SignalPqxdh.Setup} {ℓ' : ℕ} (bi : ModelDriverInstance S ℓ')
    (stA0 stB0 : CliPartyState) :
    mapLogScheme sendTapesOfInputs (cliPqSchemeM (cliRunLogged run) ℓ bi stA0 stB0) =
      mapLogScheme (List.map coinBytes) (smSchemeCoinLogged (cliPqScheme run ℓ bi stA0 stB0)) := by
  unfold mapLogScheme
  dsimp only [cliPqSchemeM, smSchemeCoinLogged, cliPqScheme]
  congr 1
  · funext s m rs
    show (mapLogW sendTapesOfInputs (cliPqSendM (cliRunLogged run) s m.toList rs)).run =
      (mapLogW (List.map coinBytes)
        (MonadWriter.tell [rs] >>= fun _ => pure (cliPqSend run s m.toList rs))).run
    simp [mapLogW, cliPqSendM, cliRunLogged]
    rfl
  · funext s c rc
    show (mapLogW sendTapesOfInputs (cliPqReceiveM (cliRunLogged run) ℓ bi s c rc)).run =
      (mapLogW (List.map coinBytes) (pure (cliPqReceive run ℓ bi s c rc))).run
    dsimp only [cliPqReceiveM, cliPqReceive]
    cases cliPqLenOk c with
    | false => simp [mapLogW]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases s.bin.party with
      | A =>
        dsimp only
        split_ifs
        · simp [mapLogW]
        · simp [mapLogW, cliPqRecvM, cliRunLogged]; rfl
      | B =>
        dsimp only
        cases bhDecodePreKeyMsgE c with
        | none =>
          dsimp only
          split_ifs
          · simp [mapLogW]
          · simp [mapLogW, cliPqRecvM, cliRunLogged]; rfl
          · simp [mapLogW]
        | some _ =>
          dsimp only
          split_ifs <;> simp [mapLogW, cliPqRecvM, cliRunLogged] <;> rfl

private theorem mapLogS2_cliDrvSMM_eq (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (run : CliRun) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (CliDrvM S ℓ))
    (q : (cliGameDrSpec ℓ (BitVec 512)).Domain) :
    mapLogS2 sendTapesOfInputs (cliDrvSMM S ℓ (cliRunLogged run) qep decT encT
        (liftQueryImplStateT2 (n := LogM) ext) q) =
      mapLogS2 (List.map coinBytes) (dirDrvSMCoinLogged S ℓ run qep decT encT
        (liftQueryImplStateT2 (n := CoinLogM) ext) q) := by
  have hrunStd : ∀ ds i bi im gs sq,
      mapLogS2 sendTapesOfInputs (cliRunStdSMM S ℓ (cliRunLogged run) qep decT encT ds i bi im gs sq) =
        mapLogS2 (List.map coinBytes) (dirRunStdSMCoinLogged S ℓ run qep decT encT ds i bi im gs sq) := by
    intro ds i bi im gs sq
    unfold cliRunStdSMM dirRunStdSMCoinLogged
    simp only [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
      mapLogS2_lift, mapLogS1_lift,
      mapLogS2_bind (List.map coinBytes) (fun xs ys => List.map_append),
      ← mapLogS1_run,
      mapLogS1_cliOracleImplRM sendTapesOfInputs sendTapesOfInputs_append sendTapesOfInputs_nil,
      mapLogS1_cliOracleImplRM (List.map coinBytes) (fun xs ys => List.map_append) List.map_nil,
      mapLogScheme_cliPqSchemeM_eq]
    congr 1
  rcases q with ⟨i, sq⟩
  dsimp only [cliDrvSMM, dirDrvSMCoinLogged]
  simp only [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
    mapLogS2_get sendTapesOfInputs sendTapesOfInputs_nil,
    mapLogS2_bind (List.map coinBytes) (fun xs ys => List.map_append),
    mapLogS2_get (List.map coinBytes) List.map_nil]
  congr 1; funext ds
  split_ifs
  · rfl
  · cases ds.bhInsts[i]? with
    | none => rfl
    | some bi =>
      cases ds.instMeta[i]? with
      | none => rfl
      | some im =>
        dsimp only
        split_ifs
        · rfl
        · cases ds.instGs[i]? with
          | none =>
            simp only [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
              mapLogS2_liftQueryImplStateT2 sendTapesOfInputs sendTapesOfInputs_nil,
              mapLogS2_bind (List.map coinBytes) (fun xs ys => List.map_append),
              mapLogS2_liftQueryImplStateT2 (List.map coinBytes) List.map_nil]
            congr 1
          | some gsOpt =>
            cases gsOpt with
            | none =>
              simp only [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
                mapLogS2_liftQueryImplStateT2 sendTapesOfInputs sendTapesOfInputs_nil,
                mapLogS2_bind (List.map coinBytes) (fun xs ys => List.map_append),
                mapLogS2_liftQueryImplStateT2 (List.map coinBytes) List.map_nil]
              congr 1
            | some gs =>
              rcases sq with (((_ | _) | ⟨p, _⟩) | ⟨p, _⟩) | _
              · exact hrunStd ds i bi im gs _
              · exact hrunStd ds i bi im gs _
              · cases p <;> dsimp only [cliStepLocalSMM, dirStepLocalSMCoinLogged] <;> split_ifs <;>
                  first | rfl | exact hrunStd ds i bi im gs _
              · cases p <;> dsimp only [cliStepLocalSMM, dirStepLocalSMCoinLogged] <;> split_ifs <;>
                  first | rfl | exact hrunStd ds i bi im gs _
              · exact hrunStd ds i bi im gs _

private def pureByteS2 {σ₁ σ₂ α : Type} (m : StateT σ₁ (StateT σ₂ ProbComp) α) :
    StateT σ₁ (StateT σ₂ ByteLogM) α :=
  fun s₁ s₂ => liftM ((m.run s₁).run s₂)

private theorem pureByteS2_pure {σ₁ σ₂ α : Type} (a : α) :
    pureByteS2 (pure a : StateT σ₁ (StateT σ₂ ProbComp) α) = pure a := by
  ext s₁ s₂
  show (liftM (pure ((a, s₁), s₂)) : ByteLogM _).run = (pure ((a, s₁), s₂) : ByteLogM _).run
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp

private theorem pureByteS2_map {σ₁ σ₂ α β : Type} (f : α → β)
    (m : StateT σ₁ (StateT σ₂ ProbComp) α) :
    pureByteS2 (f <$> m) = f <$> pureByteS2 m := by
  ext s₁ s₂
  show (liftM (((f <$> m).run s₁).run s₂) : ByteLogM _).run =
    (((f <$> pureByteS2 m).run s₁).run s₂).run
  simp only [StateT.run_map]
  dsimp [pureByteS2, StateT.run, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
    WriterT.liftTell]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem pureByteS2_bind {σ₁ σ₂ α β : Type}
    (m : StateT σ₁ (StateT σ₂ ProbComp) α) (k : α → StateT σ₁ (StateT σ₂ ProbComp) β) :
    pureByteS2 (m >>= k) = pureByteS2 m >>= fun a => pureByteS2 (k a) := by
  ext s₁ s₂
  show (liftM (((m >>= k).run s₁).run s₂) : ByteLogM _).run =
    (((pureByteS2 m >>= fun a => pureByteS2 (k a)).run s₁).run s₂).run
  simp only [StateT.run_bind]
  dsimp [pureByteS2, StateT.run, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
    WriterT.liftTell]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem pureByteS2_get {σ₁ σ₂ : Type} :
    pureByteS2 (get : StateT σ₁ (StateT σ₂ ProbComp) σ₁) = get := by
  ext s₁ s₂
  show (liftM (pure ((s₁, s₁), s₂)) : ByteLogM _).run = (pure ((s₁, s₁), s₂) : ByteLogM _).run
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp

private theorem pureByteS2_set {σ₁ σ₂ : Type} (s₁' : σ₁) :
    pureByteS2 (set s₁' : StateT σ₁ (StateT σ₂ ProbComp) PUnit) = set s₁' := by
  ext s₁ s₂
  show (liftM (pure (((), s₁'), s₂)) : ByteLogM _).run = (pure (((), s₁'), s₂) : ByteLogM _).run
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp

private theorem pureByteS2_lift_get {σ₁ σ₂ : Type} :
    pureByteS2 (StateT.lift get : StateT σ₁ (StateT σ₂ ProbComp) σ₂) = StateT.lift get := by
  ext s₁ s₂
  show (liftM ((StateT.lift get : StateT σ₁ (StateT σ₂ ProbComp) σ₂).run s₁ |>.run s₂) : ByteLogM _).run =
    ((StateT.lift get : StateT σ₁ (StateT σ₂ ByteLogM) σ₂).run s₁ |>.run s₂).run
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp

private theorem pureByteS2_lift_set {σ₁ σ₂ : Type} (s₂' : σ₂) :
    pureByteS2 (StateT.lift (set s₂') : StateT σ₁ (StateT σ₂ ProbComp) PUnit) =
      StateT.lift (set s₂') := by
  ext s₁ s₂
  show (liftM ((StateT.lift (set s₂') : StateT σ₁ (StateT σ₂ ProbComp) PUnit).run s₁ |>.run s₂) : ByteLogM _).run =
    ((StateT.lift (set s₂') : StateT σ₁ (StateT σ₂ ByteLogM) PUnit).run s₁ |>.run s₂).run
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp

private theorem pureByteS2_lift_prob {σ₁ σ₂ α : Type} (c : ProbComp α) :
    pureByteS2 (StateT.lift (liftM c) : StateT σ₁ (StateT σ₂ ProbComp) α) =
      StateT.lift (liftM c) := by
  ext s₁ s₂
  show (liftM ((StateT.lift (liftM c) : StateT σ₁ (StateT σ₂ ProbComp) α).run s₁ |>.run s₂) : ByteLogM _).run =
    ((StateT.lift (liftM c) : StateT σ₁ (StateT σ₂ ByteLogM) α).run s₁ |>.run s₂).run
  dsimp [pureByteS2, StateT.run, StateT.lift, liftM, monadLift, MonadLiftT.monadLift,
    MonadLift.monadLift, WriterT.liftTell]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem pureByteS2_lift2 {σ₁ σ₂ α : Type} (c : ProbComp α) :
    pureByteS2 (StateT.lift (StateT.lift c) : StateT σ₁ (StateT σ₂ ProbComp) α) =
      StateT.lift (StateT.lift (liftM c)) := by
  ext s₁ s₂
  show (liftM ((StateT.lift (StateT.lift c) : StateT σ₁ (StateT σ₂ ProbComp) α).run s₁ |>.run s₂) : ByteLogM _).run =
    ((StateT.lift (StateT.lift (liftM c)) : StateT σ₁ (StateT σ₂ ByteLogM) α).run s₁ |>.run s₂).run
  dsimp [pureByteS2, StateT.run, StateT.lift, liftM, monadLift, MonadLiftT.monadLift,
    MonadLift.monadLift, WriterT.liftTell]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem mapLogS2_cliDrvStartM_eq (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) :
    mapLogS2 sendTapesOfInputs (cliDrvStartM S ℓ P (cliRunLogged run) W mode sid) =
      mapLogS2 (List.map coinBytes)
        (liftQueryImplStateT2 (n := CoinLogM) (cliDrvCtl S ℓ P run W mode) (.startDR sid)) := by
  rw [mapLogS2_liftQueryImplStateT2 (List.map coinBytes) List.map_nil]
  change mapLogS2 sendTapesOfInputs (cliDrvStartM S ℓ P (cliRunLogged run) W mode sid) =
    pureByteS2 (cliDrvStart S ℓ P run W mode sid)
  unfold cliDrvStart cliDrvStartM
  simp only [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
    mapLogS2_get sendTapesOfInputs sendTapesOfInputs_nil,
    pureByteS2_bind, pureByteS2_get]
  congr 1; funext ds
  have hpure : mapLogS2 sendTapesOfInputs (pure none : CliDrvMT S ℓ LogM (Option ℕ)) =
      pureByteS2 (pure none : CliDrvM S ℓ (Option ℕ)) :=
    (mapLogS2_pure sendTapesOfInputs sendTapesOfInputs_nil none).trans (pureByteS2_pure none).symm
  cases bhDrvGuard ds.toModelDriverState sid with
  | none => exact hpure
  | some g =>
    rcases g with ⟨hdr, bnd, u_resp, j_resp⟩
    dsimp only
    simp only [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
      mapLogS2_lift, mapLogS1_get sendTapesOfInputs sendTapesOfInputs_nil,
      pureByteS2_bind, pureByteS2_lift_get]
    congr 1; funext st0
    simp only [mapLogS1_liftM_prob sendTapesOfInputs sendTapesOfInputs_nil,
      ← pureByteS2_lift_prob]
    congr 1; funext r1
    rcases r1 with ⟨resp1, st1⟩
    cases resp1 <;> try exact hpure
    dsimp only
    simp only [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
      mapLogS2_lift, mapLogS1_liftM_prob sendTapesOfInputs sendTapesOfInputs_nil,
      pureByteS2_bind, pureByteS2_lift_prob]
    congr 1; funext r2
    rcases r2 with ⟨resp2, st⟩
    cases resp2 <;> try exact hpure
    dsimp only
    simp only [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
      mapLogS2_lift, mapLogS1_liftM_prob sendTapesOfInputs sendTapesOfInputs_nil,
      pureByteS2_bind, pureByteS2_lift_prob]
    congr 1; funext t_dr
    cases ds.initTapes.find? (fun (s, _, _, _) => s == sid) with
    | none => exact hpure
    | some it =>
      rcases it with ⟨_, u_init, _, t_init⟩
      dsimp only
      cases st.principals.find? (fun (idx, _) => idx == u_init.val) with
      | none => exact hpure
      | some ip =>
        rcases ip with ⟨_, initPrinEntry⟩
        dsimp only
        cases st.principals.find? (fun (idx, _) => idx == u_resp.val) with
        | none => exact hpure
        | some rp =>
          rcases rp with ⟨_, respPrinEntry⟩
          dsimp only
          cases st.spkBundles.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val)) with
          | none => exact hpure
          | some spk =>
            rcases spk with ⟨_, respSpkEntry⟩
            dsimp only
            have htail : ∀ (opkSk? : Option (Option (ℕ × SignalPqxdh.Bytes)))
                (st' : SignalPqxdh.KeyIndState S),
                mapLogS2 sendTapesOfInputs ((do
                  let some opkOpt := opkSk? | return none
                  let some meA := mkMeEStrict u_init.val initPrinEntry.secIKA0 | return none
                  let some meB := mkMeEStrict u_resp.val respPrinEntry.secIKA0 | return none
                  let some keysB := mkKeysEStrict j_resp.val respSpkEntry opkOpt | return none
                  let some bundleE := mkBundleEStrict u_resp.val bnd | return none
                  let dA : PqParty :=
                    { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB),
                      session := none, signed := [], oneTime := [], kyberOneTime := [],
                      kyberLastResort := [] }
                  let some stA0 ←
                    StateT.lift (StateT.lift (cliPqInitM (cliRunLogged run) W dA bundleE
                      (appendInitiateTape t_init t_dr)))
                    | return none
                  let stB0Bin : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                  let bi0 : ModelDriverInstance S ℓ :=
                    { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                      meA := meA, meB := meB, keysB := keysB, stA0 := stA0.bin, stB0 := stB0Bin, gs := none }
                  let stB0 := cliPartyStateB0 W bi0 (cliPqSigsOf st bi0)
                  let scheme := cliPqSchemeM (cliRunLogged run) ℓ bi0 stA0 stB0
                  let gsDir :=
                    (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB ‹_›).map
                      (fun b => scheme.initState () b)
                  let gs := gsDir.map (cliMapGameState CliPartyState.bin)
                  let bi : ModelDriverInstance S ℓ := { bi0 with gs := gs }
                  let im0 : ModelDriverInstanceMeta S :=
                    { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
                  StateT.lift (set st')
                  set { ds with bhInsts := ds.bhInsts ++ [bi], instMeta := ds.instMeta ++ [im0],
                                instGs := ds.instGs ++ [gsDir] }
                  return some ds.bhInsts.length) : CliDrvMT S ℓ LogM (Option ℕ)) = pureByteS2 ((do
                  let some opkOpt := opkSk? | return none
                  let some meA := mkMeEStrict u_init.val initPrinEntry.secIKA0 | return none
                  let some meB := mkMeEStrict u_resp.val respPrinEntry.secIKA0 | return none
                  let some keysB := mkKeysEStrict j_resp.val respSpkEntry opkOpt | return none
                  let some bundleE := mkBundleEStrict u_resp.val bnd | return none
                  let dA : PqParty :=
                    { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB),
                      session := none, signed := [], oneTime := [], kyberOneTime := [],
                      kyberLastResort := [] }
                  let some stA0 ←
                    StateT.lift (StateT.lift (cliPqInitM (cliRunPure run) W dA bundleE
                      (appendInitiateTape t_init t_dr)))
                    | return none
                  let stB0Bin : BinState := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
                  let bi0 : ModelDriverInstance S ℓ :=
                    { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
                      meA := meA, meB := meB, keysB := keysB, stA0 := stA0.bin, stB0 := stB0Bin, gs := none }
                  let stB0 := cliPartyStateB0 W bi0 (cliPqSigsOf st bi0)
                  let scheme := cliPqSchemeM (cliRunPure run) ℓ bi0 stA0 stB0
                  let gsDir :=
                    (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB ‹_›).map
                      (fun b => scheme.initState () b)
                  let gs := gsDir.map (cliMapGameState CliPartyState.bin)
                  let bi : ModelDriverInstance S ℓ := { bi0 with gs := gs }
                  let im0 : ModelDriverInstanceMeta S :=
                    { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
                  StateT.lift (set st')
                  set { ds with bhInsts := ds.bhInsts ++ [bi], instMeta := ds.instMeta ++ [im0],
                                instGs := ds.instGs ++ [gsDir] }
                  return some ds.bhInsts.length) : CliDrvM S ℓ (Option ℕ)) := by
              intro opkSk? st'
              cases opkSk? with
              | none => exact hpure
              | some opkOpt =>
                dsimp only
                cases mkMeEStrict u_init.val initPrinEntry.secIKA0 with
                | none => exact hpure
                | some meA =>
                  dsimp only
                  cases mkMeEStrict u_resp.val respPrinEntry.secIKA0 with
                  | none => exact hpure
                  | some meB =>
                    dsimp only
                    cases mkKeysEStrict j_resp.val respSpkEntry opkOpt with
                    | none => exact hpure
                    | some keysB =>
                      dsimp only
                      cases mkBundleEStrict u_resp.val bnd with
                      | none => exact hpure
                      | some bundleE =>
                        dsimp only
                        have hinit :
                            mapLogW sendTapesOfInputs (cliPqInitM (cliRunLogged run) W
                              { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB),
                                session := none, signed := [], oneTime := [], kyberOneTime := [],
                                kyberLastResort := [] }
                              bundleE (appendInitiateTape t_init t_dr)) =
                            liftM (cliPqInitM (cliRunPure run) W
                              { party := .A, me := meA, peerId := some (bhIdKeyOf bnd.ikB),
                                session := none, signed := [], oneTime := [], kyberOneTime := [],
                                kyberLastResort := [] }
                              bundleE (appendInitiateTape t_init t_dr)) := by
                          show (mapLogW sendTapesOfInputs _).run = (liftM _ : ByteLogM _).run
                          dsimp [mapLogW, cliPqInitM, cliRunLogged, cliRunPure, liftM, monadLift,
                            MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
                          simp
                        rw [mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
                          mapLogS2_lift, mapLogS1_lift, hinit, pureByteS2_bind, pureByteS2_lift2]
                        congr 1; funext stA0?
                        cases stA0? with
                        | none => exact hpure
                        | some stA0 =>
                          dsimp only
                          simp [SMSchemeRM.initState, cliPqSchemeM,
                            mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append,
                            mapLogS2_lift, mapLogS1_set sendTapesOfInputs sendTapesOfInputs_nil,
                            mapLogS2_map, mapLogS2_set sendTapesOfInputs sendTapesOfInputs_nil,
                            pureByteS2_bind, pureByteS2_lift_set, pureByteS2_map, pureByteS2_set]
            cases hdr.opkId? with
            | none => simp only [pure_bind]; exact htail (some none) st
            | some opkId =>
              dsimp only
              cases st.opkEntries.find? (fun (idx, _) => idx == (u_resp.val, j_resp.val, opkId.toNat)) with
              | none => simp only [pure_bind]; exact htail none st
              | some oe =>
                dsimp only
                cases hcon : oe.2.consumed with
                | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]; exact htail none st
                | false => simp only [Bool.not_false, ↓reduceIte, pure_bind]; exact htail (some (some (opkId.toNat, oe.2.opkSk))) _

private theorem mapLogS2_bhLiftCliM_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    (m : BHDrvM S ℓ α) :
    mapLogS2 sendTapesOfInputs (bhLiftCliM (M := LogM) m) =
      mapLogS2 (List.map coinBytes)
        (fun s₁ s₂ => liftM (((bhLiftCli m).run s₁).run s₂)) := by
  ext cds kst
  show (mapLogW sendTapesOfInputs (((bhLiftCliM (M := LogM) m).run cds).run kst)).run =
    (mapLogW (List.map coinBytes) (liftM (((bhLiftCli m).run cds).run kst))).run
  unfold bhLiftCliM bhLiftCli
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
    pure_bind]
  dsimp only [liftStateT, StateT.run]
  simp only [bind_assoc, pure_bind, mapLogW_bind sendTapesOfInputs sendTapesOfInputs_append,
    mapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil,
    mapLogW_pure sendTapesOfInputs sendTapesOfInputs_nil,
    mapLogW_liftM (List.map coinBytes) List.map_nil]
  dsimp [mapLogW, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem mapLogS2_cliHndlDrvImplStdSmM_eq (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (run : CliRun) (W : PEParams) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (CliDrvM S ℓ)) (mode : BHDrvMode S)
    (t : (cliGameSpec S ℓ (BitVec 512)).Domain) :
    mapLogS2 sendTapesOfInputs (cliHndlDrvImplStdSmM S ℓ P (cliRunLogged run) W qep decT encT
        (liftQueryImplStateT2 (n := LogM) ext) mode t) =
      mapLogS2 (List.map coinBytes)
        (dirHndlDrvImplCoinLogged S ℓ P run W qep decT encT ext mode t) := by
  rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
  · unfold cliHndlDrvImplStdSmM dirHndlDrvImplCoinLogged
    change mapLogS2 sendTapesOfInputs
        (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S ℓ LogM)) t_unif) =
      mapLogS2 (List.map coinBytes)
        (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S ℓ CoinLogM)) t_unif)
    rw [QueryImpl.liftTarget_apply, QueryImpl.liftTarget_apply,
      mapLogS2_liftM_prob sendTapesOfInputs sendTapesOfInputs_nil,
      mapLogS2_liftM_prob (List.map coinBytes) List.map_nil]
  · exact mapLogS2_bhLiftCliM_eq (bhHndlDrvKeyInd S ℓ P false t_ki)
  · cases t_ctl with
    | startDR sid => exact mapLogS2_cliDrvStartM_eq S ℓ P run W mode sid
  · exact mapLogS2_cliDrvSMM_eq S ℓ run qep decT encT ext t_sm

private theorem mapLogS2_simulateQ_eq {ι σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (impl₁ : QueryImpl spec (StateT σ₁ (StateT σ₂ LogM)))
    (impl₂ : QueryImpl spec (StateT σ₁ (StateT σ₂ CoinLogM)))
    (himpl : ∀ t, mapLogS2 sendTapesOfInputs (impl₁ t) = mapLogS2 (List.map coinBytes) (impl₂ t))
    {α : Type} (oa : OracleComp spec α) :
    mapLogS2 sendTapesOfInputs (simulateQ impl₁ oa) =
      mapLogS2 (List.map coinBytes) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    exact (mapLogS2_pure sendTapesOfInputs sendTapesOfInputs_nil a).trans
      (mapLogS2_pure (List.map coinBytes) List.map_nil a).symm
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query,
      mapLogS2_bind sendTapesOfInputs sendTapesOfInputs_append, himpl t,
      simulateQ_bind, simulateQ_spec_query,
      mapLogS2_bind (List.map coinBytes) (fun xs ys => List.map_append)]
    exact congrArg (mapLogS2 (List.map coinBytes) (impl₂ t) >>= ·) (funext ih)

private theorem cliPqHndlFullPcsExpFlagged_sendTapes_eq_dirCoinLogged
    {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    Prod.map id sendTapesOfInputs <$> cliPqHndlFullPcsExpFlagged S run X W ℓ qep decT encT A =
      Prod.map id (List.map coinBytes) <$>
        dirPqHndlFullPcsExpCoinLogged S run X W ℓ qep decT encT A := by
  change (mapLogW sendTapesOfInputs (do
      let P := modelPrims X W
      let b ← liftM ($ᵗ Bool : ProbComp Bool)
      let ((b', ds), st) ←
        ((simulateQ (cliHndlDrvImplStdSmM S ℓ P (cliRunLogged run) W qep decT encT
            (liftQueryImplStateT2 (m := ProbComp) (n := LogM)
              (bhNoExtWithSpqr : QueryImpl (cliGameSmSpec ℓ (BitVec 512)) (CliDrvM S ℓ)))
            (fun _ _ _ _ _ => some b)) A.run).run {}).run (SignalPqxdh.KeyIndState.empty S true)
      if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
      else return (b' == b || driverSomeInstanceWon ds.toModelDriverState b))).run =
    (mapLogW (List.map coinBytes) (do
      let P := modelPrims X W
      let b ← liftM ($ᵗ Bool : ProbComp Bool)
      let ((b', ds), st) ←
        (((simulateQ (dirHndlDrvImplCoinLogged S ℓ P run W qep decT encT bhNoExtWithSpqr
            (fun _ _ _ _ _ => some b)) A.run).run {}).run
          (SignalPqxdh.KeyIndState.empty S true))
      if !allTestedSessionsFreshHndl P st then liftM ($ᵗ Bool : ProbComp Bool)
      else return (b' == b || driverSomeInstanceWon ds.toModelDriverState b))).run
  congr 1
  simp only [mapLogW_bind sendTapesOfInputs sendTapesOfInputs_append,
    mapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil,
    mapLogW_bind (List.map coinBytes) (fun xs ys => List.map_append),
    mapLogW_liftM (List.map coinBytes) List.map_nil]
  congr 1; funext b
  rw [← mapLogS1_run, ← mapLogS2_run, ← mapLogS1_run, ← mapLogS2_run,
    mapLogS2_simulateQ_eq _ _
      (mapLogS2_cliHndlDrvImplStdSmM_eq S ℓ (modelPrims X W) run W qep decT encT bhNoExtWithSpqr
        (fun _ _ _ _ _ => some b))]
  refine congrArg₂ (· >>= ·) rfl (funext fun x => ?_)
  rcases x with ⟨⟨b', ds⟩, st⟩
  split_ifs
  · exact (mapLogW_liftM sendTapesOfInputs sendTapesOfInputs_nil _).trans
      (mapLogW_liftM (List.map coinBytes) List.map_nil _).symm
  · exact (mapLogW_pure sendTapesOfInputs sendTapesOfInputs_nil _).trans
      (mapLogW_pure (List.map coinBytes) List.map_nil _).symm

/-! ### Step A2: Retained-directory to projected HNDL send-coin coupling -/

private theorem cliPartyDirInv_bi_gs {S : SignalPqxdh.Setup} {ℓ : ℕ} (W : PEParams)
    (bi : ModelDriverInstance S ℓ)
    (gs1 gs2 : Option (GameState BinState (Plain ℓ) Bytes))
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (P : Party) (s : CliPartyState) :
    CliPartyDirInv W { bi with gs := gs1 } sigs P s ↔
      CliPartyDirInv W { bi with gs := gs2 } sigs P s := by
  cases P <;> rfl

private theorem cliPartyDirInv_update {S : SignalPqxdh.Setup} {ℓ : ℕ} {W : PEParams}
    {bi : ModelDriverInstance S ℓ}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {st : Party → CliPartyState} (hGs : ∀ Q, CliPartyDirInv W bi sigs Q (st Q))
    {P : Party} {s' : CliPartyState} (hs' : CliPartyDirInv W bi sigs P s') :
    ∀ Q, CliPartyDirInv W bi sigs Q (Function.update st P s' Q) := by
  intro Q
  by_cases hQ : Q = P
  · subst hQ; simpa using hs'
  · simp [Function.update_of_ne hQ]; exact hGs Q

private theorem zipWith_getElem?_ret {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β) (i : ℕ),
      (xs.zipWith f ys)[i]? = match xs[i]?, ys[i]? with
        | some x, some y => some (f x y)
        | _, _ => none
  | [], [], _ => by simp
  | [], _ :: _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, i + 1 => zipWith_getElem?_ret f xs ys i

private theorem zipWith_set_ret {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β) (i : ℕ) (x : α) (y : β),
      (xs.set i x).zipWith f (ys.set i y) = (xs.zipWith f ys).set i (f x y)
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, x, y => by simp [zipWith_set_ret f xs ys i x y]

private theorem writerT_run_pure {ω α : Type} (a : α) :
    (pure a : WriterT (List ω) ProbComp α).run = pure (a, []) := rfl

private theorem writerT_run_liftM {ω α : Type} (c : ProbComp α) :
    (liftM c : WriterT (List ω) ProbComp α).run = (fun a => (a, [])) <$> c := rfl

private theorem writerT_run_bind {ω α β : Type}
    (m : WriterT (List ω) ProbComp α) (k : α → WriterT (List ω) ProbComp β) :
    (m >>= k).run = m.run >>= fun x => Prod.map id (x.2 ++ ·) <$> (k x.1).run := by
  rw [WriterT.run_bind]; simp only [map_eq_bind_pure_comp]; rfl

private theorem smSchemeCoinLogged_send_run' {Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) (s : St) (m : Msg) (r : Coins) :
    ((smSchemeCoinLogged sm).send s m r).run = pure (sm.send s m r, [r]) := by
  simp [smSchemeCoinLogged]

private theorem smSchemeCoinLogged_receive_eq_liftM {Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) (s : St) (c : C) (rc : RCoins) :
    (smSchemeCoinLogged sm).receive s c rc = liftM (pure (sm.receive s c rc) : ProbComp _) := by
  show ((smSchemeCoinLogged sm).receive s c rc).run =
    (liftM (pure (sm.receive s c rc) : ProbComp _) : WriterT (List Coins) ProbComp _).run
  dsimp [smSchemeCoinLogged, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
    WriterT.liftTell]
  simp

private theorem deliverRM_coinLogged_run {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C)
    (cfg : ConfigR St Msg C) (q : Party × C) (gs : GameState St Msg C) :
    ((deliverRM (smSchemeCoinLogged sm) cfg q).run gs).run =
      (fun x => (x, ([] : List (BitVec 512)))) <$> (CryptoGames.SM.deliverR sm cfg q).run gs := by
  rcases q with ⟨P, c⟩
  unfold deliverRM CryptoGames.SM.deliverR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases gs.win
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases gs.inTransit P.other c with
    | none => simp [StateT.run_pure]
    | some _ =>
      dsimp only
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
        smSchemeCoinLogged_receive_eq_liftM, writerT_run_bind, writerT_run_liftM,
        map_bind, bind_map_left, map_pure, bind_assoc, pure_bind, List.nil_append]
      refine bind_congr_of_forall_mem_support _ fun rc _ => ?_
      cases sm.receive (gs.st P) c rc with
      | none => split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]
      | some x => rcases x with ⟨st', t', i', m'⟩; dsimp only; split_ifs <;> simp [StateT.run_map, StateT.run_set]
  · simp [StateT.run_pure]

private theorem injectRM_coinLogged_run {Key St Msg C : Type} [DecidableEq C]
    (sm : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : Party × C) (gs : GameState St Msg C) :
    ((injectRM (smSchemeCoinLogged sm) Δ qep cfg q).run gs).run =
      (fun x => (x, ([] : List (BitVec 512)))) <$>
        (CryptoGames.SM.injectR sm Δ qep cfg q).run gs := by
  rcases q with ⟨P, c⟩
  unfold injectRM CryptoGames.SM.injectR
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (gs.win || (gs.inTransit P.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c))
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
      StateT.run_monadLift, monadLift_self, smSchemeCoinLogged_receive_eq_liftM,
      writerT_run_bind, writerT_run_liftM, map_bind, bind_map_left, map_pure,
      bind_assoc, pure_bind, List.nil_append]
    refine bind_congr_of_forall_mem_support _ fun rc _ => ?_
    cases sm.receive (gs.st P) c rc with
    | none => simp [StateT.run_pure]
    | some x => rcases x with ⟨st', t', i', m'⟩; dsimp only; split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]
  · simp [StateT.run_pure]

private theorem cliOracleImplRM_coinLogged_transmit_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (bi : ModelDriverInstance S ℓ)
    (gsProj : Option (GameState BinState (Plain ℓ) Bytes))
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (stA0 stB0 : CliPartyState) (stA0' stB0' : BinState)
    (gs : GameState CliPartyState (Plain ℓ) Bytes)
    (hGs : ∀ P, CliPartyDirInv W bi sigs P (gs.st P))
    (q : Party × Plain ℓ × Option (BitVec 512)) :
    let schemeDir := cliPqScheme run ℓ bi stA0 stB0
    let schemeProj := CryptoVerification.E2E.cliPqScheme run W ℓ { bi with gs := gsProj } sigs stA0' stB0'
    let cfgDir := cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT
    let cfgProj := bhConfigSpkS (Msg := Plain ℓ) decT encT
    Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$>
      (((transmitRM (smSchemeCoinLogged schemeDir) (2 + 1) qep cfgDir q).run gs).run) =
      (((transmitRM (smSchemeCoinLogged schemeProj) (2 + 1) qep cfgProj q).run
          (mapSt CliPartyState.bin gs)).run) ∧
    ∀ z ∈ support (((transmitRM (smSchemeCoinLogged schemeDir) (2 + 1) qep cfgDir q).run gs).run),
      ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P) := by
  rcases q with ⟨P, m, rCoins⟩
  intro schemeDir schemeProj cfgDir cfgProj
  have hsendOK : cfgProj.sendOK (mapSt CliPartyState.bin gs) P = cfgDir.sendOK gs P := rfl
  unfold transmitRM
  dsimp only
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hsendOK]
  by_cases hok : (!(cfgDir.sendOK gs P)) = true
  · simp [hok, StateT.run_pure, hGs]
  · simp only [Bool.not_eq_true] at hok
    rw [hok]
    simp only [Bool.false_eq_true, ↓reduceIte, mapSt_win]
    by_cases hwin : gs.win = true
    · simp [hwin, StateT.run_pure, hGs]
    · simp only [Bool.not_eq_true] at hwin
      simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        writerT_run_bind, writerT_run_liftM, bind_map_left, map_bind,
        bind_assoc, pure_bind, List.nil_append]
      have hm : m.toList.length < 2 ^ 32 := by rw [List.Vector.toList_length]; omega
      refine ⟨bind_congr_of_forall_mem_support _ fun cb _ => ?_, ?_⟩
      · rcases cb with ⟨coins, bad⟩
        dsimp only [Prod.map, id]
        rw [mapSt_epMgmt]
        rcases hep : gs.epMgmt (2 + 1) qep P bad with _ | gs₁
        · simp [StateT.run_pure]
        · dsimp only [Option.map]
          have hst1 : gs₁.st = gs.st := (epMgmt_st_trans hep).1
          obtain ⟨hs1, hs2, _⟩ := cliPqSend_dir_eq_proj hCli (hst1 ▸ hGs P) m.toList hm coins
          have hs_proj :
              (schemeProj.send ((mapSt CliPartyState.bin gs₁).st P) m coins) =
              ((schemeDir.send (gs₁.st P) m coins).1.bin, (schemeDir.send (gs₁.st P) m coins).2) := by
            dsimp only [schemeProj, schemeDir, CryptoVerification.E2E.cliPqScheme, cliPqScheme, mapSt_st]
            exact Prod.ext hs1.symm hs2.symm
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
            writerT_run_bind, smSchemeCoinLogged_send_run', writerT_run_pure,
            pure_bind, map_pure, Prod.map_apply, id_eq, List.append_nil, mapSt_epoch, mapSt_idx]
          rw [hs_proj, ← mapSt_record]
      · intro z hz P'
        rw [mem_support_bind_iff] at hz
        obtain ⟨⟨coins, bad⟩, _, hz⟩ := hz
        dsimp only [Prod.map, id] at hz
        rcases hep : gs.epMgmt (2 + 1) qep P bad with _ | gs₁ <;> rw [hep] at hz
        · simp only [StateT.run_pure, writerT_run_pure, map_pure, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz; exact hGs P'
        · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set,
            writerT_run_bind, smSchemeCoinLogged_send_run', writerT_run_pure,
            pure_bind, map_pure] at hz
          subst hz
          have hst1 : gs₁.st = gs.st := (epMgmt_st_trans hep).1
          obtain ⟨_, _, hinv'⟩ := cliPqSend_dir_eq_proj hCli (hst1 ▸ hGs P) m.toList hm coins
          exact cliPartyDirInv_update (hst1 ▸ hGs) hinv' P'

private theorem cliOracleImplRM_coinLogged_chall_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (bi : ModelDriverInstance S ℓ)
    (gsProj : Option (GameState BinState (Plain ℓ) Bytes))
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (stA0 stB0 : CliPartyState) (stA0' stB0' : BinState)
    (gs : GameState CliPartyState (Plain ℓ) Bytes)
    (hGs : ∀ P, CliPartyDirInv W bi sigs P (gs.st P))
    (q : Party × Plain ℓ × Plain ℓ × Option (BitVec 512)) :
    let schemeDir := cliPqScheme run ℓ bi stA0 stB0
    let schemeProj := CryptoVerification.E2E.cliPqScheme run W ℓ { bi with gs := gsProj } sigs stA0' stB0'
    let cfgDir := cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT
    let cfgProj := bhConfigSpkS (Msg := Plain ℓ) decT encT
    Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$>
      (((challRM (smSchemeCoinLogged schemeDir) (2 + 1) qep cfgDir q).run gs).run) =
      (((challRM (smSchemeCoinLogged schemeProj) (2 + 1) qep cfgProj q).run
          (mapSt CliPartyState.bin gs)).run) ∧
    ∀ z ∈ support (((challRM (smSchemeCoinLogged schemeDir) (2 + 1) qep cfgDir q).run gs).run),
      ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P) := by
  rcases q with ⟨P, m₀, m₁, rCoins⟩
  intro schemeDir schemeProj cfgDir cfgProj
  have hsendOK : cfgProj.sendOK (mapSt CliPartyState.bin gs) P = cfgDir.sendOK gs P := rfl
  have hbase : cfgProj.base = cfgDir.base := rfl
  unfold challRM
  dsimp only
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hsendOK, hbase]
  by_cases hok : (!(cfgDir.sendOK gs P)) = true
  · simp [hok, StateT.run_pure, hGs]
  · simp only [Bool.not_eq_true] at hok
    rw [hok]
    simp only [Bool.false_eq_true, ↓reduceIte, mapSt_win]
    by_cases hwin : gs.win = true
    · simp [hwin, StateT.run_pure, hGs]
    · simp only [Bool.not_eq_true] at hwin
      simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        writerT_run_bind, writerT_run_liftM, bind_map_left, map_bind,
        bind_assoc, pure_bind, List.nil_append]
      refine ⟨bind_congr_of_forall_mem_support _ fun cb _ => ?_, ?_⟩
      · rcases cb with ⟨coins, bad⟩
        dsimp only [Prod.map, id]
        rw [mapSt_epMgmt]
        rcases hep : gs.epMgmt (2 + 1) qep P bad with _ | gs₁
        · simp [StateT.run_pure]
        · dsimp only [Option.map]
          simp only [mapSt_safeCh, mapSt_epoch, mapSt_b, mapSt_idx]
          by_cases hch : (!(gs₁.safeCh (2 + 1) P) || !(cfgDir.base.challAllowedIn (gs₁.epoch P))) = true
          · simp [hch, StateT.run_pure]
          · simp only [Bool.not_eq_true] at hch
            have hst1 : gs₁.st = gs.st := (epMgmt_st_trans hep).1
            by_cases hgb : gs.b = true
            · simp only [hch, hgb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                StateT.run_set, StateT.run_pure, writerT_run_bind,
                smSchemeCoinLogged_send_run', writerT_run_pure, pure_bind, map_pure, Prod.map_apply,
                id_eq, List.append_nil]
              rw [← mapSt_record]
              have hm : ((cfgDir.base.challMsg (gs₁.epoch P)).getD m₁).toList.length < 2 ^ 32 := by
                rw [List.Vector.toList_length]; omega
              obtain ⟨hs1, hs2, _⟩ := cliPqSend_dir_eq_proj hCli (hst1 ▸ hGs P) _ hm coins
              dsimp only [schemeProj, schemeDir, CryptoVerification.E2E.cliPqScheme, cliPqScheme, mapSt_st]
              rw [hs1, hs2]; rfl
            · simp only [Bool.not_eq_true] at hgb
              simp only [hch, hgb, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                StateT.run_set, StateT.run_pure, writerT_run_bind,
                smSchemeCoinLogged_send_run', writerT_run_pure, pure_bind, map_pure, Prod.map_apply,
                id_eq, List.append_nil]
              rw [← mapSt_record]
              have hm : ((cfgDir.base.challMsg (gs₁.epoch P)).getD m₀).toList.length < 2 ^ 32 := by
                rw [List.Vector.toList_length]; omega
              obtain ⟨hs1, hs2, _⟩ := cliPqSend_dir_eq_proj hCli (hst1 ▸ hGs P) _ hm coins
              dsimp only [schemeProj, schemeDir, CryptoVerification.E2E.cliPqScheme, cliPqScheme, mapSt_st]
              rw [hs1, hs2]; rfl
      · intro z hz P'
        rw [mem_support_bind_iff] at hz
        obtain ⟨⟨coins, bad⟩, _, hz⟩ := hz
        dsimp only [Prod.map, id] at hz
        rcases hep : gs.epMgmt (2 + 1) qep P bad with _ | gs₁ <;> rw [hep] at hz
        · simp only [StateT.run_pure, writerT_run_pure, map_pure, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz; exact hGs P'
        · dsimp only at hz
          by_cases hch : (!(gs₁.safeCh (2 + 1) P) || !(cfgDir.base.challAllowedIn (gs₁.epoch P))) = true
          · simp only [hch, ↓reduceIte, StateT.run_pure, writerT_run_pure, map_pure,
              support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hGs P'
          · simp only [Bool.not_eq_true] at hch
            simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_set, StateT.run_pure, writerT_run_bind, smSchemeCoinLogged_send_run',
              writerT_run_pure, pure_bind, map_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz
            set m := (cfgDir.base.challMsg (gs₁.epoch P)).getD (if gs.b then m₁ else m₀)
            have hm : m.toList.length < 2 ^ 32 := by rw [List.Vector.toList_length]; omega
            have hst1 : gs₁.st = gs.st := (epMgmt_st_trans hep).1
            obtain ⟨_, _, hinv'⟩ := cliPqSend_dir_eq_proj hCli (hst1 ▸ hGs P) m.toList hm coins
            exact cliPartyDirInv_update (hst1 ▸ hGs) hinv' P'

private theorem emptyLog_oracle_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {α : Type}
    {W : PEParams} {bi : ModelDriverInstance S ℓ}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {mDir : ProbComp (α × GameState CliPartyState (Plain ℓ) Bytes)}
    {mProj : ProbComp (α × GameState BinState (Plain ℓ) Bytes)}
    (hstep : Prod.map id (mapSt CliPartyState.bin) <$> mDir = mProj ∧
      ∀ z ∈ support mDir, ∀ P, CliPartyDirInv W bi sigs P (z.2.st P)) :
    Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$>
      ((fun x => (x, ([] : List (BitVec 512)))) <$> mDir) =
      ((fun x => (x, ([] : List (BitVec 512)))) <$> mProj) ∧
    ∀ z ∈ support ((fun x => (x, ([] : List (BitVec 512)))) <$> mDir),
      ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P) := by
  refine ⟨by rw [← hstep.1]; simp [Functor.map_map], fun z hz P => ?_⟩
  rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hz
  obtain ⟨u, hu, hz⟩ := hz
  simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hstep.2 u hu P

private theorem cliOracleImplRM_coinLogged_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (bi : ModelDriverInstance S ℓ)
    (gsProj : Option (GameState BinState (Plain ℓ) Bytes))
    (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (stA0 stB0 : CliPartyState) (stA0' stB0' : BinState)
    (gs : GameState CliPartyState (Plain ℓ) Bytes)
    (hGs : ∀ P, CliPartyDirInv W bi sigs P (gs.st P))
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let schemeDir := cliPqScheme run ℓ bi stA0 stB0
    let schemeProj := CryptoVerification.E2E.cliPqScheme run W ℓ { bi with gs := gsProj } sigs stA0' stB0'
    let cfgDir := cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT
    let cfgProj := bhConfigSpkS (Msg := Plain ℓ) decT encT
    Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$>
      (((cliOracleImplRM CliPartyState.bin (smSchemeCoinLogged schemeDir) (2 + 1) qep cfgDir q).run gs).run) =
      (((oracleImplRM (smSchemeCoinLogged schemeProj) (2 + 1) qep cfgProj q).run
          (mapSt CliPartyState.bin gs)).run) ∧
    ∀ z ∈ support
        (((cliOracleImplRM CliPartyState.bin (smSchemeCoinLogged schemeDir) (2 + 1) qep cfgDir q).run gs).run),
      ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P) := by
  intro schemeDir schemeProj cfgDir cfgProj
  have hPure := cliOracleImplR_step hCli hℓ qep decT encT bi gsProj sigs stA0 stB0 stA0' stB0' gs hGs q
  rcases q with (((q₁ | q₂) | q₃) | q₄) | q₅
  · exact cliOracleImplRM_coinLogged_transmit_step hCli hℓ qep decT encT bi gsProj sigs stA0 stB0 stA0' stB0' gs hGs q₁
  · exact cliOracleImplRM_coinLogged_chall_step hCli hℓ qep decT encT bi gsProj sigs stA0 stB0 stA0' stB0' gs hGs q₂
  · change Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$>
        (((deliverRM (smSchemeCoinLogged schemeDir) cfgDir q₃).run gs).run) =
        (((deliverRM (smSchemeCoinLogged schemeProj) cfgProj q₃).run
            (mapSt CliPartyState.bin gs)).run) ∧
      ∀ z ∈ support (((deliverRM (smSchemeCoinLogged schemeDir) cfgDir q₃).run gs).run),
        ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P)
    rw [deliverRM_coinLogged_run, deliverRM_coinLogged_run]
    exact emptyLog_oracle_step hPure
  · change Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$>
        (((injectRM (smSchemeCoinLogged schemeDir) (2 + 1) qep cfgDir q₄).run gs).run) =
        (((injectRM (smSchemeCoinLogged schemeProj) (2 + 1) qep cfgProj q₄).run
            (mapSt CliPartyState.bin gs)).run) ∧
      ∀ z ∈ support (((injectRM (smSchemeCoinLogged schemeDir) (2 + 1) qep cfgDir q₄).run gs).run),
        ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P)
    rw [injectRM_coinLogged_run, injectRM_coinLogged_run]
    exact emptyLog_oracle_step hPure
  · dsimp [cliOracleImplRM, oracleImplRM, liftStateT, StateT.run]
    exact emptyLog_oracle_step hPure

private theorem bhAlignTransForBob_mapSt' {St₁ St₂ Msg : Type} (φ : St₁ → St₂)
    (bobAcc : Bool) (regId : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes)
    (gs : GameState St₁ Msg Bytes) :
    bhAlignTransForBob bobAcc regId hdr c (mapSt φ gs) =
      mapSt φ (bhAlignTransForBob bobAcc regId hdr c gs) := by
  unfold bhAlignTransForBob
  split_ifs
  · rfl
  · cases bhPartneredInnerBytes true regId hdr c <;> rfl

private theorem bhAlignTransForBob_st' {St Msg : Type}
    (bobAcc : Bool) (regId : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes)
    (gs : GameState St Msg Bytes) :
    (bhAlignTransForBob bobAcc regId hdr c gs).st = gs.st := by
  unfold bhAlignTransForBob
  split_ifs
  · rfl
  · cases bhPartneredInnerBytes true regId hdr c <;> rfl

private theorem dirRunStdSMCoinLogged_step_proj {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (cds : CliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (hInv : CliRetainedStateInv W cds kst)
    (i : ℕ) (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : GameState CliPartyState (Plain ℓ) Bytes)
    (hbi : cds.bhInsts[i]? = some bi) (higs : cds.instGs[i]? = some (some gs))
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let biProj : ModelDriverInstance S ℓ := { bi with gs := some (mapSt CliPartyState.bin gs) }
    Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
      ((((dirRunStdSMCoinLogged S ℓ run qep decT encT cds i bi im gs q).run cds).run kst).run) =
      ((((cliRunStdSMCoinLogged S ℓ run W qep decT encT (projCliDrv cds) i biProj im
          (mapSt CliPartyState.bin gs) q).run (projCliDrv cds)).run kst).run) ∧
    ∀ z ∈ support
        ((((dirRunStdSMCoinLogged S ℓ run qep decT encT cds i bi im gs q).run cds).run kst).run),
      CliRetainedStateInv W z.1.1.2 z.1.2 := by
  intro biProj
  obtain ⟨_, hsig, hdir_all⟩ := hInv.2 i bi hbi
  have hGs : ∀ P, CliPartyDirInv W bi (cliPqSigsOf kst bi) P (gs.st P) := hdir_all gs higs
  have hsigs_biProj : cliPqSigsOf kst biProj = cliPqSigsOf kst bi := rfl
  have hstep : ∀ (q₀ : (cliGameSmSpec ℓ (BitVec 512)).Domain)
      (gsIn : GameState CliPartyState (Plain ℓ) Bytes)
      (gsProjIn : GameState BinState (Plain ℓ) Bytes)
      (fDir : ((cliGameSmSpec ℓ (BitVec 512)).Range q₀ × GameState CliPartyState (Plain ℓ) Bytes) ×
          List (BitVec 512) → GameState CliPartyState (Plain ℓ) Bytes)
      (fProj : ((cliGameSmSpec ℓ (BitVec 512)).Range q₀ × GameState BinState (Plain ℓ) Bytes) ×
          List (BitVec 512) → GameState BinState (Plain ℓ) Bytes),
      gsProjIn = mapSt CliPartyState.bin gsIn →
      gsIn.st = gs.st →
      (∀ r gsOut w,
        mapSt CliPartyState.bin (fDir ((r, gsOut), w)) = fProj ((r, mapSt CliPartyState.bin gsOut), w) ∧
        (fDir ((r, gsOut), w)).st = gsOut.st) →
      (Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
        ((((cliOracleImplRM CliPartyState.bin
            (smSchemeCoinLogged (cliPqScheme run ℓ bi (gs.st .A) (gs.st .B)))
            (2 + 1) qep (cliConfigSpkS decT encT) q₀).run gsIn).run) >>= fun x =>
          pure (((x.1.1,
            { cds with
              bhInsts := cds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin (fDir x)) },
              instMeta := cds.instMeta.set i (bhMetaAfterSM cds.toModelDriverState bi im q₀ x.1.1),
              instGs := cds.instGs.set i (some (fDir x)) }), kst), x.2)) =
       ((((oracleImplRM
            (smSchemeCoinLogged (CryptoVerification.E2E.cliPqScheme run W ℓ biProj (cliPqSigsOf kst bi) biProj.stA0 biProj.stB0))
            (2 + 1) qep (bhConfigSpkS decT encT) q₀).run gsProjIn).run) >>= fun x =>
          pure (((x.1.1,
            { projCliDrv cds with
              bhInsts := (projCliDrv cds).bhInsts.set i { biProj with gs := some (fProj x) },
              instMeta := (projCliDrv cds).instMeta.set i (bhMetaAfterSM (projCliDrv cds) biProj im q₀ x.1.1) }),
            kst), x.2))) ∧
      ∀ z ∈ support
        ((((cliOracleImplRM CliPartyState.bin
            (smSchemeCoinLogged (cliPqScheme run ℓ bi (gs.st .A) (gs.st .B)))
            (2 + 1) qep (cliConfigSpkS decT encT) q₀).run gsIn).run) >>= fun x =>
          pure (((x.1.1,
            { cds with
              bhInsts := cds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin (fDir x)) },
              instMeta := cds.instMeta.set i (bhMetaAfterSM cds.toModelDriverState bi im q₀ x.1.1),
              instGs := cds.instGs.set i (some (fDir x)) }), kst), x.2)),
        CliRetainedStateInv W z.1.1.2 z.1.2 := by
    intro q₀ gsIn gsProjIn fDir fProj hgsIn_map hgsIn_st hpost
    have hGsIn : ∀ P, CliPartyDirInv W bi (cliPqSigsOf kst bi) P (gsIn.st P) := fun P => by
      rw [hgsIn_st]; exact hGs P
    obtain ⟨horacle_eq, horacle_inv⟩ :=
      cliOracleImplRM_coinLogged_step hCli hℓ qep decT encT bi (some (mapSt CliPartyState.bin gs))
        (cliPqSigsOf kst bi) (gs.st .A) (gs.st .B) bi.stA0 bi.stB0 gsIn hGsIn q₀
    subst hgsIn_map
    have hscheme_eq : CryptoVerification.E2E.cliPqScheme run W ℓ biProj (cliPqSigsOf kst bi) biProj.stA0 biProj.stB0 =
        CryptoVerification.E2E.cliPqScheme run W ℓ biProj (cliPqSigsOf kst bi) bi.stA0 bi.stB0 := rfl
    rw [hscheme_eq, ← horacle_eq, map_bind, bind_map_left]
    refine ⟨bind_congr_of_forall_mem_support _ fun ⟨⟨r, gsOut⟩, w⟩ _ => ?_, ?_⟩
    · obtain ⟨hgs'_map, _⟩ := hpost r gsOut w
      have him : bhMetaAfterSM (projCliDrv cds) biProj im q₀ r =
          bhMetaAfterSM cds.toModelDriverState bi im q₀ r := rfl
      simp only [map_pure, Prod.map_apply, id_eq, him]
      congr 4
      unfold projCliDrv projInsts cliMapGameState
      dsimp only [Option.map]
      rw [zipWith_set_ret]
      dsimp only [Option.map]
      rw [hgs'_map]
    · intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨⟨⟨r, gsOut⟩, w⟩, hro, hz⟩ := hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨_, hgs'_st⟩ := hpost r gsOut w
      have hGsOut := horacle_inv ((r, gsOut), w) hro
      have hlt_bi : i < cds.bhInsts.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hcon)] at hbi
        cases hbi
      have hlt_gs : i < cds.instGs.length := hInv.1 ▸ hlt_bi
      refine ⟨by simp [hInv.1], fun j bj hj => ?_⟩
      by_cases hji : i = j
      · subst hji
        rw [List.getElem?_set_self hlt_bi] at hj
        simp only [Option.some.injEq] at hj
        subst hj
        rw [List.getElem?_set_self hlt_gs]
        refine ⟨⟨_, rfl, rfl⟩, hsig, fun gs'' hgs'' P => ?_⟩
        simp only [Option.some.injEq] at hgs''
        subst hgs''
        change CliPartyDirInv W
          { bi with gs := some (cliMapGameState CliPartyState.bin (fDir ((r, gsOut), w))) }
          (cliPqSigsOf kst bi) P _
        rw [cliPartyDirInv_bi_gs W bi
          (some (cliMapGameState CliPartyState.bin (fDir ((r, gsOut), w)))) bi.gs, hgs'_st]
        exact hGsOut P
      · rw [List.getElem?_set_ne hji] at hj
        rw [List.getElem?_set_ne hji]
        exact hInv.2 j bj hj
  unfold dirRunStdSMCoinLogged cliRunStdSMCoinLogged
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
    StateT.run_pure, writerT_run_bind, writerT_run_pure, pure_bind, bind_assoc,
    map_pure, Prod.map_apply, id_eq, List.append_nil, hsigs_biProj]
  rcases q with (((_ | _) | ⟨p, c⟩) | _) | _
  · exact hstep _ gs (mapSt CliPartyState.bin gs) (fun x => x.1.2) (fun x => x.1.2)
      rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩)
  · exact hstep _ gs (mapSt CliPartyState.bin gs) (fun x => x.1.2) (fun x => x.1.2)
      rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩)
  · cases p
    · exact hstep _ gs (mapSt CliPartyState.bin gs) (fun x => x.1.2) (fun x => x.1.2)
        rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩)
    · refine hstep (.inl (.inl (.inr (.B, c)))) _ _ _ _
        (bhAlignTransForBob_mapSt' CliPartyState.bin im.bobAccepted bi.meA.regId bi.hdr c gs)
        (bhAlignTransForBob_st' im.bobAccepted bi.meA.regId bi.hdr c gs) ?_
      intro r gsOut _
      rcases r with _ | (_ | _)
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · dsimp only
        rw [bhAlignTransForBob_mapSt' CliPartyState.bin im.bobAccepted bi.meA.regId bi.hdr c gs,
          mapSt_inTransit]
        cases (bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs).inTransit .A c <;>
          exact ⟨rfl, rfl⟩
  · exact hstep _ gs (mapSt CliPartyState.bin gs) (fun x => x.1.2) (fun x => x.1.2)
      rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩)
  · exact hstep _ gs (mapSt CliPartyState.bin gs) (fun x => x.1.2) (fun x => x.1.2)
      rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩)

private theorem dirStepLocalSMCoinLogged_step_proj {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (cds : CliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (hInv : CliRetainedStateInv W cds kst)
    (i : ℕ) (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (gs : GameState CliPartyState (Plain ℓ) Bytes)
    (hbi : cds.bhInsts[i]? = some bi) (higs : cds.instGs[i]? = some (some gs))
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let biProj : ModelDriverInstance S ℓ := { bi with gs := some (mapSt CliPartyState.bin gs) }
    Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
      ((((dirStepLocalSMCoinLogged S ℓ run qep decT encT cds i bi im gs q).run cds).run kst).run) =
      ((((cliStepLocalSMCoinLogged S ℓ run W qep decT encT (projCliDrv cds) i biProj im
          (mapSt CliPartyState.bin gs) q).run (projCliDrv cds)).run kst).run) ∧
    ∀ z ∈ support
        ((((dirStepLocalSMCoinLogged S ℓ run qep decT encT cds i bi im gs q).run cds).run kst).run),
      CliRetainedStateInv W z.1.1.2 z.1.2 := by
  rcases q with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _
  · exact dirRunStdSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs _
  · exact dirRunStdSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs _
  · cases p with
    | A =>
      dsimp only [dirStepLocalSMCoinLogged, cliStepLocalSMCoinLogged]
      cases (bhDecodePreKeyMsgE c).isSome with
      | true =>
        simp only [↓reduceIte, StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply,
          id_eq, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact dirRunStdSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs _
    | B =>
      dsimp only [dirStepLocalSMCoinLogged, cliStepLocalSMCoinLogged]
      cases (bhPartneredInnerBytes im.bobAccepted bi.meA.regId bi.hdr c).isNone with
      | true =>
        simp only [↓reduceIte, StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply,
          id_eq, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact dirRunStdSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs _
  · cases p with
    | A =>
      dsimp only [dirStepLocalSMCoinLogged, cliStepLocalSMCoinLogged]
      cases (bhDecodePreKeyMsgE c).isSome with
      | true =>
        simp only [↓reduceIte, StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply,
          id_eq, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact dirRunStdSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs _
    | B =>
      dsimp only [dirStepLocalSMCoinLogged, cliStepLocalSMCoinLogged]
      have hit_eq :
          bhPartneredInTransitA true bi.meA.regId bi.hdr c (mapSt CliPartyState.bin gs) =
            bhPartneredInTransitA true bi.meA.regId bi.hdr c gs := rfl
      rw [hit_eq]
      cases (!im.bobAccepted) with
      | true =>
        simp only [↓reduceIte, StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply,
          id_eq, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ((bhPartneredInnerBytes true bi.meA.regId bi.hdr c).isNone ||
            bhPartneredInTransitA true bi.meA.regId bi.hdr c gs) with
        | true =>
          simp only [↓reduceIte, StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply,
            id_eq, support_pure, Set.mem_singleton_iff]
          exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact dirRunStdSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs _
  · exact dirRunStdSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs _

private theorem dirDrvSMCoinLogged_step_proj {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (cds : CliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (hInv : CliRetainedStateInv W cds kst)
    (tq : (cliGameDrSpec ℓ (BitVec 512)).Domain) :
    Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
      ((((dirDrvSMCoinLogged S ℓ run qep decT encT
          (liftQueryImplStateT2 (n := CoinLogM)
            (bhNoExtWithSpqr : QueryImpl _ (CliDrvM S ℓ))) tq).run cds).run kst).run) =
      ((((cliDrvSMCoinLogged S ℓ run W qep decT encT
          (liftQueryImplStateT2 (n := CoinLogM)
            (bhNoExtWithSpqr : QueryImpl _ (BHDrvM S ℓ))) tq).run (projCliDrv cds)).run kst).run) ∧
    ∀ z ∈ support
        ((((dirDrvSMCoinLogged S ℓ run qep decT encT
            (liftQueryImplStateT2 (n := CoinLogM)
              (bhNoExtWithSpqr : QueryImpl _ (CliDrvM S ℓ))) tq).run cds).run kst).run),
      CliRetainedStateInv W z.1.1.2 z.1.2 := by
  rcases tq with ⟨i, q⟩
  have hclean := bhDrvInstClean_projCliDrv hInv.1 i
  have himeta : (projCliDrv cds).instMeta = cds.instMeta := rfl
  unfold dirDrvSMCoinLogged cliDrvSMCoinLogged
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean, himeta]
  split_ifs
  · simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq,
      support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
  · rcases hbi : cds.bhInsts[i]? with _ | bi
    · have hproj_none : (projCliDrv cds).bhInsts[i]? = none := by
        unfold projCliDrv projInsts; dsimp only; rw [zipWith_getElem?_ret, hbi]
      rw [hproj_none]
      simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq,
        support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
    · obtain ⟨⟨gsOpt, higs, _⟩, _⟩ := hInv.2 i bi hbi
      have hproj_some : (projCliDrv cds).bhInsts[i]? =
          some { bi with gs := gsOpt.map (mapSt CliPartyState.bin) } := by
        unfold projCliDrv projInsts; dsimp only; rw [zipWith_getElem?_ret, hbi, higs]
      rw [hproj_some, higs]
      rcases cds.instMeta[i]? with _ | im
      · simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq,
          support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
      · dsimp only
        have hik_eq : bhInstIkACorrupted (projCliDrv cds)
            { bi with gs := gsOpt.map (mapSt CliPartyState.bin) } =
            bhInstIkACorrupted cds.toModelDriverState bi := rfl
        rw [hik_eq]
        split_ifs
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
            writerT_run_pure, pure_bind, map_pure, Prod.map_apply, id_eq]
          refine ⟨rfl, fun z hz => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact cliRetainedStateInv_of_spkLookup hInv rfl rfl (fun _ _ h => h)
        · cases gsOpt with
          | none =>
            dsimp only [Option.map]
            simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, writerT_run_bind,
              writerT_run_pure, pure_bind]
            have hext₁ : WriterT.run (((liftQueryImplStateT2 (n := CoinLogM)
                (bhNoExtWithSpqr : QueryImpl _ (CliDrvM S ℓ)) q).run cds).run kst) =
                pure (((bhSmDefaultWithSpqr q, cds), kst), []) := rfl
            have hext₂ : WriterT.run (((liftQueryImplStateT2 (n := CoinLogM)
                (bhNoExtWithSpqr : QueryImpl _ (BHDrvM S ℓ)) q).run (projCliDrv cds)).run kst) =
                pure (((bhSmDefaultWithSpqr q, projCliDrv cds), kst), []) := rfl
            rw [hext₁, hext₂]
            simp only [pure_bind, map_pure, Prod.map_apply, id_eq, List.nil_append]
            have hm_eq : bhMetaAfterSM (projCliDrv cds) { bi with gs := none } im q
                (bhSmDefaultWithSpqr q) =
                bhMetaAfterSM cds.toModelDriverState bi im q (bhSmDefaultWithSpqr q) := rfl
            rw [hm_eq]
            refine ⟨rfl, fun z hz => ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact cliRetainedStateInv_of_spkLookup hInv rfl rfl (fun _ _ h => h)
          | some gs =>
            dsimp only [Option.map]
            exact dirStepLocalSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs q

private theorem bhHndlDrvKeyInd_step_proj {S : SignalPqxdh.Setup} {ℓ : ℕ} {W : PEParams}
    (P : SignalPqxdh.Primitives) (q : (SignalPqxdh.keyIndSpec S).Domain)
    (cds : CliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (hInv : CliRetainedStateInv W cds kst) :
    Prod.map (Prod.map id projCliDrv) id <$>
      (((bhLiftCli (bhHndlDrvKeyInd S ℓ P false q)).run cds).run kst) =
      (((bhHndlDrvKeyInd S ℓ P false q).run (projCliDrv cds)).run kst) ∧
    ∀ z ∈ support (((bhLiftCli (bhHndlDrvKeyInd S ℓ P false q)).run cds).run kst),
      CliRetainedStateInv W z.1.2 z.2 := by
  cases q with
  | revealDhSecrets =>
    have h1 : ((bhLiftCli (bhHndlDrvKeyInd S ℓ P false .revealDhSecrets)).run cds).run kst =
        pure ((SignalPqxdh.KeyIndResponse.dhSecretsResp
          (kst.principals.map fun x => x.2.secIKA0)
          (kst.spkBundles.map fun x => x.2.spkSk)
          (kst.opkEntries.map fun x => x.2.opkSk)
          (kst.sessions.map fun s => s.ekASk), cds), kst) := by
      simp [bhHndlDrvKeyInd, bhLiftCli, SignalPqxdh.pqxdhKeyIndImpl,
        StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_lift]
    have h2 : ((bhHndlDrvKeyInd S ℓ P false .revealDhSecrets).run (projCliDrv cds)).run kst =
        pure ((SignalPqxdh.KeyIndResponse.dhSecretsResp
          (kst.principals.map fun x => x.2.secIKA0)
          (kst.spkBundles.map fun x => x.2.spkSk)
          (kst.opkEntries.map fun x => x.2.opkSk)
          (kst.sessions.map fun s => s.ekASk), projCliDrv cds), kst) := by
      simp [bhHndlDrvKeyInd, SignalPqxdh.pqxdhKeyIndImpl,
        StateT.run_get, StateT.run_lift]
    rw [h1, h2]
    simp only [map_pure, Prod.map_apply, id_eq, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _
  | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
  | testSession _ | revealSessionKey _ | revealSpkSk _ _ | registerKey _ | roQuery _ =>
    exact bhDrvKeyInd_step_proj P _ cds kst hInv

private theorem liftQueryImplStateT2_coinLogged_step_proj {ι : Type} {spec : OracleSpec ι}
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {W : PEParams}
    {hDir : QueryImpl spec (CliDrvM S ℓ)} {hProj : QueryImpl spec (BHDrvM S ℓ)}
    {cds : CliDriverState S ℓ} {kst : SignalPqxdh.KeyIndState S} {q : spec.Domain}
    (hstep : Prod.map (Prod.map id projCliDrv) id <$> (((hDir q).run cds).run kst) =
        ((hProj q).run (projCliDrv cds)).run kst ∧
      ∀ z ∈ support (((hDir q).run cds).run kst), CliRetainedStateInv W z.1.2 z.2) :
    Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
      ((((liftQueryImplStateT2 (n := CoinLogM) hDir q).run cds).run kst).run) =
      ((((liftQueryImplStateT2 (n := CoinLogM) hProj q).run (projCliDrv cds)).run kst).run) ∧
    ∀ z ∈ support ((((liftQueryImplStateT2 (n := CoinLogM) hDir q).run cds).run kst).run),
      CliRetainedStateInv W z.1.1.2 z.1.2 := by
  change Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
      (liftM (((hDir q).run cds).run kst) : CoinLogM _).run =
      (liftM (((hProj q).run (projCliDrv cds)).run kst) : CoinLogM _).run ∧
    ∀ z ∈ support (liftM (((hDir q).run cds).run kst) : CoinLogM _).run,
      CliRetainedStateInv W z.1.1.2 z.1.2
  rw [writerT_run_liftM, writerT_run_liftM]
  refine ⟨by rw [← hstep.1]; simp [Functor.map_map], fun z hz => ?_⟩
  rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hz
  obtain ⟨u, hu, hz⟩ := hz
  simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact hstep.2 u hu

private theorem dirHndlDrvImplCoinLogged_step_proj {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {run : CliRun} {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6)
    (P : SignalPqxdh.Primitives) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mode : BHDrvMode S)
    (cds : CliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S)
    (hInv : CliRetainedStateInv W cds kst)
    (t : (cliGameSpec S ℓ (BitVec 512)).Domain) :
    Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
      ((((dirHndlDrvImplCoinLogged S ℓ P run W qep decT encT bhNoExtWithSpqr mode t).run cds).run kst).run) =
      ((((cliHndlDrvImplCoinLogged S ℓ P run W qep decT encT bhNoExtWithSpqr mode t).run
          (projCliDrv cds)).run kst).run) ∧
    ∀ z ∈ support
        ((((dirHndlDrvImplCoinLogged S ℓ P run W qep decT encT bhNoExtWithSpqr mode t).run cds).run kst).run),
      CliRetainedStateInv W z.1.1.2 z.1.2 := by
  rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
  · change Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
        ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S ℓ CoinLogM) t_unif).run cds).run kst).run =
        ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (BHDrvMCoinLogged S ℓ) t_unif).run
          (projCliDrv cds)).run kst).run ∧
      ∀ z ∈ support
        ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S ℓ CoinLogM) t_unif).run cds).run kst).run,
        CliRetainedStateInv W z.1.1.2 z.1.2
    simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.lift, StateT.run, StateT.bind, StateT.pure,
      WriterT.run, WriterT.mk, WriterT.liftTell]
    simp only [map_eq_bind_pure_comp]
    refine ⟨rfl, fun z hz => ?_⟩
    change z ∈ support
      ((PFunctor.FreeM.liftObj (OracleSpec.query t_unif) >>=
          pure ∘ fun a => (a, ([] : List (BitVec 512)))) >>=
        fun x => pure (((x.1, cds), kst), x.2)) at hz
    simp only [bind_assoc, Function.comp_apply, pure_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hInv
  · exact liftQueryImplStateT2_coinLogged_step_proj
      (hDir := fun q => bhLiftCli (bhHndlDrvKeyInd S ℓ P false q))
      (hProj := bhHndlDrvKeyInd S ℓ P false)
      (bhHndlDrvKeyInd_step_proj P t_ki cds kst hInv)
  · cases t_ctl with
    | startDR sid =>
      exact liftQueryImplStateT2_coinLogged_step_proj
        (hDir := cliDrvCtl S ℓ P run W mode)
        (hProj := CryptoVerification.E2E.cliDrvCtl S ℓ P run W mode)
        (cliDrvStart_step_proj hCli P mode sid cds kst hInv)
  · exact dirDrvSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv t_sm

private theorem simulateQ_twoState_coinLogged_proj {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    {α σ₁ σ₂ τ : Type}
    (impl₁ : QueryImpl ospec (StateT σ₁ (StateT τ CoinLogM)))
    (impl₂ : QueryImpl ospec (StateT σ₂ (StateT τ CoinLogM)))
    (inv : σ₁ → τ → Prop) (proj : σ₁ → σ₂)
    (hstep : ∀ t s kst, inv s kst →
      Prod.map (Prod.map (Prod.map id proj) id) id <$> ((((impl₁ t).run s).run kst).run) =
        ((((impl₂ t).run (proj s)).run kst).run) ∧
      ∀ z ∈ support ((((impl₁ t).run s).run kst).run), inv z.1.1.2 z.1.2)
    (oa : OracleComp ospec α) :
    ∀ (s : σ₁) (kst : τ), inv s kst →
      Prod.map (Prod.map (Prod.map id proj) id) id <$>
        ((((simulateQ impl₁ oa).run s).run kst).run) =
        ((((simulateQ impl₂ oa).run (proj s)).run kst).run) ∧
      ∀ z ∈ support ((((simulateQ impl₁ oa).run s).run kst).run), inv z.1.1.2 z.1.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s kst hs
    simp only [simulateQ_pure, StateT.run_pure, writerT_run_pure, map_pure, support_pure,
      Set.mem_singleton_iff]
    exact ⟨rfl, fun z hz => by subst hz; exact hs⟩
  | query_bind t k ih =>
    intro s kst hs
    obtain ⟨hproj_t, hinv_t⟩ := hstep t s kst hs
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, writerT_run_bind, map_bind]
    refine ⟨?_, ?_⟩
    · rw [← hproj_t, bind_map_left]
      exact bind_congr_of_forall_mem_support _ fun z hz => by
        have h_ih := (ih z.1.1.1 z.1.1.2 z.1.2 (hinv_t z hz)).1
        dsimp only [Prod.map, id] at h_ih ⊢
        rw [← h_ih, Functor.map_map, Functor.map_map]
        rfl
    · intro w hw
      rw [mem_support_bind_iff] at hw
      obtain ⟨z, hz, hw⟩ := hw
      rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hw
      obtain ⟨u, hu, hw⟩ := hw
      simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact (ih z.1.1.1 z.1.1.2 z.1.2 (hinv_t z hz)).2 u hu

private theorem dirPqHndlFullPcsExpCoinLogged_eq_projCoinLogged
    {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) :
    dirPqHndlFullPcsExpCoinLogged S run X W ℓ qep decT encT A =
      cliPqHndlFullPcsExpProjCoinLogged S run X W ℓ qep decT encT A := by
  unfold dirPqHndlFullPcsExpCoinLogged cliPqHndlFullPcsExpProjCoinLogged
  simp only [writerT_run_bind, writerT_run_liftM, bind_map_left, List.nil_append]
  refine bind_congr_of_forall_mem_support ($ᵗ Bool) fun b _ => ?_
  congr 1
  let mode : BHDrvMode S := fun _ _ _ _ _ => some b
  let kst₀ := SignalPqxdh.KeyIndState.empty S true
  obtain ⟨hsim_eq, hsim_inv⟩ := simulateQ_twoState_coinLogged_proj
    (dirHndlDrvImplCoinLogged S ℓ (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode)
    (cliHndlDrvImplCoinLogged S ℓ (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode)
    (CliRetainedStateInv W) projCliDrv
    (fun t cds kst hInv =>
      dirHndlDrvImplCoinLogged_step_proj hCli hℓ (modelPrims X W) qep decT encT mode cds kst hInv t)
    A.run {} kst₀ (cliRetainedStateInv_init W kst₀)
  change (((((simulateQ (dirHndlDrvImplCoinLogged S ℓ (modelPrims X W) run W qep decT encT
          bhNoExtWithSpqr mode) A.run).run {}).run kst₀).run) >>= _) =
    (((((simulateQ (cliHndlDrvImplCoinLogged S ℓ (modelPrims X W) run W qep decT encT
          bhNoExtWithSpqr mode) A.run).run (projCliDrv {})).run kst₀).run) >>= _)
  rw [← hsim_eq, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  have hInv_z := hsim_inv z hz
  dsimp only [Prod.map, id]
  split_ifs
  · rfl
  · simp only [writerT_run_pure, map_pure, Prod.map_apply, id_eq]
    rw [driverSomeInstanceWon_projCliDrv hInv_z b]

/-- Hop A for the full-PCS HNDL CLI game: projecting `cliPqHndlFullPcsExpFlagged`'s input log with
`sendTapesOfInputs` equals mapping `cliPqHndlFullPcsExpProjCoinLogged`'s send-coin log with
`coinBytes`. -/
theorem cliPqHndlFullPcsExpFlagged_sendTapes_eq_projCoinLogged
    {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) :
    Prod.map id sendTapesOfInputs <$> cliPqHndlFullPcsExpFlagged S run X W ℓ qep decT encT A =
      Prod.map id (List.map coinBytes) <$>
        cliPqHndlFullPcsExpProjCoinLogged S run X W ℓ qep decT encT A := by
  rw [cliPqHndlFullPcsExpFlagged_sendTapes_eq_dirCoinLogged,
    dirPqHndlFullPcsExpCoinLogged_eq_projCoinLogged S run X W ℓ qep decT encT A hCli hℓ]

/-- Hop A for the HNDL CLI game: projecting `cliPqHndlExpFlagged`'s input log with
`sendTapesOfInputs` equals mapping `cliPqHndlExpProjCoinLogged`'s send-coin log with `coinBytes`. -/
theorem cliPqHndlExpFlagged_sendTapes_eq_projCoinLogged
    {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) :
    Prod.map id sendTapesOfInputs <$> cliPqHndlExpFlagged S run X W ℓ qep decT encT A =
      Prod.map id (List.map coinBytes) <$> cliPqHndlExpProjCoinLogged S run X W ℓ qep decT encT A := by
  rw [cliPqHndlExpFlagged_eq_fullPcs_guardPostCorrCli]
  exact cliPqHndlFullPcsExpFlagged_sendTapes_eq_projCoinLogged S run X W ℓ qep decT encT
    (guardPostCorrCli A) hCli hℓ

end Computational.Proofs.Hndl.CompCli.HndlOomHopA
