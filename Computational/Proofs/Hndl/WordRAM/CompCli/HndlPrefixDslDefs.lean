/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# HNDL 2-Stage Prefix Reduction DSL Definitions & Static Bounds (`HndlPrefixDslDefs`)

Constructs `haltedPurePrefixRed2Hndl`, the HNDL counterpart of `haltedPurePrefixRed2Guarded`:
1. **HNDL Finish (`finishPrefixHndlClampedC`, `finishPrefixHndlHaltedClampedC`):** mirrors
   `FreshnessSim.finishPrefixClampedC` with post-quantum HNDL freshness (`useRo = false`, checking
   `s.fresh && s.pqspkHonest && !s.revealed` and `keyIndPartnerE` over `respSessions`, dropping the
   classical `principals` and `spkBundles` scans).
2. **Pure `.revealDhSecrets` & `SM.corr` Guards (`isRevealDhSecretsPureE`, `isSmCorrPureE`,
   `extractDhSecretsPureE`):** zero-op, zero-query pure `atomicPureOps` expressions detecting
   `.revealDhSecrets` (extracting `(ikDhSks, spkSks, opkSks, ekSks)` from the simulated
   `KeyIndState` with unchanged state `s' = s` and `exprExtra = 0`) and refusing `SM.corr`
   (returning `.inr (none, (none, none))` with unchanged state `s' = s` and zero `SessG` queries).
3. **`haltedPurePrefixRed2Hndl` & Static Bounds:** keeps `σ`, `π`, `init`, `chDone`, `resume`
   definitionally identical (`rfl`) to `haltedPurePrefixRed2Guarded`, and establishes `Red2Ops`,
   `RedQueriesIn2 e2eActiveTag`, `size`/`compNodes ≤ 108_000_000`, `totalCost`, per-kind cost, and
   `.roQuery` `compCostAtL`/`exactX` bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (Comp Env Expr Iface Ops TwoStageCostedReduction Ty UniformSamplerTag
  atomicE2EOps atomicPureOps atomicSig bits dhSecretsT keyIndQenc keyIndRT keyIndRenc prefixCtxT
  smQenc)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (BHE2EDrvState Bytes bhE2ECostBudget bhE2ECostBudgetByKindN
  bhKindCounts e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (PB e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.Hndl.CompCli.Defs (allTestedSessionsFreshHndl bhHndlShallowFinishPrefix)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (drvPaused drvSt e2eDrvStateEnc e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolXorE cost_boolXorE cost_drvWonE
  cost_keyIndPartnerE cost_orE drvWonCost drvWonE eval_boolXorE eval_drvWonE eval_keyIndPartnerE
  initStillFreshStepCost keyIndPartnerE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvEnc drvTy liftVal_e2eDrvStateEnc_eq)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp lift1Comp_cost lift1Comp_eval
  lift1Comp_queries lift1Comp_size)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eAny eLet e2eInitiatorEntryToVal
  e2eInitiatorEntryTy e2eKeyIndStateToVal e2eKeyIndStateTy e2eRespEntryToVal e2eRespEntryTy
  eval_orE ieFresh iePqHon ieRev ieTested orE reRev reSendHon stResp stSess stepAIface v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftVal)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL exprCostAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPurePrefixRed2Sat
  withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
  (guarded_XS1_XS2_roQuery_le guarded_roQuery_compCostAtL_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
  (bhE2ECostBudgetByKindN_ge_counts bhE2ECostBudget_ge_qTot guardPurePrefixRed2
  haltedPurePrefixRed2Guarded haltedPurePrefixRed2Guarded_opSize_le_cap
  haltedPurePrefixRed2Guarded_perKind_cost_le haltedPurePrefixRed2Guarded_queriesIn_active
  haltedPurePrefixRed2Guarded_size_and_nodes_le haltedPurePrefixRed2Guarded_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compOpSizeCap)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)

@[local simp] private theorem env_get_zero {S : _root_.ReductionDsl.Sig} {t : Ty S}
    {Γ : List (Ty S)} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

@[local simp] private theorem env_get_succ {S : _root_.ReductionDsl.Sig} {t u : Ty S}
    {Γ : List (Ty S)} (x : t.denote) (ρ : Env Γ) (v : _root_.ReductionDsl.Var Γ u) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

/-! ## §1. HNDL Freshness & Finish Subprogram (`finishPrefixHndlClampedC`) -/

section HndlFinish

variable {ℓ : ℕ} {S : Setup} {Pt : Type}
  {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "E2EExpr" => Expr (e2eOps ℓ P C K decT encT)

private theorem list_all_eq_not_any_not_local {α : Type} (l : List α) (p : α → Bool) :
    l.all p = !(l.any (fun x => !(p x))) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, List.any_cons, ih]

private theorem foldr_ieTested_filter_local {Γ : List (Ty (e2eSig ℓ))}
    (ρ0 : Env (e2eKeyIndStateTy ℓ S :: Γ))
    (xs : List (SignalPqxdh.KeyIndInitiatorEntry S)) :
    (xs.map (e2eInitiatorEntryToVal (ℓ := ℓ))).foldr
      (fun x (acc : (Ty.list (e2eInitiatorEntryTy ℓ S)).denote) =>
        if (ieTested (O := e2eOps ℓ P C K decT encT) Expr.v0).eval
            (Env.cons (t := e2eInitiatorEntryTy ℓ S) x
              (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0)) = true then
          (Expr.v0 (O := e2eOps ℓ P C K decT encT)).eval
              (Env.cons (t := e2eInitiatorEntryTy ℓ S) x
                (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0)) ::
            (Expr.v1 (O := e2eOps ℓ P C K decT encT)).eval
              (Env.cons (t := e2eInitiatorEntryTy ℓ S) x
                (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0))
        else (Expr.v1 (O := e2eOps ℓ P C K decT encT)).eval
            (Env.cons (t := e2eInitiatorEntryTy ℓ S) x
              (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0)))
      ([] : (Ty.list (e2eInitiatorEntryTy ℓ S)).denote) =
    (xs.filter (·.tested)).map (e2eInitiatorEntryToVal (ℓ := ℓ)) := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    let acc0 : (Ty.list (e2eInitiatorEntryTy ℓ S)).denote :=
      (rest.filter (·.tested)).map (e2eInitiatorEntryToVal (ℓ := ℓ))
    have ht : (ieTested (O := e2eOps ℓ P C K decT encT) Expr.v0).eval
        (Env.cons (t := e2eInitiatorEntryTy ℓ S) (e2eInitiatorEntryToVal (ℓ := ℓ) s)
          (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc0 ρ0)) = s.tested := rfl
    have hv0 : (Expr.v0 (O := e2eOps ℓ P C K decT encT)).eval
        (Env.cons (t := e2eInitiatorEntryTy ℓ S) (e2eInitiatorEntryToVal (ℓ := ℓ) s)
          (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc0 ρ0)) =
        e2eInitiatorEntryToVal (ℓ := ℓ) s := rfl
    have hv1 : (Expr.v1 (O := e2eOps ℓ P C K decT encT)).eval
        (Env.cons (t := e2eInitiatorEntryTy ℓ S) (e2eInitiatorEntryToVal (ℓ := ℓ) s)
          (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc0 ρ0)) = acc0 := rfl
    simp only [List.map_cons, List.foldr_cons]
    change (if (ieTested (O := e2eOps ℓ P C K decT encT) Expr.v0).eval _ = true then _ else _) = _
    rw [ih]
    change (if (ieTested (O := e2eOps ℓ P C K decT encT) Expr.v0).eval
        (Env.cons (t := e2eInitiatorEntryTy ℓ S) (e2eInitiatorEntryToVal (ℓ := ℓ) s)
          (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc0 ρ0)) = true then _ else _) = _
    rw [ht, hv0, hv1]
    simp only [acc0, List.filter_cons]
    cases s.tested <;> rfl

private theorem filter_tested_any_not_eq_local {α : Type} (t : α → Bool) (Q : α → Bool) :
    ∀ xs : List α,
      (xs.filter t).any (fun s => !(Q s)) = xs.any (fun s => !(!(t s) || Q s))
  | [] => rfl
  | s :: rest => by
    simp only [List.filter_cons, List.any_cons]
    cases t s <;> simp [filter_tested_any_not_eq_local t Q rest]

/-- Post-quantum HNDL (`useRo = false`) initiator freshness expression:
`s.fresh && s.pqspkHonest && !s.revealed && respSessions.all (fun r => !partner s r || (r.senderHonest && !r.revealed))`. -/
@[expose] def isKeyIndInitStillFreshHndlE (nResp : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) : E2EExpr Γ .bool :=
  eLet (.pair respE sE) fun p =>
    .and
      (.and
        (.and (ieFresh (.snd (v p))) (iePqHon (.snd (v p))))
        (.not (ieRev (.snd (v p)))))
      (.not (eAny nResp (.fst (v p)) fun r =>
        .not (orE
          (.not (keyIndPartnerE (.snd (v p)) (v r)))
          (.and (reSendHon (v r)) (.not (reRev (v r)))))))

theorem eval_isKeyIndInitStillFreshHndlE (nResp : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) (ρ : Env Γ)
    {principals : List (ℕ × SignalPqxdh.PrincipalEntry)}
    {spkBundles : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    {respSessions : List (SignalPqxdh.KeyIndRespEntry S)}
    {s : SignalPqxdh.KeyIndInitiatorEntry S}
    (hr : respE.eval ρ = respSessions.map e2eRespEntryToVal)
    (hs : sE.eval ρ = e2eInitiatorEntryToVal s)
    (hResp : respSessions.length ≤ nResp) :
    (isKeyIndInitStillFreshHndlE nResp respE sE).eval ρ =
      SignalPqxdh.isKeyIndInitStillFresh P false principals spkBundles respSessions s := by
  have hResp' : (respSessions.map (e2eRespEntryToVal (ℓ := ℓ))).length ≤ nResp := by simp [hResp]
  set ρ0 : Env ((Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S) :: Γ) :=
    .cons (respSessions.map e2eRespEntryToVal, e2eInitiatorEntryToVal s) ρ with hρ0
  have hr0 : (ρ0.get .zero).1 = respSessions.map e2eRespEntryToVal := rfl
  have hs0 : (Expr.snd (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval ρ0 =
      e2eInitiatorEntryToVal s := rfl
  have hFr0 : (ieFresh (O := e2eOps ℓ P C K decT encT) (.snd (.var .zero))).eval ρ0 = s.fresh := rfl
  have hPq0 : (iePqHon (O := e2eOps ℓ P C K decT encT) (.snd (.var .zero))).eval ρ0 = s.pqspkHonest := rfl
  have hRev0 : (ieRev (O := e2eOps ℓ P C K decT encT) (.snd (.var .zero))).eval ρ0 = s.revealed := rfl
  simp only [isKeyIndInitStillFreshHndlE, SignalPqxdh.isKeyIndInitStillFresh,
    SignalPqxdh.keyIndInitCorruptionClause, list_all_eq_not_any_not_local,
    Bool.false_eq_true, ↓reduceIte, eLet, v, Ext.wk, Expr.eval,
    hr, hs, ← hρ0, hFr0, hPq0, hRev0]
  dsimp only [eAny, Expr.eval]
  simp only [hr0, List.take_of_length_le hResp', List.any_map]
  congr 2
  apply List.any_congr rfl
  intro r
  dsimp only [Function.comp_apply]
  set ρr : Env (e2eRespEntryTy ℓ S :: (Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S) :: Γ) :=
    .cons (e2eRespEntryToVal r) ρ0
  have hs1 : (Expr.snd (O := e2eOps ℓ P C K decT encT) (.var (.succ .zero))).eval ρr =
      e2eInitiatorEntryToVal s := rfl
  have hr1 : (Expr.var (O := e2eOps ℓ P C K decT encT) .zero).eval ρr = e2eRespEntryToVal r := rfl
  have hsh : (reSendHon (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval ρr = r.senderHonest := rfl
  have hrr : (reRev (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval ρr = r.revealed := rfl
  simp only [Expr.eval, eval_orE, eval_keyIndPartnerE hP _ _ ρr hs1 hr1, hsh, hrr]

theorem cost_isKeyIndInitStillFreshHndlE (nResp : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) :
    (isKeyIndInitStillFreshHndlE nResp respE sE).cost ≤
      respE.cost + sE.cost + nResp * 6950 + 80 := by
  let Δ0 := (Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S) :: Γ
  let Δr := e2eRespEntryTy ℓ S :: Δ0
  have hkp := cost_keyIndPartnerE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Δr) (.snd (.var (.succ .zero))) (.var .zero)
  simp only [Expr.cost, Nat.reduceAdd] at hkp
  unfold isKeyIndInitStillFreshHndlE
  simp only [ieFresh, iePqHon, ieRev, reSendHon, reRev, eLet, eAny, v, Ext.wk,
    Expr.cost, cost_orE, Nat.reduceAdd]
  have hstep :
      ((keyIndPartnerE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
          (decT := decT) (encT := encT) (Γ := Δr) (.snd (.var (.succ .zero))) (.var .zero)).cost +
        1 + 21 + 4 + 1 + 1) ≤ 6950 := by
    omega
  have hmul := Nat.mul_le_mul_left nResp hstep
  omega

/-- Clamped HNDL freshness expression over `stE : e2eKeyIndStateTy`. -/
@[expose] def testedInitSessionsFreshHndlE (nInst nSend nRecv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) : E2EExpr Γ .bool :=
  eLet stE fun st =>
    let testedListE : E2EExpr (e2eKeyIndStateTy ℓ S :: Γ) (.list (e2eInitiatorEntryTy ℓ S)) :=
      .foldrB nSend (stSess (v st)) .nil (.ite (ieTested .v0) (.cons .v0 .v1) .v1)
    .not (eAny nInst testedListE fun s =>
      .not (isKeyIndInitStillFreshHndlE nRecv (stResp (v st)) (v s)))

theorem eval_testedInitSessionsFreshHndlE (nInst nSend nRecv : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ)
    {st : SignalPqxdh.KeyIndState S}
    (hst : stE.eval ρ = e2eKeyIndStateToVal st)
    (hTested : (st.sessions.filter (·.tested)).length ≤ nInst)
    (hInit : st.sessions.length ≤ nSend) (hResp : st.respSessions.length ≤ nRecv)
    (hRespUntested : ∀ r ∈ st.respSessions, r.tested = false) :
    (testedInitSessionsFreshHndlE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      nInst nSend nRecv stE).eval ρ =
      allTestedSessionsFreshHndl P st := by
  have hInit' : (st.sessions.map (e2eInitiatorEntryToVal (ℓ := ℓ))).length ≤ nSend := by
    simp [hInit]
  have hTested' : ((st.sessions.filter (·.tested)).map (e2eInitiatorEntryToVal (ℓ := ℓ))).length ≤
      nInst := by
    simp [hTested]
  set ρ0 : Env (e2eKeyIndStateTy ℓ S :: Γ) := .cons (e2eKeyIndStateToVal st) ρ with hρ0
  have hSess0 : (stSess (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval ρ0 =
      st.sessions.map e2eInitiatorEntryToVal := rfl
  simp only [testedInitSessionsFreshHndlE, allTestedSessionsFreshHndl, list_all_eq_not_any_not_local,
    eLet, v, Ext.wk, Expr.eval, hst, ← hρ0]
  dsimp only [eAny, Expr.eval]
  rw [hSess0, List.take_of_length_le hInit', foldr_ieTested_filter_local,
    List.take_of_length_le hTested', List.any_map]
  have hanyInit :
      (st.sessions.filter (·.tested)).any ((fun x =>
        !((isKeyIndInitStillFreshHndlE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
            nRecv (stResp (.var (.succ .zero))) (.var .zero)).eval (.cons x ρ0))) ∘
        e2eInitiatorEntryToVal) =
      (st.sessions.filter (·.tested)).any (fun s =>
        !(SignalPqxdh.isKeyIndInitStillFresh P false st.principals st.spkBundles
            st.respSessions s)) := by
    apply List.any_congr rfl
    intro s
    dsimp only [Function.comp_apply]
    set ρs : Env (e2eInitiatorEntryTy ℓ S :: e2eKeyIndStateTy ℓ S :: Γ) :=
      .cons (e2eInitiatorEntryToVal s) ρ0
    have hr1 : (stResp (O := e2eOps ℓ P C K decT encT) (.var (.succ .zero))).eval ρs =
        st.respSessions.map e2eRespEntryToVal := rfl
    have hs1 : (Expr.var (O := e2eOps ℓ P C K decT encT) .zero).eval ρs =
        e2eInitiatorEntryToVal s := rfl
    simp only [eval_isKeyIndInitStillFreshHndlE nRecv hP _ _ ρs
      (principals := st.principals) (spkBundles := st.spkBundles) hr1 hs1 hResp]
  have hanyResp' :
      st.respSessions.any (fun r =>
        !(!r.tested ||
          SignalPqxdh.isKeyIndRespStillFresh P false st.principals st.spkBundles
            st.sessions r)) = false := by
    rw [List.any_eq_false]
    intro r hr
    simp [hRespUntested r hr]
  rw [hanyInit,
    filter_tested_any_not_eq_local (fun x : SignalPqxdh.KeyIndInitiatorEntry S => x.tested),
    hanyResp']
  simp

theorem cost_testedInitSessionsFreshHndlE (nInst nSend nId nSpk nRecv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) :
    (testedInitSessionsFreshHndlE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      nInst nSend nRecv stE).cost ≤
      stE.cost + 24 * nSend + nInst * initStillFreshStepCost nId nSpk nRecv + 32 := by
  let Δ0 := e2eKeyIndStateTy ℓ S :: Γ
  let Δs := e2eInitiatorEntryTy ℓ S :: Δ0
  have hs := cost_isKeyIndInitStillFreshHndlE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Δs) nRecv (stResp (.var (.succ .zero))) (.var .zero)
  simp only [stResp, Expr.cost, Nat.reduceAdd] at hs
  unfold testedInitSessionsFreshHndlE
  simp only [stSess, stResp, ieTested, eLet, eAny, v, Ext.wk, Expr.v0, Expr.v1,
    Expr.cost, Nat.reduceAdd]
  have hm : max 3 1 = 3 := rfl
  rw [hm]
  have hsB :
      (isKeyIndInitStillFreshHndlE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := Δs) nRecv
        (.fst (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))) (.var .zero)).cost +
      1 + 1 ≤ initStillFreshStepCost nId nSpk nRecv := by
    simp only [initStillFreshStepCost]; omega
  have hsM := Nat.mul_le_mul_left nInst hsB
  omega

/-- Clamped end-of-game HNDL freshness check and bit decision `bhHndlShallowFinishPrefix`. -/
@[expose] def finishPrefixHndlClampedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ .bool :=
  let nSend := min nAdv S.N_send_tot
  let nRecv := min nAdv S.N_recv_tot
  let nInst := min qStart nSend
  .bind (.ret (.pair σE (.pair b'E flipE)))
    (.ite (.not (drvPaused (.fst .v0)))
      (.ret (.bool false))
      (.ite (.not (testedInitSessionsFreshHndlE nInst nSend nRecv (drvSt (.fst .v0))))
        (.bind (.sample (I := stepAIface ℓ I₀) UniformSamplerTag.bool .unit)
          (.ret (boolXorE .v0 (.snd (.snd .v1)))))
        (.ret (boolXorE
          (.ite (drvWonE nInst (.fst .v0) (.bool true))
            (.bool true)
            (.ite (drvWonE nInst (.fst .v0) (.bool false))
              (.bool false)
              (.fst (.snd .v0))))
          (.snd (.snd .v0))))))

@[simp] theorem queries_finishPrefixHndlClampedC {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) (qStart nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool)
    (w : (stepAIface ℓ I₀).Tag → ℕ) :
    (finishPrefixHndlClampedC I₀ qStart nAdv σE b'E flipE).queries w (fun _ => 0) = 0 := by
  simp [finishPrefixHndlClampedC, Comp.queries]

theorem eval_finishPrefixHndlClampedC {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) (qStart nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ}
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ min qStart (min nAdv S.N_send_tot))
    (hTested : (σ.st.sessions.filter (·.tested)).length ≤ min qStart (min nAdv S.N_send_tot))
    (hInit : σ.st.sessions.length ≤ min nAdv S.N_send_tot)
    (hResp : σ.st.respSessions.length ≤ min nAdv S.N_recv_tot)
    (hRespUntested : ∀ r ∈ σ.st.respSessions, r.tested = false) :
    (finishPrefixHndlClampedC I₀ qStart nAdv σE b'E flipE).eval ρ =
      (stepAIface ℓ I₀).liftP (bhHndlShallowFinishPrefix P σ (b'E.eval ρ) (flipE.eval ρ)) := by
  set nSend := min nAdv S.N_send_tot
  set nRecv := min nAdv S.N_recv_tot
  set nInst := min qStart nSend
  set ρ0 : Env ((e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ) :=
    .cons (e2eDrvStateEnc σ, (b'E.eval ρ, flipE.eval ρ)) ρ with hρ0
  have hσ0 : (Expr.fst (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval ρ0 =
      e2eDrvStateEnc σ := rfl
  have hst0 : (drvSt (O := e2eOps ℓ P C K decT encT) (.fst (.var .zero))).eval ρ0 =
      e2eKeyIndStateToVal σ.st := rfl
  have hPau0 : (drvPaused (O := e2eOps ℓ P C K decT encT) (.fst (.var .zero))).eval ρ0 =
      σ.paused := rfl
  have hb0 : (Expr.fst (O := e2eOps ℓ P C K decT encT) (.snd (.var .zero))).eval ρ0 =
      b'E.eval ρ := rfl
  have hf0 : (Expr.snd (O := e2eOps ℓ P C K decT encT) (.snd (.var .zero))).eval ρ0 =
      flipE.eval ρ := rfl
  have hFresh := eval_testedInitSessionsFreshHndlE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst nSend nRecv hP (drvSt (.fst .v0)) ρ0 hst0 hTested
    hInit hResp hRespUntested
  have hWonT := eval_drvWonE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst (.fst .v0) (.bool true) ρ0 hσ0 hInsts
  have hWonF := eval_drvWonE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst (.fst .v0) (.bool false) ρ0 hσ0 hInsts
  dsimp only [finishPrefixHndlClampedC, bhHndlShallowFinishPrefix, Comp.eval, Expr.eval, Expr.v0,
    Expr.v1]
  rw [hσ]
  change (pure (e2eDrvStateEnc σ, (b'E.eval ρ, flipE.eval ρ)) >>= _) = _
  rw [pure_bind]
  change (if !σ.paused = true then _ else _) = _
  cases hPau : σ.paused
  · simp [stepAIface, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.liftP_pure]
  · simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if (!(testedInitSessionsFreshHndlE nInst nSend nRecv (drvSt (.fst .v0))).eval ρ0) = true then
        _ else _) = _
    rw [hFresh]
    cases hFr : allTestedSessionsFreshHndl P σ.st
    · simp only [Bool.not_false, ↓reduceIte]
      rw [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.liftP_bind]
      congr 1; funext coin
      simp only [eval_boolXorE, Expr.eval, env_get_zero, env_get_succ,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.liftP_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eval_boolXorE,
        Expr.eval, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.liftP_pure]
      dsimp only [Expr.v0] at hWonT hWonF
      rw [← hρ0, hWonT, hWonF]
      rfl

theorem cost_finishPrefixHndlClampedC {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) (qStart nAdv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ))
    (b'E flipE : E2EExpr Γ .bool) :
    (finishPrefixHndlClampedC I₀ qStart nAdv σE b'E flipE).cost ≤
      σE.cost + b'E.cost + flipE.cost +
        Computational.Proofs.E2E.Dsl.FreshnessSim.finishPrefixClampedCost S qStart nAdv := by
  set nId := min nAdv S.N_id
  set nSpk := min nAdv S.N_spk_tot
  set nSend := min nAdv S.N_send_tot
  set nRecv := min nAdv S.N_recv_tot
  set nInst := min qStart nSend
  let Δ0 := (e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ
  have hf := cost_testedInitSessionsFreshHndlE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst nSend nId nSpk nRecv (Γ := Δ0) (drvSt (.fst .v0))
  have hwT := cost_drvWonE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst (Γ := Δ0) (.fst .v0) (.bool true)
  have hwF := cost_drvWonE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst (Γ := Δ0) (.fst .v0) (.bool false)
  simp only [drvSt, Expr.v0, Expr.cost, Nat.reduceAdd] at hf hwT hwF
  dsimp only [nId, nSpk, nSend, nRecv, nInst] at hf hwT hwF
  unfold finishPrefixHndlClampedC
    Computational.Proofs.E2E.Dsl.FreshnessSim.finishPrefixClampedCost
  dsimp only
  simp only [drvPaused, drvSt, cost_boolXorE, Expr.v0, Expr.v1, Comp.cost, Expr.cost,
    Nat.reduceAdd]
  omega

/-- Atomic-signature HNDL clamped finish subprogram matching `finishPrefixHaltedClampedC`. -/
@[expose] def finishPrefixHndlHaltedClampedC (b : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bOutE flipE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool) :
    Comp (atomicE2EOps ℓ P C K decT encT) (ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ .bool :=
  lift1Comp (a := .prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)) (b := .bool)
    (.pair σE (.pair bOutE flipE))
    (finishPrefixHndlClampedC (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
      qStart b.q_total (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))

theorem finishPrefixHndlHaltedClampedC_cost (b : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bOutE flipE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool) :
    (finishPrefixHndlHaltedClampedC b qStart σE bOutE flipE).cost ≤
      σE.cost + bOutE.cost + flipE.cost +
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedCost S b qStart := by
  have hb := cost_finishPrefixHndlClampedC (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
    qStart b.q_total (Γ := [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)])
    (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
  simp only [finishPrefixHndlHaltedClampedC,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedCost,
    lift1Comp_cost, Expr.cost, Expr.v0] at hb ⊢
  omega

theorem finishPrefixHndlHaltedClampedC_queries (b : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bOutE flipE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool)
    (w : (ReductionDsl.e2eSessionTargetIface ℓ Pt).Tag → ℕ) :
    (finishPrefixHndlHaltedClampedC b qStart σE bOutE flipE).queries w (fun _ => 0) = 0 := by
  rw [finishPrefixHndlHaltedClampedC, lift1Comp_queries]
  exact queries_finishPrefixHndlClampedC
    (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qStart b.q_total _ _ _ _

theorem finishPrefixHndlHaltedClampedC_eval (b : QueryBudget) (qStart : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bOutE flipE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool)
    (ρ : Env Γ) (σ : BHE2EDrvState S ℓ)
    (hσ : σE.eval ρ = drvEnc σ)
    (hInsts : σ.insts.length ≤ min qStart (min b.q_total S.N_send_tot))
    (hTested : (σ.st.sessions.filter (·.tested)).length ≤ min qStart (min b.q_total S.N_send_tot))
    (hRespUntested : ∀ r ∈ σ.st.respSessions, r.tested = false)
    (hst : Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stListBounded S b.q_total σ.st) :
    (finishPrefixHndlHaltedClampedC b qStart σE bOutE flipE).eval ρ =
      (ReductionDsl.e2eSessionTargetIface ℓ Pt).liftP
        (bhHndlShallowFinishPrefix P σ (bOutE.eval ρ) (flipE.eval ρ)) := by
  have harg : (Expr.pair σE (.pair bOutE flipE)).eval ρ =
      liftVal (Pt := Pt) (t := .prod (e2eDrvStateTy S ℓ) (.prod .bool .bool))
        (e2eDrvStateEnc σ, (bOutE.eval ρ, flipE.eval ρ)) := by
    dsimp only [Expr.eval]; rw [hσ, ← liftVal_e2eDrvStateEnc_eq]; rfl
  rw [finishPrefixHndlHaltedClampedC, lift1Comp_eval _ _ ρ _ harg,
    eval_finishPrefixHndlClampedC _ qStart b.q_total _ _ _ _ hP rfl hInsts hTested
      (Nat.le_min.mpr ⟨hst.sessions_fuel_le, hst.setup.sessions_le⟩)
      (Nat.le_min.mpr ⟨hst.respSessions_fuel_le, hst.setup.respSessions_le⟩)
      hRespUntested]
  exact id_map _

end HndlFinish

/-! ## §2. Pure `.revealDhSecrets` & `SM.corr` Guards and Pure DH Secret Extractor -/

section PureGuardsAndExtract

/-- Pure `atomicPureOps` predicate detecting `.inl (.inl .revealDhSecrets)` on
`[σ, (e2eTargetGameCodec S ℓ Pt).Q]` (zero ops, zero loops, `exprExtra = 0`). -/
@[expose] def isRevealDhSecretsPureE (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} :
    Expr (atomicPureOps ℓ Pt) [σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool :=
  .caseSum (.var (.succ .zero))
    (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool false)
      (.caseSum (.var .zero) (.bool true) (.bool false))))))))))))
      (.bool false))
    (.bool false)

/-- Pure `atomicPureOps` predicate detecting `.inr ⟨i, .inr p⟩` (`SM.corr`) on
`[σ, (e2eTargetGameCodec S ℓ Pt).Q]` (zero ops, zero loops, `exprExtra = 0`). -/
@[expose] def isSmCorrPureE (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} :
    Expr (atomicPureOps ℓ Pt) [σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool :=
  .caseSum (.var (.succ .zero))
    (.bool false)
    (.caseSum (.snd (.var .zero)) (.bool false)
    (.caseSum (.var .zero) (.bool false)
    (.caseSum (.var .zero) (.bool false)
    (.caseSum (.var .zero) (.bool false) (.bool true)))))

theorem isRevealDhSecretsPureE_eval {Pt : Type}
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (t : (BhG S ℓ).Domain) :
    (isRevealDhSecretsPureE S ℓ Pt (σ := σ)).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
      match t with | .inl (.inl .revealDhSecrets) => true | _ => false := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)]
    cases kq <;> rfl
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr cq)]; rfl
  · rw [e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq]; rfl

theorem isSmCorrPureE_eval {Pt : Type}
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (t : (BhG S ℓ).Domain) :
    (isSmCorrPureE S ℓ Pt (σ := σ)).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
      match t with | .inr ⟨_, .inr _⟩ => true | _ => false := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)]; rfl
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr cq)]; rfl
  · rw [e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq]
    rcases sq with (((_ | _) | _) | _) | _ <;> rfl

theorem isRevealDhSecretsPureE_cost_le (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} :
    (isRevealDhSecretsPureE S ℓ Pt (σ := σ)).cost ≤ 30 := by
  dsimp only [isRevealDhSecretsPureE, Expr.cost]; decide

theorem isRevealDhSecretsPureE_size_le (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} :
    (isRevealDhSecretsPureE S ℓ Pt (σ := σ)).size ≤ 60 := by
  dsimp only [isRevealDhSecretsPureE, Expr.size]; decide

theorem isRevealDhSecretsPureE_nodes_le (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} :
    exprNodes (isRevealDhSecretsPureE S ℓ Pt (σ := σ)) ≤ 60 := by
  dsimp only [isRevealDhSecretsPureE, exprNodes]; decide

theorem isSmCorrPureE_cost_le (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} :
    (isSmCorrPureE S ℓ Pt (σ := σ)).cost ≤ 20 := by
  dsimp only [isSmCorrPureE, Expr.cost]; decide

theorem isSmCorrPureE_size_le (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} :
    (isSmCorrPureE S ℓ Pt (σ := σ)).size ≤ 30 := by
  dsimp only [isSmCorrPureE, Expr.size]; decide

theorem isSmCorrPureE_nodes_le (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} :
    exprNodes (isSmCorrPureE S ℓ Pt (σ := σ)) ≤ 30 := by
  dsimp only [isSmCorrPureE, exprNodes]; decide

theorem isRevealDhSecretsPureE_exprOps (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} (P : (atomicPureOps ℓ Pt).Op → Prop) :
    ExprOps P (isRevealDhSecretsPureE S ℓ Pt (σ := σ)) := by
  dsimp only [isRevealDhSecretsPureE, ExprOps]; repeat constructor

theorem isSmCorrPureE_exprOps (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} (P : (atomicPureOps ℓ Pt).Op → Prop) :
    ExprOps P (isSmCorrPureE S ℓ Pt (σ := σ)) := by
  dsimp only [isSmCorrPureE, ExprOps]; repeat constructor

theorem isRevealDhSecretsPureE_exprExtra_eq_zero (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicPureOps ℓ Pt))
    (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exprExtra E (isRevealDhSecretsPureE S ℓ Pt (σ := σ)) ρ = 0 := by
  rcases ρ with ⟨⟩ | ⟨s, ρ1⟩
  rcases ρ1 with ⟨⟩ | ⟨q, ρ2⟩
  cases ρ2
  rcases q with (kq | cq) | sm
  · unfold isRevealDhSecretsPureE
    dsimp only [exprExtra, Expr.eval, env_get_zero, env_get_succ]
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | kq; · rfl
    rcases kq with _ | _ <;> rfl
  · rfl
  · rfl

theorem isSmCorrPureE_exprExtra_eq_zero (S : Setup) (ℓ : ℕ) (Pt : Type)
    {σ : Ty (atomicSig ℓ Pt)} (E : ExtCode (atomicPureOps ℓ Pt))
    (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exprExtra E (isSmCorrPureE S ℓ Pt (σ := σ)) ρ = 0 := by
  rcases ρ with ⟨⟩ | ⟨s, ρ1⟩
  rcases ρ1 with ⟨⟩ | ⟨q, ρ2⟩
  cases ρ2
  rcases q with (kq | cq) | ⟨i, sq⟩
  · rfl
  · rfl
  · rcases sq with _ | _ | _ | _ | _ <;> rfl

theorem isRevealDhSecretsPureE_roQuery_costAtL_le {Pt : Type}
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (sec : SignalPqxdh.Bytes) :
    exprCostAtL (isRevealDhSecretsPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
      26 := by
  rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl (.roQuery sec))]
  dsimp only [isRevealDhSecretsPureE, e2eTargetGameCodec, keyIndQenc, exprCostAtL, Expr.eval,
    env_get_zero, env_get_succ]
  decide

theorem isSmCorrPureE_roQuery_costAtL_le {Pt : Type}
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (sec : SignalPqxdh.Bytes) :
    exprCostAtL (isSmCorrPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
      10 := by
  rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl (.roQuery sec))]
  dsimp only [isSmCorrPureE, e2eTargetGameCodec, keyIndQenc, exprCostAtL, Expr.eval,
    env_get_zero, env_get_succ]
  decide

theorem isRevealDhSecretsPureE_exprFitsW {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exprFitsW w (@sEnc (atomicSig ℓ Pt) _) (isRevealDhSecretsPureE S ℓ Pt (σ := σ)) ρ := by
  rcases ρ with ⟨⟩ | ⟨s, ρ1⟩
  rcases ρ1 with ⟨⟩ | ⟨q, ρ2⟩
  cases ρ2
  rcases q with (kq | cq) | sm
  · rcases kq with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp [isRevealDhSecretsPureE, exprFitsW, Expr.eval]
  · simp [isRevealDhSecretsPureE, exprFitsW, Expr.eval]
  · simp [isRevealDhSecretsPureE, exprFitsW, Expr.eval]

theorem isSmCorrPureE_exprFitsW {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exprFitsW w (@sEnc (atomicSig ℓ Pt) _) (isSmCorrPureE S ℓ Pt (σ := σ)) ρ := by
  rcases ρ with ⟨⟩ | ⟨s, ρ1⟩
  rcases ρ1 with ⟨⟩ | ⟨q, ρ2⟩
  cases ρ2
  rcases q with (kq | cq) | ⟨i, sq⟩
  · simp [isSmCorrPureE, exprFitsW, Expr.eval]
  · simp [isSmCorrPureE, exprFitsW, Expr.eval]
  · rcases sq with _ | _ | _ | _ | _ <;> simp [isSmCorrPureE, exprFitsW, Expr.eval]

/-- Pure `atomicPureOps` extractor producing `keyIndRenc (.dhSecretsResp ikDhSks spkSks opkSks ekSks)`
directly from `s : PrefixExecSigmaTy S ℓ Pt` (`s.1 = drvEnc σ`) using 4 bounded `.mapB` projections
(zero ops, zero queries, `exprExtra = 0`, state unchanged). -/
@[expose] def extractDhSecretsPureE (S : Setup) (ℓ : ℕ) (Pt : Type) (b : QueryBudget) :
    Expr (atomicPureOps ℓ Pt) [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (keyIndRT (ℓ := ℓ) (Pt := Pt)) :=
  let nAdv := min b.q_on b.q_total
  let nId := min nAdv S.N_id
  let nSpk := min nAdv S.N_spk_tot
  let nOpk := min nAdv S.N_opk_tot
  let nSend := min nAdv S.N_send_tot
  let stE := Expr.fst (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero)))))))
  .letE stE
    (let ikDhSks := Expr.mapB nId (.fst (.snd (.var .zero))) (.fst (.snd (.var .zero)))
     let spkSks := Expr.mapB nSpk (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var .zero)))
     let opkSks := Expr.mapB nOpk (.fst (.snd (.snd (.snd (.var .zero))))) (.fst (.snd (.var .zero)))
     let ekSks := Expr.mapB nSend (.fst (.snd (.snd (.snd (.snd (.var .zero))))))
       (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var .zero)))))))))))
     .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
       (.inl (.pair ikDhSks (.pair spkSks (.pair opkSks ekSks)))))))))))))

theorem extractDhSecretsPureE_eval {Pt : Type}
    (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (σ : BHE2EDrvState S ℓ) (tracks : (Ty.list (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.sessHTy ℓ Pt)).denote)
    (q : (e2eTargetGameCodec S ℓ Pt).Q.denote)
    (hst : Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stListBounded S (min b.q_on b.q_total) σ.st) :
    (extractDhSecretsPureE S ℓ Pt b).eval (.cons (drvEnc σ, tracks) (.cons q .nil)) =
      keyIndRenc (ℓ := ℓ) (Pt := Pt)
        (.dhSecretsResp
          (σ.st.principals.map (fun (_, e) => e.secIKA0))
          (σ.st.spkBundles.map (fun (_, b) => b.spkSk))
          (σ.st.opkEntries.map (fun (_, o) => o.opkSk))
          (σ.st.sessions.map (fun s => s.ekASk))) := by
  have h1 : (σ.st.principals.map (Prod.map id (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryToVal (ℓ := ℓ)))).length ≤
      min (min b.q_on b.q_total) S.N_id := by
    rw [List.length_map]; exact Nat.le_min.mpr ⟨hst.principals_fuel_le, hst.setup.principals_le⟩
  have h2 : (σ.st.spkBundles.map (Prod.map id (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryToVal (ℓ := ℓ)))).length ≤
      min (min b.q_on b.q_total) S.N_spk_tot := by
    rw [List.length_map]; exact Nat.le_min.mpr ⟨hst.spkBundles_fuel_le, hst.setup.spkBundles_le⟩
  have h3 : (σ.st.opkEntries.map (Prod.map id (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryToVal (ℓ := ℓ)))).length ≤
      min (min b.q_on b.q_total) S.N_opk_tot := by
    rw [List.length_map]; exact Nat.le_min.mpr ⟨hst.opkEntries_fuel_le, hst.setup.opkEntries_le⟩
  have h4 : (σ.st.sessions.map (e2eInitiatorEntryToVal (ℓ := ℓ))).length ≤
      min (min b.q_on b.q_total) S.N_send_tot := by
    rw [List.length_map]; exact Nat.le_min.mpr ⟨hst.sessions_fuel_le, hst.setup.sessions_le⟩
  dsimp only [extractDhSecretsPureE, keyIndRenc, drvEnc, e2eDrvStateEnc, e2eKeyIndStateToVal,
    Expr.eval, env_get_zero, env_get_succ]
  rw [List.take_of_length_le h1, List.take_of_length_le h2, List.take_of_length_le h3,
    List.take_of_length_le h4]
  simp only [List.map_map]
  rfl

theorem extractDhSecretsPureE_exprOps (S : Setup) (ℓ : ℕ) (Pt : Type) (b : QueryBudget)
    (P : (atomicPureOps ℓ Pt).Op → Prop) :
    ExprOps P (extractDhSecretsPureE S ℓ Pt b) := by
  dsimp only [extractDhSecretsPureE, ExprOps]; repeat constructor

private theorem loopX_const_zero {α : Type} (K : ℕ) (xs : List α) :
    loopX K xs (fun _ => 0) = 0 := by
  simp [loopX]

theorem extractDhSecretsPureE_exprExtra_eq_zero (S : Setup) (ℓ : ℕ) (Pt : Type) (b : QueryBudget)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (ρ : Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exprExtra E (extractDhSecretsPureE S ℓ Pt b) ρ = 0 := by
  dsimp only [extractDhSecretsPureE, exprExtra]
  rw [loopX_const_zero, loopX_const_zero, loopX_const_zero, loopX_const_zero]

theorem extractDhSecretsPureE_cost_le (S : Setup) (ℓ : ℕ) (Pt : Type) (b : QueryBudget) :
    let nAdv := min b.q_on b.q_total
    (extractDhSecretsPureE S ℓ Pt b).cost ≤
      4 * min nAdv S.N_id + 4 * min nAdv S.N_spk_tot + 4 * min nAdv S.N_opk_tot +
        12 * min nAdv S.N_send_tot + 60 := by
  dsimp only [extractDhSecretsPureE, Expr.cost]
  omega

theorem extractDhSecretsPureE_size_le (S : Setup) (ℓ : ℕ) (Pt : Type) (b : QueryBudget)
    (hQ : min b.q_on b.q_total ≤ 2 ^ 32) :
    (extractDhSecretsPureE S ℓ Pt b).size ≤ 260 := by
  have hb : ∀ k ≤ 2 ^ 32, bits k ≤ 33 := fun k hk => by
    unfold bits
    have hlog : Nat.log 2 k ≤ 32 := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp
      · exact (Nat.log_mono_right hk).trans (by decide : Nat.log 2 (2 ^ 32) ≤ 32)
    omega
  have h1 : bits (min (min b.q_on b.q_total) S.N_id) ≤ 33 :=
    hb _ ((Nat.min_le_left _ _).trans hQ)
  have h2 : bits (min (min b.q_on b.q_total) S.N_spk_tot) ≤ 33 :=
    hb _ ((Nat.min_le_left _ _).trans hQ)
  have h3 : bits (min (min b.q_on b.q_total) S.N_opk_tot) ≤ 33 :=
    hb _ ((Nat.min_le_left _ _).trans hQ)
  have h4 : bits (min (min b.q_on b.q_total) S.N_send_tot) ≤ 33 :=
    hb _ ((Nat.min_le_left _ _).trans hQ)
  dsimp only [extractDhSecretsPureE, Expr.size]
  omega

theorem extractDhSecretsPureE_nodes_le (S : Setup) (ℓ : ℕ) (Pt : Type) (b : QueryBudget) :
    exprNodes (extractDhSecretsPureE S ℓ Pt b) ≤ 100 := by
  dsimp only [extractDhSecretsPureE, exprNodes]; decide

theorem extractDhSecretsPureE_exprFitsW {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (b : QueryBudget)
    (hQ : min b.q_on b.q_total < 2 ^ 32) (hw64 : 64 ≤ w)
    (ρ : Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exprFitsW w (@sEnc (atomicSig ℓ Pt) _) (extractDhSecretsPureE S ℓ Pt b) ρ := by
  have hFit : ∀ k < 2 ^ 32, Fits w k := fun k hk =>
    lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : Fits w (min (min b.q_on b.q_total) S.N_id) :=
    hFit _ (lt_of_le_of_lt (Nat.min_le_left _ _) hQ)
  have h2 : Fits w (min (min b.q_on b.q_total) S.N_spk_tot) :=
    hFit _ (lt_of_le_of_lt (Nat.min_le_left _ _) hQ)
  have h3 : Fits w (min (min b.q_on b.q_total) S.N_opk_tot) :=
    hFit _ (lt_of_le_of_lt (Nat.min_le_left _ _) hQ)
  have h4 : Fits w (min (min b.q_on b.q_total) S.N_send_tot) :=
    hFit _ (lt_of_le_of_lt (Nat.min_le_left _ _) hQ)
  simp only [extractDhSecretsPureE, exprFitsW, h1, h2, h3, h4, true_and]
  exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

end PureGuardsAndExtract

/-! ## §3. HNDL 2-Stage Pure Prefix Reduction (`haltedPurePrefixRed2Hndl`) & Static Bounds -/

section HndlPrefixRed

/-- Raw `atomicE2EOps` HNDL prefix reduction: identical to `redsHalted.prefixRed k` on
`σ, π, init, handlePre, chDone, resume, handlePost`, with `finish` replaced by
`finishPrefixHndlHaltedClampedC`. -/
@[expose] def hndlPrefixRedRaw {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT)
      (ReductionDsl.e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  let R0 := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
  let b_on := onlineClampedBudget b
  { R0 with
    finish := finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b_on qStart (.fst .v0) .v1 .v2 }

/-- Lifted, pureified, codec-saturated HNDL prefix reduction before `.revealDhSecrets`/`SM.corr`
wrapping (identical to `haltedPurePrefixRed2Sat` on all phases except `finish`). -/
@[expose] def haltedPurePrefixRed2SatHndl {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  liftPureRed2 MP
    (withCodec2Sat w
      (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
        (hndlPrefixRedRaw S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k)))

end HndlPrefixRed

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs
