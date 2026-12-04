/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NativeAnsFinite  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp

/-!
# Quadratic Hybrid Finish, `CompXB`, `Comp.cost`/`costAtS`, & Static Fuel Closure (`ActiveCostX`)

Untrusted, proof-side only (`std3` axioms only). Prepares all static compilation, finiteness, cost,
and fuel obligations shared by `CompileKemCca` and `CompileHkdfPrf`:

1. **Quadratic `hndlFinishQuadC` & `hndlKemCcaRunRed` / `hndlHkdfPrfRunRed` (§1):**
   Precomputes each initiator session's `(pKeys, !rev && corrClause)` summary once via `mapB`
   (`eInitClassicalSummary`), eliminating the depth-3 loop in `eAllTestedCleanMode S b true` while
   preserving exact `.eval` identity (`hndlKemCcaRunRed_eval`, `hndlHkdfPrfRunRed_eval`), static
   `opsB`/`queriesIn`/`ksb`/`litW` bounds, and `compFitsW`.
2. **Direct `CompXB` for `reSampC (pqBaseSampFn w hw0)` at `hndl*NativeAns keyIndAnsCap` (§2):**
   Generic `compXB_exactX_of_queriesIn` discharging `CompXB` directly on `hndlKemCcaNativeAns` and
   `hndlHkdfPrfNativeAns` (bypassing unused `FirstMsgPTag`s via `QueriesIn`).
3. **Uniform `Comp.cost` & `.roQuery` `costAtS` bounds (§3):**
   - `init.cost ≤ 500`, `finish.cost ≤ 50000 * (mOn * (mOn + 1)) + 10000`
   - `handle.cost ≤ 50000 * (mOn + 1)`, `costAtS (reSampC f handle) (.roQuery _) ≤ 500`
4. **Canonical `hndlRC`, `hndlKs`, static fuels (`hndlRC_all_fuels_ok`), `hp ≤ pqCanonHm`
   (`hndl_hp_le_hm`), & per-kind `hndlKeyIndRSer` serializer time bounds (`tS₀`, `tS₁`) (§4).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMKindBudget RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface Ops PB PTag Sig Ty Var
  bits drKeyT keyIndQT keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 keyIndSpec kyberCtLen
  kyberPkLen)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Hndl (hndlHkdfPrfQueryBudget hndlKemDecQueryBudget hndlKeyIndAnsBound
  hndlKeyIndIOBound)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB compileRedB_tFin
  compileRedB_tInit compileRedB_tStep)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_bind_subset gsupp_pure_subset
  gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NativeAnsFinite (nativeAnsA_finite)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats compKSB compKS_bounds_of_ksb)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queriesIn_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (ramKindIO_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (ramKindBudget_two withKindFuels
  withKindFuels_tFin withKindFuels_tInit withKindFuels_tStep)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums pqCanonKindList
  stepCostBudgetRAM_decomp_full stepCostBudgetRAM_lin_lb stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canon1_hp_le_hm pqCanon1Hp
  pqCanonFB pqCanonHB pqCanonHm pqCanonTSMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_bool layW_keyIndQ natFinishPC natInitPC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay boolSer keyIndQLay unitSer)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (hkdfPrfOracle kemCcaOracle pqHkdfPrfAnsBridge
  pqHkdfPrfIface pqKemCcaAnsBridge pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (hndlHandlePC hndlKeyIndRSer
  hndlKeyIndRSer_bits hndlKeyIndRSer_time_le)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (HndlHkdfPrfQueryTag HndlKemCcaQueryTag
  hndlHkdfPrfNativeAns hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (acceptCoreC activeMDh activeMId activeMOn
  activeMOpk activeMRecv activeMSend activeMSess activeMSpk bindV caseOptV compConstsLe
  compLitW_le_of_constsLe corruptIKArm deriveRealHkdfC eAllTestedClean eAllTestedCleanMode eBoolEq
  eBuildSecrets3 eBuildSecrets4 eCheckBundleProv eEmptyPb eEncodeEC1569 eEncodeKEM1569 eFinVal eFindHonestPrin
  eFindPrfCache eFirstSlot eFirstSlotBelow eIsAdvReg eIsHonestUncorrupted eIsSpkRevealed
  eKoskBundleOk eKoskSenderOk eNat2Eq eNat3Eq eOptPb32Eq eOptU32Eq eOr ePartnerKeysEq ePbEq ePbLen
  eResolveSigPk eSidEq eU32Eq eU32OfNat eZero32 evalSlotKdfPrfC exprConstsLe genChalSlotsC
  genNormalSlotsC genOPKArm genSpkArm guardOnline hkdfPrfDecPlug hkdfPrfInitPlug
  hndlFinishC hndlHkdfPrfActiveRed hndlHkdfPrfActiveRed_constsLe hndlHkdfPrfActiveRed_handle_ksb
  hndlHkdfPrfActiveRed_init_ksb hndlHkdfPrfActiveRed_opsB hndlHkdfPrfHandleC hndlHkdfPrfInitC
  hndlKemCcaHandleC hndlMaxConst hndlStateT hv incOnCtrl incOnState initPrinArm initSessT
  initiateCoreC isFresh isOpkHon isPKeys isPqHon isRev isSid isSpkHon isTested kemCcaDecPlug
  kemCcaInitPlug letV mkState opkEntryT partnerKeysT pkEkA pkIkAP8 pkKemCt pkOpkP8? pkPeerIkP8
  pkPqspk pkSpkP8 pqOp qPrim registerKeyArm respSessT revealDhSecretsArm revealSessionKeyArm
  revealSpkSkArm roQueryArm rsPKeys rsRev rsSenderHon rsSid rsTested sampBool sampBytes32 sampDRKey96
  sampIndex sampRandom64 stInitSess stPrins stRespSess stSecb stSpks testSessionArm wkE)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlRespInv HndlStateInv
  bits_hndlMaxConst_le_194 hndlHkdfPrfActiveRed_hndlQueryTag hndlKemCcaClampedInitC
  hndlKemCcaClampedRed hndlKemCcaClampedRed_constsLe hndlKemCcaClampedRed_handle_ksb
  hndlKemCcaClampedRed_hndlQueryTag hndlKemCcaClampedRed_init_ksb hndlKemCcaClampedRed_opsB
  vInitSess vPrins vRespSess vSpks)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries (hndlFinishC_queries_zero
  hndlHkdfPrfFinishC_compFitsW hndlKemCcaFinishC_compFitsW)

/-! ## §1. Quadratic Hybrid Finish (`hndlFinishQuadC`) & Run Reductions -/

section QuadFinish

/-- Precomputed initiator summary entry `(pKeys, !rev && classicalCorrClause)` for `O(mOn^2)`
hybrid freshness checking. -/
@[expose] def initSummaryT : Ty pqAtomicSig := .prod partnerKeysT .bool

/-- Precompute `(isPKeys s, !isRev s && classicalCorrClause s)` over the first `activeMSend S b`
initiator sessions (`O(M_send * (M_id + M_spk)) = O(mOn^2)`). -/
@[expose] def eInitClassicalSummary {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    Expr pqAtomicOps Γ (.list (.prod partnerKeysT .bool)) :=
  Expr.mapB (activeMSend S b) (stInitSess st)
    (.letE (wkE st) <|
      let s : Expr pqAtomicOps _ (initSessT S) := .var (.succ .zero)
      let st' : Expr pqAtomicOps _ (hndlStateT S) := .var .zero
      let corrClause :=
        .and (isFresh s)
          (eOr (eIsHonestUncorrupted (activeMId S b) (stPrins st') (pkPeerIkP8 (isPKeys s)))
            (eOr (.and (isSpkHon s)
                   (.not (eIsSpkRevealed (activeMSpk S b) (stSpks st') (pkSpkP8 (isPKeys s)))))
                 (isOpkHon s)))
      .pair (isPKeys s) (.and (.not (isRev s)) corrClause))

/-- Strictly quadratic (`O(mOn^2)`) classical freshness check, observationally identical to
`eAllTestedCleanMode S b true`. -/
@[expose] def eAllTestedCleanClassicalQuad {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ .bool :=
  let M_id := activeMId S b
  let M_spk := activeMSpk S b
  let M_send := activeMSend S b
  let M_recv := activeMRecv S b
  let initOk := .not (.anyB M_send (stInitSess st)
    (.and (isTested (.var .zero))
      (.not
        (.letE (wkE st) <|
          let s : Expr pqAtomicOps _ (initSessT S) := .var (.succ .zero)
          let st' : Expr pqAtomicOps _ (hndlStateT S) := .var .zero
          let corrClause :=
            .and (isFresh s)
              (eOr (eIsHonestUncorrupted M_id (stPrins st') (pkPeerIkP8 (isPKeys s)))
                (eOr (.and (isSpkHon s) (.not (eIsSpkRevealed M_spk (stSpks st') (pkSpkP8 (isPKeys s)))))
                     (isOpkHon s)))
          .and corrClause
            (.and (.not (isRev s))
              (.not (.anyB M_recv (stRespSess st')
                (.and (ePartnerKeysEq (isPKeys (wkE s)) (rsPKeys (.var .zero)))
                  (.not (.and (rsSenderHon (.var .zero)) (.not (rsRev (.var .zero)))))))))))))
  let respOk := .letE (eInitClassicalSummary S b st) <|
    let st0 := wkE st
    let sumL : Expr pqAtomicOps _ (.list (.prod partnerKeysT .bool)) := .var .zero
    .not (.anyB M_recv (stRespSess st0)
      (.and (rsTested (.var .zero))
        (.not
          (.letE (wkE st0) <|
            let r : Expr pqAtomicOps _ (respSessT S) := .var (.succ .zero)
            let st' : Expr pqAtomicOps _ (hndlStateT S) := .var .zero
            let sumL' : Expr pqAtomicOps _ (.list (.prod partnerKeysT .bool)) := wkE (wkE sumL)
            let hasPart := .anyB M_send sumL'
              (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE r)))
            let allPartOk := .not (.anyB M_send sumL'
              (.and (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE r)))
                (.not (.snd (.var .zero)))))
            let unpartOk :=
              .and (eIsHonestUncorrupted M_id (stPrins st') (pkIkAP8 (rsPKeys r)))
                   (.not (eIsSpkRevealed M_spk (stSpks st') (pkSpkP8 (rsPKeys r))))
            .and (.not (rsRev r))
              (.and (rsSenderHon r)
                (.ite hasPart allPartOk unpartOk))))))
  .and initOk respOk

/-- Quadratic combined post-game freshness check (`hybridCheck = false` ⇒ HNDL only;
`hybridCheck = true` ⇒ classical quadratic ∧ HNDL). -/
@[expose] def eAllTestedCleanQuad {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) (st : Expr pqAtomicOps Γ (hndlStateT S)) : Expr pqAtomicOps Γ .bool :=
  if hybridCheck then
    .and (eAllTestedCleanClassicalQuad S b st) (eAllTestedCleanMode S b false st)
  else
    eAllTestedCleanMode S b false st

/-- Quadratic `finish` phase (exact `.eval` identity with `hndlFinishC`). -/
@[expose] def hndlFinishQuadC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, .bool] .bool :=
  .ite (eAllTestedCleanQuad S b hybridCheck (.var .zero))
    (.ret (eBoolEq (.var (.succ .zero)) (stSecb (.var .zero))))
    sampBool

/-- Compiled-ready `KemIndCca` reduction (`clampedInit` + `handle` + `hndlFinishQuadC`). -/
@[expose] def hndlKemCcaRunRed (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    CostedReduction pqAtomicOps pqKemCcaIface (keyIndSpec S) (pqKeyIndCodec S)
      ActiveProgs.kemChalInT .unit .bool .bool where
  σ := hndlStateT S
  init := hndlKemCcaClampedInitC S b
  handle := hndlKemCcaHandleC S b roMode allowRevealDh
  finish := hndlFinishQuadC S b hybridCheck

/-- Compiled-ready `HkdfPrf` reduction (`init` + `handle` + `hndlFinishQuadC`). -/
@[expose] def hndlHkdfPrfRunRed (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    CostedReduction pqAtomicOps pqHkdfPrfIface (keyIndSpec S) (pqKeyIndCodec S)
      .unit .unit .bool .bool where
  σ := hndlStateT S
  init := hndlHkdfPrfInitC S b
  handle := hndlHkdfPrfHandleC S b roMode allowRevealDh
  finish := hndlFinishQuadC S b hybridCheck

private theorem expr_eval_wkE {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (x : u.denote) (ρ : Env Γ) :
    (wkE e).eval (.cons x ρ) = e.eval ρ :=
  Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e (fun {_} v => Var.succ v)
    ρ (.cons x ρ) (fun _ => rfl)

set_option maxHeartbeats 400000 in
theorem eAllTestedCleanClassicalQuad_eval {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (st : Expr pqAtomicOps Γ (hndlStateT S)) (ρ : Env Γ) :
    (eAllTestedCleanClassicalQuad S b st).eval ρ = (eAllTestedCleanMode S b true st).eval ρ := by
  unfold eAllTestedCleanClassicalQuad eAllTestedCleanMode
  simp only [↓reduceIte, Expr.eval]
  congr 1
  congr 1
  have hRespL : (stRespSess (wkE st)).eval (.cons ((eInitClassicalSummary S b st).eval ρ) ρ) =
      (stRespSess st).eval ρ := by
    simp only [stRespSess, ActiveProgs.stSess, Expr.eval, expr_eval_wkE]
  rw [hRespL]
  congr 1
  funext r
  simp only [rsTested, rsRev, rsSenderHon, Expr.eval, Env.get, expr_eval_wkE]
  congr 1
  congr 1
  congr 1
  congr 1
  have hLenTake :
      ((eInitClassicalSummary S b st).eval ρ).length ≤ activeMSend S b := by
    simp only [eInitClassicalSummary, Expr.eval, List.length_map, List.length_take]
    exact Nat.min_le_left _ _
  have hTakeId :
      ((eInitClassicalSummary S b st).eval ρ).take (activeMSend S b) =
        (eInitClassicalSummary S b st).eval ρ :=
    List.take_of_length_le hLenTake
  have hMapTake :
      ∀ (p : partnerKeysT.denote × Bool → Bool),
        (((eInitClassicalSummary S b st).eval ρ).take (activeMSend S b)).any p =
          ((stInitSess st).eval ρ |>.take (activeMSend S b)).any
            (fun s => p ((Expr.letE (wkE st)
              (.pair (isPKeys (.var (.succ .zero)))
                (.and (.not (isRev (.var (.succ .zero))))
                  (.and (isFresh (.var (.succ .zero)))
                    (eOr (eIsHonestUncorrupted (activeMId S b) (stPrins (.var .zero))
                            (pkPeerIkP8 (isPKeys (.var (.succ .zero)))))
                      (eOr (.and (isSpkHon (.var (.succ .zero)))
                             (.not (eIsSpkRevealed (activeMSpk S b) (stSpks (.var .zero))
                               (pkSpkP8 (isPKeys (.var (.succ .zero)))))))
                           (isOpkHon (.var (.succ .zero))))))))).eval (.cons s ρ))) := by
    intro p
    rw [hTakeId]
    simp only [eInitClassicalSummary, Expr.eval, List.any_map]
    rfl
  have hPKeq : ∀ (x : partnerKeysT.denote) (s : (initSessT S).denote)
      (stV : (hndlStateT S).denote) (rV : (respSessT S).denote)
      (ρ₁ : Env (hndlStateT S :: respSessT S :: (.list (.prod partnerKeysT .bool)) :: Γ))
      (ρ₂ : Env (hndlStateT S :: respSessT S :: Γ))
      (h1 : ρ₁.get (.succ .zero) = rV) (h2 : ρ₂.get (.succ .zero) = rV)
      (b0 : Bool),
      x = (isPKeys (.var .zero : Expr pqAtomicOps [initSessT S] (initSessT S))).eval (.cons s .nil) →
      (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval
          (.cons (t := .prod partnerKeysT .bool) (x, b0) ρ₁) =
        (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero))))).eval
          (.cons (t := initSessT S) s ρ₂) := by
    intro x s stV rV ρ₁ ρ₂ h1 h2 b0 hx
    have hP1 : (Expr.fst (.var .zero : Expr pqAtomicOps _ (.prod partnerKeysT .bool))).eval
          (.cons (x, b0) ρ₁) =
        (isPKeys (.var .zero : Expr pqAtomicOps _ (initSessT S))).eval (.cons s ρ₂) := by
      rw [hx]; rfl
    have hP2 : (rsPKeys (wkE (.var (.succ .zero) : Expr pqAtomicOps _ (respSessT S)))).eval
          (.cons (t := .prod partnerKeysT .bool) (x, b0) ρ₁) =
        (rsPKeys (wkE (.var (.succ .zero) : Expr pqAtomicOps _ (respSessT S)))).eval
          (.cons (t := initSessT S) s ρ₂) := by
      simp only [rsPKeys, Expr.eval, expr_eval_wkE, h1, h2]
    have hGen : ∀ {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
        (a₁ b₁ : Expr pqAtomicOps Γ₁ partnerKeysT) (a₂ b₂ : Expr pqAtomicOps Γ₂ partnerKeysT)
        (ρ₁' : Env Γ₁) (ρ₂' : Env Γ₂),
        a₁.eval ρ₁' = a₂.eval ρ₂' → b₁.eval ρ₁' = b₂.eval ρ₂' →
        (ePartnerKeysEq a₁ b₁).eval ρ₁' = (ePartnerKeysEq a₂ b₂).eval ρ₂' := by
      intro Γ₁ Γ₂ a₁ b₁ a₂ b₂ ρ₁' ρ₂' ha hb
      simp only [ePartnerKeysEq, ePbEq, eOptPb32Eq, pqOp, pkIkAP8, pkPeerIkP8, pkSpkP8,
        pkOpkP8?, pkEkA, pkPqspk, pkKemCt, Expr.eval, ha, hb]
      congr 1; congr 1; congr 1; congr 1
      cases (a₂.eval ρ₂').2.2.2.1 with
      | none => rfl
      | some v =>
        simp only [expr_eval_wkE, Expr.eval, hb]
        cases (b₂.eval ρ₂').2.2.2.1 <;> rfl
    exact hGen _ _ _ _ _ _ hP1 hP2
  have hHonEq : ∀ {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
      (st₁ : Expr pqAtomicOps Γ₁ (hndlStateT S)) (p₁ : Expr pqAtomicOps Γ₁ (PB 32))
      (st₂ : Expr pqAtomicOps Γ₂ (hndlStateT S)) (p₂ : Expr pqAtomicOps Γ₂ (PB 32))
      (ρ₁' : Env Γ₁) (ρ₂' : Env Γ₂),
      st₁.eval ρ₁' = st₂.eval ρ₂' → p₁.eval ρ₁' = p₂.eval ρ₂' →
      (eIsHonestUncorrupted (activeMId S b) (stPrins st₁) p₁).eval ρ₁' =
        (eIsHonestUncorrupted (activeMId S b) (stPrins st₂) p₂).eval ρ₂' := by
    intro Γ₁ Γ₂ st₁ p₁ st₂ p₂ ρ₁' ρ₂' hs hp
    have hFind : (eFindHonestPrin (activeMId S b) (stPrins st₁) p₁).eval ρ₁' =
        (eFindHonestPrin (activeMId S b) (stPrins st₂) p₂).eval ρ₂' := by
      simp only [eFindHonestPrin, stPrins, ActiveProgs.stKeys, Expr.eval, hs]
      refine congrArg (fun f => List.find? f ((st₂.eval ρ₂').1.1.1.take (activeMId S b)))
        (funext fun x => ?_)
      simp only [ePbEq, pqOp, ActiveProgs.peIkP8, Expr.eval, expr_eval_wkE, Env.get, hp]
    unfold eIsHonestUncorrupted
    simp only [Expr.eval, hFind]
    cases (eFindHonestPrin (activeMId S b) (stPrins st₂) p₂).eval ρ₂' <;> rfl
  have hRevEq : ∀ {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
      (st₁ : Expr pqAtomicOps Γ₁ (hndlStateT S)) (p₁ : Expr pqAtomicOps Γ₁ (PB 32))
      (st₂ : Expr pqAtomicOps Γ₂ (hndlStateT S)) (p₂ : Expr pqAtomicOps Γ₂ (PB 32))
      (ρ₁' : Env Γ₁) (ρ₂' : Env Γ₂),
      st₁.eval ρ₁' = st₂.eval ρ₂' → p₁.eval ρ₁' = p₂.eval ρ₂' →
      (eIsSpkRevealed (activeMSpk S b) (stSpks st₁) p₁).eval ρ₁' =
        (eIsSpkRevealed (activeMSpk S b) (stSpks st₂) p₂).eval ρ₂' := by
    intro Γ₁ Γ₂ st₁ p₁ st₂ p₂ ρ₁' ρ₂' hs hp
    simp only [eIsSpkRevealed, stSpks, ActiveProgs.stKeys, Expr.eval, hs]
    refine congrArg (List.any _) (funext fun x => ?_)
    simp only [ePbEq, pqOp, ActiveProgs.seRev, ActiveProgs.seSpkPkP8, Expr.eval, expr_eval_wkE,
      Env.get, hp]
  have hHasPart :
      (Expr.anyB (activeMSend S b) (wkE (wkE (.var .zero)))
        (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE (.var (.succ .zero)))))).eval
          (.cons (st.eval ρ) (.cons r (.cons ((eInitClassicalSummary S b st).eval ρ) ρ))) =
      (Expr.anyB (activeMSend S b) (stInitSess (.var .zero))
        (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero)))))).eval
          (.cons (st.eval ρ) (.cons r ρ)) := by
    simp only [Expr.eval, expr_eval_wkE, Env.get, stInitSess, ActiveProgs.stSess]
    rw [hMapTake]
    refine congrArg (List.any _) (funext fun s => ?_)
    exact hPKeq _ s (st.eval ρ) r _ _ rfl rfl _ rfl
  have hAllPart :
      (Expr.not (.anyB (activeMSend S b) (wkE (wkE (.var .zero)))
        (.and (ePartnerKeysEq (.fst (.var .zero)) (rsPKeys (wkE (.var (.succ .zero)))))
          (.not (.snd (.var .zero)))))).eval
            (.cons (st.eval ρ) (.cons r (.cons ((eInitClassicalSummary S b st).eval ρ) ρ))) =
      (Expr.not (.anyB (activeMSend S b) (stInitSess (.var .zero))
        (.and (ePartnerKeysEq (isPKeys (.var .zero)) (rsPKeys (wkE (.var (.succ .zero)))))
          (.not (.and (.not (isRev (.var .zero)))
            (.and (isFresh (.var .zero))
              (eOr (eIsHonestUncorrupted (activeMId S b) (stPrins (wkE (.var .zero)))
                      (pkPeerIkP8 (isPKeys (.var .zero))))
                (eOr (.and (isSpkHon (.var .zero))
                       (.not (eIsSpkRevealed (activeMSpk S b) (stSpks (wkE (.var .zero)))
                         (pkSpkP8 (isPKeys (.var .zero))))))
                     (isOpkHon (.var .zero)))))))))).eval
            (.cons (st.eval ρ) (.cons r ρ)) := by
    simp only [Expr.eval, expr_eval_wkE, Env.get, stInitSess, ActiveProgs.stSess]
    refine congrArg (!·) ?_
    rw [hMapTake]
    refine congrArg (List.any _) (funext fun s => ?_)
    have h2 :
        (eIsHonestUncorrupted (activeMId S b) (stPrins (.var .zero))
          (pkPeerIkP8 (isPKeys (.var (.succ .zero))))).eval (.cons (st.eval ρ) (.cons s ρ)) =
        (eIsHonestUncorrupted (activeMId S b) (stPrins (wkE (.var .zero)))
          (pkPeerIkP8 (isPKeys (.var .zero)))).eval (.cons s (.cons (st.eval ρ) (.cons r ρ))) :=
      hHonEq _ _ _ _ _ _ (by simp [Expr.eval, expr_eval_wkE])
        (by simp [pkPeerIkP8, isPKeys, Expr.eval])
    have h3 :
        (eIsSpkRevealed (activeMSpk S b) (stSpks (.var .zero))
          (pkSpkP8 (isPKeys (.var (.succ .zero))))).eval (.cons (st.eval ρ) (.cons s ρ)) =
        (eIsSpkRevealed (activeMSpk S b) (stSpks (wkE (.var .zero)))
          (pkSpkP8 (isPKeys (.var .zero)))).eval (.cons s (.cons (st.eval ρ) (.cons r ρ))) :=
      hRevEq _ _ _ _ _ _ (by simp [Expr.eval, expr_eval_wkE])
        (by simp [pkSpkP8, isPKeys, Expr.eval])
    refine congrArg₂ (· && ·)
      (hPKeq _ s (st.eval ρ) r _ _ rfl rfl _ rfl) ?_
    refine congrArg (!·) ?_
    simp only [Expr.eval, expr_eval_wkE, eOr, isRev, isFresh, isSpkHon, isOpkHon, Env.get]
    rw [h2, h3]
  have hUnpart :
      (Expr.and (eIsHonestUncorrupted (activeMId S b) (stPrins (.var .zero))
                  (pkIkAP8 (rsPKeys (.var (.succ .zero)))))
                (.not (eIsSpkRevealed (activeMSpk S b) (stSpks (.var .zero))
                  (pkSpkP8 (rsPKeys (.var (.succ .zero))))))).eval
        (.cons (st.eval ρ) (.cons r (.cons ((eInitClassicalSummary S b st).eval ρ) ρ))) =
      (Expr.and (eIsHonestUncorrupted (activeMId S b) (stPrins (.var .zero))
                  (pkIkAP8 (rsPKeys (.var (.succ .zero)))))
                (.not (eIsSpkRevealed (activeMSpk S b) (stSpks (.var .zero))
                  (pkSpkP8 (rsPKeys (.var (.succ .zero))))))).eval
        (.cons (st.eval ρ) (.cons r ρ)) := by
    simp only [Expr.eval]
    exact congrArg₂ (· && ·) (hHonEq _ _ _ _ _ _ rfl rfl) (congrArg (!·) (hRevEq _ _ _ _ _ _ rfl rfl))
  simp only [Expr.eval, expr_eval_wkE, Env.get, stInitSess, ActiveProgs.stSess] at hHasPart hAllPart
  simp only [Expr.eval] at hUnpart
  dsimp only [stInitSess, ActiveProgs.stSess, Expr.eval]
  simp only [Env.get]
  rw [hHasPart]
  split_ifs
  · exact hAllPart
  · exact hUnpart

theorem eAllTestedCleanQuad_eval {Γ : List (Ty pqAtomicSig)} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) (st : Expr pqAtomicOps Γ (hndlStateT S)) (ρ : Env Γ) :
    (eAllTestedCleanQuad S b hybridCheck st).eval ρ =
      (eAllTestedClean S b hybridCheck st).eval ρ := by
  cases hybridCheck
  · rfl
  · simp only [eAllTestedCleanQuad, eAllTestedClean, ↓reduceIte, Expr.eval,
      eAllTestedCleanClassicalQuad_eval]

theorem hndlFinishQuadC_eval {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) (ρ : Env [hndlStateT S, .bool]) :
    (hndlFinishQuadC (C := C) S b hybridCheck).eval ρ =
      (hndlFinishC (C := C) S b hybridCheck).eval ρ := by
  simp only [hndlFinishQuadC, hndlFinishC, Comp.eval, eAllTestedCleanQuad_eval]

theorem hndlKemCcaRunRed_eval (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (x : Bytes × Bytes × Bytes) :
    (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).eval Adv x =
      (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).eval Adv x := by
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [hndlKemCcaRunRed, hndlKemCcaClampedRed]
  congr 1; funext p₀; congr 1; funext p₁
  exact hndlFinishQuadC_eval S b hybridCheck _

theorem hndlHkdfPrfRunRed_eval (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) :
    (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).eval Adv () =
      (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).eval Adv () := by
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [hndlHkdfPrfRunRed, hndlHkdfPrfActiveRed]
  congr 1; funext p₀; congr 1; funext p₁
  exact hndlFinishQuadC_eval S b hybridCheck _

/-! ### 1.1. Static Certificates (`opsB`, `queriesIn`, `queries_zero`, `ksb`, `litW`, `compFitsW`) -/

private theorem hndlFinishQuadC_opsB {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compOpsB pqMFOpB (hndlFinishQuadC (C := C) S b hybridCheck) = true := by
  cases hybridCheck <;> as_aux_lemma => kernel_rfl

theorem hndlKemCcaRunRed_opsB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    redOpsB pqMFOpB (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck) = true := by
  have h := hndlKemCcaClampedRed_opsB S b roMode allowRevealDh hybridCheck
  simp only [redOpsB, hndlKemCcaClampedRed, hndlKemCcaRunRed, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, hndlFinishQuadC_opsB S b hybridCheck⟩

theorem hndlHkdfPrfRunRed_opsB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    redOpsB pqMFOpB (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck) = true := by
  have h := hndlHkdfPrfActiveRed_opsB S b roMode allowRevealDh hybridCheck
  simp only [redOpsB, hndlHkdfPrfActiveRed, hndlHkdfPrfRunRed, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, hndlFinishQuadC_opsB S b hybridCheck⟩

theorem hndlFinishQuadC_queriesIn {C : ChallengerOracle} (U : (pqAuthChalIface C).Tag → Prop)
    (S : Setup) (b : QueryBudget) (hybridCheck : Bool) :
    QueriesIn U (hndlFinishQuadC (C := C) S b hybridCheck) := by
  exact ⟨trivial, trivial⟩

theorem hndlKemCcaRunRed_hndlQueryTag (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (HndlKemCcaQueryTag tightWidths)
      (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck) where
  init := (hndlKemCcaClampedRed_hndlQueryTag S b roMode allowRevealDh hybridCheck).init
  handle := (hndlKemCcaClampedRed_hndlQueryTag S b roMode allowRevealDh hybridCheck).handle
  finish := hndlFinishQuadC_queriesIn _ S b hybridCheck

theorem hndlHkdfPrfRunRed_hndlQueryTag (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) :
    RedQueriesIn (HndlHkdfPrfQueryTag tightWidths)
      (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck) where
  init := (hndlHkdfPrfActiveRed_hndlQueryTag S b roMode allowRevealDh hybridCheck).init
  handle := (hndlHkdfPrfActiveRed_hndlQueryTag S b roMode allowRevealDh hybridCheck).handle
  finish := hndlFinishQuadC_queriesIn _ S b hybridCheck

theorem hndlFinishQuadC_queries_zero {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    (hndlFinishQuadC (C := C) S b hybridCheck).queries (fun _ => 1) (fun _ => 0) = 0 := by
  rfl

theorem hndlFinishQuadC_ksb {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compKSB ⟨1500, 18000, 1, 0, 110000⟩ (hndlFinishQuadC (C := C) S b hybridCheck) = true := by
  cases hybridCheck <;> as_aux_lemma => kernel_rfl

private theorem exprConstsLe_rename_loc (M : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    exprConstsLe M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) ↔
      exprConstsLe M e := by
  induction e generalizing Δ <;>
    simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprConstsLe, *]

theorem hndlFinishQuadC_constsLe {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compConstsLe (hndlMaxConst S b) (hndlFinishQuadC (C := C) S b hybridCheck) := by
  have hle : activeMId S b ≤ hndlMaxConst S b ∧ activeMSpk S b ≤ hndlMaxConst S b ∧
      activeMSend S b ≤ hndlMaxConst S b ∧ activeMRecv S b ≤ hndlMaxConst S b := by
    simp only [hndlMaxConst, activeMId, activeMSpk, activeMSend, activeMRecv]; omega
  cases hybridCheck
  · exact (hndlKemCcaClampedRed_constsLe S b false false false).2.2
  · simp only [hndlFinishQuadC, eAllTestedCleanQuad, ↓reduceIte, eAllTestedCleanClassicalQuad,
      eInitClassicalSummary, eAllTestedCleanMode, Bool.false_eq_true, eBoolEq, sampBool,
      eOr, eIsHonestUncorrupted, eFindHonestPrin, eIsSpkRevealed, ePartnerKeysEq, ePbEq,
      eOptPb32Eq, pqOp, wkE,
      stInitSess, stRespSess, stPrins, stSpks, stSecb, ActiveProgs.stCtrl, ActiveProgs.stKeys,
      ActiveProgs.stSess,
      isTested, isFresh, isSpkHon, isOpkHon, isPqHon, isRev, isPKeys,
      rsTested, rsRev, rsSenderHon, rsPKeys,
      pkIkAP8, pkPeerIkP8, pkSpkP8, pkOpkP8?, pkEkA, pkPqspk, pkKemCt,
      ActiveProgs.peCorr, ActiveProgs.peIkP8, ActiveProgs.seRev, ActiveProgs.seSpkPkP8,
      compConstsLe, exprConstsLe, exprConstsLe_rename_loc, hle, and_self]

theorem hndlKemCcaRunRed_litW_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 5112900 := by
  have hb := bits_hndlMaxConst_le_194 S hq
  obtain ⟨hc1, hc2, -⟩ := hndlKemCcaClampedRed_constsLe S b roMode allowRevealDh hybridCheck
  have hc3 := hndlFinishQuadC_constsLe (C := kemCcaOracle) S b hybridCheck
  have hn1 := (compKS_bounds_of_ksb (hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck)).1
  have hn2 := (compKS_bounds_of_ksb (hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck)).1
  have hn3 := (compKS_bounds_of_ksb (hndlFinishQuadC_ksb (C := kemCcaOracle) S b hybridCheck)).1
  dsimp only [hndlKemCcaRunRed, hndlKemCcaClampedRed, pqKemCcaIface] at hc1 hc2 hc3 hn1 hn2 hn3 ⊢
  have hl1 := (compLitW_le_of_constsLe _ hc1).trans
    (Nat.mul_le_mul hn1 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl2 := (compLitW_le_of_constsLe _ hc2).trans
    (Nat.mul_le_mul hn2 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl3 := (compLitW_le_of_constsLe _ hc3).trans
    (Nat.mul_le_mul hn3 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  exact (Nat.add_le_add (Nat.add_le_add hl1 hl2) hl3).trans (by decide)

theorem hndlHkdfPrfRunRed_litW_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh hybridCheck : Bool) :
    let R := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 5487300 := by
  have hb := bits_hndlMaxConst_le_194 S hq
  obtain ⟨hc1, hc2, -⟩ := hndlHkdfPrfActiveRed_constsLe S b roMode allowRevealDh hybridCheck
  have hc3 := hndlFinishQuadC_constsLe (C := hkdfPrfOracle) S b hybridCheck
  have hn1 := (compKS_bounds_of_ksb (hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck)).1
  have hn2 := (compKS_bounds_of_ksb (hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck)).1
  have hn3 := (compKS_bounds_of_ksb (hndlFinishQuadC_ksb (C := hkdfPrfOracle) S b hybridCheck)).1
  dsimp only [hndlHkdfPrfRunRed, hndlHkdfPrfActiveRed, pqHkdfPrfIface] at hc1 hc2 hc3 hn1 hn2 hn3 ⊢
  have hl1 := (compLitW_le_of_constsLe _ hc1).trans
    (Nat.mul_le_mul hn1 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl2 := (compLitW_le_of_constsLe _ hc2).trans
    (Nat.mul_le_mul hn2 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  have hl3 := (compLitW_le_of_constsLe _ hc3).trans
    (Nat.mul_le_mul hn3 (by omega : 2 * bits (hndlMaxConst S b) + 2 ≤ 390))
  exact (Nat.add_le_add (Nat.add_le_add hl1 hl2) hl3).trans (by decide)

private theorem fits_pbytesEq_ioW {w : ℕ} (hWin : RAMWordWindow w) {m k : ℕ+}
    {a b : Bytes} (ha : a.length ≤ 14563) (hb : b.length ≤ 14563) :
    Fits w (opFitsK * w * (pqAtomicOps.ioW (.pbytesEq m k) (a, b) + 1)) := by
  have hio : pqAtomicOps.ioW (.pbytesEq m k) (a, b) ≤ 1000 := by
    change 1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1) + 1 ≤ 1000
    omega
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hopK : opFitsK ≤ 2 ^ 20 := by unfold opFitsK; decide
  unfold Fits
  have hmul : opFitsK * w * (pqAtomicOps.ioW (.pbytesEq m k) (a, b) + 1) ≤ 2 ^ 20 * 192 * 1001 :=
    Nat.mul_le_mul (Nat.mul_le_mul hopK hw192) (by omega)
  have h64 : 2 ^ 20 * 192 * 1001 < 2 ^ 64 := by decide
  omega

private theorem exprFitsW_ePbEq {Γ : List (Ty pqAtomicSig)} {w : ℕ} (hWin : RAMWordWindow w)
    {m k : ℕ+} {a : Expr pqAtomicOps Γ (PB m)} {b : Expr pqAtomicOps Γ (PB k)} {ρ : Env Γ}
    (haF : exprFitsW w sEnc a ρ) (hbF : exprFitsW w sEnc b ρ)
    (haL : (a.eval ρ).length ≤ 14563) (hbL : (b.eval ρ).length ≤ 14563) :
    exprFitsW w sEnc (ePbEq m k a b) ρ :=
  ⟨⟨haF, hbF⟩, trivial, fits_pbytesEq_ioW hWin haL hbL⟩

private theorem exprFitsW_exprRename {w : ℕ} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ξ : ∀ {u}, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) :
    exprFitsW w sEnc (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) ρ' ↔
      exprFitsW w sEnc e ρ := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => simp [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW,
        iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
      try rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval a ξ ρ ρ' hρ]
      try rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval b ξ ρ ρ' hρ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW, iha ξ ρ ρ' hρ]
      try rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval a ξ ρ ρ' hρ]
  | op o a iha =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW, iha ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval a ξ ρ ρ' hρ]
  | ite c a b ihc iha ihb =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW,
        ihc ξ ρ ρ' hρ, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval c ξ ρ ρ' hρ]
  | tset m i a ihm ihi iha =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW,
        ihm ξ ρ ρ' hρ, ihi ξ ρ ρ' hρ, iha ξ ρ ρ' hρ]
  | letE x b ihx ihb =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW, ihx ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval x ξ ρ ρ' hρ]
      exact and_congr_right fun _ => ihb (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)
        (.cons (x.eval ρ) ρ) (.cons (x.eval ρ) ρ') (fun v => by
          cases v <;> simp [Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, hρ])
  | caseOpt e n s ihe ihn ihs =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW, ihe ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ]
      refine and_congr_right fun _ => ?_
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hρ
      | some v =>
          exact ihs (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)
            (.cons v ρ) (.cons v ρ') (fun u => by
              cases u <;> simp [Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, hρ])
  | caseSum e l r ihe ihl ihr =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW, ihe ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ]
      refine and_congr_right fun _ => ?_
      cases e.eval ρ with
      | inl v =>
          exact ihl (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)
            (.cons v ρ) (.cons v ρ') (fun u => by
              cases u <;> simp [Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, hρ])
      | inr v =>
          exact ihr (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)
            (.cons v ρ) (.cons v ρ') (fun u => by
              cases u <;> simp [Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, hρ])
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW, ihl ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval l ξ ρ ρ' hρ]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun x _ => ihq (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)
          (.cons x ρ) (.cons x ρ') (fun u => by
            cases u <;> simp [Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, hρ])
  | foldrB K l z f ihl ihz ihf =>
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprFitsW, ihl ξ ρ ρ' hρ,
        ihz ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval l ξ ρ ρ' hρ,
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval z ξ ρ ρ' hρ]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      have hfe : ∀ b c,
          (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename
            (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen
              (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)) f).eval
            (.cons b (.cons c ρ')) = f.eval (.cons b (.cons c ρ)) := fun b c =>
        Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval f _
          (.cons b (.cons c ρ)) (.cons b (.cons c ρ')) (fun u => by
            cases u with
            | zero => rfl
            | succ u => cases u <;> simp [Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, hρ])
      refine forall_congr' fun j => forall_congr' fun x => imp_congr_right fun _ => ?_
      have hfr : (((l.eval ρ).take K).drop (j + 1)).foldr (fun y acc =>
          (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename
            (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen
              (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)) f).eval
            (.cons y (.cons acc ρ'))) (z.eval ρ) =
          (((l.eval ρ).take K).drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ)))
            (z.eval ρ) := by
        congr 1; funext y acc; exact hfe y acc
      rw [hfr]
      exact ihf _ (.cons x (.cons _ ρ)) (.cons x (.cons _ ρ')) (fun u => by
        cases u with
        | zero => rfl
        | succ u => cases u <;> simp [Computational.Proofs.SignalPqxdh.AtomicLift.liftRen, hρ])

private theorem exprFitsW_wkE {w : ℕ} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (x : u.denote) (ρ : Env Γ) :
    exprFitsW w sEnc (wkE e) (.cons x ρ) ↔ exprFitsW w sEnc e ρ :=
  exprFitsW_exprRename e (fun {_} v => Var.succ v) ρ (.cons x ρ) (fun _ => rfl)

private theorem exprFitsW_ePartnerKeysEq {Γ : List (Ty pqAtomicSig)} {w : ℕ} (hWin : RAMWordWindow w)
    {a b : Expr pqAtomicOps Γ partnerKeysT} {ρ : Env Γ}
    (haF : exprFitsW w sEnc a ρ) (hbF : exprFitsW w sEnc b ρ)
    (haL : ActiveStateBounds.PartnerKeysLenLe 14563 (a.eval ρ))
    (hbL : ActiveStateBounds.PartnerKeysLenLe 14563 (b.eval ρ)) :
    exprFitsW w sEnc (ePartnerKeysEq a b) ρ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := haL
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbL
  refine ⟨exprFitsW_ePbEq hWin haF hbF a1 b1,
    exprFitsW_ePbEq hWin haF hbF a2 b2,
    exprFitsW_ePbEq hWin haF hbF a3 b3,
    ?_,
    exprFitsW_ePbEq hWin haF hbF a5 b5,
    exprFitsW_ePbEq hWin haF hbF a6 b6,
    exprFitsW_ePbEq hWin haF hbF a7 b7⟩
  refine ⟨haF, ?_⟩
  rcases ha4 : (pkOpkP8? a).eval ρ with _ | x
  · exact ⟨hbF, by cases (pkOpkP8? b).eval ρ <;> trivial⟩
  · refine ⟨(exprFitsW_wkE (pkOpkP8? b) x ρ).mpr hbF, ?_⟩
    rw [expr_eval_wkE]
    rcases hb4 : (pkOpkP8? b).eval ρ with _ | y
    · trivial
    · exact exprFitsW_ePbEq hWin trivial trivial (a4 x ha4) (b4 y hb4)

private theorem exprFitsW_eIsHonestUncorrupted {Γ : List (Ty pqAtomicSig)} {S : Setup}
    {b : QueryBudget} {maxChal w : ℕ} (hWin : RAMWordWindow w)
    (hFitOn : Fits w (activeMOn S b))
    {st : Expr pqAtomicOps Γ (hndlStateT S)} {p8 : Expr pqAtomicOps Γ (PB 32)} {ρ : Env Γ}
    (hStF : exprFitsW w sEnc st ρ) (hp8F : exprFitsW w sEnc p8 ρ)
    (hSt : HndlStateInv S b maxChal 14563 (st.eval ρ)) (hp8L : (p8.eval ρ).length ≤ 14563) :
    exprFitsW w sEnc (eIsHonestUncorrupted (activeMId S b) (stPrins st) p8) ρ := by
  have hMId : Fits w (activeMId S b) := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hFitOn
  refine ⟨⟨hMId, hStF, fun x hx => ?_⟩, ?_⟩
  · have hxMem : x ∈ vPrins (st.eval ρ) := List.mem_of_mem_take hx
    exact exprFitsW_ePbEq hWin ((exprFitsW_wkE p8 x ρ).mpr hp8F) trivial
      (by rw [expr_eval_wkE]; exact hp8L) (hSt.prinsWf x hxMem).2.2.2
  · cases (eFindHonestPrin (activeMId S b) (stPrins st) p8).eval ρ <;> trivial

private theorem exprFitsW_eIsSpkRevealed {Γ : List (Ty pqAtomicSig)} {S : Setup}
    {b : QueryBudget} {maxChal w : ℕ} (hWin : RAMWordWindow w)
    (hFitOn : Fits w (activeMOn S b))
    {st : Expr pqAtomicOps Γ (hndlStateT S)} {p8 : Expr pqAtomicOps Γ (PB 32)} {ρ : Env Γ}
    (hStF : exprFitsW w sEnc st ρ) (hp8F : exprFitsW w sEnc p8 ρ)
    (hSt : HndlStateInv S b maxChal 14563 (st.eval ρ)) (hp8L : (p8.eval ρ).length ≤ 14563) :
    exprFitsW w sEnc (eIsSpkRevealed (activeMSpk S b) (stSpks st) p8) ρ := by
  have hMSpk : Fits w (activeMSpk S b) := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hFitOn
  refine ⟨hMSpk, hStF, fun x hx => ?_⟩
  have hxMem : x ∈ vSpks (st.eval ρ) := List.mem_of_mem_take hx
  exact ⟨trivial, exprFitsW_ePbEq hWin ((exprFitsW_wkE p8 x ρ).mpr hp8F) trivial
    (by rw [expr_eval_wkE]; exact hp8L) (hSt.spksWf x hxMem).2.2.2.2.2.1⟩

private theorem exprFitsW_eAllTestedCleanClassicalQuad {S : Setup} {b : QueryBudget}
    {maxChal w : ℕ} (hWin : RAMWordWindow w) (hFitOn : Fits w (activeMOn S b))
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (b' : Bool) :
    exprFitsW w sEnc (eAllTestedCleanClassicalQuad S b (.var .zero))
      (.cons st (.cons (t := .bool) b' .nil)) := by
  have hMSend : Fits w (activeMSend S b) := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hFitOn
  have hMRecv : Fits w (activeMRecv S b) := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hFitOn
  refine ⟨⟨hMSend, trivial, fun s hs => ?_⟩, ?_⟩
  · have hsMem : s ∈ vInitSess st := List.mem_of_mem_take hs
    have hsP := (hSt.initWf s hsMem).1
    refine ⟨trivial, trivial, ?_⟩
    refine ⟨⟨trivial, ?_⟩, trivial, hMRecv, trivial, fun r hr => ?_⟩
    · have h1 := exprFitsW_eIsHonestUncorrupted hWin hFitOn (st := .var .zero)
        (p8 := pkPeerIkP8 (isPKeys (.var (.succ .zero))))
        (ρ := .cons st (.cons s (.cons st (.cons (t := .bool) b' .nil))))
        trivial trivial hSt hsP.2.1
      have h2 := exprFitsW_eIsSpkRevealed hWin hFitOn (st := .var .zero)
        (p8 := pkSpkP8 (isPKeys (.var (.succ .zero))))
        (ρ := .cons st (.cons s (.cons st (.cons (t := .bool) b' .nil))))
        trivial trivial hSt hsP.2.2.1
      refine ⟨h1, ?_⟩
      split_ifs
      · trivial
      · exact ⟨⟨trivial, h2⟩, by split_ifs <;> trivial⟩
    · have hrMem : r ∈ vRespSess st := List.mem_of_mem_take hr
      have hrP := (hSt.respWf r hrMem).1
      exact ⟨exprFitsW_ePartnerKeysEq hWin trivial trivial hsP hrP, trivial, trivial⟩
  · refine ⟨⟨hMSend, trivial, fun s hs => ?_⟩, ?_⟩
    · have hsMem : s ∈ vInitSess st := List.mem_of_mem_take hs
      have hsP := (hSt.initWf s hsMem).1
      refine ⟨trivial, trivial, trivial, trivial, ?_⟩
      have h1 := exprFitsW_eIsHonestUncorrupted hWin hFitOn (st := .var .zero)
        (p8 := pkPeerIkP8 (isPKeys (.var (.succ .zero))))
        (ρ := .cons st (.cons s (.cons st (.cons (t := .bool) b' .nil))))
        trivial trivial hSt hsP.2.1
      have h2 := exprFitsW_eIsSpkRevealed hWin hFitOn (st := .var .zero)
        (p8 := pkSpkP8 (isPKeys (.var (.succ .zero))))
        (ρ := .cons st (.cons s (.cons st (.cons (t := .bool) b' .nil))))
        trivial trivial hSt hsP.2.2.1
      refine ⟨h1, ?_⟩
      split_ifs
      · trivial
      · exact ⟨⟨trivial, h2⟩, by split_ifs <;> trivial⟩
    · refine ⟨hMRecv, trivial, fun r hr => ?_⟩
      have hrMem : r ∈ vRespSess st := List.mem_of_mem_take hr
      have hrP := (hSt.respWf r hrMem).1
      have hSumP : ∀ e ∈ (eInitClassicalSummary S b (.var .zero)).eval
            (.cons st (.cons (t := .bool) b' .nil)),
          ActiveStateBounds.PartnerKeysLenLe 14563 e.1 := by
        intro e he
        simp only [eInitClassicalSummary, Expr.eval, List.mem_map] at he
        obtain ⟨s, hs, rfl⟩ := he
        exact (hSt.initWf s (List.mem_of_mem_take hs)).1
      refine ⟨trivial, trivial, trivial, trivial, ?_⟩
      refine ⟨⟨hMSend, trivial, fun e he => ?_⟩, ?_⟩
      · exact exprFitsW_ePartnerKeysEq hWin trivial trivial (hSumP e (List.mem_of_mem_take he)) hrP
      · split_ifs
        · exact ⟨hMSend, trivial, fun e he =>
            ⟨exprFitsW_ePartnerKeysEq hWin trivial trivial (hSumP e (List.mem_of_mem_take he)) hrP,
              trivial⟩⟩
        · exact ⟨exprFitsW_eIsHonestUncorrupted hWin hFitOn (st := .var .zero)
              (p8 := pkIkAP8 (rsPKeys (.var (.succ .zero)))) trivial trivial hSt hrP.1,
            exprFitsW_eIsSpkRevealed hWin hFitOn (st := .var .zero)
              (p8 := pkSpkP8 (rsPKeys (.var (.succ .zero)))) trivial trivial hSt hrP.2.2.1⟩

theorem hndlKemCcaFinishQuadC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st) (b' : Bool) :
    compFitsW w sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (hndlFinishQuadC (C := kemCcaOracle) S b hybridCheck) (.cons st (.cons b' .nil)) := by
  have hBase := hndlKemCcaFinishC_compFitsW hybridCheck hS hWin hOK hSt b'
  have hOnFit : Fits w (activeMOn S b) := by
    have hq := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.canonSpace_lt_two_pow_w_of_ramWidthOK hOK
    have hfl := stepCostBudgetRAM_decomp_full S b
    have hflS := stepCostBudgetSplitRAM_decomp S b q_off
    unfold Fits activeMOn
    have h1 : b.q_total ≤ Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec.canonSpace S b q_off nIO := by
      unfold Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec.canonSpace
        pqCanonTUnif pqCanonTSplit
      have hm1 : b.q_total + 1 ≤ (b.q_total + 1) * (nIO + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    omega
  cases hybridCheck
  · exact hBase
  · simp only [hndlFinishQuadC, hndlFinishC, compFitsW] at hBase ⊢
    refine ⟨⟨exprFitsW_eAllTestedCleanClassicalQuad hWin hOnFit hSt b', hBase.1.2⟩, ?_⟩
    rw [eAllTestedCleanQuad_eval]
    exact hBase.2

theorem hndlHkdfPrfFinishQuadC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st) (b' : Bool) :
    compFitsW w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (hndlFinishQuadC (C := hkdfPrfOracle) S b hybridCheck) (.cons st (.cons b' .nil)) := by
  have hBase := hndlHkdfPrfFinishC_compFitsW hybridCheck hS hWin hOK hSt b'
  have hOnFit : Fits w (activeMOn S b) := by
    have hq := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.canonSpace_lt_two_pow_w_of_ramWidthOK hOK
    have hfl := stepCostBudgetRAM_decomp_full S b
    have hflS := stepCostBudgetSplitRAM_decomp S b q_off
    unfold Fits activeMOn
    have h1 : b.q_total ≤ Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec.canonSpace S b q_off nIO := by
      unfold Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec.canonSpace
        pqCanonTUnif pqCanonTSplit
      have hm1 : b.q_total + 1 ≤ (b.q_total + 1) * (nIO + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    omega
  cases hybridCheck
  · exact hBase
  · simp only [hndlFinishQuadC, hndlFinishC, compFitsW] at hBase ⊢
    refine ⟨⟨exprFitsW_eAllTestedCleanClassicalQuad hWin hOnFit hSt b', hBase.1.2⟩, ?_⟩
    rw [eAllTestedCleanQuad_eval]
    exact hBase.2

end QuadFinish

/-! ## §2. Direct `CompXB` via `QueriesIn`-Scoped Answer Finiteness -/

section DirectCompXB

private def WireOnlyIn {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (Q : I.Tag → Prop) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun q _ ih => match q with
      | .inl _ => ∀ u, ih u
      | .inr ⟨g, _⟩ => Q g ∧ ∀ y, ih y) oa

private theorem wireOnlyIn_pure {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (a : α) :
    WireOnlyIn I Q (pure a) := by
  simp [WireOnlyIn]

private theorem wireOnlyIn_bind {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α β : Type} {c : OracleComp (unifSpec + wireSpec I) α}
    {k : α → OracleComp (unifSpec + wireSpec I) β}
    (hc : WireOnlyIn I Q c) (hk : ∀ a, WireOnlyIn I Q (k a)) :
    WireOnlyIn I Q (c >>= k) := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind t mx ih =>
      simp only [WireOnlyIn, bind_assoc, OracleComp.construct_query_bind] at hc ⊢
      rcases t with u | ⟨g, x⟩
      · exact fun r => ih r (hc r)
      · exact ⟨hc.1, fun y => ih y (hc.2 y)⟩

private theorem wireOnlyIn_coins {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (p : ProbComp α) :
    WireOnlyIn I Q (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => exact wireOnlyIn_pure _
  | query_bind u mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        Computational.Proofs.WordRAM.Compile.Interface.wireCoins]
      change WireOnlyIn I Q ((liftM ((unifSpec + wireSpec I).query (.inl u)) : OracleComp _ _) >>=
        fun r => simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins I) (mx r))
      simp only [WireOnlyIn, OracleComp.construct_query_bind]
      exact fun r => ih r

private theorem wireOnlyIn_iterM {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (f : α → OracleComp (unifSpec + wireSpec I) α)
    (hf : ∀ a, WireOnlyIn I Q (f a)) :
    ∀ n a, WireOnlyIn I Q (_root_.ReductionDsl.iterM f n a)
  | 0, _ => wireOnlyIn_pure _
  | n + 1, a => wireOnlyIn_bind (hf a) fun a' => wireOnlyIn_iterM f hf n a'

private theorem wireOnlyIn_findML {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool)
    (hp : ∀ a, WireOnlyIn I Q (p a)) :
    ∀ l, WireOnlyIn I Q (_root_.ReductionDsl.findML p l)
  | [] => wireOnlyIn_pure _
  | a :: xs => wireOnlyIn_bind (hp a) fun b => by
      cases b
      · exact wireOnlyIn_findML p hp xs
      · exact wireOnlyIn_pure _

private theorem wireOnlyIn_anyML {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool)
    (hp : ∀ a, WireOnlyIn I Q (p a)) :
    ∀ l, WireOnlyIn I Q (_root_.ReductionDsl.anyML p l)
  | [] => wireOnlyIn_pure _
  | a :: xs => wireOnlyIn_bind (hp a) fun b => by
      cases b
      · exact wireOnlyIn_anyML p hp xs
      · exact wireOnlyIn_pure _

private theorem wireOnlyIn_mapML {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α β : Type} (f : α → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ a, WireOnlyIn I Q (f a)) :
    ∀ l, WireOnlyIn I Q (_root_.ReductionDsl.mapML f l)
  | [] => wireOnlyIn_pure _
  | a :: xs => wireOnlyIn_bind (hf a) fun _ =>
      wireOnlyIn_bind (wireOnlyIn_mapML f hf xs) fun _ => wireOnlyIn_pure _

private theorem wireOnlyIn_consumeFirstML {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool)
    (mk : α → α) (hp : ∀ a, WireOnlyIn I Q (p a)) :
    ∀ l, WireOnlyIn I Q (_root_.ReductionDsl.consumeFirstML p mk l)
  | [] => wireOnlyIn_pure _
  | a :: xs => wireOnlyIn_bind (hp a) fun b => by
      cases b
      · exact wireOnlyIn_bind (wireOnlyIn_consumeFirstML p mk hp xs) fun _ => wireOnlyIn_pure _
      · exact wireOnlyIn_pure _

private theorem wireOnlyIn_foldML {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : I.Tag → Prop} {α β : Type} (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ a acc, WireOnlyIn I Q (f a acc)) :
    ∀ l z, WireOnlyIn I Q (_root_.ReductionDsl.foldML f z l)
  | [], _ => wireOnlyIn_pure _
  | a :: xs, z => wireOnlyIn_bind (hf a z) fun z' => wireOnlyIn_foldML f hf xs z'

private theorem wireOnlyIn_wireEval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (Q : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn Q cm → ∀ ρ, WireOnlyIn I Q (wireEval cm ρ)
  | _, _, .ret _, _, _ => wireOnlyIn_pure _
  | _, _, .bind c k, hQ, ρ =>
      wireOnlyIn_bind (wireOnlyIn_wireEval Q c hQ.1 ρ) fun x => wireOnlyIn_wireEval Q k hQ.2 (.cons x ρ)
  | _, _, .ite b c d, hQ, ρ => by
      dsimp only [wireEval]; split_ifs
      · exact wireOnlyIn_wireEval Q c hQ.1 ρ
      · exact wireOnlyIn_wireEval Q d hQ.2 ρ
  | _, _, .caseOpt e n s, hQ, ρ => by
      dsimp only [wireEval]; cases e.eval ρ
      · exact wireOnlyIn_wireEval Q n hQ.1 ρ
      · exact wireOnlyIn_wireEval Q s hQ.2 _
  | _, _, .caseSum e l r, hQ, ρ => by
      dsimp only [wireEval]; cases e.eval ρ
      · exact wireOnlyIn_wireEval Q l hQ.1 _
      · exact wireOnlyIn_wireEval Q r hQ.2 _
  | _, _, .sample _ _, _, _ => wireOnlyIn_coins _
  | _, _, .query g _, hg, _ => by
      change WireOnlyIn I Q ((liftM ((unifSpec + wireSpec I).query (.inr ⟨g, _⟩)) : OracleComp _ _) >>= pure)
      simp only [WireOnlyIn, OracleComp.construct_query_bind, OracleComp.construct_pure]
      exact ⟨hg, fun _ => trivial⟩
  | _, _, .iter n e body, hB, ρ =>
      wireOnlyIn_iterM _ (fun a => wireOnlyIn_wireEval Q body hB (.cons a ρ)) n (e.eval ρ)
  | _, _, .findM K l p, hp, ρ =>
      wireOnlyIn_findML _ (fun a => wireOnlyIn_wireEval Q p hp (.cons a ρ)) ((l.eval ρ).take K)
  | _, _, .anyM K l p, hp, ρ =>
      wireOnlyIn_anyML _ (fun a => wireOnlyIn_wireEval Q p hp (.cons a ρ)) ((l.eval ρ).take K)
  | _, _, .mapM K l f, hf, ρ =>
      wireOnlyIn_mapML _ (fun a => wireOnlyIn_wireEval Q f hf (.cons a ρ)) ((l.eval ρ).take K)
  | _, _, .consumeFirstM K l p _, hp, ρ =>
      wireOnlyIn_consumeFirstML _ _ (fun a => wireOnlyIn_wireEval Q p hp (.cons a ρ)) ((l.eval ρ).take K)
  | _, _, .foldM K l z f, hf, ρ =>
      wireOnlyIn_foldML _ (fun a acc => wireOnlyIn_wireEval Q f hf (.cons a (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ)

private theorem gsupp_finite_of_wireOnlyIn {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : I.Tag → Prop)
    (hFin : ∀ g, Q g → ∀ x, {y | A g x y}.Finite)
    {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α} (hQ : WireOnlyIn I Q oa) :
    (gsupp I A oa).Finite := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact (Set.finite_singleton a).subset (gsupp_pure_subset A a)
  | query_bind t mx ih =>
      simp only [WireOnlyIn, OracleComp.construct_query_bind] at hQ
      refine Set.Finite.subset ?_ (gsupp_bind_subset A _ _)
      rcases t with n | ⟨g, x⟩
      · exact Set.Finite.biUnion
          ((Set.finite_univ (α := Fin (n + 1))).subset (Set.subset_univ _))
          fun u _ => ih u (hQ u)
      · exact Set.Finite.biUnion
          ((hFin g hQ.1 x).subset (gsupp_query_inr_subset A g x))
          fun y _ => ih y (hQ.2 y)

private theorem bdd_iter_loc {α : Type} (n : Nat) (U : Nat → Set α) (g : α → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < n, ∃ a ∈ U k, v = g a} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ => (hU k).image g) |>.mono ?_
  rintro v ⟨k, hk, a, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩

private theorem bdd_fold_loc {α β : Type} (K : Nat) (L : List α) (U : Nat → Set β) (g : α → β → Nat)
    (hU : ∀ k, (U k).Finite) :
    BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)) |>.mono ?_
  rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

/-- **Direct `QueriesIn`-scoped `CompXB`:** whenever every queried tag in `cm` has finitely many
`A`-accepted answers, `CompXB A E EC cm (exactX A E EC cm)` holds directly (no `GsuppFiniteAll`
needed on unused tags!). -/
theorem compXB_exactX_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (Q : I.Tag → Prop) (hFin : ∀ g, Q g → ∀ x, {y | A g x y}.Finite) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn Q cm → CompXB A E EC cm (exactX A E EC cm)
  | _, _, .ret e, _ => .ret e _ fun _ => le_rfl
  | _, _, .bind c k, hQ =>
      .bind c k _ _ _ (compXB_exactX_of_queriesIn A E EC Q hFin c hQ.1)
        (compXB_exactX_of_queriesIn A E EC Q hFin k hQ.2) fun ρ =>
        ⟨Nat.le_add_right _ _, fun x hx => by
          simp only [exactX]
          have hF := gsupp_finite_of_wireOnlyIn A Q hFin (wireOnlyIn_wireEval Q c hQ.1 ρ)
          exact Nat.add_le_add_left
            (le_csSup ((hF.image (fun x => exactX A E EC k (.cons x ρ))).bddAbove) ⟨x, hx, rfl⟩) _⟩
  | _, _, .ite b c d, hQ =>
      .ite b c d _ _ _ (compXB_exactX_of_queriesIn A E EC Q hFin c hQ.1)
        (compXB_exactX_of_queriesIn A E EC Q hFin d hQ.2) fun _ => le_rfl
  | _, _, .caseOpt e n s, hQ =>
      .caseOpt e n s _ _ _ (compXB_exactX_of_queriesIn A E EC Q hFin n hQ.1)
        (compXB_exactX_of_queriesIn A E EC Q hFin s hQ.2) fun _ => le_rfl
  | _, _, .caseSum e l r, hQ =>
      .caseSum e l r _ _ _ (compXB_exactX_of_queriesIn A E EC Q hFin l hQ.1)
        (compXB_exactX_of_queriesIn A E EC Q hFin r hQ.2) fun _ => le_rfl
  | _, _, .sample s e, _ => .sample s e _ fun _ => le_rfl
  | _, _, .query g e, _ => .query g e _ fun _ => le_rfl
  | _, _, .iter n e body, hB =>
      .iter n e body _ _ _ (compXB_exactX_of_queriesIn A E EC Q hFin body hB)
        (fun ρ k hk a ha =>
          le_csSup (bdd_iter_loc n _ _ fun j =>
            gsupp_finite_of_wireOnlyIn A Q hFin
              (wireOnlyIn_iterM _ (fun v => wireOnlyIn_wireEval Q body hB (.cons v ρ)) j (e.eval ρ)))
            ⟨k, hk, a, ha, rfl⟩)
        fun _ => le_rfl
  | _, _, .findM K l p, hp =>
      .findM K l p _ _ (compXB_exactX_of_queriesIn A E EC Q hFin p hp) fun _ => le_rfl
  | _, _, .anyM K l p, hp =>
      .anyM K l p _ _ (compXB_exactX_of_queriesIn A E EC Q hFin p hp) fun _ => le_rfl
  | _, _, .mapM K l f, hf =>
      .mapM K l f _ _ (compXB_exactX_of_queriesIn A E EC Q hFin f hf) fun _ => le_rfl
  | _, _, .consumeFirstM K l p mk, hp =>
      .consumeFirstM K l p mk _ _ (compXB_exactX_of_queriesIn A E EC Q hFin p hp) fun _ => le_rfl
  | _, _, .foldM K l z f, hf =>
      .foldM K l z f _ _ _ (compXB_exactX_of_queriesIn A E EC Q hFin f hf)
        (fun ρ k hk x hx acc ha =>
          le_csSup (bdd_fold_loc K _ _ _ fun j =>
            gsupp_finite_of_wireOnlyIn A Q hFin
              (wireOnlyIn_foldML _ (fun u v => wireOnlyIn_wireEval Q f hf (.cons u (.cons v ρ)))
                ((l.eval ρ).take j) (z.eval ρ)))
            ⟨k, hk, x, hx, acc, ha, rfl⟩)
        fun _ => le_rfl

theorem hndlKemCcaNativeAns_finite_on_tag (w : ℕ) (hw0 : 0 < w) (cap : ℕ)
    (g : (reSampI pqKemCcaIface (pqBaseSampFn w hw0)).Tag)
    (hg : HndlKemCcaQueryTag tightWidths g) (x : (pqKemCcaIface.dom g).denote) :
    {y | hndlKemCcaNativeAns cap g x y}.Finite := by
  rcases g with (t | fm) | ⟨⟩
  · exact nativeAnsA_finite (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)) cap (.inl (.inl t)) x
  · exact hg.elim
  · exact nativeAnsA_finite (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)) cap (.inr ()) x

theorem hndlHkdfPrfNativeAns_finite_on_tag (w : ℕ) (hw0 : 0 < w) (cap : ℕ)
    (g : (reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)).Tag)
    (hg : HndlHkdfPrfQueryTag tightWidths g) (x : (pqHkdfPrfIface.dom g).denote) :
    {y | hndlHkdfPrfNativeAns cap g x y}.Finite := by
  rcases g with (t | fm) | c
  · exact nativeAnsA_finite (ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)) cap (.inl (.inl t)) x
  · exact hg.elim
  · exact nativeAnsA_finite (ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)) cap (.inr c) x

theorem hndlKemCcaRunRed_compXB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w cap : ℕ} (hw0 : 0 < w)
    (EC : ExtCodeC pqAtomicOps (reSampI pqKemCcaIface (pqBaseSampFn w hw0))) :
    let I' := reSampI pqKemCcaIface (pqBaseSampFn w hw0)
    let A : AnsPred I' := hndlKemCcaNativeAns cap
    let R := reSampR (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
    CompXB A (pqEMF w) EC R.init (exactX A (pqEMF w) EC R.init) ∧
    CompXB A (pqEMF w) EC R.handle (exactX A (pqEMF w) EC R.handle) ∧
    CompXB A (pqEMF w) EC R.finish (exactX A (pqEMF w) EC R.finish) := by
  intro I' A R
  have hQ := hndlKemCcaRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck
  have h1 : QueriesIn (I := I') (HndlKemCcaQueryTag tightWidths) R.init :=
    (queriesIn_reSampC (I := pqKemCcaIface) (pqBaseSampFn w hw0)
      (HndlKemCcaQueryTag tightWidths) _).mpr hQ.init
  have h2 : QueriesIn (I := I') (HndlKemCcaQueryTag tightWidths) R.handle :=
    (queriesIn_reSampC (I := pqKemCcaIface) (pqBaseSampFn w hw0)
      (HndlKemCcaQueryTag tightWidths) _).mpr hQ.handle
  have h3 : QueriesIn (I := I') (HndlKemCcaQueryTag tightWidths) R.finish :=
    (queriesIn_reSampC (I := pqKemCcaIface) (pqBaseSampFn w hw0)
      (HndlKemCcaQueryTag tightWidths) _).mpr hQ.finish
  exact ⟨compXB_exactX_of_queriesIn A (pqEMF w) EC (HndlKemCcaQueryTag tightWidths)
      (hndlKemCcaNativeAns_finite_on_tag w hw0 cap) R.init h1,
    compXB_exactX_of_queriesIn A (pqEMF w) EC (HndlKemCcaQueryTag tightWidths)
      (hndlKemCcaNativeAns_finite_on_tag w hw0 cap) R.handle h2,
    compXB_exactX_of_queriesIn A (pqEMF w) EC (HndlKemCcaQueryTag tightWidths)
      (hndlKemCcaNativeAns_finite_on_tag w hw0 cap) R.finish h3⟩

theorem hndlHkdfPrfRunRed_compXB (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w cap : ℕ} (hw0 : 0 < w)
    (EC : ExtCodeC pqAtomicOps (reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))) :
    let I' := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)
    let A : AnsPred I' := hndlHkdfPrfNativeAns cap
    let R := reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
    CompXB A (pqEMF w) EC R.init (exactX A (pqEMF w) EC R.init) ∧
    CompXB A (pqEMF w) EC R.handle (exactX A (pqEMF w) EC R.handle) ∧
    CompXB A (pqEMF w) EC R.finish (exactX A (pqEMF w) EC R.finish) := by
  intro I' A R
  have hQ := hndlHkdfPrfRunRed_hndlQueryTag S b roMode allowRevealDh hybridCheck
  have h1 : QueriesIn (I := I') (HndlHkdfPrfQueryTag tightWidths) R.init :=
    (queriesIn_reSampC (I := pqHkdfPrfIface) (pqBaseSampFn w hw0)
      (HndlHkdfPrfQueryTag tightWidths) _).mpr hQ.init
  have h2 : QueriesIn (I := I') (HndlHkdfPrfQueryTag tightWidths) R.handle :=
    (queriesIn_reSampC (I := pqHkdfPrfIface) (pqBaseSampFn w hw0)
      (HndlHkdfPrfQueryTag tightWidths) _).mpr hQ.handle
  have h3 : QueriesIn (I := I') (HndlHkdfPrfQueryTag tightWidths) R.finish :=
    (queriesIn_reSampC (I := pqHkdfPrfIface) (pqBaseSampFn w hw0)
      (HndlHkdfPrfQueryTag tightWidths) _).mpr hQ.finish
  exact ⟨compXB_exactX_of_queriesIn A (pqEMF w) EC (HndlHkdfPrfQueryTag tightWidths)
      (hndlHkdfPrfNativeAns_finite_on_tag w hw0 cap) R.init h1,
    compXB_exactX_of_queriesIn A (pqEMF w) EC (HndlHkdfPrfQueryTag tightWidths)
      (hndlHkdfPrfNativeAns_finite_on_tag w hw0 cap) R.handle h2,
    compXB_exactX_of_queriesIn A (pqEMF w) EC (HndlHkdfPrfQueryTag tightWidths)
      (hndlHkdfPrfNativeAns_finite_on_tag w hw0 cap) R.finish h3⟩

end DirectCompXB

/-! ## §3. Uniform `Comp.cost` & `.roQuery` `costAtS` Bounds -/

section CostBounds

private theorem bits_le_succ_self (n : ℕ) : bits n ≤ n + 1 :=
  Nat.add_le_add_right (Nat.log_le_self 2 n) 1

private theorem pqOp_cost_eq {Γ : List (Ty pqAtomicSig)} (o : AtomicPureOp)
    (e : Expr pqAtomicOps Γ (o.dom 0 Empty)) :
    (pqOp o e).cost = e.cost + o.cost 0 := rfl

private theorem expr_cost_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e).cost = e.cost := by
  induction e generalizing Δ <;>
    simp [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, Expr.cost, *]

private theorem comp_cost_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps I Γ t) :
    (compRename ξ c).cost = c.cost := by
  induction c generalizing Δ with
  | ret e => simp only [compRename, Comp.cost, expr_cost_rename]
  | bind c k ihc ihk => simp only [compRename, Comp.cost, ihc, ihk]
  | ite b c d ihc ihd => simp only [compRename, Comp.cost, expr_cost_rename, ihc, ihd]
  | caseOpt e n s ihn ihs => simp only [compRename, Comp.cost, expr_cost_rename, ihn, ihs]
  | caseSum e l r ihl ihr => simp only [compRename, Comp.cost, expr_cost_rename, ihl, ihr]
  | sample s e => simp only [compRename, Comp.cost, expr_cost_rename]
  | query g e => simp only [compRename, Comp.cost, expr_cost_rename]
  | iter n e body ih => simp only [compRename, Comp.cost, expr_cost_rename, ih]
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
      simp only [compRename, Comp.cost, expr_cost_rename, ih]
  | consumeFirstM K l p mk ih => simp only [compRename, Comp.cost, expr_cost_rename, ih]
  | foldM K l z f ih => simp only [compRename, Comp.cost, expr_cost_rename, ih]

theorem hndlKemCcaClampedInitC_cost_le (S : Setup) (b : QueryBudget) :
    (hndlKemCcaClampedInitC S b).cost ≤ 3 * activeMOn S b + 5000 := by
  have hB1 : bits (max (activeMSpk S b) 1) ≤ activeMOn S b + 2 := by
    have h1 := bits_le_succ_self (max (activeMSpk S b) 1)
    have h2 : activeMSpk S b ≤ activeMOn S b := Nat.min_le_left _ _
    omega
  have hB2 : bits (max (activeMSend S b) 1) ≤ activeMOn S b + 2 := by
    have h1 := bits_le_succ_self (max (activeMSend S b) 1)
    have h2 : activeMSend S b ≤ activeMOn S b := Nat.min_le_left _ _
    omega
  have hB3 : bits (hndlKemDecQueryBudget S b) ≤ activeMOn S b + 1 := by
    have h1 := bits_le_succ_self (hndlKemDecQueryBudget S b)
    have h2 : hndlKemDecQueryBudget S b ≤ activeMOn S b := Nat.min_le_left _ _
    omega
  simp only [hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex, hv, ePbLen, eEmptyPb,
    pqOp_cost_eq, mkState, kyberPkLen, kyberCtLen,
    Comp.cost, Expr.cost, AtomicPureOp.cost, pqKemCcaIface, pqAuthChalIface,
    _root_.ReductionDsl.pqAtomicSamplers, _root_.ReductionDsl.atomicBaseSamplers,
    _root_.ReductionDsl.unifSamplers, List.length_nil]
  have hBits32 : bits 32 = 6 := by decide
  have hBits1568 : bits 1568 = 11 := by decide
  have hBits0 : bits 0 = 1 := by decide
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hp1568 : ((1568 : ℕ+) : ℕ) = 1568 := rfl
  simp only [hp32, hp1568, hBits32, hBits1568, hBits0]
  omega

theorem hndlHkdfPrfInitC_cost_le (S : Setup) (b : QueryBudget) :
    (hndlHkdfPrfInitC S b).cost ≤ 3 * activeMOn S b + 5000 := by
  have hB1 : bits (max (activeMSpk S b) 1) ≤ activeMOn S b + 2 := by
    have h1 := bits_le_succ_self (max (activeMSpk S b) 1)
    have h2 : activeMSpk S b ≤ activeMOn S b := Nat.min_le_left _ _
    omega
  have hB2 : bits (max (activeMSend S b) 1) ≤ activeMOn S b + 2 := by
    have h1 := bits_le_succ_self (max (activeMSend S b) 1)
    have h2 : activeMSend S b ≤ activeMOn S b := Nat.min_le_left _ _
    omega
  have hB3 : bits (hndlHkdfPrfQueryBudget S b) ≤ activeMOn S b + 2 := by
    have h1 := bits_le_succ_self (hndlHkdfPrfQueryBudget S b)
    have h2 : hndlHkdfPrfQueryBudget S b ≤ activeMOn S b + 1 := by
      unfold hndlHkdfPrfQueryBudget activeMOn; omega
    omega
  simp only [hndlHkdfPrfInitC, bindV, sampBool, sampIndex, hv, eEmptyPb, pqOp_cost_eq, mkState,
    Comp.cost, Expr.cost, AtomicPureOp.cost, pqHkdfPrfIface, pqAuthChalIface,
    _root_.ReductionDsl.pqAtomicSamplers, _root_.ReductionDsl.atomicBaseSamplers,
    _root_.ReductionDsl.unifSamplers, List.length_nil]
  have hBits0 : bits 0 = 1 := by decide
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hp1568 : ((1568 : ℕ+) : ℕ) = 1568 := rfl
  simp only [hp32, hp1568, hBits0]
  omega

/-! ### 3.0. Syntactic Polynomial `Comp.cost` Decider & `CompLoopLe` -/

/-- Structural predicate: every loop bound in `e` is `≤ M`. Reused in `ActiveExactX`. -/
@[expose] def exprLoopLe {S : Sig} {O : Ops S} (M : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopLe M a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopLe M a ∧ exprLoopLe M b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K ≤ M ∧ exprLoopLe M a ∧ exprLoopLe M b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprLoopLe M a ∧ exprLoopLe M b ∧ exprLoopLe M c
  | _, _, .foldrB K a b c =>
      K ≤ M ∧ exprLoopLe M a ∧ exprLoopLe M b ∧ exprLoopLe M c

/-- Structural predicate: every loop bound in `c` is `≤ M`. Reused in `ActiveExactX`. -/
@[expose] def compLoopLe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (M : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLoopLe M e
  | _, _, .bind c k => compLoopLe M c ∧ compLoopLe M k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprLoopLe M b ∧ compLoopLe M c ∧ compLoopLe M d
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      K ≤ M ∧ exprLoopLe M e ∧ compLoopLe M body
  | _, _, .consumeFirstM K l p mk =>
      K ≤ M ∧ exprLoopLe M l ∧ compLoopLe M p ∧ exprLoopLe M mk
  | _, _, .foldM K l z f =>
      K ≤ M ∧ exprLoopLe M l ∧ exprLoopLe M z ∧ compLoopLe M f

private def exprLoopFree {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopFree a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopFree a && exprLoopFree b
  | _, _, .appendL _ _ _ | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _
  | _, _, .foldrB _ _ _ _ => false
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprLoopFree a && exprLoopFree b && exprLoopFree c

private def compLoopFree {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLoopFree e
  | _, _, .bind c k => compLoopFree c && compLoopFree k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprLoopFree b && compLoopFree c && compLoopFree d
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => false

private theorem exprLoopLe_of_loopFree {S : Sig} {O : Ops S} {M : ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : exprLoopFree e = true) :
    exprLoopLe M e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | tget _ _ iha ihb =>
      simp only [exprLoopFree, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | appendL _ _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      simp [exprLoopFree] at h
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | tset _ _ _ iha ihb ihc =>
      simp only [exprLoopFree, Bool.and_eq_true] at h; exact ⟨iha h.1.1, ihb h.1.2, ihc h.2⟩

private theorem compLoopLe_of_loopFree {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {M : ℕ} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (h : compLoopFree c = true) : compLoopLe M c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact exprLoopLe_of_loopFree _ h
  | bind _ _ ihc ihk => simp only [compLoopFree, Bool.and_eq_true] at h; exact ⟨ihc h.1, ihk h.2⟩
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      simp only [compLoopFree, Bool.and_eq_true] at h
      exact ⟨exprLoopLe_of_loopFree _ h.1.1, ihc h.1.2, ihd h.2⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      simp [compLoopFree] at h

private theorem exprLoopLe_rename (M : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    exprLoopLe M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) ↔ exprLoopLe M e := by
  induction e generalizing Δ <;>
    simp [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprLoopLe, *]

private theorem compLoopLe_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (M : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps I Γ t) :
    compLoopLe M (compRename ξ c) ↔ compLoopLe M c := by
  induction c generalizing Δ <;> simp [compRename, compLoopLe, exprLoopLe_rename, *]

private theorem compLoopLe_dispatchKeyIndQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (M : ℕ) (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (hq : exprLoopLe M qE)
    (h1 : compLoopLe M a1) (h2 : compLoopLe M a2) (h3 : compLoopLe M a3) (h4 : compLoopLe M a4)
    (h5 : compLoopLe M a5) (h6 : compLoopLe M a6) (h7 : compLoopLe M a7) (h8 : compLoopLe M a8)
    (h9 : compLoopLe M a9) (h10 : compLoopLe M a10) (h11 : compLoopLe M a11)
    (h12 : compLoopLe M a12) (h13 : compLoopLe M a13) (h14 : compLoopLe M a14) :
    compLoopLe M (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) := by
  simp only [dispatchKeyIndQ, compLoopLe, exprLoopLe, Expr.v0, compLoopLe_rename]
  exact ⟨hq, h1, trivial, h2, trivial, h3, trivial, h4, trivial, h5, trivial, h6, trivial, h7,
    trivial, h8, trivial, h9, trivial, h10, trivial, h11, trivial, h12, trivial, h13, h14⟩

private def compNoIndex {C : ChallengerOracle} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → Bool
  | _, _, .ret _ | _, _, .query _ _ => true
  | _, _, .sample s _ => match s with | .index _ => false | _ => true
  | _, _, .bind c k => compNoIndex c && compNoIndex k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      compNoIndex c && compNoIndex d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compNoIndex b

private def exprNoNatLit {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat _ | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ => false
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .op _ a | _, _, .len a | _, _, .tconst a => exprNoNatLit a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      exprNoNatLit a && exprNoNatLit b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => exprNoNatLit a && exprNoNatLit b && exprNoNatLit c

private def compNoNatLit {C : ChallengerOracle} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => exprNoNatLit e
  | _, _, .sample s e => exprNoNatLit e && match s with | .index _ => false | _ => true
  | _, _, .bind c k => compNoNatLit c && compNoNatLit k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprNoNatLit b && compNoNatLit c && compNoNatLit d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      exprNoNatLit e && compNoNatLit b
  | _, _, .consumeFirstM _ l p mk => exprNoNatLit l && compNoNatLit p && exprNoNatLit mk
  | _, _, .foldM _ l z f => exprNoNatLit l && exprNoNatLit z && compNoNatLit f

/-- Degree-2 cost polynomial `q * M^2 + l * M + c` (with `ok = true` when degree ≤ 2). -/
private structure CostPoly where
  q : ℕ
  l : ℕ
  c : ℕ
  ok : Bool := true

private def CostPoly.eval (M : ℕ) (p : CostPoly) : ℕ :=
  p.q * (M * M) + p.l * M + p.c

private def CostPoly.add (a b : CostPoly) : CostPoly :=
  ⟨a.q + b.q, a.l + b.l, a.c + b.c, a.ok && b.ok⟩

private def CostPoly.max (a b : CostPoly) : CostPoly :=
  ⟨Nat.max a.q b.q, Nat.max a.l b.l, Nat.max a.c b.c, a.ok && b.ok⟩

private def CostPoly.addC (a : CostPoly) (k : ℕ) : CostPoly :=
  ⟨a.q, a.l, a.c + k, a.ok⟩

private def CostPoly.mulM (a : CostPoly) : CostPoly :=
  ⟨a.l, a.c, 0, a.ok && decide (a.q = 0)⟩

private def CostPoly.check (Q L Cst : ℕ) (p : CostPoly) : Bool :=
  p.ok && decide (p.q ≤ Q) && decide (p.l ≤ L) && decide (p.c ≤ Cst)

private theorem CostPoly.eval_add (M : ℕ) (a b : CostPoly) :
    (a.add b).eval M = a.eval M + b.eval M := by
  dsimp only [CostPoly.eval, CostPoly.add]; ring

private theorem CostPoly.eval_addC (M : ℕ) (a : CostPoly) (k : ℕ) :
    (a.addC k).eval M = a.eval M + k := by
  dsimp only [CostPoly.eval, CostPoly.addC]; omega

private theorem CostPoly.eval_max_ge (M : ℕ) (a b : CostPoly) :
    Nat.max (a.eval M) (b.eval M) ≤ (a.max b).eval M := by
  dsimp only [CostPoly.eval, CostPoly.max]
  refine max_le ?_ ?_
  · exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
      (Nat.le_max_left _ _)
  · exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
        (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
      (Nat.le_max_right _ _)

private theorem CostPoly.eval_mulM_ge {M K : ℕ} {a : CostPoly}
    (hq : a.q = 0) (hK : K ≤ M) : K * a.eval M ≤ a.mulM.eval M := by
  dsimp only [CostPoly.eval, CostPoly.mulM]
  rw [hq, Nat.zero_mul, Nat.zero_add]
  have h1 : K * (a.l * M + a.c) ≤ M * (a.l * M + a.c) := Nat.mul_le_mul_right _ hK
  have h2 : M * (a.l * M + a.c) = a.l * (M * M) + a.c * M + 0 := by ring
  omega

private theorem CostPoly.ok_add {a b : CostPoly} : (a.add b).ok = (a.ok && b.ok) := rfl
private theorem CostPoly.ok_addC {a : CostPoly} {k : ℕ} : (a.addC k).ok = a.ok := rfl
private theorem CostPoly.ok_max {a b : CostPoly} : (a.max b).ok = (a.ok && b.ok) := rfl
private theorem CostPoly.ok_mulM {a : CostPoly} : (a.mulM).ok = (a.ok && decide (a.q = 0)) := rfl
private theorem CostPoly.q_addC {a : CostPoly} {k : ℕ} : (a.addC k).q = a.q := rfl

private def exprCostPoly (B : ℕ) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → CostPoly
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => ⟨0, 0, 1, true⟩
  | _, _, .nat _ => ⟨0, 0, B, true⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => (exprCostPoly B a).addC B
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => (exprCostPoly B a).addC 1
  | _, _, .op o a => (exprCostPoly B a).addC (o.cost 0)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b =>
      ((exprCostPoly B a).add (exprCostPoly B b)).addC 1
  | _, _, .tget a b => ((exprCostPoly B a).add (exprCostPoly B b)).addC 64
  | _, _, .tset a b c => (((exprCostPoly B a).add (exprCostPoly B b)).add (exprCostPoly B c)).addC 128
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      ((exprCostPoly B c).add ((exprCostPoly B a).max (exprCostPoly B b))).addC 1
  | _, _, .appendL _ a b => (((exprCostPoly B a).add (exprCostPoly B b)).add ⟨0, 1, 1, true⟩)
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      ((exprCostPoly B l).add (((exprCostPoly B p).addC 1).mulM)).addC 1
  | _, _, .foldrB _ l z f =>
      (((exprCostPoly B l).add (exprCostPoly B z)).add (((exprCostPoly B f).addC 1).mulM)).addC 1

private def compCostPoly {C : ChallengerOracle} (B : ℕ) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → CostPoly
  | _, _, .ret e => (exprCostPoly B e).addC 1
  | _, _, .bind c k => ((compCostPoly B c).add (compCostPoly B k)).addC 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ((exprCostPoly B b).add ((compCostPoly B c).max (compCostPoly B d))).addC 1
  | _, _, .sample s e =>
      let sc := match s with
        | .bool => 1
        | .index _ => B + 1
        | .base b => _root_.ReductionDsl.pqAtomicSamplers.sCost (.base b)
      (exprCostPoly B e).addC sc
  | _, _, .query g e => (exprCostPoly B e).addC ((pqAuthChalIface C).qCost g)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      ((exprCostPoly B e).add (((compCostPoly B b).addC 1).mulM)).addC 1
  | _, _, .consumeFirstM _ l p mk =>
      ((exprCostPoly B l).add ((((compCostPoly B p).add (exprCostPoly B mk)).addC 1).mulM)).addC 1
  | _, _, .foldM _ l z f =>
      (((exprCostPoly B l).add (exprCostPoly B z)).add (((compCostPoly B f).addC 1).mulM)).addC 1

private theorem exprCostPoly_rename (B : ℕ) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    exprCostPoly B (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
      exprCostPoly B e := by
  induction e generalizing Δ <;>
    simp [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprCostPoly, *]

private theorem compCostPoly_rename {C : ChallengerOracle} (B : ℕ)
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t) :
    compCostPoly B (compRename ξ c) = compCostPoly B c := by
  induction c generalizing Δ with
  | sample s e => cases s <;> simp [compRename, compCostPoly, exprCostPoly_rename]
  | _ => simp [compRename, compCostPoly, exprCostPoly_rename, *]

private theorem expr_cost_le_costPoly {B K M : ℕ} (hB : bits K ≤ B)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
    (hC : exprNoNatLit e = true ∨ exprConstsLe K e) (hL : exprLoopLe M e)
    (hOk : (exprCostPoly B e).ok = true) :
    e.cost ≤ (exprCostPoly B e).eval M := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp [Expr.cost, exprCostPoly, CostPoly.eval]
  | nat k =>
      rcases hC with hN | hK
      · simp [exprNoNatLit] at hN
      · have := (_root_.ReductionDsl.bits_mono hK).trans hB
        simp only [Expr.cost, exprCostPoly, CostPoly.eval]; omega
  | mulK k a ih | divK k a ih | modK k a ih =>
      rcases hC with hN | hK
      · simp [exprNoNatLit] at hN
      · have hk := (_root_.ReductionDsl.bits_mono hK.1).trans hB
        have ha := ih (.inr hK.2) hL hOk
        simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC]; omega
  | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      have ha := ih hC hL hOk
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC]; omega
  | op o a ih =>
      have ha := ih hC hL hOk
      change a.cost + o.cost 0 ≤ _
      simp only [exprCostPoly, CostPoly.eval_addC]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | letE a b iha ihb | cons a b iha ihb | take a b iha ihb =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, Bool.and_eq_true] at hOk
      have hCa : exprNoNatLit a = true ∨ exprConstsLe K a := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1
        · exact .inr hK.1
      have hCb : exprNoNatLit b = true ∨ exprConstsLe K b := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr hK.2
      have ha := iha hCa hL.1 hOk.1; have hb := ihb hCb hL.2 hOk.2
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | tget a b iha ihb =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, Bool.and_eq_true] at hOk
      have hCa : exprNoNatLit a = true ∨ exprConstsLe K a := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1
        · exact .inr hK.1
      have hCb : exprNoNatLit b = true ∨ exprConstsLe K b := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr hK.2
      have ha := iha hCa hL.1 hOk.1; have hb := ihb hCb hL.2 hOk.2
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | tset a b c iha ihb ihc =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, Bool.and_eq_true] at hOk
      have hCa : exprNoNatLit a = true ∨ exprConstsLe K a := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.1
        · exact .inr hK.1
      have hCb : exprNoNatLit b = true ∨ exprConstsLe K b := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.2
        · exact .inr hK.2.1
      have hCc : exprNoNatLit c = true ∨ exprConstsLe K c := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr hK.2.2
      have ha := iha hCa hL.1 hOk.1.1; have hb := ihb hCb hL.2.1 hOk.1.2
      have hc := ihc hCc hL.2.2 hOk.2
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_max,
        Bool.and_eq_true] at hOk
      have hCc : exprNoNatLit c = true ∨ exprConstsLe K c := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.1
        · exact .inr hK.1
      have hCa : exprNoNatLit a = true ∨ exprConstsLe K a := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.2
        · exact .inr hK.2.1
      have hCb : exprNoNatLit b = true ∨ exprConstsLe K b := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr hK.2.2
      have hc := ihc hCc hL.1 hOk.1
      have ha := iha hCa hL.2.1 hOk.2.1
      have hb := ihb hCb hL.2.2 hOk.2.2
      have hm := (max_le_max ha hb).trans (CostPoly.eval_max_ge M _ _)
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | appendL k a b iha ihb =>
      simp only [exprCostPoly, CostPoly.ok_add, Bool.and_eq_true] at hOk
      have hCa : exprNoNatLit a = true ∨ exprConstsLe K a := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1
        · exact .inr hK.2.1
      have hCb : exprNoNatLit b = true ∨ exprConstsLe K b := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr hK.2.2
      have ha := iha hCa hL.2.1 hOk.1.1; have hb := ihb hCb hL.2.2 hOk.1.2
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_add]
      have hk := hL.1
      have he1 : CostPoly.eval M ⟨0, 1, 1, true⟩ = M + 1 := by simp [CostPoly.eval]
      rw [he1]; omega
  | findB k l p ihl ihp | anyB k l p ihl ihp | mapB k l p ihl ihp =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_mulM,
        Bool.and_eq_true, decide_eq_true_eq] at hOk
      have hCl : exprNoNatLit l = true ∨ exprConstsLe K l := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1
        · exact .inr hK.2.1
      have hCp : exprNoNatLit p = true ∨ exprConstsLe K p := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr hK.2.2
      have hl := ihl hCl hL.2.1 hOk.1
      have hp := ihp hCp hL.2.2 hOk.2.1
      have hmul : k * (p.cost + 1) ≤ ((exprCostPoly B p).addC 1).mulM.eval M :=
        (Nat.mul_le_mul_left k (by rw [CostPoly.eval_addC]; omega)).trans
          (CostPoly.eval_mulM_ge hOk.2.2 hL.1)
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | foldrB k l z f ihl ihz ihf =>
      simp only [exprCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_mulM,
        Bool.and_eq_true, decide_eq_true_eq] at hOk
      have hCl : exprNoNatLit l = true ∨ exprConstsLe K l := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.1
        · exact .inr hK.2.1
      have hCz : exprNoNatLit z = true ∨ exprConstsLe K z := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.2
        · exact .inr hK.2.2.1
      have hCf : exprNoNatLit f = true ∨ exprConstsLe K f := by
        rcases hC with hN | hK
        · simp only [exprNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr hK.2.2.2
      have hl := ihl hCl hL.2.1 hOk.1.1
      have hz := ihz hCz hL.2.2.1 hOk.1.2
      have hf := ihf hCf hL.2.2.2 hOk.2.1
      have hmul : k * (f.cost + 1) ≤ ((exprCostPoly B f).addC 1).mulM.eval M :=
        (Nat.mul_le_mul_left k (by rw [CostPoly.eval_addC]; omega)).trans
          (CostPoly.eval_mulM_ge hOk.2.2 hL.1)
      simp only [Expr.cost, exprCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega

private theorem comp_cost_le_costPoly {C : ChallengerOracle} {B K M : ℕ} (hB : bits K ≤ B)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (hC : compNoNatLit c = true ∨ (compConstsLe K c ∧ compNoIndex c = true))
    (hL : compLoopLe M c) (hOk : (compCostPoly B c).ok = true) :
    c.cost ≤ (compCostPoly B c).eval M := by
  induction c with
  | ret e =>
      have hCe : exprNoNatLit e = true ∨ exprConstsLe K e := by
        rcases hC with hN | hK
        · exact .inl hN
        · exact .inr hK.1
      have he := expr_cost_le_costPoly hB e hCe hL hOk
      simp only [Comp.cost, compCostPoly, CostPoly.eval_addC]; omega
  | query g e =>
      have hCe : exprNoNatLit e = true ∨ exprConstsLe K e := by
        rcases hC with hN | hK
        · exact .inl hN
        · exact .inr hK.1
      have he := expr_cost_le_costPoly hB e hCe hL hOk
      simp only [Comp.cost, compCostPoly, CostPoly.eval_addC]; omega
  | sample s e =>
      have hCe : exprNoNatLit e = true ∨ exprConstsLe K e := by
        rcases hC with hN | hK
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1
        · exact .inr hK.1
      have he := expr_cost_le_costPoly hB e hCe hL hOk
      cases s with
      | bool =>
          simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, pqAuthChalIface,
            _root_.ReductionDsl.pqAtomicSamplers, _root_.ReductionDsl.atomicBaseSamplers,
            _root_.ReductionDsl.unifSamplers]; omega
      | index n =>
          rcases hC with hN | ⟨-, hI⟩
          · simp [compNoNatLit] at hN
          · simp [compNoIndex] at hI
      | base b =>
          simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, pqAuthChalIface]; omega
  | bind c k ihc ihk =>
      simp only [compCostPoly, CostPoly.ok_addC, CostPoly.ok_add, Bool.and_eq_true] at hOk
      have hCc : compNoNatLit c = true ∨ (compConstsLe K c ∧ compNoIndex c = true) := by
        rcases hC with hN | ⟨hK, hI⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1
        · simp only [compNoIndex, Bool.and_eq_true] at hI; exact .inr ⟨hK.1, hI.1⟩
      have hCk : compNoNatLit k = true ∨ (compConstsLe K k ∧ compNoIndex k = true) := by
        rcases hC with hN | ⟨hK, hI⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · simp only [compNoIndex, Bool.and_eq_true] at hI; exact .inr ⟨hK.2, hI.2⟩
      have hc := ihc hCc hL.1 hOk.1; have hk := ihk hCk hL.2 hOk.2
      simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      simp only [compCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_max,
        Bool.and_eq_true] at hOk
      have hCb : exprNoNatLit b = true ∨ exprConstsLe K b := by
        rcases hC with hN | ⟨hK, _⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.1
        · exact .inr hK.1
      have hCc : compNoNatLit c = true ∨ (compConstsLe K c ∧ compNoIndex c = true) := by
        rcases hC with hN | ⟨hK, hI⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.2
        · simp only [compNoIndex, Bool.and_eq_true] at hI; exact .inr ⟨hK.2.1, hI.1⟩
      have hCd : compNoNatLit d = true ∨ (compConstsLe K d ∧ compNoIndex d = true) := by
        rcases hC with hN | ⟨hK, hI⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · simp only [compNoIndex, Bool.and_eq_true] at hI; exact .inr ⟨hK.2.2, hI.2⟩
      have hb := expr_cost_le_costPoly hB b hCb hL.1 hOk.1
      have hc := ihc hCc hL.2.1 hOk.2.1; have hd := ihd hCd hL.2.2 hOk.2.2
      have hm := (max_le_max hc hd).trans (CostPoly.eval_max_ge M _ _)
      simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | iter k e b ihb | findM k e b ihb | anyM k e b ihb | mapM k e b ihb =>
      simp only [compCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_mulM,
        Bool.and_eq_true, decide_eq_true_eq] at hOk
      have hCe : exprNoNatLit e = true ∨ exprConstsLe K e := by
        rcases hC with hN | ⟨hK, _⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1
        · exact .inr hK.2.1
      have hCb : compNoNatLit b = true ∨ (compConstsLe K b ∧ compNoIndex b = true) := by
        rcases hC with hN | ⟨hK, hI⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr ⟨hK.2.2, hI⟩
      have he := expr_cost_le_costPoly hB e hCe hL.2.1 hOk.1
      have hb := ihb hCb hL.2.2 hOk.2.1
      have hmul : k * (b.cost + 1) ≤ ((compCostPoly B b).addC 1).mulM.eval M :=
        (Nat.mul_le_mul_left k (by rw [CostPoly.eval_addC]; omega)).trans
          (CostPoly.eval_mulM_ge hOk.2.2 hL.1)
      simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | consumeFirstM k l p mk ihp =>
      simp only [compCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_mulM,
        Bool.and_eq_true, decide_eq_true_eq] at hOk
      have hCl : exprNoNatLit l = true ∨ exprConstsLe K l := by
        rcases hC with hN | ⟨hK, _⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.1
        · exact .inr hK.2.1
      have hCp : compNoNatLit p = true ∨ (compConstsLe K p ∧ compNoIndex p = true) := by
        rcases hC with hN | ⟨hK, hI⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.2
        · exact .inr ⟨hK.2.2.1, hI⟩
      have hCm : exprNoNatLit mk = true ∨ exprConstsLe K mk := by
        rcases hC with hN | ⟨hK, _⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr hK.2.2.2
      have hl := expr_cost_le_costPoly hB l hCl hL.2.1 hOk.1
      have hp := ihp hCp hL.2.2.1 hOk.2.1.1
      have hm := expr_cost_le_costPoly hB mk hCm hL.2.2.2 hOk.2.1.2
      have hmul : k * (p.cost + mk.cost + 1) ≤
          (((compCostPoly B p).add (exprCostPoly B mk)).addC 1).mulM.eval M :=
        (Nat.mul_le_mul_left k (by rw [CostPoly.eval_addC, CostPoly.eval_add]; omega)).trans
          (CostPoly.eval_mulM_ge hOk.2.2 hL.1)
      simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega
  | foldM k l z f ihf =>
      simp only [compCostPoly, CostPoly.ok_addC, CostPoly.ok_add, CostPoly.ok_mulM,
        Bool.and_eq_true, decide_eq_true_eq] at hOk
      have hCl : exprNoNatLit l = true ∨ exprConstsLe K l := by
        rcases hC with hN | ⟨hK, _⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.1
        · exact .inr hK.2.1
      have hCz : exprNoNatLit z = true ∨ exprConstsLe K z := by
        rcases hC with hN | ⟨hK, _⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.1.2
        · exact .inr hK.2.2.1
      have hCf : compNoNatLit f = true ∨ (compConstsLe K f ∧ compNoIndex f = true) := by
        rcases hC with hN | ⟨hK, hI⟩
        · simp only [compNoNatLit, Bool.and_eq_true] at hN; exact .inl hN.2
        · exact .inr ⟨hK.2.2.2, hI⟩
      have hl := expr_cost_le_costPoly hB l hCl hL.2.1 hOk.1.1
      have hz := expr_cost_le_costPoly hB z hCz hL.2.2.1 hOk.1.2
      have hf := ihf hCf hL.2.2.2 hOk.2.1
      have hmul : k * (f.cost + 1) ≤ ((compCostPoly B f).addC 1).mulM.eval M :=
        (Nat.mul_le_mul_left k (by rw [CostPoly.eval_addC]; omega)).trans
          (CostPoly.eval_mulM_ge hOk.2.2 hL.1)
      simp only [Comp.cost, compCostPoly, CostPoly.eval_addC, CostPoly.eval_add]; omega

private theorem comp_cost_le_of_check {C : ChallengerOracle} {B K M Q L Cst : ℕ} (hB : bits K ≤ B)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (hC : compNoNatLit c = true ∨ (compConstsLe K c ∧ compNoIndex c = true))
    (hL : compLoopLe M c) (hChk : (compCostPoly B c).check Q L Cst = true) :
    c.cost ≤ Q * (M * M) + L * M + Cst := by
  simp only [CostPoly.check, Bool.and_eq_true, decide_eq_true_eq] at hChk
  have hc := comp_cost_le_costPoly hB c hC hL hChk.1.1.1
  dsimp only [CostPoly.eval] at hc
  exact hc.trans (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ hChk.1.1.2) (Nat.mul_le_mul_right _ hChk.1.2))
    hChk.2)

private theorem costPoly_check_dispatchKeyIndQ {C : ChallengerOracle} {B Q L Cst : ℕ} (S : Setup)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q)
    (a1 : Comp pqAtomicOps (pqAuthChalIface C) (_root_.ReductionDsl.FinT S.N_id :: Γ) R)
    (a2 : Comp pqAtomicOps (pqAuthChalIface C) (_root_.ReductionDsl.FinT S.N_id :: Γ) R)
    (a3 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv) :: Γ) R)
    (a4 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (_root_.ReductionDsl.FinT S.N_opk)) :: Γ) R)
    (a5 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_send_opk) _root_.ReductionDsl.bundleT) :: Γ) R)
    (a6 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_send_no_opk) _root_.ReductionDsl.bundleT) :: Γ) R)
    (a7 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (.prod (_root_.ReductionDsl.FinT S.N_opk) _root_.ReductionDsl.hdrT)) :: Γ) R)
    (a8 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (.prod (_root_.ReductionDsl.FinT S.N_no_opk) _root_.ReductionDsl.hdrT)) :: Γ) R)
    (a9 : Comp pqAtomicOps (pqAuthChalIface C) (_root_.ReductionDsl.sidT S :: Γ) R)
    (a10 : Comp pqAtomicOps (pqAuthChalIface C) (PB 192 :: Γ) R)
    (a11 : Comp pqAtomicOps (pqAuthChalIface C) (.unit :: Γ) R)
    (a12 : Comp pqAtomicOps (pqAuthChalIface C) (_root_.ReductionDsl.sidT S :: Γ) R)
    (a13 : Comp pqAtomicOps (pqAuthChalIface C) (PB 32 :: Γ) R)
    (a14 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv) :: Γ) R)
    (hq : exprCostPoly B qE = ⟨0, 0, 1, true⟩)
    (h1 : (compCostPoly B a1).check Q L Cst = true)
    (h2 : (compCostPoly B a2).check Q L Cst = true)
    (h3 : (compCostPoly B a3).check Q L Cst = true)
    (h4 : (compCostPoly B a4).check Q L Cst = true)
    (h5 : (compCostPoly B a5).check Q L Cst = true)
    (h6 : (compCostPoly B a6).check Q L Cst = true)
    (h7 : (compCostPoly B a7).check Q L Cst = true)
    (h8 : (compCostPoly B a8).check Q L Cst = true)
    (h9 : (compCostPoly B a9).check Q L Cst = true)
    (h10 : (compCostPoly B a10).check Q L Cst = true)
    (h11 : (compCostPoly B a11).check Q L Cst = true)
    (h12 : (compCostPoly B a12).check Q L Cst = true)
    (h13 : (compCostPoly B a13).check Q L Cst = true)
    (h14 : (compCostPoly B a14).check Q L Cst = true) :
    (compCostPoly B (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)).check
      Q L (Cst + 40) = true := by
  simp only [dispatchKeyIndQ, compCostPoly, compCostPoly_rename, exprCostPoly, Expr.v0, hq,
    CostPoly.check, CostPoly.addC, CostPoly.add, CostPoly.max, Bool.and_eq_true,
    decide_eq_true_eq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [h1.1.1.1, h2.1.1.1, h3.1.1.1, h4.1.1.1, h5.1.1.1, h6.1.1.1, h7.1.1.1, h8.1.1.1,
      h9.1.1.1, h10.1.1.1, h11.1.1.1, h12.1.1.1, h13.1.1.1, h14.1.1.1, and_self]
  · simp only [Nat.zero_add, Nat.max_le]
    exact ⟨h1.1.1.2, h2.1.1.2, h3.1.1.2, h4.1.1.2, h5.1.1.2, h6.1.1.2, h7.1.1.2, h8.1.1.2,
      h9.1.1.2, h10.1.1.2, h11.1.1.2, h12.1.1.2, h13.1.1.2, h14.1.1.2⟩
  · simp only [Nat.zero_add, Nat.max_le]
    exact ⟨h1.1.2, h2.1.2, h3.1.2, h4.1.2, h5.1.2, h6.1.2, h7.1.2, h8.1.2,
      h9.1.2, h10.1.2, h11.1.2, h12.1.2, h13.1.2, h14.1.2⟩
  · have hm : ∀ {a b k : ℕ}, a ≤ k → b ≤ k → Nat.max a b ≤ k := fun ha hb => Nat.max_le.mpr ⟨ha, hb⟩
    have hm13 : Nat.max (compCostPoly B a13).c (compCostPoly B a14).c ≤ Cst := hm h13.2 h14.2
    have hm12 : Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) ≤ Cst + 2 :=
      hm (by omega) (by omega)
    have hm11 : Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) ≤ Cst + 4 :=
      hm (by omega) (by omega)
    have hm10 : Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) ≤ Cst + 6 :=
      hm (by omega) (by omega)
    have hm9 : Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) ≤ Cst + 8 :=
      hm (by omega) (by omega)
    have hm8 : Nat.max (compCostPoly B a8).c (1 + Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) + 1) ≤ Cst + 10 :=
      hm (by omega) (by omega)
    have hm7 : Nat.max (compCostPoly B a7).c (1 + Nat.max (compCostPoly B a8).c (1 + Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) + 1) + 1) ≤ Cst + 12 :=
      hm (by omega) (by omega)
    have hm6 : Nat.max (compCostPoly B a6).c (1 + Nat.max (compCostPoly B a7).c (1 + Nat.max (compCostPoly B a8).c (1 + Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) + 1) + 1) + 1) ≤ Cst + 14 :=
      hm (by omega) (by omega)
    have hm5 : Nat.max (compCostPoly B a5).c (1 + Nat.max (compCostPoly B a6).c (1 + Nat.max (compCostPoly B a7).c (1 + Nat.max (compCostPoly B a8).c (1 + Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) ≤ Cst + 16 :=
      hm (by omega) (by omega)
    have hm4 : Nat.max (compCostPoly B a4).c (1 + Nat.max (compCostPoly B a5).c (1 + Nat.max (compCostPoly B a6).c (1 + Nat.max (compCostPoly B a7).c (1 + Nat.max (compCostPoly B a8).c (1 + Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) ≤ Cst + 18 :=
      hm (by omega) (by omega)
    have hm3 : Nat.max (compCostPoly B a3).c (1 + Nat.max (compCostPoly B a4).c (1 + Nat.max (compCostPoly B a5).c (1 + Nat.max (compCostPoly B a6).c (1 + Nat.max (compCostPoly B a7).c (1 + Nat.max (compCostPoly B a8).c (1 + Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) ≤ Cst + 20 :=
      hm (by omega) (by omega)
    have hm2 : Nat.max (compCostPoly B a2).c (1 + Nat.max (compCostPoly B a3).c (1 + Nat.max (compCostPoly B a4).c (1 + Nat.max (compCostPoly B a5).c (1 + Nat.max (compCostPoly B a6).c (1 + Nat.max (compCostPoly B a7).c (1 + Nat.max (compCostPoly B a8).c (1 + Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) ≤ Cst + 22 :=
      hm (by omega) (by omega)
    have hm1 : Nat.max (compCostPoly B a1).c (1 + Nat.max (compCostPoly B a2).c (1 + Nat.max (compCostPoly B a3).c (1 + Nat.max (compCostPoly B a4).c (1 + Nat.max (compCostPoly B a5).c (1 + Nat.max (compCostPoly B a6).c (1 + Nat.max (compCostPoly B a7).c (1 + Nat.max (compCostPoly B a8).c (1 + Nat.max (compCostPoly B a9).c (1 + Nat.max (compCostPoly B a10).c (1 + Nat.max (compCostPoly B a11).c (1 + Nat.max (compCostPoly B a12).c (1 + Nat.max (compCostPoly B a13).c (compCostPoly B a14).c + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) ≤ Cst + 24 :=
      hm (by omega) (by omega)
    omega

private theorem activeM_le_mOn (S : Setup) (b : QueryBudget) :
    activeMId S b ≤ activeMOn S b ∧ activeMSpk S b ≤ activeMOn S b ∧
    activeMOpk S b ≤ activeMOn S b ∧ activeMSend S b ≤ activeMOn S b ∧
    activeMRecv S b ≤ activeMOn S b ∧ activeMSess S b ≤ activeMOn S b :=
  ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _,
    Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _⟩

theorem hndlFinishQuadC_loopLe {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compLoopLe (activeMOn S b) (hndlFinishQuadC (C := C) S b hybridCheck) := by
  have hm := activeM_le_mOn S b
  cases hybridCheck <;>
    simp only [hndlFinishQuadC, eAllTestedCleanQuad, eAllTestedCleanClassicalQuad,
      eInitClassicalSummary, eAllTestedCleanMode, Bool.false_eq_true, ↓reduceIte,
      eBoolEq, sampBool, eOr, eIsHonestUncorrupted, eFindHonestPrin, eIsSpkRevealed,
      ePartnerKeysEq, ePbEq, eOptPb32Eq, pqOp, wkE,
      stInitSess, stRespSess, stPrins, stSpks, stSecb, ActiveProgs.stCtrl, ActiveProgs.stKeys,
      ActiveProgs.stSess, isTested, isFresh, isSpkHon, isOpkHon, isPqHon, isRev, isPKeys,
      rsTested, rsRev, rsSenderHon, rsPKeys,
      pkIkAP8, pkPeerIkP8, pkSpkP8, pkOpkP8?, pkEkA, pkPqspk, pkKemCt,
      ActiveProgs.peCorr, ActiveProgs.peIkP8, ActiveProgs.seRev, ActiveProgs.seSpkPkP8,
      compLoopLe, exprLoopLe, exprLoopLe_rename, hm, and_self]

private theorem hndlFinishQuadC_noNatLit {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compNoNatLit (hndlFinishQuadC (C := C) S b hybridCheck) = true := by
  cases hybridCheck <;> as_aux_lemma => kernel_rfl

private theorem hndlFinishQuadC_costPoly_check {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    (compCostPoly 1 (hndlFinishQuadC (C := C) S b hybridCheck)).check 50000 50000 10000 = true := by
  cases hybridCheck <;> as_aux_lemma => kernel_rfl

theorem hndlFinishQuadC_cost_le {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    (hndlFinishQuadC (C := C) S b hybridCheck).cost ≤
      50000 * (activeMOn S b * (activeMOn S b + 1)) + 10000 := by
  have h := comp_cost_le_of_check (B := 1) (K := 0) (M := activeMOn S b) (by decide)
    (hndlFinishQuadC (C := C) S b hybridCheck) (.inl (hndlFinishQuadC_noNatLit S b hybridCheck))
    (hndlFinishQuadC_loopLe S b hybridCheck) (hndlFinishQuadC_costPoly_check S b hybridCheck)
  have e : 50000 * (activeMOn S b * (activeMOn S b + 1)) + 10000 =
      50000 * (activeMOn S b * activeMOn S b) + 50000 * activeMOn S b + 10000 := by ring
  omega

section HandleLoopAndCost

open ActiveProgs (HExt buIkB buOpkB? buPqspkB buPqspkId buPqspkSig buSpkB buSpkId buSpkSig eFX25519
  hdEkAPk hdIkAPk hdKemCt hdOpkId? hdPqspkId hdSpkId isDkRand isDkReal isEkSk ksCt ksRandSs ksSIdx
  ksSs0 oeCons oeOpkPk oeOpkPkP8 oeOpkSk peCorr peIk peIkP8 peSec prfCacheEntryT rAcceptFresh rBundle
  rCorr rDhSecrets rDrKey rHdr rInitPrin rInitUnfresh rNone rPk rSpkSk rsDkRand rsDkReal seBIdx
  sePqPk sePqSk seSlots seSpkPkP8 seSpkSk spkEntryT stAdv stBStar stChalIn stCtrl stCtrs stKeys
  stOnCnt stOpks stPrfCache stRecvCnt stRemChal stReplay stSStar stSeenTriples stSendCnt stSess
  stSpkCnt stUsedNoOpk stUsedOpk wkV)

private theorem exprLoopLe_incOnState {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    (st : Expr pqAtomicOps Γ (hndlStateT S)) :
    exprLoopLe M (incOnState st) ↔ exprLoopLe M st := by
  simp only [incOnState, incOnCtrl, stReplay, stCtrl, exprLoopLe, and_true, and_self]

private theorem exprLoopLe_mkState {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    (pr sp op ad is rs uo un st' sb bs ss ci oc sc snc rc rem pc) :
    exprLoopLe M (mkState (S := S) (Γ := Γ) pr sp op ad is rs uo un st' sb bs ss ci oc sc snc rc rem pc) ↔
      exprLoopLe M pr ∧ exprLoopLe M sp ∧ exprLoopLe M op ∧ exprLoopLe M ad ∧
      exprLoopLe M is ∧ exprLoopLe M rs ∧ exprLoopLe M uo ∧ exprLoopLe M un ∧
      exprLoopLe M st' ∧ exprLoopLe M sb ∧ exprLoopLe M bs ∧ exprLoopLe M ss ∧
      exprLoopLe M ci ∧ exprLoopLe M oc ∧ exprLoopLe M sc ∧ exprLoopLe M snc ∧
      exprLoopLe M rc ∧ exprLoopLe M rem ∧ exprLoopLe M pc := by
  simp only [mkState, exprLoopLe, and_assoc]

private theorem exprLoopLe_eSidEq {S : Setup} {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    (a b : Expr pqAtomicOps Γ (_root_.ReductionDsl.sidT S)) :
    exprLoopLe M (eSidEq S a b) ↔ exprLoopLe M a ∧ exprLoopLe M b := by
  simp only [eSidEq, pqOp, wkE, exprLoopLe, exprLoopLe_rename, and_true, true_and, and_self]

private theorem exprLoopLe_ePartnerKeysEq {Γ : List (Ty pqAtomicSig)} {M : ℕ}
    (a b : Expr pqAtomicOps Γ partnerKeysT) :
    exprLoopLe M (ePartnerKeysEq a b) ↔ exprLoopLe M a ∧ exprLoopLe M b := by
  simp only [ePartnerKeysEq, ePbEq, eOptPb32Eq, pqOp, pkIkAP8, pkPeerIkP8, pkSpkP8, pkOpkP8?,
    pkEkA, pkPqspk, pkKemCt, wkE, exprLoopLe, exprLoopLe_rename, and_true, and_self]

private theorem exprLoopLe_eFindHonestPrin {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ}
    (prins pkP8) :
    exprLoopLe M (eFindHonestPrin (Γ := Γ) M_id prins pkP8) ↔
      M_id ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M pkP8 := by
  simp only [eFindHonestPrin, ePbEq, pqOp, peIkP8, wkE, exprLoopLe, exprLoopLe_rename, and_true]

private theorem exprLoopLe_eIsHonestUncorrupted {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ}
    (prins pkP8) :
    exprLoopLe M (eIsHonestUncorrupted (Γ := Γ) M_id prins pkP8) ↔
      M_id ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M pkP8 := by
  simp only [eIsHonestUncorrupted, peCorr, exprLoopLe, exprLoopLe_eFindHonestPrin, and_true]

private theorem exprLoopLe_eIsAdvReg {Γ : List (Ty pqAtomicSig)} {M M_on : ℕ}
    (adv pkP8) :
    exprLoopLe M (eIsAdvReg (Γ := Γ) M_on adv pkP8) ↔
      M_on ≤ M ∧ exprLoopLe M adv ∧ exprLoopLe M pkP8 := by
  simp only [eIsAdvReg, ePbEq, pqOp, wkE, exprLoopLe, exprLoopLe_rename, and_true]

private theorem exprLoopLe_eResolveSigPk {Γ : List (Ty pqAtomicSig)} {M M_id : ℕ}
    (prins ikB pkP8) :
    exprLoopLe M (eResolveSigPk (Γ := Γ) M_id prins ikB pkP8) ↔
      (M_id ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M pkP8) ∧ exprLoopLe M ikB := by
  simp only [eResolveSigPk, peIk, exprLoopLe, exprLoopLe_eFindHonestPrin, and_true]

private theorem exprLoopLe_eKoskBundleOk {Γ : List (Ty pqAtomicSig)} {M M_id M_spk M_opk M_on : ℕ}
    (prins spks opks adv ikBP8 spkBP8 opkBP8?) :
    exprLoopLe M (eKoskBundleOk (Γ := Γ) M_id M_spk M_opk M_on prins spks opks adv ikBP8 spkBP8 opkBP8?) ↔
      M_id ≤ M ∧ M_spk ≤ M ∧ M_opk ≤ M ∧ M_on ≤ M ∧
      exprLoopLe M prins ∧ exprLoopLe M spks ∧ exprLoopLe M opks ∧ exprLoopLe M adv ∧
      exprLoopLe M ikBP8 ∧ exprLoopLe M spkBP8 ∧ exprLoopLe M opkBP8? := by
  simp only [eKoskBundleOk, eOr, ePbEq, pqOp, seSpkPkP8, oeOpkPkP8, wkE, exprLoopLe,
    exprLoopLe_rename, exprLoopLe_eFindHonestPrin, exprLoopLe_eIsAdvReg, and_true, true_and]
  exact ⟨fun ⟨⟨⟨hId, hp, h1⟩, hOn, ha, _⟩, ⟨⟨hSpk, hs, h2⟩, _⟩, h3, ⟨hOpk, ho⟩, _⟩ =>
      ⟨hId, hSpk, hOpk, hOn, hp, hs, ho, ha, h1, h2, h3⟩,
    fun ⟨hId, hSpk, hOpk, hOn, hp, hs, ho, ha, h1, h2, h3⟩ =>
      ⟨⟨⟨hId, hp, h1⟩, hOn, ha, h1⟩, ⟨⟨hSpk, hs, h2⟩, hOn, ha, h2⟩, h3, ⟨hOpk, ho⟩, hOn, ha⟩⟩

private theorem exprLoopLe_eKoskSenderOk {Γ : List (Ty pqAtomicSig)} {M M_id M_on : ℕ}
    (prins adv ikAP8) :
    exprLoopLe M (eKoskSenderOk (Γ := Γ) M_id M_on prins adv ikAP8) ↔
      M_id ≤ M ∧ M_on ≤ M ∧ exprLoopLe M prins ∧ exprLoopLe M adv ∧ exprLoopLe M ikAP8 := by
  simp only [eKoskSenderOk, eOr, exprLoopLe, exprLoopLe_eFindHonestPrin,
    exprLoopLe_eIsAdvReg, and_true, true_and]
  exact ⟨fun ⟨⟨hId, hp, hk⟩, hOn, ha, _⟩ => ⟨hId, hOn, hp, ha, hk⟩,
    fun ⟨hId, hOn, hp, ha, hk⟩ => ⟨⟨hId, hp, hk⟩, hOn, ha, hk⟩⟩

private theorem exprLoopLe_eCheckBundleProv {Γ : List (Ty pqAtomicSig)} {M M_id M_spk M_opk : ℕ}
    (prins spks opks ikBP8 spkBP8 opkBP8? pqspkB) :
    exprLoopLe M (eCheckBundleProv (Γ := Γ) M_id M_spk M_opk prins spks opks ikBP8 spkBP8 opkBP8? pqspkB) ↔
      M_id ≤ M ∧ M_spk ≤ M ∧ M_opk ≤ M ∧
      exprLoopLe M prins ∧ exprLoopLe M spks ∧ exprLoopLe M opks ∧
      exprLoopLe M ikBP8 ∧ exprLoopLe M spkBP8 ∧ exprLoopLe M opkBP8? ∧ exprLoopLe M pqspkB := by
  simp only [eCheckBundleProv, ePbEq, pqOp, seSpkPkP8, sePqPk, oeOpkPkP8, wkE, exprLoopLe,
    exprLoopLe_rename, exprLoopLe_eFindHonestPrin, and_true, true_and]
  exact ⟨fun ⟨⟨hId, hp, h1⟩, ⟨hSpk, hs, h2⟩, ⟨h3, hOpk, ho⟩, _, _, h4⟩ =>
      ⟨hId, hSpk, hOpk, hp, hs, ho, h1, h2, h3, h4⟩,
    fun ⟨hId, hSpk, hOpk, hp, hs, ho, h1, h2, h3, h4⟩ =>
      ⟨⟨hId, hp, h1⟩, ⟨hSpk, hs, h2⟩, ⟨h3, hOpk, ho⟩, hSpk, hs, h4⟩⟩

private theorem compLoopLe_sampBytes32 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compLoopLe M (sampBytes32 (C := C) (Γ := Γ)) :=
  compLoopLe_of_loopFree _ (by kernel_rfl)

private theorem compLoopLe_sampRandom64 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compLoopLe M (sampRandom64 (C := C) (Γ := Γ)) :=
  compLoopLe_of_loopFree _ (by kernel_rfl)

private theorem compLoopLe_sampDRKey96 {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)} (M : ℕ) :
    compLoopLe M (sampDRKey96 (C := C) (Γ := Γ)) :=
  compLoopLe_of_loopFree _ (by kernel_rfl)

private theorem compLoopLe_shared_arms {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) :
    compLoopLe (activeMOn S b) (initPrinArm (C := C) S b) ∧
    compLoopLe (activeMOn S b) (corruptIKArm (C := C) S b) ∧
    compLoopLe (activeMOn S b) (genOPKArm (C := C) S b) ∧
    compLoopLe (activeMOn S b) (testSessionArm (C := C) S b) ∧
    compLoopLe (activeMOn S b) (roQueryArm (C := C) S roMode) ∧
    compLoopLe (activeMOn S b) (revealDhSecretsArm (C := C) S b allowRevealDh) ∧
    compLoopLe (activeMOn S b) (revealSessionKeyArm (C := C) S b) ∧
    compLoopLe (activeMOn S b) (registerKeyArm (C := C) S b) ∧
    compLoopLe (activeMOn S b) (revealSpkSkArm (C := C) S b) := by
  have hm := activeM_le_mOn S b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [initPrinArm, guardOnline, bindV, qPrim, hv, wkE, eOr, eFinVal, pqOp, rNone, rInitPrin,
      stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess,
      stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
      stPrfCache, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
      compLoopLe, exprLoopLe, exprLoopLe_rename, compLoopLe_sampBytes32,
      exprLoopLe_incOnState, exprLoopLe_mkState, hm, and_self]
  · simp only [corruptIKArm, guardOnline, caseOptV, hv, wkE, eFinVal, pqOp, rNone, rCorr,
      peSec, peIk, peIkP8, stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv,
      stInitSess, stRespSess, stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar,
      stChalIn, stCtrs, stPrfCache, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
      compLoopLe, exprLoopLe, exprLoopLe_rename, exprLoopLe_incOnState, exprLoopLe_mkState,
      hm, and_self]
  · simp only [genOPKArm, guardOnline, bindV, qPrim, hv, wkE, eOr, eNat3Eq, eNat2Eq, eFinVal, pqOp,
      rNone, rPk, stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess,
      stRespSess, stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn,
      stCtrs, stPrfCache, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
      compLoopLe, exprLoopLe, exprLoopLe_rename, compLoopLe_sampBytes32,
      exprLoopLe_incOnState, exprLoopLe_mkState, hm, and_self]
  · simp only [testSessionArm, guardOnline, caseOptV, hv, wkE, rNone, rDrKey,
      isSid, isFresh, isSpkHon, isOpkHon, isPqHon, isRev, isTested, isDkReal, isDkRand,
      rsSid, rsSenderHon, rsTested, rsRev, rsDkReal, rsDkRand,
      stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess,
      stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
      stPrfCache, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
      compLoopLe, exprLoopLe, exprLoopLe_rename, exprLoopLe_eSidEq,
      exprLoopLe_incOnState, exprLoopLe_mkState, hm, and_self]
  · cases roMode <;> exact compLoopLe_of_loopFree _ (by kernel_rfl)
  · cases allowRevealDh <;>
      simp only [revealDhSecretsArm, guardOnline, hv, rNone, rDhSecrets, peSec, seSpkSk, oeOpkSk,
        isEkSk, stKeys, stSess, stCtrl, stPrins, stSpks, stOpks, stInitSess, stCtrs, stOnCnt,
        Bool.false_eq_true, ↓reduceIte, compLoopLe, exprLoopLe, exprLoopLe_incOnState,
        hm, and_self]
  · simp only [revealSessionKeyArm, guardOnline, caseOptV, hv, wkE, rNone, rDrKey,
      isSid, isFresh, isSpkHon, isOpkHon, isPqHon, isTested, isDkReal,
      rsSid, rsSenderHon, rsTested, rsDkReal,
      stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess,
      stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
      stPrfCache, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
      compLoopLe, exprLoopLe, exprLoopLe_rename, exprLoopLe_eSidEq,
      exprLoopLe_incOnState, exprLoopLe_mkState, hm, and_self]
  · exact compLoopLe_of_loopFree _ (by kernel_rfl)
  · simp only [revealSpkSkArm, guardOnline, caseOptV, hv, wkE, eNat2Eq, eFinVal, pqOp,
      rNone, rSpkSk, seSpkSk, sePqSk, sePqPk, seSlots,
      stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess,
      stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
      stPrfCache, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
      compLoopLe, exprLoopLe, exprLoopLe_rename, exprLoopLe_incOnState, exprLoopLe_mkState,
      hm, and_self]

private theorem compLoopLe_genSpkArm {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (embedChal : Bool) :
    compLoopLe (activeMOn S b) (genSpkArm (C := C) S b embedChal) := by
  have hm := activeM_le_mOn S b
  cases embedChal <;>
    simp only [genSpkArm, genNormalSlotsC, genChalSlotsC, guardOnline, bindV, letV, caseOptV, qPrim,
      hv, wkE, wkV, eOr, eNat2Eq, eFinVal, eU32OfNat, eEmptyPb, eEncodeEC1569, eEncodeKEM1569, pqOp,
      rNone, rBundle, peSec, peIk, Bool.false_eq_true, ↓reduceIte,
      stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess,
      stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
      stPrfCache, stOnCnt, stSpkCnt, stSendCnt, stRecvCnt, stRemChal,
      compLoopLe, exprLoopLe, exprLoopLe_rename, compLoopLe_sampBytes32,
      compLoopLe_sampRandom64, exprLoopLe_incOnState, exprLoopLe_mkState, hm, and_self]

private theorem compLoopLe_initiateCoreC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.sidT S))
    (getU : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.FinT S.N_id))
    (getBu : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ _root_.ReductionDsl.bundleT)
    (hSid : ∀ {Δ} (e : Expr pqAtomicOps Δ qT), exprLoopLe (activeMOn S b) (mkSid e) ↔
      exprLoopLe (activeMOn S b) e)
    (hU : ∀ {Δ} (e : Expr pqAtomicOps Δ qT), exprLoopLe (activeMOn S b) (getU e) ↔
      exprLoopLe (activeMOn S b) e)
    (hBu : ∀ {Δ} (e : Expr pqAtomicOps Δ qT), exprLoopLe (activeMOn S b) (getBu e) ↔
      exprLoopLe (activeMOn S b) e)
    (plug : ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ _root_.ReductionDsl.bundleT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT))))))
    (hplug : ∀ {Δ} stv buv d1 d2 d3 d4?,
      compLoopLe (activeMOn S b) (plug (Δ := Δ) stv buv d1 d2 d3 d4?)) :
    compLoopLe (activeMOn S b) (initiateCoreC S b isOpk mkSid getU getBu plug) := by
  have hm := activeM_le_mOn S b
  cases isOpk <;>
    simp only [initiateCoreC, guardOnline, bindV, letV, caseOptV, qPrim, hv, wkE, wkV,
      eFinVal, ePbLen, eEncodeEC1569, eEncodeKEM1569, pqOp, Bool.false_eq_true, ↓reduceIte,
      buIkB, buSpkId, buSpkB, buSpkSig, buOpkB?, buPqspkId, buPqspkB, buPqspkSig,
      rNone, rHdr, rInitUnfresh, peSec, peIk, peIkP8, isSid, rsPKeys, rsDkRand,
      stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess,
      stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
      stOnCnt, stSpkCnt, stSendCnt, stRecvCnt,
      compLoopLe, exprLoopLe, exprLoopLe_rename, compLoopLe_sampBytes32,
      compLoopLe_sampDRKey96, exprLoopLe_eSidEq, exprLoopLe_ePartnerKeysEq,
      exprLoopLe_eKoskBundleOk, exprLoopLe_eResolveSigPk, exprLoopLe_eIsHonestUncorrupted,
      exprLoopLe_eFindHonestPrin, exprLoopLe_eCheckBundleProv, exprLoopLe_mkState,
      exprLoopLe_incOnState, hSid, hU, hBu, hplug, hm, le_rfl, and_self]

private theorem compLoopLe_acceptCoreC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.sidT S))
    (getK : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.FinT S.N_id))
    (getJ : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.FinT S.N_recv))
    (getOL : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat)
    (getHdr : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ _root_.ReductionDsl.hdrT)
    (hSid : ∀ {Δ} (e : Expr pqAtomicOps Δ qT), exprLoopLe (activeMOn S b) (mkSid e) ↔
      exprLoopLe (activeMOn S b) e)
    (hK : ∀ {Δ} (e : Expr pqAtomicOps Δ qT), exprLoopLe (activeMOn S b) (getK e) ↔
      exprLoopLe (activeMOn S b) e)
    (hJ : ∀ {Δ} (e : Expr pqAtomicOps Δ qT), exprLoopLe (activeMOn S b) (getJ e) ↔
      exprLoopLe (activeMOn S b) e)
    (hOL : ∀ {Δ} (e : Expr pqAtomicOps Δ qT), exprLoopLe (activeMOn S b) (getOL e) ↔
      exprLoopLe (activeMOn S b) e)
    (hHdr : ∀ {Δ} (e : Expr pqAtomicOps Δ qT), exprLoopLe (activeMOn S b) (getHdr e) ↔
      exprLoopLe (activeMOn S b) e)
    (plug : ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ _root_.ReductionDsl.hdrT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT))))
    (hplug : ∀ {Δ} stv bv hv' d1 d2 d3 d4?,
      compLoopLe (activeMOn S b) (plug (Δ := Δ) stv bv hv' d1 d2 d3 d4?)) :
    compLoopLe (activeMOn S b) (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr plug) := by
  have hm := activeM_le_mOn S b
  cases isOpk <;>
    simp only [acceptCoreC, guardOnline, bindV, letV, caseOptV, qPrim, hv, wkE, wkV,
      eNat2Eq, eNat3Eq, eFinVal, ePbLen, ePbEq, eU32Eq, eU32OfNat, eOptU32Eq,
      eZero32, eEmptyPb, pqOp, Bool.false_eq_true, ↓reduceIte,
      hdIkAPk, hdEkAPk, hdSpkId, hdOpkId?, hdPqspkId, hdKemCt,
      rNone, rAcceptFresh, rDrKey, peSec, peIkP8,
      seSpkSk, seSpkPkP8, sePqPk, oeOpkSk, oeOpkPk, oeOpkPkP8, oeCons, isPKeys, isDkRand,
      stKeys, stSess, stReplay, stCtrl, stPrins, stSpks, stOpks, stAdv, stInitSess, stRespSess,
      stUsedOpk, stUsedNoOpk, stSeenTriples, stSecb, stBStar, stSStar, stChalIn, stCtrs,
      stOnCnt, stSpkCnt, stSendCnt, stRecvCnt,
      compLoopLe, exprLoopLe, exprLoopLe_rename, compLoopLe_sampDRKey96,
      exprLoopLe_ePartnerKeysEq, exprLoopLe_eKoskSenderOk, exprLoopLe_eFindHonestPrin,
      exprLoopLe_mkState, exprLoopLe_incOnState,
      hSid, hK, hJ, hOL, hHdr, hplug, hm, le_rfl, and_self]

private theorem compLoopLe_deriveRealHkdfC {C : ChallengerOracle} {Γ₀ Γ : List (Ty pqAtomicSig)}
    [HExt Γ₀ Γ] {M : ℕ} (d1 d2 d3 ss : Var Γ₀ (PB 32)) (d4? : Var Γ₀ (.opt (PB 32))) :
    compLoopLe M (deriveRealHkdfC (C := C) (Γ := Γ) d1 d2 d3 ss d4?) := by
  simp only [deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4, eFX25519, caseOptV, qPrim, pqOp, hv,
    exprLoopLe, compLoopLe, and_true]

theorem hndlKemCcaHandleC_loopLe (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    compLoopLe (activeMOn S b) (hndlKemCcaHandleC S b roMode allowRevealDh) := by
  have hm := activeM_le_mOn S b
  obtain ⟨h0, h1, h3, h8, h9, h10, h11, h12, h13⟩ :=
    compLoopLe_shared_arms (C := kemCcaOracle) S b roMode allowRevealDh
  have h2 := compLoopLe_genSpkArm (C := kemCcaOracle) S b true
  have hInit : ∀ {Δ} stv buv d1 d2 d3 d4?,
      compLoopLe (activeMOn S b) (kemCcaInitPlug S b (Δ := Δ) stv buv d1 d2 d3 d4?) := by
    intro Δ stv buv d1 d2 d3 d4?
    simp only [kemCcaInitPlug, sampBytes32, deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4,
      eFX25519, caseOptV, letV, bindV, qPrim, eFirstSlotBelow, ePbEq, pqOp, hv, wkE, wkV,
      buPqspkB, sePqPk, seBIdx, seSlots, ksCt, ksSs0, ksRandSs, ksSIdx, stSpks, stBStar, stSStar,
      stSendCnt, stRemChal, stPrfCache, stKeys, stCtrl, stCtrs, compLoopLe, exprLoopLe,
      exprLoopLe_rename, hm, and_self]
  have hDec : ∀ {Δ} stv bv hv0 d1 d2 d3 d4?,
      compLoopLe (activeMOn S b) (kemCcaDecPlug S b (Δ := Δ) stv bv hv0 d1 d2 d3 d4?) := by
    intro Δ stv bv hv0 d1 d2 d3 d4?
    simp only [kemCcaDecPlug, deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4, eFX25519,
      caseOptV, letV, bindV, qPrim, eFirstSlotBelow, ePbEq,
      pqOp, hv, wkE, wkV, hdKemCt, seBIdx, sePqSk, seSlots, ksSIdx, ksCt, ksRandSs,
      stBStar, stSStar, stRemChal, stPrfCache, stCtrl, stCtrs,
      compLoopLe, exprLoopLe, exprLoopLe_rename, hm, and_self]
  exact compLoopLe_dispatchKeyIndQ (activeMOn S b) S trivial h0 h1 h2 h3
    (compLoopLe_initiateCoreC S b true _ _ _
      (fun _ => by simp only [exprLoopLe, and_self])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [exprLoopLe]) _ hInit)
    (compLoopLe_initiateCoreC S b false _ _ _
      (fun _ => by simp only [exprLoopLe, and_self])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [exprLoopLe]) _ hInit)
    (compLoopLe_acceptCoreC S b true _ _ _ _ _
      (fun _ => by simp only [exprLoopLe, and_self])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [eFinVal, pqOp, exprLoopLe])
      (fun _ => by simp only [exprLoopLe]) _ hDec)
    (compLoopLe_acceptCoreC S b false _ _ _ _ _
      (fun _ => by simp only [exprLoopLe, and_self])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [eFinVal, pqOp, exprLoopLe])
      (fun _ => by simp only [exprLoopLe]) _ hDec)
    h8 h9 h10 h11 h12 h13

theorem hndlHkdfPrfHandleC_loopLe (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    compLoopLe (activeMOn S b) (hndlHkdfPrfHandleC S b roMode allowRevealDh) := by
  have hm := activeM_le_mOn S b
  obtain ⟨h0, h1, h3, h8, h9, h10, h11, h12, h13⟩ :=
    compLoopLe_shared_arms (C := hkdfPrfOracle) S b roMode allowRevealDh
  have h2 := compLoopLe_genSpkArm (C := hkdfPrfOracle) S b false
  have hEvalSlot : ∀ {Δ} stv bIdx sMin randSs d1 d2 d3 d4?,
      compLoopLe (activeMOn S b) (evalSlotKdfPrfC S b (Δ := Δ) stv bIdx sMin randSs d1 d2 d3 d4?) := by
    intro Δ stv bIdx sMin randSs d1 d2 d3 d4?
    simp only [evalSlotKdfPrfC, sampDRKey96, sampBytes32, deriveRealHkdfC, eBuildSecrets3,
      eBuildSecrets4, eFX25519, eFindPrfCache, eNat2Eq, ePbEq, eOptPb32Eq, pqOp, qPrim, caseOptV,
      letV, bindV, hv, wkE, stBStar, stSStar, stRemChal, stPrfCache, stCtrl, stCtrs,
      compLoopLe, exprLoopLe, exprLoopLe_rename, hm, and_self]
  have hInit : ∀ {Δ} stv buv d1 d2 d3 d4?,
      compLoopLe (activeMOn S b) (hkdfPrfInitPlug S b (Δ := Δ) stv buv d1 d2 d3 d4?) := by
    intro Δ stv buv d1 d2 d3 d4?
    simp only [hkdfPrfInitPlug, sampBytes32, deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4,
      eFX25519, caseOptV, letV, bindV, qPrim, eFirstSlot, ePbEq, pqOp, hv,
      wkE, wkV, buPqspkB, sePqPk, seBIdx, seSlots, ksCt, ksSIdx, ksRandSs, stSpks,
      stSendCnt, stRemChal, stPrfCache, stKeys, stCtrl, stCtrs,
      compLoopLe, exprLoopLe, exprLoopLe_rename, hEvalSlot, hm, and_self]
  have hDec : ∀ {Δ} stv bv hv0 d1 d2 d3 d4?,
      compLoopLe (activeMOn S b) (hkdfPrfDecPlug S b (Δ := Δ) stv bv hv0 d1 d2 d3 d4?) := by
    intro Δ stv bv hv0 d1 d2 d3 d4?
    simp only [hkdfPrfDecPlug, deriveRealHkdfC, eBuildSecrets3, eBuildSecrets4, eFX25519,
      caseOptV, letV, bindV, qPrim, eFirstSlot, ePbEq, pqOp, hv,
      wkE, wkV, hdKemCt, seBIdx, sePqSk, seSlots, ksSIdx, ksCt, ksRandSs,
      stRemChal, stPrfCache, stCtrl, stCtrs, compLoopLe, exprLoopLe,
      exprLoopLe_rename, hEvalSlot, hm, and_self]
  exact compLoopLe_dispatchKeyIndQ (activeMOn S b) S trivial h0 h1 h2 h3
    (compLoopLe_initiateCoreC S b true _ _ _
      (fun _ => by simp only [exprLoopLe, and_self])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [exprLoopLe]) _ hInit)
    (compLoopLe_initiateCoreC S b false _ _ _
      (fun _ => by simp only [exprLoopLe, and_self])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [exprLoopLe]) _ hInit)
    (compLoopLe_acceptCoreC S b true _ _ _ _ _
      (fun _ => by simp only [exprLoopLe, and_self])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [eFinVal, pqOp, exprLoopLe])
      (fun _ => by simp only [exprLoopLe]) _ hDec)
    (compLoopLe_acceptCoreC S b false _ _ _ _ _
      (fun _ => by simp only [exprLoopLe, and_self])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [exprLoopLe])
      (fun _ => by simp only [eFinVal, pqOp, exprLoopLe])
      (fun _ => by simp only [exprLoopLe]) _ hDec)
    h8 h9 h10 h11 h12 h13

private theorem cp_shared_0 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (initPrinArm (C := C) S b)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_shared_1 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (corruptIKArm (C := C) S b)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_shared_3 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (genOPKArm (C := C) S b)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_shared_8 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (testSessionArm (C := C) S b)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_shared_9 {C : ChallengerOracle} (S : Setup) (roMode : Bool) :
    (compCostPoly 194 (roQueryArm (C := C) S roMode)).check 0 50000 49900 = true := by
  cases roMode <;> as_aux_lemma => kernel_rfl
private theorem cp_shared_10 {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (allowRevealDh : Bool) :
    (compCostPoly 194 (revealDhSecretsArm (C := C) S b allowRevealDh)).check 0 50000 49900 = true := by
  cases allowRevealDh <;> as_aux_lemma => kernel_rfl
private theorem cp_shared_11 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (revealSessionKeyArm (C := C) S b)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_shared_12 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (registerKeyArm (C := C) S b)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_shared_13 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (revealSpkSkArm (C := C) S b)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl

private theorem cp_cca_2 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (genSpkArm (C := kemCcaOracle) S b true)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_cca_4 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (initiateCoreC (C := kemCcaOracle) S b true
      (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
      (fun q => .fst q) (fun q => .snd (.snd q))
      (kemCcaInitPlug S b))).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_cca_5 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (initiateCoreC (C := kemCcaOracle) S b false
      (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
      (fun q => .fst q) (fun q => .snd (.snd q))
      (kemCcaInitPlug S b))).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_cca_6 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (acceptCoreC (C := kemCcaOracle) S b true
      (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q))
      (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q)))
      (kemCcaDecPlug S b))).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_cca_7 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (acceptCoreC (C := kemCcaOracle) S b false
      (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q))
      (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q)))
      (kemCcaDecPlug S b))).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl

private theorem cp_prf_2 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (genSpkArm (C := hkdfPrfOracle) S b false)).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_prf_4 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (initiateCoreC (C := hkdfPrfOracle) S b true
      (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
      (fun q => .fst q) (fun q => .snd (.snd q))
      (hkdfPrfInitPlug S b))).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_prf_5 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (initiateCoreC (C := hkdfPrfOracle) S b false
      (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
      (fun q => .fst q) (fun q => .snd (.snd q))
      (hkdfPrfInitPlug S b))).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_prf_6 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (acceptCoreC (C := hkdfPrfOracle) S b true
      (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q))
      (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q)))
      (hkdfPrfDecPlug S b))).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl
private theorem cp_prf_7 (S : Setup) (b : QueryBudget) :
    (compCostPoly 194 (acceptCoreC (C := hkdfPrfOracle) S b false
      (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
      (fun q => .fst q) (fun q => .fst (.snd q))
      (fun q => eFinVal (.fst (.snd (.snd q)))) (fun q => .snd (.snd (.snd q)))
      (hkdfPrfDecPlug S b))).check 0 50000 49900 = true := by
  as_aux_lemma => kernel_rfl

private theorem hndlKemCcaHandleC_noIndex (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) :
    compNoIndex (hndlKemCcaHandleC S b roMode allowRevealDh) = true := by
  cases roMode <;> cases allowRevealDh <;> as_aux_lemma => kernel_rfl

private theorem hndlHkdfPrfHandleC_noIndex (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) :
    compNoIndex (hndlHkdfPrfHandleC S b roMode allowRevealDh) = true := by
  cases roMode <;> cases allowRevealDh <;> as_aux_lemma => kernel_rfl

theorem hndlKemCcaHandleC_cost_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh : Bool) :
    (hndlKemCcaHandleC S b roMode allowRevealDh).cost ≤ 50000 * (activeMOn S b + 1) := by
  have hChk := costPoly_check_dispatchKeyIndQ (C := kemCcaOracle) (B := 194) S
    (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (cp_shared_0 S b) (cp_shared_1 S b) (cp_cca_2 S b) (cp_shared_3 S b)
    (cp_cca_4 S b) (cp_cca_5 S b) (cp_cca_6 S b) (cp_cca_7 S b)
    (cp_shared_8 S b) (cp_shared_9 S roMode) (cp_shared_10 S b allowRevealDh)
    (cp_shared_11 S b) (cp_shared_12 S b) (cp_shared_13 S b)
  have hC := (hndlKemCcaClampedRed_constsLe S b roMode allowRevealDh false).2.1
  have h : (hndlKemCcaHandleC S b roMode allowRevealDh).cost ≤
      0 * (activeMOn S b * activeMOn S b) + 50000 * activeMOn S b + (49900 + 40) :=
    comp_cost_le_of_check (B := 194) (K := hndlMaxConst S b) (M := activeMOn S b)
      (bits_hndlMaxConst_le_194 S hq) (hndlKemCcaHandleC S b roMode allowRevealDh)
      (.inr ⟨hC, hndlKemCcaHandleC_noIndex S b roMode allowRevealDh⟩)
      (hndlKemCcaHandleC_loopLe S b roMode allowRevealDh) hChk
  exact h.trans (by omega)

theorem hndlHkdfPrfHandleC_cost_le (S : Setup) {b : QueryBudget} (hq : b.q_total ≤ 2 ^ 192)
    (roMode allowRevealDh : Bool) :
    (hndlHkdfPrfHandleC S b roMode allowRevealDh).cost ≤ 50000 * (activeMOn S b + 1) := by
  have hChk := costPoly_check_dispatchKeyIndQ (C := hkdfPrfOracle) (B := 194) S
    (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (cp_shared_0 S b) (cp_shared_1 S b) (cp_prf_2 S b) (cp_shared_3 S b)
    (cp_prf_4 S b) (cp_prf_5 S b) (cp_prf_6 S b) (cp_prf_7 S b)
    (cp_shared_8 S b) (cp_shared_9 S roMode) (cp_shared_10 S b allowRevealDh)
    (cp_shared_11 S b) (cp_shared_12 S b) (cp_shared_13 S b)
  have hC := (hndlHkdfPrfActiveRed_constsLe S b roMode allowRevealDh false).2.1
  have h : (hndlHkdfPrfHandleC S b roMode allowRevealDh).cost ≤
      0 * (activeMOn S b * activeMOn S b) + 50000 * activeMOn S b + (49900 + 40) :=
    comp_cost_le_of_check (B := 194) (K := hndlMaxConst S b) (M := activeMOn S b)
      (bits_hndlMaxConst_le_194 S hq) (hndlHkdfPrfHandleC S b roMode allowRevealDh)
      (.inr ⟨hC, hndlHkdfPrfHandleC_noIndex S b roMode allowRevealDh⟩)
      (hndlHkdfPrfHandleC_loopLe S b roMode allowRevealDh) hChk
  exact h.trans (by omega)

private theorem cost_roQueryArm_le {C : ChallengerOracle} (S : Setup) (roMode : Bool) :
    (roQueryArm (C := C) S roMode).cost ≤ 400 := by
  cases roMode <;>
    simp only [roQueryArm, bindV, qPrim, hv, rNone, rDrKey, Bool.false_eq_true, ↓reduceIte,
      Comp.cost, Expr.cost, pqAuthChalIface] <;> decide

end HandleLoopAndCost

/-! ### 3.1. Per-Query `costAtS` Bound on `.roQuery sec` (`≤ 500`) -/

theorem costAtS_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      costAtS (reSampC f c) ρ = costAtS c ρ
  | _, _, .ret _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [reSampC, costAtS, costAtS_reSampC f c, cost_reSampC,
        Computational.Proofs.WordRAM.Compile.ReSamp.pureEval?_reSampC_apply]
      cases c.pureEval? ρ <;> simp [costAtS_reSampC f k]
  | _, _, .ite b c d, ρ => by
      simp only [reSampC, costAtS, costAtS_reSampC f c, costAtS_reSampC f d]
  | _, _, .caseOpt e n s, ρ => by
      simp only [reSampC, costAtS]
      cases e.eval ρ <;> simp [costAtS_reSampC f n, costAtS_reSampC f s]
  | _, _, .caseSum e l r, ρ => by
      simp only [reSampC, costAtS]
      cases e.eval ρ <;> simp [costAtS_reSampC f l, costAtS_reSampC f r]
  | _, _, .sample s e, _ => cost_reSampC f (.sample s e)
  | _, _, .query g e, _ => cost_reSampC f (.query g e)
  | _, _, .iter n e b, _ => cost_reSampC f (.iter n e b)
  | _, _, .findM K l p, _ => cost_reSampC f (.findM K l p)
  | _, _, .anyM K l p, _ => cost_reSampC f (.anyM K l p)
  | _, _, .mapM K l g, _ => cost_reSampC f (.mapM K l g)
  | _, _, .consumeFirstM K l p mk, _ => cost_reSampC f (.consumeFirstM K l p mk)
  | _, _, .foldM K l z g, _ => cost_reSampC f (.foldM K l z g)

private theorem costAtS_caseSum_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps I (a :: Γ) R) (r : Comp pqAtomicOps I (b :: Γ) R)
    (ρ : Env Γ) {x : a.denote} (hx : e.eval ρ = .inl x) :
    costAtS (.caseSum e l r) ρ = e.cost + costAtS l (.cons x ρ) + 1 := by
  simp only [costAtS, hx]

private theorem costAtS_caseSum_inr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps I (a :: Γ) R) (r : Comp pqAtomicOps I (b :: Γ) R)
    (ρ : Env Γ) {y : b.denote} (hy : e.eval ρ = .inr y) :
    costAtS (.caseSum e l r) ρ = e.cost + costAtS r (.cons y ρ) + 1 := by
  simp only [costAtS, hy]

private theorem costAtS_dispatchKeyIndQ_ro_le {C : ChallengerOracle} (S : Setup)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q)
    (a1 : Comp pqAtomicOps (pqAuthChalIface C) (_root_.ReductionDsl.FinT S.N_id :: Γ) R)
    (a2 : Comp pqAtomicOps (pqAuthChalIface C) (_root_.ReductionDsl.FinT S.N_id :: Γ) R)
    (a3 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv) :: Γ) R)
    (a4 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (_root_.ReductionDsl.FinT S.N_opk)) :: Γ) R)
    (a5 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_send_opk) _root_.ReductionDsl.bundleT) :: Γ) R)
    (a6 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_send_no_opk) _root_.ReductionDsl.bundleT) :: Γ) R)
    (a7 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (.prod (_root_.ReductionDsl.FinT S.N_opk) _root_.ReductionDsl.hdrT)) :: Γ) R)
    (a8 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (.prod (_root_.ReductionDsl.FinT S.N_no_opk) _root_.ReductionDsl.hdrT)) :: Γ) R)
    (a9 : Comp pqAtomicOps (pqAuthChalIface C) (_root_.ReductionDsl.sidT S :: Γ) R)
    (a10 : Comp pqAtomicOps (pqAuthChalIface C) (PB 192 :: Γ) R)
    (a11 : Comp pqAtomicOps (pqAuthChalIface C) (.unit :: Γ) R)
    (a12 : Comp pqAtomicOps (pqAuthChalIface C) (_root_.ReductionDsl.sidT S :: Γ) R)
    (a13 : Comp pqAtomicOps (pqAuthChalIface C) (PB 32 :: Γ) R)
    (a14 : Comp pqAtomicOps (pqAuthChalIface C) (.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv) :: Γ) R)
    (ρ : Env Γ) (sec : Bytes) (hq : qE.eval ρ = (pqKeyIndCodec S).qenc (.roQuery sec)) :
    costAtS (dispatchKeyIndQ (I := pqAuthChalIface C) S qE
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) ρ ≤
      qE.cost + a10.cost + 40 := by
  unfold dispatchKeyIndQ
  rw [costAtS_caseSum_inr (hy := hq)]
  rw [costAtS_caseSum_inr (hy := rfl)]
  rw [costAtS_caseSum_inr (hy := rfl)]
  rw [costAtS_caseSum_inr (hy := rfl)]
  rw [costAtS_caseSum_inr (hy := rfl)]
  rw [costAtS_caseSum_inr (hy := rfl)]
  rw [costAtS_caseSum_inr (hy := rfl)]
  rw [costAtS_caseSum_inr (hy := rfl)]
  rw [costAtS_caseSum_inr (hy := rfl)]
  rw [costAtS_caseSum_inl (hx := rfl)]
  have hv0 : ∀ {Δ u}, (Expr.v0 : Expr pqAtomicOps (u :: Δ) u).cost = 1 := fun {_ _} => rfl
  rw [hv0, hv0, hv0, hv0, hv0, hv0, hv0, hv0, hv0]
  have hstep : ∀ {k a b : ℕ}, a ≤ b → k + a + 1 ≤ k + b + 1 := fun h => by omega
  refine le_trans ?_ (by omega : qE.cost + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + a10.cost + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 ≤ qE.cost + a10.cost + 40)
  refine hstep (hstep (hstep (hstep (hstep (hstep (hstep (hstep (hstep (hstep ?_)))))))))
  refine (costAtS_le_cost _ _).trans ?_
  simp only [comp_cost_rename, le_refl]

theorem costAtS_reSampC_kemCcaHandle_ro_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) {w : ℕ} (hw0 : 0 < w)
    (st : (hndlStateT S).denote) (sec : Bytes) :
    costAtS (reSampC (pqBaseSampFn w hw0) (hndlKemCcaHandleC S b roMode allowRevealDh))
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤ 500 := by
  rw [costAtS_reSampC]
  dsimp only [hndlKemCcaHandleC]
  have hRo := cost_roQueryArm_le (C := kemCcaOracle) S roMode
  refine (costAtS_dispatchKeyIndQ_ro_le (C := kemCcaOracle) S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sec rfl).trans ?_
  have hqC : (Expr.var (.succ .zero) : Expr pqAtomicOps [hndlStateT S, keyIndQT S] (keyIndQT S)).cost = 1 := rfl
  omega

theorem costAtS_reSampC_hkdfPrfHandle_ro_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) {w : ℕ} (hw0 : 0 < w)
    (st : (hndlStateT S).denote) (sec : Bytes) :
    costAtS (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfHandleC S b roMode allowRevealDh))
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤ 500 := by
  rw [costAtS_reSampC]
  dsimp only [hndlHkdfPrfHandleC]
  have hRo := cost_roQueryArm_le (C := hkdfPrfOracle) S roMode
  refine (costAtS_dispatchKeyIndQ_ro_le (C := hkdfPrfOracle) S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sec rfl).trans ?_
  have hqC : (Expr.var (.succ .zero) : Expr pqAtomicOps [hndlStateT S, keyIndQT S] (keyIndQT S)).cost = 1 := rfl
  omega

end CostBounds

/-! ## §4. Canonical `hndlRC`, `hndlKs`, Static Fuels, `hp ≤ pqCanonHm`, `RSer` Time, & `HndlTightCert1` -/

section StaticFuelsAndCert

/-- Split-cost certificate for HNDL `KemIndCca` and `HkdfPrf` active reductions. -/
@[expose] def hndlArmSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let mOn := activeMOn S b
  ⟨1000 * (mOn * (mOn + 1)) + 1000, 1000 * (mOn + 1), 1000⟩

theorem hndlArmSplitNums_split_le (S : Setup) (b : QueryBudget) :
    let s := hndlArmSplitNums S b
    s.cFix + keyIndKindCounts b 0 * s.cOn + keyIndKindCounts b 1 * s.cOff ≤
      stepCostBudgetSplitRAM S b b.q_ro := by
  have hDec := stepCostBudgetSplitRAM_decomp S b b.q_ro
  dsimp only [hndlArmSplitNums, activeMOn, keyIndKindCounts] at hDec ⊢
  set M_on := min b.q_on b.q_total
  set M_off := min b.q_ro b.q_total
  have h1 : 1000 * (M_on * (M_on + 1)) + 1000 + M_on * (1000 * (M_on + 1)) + M_off * 1000 =
      2000 * (M_on * (M_on + 1)) + 1000 + 1000 * M_off := by ring
  rw [h1]
  have hA : 2000 * (M_on * (M_on + 1)) ≤ 587776 * (M_on * (M_on + 1)) :=
    Nat.mul_le_mul_right _ (by decide)
  have hB : 1000 * M_off ≤ 40960 * M_off := Nat.mul_le_mul_right _ (by decide)
  omega

/-- Canonical `finish` `xMax` bound for `hndlFinishQuadC`. -/
@[expose] def hndlXFin (S : Setup) (b : QueryBudget) : ℕ :=
  1000000000 + 500000000 * (activeMOn S b * (activeMOn S b + 1))

/-- Canonical per-kind fuel list `[k₀, k₁]` (`mult = 8000`, `kSl0 = 250`, `kSl1 = 150`,
`constOn = 6800050000`). -/
@[expose] def hndlKs (S : Setup) (b : QueryBudget) (n : ℕ) : List ℕ :=
  pqCanonKindList 8000 (activeMOn S b) n 250 150 6800050000 (hndlArmSplitNums S b)

/-- Complete 1-stage `RedCode` bundle using `hndlHandlePC` (with `HSerI` `hndlKeyIndRSer`) for the
step phase and `natInitPC` / `natFinishPC` for `init` / `finish`. -/
@[expose] def hndlRC {O : Ops pqAtomicSig} {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    {w : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} (hw : 0 < w)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (FB HB xI xS xF tDI tSI tDS tSS tDF tSF : ℕ)
    (LX : Lay rIn) (hLX : LayW w LX) (SA : NSerI w enc regLen aIn [])
    (LQ : Lay Cd.Q) (hLQ : LayW w LQ) (SR : DhRespSer.HSerI w enc regLen Cd.R [])
    (LB : Lay aOut) (hLB : LayW w LB) (SO : NSerI w enc regLen out [])
    (dst : ℕ := 3) : RedCode where
  init := natInitPC hw FB HB (compReq E EC R.init) xI
    (compLen E EC R.init) tDI tSI LX hLX SA dst
  step := hndlHandlePC hw FB (compReq E EC R.handle) xS
    (compLen E EC R.handle) tDS tSS LQ hLQ SR dst
  fin := natFinishPC hw FB (compReq E EC R.finish) xF
    (compLen E EC R.finish) tDF tSF LB hLB SO dst

/-- Concrete `hndlRC` instantiation for HNDL `KeyInd` reductions at canonical `FB, HB, xI, xS, xF,
tDI, tSI, tDS, tSS, tDF, tSF` (`constSS = 50000000`). -/
@[expose] def hndlCanonRC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn : Ty pqAtomicSig} {S : Setup} {w : ℕ} (hw : 0 < w) (hw64 : 64 ≤ w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX) (b : QueryBudget) (n nIO : ℕ) : RedCode :=
  hndlRC hw E EC R
    (pqCanonFB w nIO) (pqCanonHB w nIO)
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (hndlXFin S b)
    (70 * (nIO + 1) + 30000) 10000
    (70 * (n + 1) + 30000) (26 * (n + 1) + 50000000)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    LX hLX (unitSer w []) (keyIndQLay S) (layW_keyIndQ S hw64) (hndlKeyIndRSer w [])
    Computational.Proofs.WordRAM.Native.PqPhaseLaySer.boolLay (layW_bool w) (boolSer w []) 3

/-- Canonical per-kind heap delta schedule shared by HNDL `KemIndCca` and `HkdfPrf` reductions. -/
@[expose] def hndlDelta (S : Setup) (b : QueryBudget) (n : ℕ) : Fin 2 → ℕ :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.pqCanonDelta
    8000 (activeMOn S b) n 250 150 6800050000 (hndlArmSplitNums S b)

theorem hndlCanonRC_step_def {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {rIn : Ty pqAtomicSig} {S : Setup} {w : ℕ}
    (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX) (b : QueryBudget) (n nIO : ℕ) :
    (hndlCanonRC hw0 hw64 E EC R LX hLX b n nIO).step =
      hndlHandlePC hw0 (pqCanonFB w nIO)
        (compReq E EC R.handle)
        (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (compLen E EC R.handle)
        (70 * (n + 1) + 30000) (26 * (n + 1) + 50000000)
        (keyIndQLay S) (layW_keyIndQ S hw64) (hndlKeyIndRSer w []) 3 := rfl

theorem hndlCanonRC_step_parts {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {rIn : Ty pqAtomicSig} {S : Setup} {w : ℕ}
    (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX) (b : QueryBudget) (n nIO : ℕ) :
    let stp := (hndlCanonRC hw0 hw64 E EC R LX hLX b n nIO).step
    stp.tPre = (70 * (n + 1) + 30000) + 5 ∧
    stp.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1) ∧
    stp.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)) :=
  ⟨rfl, rfl, rfl⟩

theorem hndlKs_getD_0 (S : Setup) (b : QueryBudget) (n d : ℕ) :
    (hndlKs S b n).getD 0 d =
      8000 * (1000 * (activeMOn S b + 1)) + 4000000000 * (activeMOn S b + 1) +
        250 * (n + 1) + 6800050000 := by
  simp only [hndlKs, hndlArmSplitNums,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels.pqCanonKindList, List.getD_cons_zero]

theorem hndlKs_getD_1 (S : Setup) (b : QueryBudget) (n d : ℕ) :
    (hndlKs S b n).getD 1 d =
      8000 * 1000 + 400000000 + 150 * (n + 1) + 400000 := by
  simp only [hndlKs, hndlArmSplitNums,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels.pqCanonKindList,
    List.getD_cons_succ, List.getD_cons_zero]

theorem stepFuel_kind0_le {S : Setup} {b : QueryBudget} {w n mOn mDh cHdl tB0 : ℕ}
    (rcStep : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
    (hPre : rcStep.tPre = (70 * (n + 1) + 30000) + 5)
    (hXMax : rcStep.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hSuf : rcStep.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)))
    (t : KeyIndQuery S) (hkind : (_root_.SignalPqxdh.Security.RAM.keyIndGame S).kind t = (0 : Fin 2).val)
    (hHdl : cHdl ≤ 50000 * (mOn + 1)) (hmOn : mOn = activeMOn S b) (hmDh : mDh = activeMDh S b)
    (htB0 : tB0 = 35 * cHdl + (3999000000 * (mOn + 1) + 150 * (n + 1))) :
    ((70 * (n + 1) + 30000) + 5) + tB0 + (7 + (2 + 2 * (10000 * mDh + 50000000))) + 1 ≤
      _root_.MainSecurity.stepFuel w (rcStep.tPre + (35 * cHdl + rcStep.xMax) + rcStep.tSuf + 1)
        (hndlKs S b n) (_root_.SignalPqxdh.Security.RAM.keyIndGame S) t := by
  subst hmOn hmDh htB0
  rw [hPre, hXMax, hSuf]
  have hMleQ : activeMOn S b ≤ b.q_total := Nat.min_le_right _ _
  have hDhLeM : activeMDh S b ≤ activeMOn S b := Nat.min_le_left _ _
  refine Computational.Proofs.WordRAM.Form1.KindFuel.le_stepFuel (by omega) ?_
  rw [hkind]
  have h0 : ((0 : Fin 2).val) = 0 := rfl
  rw [h0, hndlKs_getD_0]
  omega

theorem stepFuel_kind1_le {S : Setup} {b : QueryBudget} {w n cHdl : ℕ}
    (rcStep : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
    (hPre : rcStep.tPre = (70 * (n + 1) + 30000) + 5)
    (hXMax : rcStep.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hSuf : rcStep.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)))
    (t : KeyIndQuery S) (hkind : (_root_.SignalPqxdh.Security.RAM.keyIndGame S).kind t = (1 : Fin 2).val) :
    ((70 * (n + 1) + 30000) + 5) + (35 * 500 + (49 * (n + 1) + 9100000)) +
      (7 + (2 + 2 * 15000000)) + 1 ≤
      _root_.MainSecurity.stepFuel w (rcStep.tPre + (35 * cHdl + rcStep.xMax) + rcStep.tSuf + 1)
        (hndlKs S b n) (_root_.SignalPqxdh.Security.RAM.keyIndGame S) t := by
  rw [hPre, hXMax, hSuf]
  refine Computational.Proofs.WordRAM.Form1.KindFuel.le_stepFuel (by omega) ?_
  rw [hkind]
  have h1 : ((1 : Fin 2).val) = 1 := rfl
  rw [h1, hndlKs_getD_1]
  omega

private theorem quad_mono_loc {a c : ℕ} (h : a ≤ c) : a * (a + 1) ≤ c * (c + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right h 1)

private theorem io_linear_bound_loc {q n nIO kQ kF : ℕ} (hn : n ≤ nIO)
    (hkQ : kQ ≤ 500) (hkF : kF ≤ 500) :
    kF * (nIO + 1) + q * (kQ * (n + 1)) ≤ 500 * ((q + 1) * (nIO + 1)) := by
  have h1 : kF * (nIO + 1) ≤ 500 * (nIO + 1) := Nat.mul_le_mul_right _ hkF
  have h2 : q * (kQ * (n + 1)) ≤ q * (500 * (nIO + 1)) :=
    Nat.mul_le_mul_left q (Nat.mul_le_mul hkQ (Nat.add_le_add_right hn 1))
  have e : 500 * ((q + 1) * (nIO + 1)) = 500 * (nIO + 1) + q * (500 * (nIO + 1)) := by ring
  rw [e]; exact Nat.add_le_add h1 h2

private theorem io_split_bound_loc {q c0 c1 n nIO k0 k1 kF : ℕ}
    (hn : n ≤ nIO) (hc0 : c0 ≤ q) (hc1 : c1 ≤ q)
    (hk01 : k0 + k1 ≤ 500) (hkF : kF ≤ 500) :
    kF * (nIO + 1) + c0 * (k0 * (n + 1)) + c1 * (k1 * (n + 1)) ≤
      500 * ((q + 1) * (nIO + 1)) := by
  have hF : kF * (nIO + 1) ≤ 500 * (nIO + 1) := Nat.mul_le_mul_right _ hkF
  have h0 : c0 * (k0 * (n + 1)) ≤ q * (k0 * (nIO + 1)) :=
    Nat.mul_le_mul hc0 (Nat.mul_le_mul_left k0 (Nat.add_le_add_right hn 1))
  have h1 : c1 * (k1 * (n + 1)) ≤ q * (k1 * (nIO + 1)) :=
    Nat.mul_le_mul hc1 (Nat.mul_le_mul_left k1 (Nat.add_le_add_right hn 1))
  have h01 : q * (k0 * (nIO + 1)) + q * (k1 * (nIO + 1)) ≤ q * (500 * (nIO + 1)) := by
    have e : q * (k0 * (nIO + 1)) + q * (k1 * (nIO + 1)) = q * ((k0 + k1) * (nIO + 1)) := by ring
    rw [e]; exact Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hk01)
  have e : 500 * ((q + 1) * (nIO + 1)) = 500 * (nIO + 1) + q * (500 * (nIO + 1)) := by ring
  rw [e]; exact le_trans (by omega : _ ≤ 500 * (nIO + 1) + (q * (k0 * (nIO + 1)) + q * (k1 * (nIO + 1))))
    (Nat.add_le_add_left h01 _)

/-- **All 3 static transducer fuel obligations for `hndlCanonRC` + `hndlKs`** (`tStep ≤ pqCanonTUnif`,
`tInit + q * tStep + tFin ≤ pqCanonTUnif`, and `RAMKindBudget ... pqCanonTSplit`). -/
theorem hndlCanonRC_all_fuels_ok {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn : Ty pqAtomicSig} (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hw64 : 64 ≤ w) (hn512 : 512 ≤ n) (hn : n ≤ nIO)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool .bool)
    (LX : Lay rIn) (hLX : LayW w LX)
    (hInitC : R.init.cost ≤ 3 * activeMOn S b + 5000)
    (hHdlC : R.handle.cost ≤ 50000 * (activeMOn S b + 1))
    (hFinC : R.finish.cost ≤ 50000 * (activeMOn S b * (activeMOn S b + 1)) + 10000) :
    let P := withKindFuels
      (compileRedB 35 w E EC R (hndlCanonRC (by omega) hw64 E EC R LX hLX b n nIO))
      (hndlKs S b n)
    P.tStep ≤ pqCanonTUnif S b nIO ∧
    P.tInit + b.q_total * P.tStep + P.tFin ≤ pqCanonTUnif S b nIO ∧
    RAMKindBudget P w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro nIO) := by
  set M := activeMOn S b
  set s := hndlArmSplitNums S b
  set rc := hndlCanonRC (by omega) hw64 E EC R LX hLX b n nIO
  have hc0 : keyIndKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have hc1 : keyIndKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  have hMeq : M = keyIndKindCounts b 0 := rfl
  have hMle : M ≤ b.q_total := hc0
  have hpc : rc.init.tPre = 1 + (70 * (nIO + 1) + 30000 + 5) ∧
      rc.init.tSuf = 7 + (2 + 2 * 10000) ∧ rc.init.xMax = 1000000000 ∧
      rc.step.tPre = (70 * (n + 1) + 30000) + 5 ∧
      rc.step.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 50000000)) ∧
      rc.step.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1) ∧
      rc.fin.tPre = 70 * (nIO + 1) + 30000 + 5 ∧
      rc.fin.tSuf = 3 + (2 + 2 * (100 * (nIO + 1) + 40000000)) ∧ rc.fin.xMax = hndlXFin S b :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hHdl : 35 * R.handle.cost ≤ 12000 * stepCostBudgetRAM S b := by
    have h1 : 35 * R.handle.cost ≤ 35 * (50000 * (b.q_total + 1)) := by omega
    have h2 : 35 * (50000 * (b.q_total + 1)) ≤ 12000 * (587776 * (b.q_total + 1)) := by
      have e1 : 35 * (50000 * (b.q_total + 1)) = 1750000 * (b.q_total + 1) := by ring
      have e2 : 12000 * (587776 * (b.q_total + 1)) = 7053312000 * (b.q_total + 1) := by ring
      rw [e1, e2]; exact Nat.mul_le_mul_right _ (by decide)
    exact h1.trans (h2.trans (Nat.mul_le_mul_left 12000 (stepCostBudgetRAM_lin_lb S b)))
  have hTot : 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤
      12000 * stepCostBudgetRAM S b := by
    have hDec := stepCostBudgetRAM_decomp_full S b
    have hMH : b.q_total * R.handle.cost ≤ 50000 * (b.q_total * (b.q_total + 1)) := by
      have hm := Nat.mul_le_mul_left b.q_total (hHdlC.trans (by omega : 50000 * (M + 1) ≤ 50000 * (b.q_total + 1)))
      have e : b.q_total * (50000 * (b.q_total + 1)) = 50000 * (b.q_total * (b.q_total + 1)) := by ring
      rwa [e] at hm
    have hFQ : R.finish.cost ≤ 50000 * (b.q_total * (b.q_total + 1)) + 10000 :=
      hFinC.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 50000 (quad_mono_loc hMle)) 10000)
    have h1 : 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤
        3500000 * (b.q_total * (b.q_total + 1)) + 105 * b.q_total + 525000 := by omega
    have h2 : 3500000 * (b.q_total * (b.q_total + 1)) + 105 * b.q_total + 525000 ≤
        12000 * (587776 * (b.q_total * (b.q_total + 1)) + 587776 * b.q_total + 587776) := by
      have e : 12000 * (587776 * (b.q_total * (b.q_total + 1)) + 587776 * b.q_total + 587776) =
          7053312000 * (b.q_total * (b.q_total + 1)) + 7053312000 * b.q_total + 7053312000 := by ring
      rw [e]
      have ha : 3500000 * (b.q_total * (b.q_total + 1)) ≤ 7053312000 * (b.q_total * (b.q_total + 1)) :=
        Nat.mul_le_mul_right _ (by decide)
      have hb : 105 * b.q_total ≤ 7053312000 * b.q_total := Nat.mul_le_mul_right _ (by decide)
      omega
    exact h1.trans (h2.trans (Nat.mul_le_mul_left 12000 hDec))
  have hFix : 35 * (R.init.cost + R.finish.cost) ≤ 8000 * s.cFix + 200000000 := by
    have hMquad : M ≤ M * (M + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos M)
    change 35 * (R.init.cost + R.finish.cost) ≤ 8000 * (1000 * (M * (M + 1)) + 1000) + 200000000
    omega
  have hSplit := hndlArmSplitNums_split_le S b
  refine ⟨?_, ?_, ?_⟩
  · simp only [withKindFuels_tStep, compileRedB_tStep, hpc.2.2.2.1, hpc.2.2.2.2.1, hpc.2.2.2.2.2.1]
    have hLin := stepCostBudgetRAM_lin_lb S b
    have hEx : 4000000000 * (b.q_total + 1) + 100030015 ≤ 20000 * (587776 * (b.q_total + 1)) := by
      have h1 : 100030015 ≤ 7755520000 * (b.q_total + 1) :=
        le_trans (by decide : 100030015 ≤ 7755520000) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have e : 4000000000 * (b.q_total + 1) + 7755520000 * (b.q_total + 1) =
          20000 * (587776 * (b.q_total + 1)) := by ring
      rw [← e]; exact Nat.add_le_add_left h1 _
    have hCost : 35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 100030015) ≤
        32000 * stepCostBudgetRAM S b := by
      have h20 := hEx.trans (Nat.mul_le_mul_left 20000 hLin)
      have e : 12000 * stepCostBudgetRAM S b + 20000 * stepCostBudgetRAM S b =
          32000 * stepCostBudgetRAM S b := by ring
      rw [← e]; exact Nat.add_le_add hHdl h20
    have hIO : 272 * (n + 1) ≤ 500 * ((b.q_total + 1) * (nIO + 1)) := by
      have h0 := io_linear_bound_loc (q := b.q_total) (kQ := 0) (kF := 272) hn (by decide) (by decide)
      have h272 : 272 * (n + 1) ≤ 272 * (nIO + 1) := Nat.mul_le_mul_left 272 (by omega)
      exact h272.trans ((Nat.le_add_right _ _).trans h0)
    unfold pqCanonTUnif
    have lhs_eq : ((70 * (n + 1) + 30000) + 5) +
        (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 50000000))) + 1 =
        (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 100030015)) + 272 * (n + 1) := by ring
    rw [lhs_eq]; exact Nat.add_le_add hCost hIO
  · simp only [withKindFuels_tInit, withKindFuels_tStep, withKindFuels_tFin, compileRedB_tInit,
      compileRedB_tStep, compileRedB_tFin, hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.1,
      hpc.2.2.2.2.1, hpc.2.2.2.2.2.1, hpc.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2]
    have hDec := stepCostBudgetRAM_decomp_full S b
    have hxFin_q : hndlXFin S b ≤ 1000000000 + 500000000 * (b.q_total * (b.q_total + 1)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (quad_mono_loc hMle)) _
    have hEx1 : b.q_total * (4000000000 * (b.q_total + 1) + 100030015) +
        500000000 * (b.q_total * (b.q_total + 1)) ≤
        11755520000 * (b.q_total * (b.q_total + 1)) := by
      have h1 : 4000000000 * (b.q_total + 1) + 100030015 ≤ 11255520000 * (b.q_total + 1) := by
        have hc : 100030015 ≤ 7255520000 * (b.q_total + 1) :=
          le_trans (by decide : 100030015 ≤ 7255520000) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have e : 4000000000 * (b.q_total + 1) + 7255520000 * (b.q_total + 1) =
            11255520000 * (b.q_total + 1) := by ring
        rw [← e]; exact Nat.add_le_add_left hc _
      have hm := Nat.mul_le_mul_left b.q_total h1
      have e2 : b.q_total * (11255520000 * (b.q_total + 1)) +
          500000000 * (b.q_total * (b.q_total + 1)) =
          11755520000 * (b.q_total * (b.q_total + 1)) := by ring
      rw [← e2]; exact Nat.add_le_add_right hm _
    have hEx2 : (2080080027 : ℕ) ≤ 20000 * 587776 := by decide
    have hEx : (b.q_total * (4000000000 * (b.q_total + 1) + 100030015) +
        500000000 * (b.q_total * (b.q_total + 1))) + 2080080027 ≤
        20000 * stepCostBudgetRAM S b := by
      refine le_trans (Nat.add_le_add hEx1 hEx2) ?_
      have e : 11755520000 * (b.q_total * (b.q_total + 1)) + 20000 * 587776 ≤
          20000 * (587776 * (b.q_total * (b.q_total + 1)) + 587776 * b.q_total + 587776) := by
        have e1 : 20000 * (587776 * (b.q_total * (b.q_total + 1)) + 587776 * b.q_total + 587776) =
            11755520000 * (b.q_total * (b.q_total + 1)) + 11755520000 * b.q_total + 20000 * 587776 := by ring
        omega
      exact e.trans (Nat.mul_le_mul_left 20000 hDec)
    have hCost : 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) +
        ((b.q_total * (4000000000 * (b.q_total + 1) + 100030015) +
          500000000 * (b.q_total * (b.q_total + 1))) + 2080080027) ≤
        32000 * stepCostBudgetRAM S b := by
      have e : 12000 * stepCostBudgetRAM S b + 20000 * stepCostBudgetRAM S b =
          32000 * stepCostBudgetRAM S b := by ring
      rw [← e]; exact Nat.add_le_add hTot hEx
    have hIO := io_linear_bound_loc (q := b.q_total) (kQ := 272) (kF := 340) hn (by decide) (by decide)
    unfold pqCanonTUnif
    have hSub :
        ((1 + (70 * (nIO + 1) + 30000 + 5)) + (35 * R.init.cost + 1000000000) +
          (7 + (2 + 2 * 10000)) + 1) +
        b.q_total * (((70 * (n + 1) + 30000) + 5) +
          (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 50000000))) + 1) +
        ((70 * (nIO + 1) + 30000 + 5) + (35 * R.finish.cost + hndlXFin S b) +
          (3 + (2 + 2 * (100 * (nIO + 1) + 40000000))) + 1) ≤
        ((1 + (70 * (nIO + 1) + 30000 + 5)) + (35 * R.init.cost + 1000000000) +
          (7 + (2 + 2 * 10000)) + 1) +
        b.q_total * (((70 * (n + 1) + 30000) + 5) +
          (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 50000000))) + 1) +
        ((70 * (nIO + 1) + 30000 + 5) +
          (35 * R.finish.cost + (1000000000 + 500000000 * (b.q_total * (b.q_total + 1)))) +
          (3 + (2 + 2 * (100 * (nIO + 1) + 40000000))) + 1) :=
      Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.add_le_add_left hxFin_q _) _) _) _) _
    refine hSub.trans ?_
    have lhs_eq :
        ((1 + (70 * (nIO + 1) + 30000 + 5)) + (35 * R.init.cost + 1000000000) +
          (7 + (2 + 2 * 10000)) + 1) +
        b.q_total * (((70 * (n + 1) + 30000) + 5) +
          (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 50000000))) + 1) +
        ((70 * (nIO + 1) + 30000 + 5) +
          (35 * R.finish.cost + (1000000000 + 500000000 * (b.q_total * (b.q_total + 1)))) +
          (3 + (2 + 2 * (100 * (nIO + 1) + 40000000))) + 1) =
        (35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) +
          ((b.q_total * (4000000000 * (b.q_total + 1) + 100030015) +
            500000000 * (b.q_total * (b.q_total + 1))) + 2080080027)) +
        (340 * (nIO + 1) + b.q_total * (272 * (n + 1))) := by ring
    rw [lhs_eq]; exact Nat.add_le_add hCost hIO
  · refine ramKindBudget_two (compileRedB 35 w E EC R rc) _ _ w n (keyIndKindCounts b) _ ?_
    simp only [compileRedB_tInit, compileRedB_tFin, hpc.1, hpc.2.1, hpc.2.2.1,
      hpc.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2]
    have hio := ramKindIO_le w n hw64 hn512
    have h0_io := Nat.mul_le_mul_left (keyIndKindCounts b 0)
      (Nat.add_le_add_left hio (8000 * s.cOn + 4000000000 * (M + 1) + 250 * (n + 1) + 6800050000))
    have h1_io := Nat.mul_le_mul_left (keyIndKindCounts b 1)
      (Nat.add_le_add_left hio (8000 * s.cOff + 400000000 + 150 * (n + 1) + 400000))
    have hFlSplit : 587776 ≤ stepCostBudgetSplitRAM S b b.q_ro :=
      le_trans (Nat.le_add_left 587776 _)
        (le_trans (Nat.le_add_right _ _) (stepCostBudgetSplitRAM_decomp S b b.q_ro))
    have hCostPart : 35 * (R.init.cost + R.finish.cost) +
        keyIndKindCounts b 0 * (8000 * s.cOn) + keyIndKindCounts b 1 * (8000 * s.cOff) ≤
        12000 * stepCostBudgetSplitRAM S b b.q_ro := by
      have hA : 35 * (R.init.cost + R.finish.cost) +
          keyIndKindCounts b 0 * (8000 * s.cOn) + keyIndKindCounts b 1 * (8000 * s.cOff) ≤
          8000 * (s.cFix + keyIndKindCounts b 0 * s.cOn + keyIndKindCounts b 1 * s.cOff) + 200000000 := by
        have e : 8000 * (s.cFix + keyIndKindCounts b 0 * s.cOn + keyIndKindCounts b 1 * s.cOff) + 200000000 =
            (8000 * s.cFix + 200000000) +
              (keyIndKindCounts b 0 * (8000 * s.cOn) + keyIndKindCounts b 1 * (8000 * s.cOff)) := by ring
        rw [e, Nat.add_assoc]; exact Nat.add_le_add_right hFix _
      have hSlack : 200000000 ≤ 4000 * stepCostBudgetSplitRAM S b b.q_ro :=
        le_trans (by decide : 200000000 ≤ 4000 * 587776) (Nat.mul_le_mul_left 4000 hFlSplit)
      have h8 : 8000 * (s.cFix + keyIndKindCounts b 0 * s.cOn + keyIndKindCounts b 1 * s.cOff) ≤
          8000 * stepCostBudgetSplitRAM S b b.q_ro := Nat.mul_le_mul_left 8000 hSplit
      have e2 : 8000 * stepCostBudgetSplitRAM S b b.q_ro + 4000 * stepCostBudgetSplitRAM S b b.q_ro =
          12000 * stepCostBudgetSplitRAM S b b.q_ro := by ring
      exact hA.trans ((Nat.add_le_add h8 hSlack).trans (le_of_eq e2))
    have hDec := stepCostBudgetSplitRAM_decomp S b b.q_ro
    change 587776 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) + 587776 +
        40960 * keyIndKindCounts b 1 ≤ stepCostBudgetSplitRAM S b b.q_ro at hDec
    have hEx0 : keyIndKindCounts b 0 * (4000000000 * (keyIndKindCounts b 0 + 1) + 6800050000) +
        500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) ≤
        11755520000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) := by
      have h1 : 4000000000 * (keyIndKindCounts b 0 + 1) + 6800050000 ≤
          11255520000 * (keyIndKindCounts b 0 + 1) := by
        have hc : 6800050000 ≤ 7255520000 * (keyIndKindCounts b 0 + 1) :=
          le_trans (by decide : 6800050000 ≤ 7255520000) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have e : 4000000000 * (keyIndKindCounts b 0 + 1) + 7255520000 * (keyIndKindCounts b 0 + 1) =
            11255520000 * (keyIndKindCounts b 0 + 1) := by ring
        rw [← e]; exact Nat.add_le_add_left hc _
      have hm := Nat.mul_le_mul_left (keyIndKindCounts b 0) h1
      have e2 : keyIndKindCounts b 0 * (11255520000 * (keyIndKindCounts b 0 + 1)) +
          500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) =
          11755520000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) := by ring
      rw [← e2]; exact Nat.add_le_add_right hm _
    have hExF : (2080080027 : ℕ) ≤ 20000 * 587776 := by decide
    have hEx1 : keyIndKindCounts b 1 * 400400000 ≤ 819200000 * keyIndKindCounts b 1 := by
      rw [Nat.mul_comm (keyIndKindCounts b 1) 400400000]
      exact Nat.mul_le_mul_right _ (by decide)
    have hExPart : (keyIndKindCounts b 0 * (4000000000 * (keyIndKindCounts b 0 + 1) + 6800050000) +
        500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1))) + 2080080027 +
        keyIndKindCounts b 1 * 400400000 ≤
        20000 * stepCostBudgetSplitRAM S b b.q_ro := by
      refine le_trans (Nat.add_le_add (Nat.add_le_add hEx0 hExF) hEx1) ?_
      have e : 11755520000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) + 20000 * 587776 +
          819200000 * keyIndKindCounts b 1 =
          20000 * (587776 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) + 587776 +
            40960 * keyIndKindCounts b 1) := by ring
      rw [e]; exact Nat.mul_le_mul_left 20000 hDec
    have hBudgetPart : (35 * (R.init.cost + R.finish.cost) +
        keyIndKindCounts b 0 * (8000 * s.cOn) + keyIndKindCounts b 1 * (8000 * s.cOff)) +
        ((keyIndKindCounts b 0 * (4000000000 * (keyIndKindCounts b 0 + 1) + 6800050000) +
          500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1))) + 2080080027 +
          keyIndKindCounts b 1 * 400400000) ≤
        32000 * stepCostBudgetSplitRAM S b b.q_ro := by
      have e : 12000 * stepCostBudgetSplitRAM S b b.q_ro + 20000 * stepCostBudgetSplitRAM S b b.q_ro =
          32000 * stepCostBudgetSplitRAM S b b.q_ro := by ring
      rw [← e]; exact Nat.add_le_add hCostPart hExPart
    have hIOPart := io_split_bound_loc (q := b.q_total) (k0 := 250 + 18) (k1 := 150 + 18) (kF := 340)
      hn hc0 hc1 (by decide) (by decide)
    unfold pqCanonTSplit
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h0_io _) h1_io) _) ?_
    have lhs_eq :
        ((1 + (70 * (nIO + 1) + 30000 + 5)) + (35 * R.init.cost + 1000000000) +
          (7 + (2 + 2 * 10000)) + 1) +
        keyIndKindCounts b 0 * ((8000 * s.cOn + 4000000000 * (M + 1) + 250 * (n + 1) + 6800050000) +
          18 * (n + 1)) +
        keyIndKindCounts b 1 * ((8000 * s.cOff + 400000000 + 150 * (n + 1) + 400000) + 18 * (n + 1)) +
        ((70 * (nIO + 1) + 30000 + 5) + (35 * R.finish.cost + hndlXFin S b) +
          (3 + (2 + 2 * (100 * (nIO + 1) + 40000000))) + 1) =
        ((35 * (R.init.cost + R.finish.cost) +
          keyIndKindCounts b 0 * (8000 * s.cOn) + keyIndKindCounts b 1 * (8000 * s.cOff)) +
          ((keyIndKindCounts b 0 * (4000000000 * (keyIndKindCounts b 0 + 1) + 6800050000) +
            500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1))) + 2080080027 +
            keyIndKindCounts b 1 * 400400000)) +
        (340 * (nIO + 1) + keyIndKindCounts b 0 * ((250 + 18) * (n + 1)) +
          keyIndKindCounts b 1 * ((150 + 18) * (n + 1))) := by
      have hMeq' : activeMOn S b = keyIndKindCounts b 0 := rfl
      dsimp only [hndlXFin]; rw [hMeq, hMeq']; ring
    rw [lhs_eq]; exact Nat.add_le_add hBudgetPart hIOPart

/-- **Heap headroom `pqCanon1Hp ≤ pqCanonHm`** for any HNDL `KeyInd` reduction whose `init` and
`finish` costs satisfy our quadratic bounds (`c0 ≤ counts 0`, `c1 ≤ counts 1`). -/
theorem hndl_hp_le_hm (S : Setup) (b : QueryBudget) {w n nIO cInit cFin c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1)
    (hInitC : cInit ≤ 100 * activeMOn S b + 5000)
    (hFinC : cFin ≤ 50000 * (activeMOn S b * (activeMOn S b + 1)) + 10000) :
    pqCanon1Hp w nIO cInit cFin (hndlXFin S b) 8000 (keyIndKindCounts b 0) n 250 150 6800050000
      (hndlArmSplitNums S b) c0 c1 ≤ pqCanonHm S b b.q_ro nIO n := by
  have hFix : 35 * (cInit + cFin) ≤ 8000 * (hndlArmSplitNums S b).cFix + 200000000 := by
    dsimp only [hndlArmSplitNums]
    have hMquad : activeMOn S b ≤ activeMOn S b * (activeMOn S b + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hxFin : hndlXFin S b ≤ 1000000000 +
      500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) +
      50000000 * keyIndKindCounts b 1 + 60 * ((keyIndKindCounts b 0 + 1) * (n + 1)) := by
    dsimp only [hndlXFin, activeMOn, keyIndKindCounts]; omega
  exact canon1_hp_le_hm S b hw0 hn hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) hxFin (hndlArmSplitNums S b) hFix
    (hndlArmSplitNums_split_le S b)

/-! ### 4.1. Tight Per-Kind `hndlKeyIndRSer` Serializer Time Bounds (`tS₀`, `tS₁`) -/

private theorem encode_list_bytes32_len_loc (l : List Bytes) (h : ∀ x ∈ l, x.length = 32) :
    (BitCodec.encode l).length = 290 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : a.length = 32 := h a List.mem_cons_self
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      change (true :: (BitCodec.encode a ++ BitCodec.encode t)).length = _
      simp only [List.length_cons, List.length_append, encode_bytes_len, ha, ht]
      omega

private theorem encode_nat_tag_le_12_loc {k : ℕ} (hk : k ≤ 10) : (BitCodec.encode k).length ≤ 12 := by
  refine (encode_nat_length_le k).trans ?_
  interval_cases k <;> decide

private theorem encode_opt_u32_len_le_loc (o : Option UInt32) : (BitCodec.encode o).length ≤ 34 := by
  cases o with
  | none => rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_none_len]; decide
  | some u =>
      rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_some_len,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_session_len]
      decide

/-- Tight bit-length bound for `HndlRespInv S b 14563`: `≤ 290 * activeMDh S b + 787000`. -/
theorem hndlRespInv_bits_len_tight_le {S : Setup} {b : QueryBudget} {w : ℕ}
    {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespInv S b 14563 r) :
    ((hndlKeyIndRSer w []).bits r).length ≤ 290 * activeMDh S b + 787000 := by
  rw [hndlKeyIndRSer_bits w [] (KeyIndQuery.roQuery (S := S) []) r]
  rcases r with ⟨⟩ | ⟨a, c⟩ | a | ⟨a, c⟩ | bu | hdr | ⟨dk, hdr⟩ | ⟨⟩ | dk | ⟨l1, l2, l3, l4⟩ | sk
  · have ht := encode_nat_tag_le_12_loc (k := 0) (by decide)
    change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · have ht := encode_nat_tag_le_12_loc (k := 1) (by decide)
    have h1 := encode_bytes_len a; have h2 := encode_bytes_len c
    rcases hr with ⟨ha, hc⟩
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
    simp only [List.length_append]; omega
  · have ht := encode_nat_tag_le_12_loc (k := 2) (by decide)
    have h1 := encode_bytes_len a
    have ha : a.length ≤ 14563 := hr
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode a).length ≤ _
    simp only [List.length_append]; omega
  · have ht := encode_nat_tag_le_12_loc (k := 3) (by decide)
    have h1 := encode_bytes_len a; have h2 := encode_bytes_len c
    rcases hr with ⟨ha, hc⟩
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode c).length ≤ _
    simp only [List.length_append]; omega
  · rcases bu with ⟨ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig⟩
    rcases hr with ⟨h1, h2, h3, hOpk, h4, h5⟩
    dsimp only at h1 h2 h3 hOpk h4 h5; subst hOpk
    have ht := encode_nat_tag_le_12_loc (k := 4) (by decide)
    have hik := encode_bytes_len ik; have hspk := encode_bytes_len spk
    have hssig := encode_bytes_len ssig; have hpqpk := encode_bytes_len pqpk
    have hpqsig := encode_bytes_len pqsig
    have hsid := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_session_len sid
    have hpqid := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_session_len pqid
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode sid ++
      BitCodec.encode spk ++ BitCodec.encode ssig ++ BitCodec.encode (none : Option (UInt32 × Bytes)) ++
      BitCodec.encode pqid ++ BitCodec.encode pqpk ++ BitCodec.encode pqsig)).length ≤ _
    simp only [List.length_append,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_option_none_len]
    omega
  · rcases hdr with ⟨ik, ek, sid, opk?, pqid, ct⟩
    rcases hr with ⟨h1, h2, h3⟩; dsimp only at h1 h2 h3
    have ht := encode_nat_tag_le_12_loc (k := 5) (by decide)
    have ho := encode_opt_u32_len_le_loc opk?
    have hik := encode_bytes_len ik; have hek := encode_bytes_len ek; have hct := encode_bytes_len ct
    have hsid := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_session_len sid
    have hpqid := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_session_len pqid
    change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
      BitCodec.encode sid ++ BitCodec.encode opk? ++ BitCodec.encode pqid ++ BitCodec.encode ct)).length ≤ _
    simp only [List.length_append]; omega
  · rcases dk with ⟨rk, ck, pq⟩; rcases hdr with ⟨ik, ek, sid, opk?, pqid, ct⟩
    rcases hr with ⟨⟨hdk1, hdk2, hdk3⟩, h1, h2, h3⟩; dsimp only at hdk1 hdk2 hdk3 h1 h2 h3
    have ht := encode_nat_tag_le_12_loc (k := 6) (by decide)
    have ho := encode_opt_u32_len_le_loc opk?
    have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
    have hik := encode_bytes_len ik; have hek := encode_bytes_len ek; have hct := encode_bytes_len ct
    have hsid := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_session_len sid
    have hpqid := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_session_len pqid
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq) ++
      (BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode sid ++ BitCodec.encode opk? ++
        BitCodec.encode pqid ++ BitCodec.encode ct)).length ≤ _
    simp only [List.length_append]; omega
  · have ht := encode_nat_tag_le_12_loc (k := 7) (by decide)
    change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
  · rcases dk with ⟨rk, ck, pq⟩
    rcases hr with ⟨hdk1, hdk2, hdk3⟩; dsimp only at hdk1 hdk2 hdk3
    have ht := encode_nat_tag_le_12_loc (k := 8) (by decide)
    have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq)).length ≤ _
    simp only [List.length_append]; omega
  · rcases hr with ⟨hSum, h1, h2, h3, h4⟩
    have ht := encode_nat_tag_le_12_loc (k := 9) (by decide)
    change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode l1 ++ BitCodec.encode l2 ++
      BitCodec.encode l3 ++ BitCodec.encode l4).length ≤ _
    simp only [List.length_append, encode_list_bytes32_len_loc l1 h1,
      encode_list_bytes32_len_loc l2 h2, encode_list_bytes32_len_loc l3 h3,
      encode_list_bytes32_len_loc l4 h4]
    omega
  · have ht := encode_nat_tag_le_12_loc (k := 10) (by decide)
    have hsk := encode_bytes_len sk
    have hskL : sk.length ≤ 14563 := hr
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ _
    simp only [List.length_append]; omega

/-- Per-kind-0 (online) serializer time bound `tS₀ := 10000 * activeMDh S b + 50000000`. -/
theorem hndlKeyIndRSer_time_kind0_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    {r : (keyIndRT : Ty pqAtomicSig).denote} (hr : HndlRespInv S b 14563 r) :
    5 + (hndlKeyIndRSer w []).time r + 5 ≤ 10000 * activeMDh S b + 50000000 ∧
    10000 * activeMDh S b + 50000000 ≤ pqCanonTSMax (hndlKeyIndIOBound S b n) := by
  have ht := hndlKeyIndRSer_time_le w (S := S) (by decide : ([] : List Bool).length ≤ 2)
    (KeyIndQuery.roQuery (S := S) []) r
  rw [← hndlKeyIndRSer_bits w [] (KeyIndQuery.roQuery (S := S) []) r] at ht
  have hb := hndlRespInv_bits_len_tight_le (w := w) hr
  dsimp only [pqCanonTSMax, hndlKeyIndIOBound, hndlKeyIndAnsBound, activeMDh, activeMOn] at hb ⊢
  exact ⟨by omega, by omega⟩

/-- Per-kind-1 (`.roQuery`) serializer time bound `tS₁ := 15000000` (applies whenever `r` is
`.noneResp` or `.drKeyResp dk` with `DrKeyLenLe 14563 dk`). -/
theorem hndlKeyIndRSer_time_kind1_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    {r : (keyIndRT : Ty pqAtomicSig).denote}
    (hr : r = .inl () ∨ ∃ dk, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) ∧
      DrKeyLenLe 14563 dk) :
    5 + (hndlKeyIndRSer w []).time r + 5 ≤ 15000000 ∧
    15000000 ≤ pqCanonTSMax (hndlKeyIndIOBound S b n) := by
  have ht := hndlKeyIndRSer_time_le w (S := S) (by decide : ([] : List Bool).length ≤ 2)
    (KeyIndQuery.roQuery (S := S) []) r
  have hbits : (BitCodec.encode ((pqKeyIndCodec S).rdec (KeyIndQuery.roQuery (S := S) []) r)).length ≤
      400000 := by
    rcases hr with rfl | ⟨⟨rk, ck, pq⟩, rfl, h1, h2, h3⟩
    · have h0 := encode_nat_tag_le_12_loc (k := 0) (by decide)
      change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
    · dsimp only at h1 h2 h3
      have h8 := encode_nat_tag_le_12_loc (k := 8) (by decide)
      have hrk := encode_bytes_len rk; have hck := encode_bytes_len ck; have hpq := encode_bytes_len pq
      change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pq)).length ≤ _
      simp only [List.length_append]; omega
  dsimp only [pqCanonTSMax]
  exact ⟨by omega, by omega⟩

/-! ### 4.2. Closed `HndlTightCert1 (2 ^ 27)` & `compReq ≤ 2000000` for Both Active Reductions -/

private theorem pqCanonFB_HB_le_two_pow_192 {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    pqCanonFB w nIO ≤ 2 ^ 192 ∧ pqCanonHB w nIO ≤ 2 ^ 192 := by
  have hsp := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.canonSpace_lt_two_pow_w_of_ramWidthOK hOK
  have h4 := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.pqCanon_overhead_slack_4x S b
    (w := w) (q_off := q_off) (nIO := nIO) (by have := hWin.1; omega)
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec.canonSpace, pqCanonHB] at hsp h4 ⊢
  omega

set_option maxHeartbeats 400000 in
/-- Closed `HndlTightCert1 (2 ^ 27)` for the compiled `KemIndCca` active reduction. -/
theorem hndlTightCert1_kemCca (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := by have := hWin.1; omega
    let R₀ := hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck
    let EC := CompileBase.pqECNatKemCca w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hWin.1 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
      DhRespSer.kemInLay (DhRespSer.layW_kemIn (by have := hWin.1; omega)) b n nIO
    Link1.HndlTightCert1 (2 ^ 27)
      (withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc)
        (hndlKs S b n)) := by
  intro hw0 R₀ EC rc
  set EC' := Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0
    (pqBaseSampFn w hw0) rfl (Wire.pqKemCcaQuerySer hw0) keyIndAnsCap
  have hEC : EC = EC' := rfl
  have hq192 := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  obtain ⟨hFB, hHB⟩ := pqCanonFB_HB_le_two_pow_192 hWin hOK
  have hInitEq : (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).init = R₀.init := rfl
  have hHdlEq : (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).handle = R₀.handle := rfl
  have hFinEq : hndlFinishQuadC (C := kemCcaOracle) S b hybridCheck = R₀.finish := rfl
  have hk1 : compKSB _ R₀.init = true :=
    hInitEq ▸ hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck
  have hk2 : compKSB _ R₀.handle = true :=
    hHdlEq ▸ hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck
  have hk3 : compKSB _ R₀.finish = true :=
    hFinEq ▸ hndlFinishQuadC_ksb (C := kemCcaOracle) S b hybridCheck
  have hlen : ∀ {Γ t} (c : Comp pqAtomicOps pqKemCcaIface Γ t) {K : KStats},
      compKSB K c = true → K.len + 420 * K.qrys ≤ 905000 →
      compLen (pqEMF w) EC' (reSampC (pqBaseSampFn w hw0) c) ≤ 905000 := by
    intro Γ t c K hk hK
    have hcl := Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compLen_pqECNatReSamp_le
      (cap := keyIndAnsCap) hWin.1 (pqBaseSampFn w hw0) rfl (Wire.pqKemCcaQuerySer hw0)
      (reSampC (pqBaseSampFn w hw0) c)
    rw [Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.pqTightCompLen_reSampC,
      Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compQueries_reSampC] at hcl
    obtain ⟨-, hL, -, hQ, -⟩ := compKS_bounds_of_ksb hk
    have hq420 : 420 * Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries c ≤ 420 * K.qrys :=
      Nat.mul_le_mul_left 420 hQ
    exact hcl.trans (by omega)
  have hre1 : (reSampR (pqBaseSampFn w hw0) R₀).init = reSampC (pqBaseSampFn w hw0) R₀.init := rfl
  have hre2 : (reSampR (pqBaseSampFn w hw0) R₀).handle = reSampC (pqBaseSampFn w hw0) R₀.handle := rfl
  have hre3 : (reSampR (pqBaseSampFn w hw0) R₀).finish = reSampC (pqBaseSampFn w hw0) R₀.finish := rfl
  have hL1 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).init ≤ 905000 :=
    hre1.symm ▸ hlen R₀.init hk1 (by decide)
  have hL2 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).handle ≤ 905000 :=
    hre2.symm ▸ hlen R₀.handle hk2 (by decide)
  have hL3 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).finish ≤ 905000 :=
    hre3.symm ▸ hlen R₀.finish hk3 (by decide)
  set rc' := hndlCanonRC hw0 hWin.1 (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀)
    DhRespSer.kemInLay (DhRespSer.layW_kemIn (by have := hWin.1; omega)) b n nIO
  have hpc1 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 776 3 rc'.init :=
    CompileShared.natInitPC_phaseOK20_kem (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).init)
      (xMax := 1000000000) (tD := 70 * (nIO + 1) + 30000) (tS := 10000) (dst := 3)
      hWin.1 hWin.2 hFB hHB (by decide) hL1
  have hpc2 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 388 3 rc'.step :=
    CompileShared.hndlHandlePC_phaseOK20 S (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).handle)
      (xMax := 4000000000 * (b.q_total + 1) + 150 * (n + 1)) (tD := 70 * (n + 1) + 30000)
      (tS := 26 * (n + 1) + 50000000) (dst := 3)
      hWin.1 hWin.2 hFB (by decide) hL2
  have hpc3 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 388 3 rc'.fin :=
    CompileShared.natFinishPC_phaseOK20_bool (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).finish)
      (xMax := hndlXFin S b) (tD := 70 * (nIO + 1) + 30000) (tS := 100 * (nIO + 1) + 40000000) (dst := 3)
      hWin.1 hWin.2 hFB (by decide) hL3
  have hno1 : Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.PhaseCodeNoQHM rc'.init :=
    Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_natInitPC _ _ _ _ _ _ _ _ _ _
      (Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_unitSer w []) _
  have hno2 : Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.PhaseCodeNoQHM rc'.step :=
    DhRespSer.noQHM_hndlHandlePC _ _ _ _ _ _ _ _ _ (DhRespSer.noQHM_hndlKeyIndRSer w []) _
  have hno3 : Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.PhaseCodeNoQHM rc'.fin :=
    Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_natFinishPC _ _ _ _ _ _ _ _ _
      (Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_boolSer w []) _
  have hRes := CompileShared.hndlTightCert1_of_ksb
    (cap := keyIndAnsCap)
    (L1 := 14000) (L2 := 245000) (L3 := 31000) (W_sum := 7500000) (Q_cnt := 75) (H_cnt := 78)
    hWin.1 hWin.2 (by unfold keyIndAnsCap; decide)
    (pqBaseSampFn w hw0) rfl (Wire.pqKemCcaQuerySer hw0) (Wire.noQHM_pqKemCcaQuerySer hw0)
    R₀ rc' (hndlKs S b n) hpc1 hpc2 hpc3 hno1 hno2 hno3
    hk1 hk2 hk3 (hndlKemCcaRunRed_litW_le S hq192 roMode allowRevealDh hybridCheck)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [rc]
  rw [hEC]
  exact hRes

set_option maxHeartbeats 400000 in
/-- Closed `HndlTightCert1 (2 ^ 27)` for the compiled `HkdfPrf` active reduction. -/
theorem hndlTightCert1_hkdfPrf (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w n nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO) :
    let hw0 : 0 < w := by have := hWin.1; omega
    let R₀ := hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck
    let EC := CompileBase.pqECNatHkdfPrf w hw0 keyIndAnsCap
    let rc := hndlCanonRC hw0 hWin.1 (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀)
      Computational.Proofs.WordRAM.Native.PqPhaseLaySer.unitLay
      (Computational.Proofs.WordRAM.Native.PqPhaseCodec.layW_unit w) b n nIO
    Link1.HndlTightCert1 (2 ^ 27)
      (withKindFuels (compileRedB 35 w (pqEMF w) EC (reSampR (pqBaseSampFn w hw0) R₀) rc)
        (hndlKs S b n)) := by
  intro hw0 R₀ EC rc
  set EC' := Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0
    (pqBaseSampFn w hw0) rfl (Wire.pqHkdfPrfQuerySer hw0) keyIndAnsCap
  have hq192 := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.q_total_le_two_pow_192_of_ramWidthOK hWin hOK
  obtain ⟨hFB, hHB⟩ := pqCanonFB_HB_le_two_pow_192 hWin hOK
  have hInitEq : (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).init = R₀.init := rfl
  have hHdlEq : (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).handle = R₀.handle := rfl
  have hFinEq : hndlFinishQuadC (C := hkdfPrfOracle) S b hybridCheck = R₀.finish := rfl
  have hk1 : compKSB _ R₀.init = true :=
    hInitEq ▸ hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck
  have hk2 : compKSB _ R₀.handle = true :=
    hHdlEq ▸ hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck
  have hk3 : compKSB _ R₀.finish = true :=
    hFinEq ▸ hndlFinishQuadC_ksb (C := hkdfPrfOracle) S b hybridCheck
  have hlen : ∀ {Γ t} (c : Comp pqAtomicOps pqHkdfPrfIface Γ t) {K : KStats},
      compKSB K c = true → K.len + 420 * K.qrys ≤ 905000 →
      compLen (pqEMF w) EC' (reSampC (pqBaseSampFn w hw0) c) ≤ 905000 := by
    intro Γ t c K hk hK
    have hcl := Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compLen_pqECNatReSamp_le
      (cap := keyIndAnsCap) hWin.1 (pqBaseSampFn w hw0) rfl (Wire.pqHkdfPrfQuerySer hw0)
      (reSampC (pqBaseSampFn w hw0) c)
    rw [Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.pqTightCompLen_reSampC,
      Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compQueries_reSampC] at hcl
    obtain ⟨-, hL, -, hQ, -⟩ := compKS_bounds_of_ksb hk
    have hq420 : 420 * Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries c ≤ 420 * K.qrys :=
      Nat.mul_le_mul_left 420 hQ
    exact hcl.trans (by omega)
  have hre1 : (reSampR (pqBaseSampFn w hw0) R₀).init = reSampC (pqBaseSampFn w hw0) R₀.init := rfl
  have hre2 : (reSampR (pqBaseSampFn w hw0) R₀).handle = reSampC (pqBaseSampFn w hw0) R₀.handle := rfl
  have hre3 : (reSampR (pqBaseSampFn w hw0) R₀).finish = reSampC (pqBaseSampFn w hw0) R₀.finish := rfl
  have hL1 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).init ≤ 905000 :=
    hre1.symm ▸ hlen R₀.init hk1 (by decide)
  have hL2 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).handle ≤ 905000 :=
    hre2.symm ▸ hlen R₀.handle hk2 (by decide)
  have hL3 : compLen (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).finish ≤ 905000 :=
    hre3.symm ▸ hlen R₀.finish hk3 (by decide)
  set rc' := hndlCanonRC hw0 hWin.1 (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀)
    Computational.Proofs.WordRAM.Native.PqPhaseLaySer.unitLay
    (Computational.Proofs.WordRAM.Native.PqPhaseCodec.layW_unit w) b n nIO
  have hpc1 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 776 3 rc'.init :=
    CompileShared.natInitPC_phaseOK20_unit (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).init)
      (xMax := 1000000000) (tD := 70 * (nIO + 1) + 30000) (tS := 10000) (dst := 3)
      hWin.1 hWin.2 hFB hHB (by decide) hL1
  have hpc2 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 388 3 rc'.step :=
    CompileShared.hndlHandlePC_phaseOK20 S (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).handle)
      (xMax := 4000000000 * (b.q_total + 1) + 150 * (n + 1)) (tD := 70 * (n + 1) + 30000)
      (tS := 26 * (n + 1) + 50000000) (dst := 3)
      hWin.1 hWin.2 hFB (by decide) hL2
  have hpc3 : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 12000 388 3 rc'.fin :=
    CompileShared.natFinishPC_phaseOK20_bool (room := compReq (pqEMF w) EC' (reSampR (pqBaseSampFn w hw0) R₀).finish)
      (xMax := hndlXFin S b) (tD := 70 * (nIO + 1) + 30000) (tS := 100 * (nIO + 1) + 40000000) (dst := 3)
      hWin.1 hWin.2 hFB (by decide) hL3
  have hno1 : Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.PhaseCodeNoQHM rc'.init :=
    Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_natInitPC _ _ _ _ _ _ _ _ _ _
      (Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_unitSer w []) _
  have hno2 : Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.PhaseCodeNoQHM rc'.step :=
    DhRespSer.noQHM_hndlHandlePC _ _ _ _ _ _ _ _ _ (DhRespSer.noQHM_hndlKeyIndRSer w []) _
  have hno3 : Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.PhaseCodeNoQHM rc'.fin :=
    Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_natFinishPC _ _ _ _ _ _ _ _ _
      (Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM.noQHM_boolSer w []) _
  have hRes := CompileShared.hndlTightCert1_of_ksb
    (cap := keyIndAnsCap)
    (L1 := 14000) (L2 := 268000) (L3 := 31000) (W_sum := 7800000) (Q_cnt := 84) (H_cnt := 87)
    hWin.1 hWin.2 (by unfold keyIndAnsCap; decide)
    (pqBaseSampFn w hw0) rfl (Wire.pqHkdfPrfQuerySer hw0) (Wire.noQHM_pqHkdfPrfQuerySer hw0)
    R₀ rc' (hndlKs S b n) hpc1 hpc2 hpc3 hno1 hno2 hno3
    hk1 hk2 hk3 (hndlHkdfPrfRunRed_litW_le S hq192 roMode allowRevealDh hybridCheck)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEC : EC = EC' := rfl
  dsimp only [rc]
  rw [hEC]
  exact hRes

/-- Scratch-room bounds `compReq ≤ 2000000` for all 3 phases of `hndlKemCcaRunRed`. -/
theorem hndlKemCcaRunRed_compReq_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := reSampR (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck)
    let EC := CompileBase.pqECNatKemCca w hw0 keyIndAnsCap
    compReq (pqEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqEMF w) EC R.finish ≤ 2000000 := by
  intro hw0 R EC
  have hreq : ∀ {Γ t} (c : Comp pqAtomicOps pqKemCcaIface Γ t) {K : KStats},
      compKSB K c = true → 3 + 7 * K.nodes ≤ 2000000 →
      compReq (pqEMF w) EC (reSampC (pqBaseSampFn w hw0) c) ≤ 2000000 := by
    intro Γ t c K hk hK
    have hcr := Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compReq_pqECNatReSamp_le_nodes
      (cap := keyIndAnsCap) hw64 (pqBaseSampFn w hw0) rfl (Wire.pqKemCcaQuerySer hw0)
      (reSampC (pqBaseSampFn w hw0) c)
    rw [Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compNodes_reSampC] at hcr
    have hN := (compKS_bounds_of_ksb hk).1
    dsimp only [EC, CompileBase.pqECNatKemCca]
    omega
  exact ⟨hreq _ (hndlKemCcaClampedRed_init_ksb S b roMode allowRevealDh hybridCheck) (by decide),
    hreq _ (hndlKemCcaClampedRed_handle_ksb S b roMode allowRevealDh hybridCheck) (by decide),
    hreq _ (hndlFinishQuadC_ksb (C := kemCcaOracle) S b hybridCheck) (by decide)⟩

/-- Scratch-room bounds `compReq ≤ 2000000` for all 3 phases of `hndlHkdfPrfRunRed`. -/
theorem hndlHkdfPrfRunRed_compReq_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := reSampR (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck)
    let EC := CompileBase.pqECNatHkdfPrf w hw0 keyIndAnsCap
    compReq (pqEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqEMF w) EC R.finish ≤ 2000000 := by
  intro hw0 R EC
  have hreq : ∀ {Γ t} (c : Comp pqAtomicOps pqHkdfPrfIface Γ t) {K : KStats},
      compKSB K c = true → 3 + 7 * K.nodes ≤ 2000000 →
      compReq (pqEMF w) EC (reSampC (pqBaseSampFn w hw0) c) ≤ 2000000 := by
    intro Γ t c K hk hK
    have hcr := Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compReq_pqECNatReSamp_le_nodes
      (cap := keyIndAnsCap) hw64 (pqBaseSampFn w hw0) rfl (Wire.pqHkdfPrfQuerySer hw0)
      (reSampC (pqBaseSampFn w hw0) c)
    rw [Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compNodes_reSampC] at hcr
    have hN := (compKS_bounds_of_ksb hk).1
    dsimp only [EC, CompileBase.pqECNatHkdfPrf]
    omega
  exact ⟨hreq _ (hndlHkdfPrfActiveRed_init_ksb S b roMode allowRevealDh hybridCheck) (by decide),
    hreq _ (hndlHkdfPrfActiveRed_handle_ksb S b roMode allowRevealDh hybridCheck) (by decide),
    hreq _ (hndlFinishQuadC_ksb (C := hkdfPrfOracle) S b hybridCheck) (by decide)⟩

end StaticFuelsAndCert

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX
