/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step  -- proof-setup: allow-public-import hop2StepTrackC, hop2SendAfterPreTrackC, and hop2HaltedStTy appear in exported Hop-2 step theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK  -- proof-setup: allow-public-import KemTrInv and KemWiresInv appear in exported rfl bridge theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2StepRecvBkSOK  -- proof-setup: allow-public-import Hop2Reach, Hop2ModeCerts, DrSimFullCerts, and pre/post E2E certificates appear in exported Hop-2 step theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkHop2PureKit
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# Mode-Generic `Hop2LiftCtx.OK` Certificate for `hop2StepTrackC` (`Session/SpkHop2StepRecvTreeSOK`)

**Not trusted.** Mode-generic `Hop2LiftCtx.OK` certificates for the hooked receive tree
(`finishHop2DHAtomicC`, `hop2FinishNoneC`, `hop2LazyC`, `hop2SendHalfSomeC`, `hop2DHC`,
`hop2RecvC`), plus `Hop2RecvExprCerts`, `Hop2AuxMidInv`, `Hop2OutPost`, and aux bookkeeping helpers.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.SM (posTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr GhostStT Iface Ops PK PlainT PtT Sig Ty
  Var atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec liftRen recvResultT signalParsedT
  smQT smRT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  drReceiveAtomicC liftCompCoins liftCtx liftExpr liftTy renComp renExpr sessCurveOp sessGroupOp
  sessPtDecOp sessPureOp wk1Comp wk1Expr wk1Ren zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC findHonestWireIdxE
  hop2HaltedStTy hop2SendAfterPreTrackC hop2StepTrackC hstBase hstMk hstSessionTr hstTr hstWires
  kemSessionTrackT sendPostE2EC trPreE2EC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT sessionEmbed
  stepKemFailSendPairC trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad auxCoins
  auxConsLazy auxIdx auxLazy auxMade auxMk auxSetBad dhTargetPtAtomicE dlPostE2EE dlPreE2EE
  draw256Coin finishHop2DHAtomicC hasSenderChainE2EE hop2AuxTy hop2BadAtE2EE hop2ChallTy
  hop2CommitE hop2DHC hop2DlArmC hop2EntryTy hop2FinishNoneC hop2FullStTy hop2IjArmC hop2LazyC
  hop2LookupE hop2OutTy hop2RecvC hop2RecvResTy hop2SendHalfResTy hop2SendHalfSomeC hop2UpdTy
  ijPostHop2E2EE ijPreE2EE needsDHE2EE pSetLocal prepHop2DHStateE2EE sCurveOp sGroupOp sPtDecOp
  sPureOp sendHalfRealE2EE stAux stChall stGs stMk stS)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW
  ok_ghostStateSplit_tight ok_pureE)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2AuxCoreInv Hop2CoreInv
  Hop2GsCoreInv Hop2ModeCerts Hop2Reach Hop2TrCoreInv Hop2WiresCoreInv embedAtomicSmp
  embedAtomicSmp_wk1Comp fits_of_lt64 hop2AuxCoreInv_mono hop2CoreInv_mono hop2GsCoreInv_mono
  hop2TrCoreInv_mono hop2WiresCoreInv_mono ok_draw256_embed ok_with_valFitsW valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK (KemTrInv KemWiresInv
  noPtEqC_stepKemFailSendPairC noPtEqE_findHonestWireIdxE noPtEqE_kemOnDeliverPostAtomicE
  ok_findHonestWireIdxE ok_kemOnDeliverPostAtomicE ok_stepKemFailSendPairC)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqC_liftCompEmpty noPtEqC_renameM
  noPtEqE_liftExpr noPtEqE_renameM ok_ptDh ok_ptIsZero ok_rootExpandPrg ok_signalMsgParse
  renComp_eq_renameM renExpr_eq_renameM wk1Expr_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt (ok_caseOpt_any
  ok_ite_any ok_renComp)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bool ok_caseOptE
  ok_consE ok_fstE ok_iteE ok_nat ok_none ok_renExpr ok_sndE ok_unit ok_var ok_wk1Expr)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2LiftCtx noPtEqC)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (fpcPowLe isNoGrowFixedPureE ok_eval20
  ok_iteE_plain ok_trivial20)
open Computational.Proofs.WordRAM.Session.SpkHop2StepRecvBkSOK (ok_dlPostE2EE ok_dlPreE2EE
  ok_ijPostHop2E2EE ok_ijPreE2EE)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK (ok_chPreE2EC ok_drCrArmC
  ok_sendPostE2EC ok_trPreE2EC)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK (DrSimFullCerts Hop2GsMidSendInv
  env_get_succ env_get_zero)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx noPtEqE
  smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK

/-! ## §1. Definitional Tracker Bridges (`rfl`), `Hop2RecvExprCerts`, & Mid-Step Aux Invariants -/

section DefsAndBridges

/-- Interface bundle for the 7 receive-expression certificates proved in `SpkHop2RecvExprSOK`. -/
structure Hop2RecvExprCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam) : Prop where
  ok_hop2LookupE :
    ∀ (L : ℕ), Fits w L →
      ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
        (lE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (hop2EntryTy ℓ Pt)))
        (tE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat)
        (qE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PtT),
        noPtEqE lE = true → noPtEqE tE = true → noPtEqE qE = true →
        ∀ {Bl Bt Bq : ℕ},
          hctx.base.OK P (.ret lE) (fun _ _ => True) Bl →
          hctx.base.OK P (.ret tE) (fun _ _ => True) Bt →
          hctx.base.OK P (.ret qE) (fun _ _ => True) Bq →
          hctx.OK P
            (.ret (hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) L lE tE qE))
            (fun _ _ => True) (Bl + Bt + Bq + L * 2 ^ 26 + 2 ^ 25)
  ok_hasSenderChainE2EE :
    ∀ {epMax : ℕ}, Fits w epMax → epMax ≤ 2 ^ 144 →
      ∀ {P : Env [GhostStT (ℓ := ℓ) (Pt := Pt)] → Prop},
        (∀ ρ, P ρ → GhostSnapWFW epMax (envHd ρ)) →
        hctx.base.OK P
          (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam)
            (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
          (fun _ _ => True) (2 ^ 29)
  ok_needsDHE2EE :
    ∀ {epMax : ℕ}, Fits w epMax → epMax ≤ 2 ^ 144 →
      ∀ {P : Env [.prod (GhostStT (ℓ := ℓ) (Pt := Pt)) (PK (ℓ := ℓ) (Pt := Pt))] → Prop},
        (∀ ρ, P ρ → GhostSnapWFW epMax (envHd ρ).1) →
        hctx.base.OK P
          (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam)
            (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
          (fun _ _ => True) (2 ^ 29)
  ok_sendHalfRealE2EE :
    ∀ {P : Env [.prod BV256 (.prod (PK (ℓ := ℓ) (Pt := Pt)) BV256)] → Prop},
      hctx.base.OK P
        (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)
          (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
        (fun _ _ => True) (2 ^ 28)
  ok_dhTargetPtAtomicE :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
      (srkE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PK),
      noPtEqE srkE = true →
      ∀ {Bsrk : ℕ},
        hctx.base.OK P (.ret srkE) (fun _ _ => True) Bsrk →
        hctx.base.OK P
          (.ret (dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) srkE))
          (fun _ _ => True) (Bsrk + 2 ^ 26)
  ok_prepHop2DHStateE2EE_tight :
    ∀ {epMax : ℕ}, Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
      ∀ {P : Env [.prod (GhostStT (ℓ := ℓ) (Pt := Pt))
          (.prod (PK (ℓ := ℓ) (Pt := Pt))
            (.prod BV256 (.prod BV256 (.prod BV256 BV256))))] → Prop},
        (∀ ρ, P ρ → GhostSnapTightW ℓ Pt epMax (envHd ρ).1) →
        hctx.base.OK P
          (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam)
            (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
          (fun _ out => ∀ g', out = some g' → GhostSnapTightW ℓ Pt (epMax + 1) g')
          (2 ^ 33)
  ok_hop2BadAtE2EE :
    ∀ {epMax : ℕ}, Fits w epMax → epMax ≤ 2 ^ 144 →
      ∀ (B_wire : ℕ), Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24) →
        ∀ {P : Env [.prod BV256 (.prod (GhostStT (ℓ := ℓ) (Pt := Pt)) (B 32))] → Prop},
          (∀ ρ, P ρ →
            GhostSnapWFW epMax (envHd ρ).2.1 ∧
            (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) →
          hctx.base.OK P
            (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam)
              (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
            (fun _ _ => True) (32 * B_wire + 256 * ℓ + 2 ^ 30)

/-- Mid-step `hop2AuxTy` invariant after `hop2RecvC` (`lazy.length ≤ done + 1`, `made.length ≤ done + 1`). -/
@[expose] def Hop2AuxMidInv {ℓ : ℕ} {Pt : Type} (done : ℕ)
    (aux : (hop2AuxTy ℓ Pt).denote) : Prop :=
  aux.1.length ≤ done + 1 ∧ aux.2.1.length ≤ done + 1 ∧
  (∀ j, aux.2.2.1.1 = some j → j ≤ 2 * done + 1) ∧
  (∀ j, aux.2.2.1.2 = some j → j ≤ 2 * done + 1)

theorem hop2AuxMidInv_of_core {ℓ done : ℕ} {Pt : Type}
    {aux : (hop2AuxTy ℓ Pt).denote} (h : Hop2AuxCoreInv done aux) :
    Hop2AuxMidInv done aux :=
  ⟨h.1.trans (Nat.le_succ done), h.2.1, h.2.2.1, h.2.2.2⟩

theorem hop2AuxCoreInv_succ_of_mid {ℓ done : ℕ} {Pt : Type}
    {aux : (hop2AuxTy ℓ Pt).denote} (h : Hop2AuxMidInv done aux) :
    Hop2AuxCoreInv (done + 1) aux :=
  ⟨h.1, h.2.1.trans (Nat.le_succ (done + 1)),
    fun j hj => (h.2.2.1 j hj).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ done)) 1),
    fun j hj => (h.2.2.2 j hj).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ done)) 1)⟩

/-- Postcondition on `hop2OutTy ℓ Pt` produced by `finishHop2DHAtomicC` / `hop2RecvC`. -/
@[expose] def Hop2OutPost (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (out : (hop2OutTy ℓ Pt).denote) : Prop :=
  ∀ qd uOpt, out = some (qd, uOpt) →
    GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1 ∧ qd.2.1 ≤ 2 * (done + 1) + 2 ∧
    (∀ u, uOpt = some u → ∀ j, u.1 = some j → j ≤ 2 * (done + 1) + 1)

end DefsAndBridges

/-! ## §2. Combinators, Renaming Bridges, & Aux Bookkeeping (`auxConsLazy`, `hop2CommitE`, `auxSetBad`) -/

section AuxAndCombinators

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

theorem ok_wk1Comp (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a b : Ty ASig} {Γ : List (Ty ASig)}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    {cm : Comp AOps (withAtomicSmp hctx.base.I₀) [a] b}
    {Q : a.denote → b.denote → Prop} {Q' : Env (a :: Γ) → b.denote → Prop} {B : ℕ}
    (h : hctx.OK (fun ρ₀ => P (ρ₀.get .zero)) cm (fun ρ₀ y => Q (ρ₀.get .zero) y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ'))
    (hQ : ∀ ρ' y, P' ρ' → Q (envHd ρ') y → Q' ρ' y) :
    hctx.OK P' (wk1Comp (Γ := Γ) cm) Q' B :=
  ok_renComp hctx wk1Ren h fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hP (.cons x ρ) hp', ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => match v with | .zero => rfl),
      fun y hy => hQ (.cons x ρ) y hp' hy⟩

theorem ok_bind_sub (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a b : Ty ASig} {P : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp hctx.base.I₀) Γ a}
    {k : Comp AOps (withAtomicSmp hctx.base.I₀) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Bc B : ℕ}
    (hc : hctx.OK P c Qa Bc) (hBc : Bc ≤ B)
    (hk : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) (B - Bc)) :
    hctx.OK P (.bind c k) Qb B :=
  (hctx.ok_bind hc hk).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_bind_sub_P (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a b : Ty ASig} {P P' : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp hctx.base.I₀) Γ a}
    {k : Comp AOps (withAtomicSmp hctx.base.I₀) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Bc B : ℕ}
    (hP : ∀ ρ, P' ρ → P ρ)
    (hc : hctx.OK P c Qa Bc) (hBc : Bc ≤ B)
    (hk : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) (B - Bc)) :
    hctx.OK P' (.bind c k) Qb B :=
  (hctx.ok_bind hc hk).conseq hP (fun _ _ _ h => h) (by omega)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem noPtEqC_drReceiveAtomicC {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod (B 32) BV256)))
    (hinp : noPtEqE inpE = true) :
    noPtEqC (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) I' inpE) = true := by
  dsimp only [drReceiveAtomicC, wk1Comp, noPtEqC]
  rw [hinp, renComp_eq_renameM, noPtEqC_renameM, noPtEqC_liftCompEmpty]; rfl

omit [BitCodec Pt] [SampleableType Pt] in
theorem noPtEqE_wk1_liftExpr {a : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {Γ : List (Ty ASig)}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) [a] b) :
    noPtEqE (wk1Expr (Γ := Γ)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e)) = true := by
  rw [wk1Expr_eq_renameM, noPtEqE_renameM]; exact noPtEqE_liftExpr e

private theorem ok_pGet_sm (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    (m : Expr AOps Γ (.prod t t)) (p : Expr AOps Γ .bool)
    {Qm : Env Γ → t.denote → Prop} {Bm Bp : ℕ}
    (hm : ctx.OK P (.ret m) (fun ρ xy => Qm ρ xy.1 ∧ Qm ρ xy.2) Bm)
    (hp : ctx.OK P (.ret p) (fun _ _ => True) Bp) :
    ctx.OK P (.ret (CryptoGames.SM.pGet m p)) Qm (Bm + Bp) := by
  dsimp only [CryptoGames.SM.pGet]
  refine (ctx.ok_letE (Bb := 0 + 0) (.pair m p) _ (ctx.ok_pairE m p hm hp) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine ok_iteE_plain (Bc := 0) (Bbody := 0) ctx (.snd .v0) (.snd (.fst .v0)) (.fst (.fst .v0))
    ((ok_sndE ctx (.var .zero) (ok_var ctx .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((ok_sndE ctx _ (ok_fstE ctx (.var .zero) (ok_var ctx .zero))).conseq (fun _ h => h)
      (fun ρ1 _ ⟨_, hqm, _⟩ ⟨_, h1, _, h2, hmp⟩ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; dsimp [envTl, Env.get] at hqm hmp; subst hmp h2 h1; exact hqm.2) le_rfl)
    ((ok_fstE ctx _ (ok_fstE ctx (.var .zero) (ok_var ctx .zero))).conseq (fun _ h => h)
      (fun ρ1 _ ⟨_, hqm, _⟩ ⟨_, h1, _, h2, hmp⟩ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; dsimp [envTl, Env.get] at hqm hmp; subst hmp h2 h1; exact hqm.1) le_rfl)

theorem ok_orE_sm (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (a b : Expr AOps Γ .bool) {Ba Bb : ℕ}
    (ha : ctx.OK P (.ret a) (fun _ _ => True) Ba)
    (hb : ctx.OK P (.ret b) (fun _ _ => True) Bb) :
    ctx.OK P (.ret (CryptoGames.SM.orE a b)) (fun _ _ => True) (Ba + Bb) := by
  dsimp only [CryptoGames.SM.orE]
  exact ok_iteE_plain (Bc := Ba) (Bbody := Bb) ctx a (.bool true) b ha
    ((ok_bool ctx true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le Bb))
    (hb.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)

theorem ok_auxConsLazy_mid (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {done q : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (eE : Expr AOps Γ (hop2EntryTy ℓ Pt))
    {Baux Be : ℕ}
    (haux : ctx.OK P (.ret auxE) (fun _ aux => Hop2AuxCoreInv done aux) Baux)
    (he : ctx.OK P (.ret eE) (fun _ _ => True) Be) :
    ctx.OK P
      (.ret (auxConsLazy (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) auxE eE))
      (fun _ aux' => Hop2AuxMidInv done aux')
      (Baux + Be + 2 ^ 22) := by
  dsimp only [auxConsLazy]
  refine (ctx.ok_letE (Bb := 0) (.pair auxE eE) _ (ctx.ok_pairE auxE eE haux he) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact ok_pureE ctx _ rfl rfl fun ρ1 ⟨_, hinv, _⟩ _ => by
    rcases ρ1 with _ | ⟨⟨aux0, _⟩, _⟩; change Hop2AuxCoreInv done aux0 at hinv
    obtain ⟨hlazy, hmade, hidxA, hidxB⟩ := hinv
    have hfit : Fits w ((aux0.1 : List _).length + 1) := lt_of_le_of_lt (by omega) h2qFit
    dsimp only [auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad, Expr.v0]
    exact ⟨⟨⟨trivial, trivial, hfit⟩, trivial, trivial, trivial, trivial⟩, le_rfl,
      Nat.succ_le_succ hlazy, hmade, hidxA, hidxB⟩

theorem ok_hop2CommitE_mid (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {done q : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (qE : Expr AOps Γ .bool)
    (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt)))
    {Baux Bq Bupd : ℕ}
    (haux : ctx.OK P (.ret auxE) (fun _ aux => Hop2AuxMidInv done aux) Baux)
    (hq : ctx.OK P (.ret qE) (fun _ _ => True) Bq)
    (hupd : ctx.OK P (.ret updOptE)
      (fun _ opt => ∀ u, opt = some u → ∀ j, u.1 = some j → j ≤ 2 * (done + 1) + 1) Bupd) :
    ctx.OK P
      (.ret (hop2CommitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) auxE qE updOptE))
      (fun _ aux' => Hop2AuxCoreInv (done + 1) aux')
      (Baux + Bq + Bupd + 2 ^ 26) := by
  dsimp only [hop2CommitE]
  refine (ctx.ok_letE (Bb := 0) (.pair auxE (.pair qE updOptE)) _
    (ctx.ok_pairE auxE (.pair qE updOptE) haux (ctx.ok_pairE qE updOptE hq hupd)) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact ok_pureE ctx _ rfl rfl fun ρ1 ⟨_, hinv, _, hupdInv⟩ _ => by
    rcases ρ1 with _ | ⟨⟨aux0, q0, updOpt0⟩, ρ0⟩
    change Hop2AuxMidInv done aux0 at hinv
    change ∀ u, updOpt0 = some u → ∀ j, u.1 = some j → j ≤ 2 * (done + 1) + 1 at hupdInv
    obtain ⟨hlazy, hmade, hidxA, hidxB⟩ := hinv
    have hmono : ∀ {j : ℕ}, j ≤ 2 * done + 1 → j ≤ 2 * (done + 1) + 1 :=
      fun h => h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ done)) 1)
    have hmadeFit : Fits w ((aux0.2.1 : List _).length + 1) := lt_of_le_of_lt (by omega) h2qFit
    rcases updOpt0 with _ | ⟨idxU, coinsU, madeU⟩
    · exact ⟨⟨trivial, trivial⟩, le_rfl, hop2AuxCoreInv_succ_of_mid ⟨hlazy, hmade, hidxA, hidxB⟩⟩
    · have huIdx : ∀ j, idxU = some j → j ≤ 2 * (done + 1) + 1 := hupdInv (idxU, (coinsU, madeU)) rfl
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨trivial, trivial, ?_,
          ⟨trivial, by cases q0 <;> exact ⟨trivial, trivial⟩⟩,
          ⟨trivial, by cases q0 <;> exact ⟨trivial, trivial⟩⟩, trivial⟩
        cases madeU with | none => exact ⟨trivial, trivial⟩ | some _ => exact ⟨trivial, trivial, trivial, hmadeFit⟩
      · dsimp only [auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad, pSetLocal,
          Expr.v0, Expr.v1, Expr.v2, exprWork, Expr.eval, Env.get]
        cases madeU <;> cases q0 <;> exact le_rfl
      · let ρc : Env (hop2UpdTy ℓ Pt :: .prod (hop2AuxTy ℓ Pt) (.prod .bool (.opt (hop2UpdTy ℓ Pt))) :: Γ) :=
          .cons (idxU, (coinsU, madeU)) (.cons (aux0, (q0, some (idxU, (coinsU, madeU)))) ρ0)
        let bodyE : Expr AOps
            (hop2UpdTy ℓ Pt :: .prod (hop2AuxTy ℓ Pt) (.prod .bool (.opt (hop2UpdTy ℓ Pt))) :: Γ)
            (hop2AuxTy ℓ Pt) :=
          let u : Expr _ _ (hop2UpdTy ℓ Pt) := .v0
          let aux1 : Expr _ _ (hop2AuxTy ℓ Pt) := .fst .v1
          let q1 : Expr _ _ .bool := .fst (.snd .v1)
          auxMk (auxLazy aux1) (.caseOpt (.snd (.snd u)) (auxMade aux1) (.cons .v0 (auxMade (.fst .v2))))
            (pSetLocal (auxIdx aux1) q1 (.fst u)) (pSetLocal (auxCoins aux1) q1 (.fst (.snd u))) (auxBad aux1)
        have hev : bodyE.eval ρc =
            (aux0.1, ((match madeU with | none => aux0.2.1 | some e1 => e1 :: aux0.2.1),
              ((if q0 then (aux0.2.2.1.1, idxU) else (idxU, aux0.2.2.1.2)),
                ((if q0 then (aux0.2.2.2.1.1, coinsU) else (coinsU, aux0.2.2.2.1.2)), aux0.2.2.2.2)))) := by
          cases madeU <;> cases q0 <;> rfl
        change Hop2AuxCoreInv (done + 1) (bodyE.eval ρc); rw [hev]
        refine ⟨hlazy, ?_, ?_, ?_⟩
        · cases madeU with
          | none => exact hmade.trans (Nat.add_le_add_right (Nat.le_succ done) 1)
          | some _ => show (_ :: aux0.2.1).length ≤ (done + 1) + 1; rw [List.length_cons]; exact Nat.succ_le_succ hmade
        · cases q0 with | false => exact huIdx | true => exact fun j hj => hmono (hidxA j hj)
        · cases q0 with | false => exact fun j hj => hmono (hidxB j hj) | true => exact huIdx

theorem ok_auxSetBad_inv (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    {Qaux : (hop2AuxTy ℓ Pt).denote → Prop}
    (hQ : ∀ (a : (hop2AuxTy ℓ Pt).denote) (b : Bool),
      Qaux a → Qaux (a.1, (a.2.1, (a.2.2.1, (a.2.2.2.1, b)))))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (badE : Expr AOps Γ .bool)
    {Baux Bbad : ℕ}
    (haux : ctx.OK P (.ret auxE) (fun _ a => Qaux a) Baux)
    (hbad : ctx.OK P (.ret badE) (fun _ _ => True) Bbad) :
    ctx.OK P
      (.ret (auxSetBad (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) auxE badE))
      (fun _ a => Qaux a) (Baux + Bbad + 2 ^ 20) := by
  dsimp only [auxSetBad]
  refine (ctx.ok_letE (Bb := 0) (.pair auxE badE) _ (ctx.ok_pairE auxE badE haux hbad) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact ok_pureE ctx _ rfl rfl fun ρ1 ⟨_, hqa, _⟩ _ => by
    rcases ρ1 with _ | ⟨⟨a0, b0⟩, _⟩
    dsimp only [auxMk, auxLazy, auxMade, auxIdx, auxCoins, Expr.v0]
    exact ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, le_rfl, hQ a0 b0 hqa⟩

end AuxAndCombinators

/-! ## §3. Hooked Receive Tree (`finishHop2DHAtomicC`, `hop2FinishNoneC`, `hop2LazyC`, `hop2SendHalfSomeC`, `hop2DHC`, `hop2RecvC`) -/

section HookedReceive

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem ok_ev (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr AOps Γ t) (hQ : ∀ ρ, P ρ → Q ρ (e.eval ρ))
    (hfix : isNoGrowFixedPureE e = true := by rfl) (hBp : fpcPowLe 20 e = true := by rfl) :
    ctx.OK P (.ret e) Q (2 ^ 20) :=
  (ok_eval20 ctx e hfix hBp).conseq (fun _ h => h) (fun ρ _ hp hx => by rw [hx]; exact hQ ρ hp) le_rfl

private theorem ok_evH (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {B : ℕ} (e : Expr AOps Γ t) (hB : 2 ^ 20 ≤ B) (hQ : ∀ ρ, P ρ → Q ρ (e.eval ρ))
    (hno : noPtEqE e = true := by rfl) (hfix : isNoGrowFixedPureE e = true := by rfl)
    (hBp : fpcPowLe 20 e = true := by rfl) :
    hctx.OK P (.ret e) Q B :=
  hctx.of_noPtEqC hno ((ok_ev hctx.base e hQ hfix hBp).conseq (fun _ h => h) (fun _ _ _ h => h) hB)

private theorem ok_renSucc (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a t : Ty ASig} {Δ : List (Ty ASig)} {P0 : Env Δ → Prop} {P1 : Env (a :: Δ) → Prop}
    {Q : t.denote → Prop} {B : ℕ} (e : Expr AOps Δ t)
    (he : ctx.OK P0 (.ret e) (fun _ x => Q x) B) (hP : ∀ ρ', P1 ρ' → P0 (envTl ρ')) :
    ctx.OK P1 (.ret (renExpr Var.succ e)) (fun _ x => Q x) B :=
  ok_renExpr ctx Var.succ he fun ρ' hp1 hρ' => by
    rcases ρ' with _ | ⟨_, ρ0⟩; exact ⟨ρ0, hP (.cons _ ρ0) hp1, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩

theorem ok_finishHop2DHAtomicC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (B_wire : ℕ) {q done : ℕ} (hd : done < q)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rk2E ckRE ckSE : Expr AOps Γ BV256)
    (updE : Expr AOps Γ (hop2UpdTy ℓ Pt))
    (hnoG : noPtEqE gE = true) (hnoSrk : noPtEqE srkE = true)
    (hnoC : noPtEqE cE = true) (hnoRc : noPtEqE rcE = true)
    (hnoRk2 : noPtEqE rk2E = true) (hnoCkR : noPtEqE ckRE = true)
    (hnoCkS : noPtEqE ckSE = true) (hnoUpd : noPtEqE updE = true)
    {Bg Bsrk Bc Brc Brk2 BckR BckS Bupd : ℕ}
    (hg : hctx.base.OK P (.ret gE) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) Bg)
    (hsrk : hctx.base.OK P (.ret srkE) (fun _ _ => True) Bsrk)
    (hc : hctx.base.OK P (.ret cE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Bc)
    (hrc : hctx.base.OK P (.ret rcE) (fun _ _ => True) Brc)
    (hrk2 : hctx.base.OK P (.ret rk2E) (fun _ _ => True) Brk2)
    (hckR : hctx.base.OK P (.ret ckRE) (fun _ _ => True) BckR)
    (hckS : hctx.base.OK P (.ret ckSE) (fun _ _ => True) BckS)
    (hupd : hctx.base.OK P (.ret updE)
      (fun _ u => ∀ j, u.1 = some j → j ≤ 2 * (done + 1) + 1) Bupd) :
    hctx.OK P
      (finishHop2DHAtomicC M gE srkE cE rcE rk2E ckRE ckSE updE)
      (fun _ out => Hop2OutPost ℓ Pt done out)
      (Bg + Bsrk + Bc + 2 * Brc + Brk2 + BckR + BckS + Bupd +
        384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37 + 2 ^ 34) := by
  have hepFit1 : Fits w ((2 * done + 2) + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_1 : (2 * done + 2) + 1 ≤ 2 ^ 144 := by omega
  have hepFit2 : Fits w ((2 * done + 3) + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_2 : (2 * done + 3) + 1 ≤ 2 ^ 144 := by omega
  let prepArgE : Expr AOps Γ _ := .pair gE (.pair srkE (.pair rcE (.pair rk2E (.pair ckRE ckSE))))
  let tPrepArg : Ty ASig := .prod GhostStT (.prod PK (.prod BV256 (.prod BV256 (.prod BV256 BV256))))
  let prepOptE : Expr AOps Γ (.opt GhostStT) :=
    .letE prepArgE (wk1Expr (liftExpr (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  have hprepOpt : hctx.base.OK P (.ret prepOptE)
      (fun _ out => ∀ g', out = some g' → GhostSnapTightW ℓ Pt (2 * done + 3) g')
      (Bg + Bsrk + Brc + Brk2 + BckR + BckS + 2 ^ 33) :=
    (hctx.base.ok_letE prepArgE _
      ((hctx.base.ok_pairE _ _ hg (hctx.base.ok_pairE _ _ hsrk (hctx.base.ok_pairE _ _ hrc
        (hctx.base.ok_pairE _ _ hrk2 (hctx.base.ok_pairE _ _ hckR hckS))))).conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
      (ok_wk1Expr hctx.base (P := fun x : tPrepArg.denote => GhostSnapTightW ℓ Pt (2 * done + 2) x.1)
        (Q := fun _ out => ∀ g', out = some g' → GhostSnapTightW ℓ Pt (2 * done + 3) g') _
        (hrecv.ok_prepHop2DHStateE2EE_tight hepFit1 hep144_1 fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0)
        (fun _ h => h.2) (fun _ _ _ h => h))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let tOuter : Ty ASig := .prod (.opt GhostStT) (.prod (B 32) (.prod BV256 (hop2UpdTy ℓ Pt)))
  have houter : hctx.OK P (.ret (.pair prepOptE (.pair cE (.pair rcE updE))))
      (fun _ v => (∀ g', v.1 = some g' → GhostSnapTightW ℓ Pt (2 * done + 3) g') ∧
        (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ B_wire ∧
        (∀ j, v.2.2.2.1 = some j → j ≤ 2 * (done + 1) + 1))
      (Bg + Bsrk + Bc + 2 * Brc + Brk2 + BckR + BckS + Bupd + 2 ^ 33) :=
    hctx.of_noPtEqC
      (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
        dsimp only [prepOptE, prepArgE, noPtEqC, noPtEqE]
        rw [hnoG, hnoSrk, hnoRc, hnoRk2, hnoCkR, hnoCkS, noPtEqE_wk1_liftExpr, hnoC, hnoUpd]; rfl)
      ((hctx.base.ok_pairE prepOptE _ hprepOpt
        (hctx.base.ok_pairE cE _ hc (hctx.base.ok_pairE rcE updE hrc hupd))).conseq
        (fun _ h => h) (fun _ _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩) (by omega))
  unfold finishHop2DHAtomicC
  refine ok_bind_sub hctx houter (by omega) ?_
  let P1 : Env (tOuter :: Γ) → Prop := fun ρ1 => P (envTl ρ1) ∧
    (∀ g', (envHd ρ1).1 = some g' → GhostSnapTightW ℓ Pt (2 * done + 3) g') ∧
    (aEnc ℓ Pt (.bytes 32) (envHd ρ1).2.1).length ≤ B_wire ∧
    (∀ j, (envHd ρ1).2.2.2.1 = some j → j ≤ 2 * (done + 1) + 1)
  refine (ok_caseOpt_any (P := P1) (Qe := fun _ o => ∀ g', o = some g' → GhostSnapTightW ℓ Pt (2 * done + 3) g')
    (Q := fun _ out => Hop2OutPost ℓ Pt done out) (Be := 0) (Bbody := 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37 + 2 ^ 22)
    hctx (.fst .v0) (.ret .none) _
    (hctx.of_noPtEqC rfl ((ok_fstE hctx.base (.var .zero) (ok_var hctx.base .zero)).conseq (fun _ h => h)
      (fun ρ1 _ hp1 ⟨_, h1, hp0⟩ => by rcases ρ1 with _ | ⟨_, _⟩; dsimp [envHd, Env.get] at hp0 ⊢; subst hp0 h1; exact hp1.2.1) le_rfl))
    (hctx.of_noPtEqC rfl ((ok_none hctx.base).conseq (fun _ h => h)
      (fun _ _ _ hn _ _ hs => by rw [hn] at hs; exact nomatch hs) (by omega))) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  rw [hM.embedCoin_drReceiveAtomicC]
  let P2 : Env (GhostStT :: tOuter :: Γ) → Prop :=
    fun ρ2 => P1 (envTl ρ2) ∧ (∀ g', some (envHd ρ2) = some g' → GhostSnapTightW ℓ Pt (2 * done + 3) g')
  let drInpE : Expr AOps (GhostStT :: tOuter :: Γ) (.prod GhostStT (.prod (B 32) BV256)) :=
    .pair .v0 (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))
  have hdrCall : hctx.OK P2
      (drReceiveAtomicC (withAtomicSmp hctx.base.I₀) drInpE)
      (fun _ out => ∀ g1 tOut idxOut pt, out = some (g1, (tOut, (idxOut, pt))) →
        GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g1 ∧ tOut ≤ 2 * (done + 1) + 2)
      (2 ^ 20 + 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37) :=
    hctx.of_noPtEqC (noPtEqC_drReceiveAtomicC _ drInpE rfl)
      ((hdr.ok_drReceive B_wire hepFit2 hep144_2 hWireFit drInpE
        (ok_ev hctx.base drInpE (Q := fun _ (x : GhostStT.denote × (B 32).denote × BV256.denote) =>
            GhostSnapTightW ℓ Pt (2 * done + 3) x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ B_wire)
          fun ρ2 ⟨hp1, hg'⟩ => by rcases ρ2 with _ | ⟨g', _ | ⟨_, _⟩⟩; exact ⟨hg' g' rfl, hp1.2.2.1⟩)).conseq
        (fun _ h => h)
        (fun _ _ _ h g1 tOut idxOut pt hs => by
          obtain ⟨hg1, ht1, _⟩ := h g1 tOut idxOut pt hs
          have heq4 : 2 * done + 3 + 1 = 2 * (done + 1) + 2 := by omega
          rw [heq4] at hg1 ht1; exact ⟨hg1, ht1⟩) le_rfl)
  refine ok_bind_sub hctx hdrCall (by omega) ?_
  let tDrOut : Ty ASig := .opt (.prod GhostStT (.prod .nat (.prod .nat PlainT)))
  let P3 : Env (tDrOut :: GhostStT :: tOuter :: Γ) → Prop :=
    fun ρ3 => P2 (envTl ρ3) ∧ ∀ g1 tOut idxOut pt, envHd ρ3 = some (g1, (tOut, (idxOut, pt))) →
      GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g1 ∧ tOut ≤ 2 * (done + 1) + 2
  exact (ok_caseOpt_any (P := P3)
    (Qe := fun _ o => ∀ g1 tOut idxOut pt, o = some (g1, (tOut, (idxOut, pt))) →
      GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g1 ∧ tOut ≤ 2 * (done + 1) + 2)
    (Q := fun _ out => Hop2OutPost ℓ Pt done out) (Be := 0) (Bbody := 2 ^ 20)
    hctx .v0 (.ret .none) (.ret (.some (.pair .v0 (.some (.snd (.snd (.snd .v3)))))))
    (hctx.of_noPtEqC rfl ((ok_var hctx.base .zero).conseq (fun _ h => h)
      (fun ρ3 _ hp3 ho => by rcases ρ3 with _ | ⟨_, _⟩; subst ho; exact hp3.2) le_rfl))
    (hctx.of_noPtEqC rfl ((ok_none hctx.base).conseq (fun _ h => h)
      (fun _ _ _ hn _ _ hs => by rw [hn] at hs; exact nomatch hs) (by decide)))
    (ok_evH hctx _ le_rfl fun ρ4 ⟨⟨⟨hp1, _⟩, _⟩, hquad⟩ qd uOpt hs => by
      rcases ρ4 with _ | ⟨⟨g1, t1, i1, m1⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      dsimp only [Expr.eval, Expr.v0, Expr.v3, Env.get] at hs; cases hs
      obtain ⟨hg1, ht1⟩ := hquad g1 t1 i1 m1 rfl
      exact ⟨hg1, ht1, fun u hu => by cases hu; exact hp1.2.2.2⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_hop2FinishNoneC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (B_wire : ℕ) {q done : ℕ} (hd : done < q)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256)
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (hnoG : noPtEqE gE = true) (hnoSrk : noPtEqE srkE = true)
    (hnoC : noPtEqE cE = true) (hnoRc : noPtEqE rcE = true)
    (hnoRkM : noPtEqE rkME = true) (hnoCkR : noPtEqE ckRE = true)
    (hnoAux : noPtEqE auxE = true)
    {Bg Bsrk Bc Brc BrkM BckR Baux : ℕ}
    (hg : hctx.base.OK P (.ret gE) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) Bg)
    (hsrk : hctx.base.OK P (.ret srkE) (fun _ _ => True) Bsrk)
    (hc : hctx.base.OK P (.ret cE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Bc)
    (hrc : hctx.base.OK P (.ret rcE) (fun _ _ => True) Brc)
    (hrkM : hctx.base.OK P (.ret rkME) (fun _ _ => True) BrkM)
    (hckR : hctx.base.OK P (.ret ckRE) (fun _ _ => True) BckR)
    (haux : hctx.base.OK P (.ret auxE) (fun _ a => Hop2AuxMidInv done a) Baux) :
    hctx.OK P
      (hop2FinishNoneC M gE srkE cE rcE rkME ckRE auxE)
      (fun _ res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2)
      (Bg + 2 * Bsrk + Bc + 2 * Brc + BrkM + BckR + Baux +
        384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 29) := by
  let sendRealOptE : Expr AOps Γ (.opt (.prod BV256 BV256)) :=
    .letE (.pair rkME (.pair srkE rcE))
      (wk1Expr (liftExpr (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  have hsendOpt : hctx.base.OK P (.ret sendRealOptE) (fun _ _ => True) (BrkM + Bsrk + Brc + 2 ^ 28) :=
    (hctx.base.ok_letE (.pair rkME (.pair srkE rcE)) _
      (hctx.base.ok_pairE _ _ hrkM (hctx.base.ok_pairE _ _ hsrk hrc))
      (ok_wk1Expr hctx.base (P := fun _ => True) (Q := fun _ _ => True) _
        hrecv.ok_sendHalfRealE2EE (fun _ _ => trivial) (fun _ _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let tOuter : Ty ASig :=
    .prod (.opt (.prod BV256 BV256))
      (.prod GhostStT (.prod PK (.prod (B 32) (.prod BV256 (.prod BV256 (hop2AuxTy ℓ Pt))))))
  have houter : hctx.OK P
      (.ret (.pair sendRealOptE (.pair gE (.pair srkE (.pair cE (.pair rcE (.pair ckRE auxE)))))))
      (fun _ v => GhostSnapTightW ℓ Pt (2 * done + 2) v.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) v.2.2.2.1).length ≤ B_wire ∧ Hop2AuxMidInv done v.2.2.2.2.2.2)
      (Bg + 2 * Bsrk + Bc + 2 * Brc + BrkM + BckR + Baux + 2 ^ 28) :=
    hctx.of_noPtEqC
      (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
        dsimp only [sendRealOptE, noPtEqC, noPtEqE]
        rw [hnoRkM, hnoSrk, hnoRc, noPtEqE_wk1_liftExpr, hnoG, hnoC, hnoCkR, hnoAux]; rfl)
      ((hctx.base.ok_pairE sendRealOptE _ hsendOpt (hctx.base.ok_pairE gE _ hg
        (hctx.base.ok_pairE srkE _ hsrk (hctx.base.ok_pairE cE _ hc
          (hctx.base.ok_pairE rcE _ hrc (hctx.base.ok_pairE ckRE auxE hckR haux)))))).conseq
        (fun _ h => h) (fun _ _ _ ⟨_, hg0, _, hc0, _, _, haux0⟩ => ⟨hg0, hc0, haux0⟩) (by omega))
  unfold hop2FinishNoneC
  refine ok_bind_sub hctx houter (by omega) ?_
  let P1 : Env (tOuter :: Γ) → Prop := fun ρ1 => P (envTl ρ1) ∧
    GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1).2.1 ∧
    (aEnc ℓ Pt (.bytes 32) (envHd ρ1).2.2.2.1).length ≤ B_wire ∧ Hop2AuxMidInv done (envHd ρ1).2.2.2.2.2.2
  refine (ok_caseOpt_any (P := P1) (Qe := fun _ _ => True)
    (Q := fun _ res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2)
    (Be := 0) (Bbody := 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 25)
    hctx (.fst .v0) (.ret (.pair .none (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) _
    (hctx.of_noPtEqC rfl ((ok_fstE hctx.base (.var .zero) (ok_var hctx.base .zero)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (ok_evH hctx _ (by omega) fun ρ1 ⟨hp1, _⟩ => by
      rcases ρ1 with _ | ⟨_, _⟩; exact ⟨(fun _ _ hs => nomatch hs), hp1.2.2.2⟩) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P2 : Env (.prod BV256 BV256 :: tOuter :: Γ) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
  have hfin := ok_finishHop2DHAtomicC (P := P2) hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
    (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
    (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst .v0)
    (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) (.snd .v0)
    (.pair .none (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) .none))
    rfl rfl rfl rfl rfl rfl rfl rfl
    (ok_ev hctx.base _ fun ρ2 ⟨hp1, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp1.2.1)
    (ok_trivial20 hctx.base _ rfl rfl)
    (ok_ev hctx.base _ fun ρ2 ⟨hp1, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp1.2.2.1)
    (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)
    (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)
    (ok_ev hctx.base _ fun ρ2 _ j hj => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact nomatch hj)
  refine ok_bind_sub hctx hfin (by omega) ?_
  exact ok_evH hctx _ (by omega) fun ρ3 ⟨⟨hp1, _⟩, hout⟩ => by
    rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hout, hp1.2.2.2⟩

theorem ok_hop2LazyC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hrecv : Hop2RecvExprCerts hctx)
    {q done : ℕ} (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT)
    (hnoAux : noPtEqE auxE = true) (hnoT : noPtEqE tE = true) (hnoQ : noPtEqE qE = true)
    {Baux Bt Bq : ℕ}
    (haux : hctx.base.OK P (.ret auxE) (fun _ a => Hop2AuxCoreInv done a) Baux)
    (ht : hctx.base.OK P (.ret tE) (fun _ _ => True) Bt)
    (hq : hctx.base.OK P (.ret qE) (fun _ _ => True) Bq) :
    hctx.OK P (hop2LazyC M q auxE tE qE)
      (fun _ out => Hop2AuxMidInv done out.2)
      (Baux + Bt + Bq + q * 2 ^ 26 + 2 ^ 26) := by
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  let tOuter : Ty ASig := .prod (hop2AuxTy ℓ Pt) (.prod .nat PtT)
  have houter : hctx.OK P (.ret (.pair auxE (.pair tE qE)))
      (fun _ v => Hop2AuxCoreInv done v.1) (Baux + (Bt + Bq)) :=
    hctx.of_noPtEqC (by dsimp only [noPtEqC, noPtEqE]; rw [hnoAux, hnoT, hnoQ]; rfl)
      ((hctx.base.ok_pairE auxE (.pair tE qE) haux (hctx.base.ok_pairE tE qE ht hq)).conseq
        (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
  unfold hop2LazyC
  refine ok_bind_sub hctx houter (by omega) ?_
  let P1 : Env (tOuter :: Γ) → Prop := fun ρ1 => P (envTl ρ1) ∧ Hop2AuxCoreInv done (envHd ρ1).1
  rw [hM.embedCoin_eq]
  exact (ok_caseOpt_any (Bbody := 2 ^ 24) hctx _ _ _
    (hrecv.ok_hop2LookupE q hqFit (P := P1) (auxLazy (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0))
      rfl rfl rfl (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)
      (ok_trivial20 hctx.base _ rfl rfl))
    (ok_bind_sub hctx (ok_draw256_embed hctx) (by omega)
      (hctx.of_noPtEqC rfl ((hctx.base.ok_pairE .v0 _ (ok_var hctx.base .zero)
        (ok_auxConsLazy_mid hctx.base hd h2qFit (.fst .v1)
          (.pair (.pair (.fst (.snd .v1)) (.snd (.snd .v1))) .v0)
          (ok_ev hctx.base _ fun ρ2 ⟨⟨hp1, _⟩, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp1.2)
          (ok_trivial20 hctx.base _ rfl rfl))).conseq (fun _ h => h) (fun _ _ _ h => h.2) (by omega))))
    (ok_evH hctx _ (by decide) fun ρ2 ⟨hp1, _⟩ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hop2AuxMidInv_of_core hp1.2)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_hop2SendHalfSomeC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    {q done k : ℕ} (hd : done < q) (hk : k < 16) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (jE : Expr AOps Γ .nat) (q'E : Expr AOps Γ PtT)
    (hnoCh : noPtEqE challE = true) (hnoJ : noPtEqE jE = true) (hnoQ' : noPtEqE q'E = true)
    {Bch Bj Bq' : ℕ}
    (hch : hctx.base.OK P (.ret challE) (fun _ _ => True) Bch)
    (hj : hctx.base.OK P (.ret jE) (fun _ j => j ≤ 2 * done + 2) Bj)
    (hq' : hctx.base.OK P (.ret q'E) (fun _ _ => True) Bq') :
    hctx.OK P (hop2SendHalfSomeC M k challE jE q'E)
      (fun _ res => ∀ v, res = some v → ∀ j', v.1 = some j' → j' ≤ 2 * (done + 1) + 1)
      (Bch + Bj + Bq' + 2 ^ 28) := by
  have hkFit : Fits w k := fits_of_lt64 hctx.base.hw64 k (by omega)
  have hf1 : Fits w 1 := fits_of_lt64 hctx.base.hw64 1 (by decide)
  let tOuter : Ty ASig := .prod (hop2ChallTy ℓ Pt) (.prod .nat PtT)
  let Qsh : (hop2SendHalfResTy ℓ Pt).denote → Prop :=
    fun res => ∀ v, res = some v → ∀ j', v.1 = some j' → j' ≤ 2 * (done + 1) + 1
  have houter : hctx.OK P (.ret (.pair challE (.pair jE q'E)))
      (fun _ v => v.2.1 ≤ 2 * done + 2) (Bch + (Bj + Bq')) :=
    hctx.of_noPtEqC (by dsimp only [noPtEqC, noPtEqE]; rw [hnoCh, hnoJ, hnoQ']; rfl)
      ((hctx.base.ok_pairE challE (.pair jE q'E) hch (hctx.base.ok_pairE jE q'E hj hq')).conseq
        (fun _ h => h) (fun _ _ _ ⟨_, hj0, _⟩ => hj0) le_rfl)
  unfold hop2SendHalfSomeC
  refine ok_bind_sub hctx houter (by omega) ?_
  let P1 : Env (tOuter :: Γ) → Prop := fun ρ1 => P (envTl ρ1) ∧ (envHd ρ1).2.1 ≤ 2 * done + 2
  have hptZ : hctx.OK P1 (.ret (sGroupOp .ptIsZero (.snd (.snd .v0)))) (fun _ _ => True) (2 ^ 22) :=
    hctx.of_noPtEqC rfl ((ok_ptIsZero hctx.base (.snd (.snd .v0)) (ok_trivial20 hctx.base _ rfl rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
  refine (ok_ite_any (P := P1) (Q := fun _ r => Qsh r) (Bbody := 2 ^ 27 + 2 ^ 26) hctx _ (.ret .none) _ hptZ
    (hctx.of_noPtEqC rfl ((ok_none hctx.base).conseq (fun _ h => h)
      (fun _ _ _ hn _ hs => by rw [hn] at hs; exact nomatch hs) (by decide))) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P2 : Env (tOuter :: Γ) → Prop := fun ρ1 => P1 ρ1 ∧ True
  rw [hM.embedCoin_eq]
  have hltBr : hctx.OK (fun ρ1 => P2 ρ1 ∧ True)
      (.bind (embedAtomicSmp hctx.base.I₀ draw256Coin)
        (.ret (.some (.pair (.some (.add (.fst (.snd .v1)) (.nat 1)))
          (.pair (sPureOp (.bv256Lit 0) .unit)
            (.pair .v0 (.some (.pair (.pair (.fst (.snd .v1)) (.snd (.snd .v1))) .v0))))))))
      (fun _ r => Qsh r) (2 ^ 27 + 2 ^ 26) := by
    refine ok_bind_sub hctx (ok_draw256_embed hctx) (by omega) ?_
    have hadd : hctx.base.OK (fun ρ3 : Env (BV256 :: tOuter :: Γ) => (P2 (envTl ρ3) ∧ True) ∧ True)
        (.ret (.some (.add (.fst (.snd .v1)) (.nat 1))))
        (fun _ o => ∀ j', o = some j' → j' ≤ 2 * (done + 1) + 1) 0 :=
      ok_pureE hctx.base _ rfl rfl fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨v0, _⟩⟩
        have hle1 : v0.2.1 + 1 ≤ 2 * (done + 1) + 1 := (Nat.add_le_add_right hp1.2 1).trans (by omega)
        exact ⟨⟨trivial, hf1, lt_of_le_of_lt hle1 (lt_of_le_of_lt (by omega) h2qFit)⟩, le_rfl,
          fun j' hj' => by dsimp only [Expr.eval, Expr.v1, Env.get] at hj'; cases hj'; exact hle1⟩
    exact hctx.of_noPtEqC rfl ((hctx.base.ok_someE _ (hctx.base.ok_pairE _ _ hadd
      (hctx.base.ok_pairE _ _ (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, hr, h1, _⟩ _ hs => by rw [hr] at hs; cases hs; exact h1) (by omega))
  refine (ok_ite_any (P := P2) (Qb := fun _ _ => True) (Q := fun _ r => Qsh r) (Bb := 0) (Bbody := 2 ^ 27 + 2 ^ 26) hctx
    (.lt (.fst (.snd .v0)) (.nat k)) _ _
    (hctx.of_noPtEqC rfl (ok_pureE hctx.base _ rfl rfl fun _ _ _ => ⟨⟨trivial, hkFit⟩, le_rfl, trivial⟩))
    hltBr ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P3 : Env (tOuter :: Γ) → Prop := fun ρ1 => P2 ρ1 ∧ True
  have heqBr : hctx.OK (fun ρ1 => P3 ρ1 ∧ True)
      (.ret (.some (.pair (.some (.add (.fst (.snd .v0)) (.nat 1)))
        (.pair (sPureOp (.bv256Lit 0) .unit)
          (.pair (.snd (.fst .v0))
            (.some (.pair (.pair (.fst (.snd .v0)) (.snd (.snd .v0))) (.snd (.fst .v0)))))))))
      (fun _ r => Qsh r) (2 ^ 27 + 2 ^ 25) := by
    have hadd : hctx.base.OK (fun ρ1 : Env (tOuter :: Γ) => P3 ρ1 ∧ True)
        (.ret (.some (.add (.fst (.snd .v0)) (.nat 1))))
        (fun _ o => ∀ j', o = some j' → j' ≤ 2 * (done + 1) + 1) 0 :=
      ok_pureE hctx.base _ rfl rfl fun ρ1 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ _ => by
        rcases ρ1 with _ | ⟨v0, _⟩
        have hle1 : v0.2.1 + 1 ≤ 2 * (done + 1) + 1 := (Nat.add_le_add_right hp1.2 1).trans (by omega)
        exact ⟨⟨trivial, hf1, lt_of_le_of_lt hle1 (lt_of_le_of_lt (by omega) h2qFit)⟩, le_rfl,
          fun j' hj' => by dsimp only [Expr.eval, Expr.v0, Env.get] at hj'; cases hj'; exact hle1⟩
    exact hctx.of_noPtEqC rfl ((hctx.base.ok_someE _ (hctx.base.ok_pairE _ _ hadd
      (hctx.base.ok_pairE _ _ (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, hr, h1, _⟩ _ hs => by rw [hr] at hs; cases hs; exact h1) (by decide))
  have hgtBr : hctx.OK (fun ρ1 => P3 ρ1 ∧ True)
      (.bind (M.stepC (.fst (.fst .v0)) (.snd (.snd .v0)))
        (.ret (.letE (sGroupOp .rootExpandPrg .v0)
          (.some (.pair .none (.pair (.fst .v0) (.pair (.snd .v0) .none)))))))
      (fun _ r => Qsh r) (2 ^ 27 + 2 ^ 25) := by
    refine ok_bind_sub hctx (hM.ok_stepC (P := fun ρ1 : Env (tOuter :: Γ) => P3 ρ1 ∧ True)
      (.fst (.fst .v0)) (.snd (.snd .v0)) rfl rfl
      (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)) (by omega) ?_
    exact hctx.of_noPtEqC rfl ((hctx.base.ok_letE (Qu := fun _ r => Qsh r) _ _
      ((ok_rootExpandPrg hctx.base (.var .zero)
        ((ok_var hctx.base .zero).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (ok_ev hctx.base (.some (.pair .none (.pair (.fst .v0) (.pair (.snd .v0) .none))))
        fun ρ4 _ _ hs _ hj' => by
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩; dsimp only [Expr.eval, Expr.v0, Env.get] at hs; cases hs; exact nomatch hj')).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))
  exact (ok_ite_any (P := P3) (Qb := fun _ _ => True) (Q := fun _ r => Qsh r) (Bb := 0) (Bbody := 2 ^ 27 + 2 ^ 25) hctx
    (.eqN (.fst (.snd .v0)) (.nat k)) _ _
    (hctx.of_noPtEqC rfl (ok_pureE hctx.base _ rfl rfl fun _ _ _ => ⟨⟨trivial, hkFit⟩, le_rfl, trivial⟩))
    heqBr hgtBr).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)

theorem ok_hop2DHC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (B_wire : ℕ) {q done k : ℕ} (hd : done < q) (hk : k < 16)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256)
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256)
    (hnoCh : noPtEqE challE = true) (hnoAux : noPtEqE auxE = true)
    (hnoT : noPtEqE tE = true) (hnoCoins : noPtEqE coinsE = true)
    (hnoG : noPtEqE gE = true) (hnoSrk : noPtEqE srkE = true)
    (hnoC : noPtEqE cE = true) (hnoRc : noPtEqE rcE = true)
    {Bch Baux Bt Bcoins Bg Bsrk Bc Brc : ℕ}
    (hch : hctx.base.OK P (.ret challE) (fun _ _ => True) Bch)
    (haux : hctx.base.OK P (.ret auxE) (fun _ a => Hop2AuxCoreInv done a) Baux)
    (ht : hctx.base.OK P (.ret tE) (fun _ t => t ≤ 2 * done + 1) Bt)
    (hcoins : hctx.base.OK P (.ret coinsE) (fun _ _ => True) Bcoins)
    (hg : hctx.base.OK P (.ret gE) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) Bg)
    (hsrk : hctx.base.OK P (.ret srkE) (fun _ _ => True) Bsrk)
    (hc : hctx.base.OK P (.ret cE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Bc)
    (hrc : hctx.base.OK P (.ret rcE) (fun _ _ => True) Brc) :
    hctx.OK P (hop2DHC M q k challE auxE tE coinsE gE srkE cE rcE)
      (fun _ res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2)
      (Bch + Baux + Bt + Bcoins + 2 * Bg + 2 * Bsrk + Bc + Brc +
        384 * B_wire + 8192 * ℓ + q * 2 ^ 28 + 2 ^ 39 + 2 ^ 37 + 2 ^ 35) := by
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_0 : 2 * done + 2 ≤ 2 ^ 144 := by omega
  have hqp1Fit : Fits w (q + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hkp1Fit : Fits w (k + 1) := fits_of_lt64 hctx.base.hw64 (k + 1) (by omega)
  have hf1 : Fits w 1 := fits_of_lt64 hctx.base.hw64 1 (by decide)
  let hasScE : Expr AOps Γ .bool :=
    .letE gE (wk1Expr (liftExpr (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  have hhasSc : hctx.base.OK P (.ret hasScE) (fun _ _ => True) (Bg + 2 ^ 29) :=
    hctx.base.ok_letE gE _ hg
      (ok_wk1Expr hctx.base (P := fun g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (Q := fun _ _ => True) _
        (hrecv.ok_hasSenderChainE2EE hepFit0 hep144_0 fun ρ0 h0 => by cases ρ0 with | cons g0 _ => exact h0.1)
        (fun _ h => h.2) (fun _ _ _ _ => trivial))
  let t0 : Ty ASig :=
    .prod (.opt PtT) (.prod .bool (.prod (hop2ChallTy ℓ Pt)
      (.prod (hop2AuxTy ℓ Pt) (.prod .nat (.prod BV256 (.prod GhostStT (.prod PK (.prod (B 32) BV256))))))))
  let Qres : (hop2RecvResTy ℓ Pt).denote → Prop := fun res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2
  have houter : hctx.OK P
      (.ret (.pair (dhTargetPtAtomicE srkE) (.pair hasScE (.pair challE
        (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))))))
      (fun _ v => Hop2AuxCoreInv done v.2.2.2.1 ∧ v.2.2.2.2.1 ≤ 2 * done + 1 ∧
        GhostSnapTightW ℓ Pt (2 * done + 2) v.2.2.2.2.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) v.2.2.2.2.2.2.2.2.1).length ≤ B_wire)
      (Bch + Baux + Bt + Bcoins + 2 * Bg + 2 * Bsrk + Bc + Brc + 2 ^ 29 + 2 ^ 26) :=
    hctx.of_noPtEqC
      (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
        dsimp only [dhTargetPtAtomicE, CryptoGames.SM.orE, sPtDecOp, sGroupOp, sCurveOp,
          sessPtDecOp, sessGroupOp, sessCurveOp, hasScE, noPtEqC, noPtEqE]
        rw [hnoSrk, hnoG, noPtEqE_wk1_liftExpr, hnoCh, hnoAux, hnoT, hnoCoins, hnoC, hnoRc]; rfl)
      ((hctx.base.ok_pairE _ _ (hrecv.ok_dhTargetPtAtomicE srkE hnoSrk hsrk)
        (hctx.base.ok_pairE _ _ hhasSc (hctx.base.ok_pairE _ _ hch (hctx.base.ok_pairE _ _ haux
          (hctx.base.ok_pairE _ _ ht (hctx.base.ok_pairE _ _ hcoins (hctx.base.ok_pairE _ _ hg
            (hctx.base.ok_pairE _ _ hsrk (hctx.base.ok_pairE _ _ hc hrc))))))))).conseq
        (fun _ h => h) (fun _ _ _ ⟨_, _, _, ha0, ht0, _, hg0, _, hc0, _⟩ => ⟨ha0, ht0, hg0, hc0⟩) (by omega))
  unfold hop2DHC
  refine ok_bind_sub hctx houter (by omega) ?_
  let P1 : Env (t0 :: Γ) → Prop := fun ρ1 => P (envTl ρ1) ∧
    Hop2AuxCoreInv done (envHd ρ1).2.2.2.1 ∧ (envHd ρ1).2.2.2.2.1 ≤ 2 * done + 1 ∧
    GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1).2.2.2.2.2.2.1 ∧
    (aEnc ℓ Pt (.bytes 32) (envHd ρ1).2.2.2.2.2.2.2.2.1).length ≤ B_wire
  let Bbody0 : ℕ := 384 * B_wire + 8192 * ℓ + q * 2 ^ 28 + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 33
  refine (ok_caseOpt_any (P := P1) (Qe := fun _ _ => True) (Q := fun _ r => Qres r) (Be := 0) (Bbody := Bbody0)
    hctx (.fst .v0) (.ret (.pair .none (.fst (.snd (.snd (.snd .v0)))))) _
    (hctx.of_noPtEqC rfl ((ok_fstE hctx.base (.var .zero) (ok_var hctx.base .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (ok_evH hctx _ (by omega) fun ρ1 ⟨hp1, _⟩ => by rcases ρ1 with _ | ⟨_, _⟩; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P2 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
  refine (ok_ite_any (P := P2) (Qb := fun _ _ => True) (Q := fun _ r => Qres r) (Bb := 0) (Bbody := Bbody0)
    hctx (.fst (.snd .v1)) _ (.ret (.pair .none (.fst (.snd (.snd (.snd .v1))))))
    (hctx.of_noPtEqC rfl (ok_pureE hctx.base _ rfl rfl fun _ _ _ => ⟨trivial, le_rfl, trivial⟩)) ?_
    (ok_evH hctx _ (by omega) fun ρ2 ⟨⟨hp1, _⟩, _⟩ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P3 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P2 ρ2 ∧ True
  let qPtE : Expr AOps (PtT :: t0 :: Γ) PtT := sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)
  have hqPt : ∀ {P' : Env (PtT :: t0 :: Γ) → Prop}, hctx.base.OK P' (.ret qPtE) (fun _ _ => True) (2 ^ 22) :=
    fun {_} => (ok_ptDh hctx.base _ (ok_trivial20 hctx.base _ rfl rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
  refine (ok_ite_any (P := P3) (Q := fun _ r => Qres r) (Bb := 2 ^ 23)
    (Bbody := 384 * B_wire + 8192 * ℓ + q * 2 ^ 28 + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 32)
    hctx _ (.ret (.pair .none (.fst (.snd (.snd (.snd .v1)))))) _
    (hctx.of_noPtEqC rfl ((ok_ptIsZero hctx.base qPtE hqPt).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)))
    (ok_evH hctx _ (by omega) fun ρ2 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P4 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P3 ρ2 ∧ True
  have hfinishExp : ∀ {a : Ty ASig} {P0 : Env (a :: PtT :: t0 :: Γ) → Prop}
      (kE : Expr AOps (a :: PtT :: t0 :: Γ) BV256)
      (auxE' : Expr AOps (.prod BV256 BV256 :: a :: PtT :: t0 :: Γ) (hop2AuxTy ℓ Pt)),
      noPtEqE kE = true → isNoGrowFixedPureE kE = true → fpcPowLe 20 kE = true →
      noPtEqE auxE' = true → isNoGrowFixedPureE auxE' = true → fpcPowLe 20 auxE' = true →
      (∀ ρ3, P0 ρ3 → P1 (envTl (envTl ρ3))) →
      (∀ ρ4 : Env (.prod BV256 BV256 :: a :: PtT :: t0 :: Γ), P0 (envTl ρ4) → Hop2AuxMidInv done (auxE'.eval ρ4)) →
      hctx.OK P0
        (.bind (.ret (sGroupOp .rootExpandPrg kE))
          (hop2FinishNoneC M
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))))
            (.fst .v0) (.snd .v0) auxE'))
        (fun _ r => Qres r) (384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 30) :=
    fun kE auxE' hnoK hfixK hBpK hnoA hfixA hBpA hP1 hAux =>
      ok_bind_sub (Bc := 2 ^ 24) hctx
        (hctx.of_noPtEqC hnoK
          ((ok_rootExpandPrg hctx.base kE (ok_trivial20 hctx.base kE hfixK hBpK)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by decide))) (by omega)
        ((ok_hop2FinishNoneC hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
          _ _ _ _ (.fst .v0) (.snd .v0) auxE' rfl rfl rfl rfl rfl rfl hnoA
          (ok_ev hctx.base _ fun ρ4 hp => by have h := hP1 _ hp.1; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h.2.2.2.1)
          (ok_trivial20 hctx.base _ rfl rfl)
          (ok_ev hctx.base _ fun ρ4 hp => by have h := hP1 _ hp.1; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h.2.2.2.2)
          (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)
          (ok_trivial20 hctx.base _ rfl rfl)
          (ok_ev hctx.base auxE' (fun ρ4 hp => hAux ρ4 hp.1) hfixA hBpA)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega))
  refine (ok_ite_any (P := P4) (Qb := fun _ _ => True) (Q := fun _ r => Qres r) (Bb := 0)
    (Bbody := 384 * B_wire + 8192 * ℓ + q * 2 ^ 28 + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 32) hctx
    (.lt (.fst (.snd (.snd (.snd (.snd .v1))))) (.nat (k + 1))) _ _
    (hctx.of_noPtEqC rfl (ok_pureE hctx.base _ rfl rfl fun _ _ _ => ⟨⟨trivial, hkp1Fit⟩, le_rfl, trivial⟩))
    ?thenKp1 ?elseKp1).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case thenKp1 =>
    let P5 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P4 ρ2 ∧ True
    refine (ok_caseOpt_any (P := P5) (Qe := fun _ _ => True) (Q := fun _ r => Qres r)
      (Bbody := 384 * B_wire + 8192 * ℓ + q * 2 ^ 27 + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 31) hctx _ _ _
      (hrecv.ok_hop2LookupE (q + 1) hqp1Fit (P := P5) (auxMade (.fst (.snd (.snd (.snd .v1)))))
        (.fst (.snd (.snd (.snd (.snd .v1))))) qPtE rfl rfl rfl
        (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl) hqPt)
      ?lkNone ?lkSome).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case lkNone =>
      let P6 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P5 ρ2 ∧ True
      refine ok_bind_sub hctx
        (ok_hop2LazyC (P := P6) hctx hM hrecv hd h2qFit
          (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd (.snd .v1))))) qPtE rfl rfl rfl
          (ok_ev hctx.base _ fun ρ2 ⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp1.2.1)
          (ok_trivial20 hctx.base _ rfl rfl) hqPt) (by omega) ?_
      exact (hfinishExp (.fst .v0) (.snd .v1) rfl rfl rfl rfl rfl rfl
        (fun ρ3 ⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => hp1)
        (fun ρ4 ⟨_, hmid⟩ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hmid)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case lkSome =>
      let P6s : Env (BV256 :: PtT :: t0 :: Γ) → Prop := fun ρ3 => P5 (envTl ρ3) ∧ True
      have hjAdd : hctx.base.OK P6s (.ret (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1)))
          (fun _ j => j ≤ 2 * done + 2) 0 :=
        ok_pureE hctx.base _ rfl rfl fun ρ3 ⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
          have hle1 : v0.2.2.2.2.1 + 1 ≤ 2 * done + 2 := Nat.add_le_add_right hp1.2.2.1 1
          exact ⟨⟨trivial, hf1, lt_of_le_of_lt hle1 (lt_of_le_of_lt (by omega) h2qFit)⟩, le_rfl, hle1⟩
      refine ok_bind_sub hctx
        (ok_hop2SendHalfSomeC (P := P6s) hctx hM hd hk h2qFit (.fst (.snd (.snd .v2)))
          (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1))
          (sGroupOp .ptDh (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))) .v1))
          rfl rfl rfl (ok_trivial20 hctx.base _ rfl rfl) hjAdd
          ((ok_ptDh hctx.base _ (ok_trivial20 hctx.base _ rfl rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
        (by omega) ?_
      let P7 : Env (hop2SendHalfResTy ℓ Pt :: BV256 :: PtT :: t0 :: Γ) → Prop :=
        fun ρ4 => P6s (envTl ρ4) ∧ ∀ v, envHd ρ4 = some v → ∀ j', v.1 = some j' → j' ≤ 2 * (done + 1) + 1
      refine (ok_caseOpt_any (P := P7)
        (Qe := fun _ o => ∀ v, o = some v → ∀ j', v.1 = some j' → j' ≤ 2 * (done + 1) + 1)
        (Q := fun _ r => Qres r) (Be := 0) (Bbody := 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 25)
        hctx .v0 (.ret (.pair .none (.fst (.snd (.snd (.snd .v3)))))) _
        (hctx.of_noPtEqC rfl ((ok_var hctx.base .zero).conseq (fun _ h => h)
          (fun ρ4 _ hp7 ho => by rcases ρ4 with _ | ⟨_, _⟩; subst ho; exact hp7.2) le_rfl))
        (ok_evH hctx _ (by omega) fun ρ4 ⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => by
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) ?_).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
      let tShIn : Ty ASig := .prod (.opt .nat) (.prod BV256 (.prod BV256 (.opt (hop2EntryTy ℓ Pt))))
      let Γ8 : List (Ty ASig) := tShIn :: hop2SendHalfResTy ℓ Pt :: BV256 :: PtT :: t0 :: Γ
      let P8 : Env Γ8 → Prop := fun ρ5 => P7 (envTl ρ5) ∧ ∀ v, some (envHd ρ5) = some v → ∀ j', v.1 = some j' → j' ≤ 2 * (done + 1) + 1
      let p4 : Expr AOps Γ8 _ := .snd (.snd .v4)
      let rc4 : Expr AOps Γ8 BV256 := .snd (.snd (.snd (.snd (.snd (.snd (.snd p4))))))
      refine ok_bind_sub hctx
        (ok_finishHop2DHAtomicC (P := P8) hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
          (.fst (.snd (.snd (.snd (.snd p4))))) (.fst (.snd (.snd (.snd (.snd (.snd p4))))))
          (.fst (.snd (.snd (.snd (.snd (.snd (.snd p4))))))) rc4
          (.fst (.snd .v0)) .v2 (.fst (.snd (.snd .v0))) (.pair (.fst .v0) (.pair rc4 (.snd (.snd (.snd .v0)))))
          rfl rfl rfl rfl rfl rfl rfl rfl
          (ok_ev hctx.base _ fun ρ5 ⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => by
            dsimp only [Γ8] at ρ5; rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp1.2.2.2.1)
          (ok_trivial20 hctx.base _ rfl rfl)
          (ok_ev hctx.base _ fun ρ5 ⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => by
            dsimp only [Γ8] at ρ5; rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp1.2.2.2.2)
          (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)
          (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)
          (ok_ev hctx.base _ fun ρ5 ⟨_, hsh0⟩ j hj => by
            dsimp only [Γ8] at ρ5; rcases ρ5 with _ | ⟨sh0, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hsh0 sh0 rfl j hj))
        (by omega) ?_
      exact ok_evH hctx _ (by omega) fun ρ6 ⟨⟨⟨⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hout⟩ => by
        rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
        exact ⟨hout, hop2AuxMidInv_of_core hp1.2.1⟩
  case elseKp1 =>
    let P5e : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => P4 ρ2 ∧ True
    refine ok_bind_sub hctx
      (hM.ok_stepC (P := P5e) (.fst (.fst (.snd (.snd .v1)))) qPtE rfl rfl
        (ok_trivial20 hctx.base _ rfl rfl) hqPt) (by omega) ?_
    exact (hfinishExp .v0 (.fst (.snd (.snd (.snd .v3)))) rfl rfl rfl rfl rfl rfl
      (fun ρ3 ⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩ => hp1)
      (fun ρ4 ⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, _⟩, _⟩ => by
        rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hop2AuxMidInv_of_core hp1.2.1)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_hop2RecvC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (B_wire : ℕ) {q done k : ℕ} (hd : done < q) (hk : k < 16)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256)
    (hnoCh : noPtEqE challE = true) (hnoAux : noPtEqE auxE = true)
    (hnoG : noPtEqE gE = true) (hnoC : noPtEqE cE = true) (hnoRc : noPtEqE rcE = true)
    {Bch Baux Bg Bc Brc : ℕ}
    (hch : hctx.base.OK P (.ret challE) (fun _ _ => True) Bch)
    (haux : hctx.base.OK P (.ret auxE) (fun _ a => Hop2AuxCoreInv done a) Baux)
    (hg : hctx.base.OK P (.ret gE) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) Bg)
    (hc : hctx.base.OK P (.ret cE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Bc)
    (hrc : hctx.base.OK P (.ret rcE) (fun _ _ => True) Brc) :
    hctx.OK P (hop2RecvC M q k challE auxE gE cE rcE)
      (fun _ res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2)
      (Bch + Baux + Bg + Bc + Brc +
        408 * B_wire + 8448 * ℓ + q * 2 ^ 28 + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 34 + 2 ^ 32) := by
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hepFit1 : Fits w ((2 * done + 2) + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_0 : 2 * done + 2 ≤ 2 ^ 144 := by omega
  have hep144_1 : (2 * done + 2) + 1 ≤ 2 ^ 144 := by omega
  let Qres : (hop2RecvResTy ℓ Pt).denote → Prop := fun res => Hop2OutPost ℓ Pt done res.1 ∧ Hop2AuxMidInv done res.2
  have hrealRecv : ∀ {Δ : List (Ty ASig)} {P0 : Env Δ → Prop}
      (g1 : Expr AOps Δ GhostStT) (c1 : Expr AOps Δ (B 32))
      (rc1 : Expr AOps Δ BV256) (aux1 : Expr AOps Δ (hop2AuxTy ℓ Pt)),
      noPtEqE g1 = true → noPtEqE c1 = true → noPtEqE rc1 = true → noPtEqE aux1 = true →
      hctx.base.OK P0 (.ret g1) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (2 ^ 20) →
      hctx.base.OK P0 (.ret c1) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) (2 ^ 20) →
      hctx.base.OK P0 (.ret rc1) (fun _ _ => True) (2 ^ 20) →
      hctx.base.OK P0 (.ret aux1) (fun _ a => Hop2AuxCoreInv done a) (2 ^ 20) →
      hctx.OK P0
        (.bind (.ret (.pair aux1 .unit))
          (.bind (M.embedCoin (drReceiveAtomicC (coinOnlyIface ℓ Pt)
              (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))))
            (.caseOpt .v0 (.ret (.pair .none (.fst .v1))) (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2))))))
        (fun _ r => Qres r) (384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37 + 2 ^ 24) := by
    intro Δ P0 g1 c1 rc1 aux1 hng hnc hnrc hnaux hg1 hc1 hrc1 haux1
    rw [hM.embedCoin_drReceiveAtomicC]
    refine ok_bind_sub (Bc := 2 ^ 20) hctx (hctx.of_noPtEqC (by dsimp only [noPtEqC, noPtEqE]; rw [hnaux]; rfl)
      ((hctx.base.ok_pairE aux1 .unit haux1 (ok_unit hctx.base)).conseq (fun _ h => h) (fun _ _ _ h => h.1) (by omega)))
      (by omega) ?_
    let tAU : Ty ASig := .prod (hop2AuxTy ℓ Pt) .unit
    let Pr1 : Env (tAU :: Δ) → Prop := fun ρ' => P0 (envTl ρ') ∧ Hop2AuxCoreInv done (envHd ρ').1
    let drInp : Expr AOps (tAU :: Δ) _ := .pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1))
    have hnoInp : noPtEqE drInp = true := by
      dsimp only [drInp, noPtEqE]
      rw [renExpr_eq_renameM, noPtEqE_renameM, hng, renExpr_eq_renameM, noPtEqE_renameM, hnc,
        renExpr_eq_renameM, noPtEqE_renameM, hnrc]; rfl
    have hdrCall : hctx.OK Pr1 (drReceiveAtomicC (withAtomicSmp hctx.base.I₀) drInp)
        (fun _ out => ∀ g' tOut idxOut pt, out = some (g', (tOut, (idxOut, pt))) →
          GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g' ∧ tOut ≤ 2 * (done + 1) + 2)
        (3 * 2 ^ 20 + 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37) :=
      hctx.of_noPtEqC (noPtEqC_drReceiveAtomicC _ drInp hnoInp)
        ((hdr.ok_drReceive B_wire hepFit1 hep144_1 hWireFit drInp
          ((hctx.base.ok_pairE _ _ (ok_renSucc hctx.base g1 hg1 fun _ h => h.1)
            (hctx.base.ok_pairE _ _ (ok_renSucc hctx.base c1 hc1 fun _ h => h.1)
              (ok_renSucc hctx.base rc1 hrc1 fun _ h => h.1))).conseq
            (fun _ h => h) (fun _ _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (by omega))).conseq (fun _ h => h)
          (fun _ _ _ h g' tOut idxOut pt hs => by
            obtain ⟨hg', ht', _⟩ := h g' tOut idxOut pt hs
            exact ⟨hg'.mono (by omega), Nat.le_trans ht' (by show 2 * done + 2 + 1 ≤ 2 * (done + 1) + 2; omega)⟩) le_rfl)
    refine ok_bind_sub hctx hdrCall (by omega) ?_
    let tDrOut : Ty ASig := .opt (.prod GhostStT (.prod .nat (.prod .nat PlainT)))
    let Pr2 : Env (tDrOut :: tAU :: Δ) → Prop :=
      fun ρ'' => Pr1 (envTl ρ'') ∧ ∀ g' tOut idxOut pt, envHd ρ'' = some (g', (tOut, (idxOut, pt))) →
        GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g' ∧ tOut ≤ 2 * (done + 1) + 2
    exact (ok_caseOpt_any (P := Pr2)
      (Qe := fun _ o => ∀ g' tOut idxOut pt, o = some (g', (tOut, (idxOut, pt))) →
        GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) g' ∧ tOut ≤ 2 * (done + 1) + 2)
      (Q := fun _ r => Qres r) (Be := 0) (Bbody := 2 ^ 20)
      hctx .v0 (.ret (.pair .none (.fst .v1))) (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2)))
      (hctx.of_noPtEqC rfl ((ok_var hctx.base .zero).conseq (fun _ h => h)
        (fun ρ'' _ hp2 ho => by rcases ρ'' with _ | ⟨_, _⟩; subst ho; exact hp2.2) le_rfl))
      (ok_evH hctx _ le_rfl fun ρ'' ⟨⟨⟨_, haux0⟩, _⟩, _⟩ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core haux0⟩)
      (ok_evH hctx _ le_rfl fun ρ''' ⟨⟨⟨_, haux0⟩, _⟩, hquad⟩ => by
        rcases ρ''' with _ | ⟨⟨g', t', i', m'⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
        exact ⟨fun qd uOpt hs => by
          dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get] at hs; cases hs
          obtain ⟨hg', ht'⟩ := hquad g' t' i' m' rfl; exact ⟨hg', ht', fun _ hu => nomatch hu⟩,
          hop2AuxMidInv_of_core haux0⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let t0 : Ty ASig := .prod (hop2ChallTy ℓ Pt) (.prod (hop2AuxTy ℓ Pt) (.prod GhostStT (.prod (B 32) BV256)))
  have houter : hctx.OK P (.ret (.pair challE (.pair auxE (.pair gE (.pair cE rcE)))))
      (fun _ v => Hop2AuxCoreInv done v.2.1 ∧ GhostSnapTightW ℓ Pt (2 * done + 2) v.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) v.2.2.2.1).length ≤ B_wire)
      (Bch + Baux + Bg + Bc + Brc) :=
    hctx.of_noPtEqC (by dsimp only [noPtEqC, noPtEqE]; rw [hnoCh, hnoAux, hnoG, hnoC, hnoRc]; rfl)
      ((hctx.base.ok_pairE _ _ hch (hctx.base.ok_pairE _ _ haux
        (hctx.base.ok_pairE _ _ hg (hctx.base.ok_pairE _ _ hc hrc)))).conseq
        (fun _ h => h) (fun _ _ _ ⟨_, ha0, hg0, hc0, _⟩ => ⟨ha0, hg0, hc0⟩) (by omega))
  unfold hop2RecvC
  refine ok_bind_sub hctx houter (by omega) ?_
  let P1 : Env (t0 :: Γ) → Prop := fun ρ1 => P (envTl ρ1) ∧
    Hop2AuxCoreInv done (envHd ρ1).2.1 ∧ GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1).2.2.1 ∧
    (aEnc ℓ Pt (.bytes 32) (envHd ρ1).2.2.2.1).length ≤ B_wire
  refine (ok_caseOpt_any (P := P1) (Qe := fun _ _ => True) (Q := fun _ r => Qres r)
    (Be := 24 * B_wire + 256 * ℓ + 2 ^ 21)
    (Bbody := 384 * B_wire + 8192 * ℓ + q * 2 ^ 28 + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 34 + 2 ^ 31 + 2 ^ 24)
    hctx _ (.ret (.pair .none (.fst (.snd .v0)))) _
    (hctx.of_noPtEqC rfl ((ok_signalMsgParse (Qc := fun _ _ => True) hctx.base B_wire (lt_of_le_of_lt (by omega) hWireFit) _
      (ok_ev hctx.base _ fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, _⟩; exact ⟨hp1.2.2.2, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)))
    (ok_evH hctx _ (by omega) fun ρ1 ⟨hp1, _⟩ => by
      rcases ρ1 with _ | ⟨_, _⟩; exact ⟨(fun _ _ hs => nomatch hs), hop2AuxMidInv_of_core hp1.2.1⟩) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let P2 : Env (signalParsedT :: t0 :: Γ) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
  have hpartyB : hctx.base.OK P2 (.ret (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v1))))))
      (fun _ _ => True) (2 ^ 33 + 2 ^ 20) :=
    (ok_fstE hctx.base _ (ok_ghostStateSplit_tight hctx.base hepFit0 hep144_0 (.fst (.snd (.snd .v1)))
      (ok_ev hctx.base _ fun ρ2 ⟨hp1, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp1.2.2.1))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  refine (ok_caseOpt_any (P := P2) (Qe := fun _ o => ∀ j, o = some j → j ≤ 2 * done + 1) (Q := fun _ r => Qres r)
    (Be := 2 ^ 33 + 2 ^ 21)
    (Bbody := 384 * B_wire + 8192 * ℓ + q * 2 ^ 28 + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 33 + 2 ^ 31) hctx _ _ _
    (hctx.of_noPtEqC rfl ((ok_pGet_sm hctx.base (auxIdx (.fst (.snd .v1))) _
      (ok_ev hctx.base _ fun ρ2 ⟨hp1, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp1.2.1.2.2.1, hp1.2.1.2.2.2⟩)
      hpartyB).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)))
    ?idxNone ?idxSome).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case idxNone =>
    exact (hrealRecv (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
      (.snd (.snd (.snd (.snd .v1)))) (.fst (.snd .v1)) rfl rfl rfl rfl
      (ok_ev hctx.base _ fun ρ2 ⟨⟨hp1, _⟩, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp1.2.2.1)
      (ok_ev hctx.base _ fun ρ2 ⟨⟨hp1, _⟩, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp1.2.2.2)
      (ok_trivial20 hctx.base _ rfl rfl)
      (ok_ev hctx.base _ fun ρ2 ⟨⟨hp1, _⟩, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp1.2.1)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case idxSome =>
    let P3 : Env (.nat :: signalParsedT :: t0 :: Γ) → Prop :=
      fun ρ3 => P2 (envTl ρ3) ∧ ∀ j, some (envHd ρ3) = some j → j ≤ 2 * done + 1
    let needsDh2 : Expr AOps (.nat :: signalParsedT :: t0 :: Γ) .bool :=
      .letE (.pair (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1))))
        (wk1Expr (liftExpr (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
    have hneedsDh : hctx.OK P3 (.ret needsDh2) (fun _ _ => True) (2 ^ 29 + 2 ^ 21) :=
      hctx.of_noPtEqC (by dsimp only [needsDh2, noPtEqC, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
        ((hctx.base.ok_letE (Qu := fun _ _ => True) (.pair (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1)))) _
          ((hctx.base.ok_pairE _ _
            (ok_ev (Q := fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) hctx.base _
              fun ρ3 ⟨⟨hp1, _⟩, _⟩ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp1.2.2.1)
            (ok_trivial20 hctx.base _ rfl rfl)).conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
          (ok_wk1Expr hctx.base (P := fun x : (GhostStT.prod PK).denote => GhostSnapTightW ℓ Pt (2 * done + 2) x.1)
            (Q := fun _ _ => True) _
            (hrecv.ok_needsDHE2EE hepFit0 hep144_0 fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0.1)
            (fun _ h => h.2) (fun _ _ _ _ => trivial))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
    refine (ok_ite_any (P := P3) (Q := fun _ r => Qres r)
      (Bbody := 384 * B_wire + 8192 * ℓ + q * 2 ^ 28 + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 33 + 2 ^ 28)
      hctx _ _ _ hneedsDh ?dhThen ?dhElse).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case dhThen =>
      let P4 : Env (.nat :: signalParsedT :: t0 :: Γ) → Prop := fun ρ3 => P3 ρ3 ∧ True
      have hcoins : hctx.base.OK P4
          (.ret (CryptoGames.SM.pGet (auxCoins (.fst (.snd .v2))) (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v2)))))))
          (fun _ _ => True) (2 ^ 33 + 2 ^ 22) :=
        (ok_pGet_sm (Qm := fun _ _ => True) hctx.base (auxCoins (.fst (.snd .v2))) _
          ((ok_trivial20 hctx.base _ rfl rfl).conseq (fun _ h => h) (fun _ _ _ _ => ⟨trivial, trivial⟩) le_rfl)
          ((ok_fstE hctx.base _ (ok_ghostStateSplit_tight hctx.base hepFit0 hep144_0 (.fst (.snd (.snd .v2)))
            (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp1.2.2.1))).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
      exact (ok_hop2DHC hctx hM hdr hrecv B_wire hd hk h2qFit h2q144 hWireFit
        (.fst .v2) (.fst (.snd .v2)) .v0 _ (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1)))
        (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2)))) rfl rfl rfl rfl rfl rfl rfl rfl
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp1.2.1)
        ((ok_var hctx.base .zero).conseq (fun _ h => h)
          (fun ρ3 t ⟨⟨_, ht0⟩, _⟩ ht_eq => by rcases ρ3 with _ | ⟨_, _⟩; exact ht0 t (congrArg some ht_eq.symm)) le_rfl)
        hcoins
        (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp1.2.2.1)
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp1.2.2.2)
        (ok_trivial20 hctx.base _ rfl rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case dhElse =>
      exact (hrealRecv (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd .v2))))
        (.snd (.snd (.snd (.snd .v2)))) (.fst (.snd .v2)) rfl rfl rfl rfl
        (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp1.2.2.1)
        (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp1.2.2.2)
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨hp1, _⟩, _⟩, _⟩ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp1.2.1)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)

end HookedReceive

end Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK
