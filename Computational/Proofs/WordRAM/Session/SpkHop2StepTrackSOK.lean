/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step  -- proof-setup: allow-public-import hop2StepTrackC, hop2SendAfterPreTrackC, and hop2HaltedStTy appear in exported Hop-2 step theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK  -- proof-setup: allow-public-import KemTrInv and KemWiresInv appear in exported rfl bridge theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK  -- proof-setup: allow-public-import Hop2RecvExprCerts, Hop2AuxMidInv, Hop2OutPost, and ok_hop2RecvC appear in exported Hop-2 step theorems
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
# Mode-Generic `Hop2LiftCtx.OK` Certificate for `hop2StepTrackC` (`Session/SpkHop2StepTrackSOK`)

**Not trusted.** Mode-generic `Hop2LiftCtx.OK` certificates for `hop2DlArmC`, `hop2IjArmC`,
`hop2SendAfterPreTrackC`, and the combined 5-arm `hop2StepTrackC` handler (shared by `#28`
`hop2PrgRedK` and `#29` `hop2PrfRedK`).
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
  liftCompCoins liftCtx liftExpr liftTy wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC findHonestWireIdxE
  hop2HaltedStTy hop2SendAfterPreTrackC hop2StepTrackC hstBase hstMk hstSessionTr hstTr hstWires
  sendPostE2EC trPreE2EC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT sessionEmbed
  stepKemFailSendPairC trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad auxCoins
  auxIdx auxLazy auxMade auxMk auxSetBad dlPostE2EE dlPreE2EE hop2AuxTy hop2BadAtE2EE
  hop2ChallTy hop2CommitE hop2DlArmC hop2FullStTy hop2IjArmC hop2RecvResTy hop2UpdTy
  ijPostHop2E2EE ijPreE2EE pSetLocal stAux stChall stGs stMk stS)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2AuxCoreInv Hop2CoreInv
  Hop2GsCoreInv Hop2ModeCerts Hop2Reach Hop2TrCoreInv Hop2WiresCoreInv embedAtomicSmp
  embedAtomicSmp_wk1Comp hop2AuxCoreInv_mono hop2CoreInv_mono hop2GsCoreInv_mono
  hop2TrCoreInv_mono hop2WiresCoreInv_mono ok_draw256_embed ok_with_valFitsW valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK (noPtEqC_stepKemFailSendPairC
  noPtEqE_findHonestWireIdxE noPtEqE_kemOnDeliverPostAtomicE ok_findHonestWireIdxE
  ok_kemOnDeliverPostAtomicE ok_stepKemFailSendPairC)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqE_liftExpr)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt (ok_caseOpt_any
  ok_caseSum_any)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_consE ok_fstE
  ok_sndE ok_var ok_wk1Expr)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2LiftCtx noPtEqC)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (fpcPowLe isNoGrowFixedPureE ok_eval20
  ok_iteE_plain ok_trivial20)
open Computational.Proofs.WordRAM.Session.SpkHop2StepRecvBkSOK (ok_dlPostE2EE ok_dlPreE2EE
  ok_ijPostHop2E2EE ok_ijPreE2EE)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK (ok_chPreE2EC ok_drCrArmC
  ok_sendPostE2EC ok_trPreE2EC)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK (DrSimFullCerts Hop2GsMidSendInv)
open Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK (Hop2AuxMidInv Hop2OutPost
  Hop2RecvExprCerts hop2AuxCoreInv_succ_of_mid noPtEqE_wk1_liftExpr ok_auxSetBad_inv
  ok_bind_sub ok_bind_sub_P ok_hop2CommitE_mid ok_hop2RecvC ok_orE_sm ok_wk1Comp)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx noPtEqE
  smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK

section ArmsAndStep

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "LE" e:max => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e

private theorem ok_ev (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr AOps Γ t) (hQ : ∀ ρ, P ρ → Q ρ (e.eval ρ))
    (he : isNoGrowFixedPureE e = true := by rfl) (hB : fpcPowLe 20 e = true := by rfl) :
    ctx.OK P (.ret e) Q (2 ^ 20) :=
  (ok_eval20 ctx e he hB).conseq (fun _ h => h) (fun ρ _ hp hx => hx ▸ hQ ρ hp) le_rfl

private theorem ok_evH (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr AOps Γ t) (hQ : ∀ ρ, P ρ → Q ρ (e.eval ρ))
    (hno : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) e) = true := by rfl)
    (he : isNoGrowFixedPureE e = true := by rfl) (hB : fpcPowLe 20 e = true := by rfl) :
    hctx.OK P (.ret e) Q (2 ^ 20) :=
  hctx.of_noPtEqC hno (ok_ev hctx.base e hQ he hB)

private theorem ok_evHB (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr AOps Γ t) {B : ℕ} (hQ : ∀ ρ, P ρ → Q ρ (e.eval ρ)) (hB20 : 2 ^ 20 ≤ B)
    (hno : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) e) = true := by rfl)
    (he : isNoGrowFixedPureE e = true := by rfl) (hB : fpcPowLe 20 e = true := by rfl) :
    hctx.OK P (.ret e) Q B :=
  (ok_evH hctx e hQ hno he hB).conseq (fun _ h => h) (fun _ _ _ h => h) hB20

private theorem ok_letE_wk1_c (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a b : Ty ASig} {Γ : List (Ty ASig)} {P : Env Γ → Prop} (Pa : a.denote → Prop)
    (ea : Expr AOps Γ a) {e : Expr AOps [a] b} {Q : b.denote → Prop} {Ba Bb : ℕ}
    (h : ctx.OK (fun ρ₀ => Pa (ρ₀.get .zero)) (.ret e) (fun _ y => Q y) Bb)
    (ha : ctx.OK P (.ret ea) (fun _ x => Pa x) Ba) :
    ctx.OK P (.ret (.letE ea (wk1Expr (Γ := Γ) e))) (fun _ y => Q y) (Ba + Bb) :=
  ctx.ok_letE (Qa := fun _ x => Pa x) (Qu := fun _ y => Q y) ea (wk1Expr e) ha
    (ok_wk1Expr ctx (P := Pa) (Q := fun _ y => Q y) (Q' := fun _ y => Q y) e h
      (fun _ hp => hp.2) (fun _ _ _ hy => hy))

private theorem ok_wk1Comp_c (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a b : Ty ASig} {Γ : List (Ty ASig)} {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    {cm : Comp AOps (withAtomicSmp hctx.base.I₀) [a] b} {Q : b.denote → Prop} {B : ℕ}
    (h : hctx.OK (fun ρ₀ => P (ρ₀.get .zero)) cm (fun _ y => Q y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ')) :
    hctx.OK P' (wk1Comp (Γ := Γ) cm) (fun _ y => Q y) B :=
  ok_wk1Comp hctx (P := P) (Q := fun _ y => Q y) (Q' := fun _ y => Q y) h hP (fun _ _ _ hy => hy)

omit [BitCodec Pt] in
private theorem noPtEqC_embed_liftCompCoins {ι₀ : Type} {T₀ : OracleSpec ι₀} (I₀ : Iface ASig T₀) :
    ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
      (c : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
        (coinE2EIface (coinOnlyIface ℓ Pt)) Γ t),
      noPtEqC (embedAtomicSmp I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c)) = true
  | _, _, .ret e => noPtEqE_liftExpr e
  | _, _, .sample s a => by
      rcases s with _ | N | (_ | _) <;>
        (dsimp only [liftCompCoins,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSampComp,
          embedAtomicSmp, noPtEqC]; exact noPtEqE_liftExpr a)
  | _, _, .query g _ => g.elim
  | _, _, .bind c k => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqC_embed_liftCompCoins I₀ c, noPtEqC_embed_liftCompCoins I₀ k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr b, noPtEqC_embed_liftCompCoins I₀ c, noPtEqC_embed_liftCompCoins I₀ d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr e, noPtEqC_embed_liftCompCoins I₀ b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr l, noPtEqC_embed_liftCompCoins I₀ p, noPtEqE_liftExpr mk]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr l, noPtEqE_liftExpr z, noPtEqC_embed_liftCompCoins I₀ f]; rfl

private theorem ok_dlIj_wrap (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} {done : ℕ}
    {eSm : Expr AOps Γ (smRT GhostStT)} {eS : Expr AOps Γ BV256}
    {eGs : Expr AOps Γ (liftTy (Pt := Pt) (e2eGsTy ℓ))}
    {eAux : Expr AOps Γ (hop2AuxTy ℓ Pt)} {eCh : Expr AOps Γ (hop2ChallTy ℓ Pt)}
    {Bsm Bgs Baux B : ℕ}
    (hno : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀)
      (.pair eSm (stMk C K Dh encPt encT decT lam eS eGs eAux eCh))) = true)
    (hSm : hctx.base.OK P (.ret eSm) (fun _ sm => sm.1 = none ∧ sm.2.2 = none) Bsm)
    (hGs : hctx.base.OK P (.ret eGs) (fun _ gs => Hop2GsCoreInv ℓ Pt (done + 1) gs) Bgs)
    (hAux : hctx.base.OK P (.ret eAux) (fun _ a => Hop2AuxCoreInv (done + 1) a) Baux)
    (hS : isNoGrowFixedPureE eS = true := by rfl) (hSB : fpcPowLe 20 eS = true := by rfl)
    (hC : isNoGrowFixedPureE eCh = true := by rfl) (hCB : fpcPowLe 20 eCh = true := by rfl)
    (hB : Bsm + 2 ^ 20 + Bgs + Baux + 2 ^ 20 ≤ B) :
    hctx.OK P (.ret (.pair eSm (stMk C K Dh encPt encT decT lam eS eGs eAux eCh)))
      (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧ Hop2AuxCoreInv (done + 1) out.2.2.2.1) B :=
  hctx.of_noPtEqC hno
    ((hctx.base.ok_pairE eSm _ hSm
      (hctx.base.ok_pairE eS _ (ok_trivial20 hctx.base eS hS hSB)
        (hctx.base.ok_pairE eGs _ hGs
          (hctx.base.ok_pairE eAux eCh hAux (ok_trivial20 hctx.base eCh hC hCB))))).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨h1, h2⟩, _, hgs', haux', _⟩ => ⟨h1, h2, hgs', haux'⟩)
      (Nat.le_trans (Nat.le_of_eq (by simp only [Nat.add_assoc])) hB))

private theorem ok_badAt_let (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam} (hbase : hctx.base = ctx)
    (hrecv : Hop2RecvExprCerts hctx) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    {done B_wire : ℕ} (hepFit0 : Fits w (2 * done + 2)) (hep144_0 : 2 * done + 2 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    (argE : Expr AOps Γ (.prod BV256 (.prod GhostStT (B 32))))
    (harg : ∀ ρ, P ρ → GhostSnapWFW (2 * done + 2) (argE.eval ρ).2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (argE.eval ρ).2.2).length ≤ B_wire)
    (he : isNoGrowFixedPureE argE = true := by rfl) (hB : fpcPowLe 20 argE = true := by rfl) :
    ctx.OK P (.ret (.letE argE (wk1Expr (LE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K)
      (decT := decT) (encT := encT)))))) (fun _ _ => True)
      (32 * B_wire + 256 * ℓ + 2 ^ 30 + 2 ^ 20) := by
  subst hbase
  exact (ok_letE_wk1_c hctx.base
    (fun x : (BV256.prod (GhostStT.prod (B 32))).denote =>
      GhostSnapWFW (2 * done + 2) x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
    argE
    (hrecv.ok_hop2BadAtE2EE hepFit0 hep144_0 B_wire (lt_of_le_of_lt (by omega) hWireFit)
      (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
    (ok_ev hctx.base argE harg he hB)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem ok_hop2DlArmC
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
    {P : Env [.prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1.2.1 ∧
      Hop2AuxCoreInv done (envHd ρ).1.2.2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) :
    hctx.OK P (hop2DlArmC C K Dh encPt encT decT lam M q k)
      (fun _ out =>
        out.1.1 = none ∧
        out.1.2.2 = none ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧
        Hop2AuxCoreInv (done + 1) out.2.2.2.1)
      (440 * B_wire + 9216 * ℓ + q * (1600 * ℓ + 2 ^ 31) + 2 ^ 39 + 2 ^ 37 + 2 ^ 36) := by
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_0 : 2 * done + 2 ≤ 2 ^ 144 := by omega
  let t0 : Ty ASig := .prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))
  let Qdl : (Ty.prod (smRT GhostStT) (hop2FullStTy ℓ Pt)).denote → Prop := fun out =>
    out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧
      Hop2AuxCoreInv (done + 1) out.2.2.2.1
  have hpre : hctx.OK P
      (.ret (.letE (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
        (wk1Expr (LE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))))
      (fun _ out =>
        (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
        (∀ y, out = .inr y → GhostSnapTightW ℓ Pt (2 * done + 2) y.1 ∧ (y.2.2.1 : ℕ) ≤ 2 * done + 2))
      (q * (1600 * ℓ + 2 ^ 25) + 2 ^ 31 + 2 ^ 20) :=
    hctx.of_noPtEqC
      (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
        dsimp only [noPtEqC, noPtEqE, stGs]; rw [noPtEqE_wk1_liftExpr]; rfl)
      ((ok_letE_wk1_c hctx.base
        (fun x : ((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).denote =>
          Hop2GsCoreInv ℓ Pt done x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
        (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
        (ok_dlPreE2EE (done := done) hctx.base B_wire h2qFit (lt_of_le_of_lt (by omega) hWireFit)
          (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
        (ok_ev hctx.base _ fun ρ hp => by
          obtain ⟨hgs, _, hc⟩ := hP ρ hp; rcases ρ with _ | ⟨v0, _⟩; exact ⟨hgs, hc⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega))
  have hqDl : q * (1600 * ℓ + 2 ^ 25) + (q * 2 ^ 28 + 2 * (q * 2 ^ 29)) ≤ q * (1600 * ℓ + 2 ^ 31) := by
    have : q * 2 ^ 28 + 2 * (q * 2 ^ 29) = q * (2 ^ 28 + 2 ^ 30) := by
      rw [show 2 * (q * 2 ^ 29) = q * 2 ^ 30 by rw [Nat.mul_left_comm]; rfl, ← Nat.mul_add]
    rw [this, ← Nat.mul_add]; exact Nat.mul_le_mul_left q (by omega)
  unfold hop2DlArmC
  refine (ok_caseSum_any (P := P) (Q := fun _ out => Qdl out)
    (Bbody := 440 * B_wire + 9216 * ℓ + q * 2 ^ 28 + 2 * (q * 2 ^ 29) + 2 ^ 39 + 2 ^ 37 +
      2 ^ 35 + 2 ^ 34 + 2 ^ 33 + 2 ^ 32 + 2 ^ 30 + 2 ^ 29 + 2 ^ 26)
    hctx _ _ _ hpre ?dlInl ?dlInr).conseq (fun _ h => h) (fun _ _ _ h => h) (by linarith [hqDl])
  case dlInl =>
    exact ok_evHB hctx _ (fun ρ1 ⟨hp, hinl, _⟩ => by
      have haux0 := (hP (envTl ρ1) hp).2.1
      rcases ρ1 with _ | ⟨x0, _ | ⟨v0, _⟩⟩; obtain ⟨h1, h2, hgs'⟩ := hinl x0 rfl
      exact ⟨h1, h2, hgs', hop2AuxCoreInv_mono (Nat.le_succ done) haux0⟩) (by omega)
  case dlInr =>
    let tInr : Ty ASig := .prod GhostStT (liftTy (Pt := Pt) posTy)
    let P1 : Env (tInr :: [t0]) → Prop := fun ρ1 => P (envTl ρ1) ∧
      GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1).1 ∧ ((envHd ρ1).2.2.1 : ℕ) ≤ 2 * done + 2
    rw [hM.embedCoin_eq]
    refine ok_bind_sub_P hctx (P := P1) (fun ρ1 ⟨hp, _, hinr⟩ => ⟨hp, hinr (envHd ρ1) rfl⟩)
      (ok_draw256_embed hctx) (by omega) ?_
    let P2 : Env (BV256 :: tInr :: [t0]) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
    have hrec := ok_hop2RecvC (P := P2) hctx hM hdr hrecv B_wire hd hk h2qFit h2q144 hWireFit
      (stChall C K Dh encPt encT decT lam (.fst .v2))
      (stAux C K Dh encPt encT decT lam (.fst .v2)) (.fst .v1) (.snd (.snd .v2)) .v0
      rfl rfl rfl rfl rfl (ok_trivial20 hctx.base _ rfl rfl)
      (ok_ev hctx.base _ fun ρ2 ⟨⟨hp, _⟩, _⟩ => by
        have ha0 := (hP (envTl (envTl ρ2)) hp).2.1
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; exact ha0)
      (ok_ev hctx.base _ fun ρ2 ⟨⟨_, hg0, _⟩, _⟩ => by
        rcases ρ2 with _ | ⟨_, _ | ⟨y0, _⟩⟩; exact hg0)
      (ok_ev hctx.base _ fun ρ2 ⟨⟨hp, _⟩, _⟩ => by
        have hc0 := (hP (envTl (envTl ρ2)) hp).2.2
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; exact hc0)
      (ok_trivial20 hctx.base _ rfl rfl)
    refine ok_bind_sub hctx hrec (by omega) ?_
    let P3 : Env (hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) → Prop := fun ρ3 =>
      P2 (envTl ρ3) ∧ Hop2OutPost ℓ Pt done (envHd ρ3).1 ∧ Hop2AuxMidInv done (envHd ρ3).2
    refine (ok_caseOpt_any (P := P3) (Qe := fun _ o => Hop2OutPost ℓ Pt done o)
      (Q := fun _ out => Qdl out) (Be := 0)
      (Bbody := 32 * B_wire + 256 * ℓ + 2 * (q * 2 ^ 29) + 2 ^ 33 + 2 ^ 30 + 2 ^ 29)
      hctx (.fst .v0) _ _
      (hctx.of_noPtEqC rfl ((ok_fstE hctx.base (.var .zero) (ok_var hctx.base .zero)).conseq
        (fun _ h => h) (fun ρ3 _ hp3 ⟨_, h1, hp0⟩ => by
          rcases ρ3 with _ | ⟨r0, _⟩; dsimp [envHd, Env.get] at hp0 ⊢; subst hp0; subst h1; exact hp3.2.1)
        le_rfl)) ?postNoneBr ?postSomeBr).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega)
    case postNoneBr =>
      let P4n : Env (hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) → Prop :=
        fun ρ3 => P3 ρ3 ∧ Hop2OutPost ℓ Pt done none
      let postNone : Expr AOps (hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) _ :=
        .letE (.pair (.pair (stGs C K Dh encPt encT decT lam (.fst .v3)) (.snd .v3)) (.pair (.snd .v2) .none))
          (wk1Expr (LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      have hpN : hctx.base.OK P4n (.ret postNone)
          (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2)
          (q * 2 ^ 29 + 2 ^ 32 + 2 ^ 20) :=
        (ok_letE_wk1_c hctx.base
          (fun x : (((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).prod
              ((liftTy (Pt := Pt) posTy).prod (liftTy (Pt := Pt) (drRecvOutT ℓ)))).denote =>
            Hop2GsCoreInv ℓ Pt done x.1.1 ∧ (x.2.1.2.1 : ℕ) ≤ 2 * (done + 1) + 2 ∧
            (∀ qd, x.2.2 = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1)) _
          (ok_dlPostE2EE (done := done) hctx.base h2qFit (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
          (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨⟨hp, _, hpos⟩, _⟩, _⟩, _⟩ => by
            have hgs0 := (hP (envTl (envTl (envTl ρ3))) hp).1
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨y0, _ | ⟨v0, _⟩⟩⟩⟩
            exact ⟨hgs0, Nat.le_trans hpos (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ done)) 2),
              fun _ hs => nomatch hs⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
      exact ok_dlIj_wrap (B := 32 * B_wire + 256 * ℓ + 2 * (q * 2 ^ 29) + 2 ^ 33 + 2 ^ 30 + 2 ^ 29) hctx
        (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
          dsimp only [postNone, stMk, stS, stGs, stChall, noPtEqC, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
        ((ok_fstE hctx.base postNone hpN).conseq (fun _ h => h) (fun _ _ _ ⟨_, h1, hs1, hs2, _⟩ => h1 ▸ ⟨hs1, hs2⟩) le_rfl)
        ((ok_sndE hctx.base postNone hpN).conseq (fun _ h => h) (fun _ _ _ ⟨_, h2, _, _, hgs'⟩ => h2 ▸ hgs') le_rfl)
        (ok_ev hctx.base (.snd .v0) fun ρ3 ⟨⟨_, _, hmid⟩, _⟩ => by
          rcases ρ3 with _ | ⟨r0, _⟩; exact hop2AuxCoreInv_succ_of_mid hmid)
        (hB := by clear * -; omega)
    case postSomeBr =>
      let tQuadU : Ty ASig :=
        .prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt))
      let P4s : Env (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) → Prop :=
        fun ρ4 => P3 (envTl ρ4) ∧ Hop2OutPost ℓ Pt done (some (envHd ρ4))
      let postSome : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) _ :=
        .letE (.pair (.pair (stGs C K Dh encPt encT decT lam (.fst .v4)) (.snd .v4))
            (.pair (.snd .v3) (.some (.fst .v0))))
          (wk1Expr (LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      have hpS : hctx.base.OK P4s (.ret postSome)
          (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2)
          (q * 2 ^ 29 + 2 ^ 32 + 2 ^ 20) :=
        (ok_letE_wk1_c hctx.base
          (fun x : (((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).prod
              ((liftTy (Pt := Pt) posTy).prod (liftTy (Pt := Pt) (drRecvOutT ℓ)))).denote =>
            Hop2GsCoreInv ℓ Pt done x.1.1 ∧ (x.2.1.2.1 : ℕ) ≤ 2 * (done + 1) + 2 ∧
            (∀ qd, x.2.2 = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1)) _
          (ok_dlPostE2EE (done := done) hctx.base h2qFit (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
          (ok_ev hctx.base _ fun ρ4 ⟨⟨⟨⟨hp, _, hpos⟩, _⟩, _⟩, hout⟩ => by
            have hgs0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1
            rcases ρ4 with _ | ⟨⟨qd0, u0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨y0, _ | ⟨v0, _⟩⟩⟩⟩⟩
            obtain ⟨hg', _, _⟩ := hout qd0 u0 rfl
            refine ⟨hgs0, Nat.le_trans hpos (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ done)) 2), fun qd hs => ?_⟩
            dsimp only [Expr.eval, Expr.v0, Env.get] at hs; cases hs; exact hg')).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      let badAtB : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: tInr :: [t0]) .bool :=
        .letE (.pair (stS C K Dh encPt encT decT lam (.fst .v4)) (.pair (.fst .v3) (.snd (.snd .v4))))
          (wk1Expr (LE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      have hbad := ok_badAt_let hctx.base rfl hrecv hepFit0 hep144_0 hWireFit
        (.pair (stS C K Dh encPt encT decT lam (.fst .v4)) (.pair (.fst .v3) (.snd (.snd .v4))))
        (P := P4s) fun ρ4 ⟨⟨⟨⟨hp, hg0, _⟩, _⟩, _⟩, _⟩ => by
          have hc0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).2.2
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨y0, _ | ⟨v0, _⟩⟩⟩⟩⟩; exact ⟨hg0.1, hc0⟩
      have hcomm := ok_hop2CommitE_mid (P := P4s) hctx.base hd h2qFit
        (.snd .v1) (.fst (.snd .v4)) (.snd .v0)
        (ok_ev hctx.base _ fun ρ4 ⟨⟨_, _, hmid⟩, _⟩ => by rcases ρ4 with _ | ⟨_, _ | ⟨r0, _⟩⟩; exact hmid)
        (ok_trivial20 hctx.base _ rfl rfl)
        (ok_ev hctx.base _ fun ρ4 ⟨_, hout⟩ => by
          rcases ρ4 with _ | ⟨⟨qd0, u0⟩, _⟩; exact (hout qd0 u0 rfl).2.2)
      have haux' := ok_auxSetBad_inv hctx.base (Qaux := Hop2AuxCoreInv (done + 1))
        (fun a _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) _ _ hcomm
        (ok_orE_sm hctx.base (auxBad (.snd .v1)) badAtB (ok_trivial20 hctx.base _ rfl rfl) hbad)
      exact ok_dlIj_wrap (B := 32 * B_wire + 256 * ℓ + 2 * (q * 2 ^ 29) + 2 ^ 33 + 2 ^ 30 + 2 ^ 29) hctx
        (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
          dsimp only [postSome, badAtB, auxSetBad, hop2CommitE, auxMk, auxLazy, auxMade, auxIdx,
            auxCoins, auxBad, pSetLocal, CryptoGames.SM.orE, stMk, stS, stGs, stChall, noPtEqC, noPtEqE]
          rw [noPtEqE_wk1_liftExpr, noPtEqE_wk1_liftExpr]; rfl)
        ((ok_fstE hctx.base postSome hpS).conseq (fun _ h => h) (fun _ _ _ ⟨_, h1, hs1, hs2, _⟩ => h1 ▸ ⟨hs1, hs2⟩) le_rfl)
        ((ok_sndE hctx.base postSome hpS).conseq (fun _ h => h) (fun _ _ _ ⟨_, h2, _, _, hgs'⟩ => h2 ▸ hgs') le_rfl)
        haux' (hB := by clear * -; omega)

theorem ok_hop2IjArmC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    (B_wire : ℕ) {q qep done k : ℕ} (hd : done < q) (hk : k < 16)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))
    (hqep1Fit : Fits w (qep + 1))
    {P : Env [.prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2GsCoreInv ℓ Pt done (envHd ρ).1.2.1 ∧
      Hop2AuxCoreInv done (envHd ρ).1.2.2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) :
    hctx.OK P (hop2IjArmC C K Dh encPt encT decT lam M q qep k)
      (fun _ out =>
        out.1.1 = none ∧
        out.1.2.2 = none ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧
        Hop2AuxCoreInv (done + 1) out.2.2.2.1)
      (537 * B_wire + 9216 * ℓ + q * (1600 * ℓ + 2 ^ 31) + 2 ^ 39 + 2 ^ 38) := by
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hep144_0 : 2 * done + 2 ≤ 2 ^ 144 := by omega
  let t0 : Ty ASig := .prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))
  let Qij : (Ty.prod (smRT GhostStT) (hop2FullStTy ℓ Pt)).denote → Prop := fun out =>
    out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.2.1 ∧
      Hop2AuxCoreInv (done + 1) out.2.2.2.1
  have hpre : hctx.OK P
      (.ret (.letE (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
        (wk1Expr (LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))))))
      (fun _ out =>
        (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
        (∀ g, out = .inr g → GhostSnapTightW ℓ Pt (2 * done + 2) g))
      (97 * B_wire + q * (1600 * ℓ + 2 ^ 25) + 2 ^ 32 + 2 ^ 20) :=
    hctx.of_noPtEqC
      (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
        dsimp only [noPtEqC, noPtEqE, stGs]; rw [noPtEqE_wk1_liftExpr]; rfl)
      ((ok_letE_wk1_c hctx.base
        (fun x : ((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).denote =>
          Hop2GsCoreInv ℓ Pt done x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
        (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
        (ok_ijPreE2EE hctx.base B_wire hd h2qFit (lt_of_le_of_lt (by omega) hWireFit)
          (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
        (ok_ev hctx.base _ fun ρ hp => by
          obtain ⟨hgs, _, hc⟩ := hP ρ hp; rcases ρ with _ | ⟨v0, _⟩; exact ⟨hgs, hc⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega))
  have hqIj : q * (1600 * ℓ + 2 ^ 25) + q * (2 ^ 31 - 2 ^ 26) ≤ q * (1600 * ℓ + 2 ^ 31) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q (by omega)
  unfold hop2IjArmC
  refine (ok_caseSum_any (P := P) (Q := fun _ out => Qij out)
    (Bbody := 440 * B_wire + 9216 * ℓ + q * (2 ^ 31 - 2 ^ 26) + 2 ^ 39 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35)
    hctx _ _ _ hpre ?ijInl ?ijInr).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * - hqIj; omega)
  case ijInl =>
    exact ok_evHB hctx _ (fun ρ1 ⟨hp, hinl, _⟩ => by
      have haux0 := (hP (envTl ρ1) hp).2.1
      rcases ρ1 with _ | ⟨x0, _ | ⟨v0, _⟩⟩; obtain ⟨h1, h2, hgs'⟩ := hinl x0 rfl
      exact ⟨h1, h2, hgs', hop2AuxCoreInv_mono (Nat.le_succ done) haux0⟩) (by omega)
  case ijInr =>
    let P1 : Env (GhostStT :: [t0]) → Prop :=
      fun ρ1 => P (envTl ρ1) ∧ GhostSnapTightW ℓ Pt (2 * done + 2) (envHd ρ1)
    rw [hM.embedCoin_eq]
    refine ok_bind_sub_P hctx (P := P1) (fun ρ1 ⟨hp, _, hinr⟩ => ⟨hp, hinr (envHd ρ1) rfl⟩)
      (ok_draw256_embed hctx) (by omega) ?_
    let P2 : Env (BV256 :: GhostStT :: [t0]) → Prop := fun ρ2 => P1 (envTl ρ2) ∧ True
    have hrec := ok_hop2RecvC (P := P2) hctx hM hdr hrecv B_wire hd hk h2qFit h2q144 hWireFit
      (stChall C K Dh encPt encT decT lam (.fst .v2))
      (stAux C K Dh encPt encT decT lam (.fst .v2)) .v1 (.snd (.snd .v2)) .v0
      rfl rfl rfl rfl rfl (ok_trivial20 hctx.base _ rfl rfl)
      (ok_ev hctx.base _ fun ρ2 ⟨⟨hp, _⟩, _⟩ => by
        have ha0 := (hP (envTl (envTl ρ2)) hp).2.1
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; exact ha0)
      (ok_ev hctx.base _ fun ρ2 ⟨⟨_, hg0⟩, _⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨g0, _⟩⟩; exact hg0)
      (ok_ev hctx.base _ fun ρ2 ⟨⟨hp, _⟩, _⟩ => by
        have hc0 := (hP (envTl (envTl ρ2)) hp).2.2
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩; exact hc0)
      (ok_trivial20 hctx.base _ rfl rfl)
    refine ok_bind_sub hctx hrec (by omega) ?_
    let P3 : Env (hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop := fun ρ3 =>
      P2 (envTl ρ3) ∧ Hop2OutPost ℓ Pt done (envHd ρ3).1 ∧ Hop2AuxMidInv done (envHd ρ3).2
    refine (ok_caseOpt_any (P := P3) (Qe := fun _ o => Hop2OutPost ℓ Pt done o)
      (Q := fun _ out => Qij out) (Be := 0)
      (Bbody := 32 * B_wire + 256 * ℓ + 3 * (q * 2 ^ 29) + 2 ^ 34 + 2 ^ 33 + 2 ^ 31)
      hctx (.fst .v0) _ _
      (hctx.of_noPtEqC rfl ((ok_fstE hctx.base (.var .zero) (ok_var hctx.base .zero)).conseq
        (fun _ h => h) (fun ρ3 _ hp3 ⟨_, h1, hp0⟩ => by
          rcases ρ3 with _ | ⟨r0, _⟩; dsimp [envHd, Env.get] at hp0 ⊢; subst hp0; subst h1; exact hp3.2.1)
        le_rfl)) ?ijNoneBr ?ijSomeBr).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case ijNoneBr =>
      let P4n : Env (hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop :=
        fun ρ3 => P3 ρ3 ∧ Hop2OutPost ℓ Pt done none
      let postNone : Expr AOps (hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) _ :=
        .letE (.pair (.pair (stGs C K Dh encPt encT decT lam (.fst .v3)) (.snd .v3)) .none)
          (wk1Expr (LE (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)))
      have hpN : hctx.base.OK P4n (.ret postNone)
          (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.1)
          (q * 2 ^ 29 + 2 ^ 33 + 2 ^ 20) :=
        (ok_letE_wk1_c hctx.base
          (fun x : (((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).prod
              (liftTy (Pt := Pt) (drRecvOutT ℓ))).denote =>
            Hop2GsCoreInv ℓ Pt done x.1.1 ∧
            (∀ qd, x.2 = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1 ∧
              (qd.2.1 : ℕ) ≤ 2 * (done + 1) + 2)) _
          (ok_ijPostHop2E2EE hctx.base hd h2qFit hqep1Fit (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
          (ok_ev hctx.base _ fun ρ3 ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩ => by
            have hgs0 := (hP (envTl (envTl (envTl ρ3))) hp).1
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
            exact ⟨hgs0, fun _ hs => nomatch hs⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
      exact ok_dlIj_wrap (B := 32 * B_wire + 256 * ℓ + 3 * (q * 2 ^ 29) + 2 ^ 34 + 2 ^ 33 + 2 ^ 31) hctx
        (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
          dsimp only [postNone, stMk, stS, stGs, stChall, noPtEqC, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
        ((ok_fstE hctx.base postNone hpN).conseq (fun _ h => h) (fun _ _ _ ⟨_, h1, hs1, hs2, _⟩ => h1 ▸ ⟨hs1, hs2⟩) le_rfl)
        ((ok_fstE hctx.base _ (ok_sndE hctx.base postNone hpN)).conseq (fun _ h => h)
          (fun _ _ _ ⟨_, h2, _, h3, _, _, hgs'⟩ => by rw [h2, h3]; exact hgs') le_rfl)
        (ok_ev hctx.base (.snd .v0) fun ρ3 ⟨⟨_, _, hmid⟩, _⟩ => by
          rcases ρ3 with _ | ⟨r0, _⟩; exact hop2AuxCoreInv_succ_of_mid hmid)
        (hB := by clear * -; omega)
    case ijSomeBr =>
      let tQuadU : Ty ASig :=
        .prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt))
      let P4s : Env (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) → Prop :=
        fun ρ4 => P3 (envTl ρ4) ∧ Hop2OutPost ℓ Pt done (some (envHd ρ4))
      let postSome : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) _ :=
        .letE (.pair (.pair (stGs C K Dh encPt encT decT lam (.fst .v4)) (.snd .v4)) (.some (.fst .v0)))
          (wk1Expr (LE (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)))
      have hpS : hctx.base.OK P4s (.ret postSome)
          (fun _ out => out.1.1 = none ∧ out.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2.1)
          (q * 2 ^ 29 + 2 ^ 33 + 2 ^ 20) :=
        (ok_letE_wk1_c hctx.base
          (fun x : (((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).prod
              (liftTy (Pt := Pt) (drRecvOutT ℓ))).denote =>
            Hop2GsCoreInv ℓ Pt done x.1.1 ∧
            (∀ qd, x.2 = some qd → GhostSnapTightW ℓ Pt (2 * (done + 1) + 2) qd.1 ∧
              (qd.2.1 : ℕ) ≤ 2 * (done + 1) + 2)) _
          (ok_ijPostHop2E2EE hctx.base hd h2qFit hqep1Fit (fun ρ0 h0' => by cases ρ0 with | cons x _ => exact h0'))
          (ok_ev hctx.base _ fun ρ4 ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, hout⟩ => by
            have hgs0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1
            rcases ρ4 with _ | ⟨⟨qd0, u0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
            obtain ⟨hg', ht', _⟩ := hout qd0 u0 rfl
            refine ⟨hgs0, fun qd hs => ?_⟩
            dsimp only [Expr.eval, Expr.v0, Env.get] at hs; cases hs; exact ⟨hg', ht'⟩)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      let badAtB : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) .bool :=
        .letE (.pair (stS C K Dh encPt encT decT lam (.fst .v4)) (.pair .v3 (.snd (.snd .v4))))
          (wk1Expr (LE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
      have hbad := ok_badAt_let hctx.base rfl hrecv hepFit0 hep144_0 hWireFit
        (.pair (stS C K Dh encPt encT decT lam (.fst .v4)) (.pair .v3 (.snd (.snd .v4))))
        (P := P4s) fun ρ4 ⟨⟨⟨⟨hp, hg0⟩, _⟩, _⟩, _⟩ => by
          have hc0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).2.2
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨g0, _ | ⟨v0, _⟩⟩⟩⟩⟩; exact ⟨hg0.1, hc0⟩
      let aux1 : Expr AOps (tQuadU :: hop2RecvResTy ℓ Pt :: BV256 :: GhostStT :: [t0]) (hop2AuxTy ℓ Pt) :=
        auxSetBad (.snd .v1) (CryptoGames.SM.orE (auxBad (.snd .v1)) badAtB)
      have haux1 : hctx.base.OK P4s (.ret aux1) (fun _ a => Hop2AuxMidInv done a)
          (32 * B_wire + 256 * ℓ + 2 ^ 30 + 2 ^ 23) :=
        (ok_auxSetBad_inv hctx.base (Qaux := Hop2AuxMidInv done)
          (fun a _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) (.snd .v1) _
          (ok_ev hctx.base _ fun ρ4 ⟨⟨_, _, hmid⟩, _⟩ => by rcases ρ4 with _ | ⟨_, _ | ⟨r0, _⟩⟩; exact hmid)
          (ok_orE_sm hctx.base (auxBad (.snd .v1)) badAtB (ok_trivial20 hctx.base _ rfl rfl) hbad)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hcommBr : hctx.base.OK P4s (.ret (hop2CommitE aux1 (.fst (.snd .v4)) (.snd .v0)))
          (fun _ a => Hop2AuxCoreInv (done + 1) a) (32 * B_wire + 256 * ℓ + 2 ^ 30 + 2 ^ 27) :=
        (ok_hop2CommitE_mid hctx.base hd h2qFit aux1 (.fst (.snd .v4)) (.snd .v0) haux1
          (ok_trivial20 hctx.base _ rfl rfl)
          (ok_ev hctx.base _ fun ρ4 ⟨_, hout⟩ => by
            rcases ρ4 with _ | ⟨⟨qd0, u0⟩, _⟩; exact (hout qd0 u0 rfl).2.2)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have haux' : hctx.base.OK P4s
          (.ret (.ite (.snd (.snd postSome)) (hop2CommitE aux1 (.fst (.snd .v4)) (.snd .v0)) aux1))
          (fun _ a => Hop2AuxCoreInv (done + 1) a)
          (32 * B_wire + 256 * ℓ + q * 2 ^ 29 + 2 ^ 33 + 2 ^ 30 + 2 ^ 28) :=
        (ok_iteE_plain (Bc := q * 2 ^ 29 + 2 ^ 33 + 2 ^ 20)
          (Bbody := 32 * B_wire + 256 * ℓ + 2 ^ 30 + 2 ^ 27)
          hctx.base (.snd (.snd postSome)) _ _
          ((ok_sndE hctx.base _ (ok_sndE hctx.base postSome hpS)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          hcommBr (haux1.conseq (fun _ h => h) (fun _ _ _ hmid => hop2AuxCoreInv_succ_of_mid hmid) (by omega))).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by linarith)
      exact ok_dlIj_wrap (B := 32 * B_wire + 256 * ℓ + 3 * (q * 2 ^ 29) + 2 ^ 34 + 2 ^ 33 + 2 ^ 31) hctx
        (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
          dsimp only [postSome, aux1, badAtB, auxSetBad, hop2CommitE, auxMk, auxLazy, auxMade,
            auxIdx, auxCoins, auxBad, pSetLocal, CryptoGames.SM.orE, stMk, stS, stGs, stChall,
            noPtEqC, noPtEqE]
          rw [noPtEqE_wk1_liftExpr, noPtEqE_wk1_liftExpr]; rfl)
        ((ok_fstE hctx.base postSome hpS).conseq (fun _ h => h) (fun _ _ _ ⟨_, h1, hs1, hs2, _⟩ => h1 ▸ ⟨hs1, hs2⟩) le_rfl)
        ((ok_fstE hctx.base _ (ok_sndE hctx.base postSome hpS)).conseq (fun _ h => h)
          (fun _ _ _ ⟨_, h2, _, h3, _, _, hgs'⟩ => by rw [h2, h3]; exact hgs') le_rfl)
        haux' (hB := by clear * -; omega)

theorem ok_hop2SendAfterPreTrackC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    {q done : ℕ} (isChall : Bool) (hd : done < q)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    {P : Env [.prod (hop2HaltedStTy ℓ Pt)
      (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2CoreInv ℓ Pt done (envHd ρ).1 ∧
      (∀ v, (envHd ρ).2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1)) :
    hctx.OK P (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall)
      (fun _ out =>
        (∀ wire, out.1.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18) ∧
        out.1.2.2 = none ∧
        Hop2CoreInv ℓ Pt (done + 1) out.2)
      (16384 * ℓ + q * 2 ^ 29 + 2 ^ 39 + 2 ^ 37) := by
  let tIn : Ty ASig :=
    .prod (hop2HaltedStTy ℓ Pt)
      (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))
  let tPre : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)
  let Qsend : (Ty.prod (smRT GhostStT) (hop2HaltedStTy ℓ Pt)).denote → Prop := fun out =>
    (∀ wire, out.1.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18) ∧
      out.1.2.2 = none ∧ Hop2CoreInv ℓ Pt (done + 1) out.2
  unfold hop2SendAfterPreTrackC
  refine (ok_caseOpt_any (P := P) (Qe := fun _ o => ∀ v, o = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    (Q := fun _ out => Qsend out) (Be := 2 ^ 20)
    (Bbody := 16384 * ℓ + q * 2 ^ 29 + 2 ^ 39 + 2 ^ 36 + 2 ^ 35)
    hctx (.snd (.snd .v0)) _ _
    (ok_evH hctx _ fun ρ hp => by have h2 := (hP ρ hp).2; rcases ρ with _ | ⟨v0, _⟩; exact h2)
    ?preNone ?preSome).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case preNone =>
    exact ok_evHB hctx _ (fun ρ ⟨hp, _⟩ => by
      have hcore := (hP ρ hp).1; rcases ρ with _ | ⟨v0, _⟩
      exact ⟨(fun _ hw => nomatch hw), rfl, hop2CoreInv_mono (Nat.le_succ done) hcore⟩) (by omega)
  case preSome =>
    let P1 : Env (tPre :: [tIn]) → Prop :=
      fun ρ1 => P (envTl ρ1) ∧ (∀ v, some (envHd ρ1) = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    rw [hM.embedCoin_eq]
    have hkem : hctx.OK P1
        (stepKemFailSendPairC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
          (I := withAtomicSmp hctx.base.I₀) q
          (hstTr C K Dh encPt encT decT lam (.fst .v1)) (.fst (.snd .v1)) (.snd (.snd .v0)))
        (fun _ out => Hop2TrCoreInv ℓ Pt (done + 1) out.1 ∧ Hop2TrCoreInv ℓ Pt (done + 1) out.2)
        (3 * 2 ^ 20 + q * 2 ^ 28 + 2 ^ 38) :=
      hctx.of_noPtEqC (noPtEqC_stepKemFailSendPairC q _ _ _ rfl rfl rfl)
        ((ok_stepKemFailSendPairC hctx.base hd h2qFit _ _ _
          (ok_ev hctx.base _ fun ρ1 ⟨hp, _⟩ => by
            have hcore := (hP (envTl ρ1) hp).1; rcases ρ1 with _ | ⟨_, _ | ⟨v0, _⟩⟩; exact hcore.2.2.1)
          (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega))
    refine ok_bind_sub hctx hkem (by omega) ?_
    let tTrPair : Ty ASig := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)
    let P2 : Env (tTrPair :: tPre :: [tIn]) → Prop := fun ρ2 =>
      P1 (envTl ρ2) ∧ Hop2TrCoreInv ℓ Pt (done + 1) (envHd ρ2).1 ∧
        Hop2TrCoreInv ℓ Pt (done + 1) (envHd ρ2).2
    refine (ok_caseOpt_any (P := P2) (Qe := fun _ _ => True) (Q := fun _ out => Qsend out)
      (Be := 2 ^ 20) (Bbody := 16384 * ℓ + q * 2 ^ 28 + 2 ^ 38 + 2 ^ 36 + 2 ^ 32)
      hctx (trE_cand (.fst .v0)) _ _ (hctx.of_noPtEqC rfl (ok_trivial20 hctx.base _ rfl rfl))
      ?candNone ?candSome).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    case candSome =>
      exact ok_evHB hctx _ (fun ρ3 ⟨⟨⟨hp, _⟩, _, htr2⟩, _⟩ => by
        have hcore := (hP (envTl (envTl (envTl ρ3))) hp).1
        rcases ρ3 with _ | ⟨_, _ | ⟨trp, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
        exact ⟨(fun _ hw => nomatch hw), rfl, hop2GsCoreInv_mono (Nat.le_succ done) hcore.1,
          hop2AuxCoreInv_mono (Nat.le_succ done) hcore.2.1, htr2,
          hop2WiresCoreInv_mono (Nat.le_succ done) hcore.2.2.2⟩) (by omega)
    case candNone =>
      let P3 : Env (tTrPair :: tPre :: [tIn]) → Prop := fun ρ2 => P2 ρ2 ∧ True
      let tSendIn : Ty ASig :=
        .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT BV512))
      refine ok_bind_sub hctx (ok_evH hctx (.pair (.fst .v1) (.pair (.fst (.snd .v2)) (.snd .v1)))
        (P := P3) (Q := fun _ (x : tSendIn.denote) => Hop2GsMidSendInv ℓ Pt done x.1) fun ρ2 ⟨⟨⟨_, hmid⟩, _⟩, _⟩ => by
          rcases ρ2 with _ | ⟨_, _ | ⟨pre0, _ | ⟨v0, _⟩⟩⟩; exact hmid pre0 rfl) (by omega) ?_
      rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
      let P4 : Env (tSendIn :: tTrPair :: tPre :: [tIn]) → Prop :=
        fun ρ3 => P3 (envTl ρ3) ∧ Hop2GsMidSendInv ℓ Pt done (envHd ρ3).1
      have hpost0 : hctx.OK (fun ρ0 : Env [tSendIn] => Hop2GsMidSendInv ℓ Pt done (ρ0.get .zero).1)
          (embedAtomicSmp hctx.base.I₀ (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
            (sendPostE2EC C K encT decT q isChall)))
          (fun _ out => (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
            out.1.length ≤ 3 * ℓ + 2 ^ 18 ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2)
          (16384 * ℓ + q * 2 ^ 28 + 2 ^ 38 + 2 ^ 36 + 2 ^ 31) :=
        hctx.of_noPtEqC (noPtEqC_embed_liftCompCoins hctx.base.I₀ _)
          (ok_sendPostE2EC hctx.base hdr isChall hd h2qFit h2q144
            (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
      refine ok_bind_sub hctx (ok_wk1Comp_c (P := fun x : tSendIn.denote => Hop2GsMidSendInv ℓ Pt done x.1)
        (P' := P4) hctx hpost0 (fun _ h => h.2)) (by omega) ?_
      let tSendOut : Ty ASig := .prod (B 32) (liftTy (Pt := Pt) (e2eGsTy ℓ))
      let P5 : Env (tSendOut :: tSendIn :: tTrPair :: tPre :: [tIn]) → Prop := fun ρ4 =>
        P4 (envTl ρ4) ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ4).1).length ≤ 18 * ℓ + 2 ^ 20 ∧
          (envHd ρ4).1.length ≤ 3 * ℓ + 2 ^ 18 ∧ Hop2GsCoreInv ℓ Pt (done + 1) (envHd ρ4).2
      have hwires' : hctx.base.OK P5
          (.ret (.cons (.pair (.fst .v0) (.fst (.snd .v4)))
            (hstWires C K Dh encPt encT decT lam (.fst .v4))))
          (fun _ ws => Hop2WiresCoreInv ℓ Pt (done + 1) ws) (2 * 2 ^ 20) :=
        (ok_consE hctx.base _ _
          (ok_ev hctx.base (.pair (.fst .v0) (.fst (.snd .v4)))
            (Q := fun _ (wp : (B 32).denote × Bool) => (aEnc ℓ Pt (.bytes 32) wp.1).length ≤ 18 * ℓ + 2 ^ 20)
            fun ρ4 hp5 => by rcases ρ4 with _ | ⟨so, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩; exact hp5.2.1)
          (ok_ev hctx.base (hstWires C K Dh encPt encT decT lam (.fst .v4))
            (Q := fun _ ws => Hop2WiresCoreInv ℓ Pt done ws)
            fun ρ4 ⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩ => by
              have hw0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2.2.2
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩; exact hw0)
          (fun _ ws _ hws => lt_of_le_of_lt (by have := hws.1; omega) h2qFit)).conseq
          (fun _ h => h)
          (fun _ _ _ ⟨_, _, hcons, hwp, hws⟩ => hcons ▸ ⟨Nat.succ_le_succ hws.1, fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hmem; exact hwp; exact hws.2 u hmem⟩) (by decide)
      exact hctx.of_noPtEqC rfl
        ((hctx.base.ok_pairE (.pair (.some (.fst .v0)) (.pair .none .none)) _
          (ok_eval20 hctx.base _ rfl rfl)
          (hctx.base.ok_pairE _ _ (ok_eval20 hctx.base _ rfl rfl)
            (hctx.base.ok_pairE (.fst .v2) _ (ok_eval20 hctx.base _ rfl rfl) hwires'))).conseq
          (fun _ h => h)
          (fun ρ4 _ ⟨⟨⟨⟨⟨hp, _⟩, htr1, _⟩, _⟩, _⟩, _, hctLen, hgs'⟩ ⟨hsm, hbase, htr, hwires⟩ => by
            have haux0 := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2.1
            rcases ρ4 with _ | ⟨so, _ | ⟨_, _ | ⟨trp, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩⟩
            refine ⟨fun wire hw => ?_, hsm ▸ rfl, hbase ▸ hgs',
              hbase ▸ hop2AuxCoreInv_mono (Nat.le_succ done) haux0, htr ▸ htr1, hwires⟩
            rw [hsm] at hw; dsimp only [Expr.eval, Expr.v0, Env.get] at hw; cases hw; exact hctLen)
          (by omega))

private theorem ok_sendArm (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M) (hdr : DrSimFullCerts hctx.base)
    {q done n : ℕ} (isChall : Bool) (hd : done < q)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    {Γ : List (Ty ASig)} {b0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P : Env (.prod .bool (liftTy (Pt := Pt) b0) :: Γ) → Prop}
    (vSt : Var (.prod .bool (liftTy (Pt := Pt) b0) :: Γ) (hop2HaltedStTy ℓ Pt))
    (preC : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      (coinE2EIface (coinOnlyIface ℓ Pt)) [.prod (e2eGsTy ℓ) (.prod .bool b0)]
      (.opt (.prod (e2eGsTy ℓ) (.prod CryptoVerification.E2E.Costed.PlainT
        CryptoVerification.E2E.Costed.BV512))))
    (hpre : hctx.base.OK
      (fun ρ0 : Env [liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool b0))] => Hop2GsCoreInv ℓ Pt done (ρ0.get .zero).1)
      (embedAtomicSmp hctx.base.I₀ (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl preC))
      (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 34))
    (hP : ∀ ρ, P ρ → Hop2CoreInv ℓ Pt done (ρ.get vSt)) :
    hctx.OK P
      (.bind (.ret (.pair (stGs C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam (.var vSt))) .v0))
        (.bind (M.embedCoin (wk1Comp (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl preC)))
          (.bind (.ret (.pair (.var (.succ (.succ vSt))) (.pair (.fst .v2) .v0)))
            (wk1Comp (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall)))))
      (fun _ v => (∀ wire, v.1.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18) ∧
        (∀ g, v.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
        Hop2CoreInv ℓ Pt (done + 1) v.2)
      (spkSessXS ℓ q n) := by
  let tIn : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (liftTy (Pt := Pt) b0))
  have h1 := ok_evH hctx (.pair (stGs C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam (.var vSt))) .v0)
    (P := P) (Q := fun _ (x : tIn.denote) => Hop2GsCoreInv ℓ Pt done x.1) (fun ρ hp => (hP ρ hp).1)
    (hno := by dsimp only [hstBase, stGs, noPtEqC, noPtEqE]; rfl)
  refine ok_bind_sub hctx h1 (by dsimp only [spkSessXS]; omega) ?_
  rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
  have hpre' := ok_wk1Comp_c (P := fun x : tIn.denote => Hop2GsCoreInv ℓ Pt done x.1)
    (P' := fun ρ' : Env (tIn :: .prod .bool (liftTy (Pt := Pt) b0) :: Γ) => P (envTl ρ') ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ').1)
    hctx (hctx.of_noPtEqC (noPtEqC_embed_liftCompCoins hctx.base.I₀ _) hpre) (fun _ h => h.2)
  refine ok_bind_sub hctx hpre' (by dsimp only [spkSessXS]; omega) ?_
  have hpack := ok_evH hctx (.pair (.var (.succ (.succ vSt))) (.pair (.fst .v2) .v0))
    (P := fun (ρ : Env (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)) :: tIn :: .prod .bool (liftTy (Pt := Pt) b0) :: Γ)) =>
      (P (envTl (envTl ρ)) ∧ Hop2GsCoreInv ℓ Pt done (envHd (envTl ρ)).1) ∧
      (∀ v, envHd ρ = some v → Hop2GsMidSendInv ℓ Pt done v.1))
    (Q := fun _ (x : (hop2HaltedStTy ℓ Pt).denote × (Bool × (Option ((liftTy (Pt := Pt) (e2eGsTy ℓ)).denote × (PlainT.denote × BV512.denote))))) => Hop2CoreInv ℓ Pt done x.1 ∧
      (∀ v, x.2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1))
    (fun ρ ⟨⟨hp, _⟩, hmid⟩ => by rcases ρ with _ | ⟨opt0, _ | ⟨_, ρ0⟩⟩; exact ⟨hP ρ0 hp, hmid⟩)
    (hno := by dsimp only [Expr.v2, Expr.v0, noPtEqC, noPtEqE]; rfl)
  refine ok_bind_sub hctx hpack (by dsimp only [spkSessXS]; omega) ?_
  exact (ok_wk1Comp_c
    (P := fun x : (Ty.prod (hop2HaltedStTy ℓ Pt)
        (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))).denote =>
      Hop2CoreInv ℓ Pt done x.1 ∧ (∀ v, x.2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1))
    hctx (ok_hop2SendAfterPreTrackC hctx hM hdr isChall hd h2qFit h2q144
      (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0)) (fun _ h => h.2)).conseq
    (fun _ h => h) (fun _ _ _ ⟨hs, hc0, hcore'⟩ => ⟨hs, (fun _ hg => by rw [hc0] at hg; exact nomatch hg), hcore'⟩)
    (by dsimp only [spkSessXS]; omega)

/-- Mode-generic `Hop2LiftCtx.OK` certificate for the full 5-arm `hop2StepTrackC` handler within
`spkSessXS ℓ q n` (`640 * n + 2 ^ 17 * ℓ + 2 ^ 39 * (q + 1)`), advancing `Hop2Reach q (rem + 1)` to
`Hop2Reach q rem` and bounding `(smRBits t v.1).length ≤ spkSessRespCap ℓ`. -/
theorem ok_hop2StepTrackC
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M)
    (hdr : DrSimFullCerts hctx.base)
    (hrecv : Hop2RecvExprCerts hctx)
    {q qep k rem n : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hk : k < 16) (hrem : rem < q)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * n + 512 * ℓ + 2 ^ 24))
    (hqepFit : Fits w (qep + 2)) (hnFit : Fits w n)
    (t : (SessG ℓ).Domain) (ht : (BitCodec.encode t).length ≤ n)
    {P : Env [hop2HaltedStTy ℓ Pt, smQT] → Prop}
    (hP : ∀ ρ, P ρ →
      Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧
      ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t) :
    hctx.OK P
      (hop2StepTrackC C K Dh encPt encT decT lam M q qep k)
      (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Hop2Reach ℓ w Pt q rem v.2)
      (spkSessXS ℓ q n) := by
  let done := q - (rem + 1)
  have hd : done < q := by dsimp only [done]; omega
  have hdone_succ : done + 1 = q - rem := by dsimp only [done]; omega
  have hqep1Fit : Fits w (qep + 1) := lt_of_le_of_lt (by omega) hqepFit
  have hqenc := valFitsW_smQT Pt hctx.base.hw64 hℓ hnFit t ht
  let Qcore : (Ty.prod (smRT GhostStT) (hop2HaltedStTy ℓ Pt)).denote → Prop := fun v =>
    (∀ wire, v.1.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18) ∧
    (∀ g, v.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
    Hop2CoreInv ℓ Pt (done + 1) v.2
  suffices hmain : hctx.OK P (hop2StepTrackC C K Dh encPt encT decT lam M q qep k)
      (fun _ v => Qcore v) (spkSessXS ℓ q n) by
    exact (ok_with_valFitsW hctx hmain).conseq (fun _ h => h)
      (fun _ v _ ⟨⟨hsmFit, hstFit⟩, hsend, hcorr, hcore'⟩ => by
        rw [hdone_succ] at hcore'
        exact ⟨smRBits_length_le_spkSessRespCap hctx.base.hw192 t v.1 hsmFit hsend hcorr,
          hstFit, hcore'⟩) le_rfl
  unfold hop2StepTrackC
  have hcaseV0 : ∀ {a b : Ty ASig} {Γ : List (Ty ASig)} {P0 : Env (.sum a b :: Γ) → Prop}
      {Qe : (Ty.sum a b).denote → Prop} {cl cr},
      (∀ ρ, P0 ρ → Qe (envHd ρ)) →
      hctx.OK (fun ρ => P0 (envTl ρ) ∧ Qe (.inl (envHd ρ))) cl (fun _ v => Qcore v) (spkSessXS ℓ q n) →
      hctx.OK (fun ρ => P0 (envTl ρ) ∧ Qe (.inr (envHd ρ))) cr (fun _ v => Qcore v) (spkSessXS ℓ q n) →
      hctx.OK P0 (.caseSum .v0 cl cr) (fun _ v => Qcore v) (spkSessXS ℓ q n) :=
    fun {a b Γ P0 Qe cl cr} hQ hl hr => (ok_caseSum_any (Qe := fun _ qv => Qe qv) (Be := 0) (Bbody := spkSessXS ℓ q n)
      hctx .v0 _ _ (hctx.of_noPtEqC rfl ((ok_var hctx.base .zero).conseq (fun _ h => h)
        (fun ρ _ hp hqv => by rcases ρ with _ | ⟨x, _⟩; exact hqv ▸ hQ (.cons x _) hp) le_rfl))
      hl hr).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine (ok_caseSum_any (P := P) (Qe := fun _ qv => qv = (e2eSessionCodec ℓ Pt).qenc t)
    (Q := fun _ v => Qcore v) (Be := 0) (Bbody := spkSessXS ℓ q n) hctx .v1 _ _
    (hctx.of_noPtEqC rfl ((ok_var hctx.base (.succ .zero)).conseq (fun _ h => h)
      (fun ρ _ hp hqv => hqv.trans (hP ρ hp).2) le_rfl)) ?armTr ?rest1).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  case armTr =>
    exact ok_sendArm hctx hM hdr false hd h2qFit h2q144 (.succ .zero) (trPreE2EC C K encT decT qep)
      (ok_trPreE2EC hctx.base hd h2qFit hqepFit (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
      (fun ρ ⟨hp, _⟩ => by rcases ρ with _ | ⟨_, _ | ⟨st0, _⟩⟩; exact (hP _ hp).1.2)
  case rest1 =>
    refine hcaseV0 (Qe := fun qv => (.inr qv : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t)
      (fun _ h => h.2) ?armCh ?rest2
    case armCh =>
      exact ok_sendArm hctx hM hdr true hd h2qFit h2q144 (.succ (.succ .zero)) (chPreE2EC C K encT decT qep)
        (ok_chPreE2EC hctx.base hd h2qFit hqepFit (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
        (fun ρ ⟨⟨hp, _⟩, _⟩ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩; exact (hP _ hp).1.2)
    case rest2 =>
      refine hcaseV0 (Qe := fun qv => (.inr (.inr qv) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t)
        (fun _ h => h.2) ?armDl ?rest3
      case armDl =>
        have h3200 : q * (1600 * ℓ + 2 ^ 26) + q * (1600 * ℓ + 2 ^ 31) + q * 2 ^ 28 ≤ q * 2 ^ 33 := by
          rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left q (by clear * - hℓ; omega)
        exact (hctx.ok_bind
          (hctx.of_noPtEqC
            (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀)
                (findHonestWireIdxE C K Dh encPt encT decT lam q
                  (hstWires C K Dh encPt encT decT lam .v3) (.fst .v0) (.snd .v0))) = true by
              dsimp only [noPtEqC]
              exact noPtEqE_findHonestWireIdxE q _ _ _ (by simp only [hstWires, noPtEqE, Expr.v3]) rfl rfl)
            (ok_findHonestWireIdxE hctx.base n hd h2qFit (lt_of_le_of_lt (by omega) hWireFit)
              (hstWires C K Dh encPt encT decT lam .v3) (.fst .v0) (.snd .v0)
              (ok_ev hctx.base (hstWires C K Dh encPt encT decT lam .v3) fun ρ3 ⟨⟨⟨hp, _⟩, _⟩, _⟩ => by
                have hw0 := (hP (envTl (envTl (envTl ρ3))) hp).1.2.2.2.2
                rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩; exact hw0)
              (ok_trivial20 hctx.base (.fst .v0) rfl rfl)
              (ok_ev hctx.base (.snd .v0) fun ρ3 ⟨_, hdlEq⟩ => by
                rcases ρ3 with _ | ⟨⟨pB0, c0⟩, _⟩; exact hqenc.2.1 pB0 c0 hdlEq.symm)))
          (hctx.ok_bind
            (ok_evH hctx (.pair (hstBase C K Dh encPt encT decT lam .v4) .v1)
              (Q := fun _ (x : (hop2FullStTy ℓ Pt).denote × (Bool × (B 32).denote)) =>
                Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧ Hop2AuxCoreInv done x.1.2.2.1 ∧
                (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n)
              (fun ρ4 ⟨⟨⟨⟨hp, _⟩, _⟩, hdlEq⟩, _⟩ => by
                have hcore := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2
                rcases ρ4 with _ | ⟨_, _ | ⟨⟨pB0, c0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩
                exact ⟨hcore.1, hcore.2.1, hqenc.2.1 pB0 c0 hdlEq.symm⟩)
              (hno := by unfold hstBase noPtEqC; rfl))
            (hctx.ok_bind
              (ok_wk1Comp_c (P := fun x : (Ty.prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))).denote =>
                  Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧ Hop2AuxCoreInv done x.1.2.2.1 ∧
                  (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n) hctx
                (ok_hop2DlArmC hctx hM hdr hrecv n hd hk h2qFit h2q144 hWireFit
                  (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0)) (fun _ h => h.2))
              (hctx.of_noPtEqC
                (show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true by
                  dsimp only [hstMk, noPtEqC, noPtEqE]
                  rw [noPtEqE_kemOnDeliverPostAtomicE q _ _ _ _ rfl rfl rfl rfl]; rfl)
                ((hctx.base.ok_pairE (.fst .v0) _ (ok_eval20 hctx.base _ rfl rfl)
                  (hctx.base.ok_pairE (.snd .v0) _ (ok_eval20 hctx.base _ rfl rfl)
                    (hctx.base.ok_pairE _ _
                      (ok_kemOnDeliverPostAtomicE hctx.base hd h2qFit
                        (.fst .v3) .v2 (.fst (.snd (.fst .v0))) (hstTr C K Dh encPt encT decT lam .v6)
                        (ok_trivial20 hctx.base _ rfl rfl) (ok_trivial20 hctx.base _ rfl rfl)
                        (ok_trivial20 hctx.base _ rfl rfl)
                        (ok_ev hctx.base (hstTr C K Dh encPt encT decT lam .v6) fun ρ6 ⟨⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => by
                          have htr0 := (hP (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))) hp).1.2.2.2.1
                          rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩; exact htr0))
                      (ok_eval20 hctx.base _ rfl rfl)))).conseq
                  (fun _ h => h)
                  (fun ρ6 _ ⟨⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩, hs1, hs2, hgs', haux'⟩ ⟨hsm, hbase, htr', hwires⟩ => by
                    have hw0 := (hP (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))) hp).1.2.2.2.2
                    rcases ρ6 with _ | ⟨dlo, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩
                    refine ⟨fun _ hw => ?_, fun _ hg => ?_, hbase ▸ hgs', hbase ▸ haux', htr',
                      hwires ▸ hop2WiresCoreInv_mono (Nat.le_succ done) hw0⟩
                    · rw [hsm] at hw; dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs1 hw; rw [hs1] at hw; exact nomatch hw
                    · rw [hsm] at hg; dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs2 hg; rw [hs2] at hg; exact nomatch hg)
                  le_rfl))))).conseq (fun _ h => h) (fun _ _ _ h => h) (B' := spkSessXS ℓ q n)
          (by dsimp only [spkSessXS]; linarith [hℓ, hrem, h3200])
      case rest3 =>
        refine hcaseV0 (Qe := fun qv => (.inr (.inr (.inr qv)) : smQT.denote) = (e2eSessionCodec ℓ Pt).qenc t)
          (fun _ h => h.2) ?armIj ?armCr
        case armIj =>
          have h1600 : q * (1600 * ℓ + 2 ^ 31) ≤ q * 2 ^ 33 := Nat.mul_le_mul_left q (by clear * - hℓ; omega)
          exact (hctx.ok_bind
            (ok_evH hctx (.pair (hstBase C K Dh encPt encT decT lam .v4) .v0)
              (Q := fun _ (x : (hop2FullStTy ℓ Pt).denote × (Bool × (B 32).denote)) =>
                Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧ Hop2AuxCoreInv done x.1.2.2.1 ∧
                (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n)
              (fun ρ4 ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, hijEq⟩ => by
                have hcore := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2
                rcases ρ4 with _ | ⟨⟨pB0, c0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩
                exact ⟨hcore.1, hcore.2.1, hqenc.2.2 pB0 c0 hijEq.symm⟩)
              (hno := by unfold hstBase noPtEqC; rfl))
            (hctx.ok_bind
              (ok_wk1Comp_c (P := fun x : (Ty.prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))).denote =>
                  Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧ Hop2AuxCoreInv done x.1.2.2.1 ∧
                  (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n) hctx
                (ok_hop2IjArmC hctx hM hdr hrecv n hd hk h2qFit h2q144 hWireFit hqep1Fit
                  (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0)) (fun _ h => h.2))
              (ok_evH hctx (.pair (.fst .v0) (.pair (.snd .v0) (hstSessionTr C K Dh encPt encT decT lam .v6)))
                (Q := fun _ v => Qcore v)
                (fun ρ6 ⟨⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩, hs1, hs2, hgs', haux'⟩ => by
                  have hcore := (hP (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))) hp).1.2
                  rcases ρ6 with _ | ⟨ijo, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩
                  refine ⟨fun _ hw => ?_, fun _ hg => ?_, hgs', haux',
                    hop2TrCoreInv_mono (Nat.le_succ done) hcore.2.2.1,
                    hop2WiresCoreInv_mono (Nat.le_succ done) hcore.2.2.2⟩
                  · dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs1 hw; rw [hs1] at hw; exact nomatch hw
                  · dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs2 hg; rw [hs2] at hg; exact nomatch hg)))).conseq
            (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [spkSessXS]; linarith [hℓ, hrem, h1600])
        case armCr =>
          let tCrIn : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool
          rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
          exact (hctx.ok_bind
            (ok_evH hctx (.pair (stGs C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam .v4)) .v0)
              (Q := fun _ (x : tCrIn.denote) => Hop2GsCoreInv ℓ Pt done x.1)
              (fun ρ4 ⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩ => by
                have hcore := (hP (envTl (envTl (envTl (envTl ρ4)))) hp).1.2
                rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩; exact hcore.1)
              (hno := by unfold hstBase stGs noPtEqC; rfl))
            (hctx.ok_bind
              (ok_wk1Comp_c (P := fun x : tCrIn.denote => Hop2GsCoreInv ℓ Pt done x.1) hctx
                (hctx.of_noPtEqC (noPtEqC_embed_liftCompCoins hctx.base.I₀ _)
                  (ok_drCrArmC hctx.base hd h2qFit (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0)))
                (fun _ h => h.2))
              (ok_evH hctx (.pair (.fst .v0) (let base6 := hstBase C K Dh encPt encT decT lam .v6
                  .pair (stMk C K Dh encPt encT decT lam (stS C K Dh encPt encT decT lam base6) (.snd .v0)
                    (stAux C K Dh encPt encT decT lam base6) (stChall C K Dh encPt encT decT lam base6))
                    (hstSessionTr C K Dh encPt encT decT lam .v6)))
                (Q := fun _ v => Qcore v)
                (fun ρ6 ⟨⟨⟨⟨⟨⟨hp, _⟩, _⟩, _⟩, _⟩, _⟩, hs1, hcorr, hgs'⟩ => by
                  have hcore := (hP (envTl (envTl (envTl (envTl (envTl (envTl ρ6)))))) hp).1.2
                  rcases ρ6 with _ | ⟨cro, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩
                  refine ⟨fun _ hw => ?_, hcorr, hgs', hop2AuxCoreInv_mono (Nat.le_succ done) hcore.2.1,
                    hop2TrCoreInv_mono (Nat.le_succ done) hcore.2.2.1,
                    hop2WiresCoreInv_mono (Nat.le_succ done) hcore.2.2.2⟩
                  dsimp [Expr.eval, Expr.v0, Env.get, envHd] at hs1 hw; rw [hs1] at hw; exact nomatch hw)))).conseq
            (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [spkSessXS]; omega)

end ArmsAndStep

end Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK
