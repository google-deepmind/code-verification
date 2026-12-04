/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend  -- proof-setup: allow-public-import chained split of SpkDrSimBase; downstream certificates reuse its public SessOK lemmas
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr, liftCompEmpty, liftCompCoins, spqrSendAtomicC, spqrRecvAtomicC, drSendAtomicC, and drReceiveAtomicC appear in public SessOK theorems
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs  -- proof-setup: allow-public-import senderKeyPtAtomicE, prepRecvB0StateAtomicE, and receiveSpkAtomicC appear in public SessOK theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SpkLiftCtx, GhostSnapWFW, Sat, Shp, and spkOpCapTight appear in public SessOK theorems
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt

/-!
# `Session/SpkDrSimDrRecv` (part 4 of the `SpkDrSimBase` chain)

**Not trusted.** §3D–§3F `DrSessionSim` receive path, `receiveSpkAtomicC`, initial `GhostState` constructors.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion)
open CryptoVerification.E2E (Bytes toU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSort B BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PB
  PK PlainT PtT Ty U32 Var atomicPureOps atomicSessionOps atomicSig drRecvChainT drSenderChainT
  ghostPartsT signalParsedT)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC findChainWithIdx5E
  getDZero5E gpCEps gpEp gpIsB gpLocId gpMk gpPqSt gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer
  pushEvict5E replaceFirstChain5E sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drReceiveC
  drRecvAfterAdvE drRecvChainSetupE drRecvConsumeC drRecvConsumeOutT drRecvDhStepE drRecvFinishE
  drRecvMsgT drRecvPreE drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eCaseOpt eLet v)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkAliceE initFixedSpkBobE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (drReceiveAtomicC
  drRecvAtomicOutT emptyE2EIface liftCtx liftExpr liftTy sessPureOp zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (prepRecvB0StateAtomicE
  receiveSpkAtomicC sCurveOp sGroupOp sPtDecOp sPureOp sSymOp senderKeyPtAtomicE spkInitAliceE2EE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx ghostJoinPartsShpW
  ghostSnapWFW_ioW_split ghostSnapWFW_valFitsW_parts spkPtPrfLiftCtx spkPtPrfLiftCtx_ok_ptPrfQuery)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW envHd_cons
  envTl_cons env_get_succ env_get_succ_eq env_get_zero env_get_zero_eq exprNoOp_liftExpr
  exprTrivFits exprTrivFits_liftExpr exprWork_sessPureOp_le fitsW_of_lt64 fw_scalarPureOp
  ite_bool_prop ok_bind ok_caseOpt ok_caseOptE ok_consE ok_fstE ok_ghostStateJoin_tight
  ok_ghostStateSplit_tight ok_ite ok_iteE ok_iter_pure ok_letE ok_monoB ok_noOpE ok_noneE ok_pairE
  ok_postQ ok_pureE ok_pureOp ok_scalarOp ok_signalMsgParse ok_someE ok_trivE ok_unitE)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (E2ECompLift emptyE2ECompLift ok_spqrRecvComp)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (drRcShp drScShp fw_findChainWithIdx5E
  fw_getDZero5E fw_pushEvict5E fw_replaceFirstChain5E fw_sessionVersionEffE fw_takeSkippedFromListE
  lExprDr ok_aes256CbcDec ok_chainStep ok_decEncCheck ok_deriveMsgKeys ok_expectedAddrsE ok_ptDecPk
  ok_ptDh ok_ptIsZero ok_rootExpandPrg ok_sessionKeyPairGen ok_sessionRootCreateChain
  ok_signalMsgVerifyMac ok_spqrV1InitOp sat_bv256_any sat_drRc_of_len sat_drSc_any sat_idKey_any
  sat_optIdKey_any sat_u32_any)

namespace Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv

section DrSessionSimSOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "eSig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "eOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ePure" => Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp
local notation "eCrypto" => Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp

private theorem ok_trivT (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    (h : exprTrivFits e = true := by rfl) :
    CtxOK ctx P (.ret e) (fun _ _ => True) 0 :=
  ok_trivE ctx e h fun _ _ _ => trivial

private theorem ok_caseOptE_none (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a u : Ty ASig} {P : Env Γ → Prop}
    (e : Expr AOps Γ (.opt a)) (s : Expr AOps (a :: Γ) (.opt u))
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → Option u.denote → Prop} {Be Bbody B : ℕ}
    (he : CtxOK ctx P (.ret e) (fun ρ v => match v with | none => True | some x => Qa ρ x) Be)
    (hs : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret s) (fun ρ' y => Q (envTl ρ') y) Bbody)
    (hQn : ∀ ρ, P ρ → Q ρ none := by intro _ _; first | exact trivial | (intro _ h; exact nomatch h))
    (hB : Be + Bbody ≤ B := by omega) :
    CtxOK ctx P (.ret (.caseOpt e .none s)) Q B :=
  ok_monoB ctx (ok_caseOptE ctx e .none s he (ok_noneE ctx fun ρ h => hQn ρ h.1) hs) hB

private theorem ok_caseOpt_none (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a u : Ty ASig} {P : Env Γ → Prop}
    (e : Expr AOps Γ (.opt a)) (s : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) (.opt u))
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → Option u.denote → Prop} {Be Bbody B : ℕ}
    (he : CtxOK ctx P (.ret e) (fun ρ v => match v with | none => True | some x => Qa ρ x) Be)
    (hs : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s (fun ρ' y => Q (envTl ρ') y) Bbody)
    (hQn : ∀ ρ, P ρ → Q ρ none := by intro _ _; first | exact trivial | (intro _ h; exact nomatch h))
    (hB : Be + Bbody ≤ B := by omega) :
    CtxOK ctx P (.caseOpt e (.ret .none) s) Q B :=
  ok_monoB ctx (ok_caseOpt ctx e (.ret .none) s he (ok_noneE ctx fun ρ h => hQn ρ h.1) hs) hB

private theorem ok_triv_opt (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a : Ty ASig} {P : Env Γ → Prop}
    (e : Expr AOps Γ (.opt a)) (h : exprTrivFits e = true := by rfl) :
    CtxOK ctx P (.ret e) (fun _ v => match v with | none => True | some _ => True) 0 :=
  ok_trivE ctx e h fun ρ _ _ => by cases e.eval ρ <;> trivial

/-! ### §3D. `DrSessionSimRecv` -/

/-- `ctx.OK` for `advanceSingleChainC` (`≤ Bck + Bmks + Bctr + 2 ^ 36`), preserving `mks.length ≤ 2000`. -/
theorem ok_advanceSingleChainC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ckInit : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))
    (mksInit : Expr eOps Γ (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)))
    (targetCtr : Expr eOps Γ CryptoVerification.E2E.Costed.U32) {Bck Bmks Bctr : ℕ}
    (hck : CtxOK ctx P (.ret (lExprDr ckInit)) (fun _ _ => True) Bck)
    (hmks : CtxOK ctx P (.ret (lExprDr mksInit)) (fun _ l => l.length ≤ 2000) Bmks)
    (hctr : CtxOK ctx P (.ret (lExprDr targetCtr)) (fun _ _ => True) Bctr) :
    CtxOK ctx P (L.lift (advanceSingleChainC I_e ckInit mksInit targetCtr))
      (fun _ y => ∀ p, y = some p → p.2.length ≤ 2000) (Bck + Bmks + Bctr + 2 ^ 36) := by
  have hf2000 := fitsW_of_lt64 ctx.hw64 (by decide : 2000 < 2 ^ 64)
  unfold advanceSingleChainC; rw [L.bind_eq, L.ret_eq, L.iter_eq, L.ret_eq]
  dsimp only [lExprDr, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr]
  refine ok_bind (Bk := 25000 * (2 ^ 21 + 2 ^ 19)) ctx
    (ok_pairE ctx _ _ (ok_pureE ctx (.nat 2000) (Q := fun _ n => n = 2000) (B := 0) rfl rfl fun _ _ _ => ⟨hf2000, le_rfl, rfl⟩)
      (ok_pairE ctx _ _ hctr (ok_someE ctx _ (ok_pairE ctx _ _ hck hmks)))) ?_
  refine ok_monoB ctx (ok_iter_pure (t := .opt (.prod (.prod BV256 U32) (.list (.prod BV256 U32))))
    ctx 25000 (.snd (.snd (.var .zero))) _ (fun _ _ acc => ∀ p, acc = some p → p.2.length ≤ 2000)
    (Be := 0) (Bb := 2 ^ 21 + 2 ^ 19) (by decide) rfl
    (ok_trivE ctx _ rfl fun ρ1 h1 _ => by
      rcases h1.2.2.2 with ⟨v, hv, _, hm0⟩; rcases ρ1 with _ | ⟨⟨_, ⟨_, opt0⟩⟩, _⟩
      dsimp only [Expr.eval, env_get_zero, envHd_cons] at *; exact fun p hp => by rw [hv] at hp; exact (Option.some.inj hp) ▸ hm0)
    fun _ _ => by
      refine ok_caseOptE_none (a := .prod (.prod BV256 U32) (.list (.prod BV256 U32))) ctx (.var .zero) _
        (Qa := fun _ p => p.2.length ≤ 2000) (Be := 0) (Bbody := 2 ^ 19 + 2 ^ 21)
        (ok_trivE ctx _ rfl fun ρ2 ⟨_, hacc⟩ _ => by
          rcases ρ2 with _ | ⟨acc, _⟩; dsimp only [Expr.eval, env_get_zero, envHd_cons] at *
          cases acc with | none => exact trivial | some p => exact hacc p rfl) ?_
      refine ok_iteE ctx _ _ (.some (.var .zero)) (Bb := 2 ^ 19) (Bbody := 2 ^ 21)
        (ok_monoB ctx (ok_scalarOp ctx .u32Lt rfl _ (Qa := fun _ _ => True) (ok_trivT ctx _) fun _ _ _ _ => trivial)) ?_
        (ok_trivE ctx _ rfl fun ρ3 ⟨_, hp_len⟩ _ => by
          rcases ρ3 with _ | ⟨p0, _⟩; exact fun q hq => (Option.some.inj hq) ▸ hp_len)
      refine ok_caseOptE_none (a := .prod (.prod BV256 U32) BV256) ctx _ _ (Qa := fun _ _ => True) (Be := 2 ^ 21) (Bbody := 0)
        (ok_postQ (B' := 2 ^ 21) ctx (ok_chainStep ctx _ (Ba := 0) (ok_trivT ctx _)) fun _ y _ _ => by cases y <;> trivial)
        (ok_pureE ctx _ rfl rfl fun ρ4 h4 _ => by
          have hn2000 := h4.1.1.1.2.1; have hp_len := h4.1.2
          rcases ρ4 with _ | ⟨_, _ | ⟨p0, _ | ⟨_, _ | ⟨⟨n2000, _⟩, _⟩⟩⟩⟩
          dsimp only [Expr.eval, env_get_zero, env_get_succ, envHd_cons, envTl_cons] at *
          exact ⟨⟨trivial, trivial, ⟨trivial, trivial⟩, trivial, fitsW_of_lt64 ctx.hw64 (by dsimp only [Expr.eval, env_get_zero, env_get_succ]; omega)⟩, le_rfl,
            fun q hq => by cases Option.some.inj hq; subst hn2000; exact List.length_take_le 2000 _⟩))

/-- Shape invariant on `drRatchetMidT` across `drRecvDhStepE` / `drRecvChainSetupE` / `drRecvFinishE`. -/
@[expose] def DrMidWF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax1 : ℕ)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) mid.2.2.2.1 ∧
  mid.2.2.2.2.1 ≤ epMax1 ∧ mid.2.2.2.2.2.1 ≤ epMax1 ∧ Sat (aEnc ℓ Pt) (.list .nat) (5, epMax1) mid.2.2.2.2.2.2

theorem ok_drRecvPreE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax W_c : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144) (hWFit : Fits w (16 * w * (W_c + 64)))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr eOps Γ CryptoVerification.E2E.Costed.GhostStT) (cE : Expr eOps Γ (CryptoVerification.E2E.Costed.B 32))
    {Bg Bc : ℕ} (hg : CtxOK ctx P (.ret (lExprDr gE)) (fun _ g => GhostSnapTightW ℓ Pt epMax g) Bg)
    (hc : CtxOK ctx P (.ret (lExprDr cE)) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ W_c) Bc) :
    CtxOK ctx P (.ret (lExprDr (drRecvPreE gE cE)))
      (fun _ y => ∀ v, y = some v → Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) v.1 ∧
        (aEnc ℓ Pt (.bytes 32) v.2.2.2.2.1).length ≤ W_c ∧ (aEnc ℓ Pt (.bytes 32) v.2.2.2.2.2).length ≤ W_c)
      (Bg + Bc + 25 * W_c + 64 * ℓ + 2 ^ 34) := by
  dsimp only [drRecvPreE, gpVer, gpRemId]
  change CtxOK ctx P (.ret (.letE (.pair (lExprDr gE) (lExprDr cE))
    (.caseOpt (sessPureOp .signalMsgParse (.snd (.var .zero))) .none
      (.letE (sessPureOp .ghostStateSplit (.fst (.var (.succ .zero))))
        (.ite (.eqN (sessPureOp .u32ToNat (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam)
            (Γ := CryptoVerification.E2E.Costed.ghostPartsT :: CryptoVerification.E2E.Costed.signalParsedT ::
              .prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32) :: Γ)
            (sessionVersionEffE (.fst (.snd .v0)))))
            (sessPureOp .u8ToNat (.fst (.fst (.var (.succ .zero))))))
          (.caseOpt (.fst (.snd (.snd (.snd (.var .zero))))) .none
            (.some (.pair (.var (.succ .zero)) (.pair (.var .zero)
              (.pair (.fst (.snd (.fst (.var (.succ (.succ .zero))))))
                (.pair (.fst (.snd (.snd (.fst (.var (.succ (.succ .zero)))))))
                  (.pair (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))))) .none))))) _ _
  refine ok_letE (Bb := (25 * W_c + 64 * ℓ + 2 ^ 17) + (2 ^ 33 + 2 ^ 23)) ctx _ _ (ok_pairE ctx _ _ hg hc) ?_
  refine ok_caseOptE_none (a := signalParsedT) ctx _ _
    (Qa := fun _ p => (aEnc ℓ Pt (.bytes 32) p.2.1).length ≤ W_c ∧ (aEnc ℓ Pt (.bytes 32) p.2.2.1).length ≤ W_c)
    (Be := 25 * W_c + 64 * ℓ + 2 ^ 17) (Bbody := 2 ^ 33 + 2 ^ 23)
    (ok_postQ ctx (ok_signalMsgParse ctx hWFit _ (Ba := 0)
        (ok_trivE ctx _ rfl fun ρ1 ⟨_, _, hc0⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hc0))
      fun _ y _ hy => by cases y with | none => exact trivial | some _ => exact ⟨hy.2.1.2, hy.2.2.1.2⟩) ?_
  refine ok_letE (Bb := 6 * 2 ^ 19) ctx _ _
    (ok_ghostStateSplit_tight ctx hepFit hep144 _ (Ba := 0)
      (ok_trivE ctx _ rfl fun ρ2 ⟨⟨_, hg0, _⟩, _⟩ _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hg0)) ?_
  refine ok_monoB ctx (ok_iteE ctx _ _ .none (Bb := 6 * 2 ^ 19) (Bbody := 0)
    (ok_pureE ctx _ rfl rfl fun ρ3 _ hρ3 => by
      have hEff := fw_sessionVersionEffE (Γ := CryptoVerification.E2E.Costed.ghostPartsT :: CryptoVerification.E2E.Costed.signalParsedT ::
        .prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32) :: Γ) ctx (.fst (.snd .v0)) ρ3 hρ3 ⟨trivial, le_rfl⟩
      have h1 := fw_scalarPureOp ctx .u32ToNat rfl _ ρ3 hρ3 hEff.1
      have h2 := fw_scalarPureOp ctx .u8ToNat rfl (.fst (.fst (.var (.succ .zero)))) ρ3 hρ3 trivial
      exact ⟨⟨h1.1, h2.1⟩, le_trans (Nat.add_le_add (le_trans h1.2 (Nat.add_le_add_right hEff.2 _)) h2.2) (by dsimp only [exprWork]; decide), trivial⟩)
    (ok_caseOptE_none (a := IdKey) ctx _ _ (Qa := fun _ _ => True) (Be := 0) (Bbody := 0) (ok_triv_opt ctx _)
      (ok_trivE ctx _ rfl fun ρ4 h4 _ => by
        have hparts := h4.1.2; have hct := h4.1.1.2.1; have hpq := h4.1.1.2.2
        rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; intro v hv; cases hv; exact ⟨hparts, hct, hpq⟩))
    (ok_noneE ctx fun _ _ _ h => nomatch h))

theorem ok_drRecvDhStepE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit1 : Fits w (epMax + 1)) {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (partsE : Expr eOps Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (theirE : Expr eOps Γ CryptoVerification.E2E.Costed.PK) (rcCoinsE : Expr eOps Γ CryptoVerification.E2E.Costed.BV256)
    {Bp Bth Brc : ℕ}
    (hp : CtxOK ctx P (.ret (lExprDr partsE)) (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) p) Bp)
    (hth : CtxOK ctx P (.ret (lExprDr theirE)) (fun _ _ => True) Bth)
    (hrc : CtxOK ctx P (.ret (lExprDr rcCoinsE)) (fun _ _ => True) Brc) :
    CtxOK ctx P (.ret (lExprDr (drRecvDhStepE partsE theirE rcCoinsE)))
      (fun _ y => ∀ v, y = some v → DrMidWF ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000) (Bp + Bth + Brc + 2 ^ 24) := by
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  let Γtop : List (Ty eSig) := .prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256) :: Γ
  let Γinner : List (Ty eSig) := .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256 ::
    .prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256 ::
    .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256 :: CryptoVerification.E2E.Costed.drSenderChainT :: Γtop
  unfold drRecvDhStepE
  dsimp only [lExprDr, liftExpr, gpSc, gpRk,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr]
  refine ok_letE (Bb := 3 * 2 ^ 21 + 2 ^ 23) ctx _ _ (ok_pairE ctx _ _ hp (ok_pairE ctx _ _ hth hrc)) ?_
  refine ok_caseOptE_none (a := drSenderChainT) ctx _ _ (Qa := fun _ _ => True) (Be := 0) (Bbody := 3 * 2 ^ 21 + 2 ^ 23) (ok_triv_opt ctx _) ?_
  refine ok_caseOptE_none (a := .prod BV256 BV256) ctx _ _ (Qa := fun _ _ => True) (Be := 2 ^ 21) (Bbody := 2 * 2 ^ 21 + 2 ^ 23)
    (ok_postQ ctx (ok_sessionRootCreateChain ctx _ (Ba := 0) (ok_trivT ctx _)) fun _ y _ _ => by cases y <;> trivial) ?_
  refine ok_letE (Bb := 2 ^ 21 + 2 ^ 23) ctx _ _ (ok_sessionKeyPairGen ctx _ (Ba := 0) (ok_trivT ctx _)) ?_
  refine ok_caseOptE_none (a := .prod BV256 BV256) ctx _ _ (Qa := fun _ _ => True) (Be := 2 ^ 21) (Bbody := 2 ^ 23)
    (ok_postQ ctx (ok_sessionRootCreateChain ctx _ (Ba := 0) (ok_trivT ctx _)) fun _ y _ _ => by cases y <;> trivial)
    (ok_pureE ctx _ rfl rfl fun ρ5 ⟨⟨⟨⟨⟨_, hparts, _⟩, _⟩, _⟩, _⟩, _⟩ hρ5 => by
      rcases ρ5 with _ | ⟨vp2, _ | ⟨vkp, _ | ⟨vp1, _ | ⟨vsc, _ | ⟨vtop, ρ0⟩⟩⟩⟩⟩
      dsimp only [envHd_cons, envTl_cons] at hparts
      let ρI : Env (liftCtx (Pt := Pt) Γinner) := .cons vp2 (.cons vkp (.cons vp1 (.cons vsc (.cons vtop ρ0))))
      have h0 := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit ρI hρ5 trivial
      have h1 := fw_scalarPureOp ctx (.u32Lit 1#32) rfl .unit ρI hρ5 trivial
      have heq := fw_scalarPureOp ctx .u32Eq rfl (.pair (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (sessPureOp (.u32Lit 0#32) .unit)) ρI hρ5 ⟨trivial, h0.1⟩
      have hsub := fw_scalarPureOp ctx .u32Sub rfl (.pair (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (sessPureOp (.u32Lit 1#32) .unit)) ρI hρ5 ⟨trivial, h1.1⟩
      have hep_le : vtop.1.2.2.2.2.2.2.2.1 ≤ epMax := hparts.2.2.2.2.2.2.2.1
      have hf_ep1 : Fits w (vtop.1.2.2.2.2.2.2.2.1 + 1) := lt_of_le_of_lt (Nat.succ_le_succ hep_le) hepFit1
      let topE : Expr eOps Γinner _ := .var (.succ (.succ (.succ (.succ .zero))))
      let zeroE : Expr eOps Γinner _ := ePure (.u32Lit 0#32) .unit
      let nilMkE : Expr eOps Γinner (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)) := .nil
      have h0w : exprWork ctx.W.f (sessPureOp (.u32Lit 0#32) .unit) ρI ≤ 2 ^ 19 := by
        simpa [exprWork] using h0.2
      have h1w : exprWork ctx.W.f (sessPureOp (.u32Lit 1#32) .unit) ρI ≤ 2 ^ 19 := by
        simpa [exprWork] using h1.2
      have hbx1 : exprWork ctx.W.f
          (lExprDr (.pair (.fst (.snd topE)) (.pair (.some (.pair (.snd .v2) zeroE)) nilMkE))) ρI ≤ 2 ^ 19 := by
        change 0 + ((0 + exprWork ctx.W.f (sessPureOp (.u32Lit 0#32) .unit) ρI) + 0) ≤ 2 ^ 19; omega
      have hpush1 := fw_pushEvict5E (Γ := Γinner) ctx (gpRcs (.fst topE))
        (.pair (.fst (.snd topE)) (.pair (.some (.pair (.snd .v2) zeroE)) nilMkE)) ρI
        (Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt)) (Bxs := 0) (Bx := 2 ^ 19)
        ⟨trivial, le_rfl, hparts.2.2.2.2.2.2.2.2.2.2.1.2⟩
        ⟨⟨trivial, ⟨trivial, h0.1⟩, trivial⟩, hbx1, sat_drRc_of_len _ (Nat.zero_le 2000)⟩
      have hpush2 := fw_pushEvict5E (Γ := Γinner) ctx (gpCEps (.fst topE)) (.add (gpEp (.fst topE)) (.nat 1)) ρI
        (· ≤ epMax + 1) (Bxs := 0) (Bx := 0)
        ⟨trivial, le_rfl, fun e he => (hparts.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax)⟩
        ⟨⟨trivial, hf1, hf_ep1⟩, le_rfl, Nat.succ_le_succ hep_le⟩
      refine ⟨⟨⟨trivial, ⟨heq.1, ite_bool_prop _ (fun _ => h0.1) (fun _ => hsub.1)⟩, ⟨trivial, trivial, h0.1⟩,
        hpush1.1, ⟨trivial, hf1, hf_ep1⟩, ⟨trivial, hf1, hf_ep1⟩, hpush2.1⟩, ⟨trivial, h0.1⟩, trivial⟩, ?_, ?_⟩
      · have hweq' : exprWork ctx.W.f (sessPureOp .u32Eq (.pair (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (sessPureOp (.u32Lit 0#32) .unit))) ρI ≤ 2 * 2 ^ 19 := by
          have hp0 : exprWork ctx.W.f (.pair (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (sessPureOp (.u32Lit 0#32) .unit)) ρI = 0 + exprWork ctx.W.f (sessPureOp (.u32Lit 0#32) .unit) ρI := rfl
          have h := heq.2; rw [hp0] at h; omega
        have hwsub' : exprWork ctx.W.f (sessPureOp .u32Sub (.pair (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (sessPureOp (.u32Lit 1#32) .unit))) ρI ≤ 2 * 2 ^ 19 := by
          have hp1 : exprWork ctx.W.f (.pair (.snd (.snd (.var (.succ (.succ (.succ .zero)))))) (sessPureOp (.u32Lit 1#32) .unit)) ρI = 0 + exprWork ctx.W.f (sessPureOp (.u32Lit 1#32) .unit) ρI := rfl
          have h := hsub.2; rw [hp1] at h; omega
        have hpw1 := hpush1.2.1; have hpw2 := hpush2.2.1
        dsimp only [ρI, topE, zeroE, nilMkE, lExprDr, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
          Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr] at hpw1 hpw2 hweq' hwsub' h0w h1w ⊢
        simp only [exprWork, liftExpr, gpEp] at hpw1 hpw2 hweq' hwsub' h0w h1w ⊢; clear hpush1 hpush2 h0 h1 heq hsub; omega
      · intro v hv; simp only [Expr.eval] at hv; cases hv
        have hp1 := hpush1.2.2; have hp2 := hpush2.2.2
        dsimp only [ρI, topE, zeroE, nilMkE, lExprDr, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
          Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr] at hp1 hp2 ⊢
        refine ⟨?_, Nat.zero_le _⟩
        dsimp only [DrMidWF]
        exact ⟨⟨hp1.1, hp1.2⟩, Nat.succ_le_succ hep_le, Nat.succ_le_succ hep_le, ⟨hp2.1, hp2.2⟩⟩)

theorem ok_drRecvChainSetupE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit1 : Fits w (epMax + 1)) {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (partsE : Expr eOps Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (theirE : Expr eOps Γ CryptoVerification.E2E.Costed.PK) (rcCoinsE : Expr eOps Γ CryptoVerification.E2E.Costed.BV256)
    {Bp Bth Brc : ℕ}
    (hp : CtxOK ctx P (.ret (lExprDr partsE)) (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) p) Bp)
    (hth : CtxOK ctx P (.ret (lExprDr theirE)) (fun _ _ => True) Bth)
    (hrc : CtxOK ctx P (.ret (lExprDr rcCoinsE)) (fun _ _ => True) Brc) :
    CtxOK ctx P (.ret (lExprDr (drRecvChainSetupE partsE theirE rcCoinsE)))
      (fun _ y => ∀ v, y = some v → DrMidWF ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000) (Bp + Bth + Brc + 2 ^ 25) := by
  let tTop : Ty eSig := .prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256)
  let tFound : Ty eSig := .prod .nat (.opt CryptoVerification.E2E.Costed.drRecvChainT)
  let Γ4 : List (Ty eSig) := .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32 ::
    CryptoVerification.E2E.Costed.drRecvChainT :: tFound :: tTop :: Γ
  let eInner : Expr eOps Γ4 _ := .pair (.pair (gpRk (.fst .v3)) (.pair (gpPrevCtr (.fst .v3)) (.pair (gpSc (.fst .v3))
    (.pair (gpRcs (.fst .v3)) (.pair (gpEp (.fst .v3)) (.pair (getDZero5E (gpCEps (.fst .v3)) (.fst .v2)) (gpCEps (.fst .v3)))))))) (.pair .v0 (.snd (.snd .v1)))
  change CtxOK ctx P (.ret (.letE (.pair (lExprDr partsE) (.pair (lExprDr theirE) (lExprDr rcCoinsE)))
    (.letE (lExprDr (Γ := tTop :: Γ) (findChainWithIdx5E (gpRcs (.fst .v0)) (.fst (.snd .v0))))
      (.caseOpt (.snd (.var .zero)) (lExprDr (Γ := tFound :: tTop :: Γ) (drRecvDhStepE (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1))))
        (.caseOpt (.fst (.snd (.var .zero))) .none (.some (lExprDr eInner))))))) _ _
  refine ok_letE (Bb := 5 * 2 ^ 19 + 2 ^ 24) ctx _ _ (ok_pairE ctx _ _ hp (ok_pairE ctx _ _ hth hrc)) ?_
  refine ok_letE (Bb := 2 ^ 24) ctx _ _
    (ok_pureE ctx _ (Q := fun _ (f : ℕ × Option (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
        ∀ rc, f.2 = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc) (B := 5 * 2 ^ 19) rfl rfl
      fun ρ1 ⟨_, hparts, _⟩ hρ1 => by
        rcases ρ1 with _ | ⟨vtop, ρ0⟩; dsimp only [envHd_cons, envTl_cons] at hparts
        have hf := fw_findChainWithIdx5E (Γ := tTop :: Γ) ctx (gpRcs (.fst .v0)) (.fst (.snd .v0)) (.cons vtop ρ0) hρ1
          (Brcs := 0) (Bth := 0) ⟨trivial, le_rfl, hparts.2.2.2.2.2.2.2.2.2.2.1.2⟩ ⟨trivial, le_rfl⟩
        exact ⟨hf.1, hf.2.1, hf.2.2⟩) ?_
  refine ok_caseOptE (a := drRecvChainT) ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ rc => Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc) (Be := 0) (Bbody := 2 ^ 24) ?_ ?_ ?_
  · exact ok_trivE ctx _ rfl fun ρ2 ⟨_, hf⟩ _ => by
      rcases ρ2 with _ | ⟨f, _⟩; dsimp only [Expr.eval, env_get_zero, envHd_cons] at *
      cases h : f.2 with | none => exact trivial | some rc => exact hf rc h
  · refine ok_monoB ctx (ok_drRecvDhStepE (Γ := tFound :: tTop :: Γ) ctx hepFit1 (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1))
      (Bp := 0) (Bth := 0) (Brc := 0)
      (ok_trivE ctx _ (exprTrivFits_liftExpr _ rfl) fun ρ2 h2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h2.1.1.2.1)
      (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl)) (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl)))
  · refine ok_caseOptE_none (a := .prod BV256 U32) ctx _ _ (Qa := fun _ _ => True) (Be := 0) (Bbody := 0) (ok_triv_opt ctx _) ?_
    refine ok_postQ (B' := 0) ctx (ok_someE ctx (lExprDr eInner) (Ba := 0)
      (ok_noOpE ctx (lExprDr eInner) (Q := fun _ v => DrMidWF ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)
        (exprNoOp_liftExpr eInner (by dsimp only [eInner, getDZero5E, gpRk, gpPrevCtr, gpSc, gpRcs, gpEp, gpCEps]; rfl))
        fun ρ4 h4 _ => by
          have hparts := h4.1.1.1.2.1; have hrc_sat := h4.1.2
          have hg := fw_getDZero5E (epMax := epMax) (Γ := Γ4) ctx (gpCEps (.fst .v3)) (.fst .v2) ρ4 (Bc := 0) (Bi := 0)
            ⟨trivial, le_rfl, by dsimp only [lExprDr, gpCEps, liftExpr, Expr.v3, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Γ4]; simp only [env_get_succ_eq, env_get_zero_eq]; exact ⟨hparts.2.2.2.2.2.2.2.2.1.1, hparts.2.2.2.2.2.2.2.2.1.2⟩⟩
            ⟨trivial, le_rfl⟩
          refine ⟨⟨⟨trivial, trivial, trivial, trivial, trivial, hg.1, trivial⟩, trivial, trivial⟩, ?_⟩
          dsimp only [eInner, lExprDr, gpRk, gpPrevCtr, gpSc, gpRcs, gpEp, gpCEps, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Γ4] at hg ⊢
          simp only [env_get_succ_eq, env_get_zero_eq]
          exact ⟨⟨hparts.2.2.2.2.2.2.2.2.2.2.1, hparts.2.2.2.2.2.2.2.1.trans (Nat.le_succ epMax), hg.2.2.trans (Nat.le_succ epMax),
            ⟨hparts.2.2.2.2.2.2.2.2.1.1, fun e he => (hparts.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax)⟩⟩, hrc_sat.2.2.1⟩))
      fun _ _ _ ⟨_, hv', hq⟩ _ hv => by rw [hv'] at hv; exact (Option.some.inj hv) ▸ hq

theorem ok_drRecvTakeSkippedE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr eOps Γ CryptoVerification.E2E.Costed.PK) (msgCtrE : Expr eOps Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr eOps Γ (.list CryptoVerification.E2E.Costed.drRecvChainT)) (activeE : Expr eOps Γ (drChainActiveT ℓ))
    {Bth Bctr Brcs Bact : ℕ}
    (hth : CtxOK ctx P (.ret (lExprDr theirE)) (fun _ _ => True) Bth)
    (hctr : CtxOK ctx P (.ret (lExprDr msgCtrE)) (fun _ _ => True) Bctr)
    (hrcs : CtxOK ctx P (.ret (lExprDr rcs1E)) (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) rcs) Brcs)
    (hact : CtxOK ctx P (.ret (lExprDr activeE)) (fun _ _ => True) Bact) :
    CtxOK ctx P (.ret (lExprDr (drRecvTakeSkippedE theirE msgCtrE rcs1E activeE)))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) p.2) (Bth + Bctr + Brcs + Bact + 2 ^ 31) := by
  let tTop : Ty eSig := .prod (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.U32) (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ))
  let tSkip : Ty eSig := .prod (.opt (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)) (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))
  unfold drRecvTakeSkippedE; dsimp only [lExprDr, liftExpr]
  refine ok_letE (Bb := 2000 * 2 ^ 19 + 5 * 2 ^ 19) ctx _ _ (ok_pairE ctx _ _ (ok_pairE ctx _ _ hth hctr) (ok_pairE ctx _ _ hrcs hact)) ?_
  refine ok_letE (Bb := 5 * 2 ^ 19) ctx (lExprDr (Γ := tTop :: Γ) (takeSkippedFromListE (.snd (.snd (.snd .v0))) (.snd (.fst .v0)))) _
    (ok_pureE ctx _ (Q := fun _ (sk : Option (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32)) => sk.2.length ≤ 2000) (B := 2000 * 2 ^ 19) rfl rfl fun ρ1 _ hρ1 => by
      have ht := fw_takeSkippedFromListE (Γ := tTop :: Γ) ctx (.snd (.snd (.snd .v0))) (.snd (.fst .v0)) ρ1 hρ1 (Bmks := 0) (Bctr := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      exact ⟨ht.1, ht.2.1, ht.2.2⟩) ?_
  refine ok_caseOptE_none (a := .prod BV256 U32) ctx _ _ (Qa := fun _ _ => True) (Be := 0) (Bbody := 5 * 2 ^ 19) (ok_triv_opt ctx _)
    (ok_pureE ctx _ rfl rfl fun ρ3 h3 hρ3 => by
      have hrcs_sat := h3.1.1.2.2.1; have hrem := h3.1.2
      rcases ρ3 with _ | ⟨vkey, _ | ⟨vskip, _ | ⟨vtop, ρ0⟩⟩⟩; dsimp only [envHd_cons, envTl_cons] at hrcs_sat hrem
      let Γ3 : List (Ty eSig) := .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32 :: tSkip :: tTop :: Γ
      have hr := fw_replaceFirstChain5E (Γ := Γ3) ctx (.fst (.snd .v2)) (.fst (.fst .v2))
        (.pair (.fst (.fst .v2)) (.pair (.some (.fst (.snd (.snd .v2)))) (.snd .v1))) (.cons vkey (.cons vskip (.cons vtop ρ0))) hρ3
        (Brcs := 0) (Bth := 0) (Bnew := 0) ⟨trivial, le_rfl, hrcs_sat.2⟩ ⟨trivial, le_rfl⟩ ⟨⟨trivial, trivial, trivial⟩, le_rfl, sat_drRc_of_len _ hrem⟩
      exact ⟨⟨trivial, hr.1⟩, le_trans (Nat.add_le_add_left hr.2.1 0) (by decide), fun _ hp => by cases hp; exact hr.2.2⟩)

theorem ok_drRecvAfterAdvE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr eOps Γ CryptoVerification.E2E.Costed.PK)
    (rcs1E : Expr eOps Γ (.list CryptoVerification.E2E.Costed.drRecvChainT)) (advPairE : Expr eOps Γ (drChainActiveT ℓ))
    {Bth Brcs Badv : ℕ}
    (hth : CtxOK ctx P (.ret (lExprDr theirE)) (fun _ _ => True) Bth)
    (hrcs : CtxOK ctx P (.ret (lExprDr rcs1E)) (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) rcs) Brcs)
    (hadv : CtxOK ctx P (.ret (lExprDr advPairE)) (fun _ p => p.2.length ≤ 2000) Badv) :
    CtxOK ctx P (.ret (lExprDr (drRecvAfterAdvE theirE rcs1E advPairE)))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) p.2) (Bth + Brcs + Badv + 2 ^ 24) := by
  let tTop : Ty eSig := .prod CryptoVerification.E2E.Costed.PK (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ))
  unfold drRecvAfterAdvE; dsimp only [lExprDr, liftExpr]
  refine ok_letE (Bb := 2 ^ 21 + 5 * 2 ^ 19) ctx _ _ (ok_pairE ctx _ _ hth (ok_pairE ctx _ _ hrcs hadv)) ?_
  refine ok_caseOptE_none (a := .prod (.prod BV256 U32) BV256) ctx _ _ (Qa := fun _ _ => True) (Be := 2 ^ 21) (Bbody := 5 * 2 ^ 19)
    (ok_postQ ctx (ok_chainStep ctx _ (Ba := 0) (ok_trivT ctx _)) fun _ y _ _ => by cases y <;> trivial)
    (ok_pureE ctx _ rfl rfl fun ρ2 ⟨⟨_, _, hrcs_sat, hmks⟩, _⟩ hρ2 => by
      rcases ρ2 with _ | ⟨vstep, _ | ⟨vtop, ρ0⟩⟩; dsimp only [envHd_cons, envTl_cons] at hrcs_sat hmks
      let Γ2 : List (Ty eSig) := .prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32) CryptoVerification.E2E.Costed.BV256 :: tTop :: Γ
      have hr := fw_replaceFirstChain5E (Γ := Γ2) ctx (.fst (.snd .v1)) (.fst .v1)
        (.pair (.fst .v1) (.pair (.some (.fst .v0)) (.snd (.snd (.snd .v1))))) (.cons vstep (.cons vtop ρ0)) hρ2
        (Brcs := 0) (Bth := 0) (Bnew := 0) ⟨trivial, le_rfl, hrcs_sat.2⟩ ⟨trivial, le_rfl⟩ ⟨⟨trivial, trivial, trivial⟩, le_rfl, sat_drRc_of_len _ hmks⟩
      exact ⟨⟨⟨trivial, trivial⟩, hr.1⟩, le_trans (Nat.add_le_add_left hr.2.1 0) (by decide), fun _ hp => by cases hp; exact hr.2.2⟩)

theorem ok_drRecvConsumeC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr eOps Γ CryptoVerification.E2E.Costed.PK) (msgCtrE : Expr eOps Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr eOps Γ (.list CryptoVerification.E2E.Costed.drRecvChainT)) (activeE : Expr eOps Γ (drChainActiveT ℓ))
    {Bth Bctr Brcs Bact : ℕ}
    (hth : CtxOK ctx P (.ret (lExprDr theirE)) (fun _ _ => True) Bth)
    (hctr : CtxOK ctx P (.ret (lExprDr msgCtrE)) (fun _ _ => True) Bctr)
    (hrcs : CtxOK ctx P (.ret (lExprDr rcs1E)) (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) rcs) Brcs)
    (hact : CtxOK ctx P (.ret (lExprDr activeE)) (fun _ act => act.2.length ≤ 2000) Bact) :
    CtxOK ctx P (L.lift (drRecvConsumeC I_e theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) p.2) (Bth + Bctr + Brcs + Bact + 2 ^ 36 + 2 ^ 32) := by
  have hf25000 := fitsW_of_lt64 ctx.hw64 (by decide : 25000 < 2 ^ 64)
  let tTop : Ty eSig := .prod (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.U32) (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ))
  unfold drRecvConsumeC; rw [L.bind_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq]
  refine ok_bind (Bk := 2 ^ 19 + (2 * 2 ^ 19 + (2 ^ 36 + 2 ^ 24))) ctx (ok_pairE ctx _ _ (ok_pairE ctx _ _ hth hctr) (ok_pairE ctx _ _ hrcs hact)) ?_
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True) (Bb := 2 ^ 19) (Bbody := 2 * 2 ^ 19 + (2 ^ 36 + 2 ^ 24))
    (ok_monoB ctx (ok_scalarOp ctx .u32Lt rfl _ (Qa := fun _ _ => True) (ok_trivT ctx _) fun _ _ _ _ => ite_bool_prop _ (fun _ => trivial) (fun _ => trivial)))
    (ok_monoB ctx (ok_drRecvTakeSkippedE (Γ := tTop :: Γ) ctx (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0))
      (Bth := 0) (Bctr := 0) (Brcs := 0) (Bact := 0) (ok_trivT ctx _) (ok_trivT ctx _)
      (ok_trivE ctx _ rfl fun ρ1 h1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact h1.1.2.2.1) (ok_trivT ctx _)))
    (ok_ite ctx _ (.ret .none) _ (Pt_true := fun _ => True) (Pf_false := fun _ => True) (Bb := 2 * 2 ^ 19) (Bbody := 2 ^ 36 + 2 ^ 24)
      (ok_pureE ctx _ rfl rfl fun ρ1 _ hρ1 => by
        have hs := fw_scalarPureOp ctx .u32Sub rfl (.pair (.snd (.fst (.var .zero))) (.snd (.fst (.snd (.snd (.var .zero)))))) ρ1 hρ1 ⟨trivial, trivial⟩
        have ht := fw_scalarPureOp ctx .u32ToNat rfl _ ρ1 hρ1 hs.1
        exact ⟨⟨hf25000, ht.1⟩, le_trans (Nat.add_le_add_left (le_trans ht.2 (Nat.add_le_add_right hs.2 _)) 0) (by dsimp only [exprWork]; decide),
          ite_bool_prop _ (fun _ => trivial) (fun _ => trivial)⟩)
      (ok_noneE ctx fun _ _ _ h => nomatch h)
      (ok_bind (Bk := 2 ^ 24) ctx
        (ok_advanceSingleChainC (Γ := tTop :: Γ) ctx L (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))) (.snd (.fst .v0))
          (Bck := 0) (Bmks := 0) (Bctr := 0) (ok_trivT ctx _)
          (ok_trivE ctx _ rfl fun ρ1 h1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact h1.1.1.2.2.2) (ok_trivT ctx _))
        (ok_caseOpt_none (a := .prod (.prod BV256 U32) (.list (.prod BV256 U32))) ctx (.var .zero) _
          (Qa := fun _ adv => adv.2.length ≤ 2000) (Be := 0) (Bbody := 2 ^ 24)
          (ok_trivE ctx _ rfl fun ρ2 ⟨_, hadv0⟩ _ => by
            rcases ρ2 with _ | ⟨z, _⟩; dsimp only [Expr.eval, env_get_zero, envHd_cons] at *
            cases z with | none => exact trivial | some p => exact hadv0 p rfl)
          (ok_monoB ctx (ok_drRecvAfterAdvE (Γ := drChainActiveT ℓ :: .opt (drChainActiveT ℓ) :: tTop :: Γ) ctx (.fst (.fst .v2)) (.fst (.snd .v2)) .v0
            (Bth := 0) (Brcs := 0) (Badv := 0) (ok_trivT ctx _)
            (ok_trivE ctx _ rfl fun ρ3 h3 _ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h3.1.1.1.1.2.2.1)
            (ok_trivE ctx _ rfl fun ρ3 ⟨_, h⟩ _ => by rcases ρ3 with _ | ⟨_, _⟩; exact h))))))

theorem ok_drRecvFinishE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax W_c : ℕ} (hep144 : epMax + 1 ≤ 2 ^ 144) {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (cE : Expr eOps Γ (CryptoVerification.E2E.Costed.B 32)) (partsE : Expr eOps Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (remIdE : Expr eOps Γ CryptoVerification.E2E.Costed.IdKey) (msgCtrE : Expr eOps Γ CryptoVerification.E2E.Costed.U32)
    (msgCtE : Expr eOps Γ (CryptoVerification.E2E.Costed.B 32)) (midE : Expr eOps Γ (drRatchetMidT ℓ))
    (consOutE : Expr eOps Γ (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32) (.list CryptoVerification.E2E.Costed.drRecvChainT)))
    (pqOutE : Expr eOps Γ (.prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256)))
    {Bc Bp Brem Bctr Bct Bmid Bcons Bpq : ℕ}
    (hc : CtxOK ctx P (.ret (lExprDr cE)) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ W_c) Bc)
    (hp : CtxOK ctx P (.ret (lExprDr partsE)) (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) p) Bp)
    (hrem : CtxOK ctx P (.ret (lExprDr remIdE)) (fun _ _ => True) Brem)
    (hctr : CtxOK ctx P (.ret (lExprDr msgCtrE)) (fun _ _ => True) Bctr)
    (hct : CtxOK ctx P (.ret (lExprDr msgCtE)) (fun _ ct => (aEnc ℓ Pt (.bytes 32) ct).length ≤ W_c) Bct)
    (hmid : CtxOK ctx P (.ret (lExprDr midE)) (fun _ m => DrMidWF ℓ Pt (epMax + 1) m) Bmid)
    (hcons : CtxOK ctx P (.ret (lExprDr consOutE)) (fun _ co => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) co.2) Bcons)
    (hpq : CtxOK ctx P (.ret (lExprDr pqOutE)) (fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq.1) Bpq) :
    CtxOK ctx P (.ret (lExprDr (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE)))
      (fun _ y => ∀ v, y = some v → GhostSnapTightW ℓ Pt (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc + Bp + Brem + Bctr + Bct + Bmid + Bcons + Bpq + 194 * W_c + 4096 * ℓ + 2 ^ 33) := by
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  let tTop : Ty eSig := .prod (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.ghostPartsT)
    (.prod (.prod CryptoVerification.E2E.Costed.IdKey (.prod CryptoVerification.E2E.Costed.U32 (CryptoVerification.E2E.Costed.B 32)))
      (.prod (drRatchetMidT ℓ) (.prod (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)
        (.list CryptoVerification.E2E.Costed.drRecvChainT)) (.prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256)))))
  let Γ1 : List (Ty eSig) := .prod CryptoVerification.E2E.Costed.BV256 (.prod CryptoVerification.E2E.Costed.BV256 (.prod CryptoVerification.E2E.Costed.BV128 CryptoVerification.E2E.Costed.U32)) :: tTop :: Γ
  unfold drRecvFinishE; dsimp only [lExprDr, liftExpr]
  refine ok_letE (Bb := 2 ^ 21 + ((97 * W_c + 2 ^ 22) + ((97 * W_c + 4096 * ℓ + 2 ^ 29) + (2 ^ 32 + 2 ^ 20)))) ctx _ _
    (ok_pairE ctx _ _ (ok_pairE ctx _ _ hc hp) (ok_pairE ctx _ _ (ok_pairE ctx _ _ hrem (ok_pairE ctx _ _ hctr hct)) (ok_pairE ctx _ _ hmid (ok_pairE ctx _ _ hcons hpq)))) ?_
  refine ok_letE (Bb := (97 * W_c + 2 ^ 22) + ((97 * W_c + 4096 * ℓ + 2 ^ 29) + (2 ^ 32 + 2 ^ 20))) ctx _ _ (ok_deriveMsgKeys ctx _ (Ba := 0) (ok_trivT ctx _)) ?_
  refine ok_iteE ctx _ _ .none (Bb := 97 * W_c + 2 ^ 22) (Bbody := (97 * W_c + 4096 * ℓ + 2 ^ 29) + (2 ^ 32 + 2 ^ 20)) ?_ ?_ (ok_noneE ctx fun _ _ _ h => nomatch h)
  · refine ok_monoB ctx (ok_signalMsgVerifyMac (W_c := W_c) ctx _ (Ba := 2 ^ 19) ?_)
    refine ok_postQ (B := 0 + ((0 + 2 ^ 19) + 0)) (B' := 2 ^ 19)
      (Q := fun _ (v : Bytes × Option Bytes × IdentityKey × IdentityKey × BitVec 256) =>
        (aEnc ℓ Pt (.bytes 32) v.1).length ≤ W_c ∧ Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) v.2.1 ∧ True)
      ctx ?_ (fun _ _ _ ⟨hc_v, had_v, _⟩ => ⟨hc_v, had_v⟩)
    dsimp only [liftExpr]
    refine ok_pairE (a := B 32) (b := .prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256)))
      (Qa := fun _ x => (aEnc ℓ Pt (.bytes 32) x).length ≤ W_c)
      (Qb := fun _ p2 => Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) p2.1 ∧ True) ctx _ _ ?_ ?_
    · exact ok_trivE ctx _ (B := 0) rfl fun ρ1 h1 _ => by rcases ρ1 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h1.1.2.1.1
    · refine ok_pairE (a := .opt (B 32)) (b := .prod IdKey (.prod IdKey BV256))
        (Qa := fun _ x => Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) x) (Qb := fun _ _ => True) ctx _ _ ?_ ?_
      · exact ok_expectedAddrsE (Γ := Γ1) ctx (gpIsB (.snd (.fst .v1))) (Bb := 0) (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl))
      · exact ok_trivT ctx _
  refine ok_caseOptE_none (a := PlainT) ctx _ _ (Qa := fun _ _ => True) (Be := 97 * W_c + 4096 * ℓ + 2 ^ 29) (Bbody := 2 ^ 32 + 2 ^ 20)
    (ok_postQ ctx (ok_aes256CbcDec (W_c := W_c) ctx _ (Ba := 0)
      (ok_trivE ctx _ rfl fun ρ1 ⟨⟨_, _, ⟨_, _, hct0⟩, _⟩, _⟩ _ => by rcases ρ1 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hct0)) fun _ y _ _ => by cases y <;> trivial) ?_
  refine ok_postQ ctx (ok_someE ctx _ (ok_pairE (a := GhostStT) (b := .prod .nat (.prod .nat PlainT))
    (Qa := fun _ g => GhostSnapTightW ℓ Pt (epMax + 1) g)
    (Qb := fun _ r => r.1 ≤ epMax + 1 ∧ r.2.1 ≤ 2 ^ 32) ctx _ _
    (ok_ghostStateJoin_tight ctx hep144 _ (Ba := 0) (ok_noOpE ctx _ (exprNoOp_liftExpr _ rfl) fun ρ2 ⟨⟨⟨_, ⟨_, hparts⟩, _, hmid0, hcons0, hpq0⟩, _⟩, _⟩ _ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨vtop, _⟩⟩⟩
      dsimp only [envHd_cons, envTl_cons] at hparts hmid0 hcons0 hpq0
      dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, liftExpr, Expr.v0, Expr.v2, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
      refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      exact ⟨hparts.1, hparts.2.1, hparts.2.2.1, hparts.2.2.2.1, sat_bv256_any _, sat_u32_any _, trivial, hmid0.2.1, hmid0.2.2.2,
        by cases vtop.2.2.1.2.2.1 with | none => exact trivial | some sc => exact sat_drSc_any sc, hcons0, hpq0⟩))
    (by
      dsimp only [lExprDr, liftExpr, Expr.v0, Expr.v2,
        Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
      exact ok_pureE (t := .prod .nat (.prod .nat PlainT)) (Q := fun _ r => r.1 ≤ epMax + 1 ∧ r.2.1 ≤ 2 ^ 32) (B := 2 ^ 20) ctx _ rfl rfl fun ρ2 ⟨⟨⟨_, _, _, hmid0, _⟩, _⟩, _⟩ hρ2 => by
        rcases ρ2 with _ | ⟨vpt, _ | ⟨vmks, _ | ⟨vtop, ρ0⟩⟩⟩; dsimp only [envHd_cons, envTl_cons] at hmid0
        have hton := fw_scalarPureOp ctx .u32ToNat rfl (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero))))))) (.cons vpt (.cons vmks (.cons vtop ρ0))) hρ2 trivial
        have hctr_lt : vtop.2.1.2.1.toNat < 2 ^ 32 := vtop.2.1.2.1.isLt
        have hf_idx : Fits w (vtop.2.1.2.1.toNat + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
        refine ⟨⟨trivial, ⟨hton.1, hf1, hf_idx⟩, trivial⟩,
          le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hton.2 0) 0) 0) (by dsimp only [exprWork]; decide), ?_⟩
        change vtop.2.2.1.2.2.2.2.2.1 ≤ epMax + 1 ∧ vtop.2.1.2.1.toNat + 1 ≤ 2 ^ 32
        exact ⟨hmid0.2.2.1, by omega⟩)))
    fun _ _ _ ⟨_, hv, hg_ok, hrest⟩ _ hw0 => by rw [hv] at hw0; cases hw0; exact ⟨hg_ok, hrest.1, hrest.2⟩

/-- `ctx.OK` for `drReceiveC` at `spqrDslHooks` (`≤ Be + 330 * W_c + 8192 * ℓ + 8 * 2 ^ 36`). -/
theorem ok_drReceiveC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax W_c : ℕ} (hepFit1 : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144) (hWFit : Fits w (16 * w * (W_c + 64)))
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.GhostStT (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)))
    {Be : ℕ} (he : ctx.OK P (.ret (liftExpr e)) (fun _ x => GhostSnapTightW ℓ Pt epMax x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ W_c) Be) :
    ctx.OK P (L.lift (drReceiveC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) I_e e))
      (fun _ y => ∀ v, y = some v → GhostSnapTightW ℓ Pt (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Be + 330 * W_c + 8192 * ℓ + 8 * 2 ^ 36) := by
  have hepFit : Fits w epMax := lt_of_le_of_lt (Nat.le_succ epMax) hepFit1
  have hep144_0 : epMax ≤ 2 ^ 144 := (Nat.le_succ epMax).trans hep144
  unfold drReceiveC spqrDslHooks; dsimp only
  rw [L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let tIn : Ty eSig := .prod CryptoVerification.E2E.Costed.GhostStT (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)
  let tPreE : Ty eSig := .prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.IdKey (drRecvMsgT ℓ))
  let tSetE : Ty eSig := .prod (drRatchetMidT ℓ) (drChainActiveT ℓ)
  let tConsE : Ty eSig := .prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32) (.list CryptoVerification.E2E.Costed.drRecvChainT)
  let tPqE : Ty eSig := .prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256)
  refine ok_bind (Bk := 330 * W_c + 8192 * ℓ + 8 * 2 ^ 36) ctx he ?_
  refine ok_caseOpt_none (a := liftTy (Pt := Pt) tPreE) ctx (lExprDr (Γ := tIn :: Γ) (drRecvPreE (.fst .v0) (.fst (.snd .v0)))) _
    (Qa := fun _ pre => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) pre.1 ∧ (aEnc ℓ Pt (.bytes 32) pre.2.2.2.2.1).length ≤ W_c ∧ (aEnc ℓ Pt (.bytes 32) pre.2.2.2.2.2).length ≤ W_c)
    (Be := 25 * W_c + 64 * ℓ + 2 ^ 34) (Bbody := 304 * W_c + 4096 * ℓ + 7 * 2 ^ 36 + 2 ^ 35 + 2 ^ 34)
    (ok_postQ ctx (ok_drRecvPreE (Γ := tIn :: Γ) ctx hepFit hep144_0 hWFit (.fst .v0) (.fst (.snd .v0)) (Bg := 0) (Bc := 0)
        (ok_trivE ctx _ rfl fun ρ1 ⟨_, hg0, _⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hg0)
        (ok_trivE ctx _ rfl fun ρ1 ⟨_, _, hc0⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩; exact hc0))
      fun _ y _ hy => by cases y with | none => exact trivial | some v => exact hy v rfl) ?_
  refine ok_caseOpt_none (a := liftTy (Pt := Pt) tSetE) ctx (lExprDr (Γ := tPreE :: tIn :: Γ) (drRecvChainSetupE (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd .v1)))) _
    (Qa := fun _ s => DrMidWF ℓ Pt (epMax + 1) s.1 ∧ s.2.2.length ≤ 2000) (Be := 2 ^ 25) (Bbody := 304 * W_c + 4096 * ℓ + 7 * 2 ^ 36 + 2 ^ 35 + 2 ^ 33)
    (ok_postQ ctx (ok_drRecvChainSetupE (Γ := tPreE :: tIn :: Γ) ctx hepFit1 (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd .v1)) (Bp := 0) (Bth := 0) (Brc := 0)
        (ok_trivE ctx _ rfl fun ρ2 ⟨_, hp, _⟩ _ => by rcases ρ2 with _ | ⟨_, _⟩; exact hp) (ok_trivT ctx _) (ok_trivT ctx _))
      fun _ y _ hy => by cases y with | none => exact trivial | some v => exact hy v rfl) ?_
  refine ok_bind (Bk := 304 * W_c + 4096 * ℓ + 6 * 2 ^ 36 + 2 ^ 35 + 2 ^ 32) ctx
    (ok_drRecvConsumeC (Γ := tSetE :: tPreE :: tIn :: Γ) ctx L (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd .v0)
      (Bth := 0) (Bctr := 0) (Brcs := 0) (Bact := 0) (ok_trivT ctx _) (ok_trivT ctx _)
      (ok_trivE ctx _ rfl fun ρ3 ⟨_, hm, _⟩ _ => by rcases ρ3 with _ | ⟨_, _⟩; exact hm.1)
      (ok_trivE ctx _ rfl fun ρ3 ⟨_, _, ha⟩ _ => by rcases ρ3 with _ | ⟨_, _⟩; exact ha)) ?_
  refine ok_caseOpt_none (a := liftTy (Pt := Pt) tConsE) ctx (.var .zero) _
    (Qa := fun _ co => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) co.2) (Be := 0) (Bbody := 304 * W_c + 4096 * ℓ + 6 * 2 ^ 36 + 2 ^ 35 + 2 ^ 32)
    (ok_trivE ctx _ rfl fun ρ4 ⟨_, hco⟩ _ => by
      rcases ρ4 with _ | ⟨z, _⟩; dsimp only [Expr.eval, env_get_zero, envHd_cons] at *
      cases z with | none => exact trivial | some p => exact hco p rfl) ?_
  refine ok_bind (Bk := 194 * W_c + 4096 * ℓ + 2 ^ 34) ctx
    (ok_spqrRecvComp (W_msg := W_c) (Γ := tConsE :: drRecvConsumeOutT ℓ :: tSetE :: tPreE :: tIn :: Γ)
      ctx hWFit L (.pair (gpPqSt (.fst .v3)) (.snd (.snd (.snd (.snd (.snd .v3)))))) (Be := 0)
      (ok_trivE ctx _ rfl fun ρ5 ⟨⟨⟨⟨_, hp, _, hpqm⟩, _⟩, _⟩, _⟩ _ => by
        rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩; dsimp only [envHd_cons, envTl_cons] at hp hpqm
        exact ⟨le_trans hp.2.2.2.2.2.2.2.2.2.2.2.2 (by decide : 9 * 352000 + 1 ≤ 2 ^ 25), hpqm⟩)) ?_
  refine ok_caseOpt_none (a := liftTy (Pt := Pt) tPqE) ctx (.var .zero) _
    (Qa := fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq.1) (Be := 0) (Bbody := 194 * W_c + 4096 * ℓ + 2 ^ 34)
    (ok_trivE ctx _ rfl fun ρ6 ⟨_, hpq⟩ _ => by
      rcases ρ6 with _ | ⟨z, _⟩; dsimp only [Expr.eval, env_get_zero, envHd_cons] at *
      cases z with | none => exact trivial | some _ => exact hpq.1)
    (ok_monoB ctx (ok_drRecvFinishE (W_c := W_c) (Γ := tPqE :: .opt tPqE :: tConsE :: drRecvConsumeOutT ℓ :: tSetE :: tPreE :: tIn :: Γ) ctx hep144
      (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) .v2 .v0
      (Bc := 0) (Bp := 0) (Brem := 0) (Bctr := 0) (Bct := 0) (Bmid := 0) (Bcons := 0) (Bpq := 0)
      (ok_trivE ctx _ rfl fun ρ7 ⟨⟨⟨⟨⟨⟨⟨_, _, h⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩⟩⟩⟩⟩; exact h)
      (ok_trivE ctx _ rfl fun ρ7 ⟨⟨⟨⟨⟨⟨_, h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩; exact h)
      (ok_trivT ctx _) (ok_trivT ctx _)
      (ok_trivE ctx _ rfl fun ρ7 ⟨⟨⟨⟨⟨⟨_, _, h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩; exact h)
      (ok_trivE ctx _ rfl fun ρ7 ⟨⟨⟨⟨⟨_, h, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact h)
      (ok_trivE ctx _ rfl fun ρ7 ⟨⟨⟨_, h⟩, _⟩, _⟩ _ => by rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h)
      (ok_trivE ctx _ rfl fun ρ7 ⟨_, h⟩ _ => by rcases ρ7 with _ | ⟨_, _⟩; exact h)))

/-- `ctx.OK` for closed `drReceiveAtomicC (withAtomicSmp ctx.I₀) inpE`. -/
theorem ok_drReceiveAtomicC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax W_c : ℕ} (hepFit1 : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144) (hWFit : Fits w (16 * w * (W_c + 64)))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (inpE : Expr AOps Γ (.prod GhostStT (.prod (B 32) BV256))) {Be : ℕ}
    (hinp : ctx.OK P (.ret inpE) (fun _ x => GhostSnapTightW ℓ Pt epMax x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ W_c) Be) :
    ctx.OK P (drReceiveAtomicC (withAtomicSmp ctx.I₀) inpE)
      (fun _ y => ∀ v, y = some v → GhostSnapTightW ℓ Pt (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Be + 330 * W_c + 8192 * ℓ + 8 * 2 ^ 36) :=
  ok_bind (Bk := 0 + 330 * W_c + 8192 * ℓ + 8 * 2 ^ 36) ctx hinp (ctx.ok_wk1Comp (b := drRecvAtomicOutT ℓ Pt)
    (P := fun (x : (Ty.prod GhostStT (.prod (B 32) BV256) : Ty ASig).denote) =>
      GhostSnapTightW ℓ Pt epMax x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ W_c)
    (Q := fun _ y => ∀ v, y = some v → GhostSnapTightW ℓ Pt (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32) _
    (ok_drReceiveC ctx hepFit1 hep144 hWFit (emptyE2ECompLift (withAtomicSmp ctx.I₀))
      (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)])
      .v0 (Be := 0) (ok_trivE ctx (.var .zero) rfl fun ρ₀ hx _ => by rcases ρ₀ with _ | ⟨_, _⟩; exact hx))
    (fun _ ⟨_, hx⟩ => hx) (fun _ _ _ hy => hy))

/-! ### §3E. `SpkLeakRedRInDefs` -/

theorem ok_senderKeyPtAtomicE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_c : ℕ} (hWFit : Fits w (16 * w * (W_c + 64))) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (cE : Expr AOps Γ (B 32)) {Bc : ℕ}
    (hc : CtxOK ctx P (.ret cE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ W_c) Bc) :
    CtxOK ctx P (.ret (senderKeyPtAtomicE cE)) (fun _ _ => True) (Bc + 25 * W_c + 64 * ℓ + 2 ^ 23) := by
  unfold senderKeyPtAtomicE sPureOp sCurveOp sPtDecOp sGroupOp
  exact ok_caseOptE_none (a := signalParsedT) ctx _ _ (Qa := fun _ _ => True) (Be := Bc + 25 * W_c + 64 * ℓ + 2 ^ 17) (Bbody := 3 * 2 ^ 21)
    (ok_postQ ctx (ok_signalMsgParse ctx hWFit cE hc) fun _ y _ _ => by cases y <;> trivial)
    (ok_letE (Ba := 0) (Bb := 3 * 2 ^ 21) ctx _ _ (ok_trivT ctx _)
      (ok_iteE ctx _ _ .none (Bb := 2 ^ 21) (Bbody := 2 * 2 ^ 21) (ok_monoB ctx (ok_decEncCheck ctx _ (Ba := 0) (ok_trivT ctx _)))
        (ok_caseOptE_none (a := PtT) ctx _ _ (Qa := fun _ _ => True) (Be := 2 ^ 21) (Bbody := 2 ^ 21)
          (ok_postQ ctx (ok_ptDecPk ctx _ (Ba := 0) (ok_trivT ctx _)) fun _ y _ _ => by cases y <;> trivial)
          (ok_iteE ctx _ .none _ (Bb := 2 ^ 21) (Bbody := 0) (ok_monoB ctx (ok_ptIsZero ctx _ (Ba := 0) (ok_trivT ctx _)))
            (ok_noneE ctx fun _ _ => trivial) (ok_trivT ctx _)))
        (ok_noneE ctx fun _ _ => trivial)))

theorem ok_prepRecvB0StateAtomicE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hep1 : 1 ≤ epMax) (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PK (.prod BV256 BV256)))) {Be : ℕ}
    (hinp : CtxOK ctx P (.ret inpE) (fun _ x => GhostSnapTightW ℓ Pt epMax x.1) Be) :
    CtxOK ctx P (.ret (prepRecvB0StateAtomicE inpE)) (fun _ y => ∀ g, y = some g → GhostSnapTightW ℓ Pt epMax g) (Be + 2 ^ 34) := by
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  unfold prepRecvB0StateAtomicE sPureOp sGroupOp sSymOp
  refine ok_letE (Bb := 2 ^ 33 + 3 * 2 ^ 21 + (2 ^ 32 + 3 * 2 ^ 19)) ctx inpE _ hinp ?_
  refine ok_letE (Bb := 3 * 2 ^ 21 + (2 ^ 32 + 3 * 2 ^ 19)) ctx _ _
    (ok_ghostStateSplit_tight ctx hepFit hep144 _ (Ba := 0) (ok_trivE ctx _ rfl fun ρ1 ⟨_, hg0⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hg0)) ?_
  refine ok_letE (Bb := 2 * 2 ^ 21 + (2 ^ 32 + 3 * 2 ^ 19)) ctx _ _ (ok_rootExpandPrg ctx _ (Ba := 0) (ok_trivT ctx _)) ?_
  refine ok_letE (Bb := 2 ^ 21 + (2 ^ 32 + 3 * 2 ^ 19)) ctx _ _ (ok_sessionKeyPairGen ctx _ (Ba := 0) (ok_trivT ctx _)) ?_
  refine ok_caseOptE_none (a := .prod BV256 BV256) ctx _ _ (Qa := fun _ _ => True) (Be := 2 ^ 21) (Bbody := 2 ^ 32 + 3 * 2 ^ 19)
    (ok_postQ ctx (ok_sessionRootCreateChain ctx _ (Ba := 0) (ok_trivT ctx _)) fun _ y _ _ => by cases y <;> trivial)
    (ok_postQ ctx (ok_someE ctx _ (ok_ghostStateJoin_tight ctx hep144 _ (Ba := 3 * 2 ^ 19)
      (ok_pureE ctx _ rfl rfl fun ρ5 ⟨⟨⟨⟨_, hparts⟩, _⟩, _⟩, _⟩ hρ5 => by
        rcases ρ5 with _ | ⟨vp2, _ | ⟨vkp, _ | ⟨vprg, _ | ⟨vparts, _ | ⟨vinp, ρ0⟩⟩⟩⟩⟩
        dsimp only [envHd_cons, envTl_cons] at hparts
        have h0 := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit (.cons vp2 (.cons vkp (.cons vprg (.cons vparts (.cons vinp ρ0))))) hρ5 trivial
        have h0w := h0.2; dsimp only [exprWork] at h0w; dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
        refine ⟨⟨trivial, trivial, trivial, trivial, trivial, h0.1, trivial, hf1, ⟨hf1, trivial, hf1⟩, ⟨trivial, trivial, h0.1⟩,
          ⟨⟨trivial, ⟨trivial, h0.1⟩, trivial⟩, trivial, hf1⟩, trivial⟩, by dsimp only [exprWork]; omega, ?_⟩
        dsimp only [Expr.eval, env_get_zero, env_get_succ]
        exact ⟨hparts.1, hparts.2.1, hparts.2.2.1, hparts.2.2.2.1, sat_bv256_any _, sat_u32_any _, trivial, hep1,
          ⟨(by decide : 1 ≤ 5), fun e he => by rcases List.mem_cons.mp he with rfl | h; exact hep1; exact nomatch h⟩, sat_drSc_any _,
          ⟨(by decide : 1 ≤ 5), fun rc hrc => by rcases List.mem_cons.mp hrc with rfl | h; exact sat_drRc_of_len _ (by simp); exact nomatch h⟩,
          hparts.2.2.2.2.2.2.2.2.2.2.2⟩)))
      fun _ _ _ ⟨_, hg', hgw⟩ _ h => by rw [hg'] at h; exact (Option.some.inj h) ▸ hgw)

/-- `SessOK` for `receiveSpkAtomicC` under `spkPtPrfLiftCtx`. -/
theorem ok_receiveSpkAtomicC
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {epMax W_c : ℕ} (hep1 : 1 ≤ epMax) (hepFit1 : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144) (hWFit : Fits w (16 * w * (W_c + 64)))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) {Bs Bg Bc Brc : ℕ}
    (hs : (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK P (.ret sE) (fun _ _ => True) Bs)
    (hg : (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK P (.ret gE) (fun _ g => GhostSnapTightW ℓ Pt epMax g) Bg)
    (hc : (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK P (.ret cE) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ W_c) Bc)
    (hrc : (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK P (.ret rcE) (fun _ _ => True) Brc) :
    (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK P (receiveSpkAtomicC sE gE cE rcE)
      (fun _ y => ∀ v, y = some v → GhostSnapTightW ℓ Pt (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bs + Bg + Bc + Brc + 360 * W_c + 16384 * ℓ + 9 * 2 ^ 36) := by
  let ctx := spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hepFit : Fits w epMax := lt_of_le_of_lt (Nat.le_succ epMax) hepFit1
  have hep144_0 : epMax ≤ 2 ^ 144 := (Nat.le_succ epMax).trans hep144
  have hf0 := fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64)
  unfold receiveSpkAtomicC; change CtxOK ctx _ _ _ _
  refine ok_bind (Bk := 2 ^ 34 + (355 * W_c + 8256 * ℓ + 8 * 2 ^ 36 + 2 ^ 35)) ctx
    (ok_pairE ctx _ _ hs (ok_pairE ctx _ _ hg (ok_pairE ctx _ _ hc hrc))) ?_
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 2 ^ 34) (Bbody := 355 * W_c + 8256 * ℓ + 8 * 2 ^ 36 + 2 ^ 35)
    (ok_pureE ctx _ rfl rfl fun ρ1 h1 _ => by
      have hg0 := h1.2.2.1; rcases ρ1 with _ | ⟨⟨vs, vg, vc, vrc⟩, ρ0⟩; dsimp only [envHd_cons, envTl_cons] at hg0
      obtain ⟨hio, hfio⟩ := ghostSnapWFW_ioW_split (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 hep144_0 hg0.1
      have hvparts := ghostSnapWFW_valFitsW_parts (ℓ := ℓ) (Pt := Pt) ctx.hw64 hepFit hg0.1
      have hws := exprWork_sessPureOp_le ctx .ghostStateSplit (.fst (.snd (.var .zero)))
        (.cons (t := .prod BV256 (.prod GhostStT (.prod (B 32) BV256))) (vs, (vg, (vc, vrc))) ρ0)
      have hcost : AtomicPureOp.cost ℓ .ghostStateSplit = 16 := rfl
      dsimp only [sPureOp, Expr.v0, exprWork, Expr.eval, env_get_zero] at hws ⊢; rw [hcost] at hws
      exact ⟨⟨⟨trivial, hvparts, hfio⟩, ⟨trivial, hvparts, hfio⟩, hf0⟩, by omega, ite_bool_prop _ (fun _ => trivial) (fun _ => trivial)⟩)
    (ok_caseOpt_none (a := .prod PK PtT) ctx _ _ (Qa := fun _ _ => True)
      (Be := 25 * W_c + 64 * ℓ + 2 ^ 23) (Bbody := 2 ^ 27 + (2 ^ 34 + (330 * W_c + 8192 * ℓ + 8 * 2 ^ 36)))
      (ok_postQ ctx (ok_senderKeyPtAtomicE ctx hWFit _ (Bc := 0) (ok_trivE ctx _ rfl fun ρ1 h1 _ => by rcases ρ1 with _ | ⟨⟨_, _, _, _⟩, _⟩; exact h1.1.2.2.2.1))
        fun _ y _ _ => by cases y <;> trivial)
      (ok_bind (Bk := 2 ^ 34 + (330 * W_c + 8192 * ℓ + 8 * 2 ^ 36)) ctx
        (spkPtPrfLiftCtx_ok_ptPrfQuery hLaw hWin hPt768 hCapFit _ (ok_ptDh ctx _ (Ba := 0) (ok_trivT ctx _)))
        (ok_caseOpt_none (a := GhostStT) ctx _ _ (Qa := fun _ g' => GhostSnapTightW ℓ Pt epMax g')
          (Be := 2 ^ 34) (Bbody := 330 * W_c + 8192 * ℓ + 8 * 2 ^ 36)
          (ok_postQ ctx (ok_prepRecvB0StateAtomicE ctx hep1 hepFit hep144_0 _ (Be := 0)
              (ok_trivE ctx _ rfl fun ρ3 h3 _ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩; exact h3.1.1.1.2.2.1))
            fun _ y _ hy => by cases y with | none => exact trivial | some g' => exact hy g' rfl)
          (ok_monoB ctx (ok_drReceiveAtomicC ctx hepFit1 hep144 hWFit _ (Be := 0)
            (ok_trivE ctx _ rfl fun ρ4 h4 _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩⟩; exact ⟨h4.2, h4.1.1.1.1.2.2.2.1⟩))))))
    (ok_monoB ctx (ok_drReceiveAtomicC ctx hepFit1 hep144 hWFit _ (Be := 0)
      (ok_trivE ctx _ rfl fun ρ1 h1 _ => by rcases ρ1 with _ | ⟨⟨_, _, _, _⟩, _⟩; exact ⟨h1.1.2.2.1, h1.1.2.2.2.1⟩)))

/-! ### §3F. Initial `GhostState` Constructors -/

theorem ok_idKeyLitE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (ik : IdentityKey) :
    CtxOK ctx P (.ret (lExprDr (Γ := Γ) (idKeyLitE (C := C) (K := K) (decT := decT) (encT := encT) ik)))
      (fun _ _ => True) (2 ^ 20) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hlen : (toU8 ik.publicKey.bytes.toList).length = 32 := by simp [toU8]
  have hsc : SpkDrSimCombinators.isScalarPureOp (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) = true := by
    simp [SpkDrSimCombinators.isScalarPureOp, hlen]
  dsimp only [idKeyLitE, lExprDr, liftExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  exact ok_monoB ctx (ok_pureOp ctx .idKeyOfPbytes _ (Qa := fun _ x => x.length = 32) (Bp := 2 ^ 19)
    (ok_scalarOp ctx (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) hsc .unit (Qa := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => hlen)
    fun _ x _ hx _ => by
      have hw192 := ctx.hw192
      refine ⟨lt_of_lt_of_le (by dsimp only [opFitsK, atomicPureOps, Ops.ioW, AtomicPureOp.dom, AtomicPureOp.cod, Ty.io, AtomicSort.io, AtomicSort.blocks, PB, IdKey]; rw [hx]; omega) h2pow,
        by change (BitCodec.encode _).length < 2 ^ w; rw [encode_identityKey_len]; exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) h2pow,
        by dsimp only [atomicPureOps, Ops.ioW, AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod, Ty.io, AtomicSort.io, AtomicSort.blocks, PB, IdKey]; rw [hx]; omega, trivial⟩)

theorem ok_idKeyPairLitE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (idA idB : IdentityKey) :
    CtxOK ctx P (.ret (lExprDr (Γ := Γ) (idKeyPairLitE (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
      (fun _ _ => True) (2 ^ 21) :=
  ok_postQ ctx (ok_pairE ctx _ _ (ok_idKeyLitE ctx idA) (ok_idKeyLitE ctx idB)) fun _ _ _ _ => trivial

private theorem ok_someDrScInitE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (kpE : Expr AOps Γ (.prod PK BV256)) (ckE : Expr AOps Γ BV256)
    {Bkp Bck : ℕ} (hkp : CtxOK ctx P (.ret kpE) (fun _ _ => True) Bkp) (hck : CtxOK ctx P (.ret ckE) (fun _ _ => True) Bck) :
    CtxOK ctx P (.ret (.some (.pair kpE (.pair ckE (sessPureOp (.u32Lit 0#32) .unit)))))
      (fun _ sc? => Sat (aEnc ℓ Pt) (.opt drSenderChainT) (drScShp ℓ Pt) sc?) (Bkp + Bck + 2 ^ 19) :=
  ok_postQ ctx (ok_someE ctx _ (ok_pairE ctx kpE _ hkp
      (ok_pairE ctx ckE _ hck (ok_scalarOp ctx (.u32Lit 0#32) rfl .unit (Qa := fun _ _ => True) (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial))))
    fun _ _ _ ⟨sc, hsc, _⟩ => by subst hsc; exact sat_drSc_any sc

private theorem ok_drRcSingletonInitE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (pkE : Expr AOps Γ PK) (ckE : Expr AOps Γ BV256)
    {Bpk Bck : ℕ} (hpk : CtxOK ctx P (.ret pkE) (fun _ _ => True) Bpk) (hck : CtxOK ctx P (.ret ckE) (fun _ _ => True) Bck) :
    CtxOK ctx P (.ret (.cons (.pair pkE (.pair (.some (.pair ckE (sessPureOp (.u32Lit 0#32) .unit))) .nil)) .nil))
      (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) rcs) (Bpk + Bck + 2 ^ 19) :=
  ok_postQ ctx (ok_consE (K_len := 0) ctx (by decide) _ .nil
      (Qx := fun _ rc => Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc)
      (Ql := fun _ ys => ys = [])
      (ok_postQ (B' := Bpk + Bck + 2 ^ 19) ctx (ok_pairE ctx pkE _ hpk (ok_pairE ctx _ .nil
        (ok_someE ctx _ (ok_pairE ctx ckE _ hck
          (ok_scalarOp ctx (.u32Lit 0#32) rfl .unit (Qa := fun _ _ => True) (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial)))
        (ok_pureE (Q := fun _ ys => ys = []) (B := 0) ctx .nil rfl rfl fun _ _ _ => ⟨trivial, le_rfl, rfl⟩)))
        fun _ rc _ ⟨_, _, hnil⟩ => sat_drRc_of_len rc (by rw [hnil]; exact Nat.zero_le _))
      (ok_pureE (B := 0) ctx .nil rfl rfl fun _ _ _ => ⟨trivial, le_rfl, ⟨le_rfl, rfl⟩⟩))
    fun _ _ _ ⟨hlen, _, _, hrfl, hrc0, hys⟩ => ⟨show _ ≤ 5 from Nat.le_trans hlen (by decide), fun _ hrc => by subst hrfl hys; rcases List.mem_cons.mp hrc with rfl | h; exact hrc0; exact nomatch h⟩

private theorem ok_consZeroCEps (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} {Γ : List (Ty ASig)} {P : Env Γ → Prop} :
    CtxOK ctx P (.ret (.cons (.nat 0) .nil : Expr AOps Γ (.list .nat)))
      (fun _ xs => Sat (aEnc ℓ Pt) (.list .nat) (5, epMax) xs) 0 :=
  ok_pureE ctx (.cons (.nat 0) .nil) rfl rfl fun _ _ _ =>
    ⟨⟨fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64), trivial, fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)⟩, le_rfl,
      (by decide : 1 ≤ 5), fun _ he => by rcases List.mem_cons.mp he with rfl | h; exact Nat.zero_le epMax; exact nomatch h⟩

private theorem ok_ghostJoinInitE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (isBE : Expr AOps Γ .bool) (locE : Expr AOps Γ IdKey) (remE : Expr AOps Γ (.opt IdKey))
    (rkE : Expr AOps Γ BV256) (pendE : Expr AOps Γ .bool) (cEpsE : Expr AOps Γ (.list .nat))
    (scE : Expr AOps Γ (.opt drSenderChainT)) (rcsE : Expr AOps Γ (.list drRecvChainT)) (pqE : Expr AOps Γ (B 32))
    {BcEps Bsc Brcs Bpq : ℕ}
    (hcEps : CtxOK ctx P (.ret cEpsE) (fun _ xs => Sat (aEnc ℓ Pt) (.list .nat) (5, epMax) xs) BcEps)
    (hsc : CtxOK ctx P (.ret scE) (fun _ sc? => Sat (aEnc ℓ Pt) (.opt drSenderChainT) (drScShp ℓ Pt) sc?) Bsc)
    (hrcs : CtxOK ctx P (.ret rcsE) (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) rcs) Brcs)
    (hpq : CtxOK ctx P (.ret pqE) (fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq) Bpq)
    (hisB : exprTrivFits isBE = true := by rfl) (hloc : exprTrivFits locE = true := by rfl)
    (hrem : exprTrivFits remE = true := by rfl) (hrk : exprTrivFits rkE = true := by rfl)
    (hpend : exprTrivFits pendE = true := by rfl) :
    CtxOK ctx P (.ret (sessPureOp .ghostStateJoin (.pair isBE (.pair (sessPureOp (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit)
      (.pair locE (.pair remE (.pair rkE (.pair (sessPureOp (.u32Lit 0#32) .unit) (.pair pendE (.pair (.nat 0) (.pair cEpsE (.pair scE (.pair rcsE pqE)))))))))))))
      (fun _ g => GhostSnapTightW ℓ Pt epMax g) (BcEps + Bsc + Brcs + Bpq + 2 ^ 33) :=
  ok_monoB ctx (ok_ghostStateJoin_tight ctx hep144 _
    (ok_pairE ctx isBE _ (ok_trivE ctx isBE (B := 0) hisB fun _ _ _ => trivial)
      (ok_pairE ctx _ _ (ok_scalarOp ctx (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) rfl .unit (Qa := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => sat_u32_any _)
        (ok_pairE ctx locE _ (ok_trivE ctx locE (B := 0) hloc fun _ _ _ => sat_idKey_any _)
          (ok_pairE ctx remE _ (ok_trivE ctx remE (B := 0) hrem fun _ _ _ => sat_optIdKey_any _)
            (ok_pairE ctx rkE _ (ok_trivE ctx rkE (B := 0) hrk fun _ _ _ => sat_bv256_any _)
              (ok_pairE ctx _ _ (ok_scalarOp ctx (.u32Lit 0#32) rfl .unit (Qa := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => sat_u32_any _)
                (ok_pairE ctx pendE _ (ok_trivE ctx pendE (B := 0) hpend fun _ _ _ => trivial)
                  (ok_pairE ctx (.nat 0) _ (ok_pureE ctx (.nat 0) (B := 0) rfl rfl fun _ _ _ => ⟨fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64), le_rfl, Nat.zero_le epMax⟩)
                    (ok_pairE ctx cEpsE _ hcEps (ok_pairE ctx scE _ hsc (ok_pairE ctx rcsE pqE hrcs hpq))))))))))))

/-- `SessOK` establishing `GhostSnapTightW ℓ Pt epMax` from precondition `True` on Bob's initial
`GhostState` (`initFixedSpkBobE`, `≤ Bids + Bkeys + 2 ^ 35`). -/
theorem ok_initFixedSpkBobE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.BV256 (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256) CryptoVerification.E2E.Costed.BV256)))
    {Bids Bkeys : ℕ} (hids : CtxOK ctx P (.ret (lExprDr idsE)) (fun _ _ => True) Bids)
    (hkeys : CtxOK ctx P (.ret (lExprDr keysE)) (fun _ _ => True) Bkeys) :
    CtxOK ctx P (.ret (lExprDr (initFixedSpkBobE (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT) idsE keysE)))
      (fun _ g => GhostSnapTightW ℓ Pt epMax g) (Bids + Bkeys + 2 ^ 35) := by
  dsimp only [initFixedSpkBobE, eLet, v, Ext.wk, lExprDr, liftExpr, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  refine ok_letE (Bb := 2 ^ 35) ctx _ _ (ok_pairE ctx _ _ hids hkeys) ?_
  refine ok_letE (Bb := 2 ^ 34 + 2 ^ 33 + 2 ^ 20) ctx _ _ (ok_sessionKeyPairGen ctx _ (Ba := 0) (ok_trivT ctx _)) ?_
  refine ok_letE (Bb := 2 ^ 33 + 2 ^ 20) ctx _ _ (ok_spqrV1InitOp ctx _ (Ba := 0) (ok_trivT ctx _)) ?_
  refine ok_monoB (B := 0 + (0 + 0 + 2 ^ 19) + 0 + 0 + 2 ^ 33) ctx ?_
  refine ok_ghostJoinInitE ctx hep144 _ _ _ _ _ .nil _ .nil (.var .zero) ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl
  · exact ok_pureE ctx .nil rfl rfl fun _ _ _ => ⟨trivial, le_rfl, Nat.zero_le 5, fun _ h => nomatch h⟩
  · exact ok_someDrScInitE ctx _ _ (ok_trivT ctx _) (ok_trivT ctx _)
  · exact ok_pureE ctx .nil rfl rfl fun _ _ _ => ⟨trivial, le_rfl, Nat.zero_le 5, fun _ h => nomatch h⟩
  · exact ok_trivE ctx _ rfl fun _ h3 _ => by simp only [Expr.eval, env_get_zero_eq]; exact h3.2

/-- `SessOK` establishing `GhostSnapTightW ℓ Pt epMax` from precondition `True` on Alice's initial
`GhostState` (`initFixedSpkAliceE`, `≤ Bids + Bkeys + 2 ^ 36`). -/
theorem ok_initFixedSpkAliceE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.BV256 (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
      (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256))))
    {Bids Bkeys : ℕ} (hids : CtxOK ctx P (.ret (lExprDr idsE)) (fun _ _ => True) Bids)
    (hkeys : CtxOK ctx P (.ret (lExprDr keysE)) (fun _ _ => True) Bkeys) :
    CtxOK ctx P (.ret (lExprDr (initFixedSpkAliceE (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT) idsE keysE)))
      (fun _ g => GhostSnapTightW ℓ Pt epMax g) (Bids + Bkeys + 2 ^ 36) := by
  dsimp only [initFixedSpkAliceE, eLet, eCaseOpt, v, Ext.wk, lExprDr, liftExpr, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  refine ok_letE (Bb := 2 ^ 36) ctx _ _ (ok_pairE ctx _ _ hids hkeys) ?_
  refine ok_letE (a := .prod PK (.prod (.prod PK BV256) (B 32))) (Qa := fun _ mid => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) mid.2.2)
    (Ba := 2 ^ 35) (Bb := 2 ^ 35) ctx _ _ ?_ ?_
  · refine ok_postQ (B := (0 + 2 ^ 21) + ((0 + 2 ^ 21) + (0 + 2 ^ 34))) (B' := 2 ^ 35)
      (Q := fun _ (mid : PublicKey × (PublicKey × BitVec 256) × Bytes) => True ∧ True ∧ Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) mid.2.2)
      ctx ?_ (fun _ _ _ h => h.2.2)
    refine ok_pairE (a := PK) (b := .prod (.prod PK BV256) (B 32))
      (Qa := fun _ _ => True)
      (Qb := fun _ p2 => True ∧ Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) p2.2) ctx _ _ ?_ ?_
    · exact ok_fstE ctx _ (ok_sessionKeyPairGen ctx _ (Ba := 0) (ok_trivT ctx _))
    · refine ok_pairE (a := .prod PK BV256) (b := B 32)
        (Qa := fun _ _ => True) (Qb := fun _ x => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) x) ctx _ _ ?_ ?_
      · exact ok_sessionKeyPairGen ctx _ (Ba := 0) (ok_trivT ctx _)
      · exact ok_spqrV1InitOp ctx _ (Ba := 0) (ok_trivT ctx _)
  · refine ok_monoB ctx (ok_caseOptE (a := .prod BV256 BV256) ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True) (Be := 2 ^ 21) (Bbody := 2 ^ 34)
      (ok_postQ (B' := 2 ^ 21) ctx (ok_sessionRootCreateChain ctx _ (Ba := 0) (ok_trivT ctx _)) fun _ y _ _ => by cases y <;> trivial) ?_ ?_)
    · refine ok_monoB (B := 0 + 0 + (0 + 0 + 2 ^ 19) + 0 + 2 ^ 33) ctx ?_
      refine ok_ghostJoinInitE ctx hep144 _ _ _ _ _ (.cons (.nat 0) .nil) .none _ (.snd (.snd (.var .zero)))
        (ok_consZeroCEps ctx) (ok_noneE ctx fun _ _ => trivial) ?_ ?_ rfl rfl rfl rfl rfl
      · exact ok_drRcSingletonInitE ctx _ _ (ok_trivT ctx _) (ok_trivT ctx _)
      · exact ok_trivE ctx _ rfl fun _ h2 _ => by simp only [Expr.eval, env_get_zero_eq]; exact h2.1.2
    · refine ok_monoB (B := 0 + (0 + 0 + 2 ^ 19) + (0 + 0 + 2 ^ 19) + 0 + 2 ^ 33) ctx ?_
      refine ok_ghostJoinInitE ctx hep144 _ _ _ _ _ (.cons (.nat 0) .nil) _ _ (.snd (.snd (.var (.succ .zero))))
        (ok_consZeroCEps ctx) ?_ ?_ ?_ rfl rfl rfl rfl rfl
      · exact ok_someDrScInitE ctx _ _ (ok_trivT ctx _) (ok_trivT ctx _)
      · exact ok_drRcSingletonInitE ctx _ _ (ok_trivT ctx _) (ok_trivT ctx _)
      · exact ok_trivE ctx _ rfl fun _ h3 _ => by simp only [Expr.eval, env_get_succ_eq, env_get_zero_eq]; exact h3.1.2

/-- `SessOK` establishing `GhostSnapTightW ℓ Pt epMax` from precondition `True` on `spkLeakRed`'s
initial Alice `GhostState` (`spkInitAliceE2EE`, `≤ Bids + Bkeys + 2 ^ 35`). -/
theorem ok_spkInitAliceE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.BV256 (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
      (.prod CryptoVerification.E2E.Costed.BV256 (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))))
    {Bids Bkeys : ℕ} (hids : CtxOK ctx P (.ret (lExprDr idsE)) (fun _ _ => True) Bids)
    (hkeys : CtxOK ctx P (.ret (lExprDr keysE)) (fun _ _ => True) Bkeys) :
    CtxOK ctx P (.ret (lExprDr (spkInitAliceE2EE (C := C) (K := K) (decT := decT) (encT := encT) idsE keysE)))
      (fun _ g => GhostSnapTightW ℓ Pt epMax g) (Bids + Bkeys + 2 ^ 35) := by
  dsimp only [spkInitAliceE2EE, Expr.v0, lExprDr, liftExpr, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  refine ok_letE (Bb := 2 ^ 35) ctx _ _ (ok_pairE ctx _ _ hids hkeys) ?_
  refine ok_monoB (B := 0 + ((0 + 2 ^ 21) + 0 + 2 ^ 19) + ((0 + 2 ^ 21) + 0 + 2 ^ 19) + (0 + 2 ^ 34) + 2 ^ 33) ctx ?_
  refine ok_ghostJoinInitE ctx hep144 _ _ _ _ _ (.cons (.nat 0) .nil) _ _ _ (ok_consZeroCEps ctx) ?_ ?_ ?_ rfl rfl rfl rfl rfl
  · exact ok_someDrScInitE ctx _ _ (ok_sessionKeyPairGen ctx _ (Ba := 0) (ok_trivT ctx _)) (ok_trivT ctx _)
  · exact ok_drRcSingletonInitE ctx _ _ (ok_fstE ctx _ (ok_sessionKeyPairGen ctx _ (Ba := 0) (ok_trivT ctx _))) (ok_trivT ctx _)
  · exact ok_spqrV1InitOp ctx _ (Ba := 0) (ok_trivT ctx _)

end DrSessionSimSOK

end Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
