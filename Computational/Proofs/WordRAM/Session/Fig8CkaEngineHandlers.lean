/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK  -- proof-setup: allow-public-import Engine invariants and PureAuxBundle helpers appear in exported signatures
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker

/-!
# Shared Parametric `SessOK` Lifting for `SM/Engine` Handlers (`Fig8CkaEngineHandlers`)

**Not trusted.** Provides the monadic `SM/Engine` handler `SessOK` certificate suite parameterized
over arbitrary target interface `I`, answer predicate `A`, dynamic site cost map `Wd : SiteD`, and
plain `HooksC` `SessOK` hypotheses (zero opaque assumption structures!).

Drives **all 7** remaining Figure 8 reductions simultaneously:
- CKA (`#42 redCKAAuth`, `#44 redCKAPriv`, `#45 redCKAPrivU`)
- PRNG (`#43 redPRNGAuth`, `#46 redPRNGPriv`)
- FS-AEAD (`#48 redFSPriv`, `#49 redFSPrivCoin`)

Sections:
- **§0:** `cpaC` monadic combinators (`cpaC_ret`, `cpaC_bind`, `cpaC_let`, `cpaC_ite`,
  `cpaC_ite_u`, `cpaC_caseOpt`, `cpaC_caseSum`) & `vrCostSum` skipped-key table sum algebra
  (matching `OuterDFCkaDFAdapters.encode_vrTbl_len_le_of_skippedSum` definitionally!).
- **§1:** Virtual-party & engine invariants (`VpInv`, `EsInv`, `InvMono`) + zero-cost
  tuple/party/config expression certs (`esMk_sessOK`, `esSetG_sessOK`, `esSetH_sessOK`,
  `esSetAbort_sessOK`, `vpSetVS_sessOK`, `vpSetΓ_sessOK`, `mkPartiesE_sessOK`,
  `realPartyE_sessOK`, `modeCfgEC_*_sessOK`, `validGuessE_optNatLit_sessOK`).
- **§2:** Monadic `SM/Engine` handlers: `vSendStep1C_sessOK`, `vSendC_sessOK`,
  `vRecvStep1C_sessOK`, `vRecvC_sessOK`, `commitEC_sessOK`, `transmitEC_sessOK`, `challEC_sessOK`,
  `deliverEC_sessOK`, `injectEC_sessOK`, `corrEC_sessOK`, and `implEC_sessOK` (tight `max` over the
  five mutually exclusive query branches!).

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaRrTy ckaSMQ ckaSMR)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (posTy orE isSomeE otherE sendsInE pGet pSet posEpoch posIdx validGuessE)
open CryptoGames.SM.Construction (Mode)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cRecTy cRecPos cRecMsg cGsTy cGsSt cGsB cGsWin
  cGsEpoch cGsIdx cGsSetWin cGsSetStP vpTy vpTblTy vpId vpRoot vpVS vpVR vpΓ vpTcur vpTcurNat
  vpMk vpSetVS vpSetVR vpSetΓ esTy esG esH esAbort esMk esSetG esSetH esSetAbort mkPartiesE
  realPartyE modeCfgEC optNatLit cSafeChE cSafeInjE cEpMgmtE cRecordE cInTransitE cAcceptE
  cChallContainsE cMustBeCorrectE cTrivialE cCorrAllowedE cAfterCorrE leakDoomE corrDoomE
  vSendStep1C vSendC vRecvStep1C vRecvC commitEC transmitEC challEC deliverEC injectEC corrEC
  implEC)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  IdKey PlainT ckaStT fig8HdrT fsRecvStT fsSendStT lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CGs CHdrCt CM CRec CgsInv EngineFits
  Fig8CkaSig RecInv cAcceptE_sessOK cAfterCorrE_sessOK cChallContainsE_sessOK cCorrAllowedE_sessOK
  cEpMgmtE_sessOK cGsSetStP_sessOK cGsSetWin_sessOK cInTransitE_sessOK cMustBeCorrectE_sessOK
  cRecordE_sessOK cSafeChE_sessOK cSafeInjE_sessOK cTrivialE_sessOK corrDoomE_sessOK
  cpaE_let_noOp cpaE_orE cpaE_orE_eq exprFitsW_optNatLit_cpa exprFitsW_pGet_eval
  exprFitsW_sendsInE exprFitsW_validGuessE fits_small_of_hw64 leakDoomE_sessOK
  mkCkaBundle)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (eqMExpr_sessOK_asym)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_caseOpt liftReC_caseSum
  liftReC_ite liftReE_and liftReE_bool liftReE_compilePureAuxExpr_op liftReE_eqN liftReE_fst
  liftReE_inl liftReE_inr liftReE_ite_u liftReE_nat liftReE_none liftReE_not liftReE_pair
  liftReE_snd liftReE_some liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (defaultEExpr_sessOK grpTag optPtBitsLe
  pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReE)

/-! ## §0. `cpaC` Monadic Combinators & `vrCostSum` Algebra -/

section MonadicHelpers

open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (cpaC cpaE)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}

local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "PB" => PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT

theorem cpaE_pair
    {M : PB}
    {Γ : List (Ty S₁)} {ta tb : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort ta).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort tb).denote → Prop}
    {Ba Bb : ℕ} {a : Expr O₁ Γ ta} {b : Expr O₁ Γ tb}
    (ha : SOK P (cpaE (hw0 := hw0) M a) Qa Ba)
    (hb : SOK P (cpaE (hw0 := hw0) M b) Qb Bb) :
    SOK P (cpaE (hw0 := hw0) M (.pair a b))
      (fun ρ z => Qa ρ z.1 ∧ Qb ρ z.2) (Ba + Bb) :=
  liftReE_pair ha hb

theorem cpaC_ret
    {M : PB}
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {B : ℕ}
    {e : Expr O₁ Γ t}
    (he : SOK P (cpaE (hw0 := hw0) M e) Q B) :
    SOK P (cpaC (hw0 := hw0) M (.ret e)) Q B :=
  he

theorem cpaC_bind
    {M : PB}
    {Γ : List (Ty S₁)} {a b : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Ba Bb : ℕ} {ca : Comp O₁ I₁ Γ a} {cb : Comp O₁ I₁ (a :: Γ) b}
    (ha : SOK P (cpaC (hw0 := hw0) M ca) Qa Ba)
    (hb : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC (hw0 := hw0) M cb) (fun ρ' y => Q (envTl ρ') y) Bb) :
    SOK P (cpaC (hw0 := hw0) M (.bind ca cb)) Q (Ba + Bb) := by
  have heq : cpaC (hw0 := hw0) M (.bind ca cb) =
      .bind (cpaC (hw0 := hw0) M ca) (cpaC (hw0 := hw0) M cb) :=
    liftReC_bind C K Dh encPt encT decT lam I hw0
      (compilePureAuxComp M ca) (compilePureAuxComp M cb)
  rw [heq]
  exact SessOK.bind ha hb

theorem cpaC_let
    {M : PB}
    {Γ : List (Ty S₁)} {a b : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Ba Bb : ℕ} {arg : Expr O₁ Γ a} {cb : Comp O₁ I₁ (a :: Γ) b}
    (ha : SOK P (cpaE (hw0 := hw0) M arg) Qa Ba)
    (hb : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC (hw0 := hw0) M cb) (fun ρ' y => Q (envTl ρ') y) Bb) :
    SOK P (cpaC (hw0 := hw0) M (.bind (.ret arg) cb)) Q (Ba + Bb) :=
  cpaC_bind ha hb

theorem cpaC_let_conseq
    {M : PB}
    {Γ : List (Ty S₁)} {a b : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Ba Bb B' : ℕ} {arg : Expr O₁ Γ a} {cb : Comp O₁ I₁ (a :: Γ) b}
    (ha : SOK P (cpaE (hw0 := hw0) M arg) Qa Ba)
    (hB : Ba + Bb ≤ B')
    (hb : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC (hw0 := hw0) M cb) (fun ρ' y => Q (envTl ρ') y) Bb) :
    SOK P (cpaC (hw0 := hw0) M (.bind (.ret arg) cb)) Q B' :=
  (cpaC_let ha hb).conseq (fun _ h => h) (fun _ _ _ h => h) hB

theorem cpaC_ite
    {M : PB}
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Bb Bbody : ℕ} {b : Expr O₁ Γ .bool} {ct cf : Comp O₁ I₁ Γ t}
    (hb : SOK P (cpaE (hw0 := hw0) M b) Qb Bb)
    (ht : SOK (fun ρ => P ρ ∧ Qb ρ true) (cpaC (hw0 := hw0) M ct) Q Bbody)
    (hf : SOK (fun ρ => P ρ ∧ Qb ρ false) (cpaC (hw0 := hw0) M cf) Q Bbody) :
    SOK P (cpaC (hw0 := hw0) M (.ite b ct cf)) Q (Bb + Bbody) :=
  liftReC_ite hb ht hf

theorem cpaC_ite_u
    {M : PB}
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Bb Bbody : ℕ} {b : Expr O₁ Γ .bool} {ct cf : Comp O₁ I₁ Γ t}
    (hb : SOK P (cpaE (hw0 := hw0) M b) (fun _ _ => True) Bb)
    (ht : SOK P (cpaC (hw0 := hw0) M ct) Q Bbody)
    (hf : SOK P (cpaC (hw0 := hw0) M cf) Q Bbody) :
    SOK P (cpaC (hw0 := hw0) M (.ite b ct cf)) Q (Bb + Bbody) :=
  liftReC_ite hb
    (ht.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hf.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)

theorem cpaC_caseOpt
    {M : PB}
    {Γ : List (Ty S₁)} {a t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort a).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bbody : ℕ} {e : Expr O₁ Γ (.opt a)} {cn : Comp O₁ I₁ Γ t} {cs : Comp O₁ I₁ (a :: Γ) t}
    (he : SOK P (cpaE (hw0 := hw0) M e) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (cpaC (hw0 := hw0) M cn) Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC (hw0 := hw0) M cs) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK P (cpaC (hw0 := hw0) M (.caseOpt e cn cs)) Q (Be + Bbody) :=
  liftReC_caseOpt he hSome hn hs

theorem cpaC_caseSum
    {M : PB}
    {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bbody : ℕ} {e : Expr O₁ Γ (.sum a b)}
    {cl : Comp O₁ I₁ (a :: Γ) t} {cr : Comp O₁ I₁ (b :: Γ) t}
    (he : SOK P (cpaE (hw0 := hw0) M e) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC (hw0 := hw0) M cl) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (cpaC (hw0 := hw0) M cr) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SOK P (cpaC (hw0 := hw0) M (.caseSum e cl cr)) Q (Be + Bbody) :=
  liftReC_caseSum he hInl hInr hl hr

end MonadicHelpers

section VrCostSum

/-- Total receiver-slot cost over `0 .. tc` (definitionally identical to
`OuterDFCkaDFAdapters.encode_vrTbl_len_le_of_skippedSum`'s list-range sum!). -/
@[expose] def vrCostSum {α : Type} (cost : α → ℕ) (tc : ℕ) (vrTbl : ℕ → Option α) : ℕ :=
  ((List.range (tc + 1)).map fun e => match vrTbl e with | none => 0 | some r => cost r).sum

theorem vrCostSum_zero_none {α : Type} (cost : α → ℕ) :
    vrCostSum cost 0 (fun _ => (none : Option α)) = 0 := rfl

theorem vrCostSum_zero_tset0 {α : Type} (cost : α → ℕ) (r : α) :
    vrCostSum cost 0 (fun i => if i = 0 then some r else none) = cost r := by
  simp [vrCostSum, List.range_succ]

theorem vrCostSum_step_none {α : Type} (cost : α → ℕ) (tc : ℕ) (vrTbl : ℕ → Option α)
    (hnone : vrTbl (tc + 1) = none) :
    vrCostSum cost (tc + 1) vrTbl = vrCostSum cost tc vrTbl := by
  dsimp only [vrCostSum]
  rw [List.range_succ, List.map_append, List.sum_append]
  simp [hnone]

theorem vrCostSum_tset_succ_zero {α : Type} (cost : α → ℕ) (tc : ℕ) (vrTbl : ℕ → Option α)
    (rs : α) (hzero : cost rs = 0) :
    vrCostSum cost (tc + 1) (fun j => if j = tc + 1 then some rs else vrTbl j) =
      vrCostSum cost tc vrTbl := by
  dsimp only [vrCostSum]
  rw [List.range_succ, List.map_append, List.sum_append]
  have hmap : (List.range (tc + 1)).map
      (fun e => match (if e = tc + 1 then some rs else vrTbl e) with
        | none => 0 | some r => cost r) =
      (List.range (tc + 1)).map
      (fun e => match vrTbl e with | none => 0 | some r => cost r) := by
    refine List.map_congr_left fun e he => ?_
    have hne : e ≠ tc + 1 := by rw [List.mem_range] at he; omega
    simp [hne]
  rw [hmap]
  simp [hzero]

private theorem list_nodup_tset_sum_le {α : Type} (cost : α → ℕ) (vrTbl : ℕ → Option α)
    (t0 : ℕ) (v v' : α) (Δc : ℕ) (hv : vrTbl t0 = some v) (hc : cost v' ≤ cost v + Δc) :
    ∀ (xs : List ℕ), xs.Nodup →
      (xs.map fun e => match (if e = t0 then some v' else vrTbl e) with
        | none => 0 | some r => cost r).sum ≤
      (xs.map fun e => match vrTbl e with | none => 0 | some r => cost r).sum + Δc
  | [], _ => Nat.zero_le _
  | k :: tl, hnd => by
      obtain ⟨hk_not_mem, htl_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hkt : k = t0
      · subst hkt
        have htl_eq : (tl.map fun e => match (if e = k then some v' else vrTbl e) with
            | none => 0 | some r => cost r) =
            (tl.map fun e => match vrTbl e with | none => 0 | some r => cost r) := by
          refine List.map_congr_left fun e he => ?_
          have hne : e ≠ k := fun h => hk_not_mem (h ▸ he)
          simp [hne]
        rw [htl_eq, hv]
        simp only [↓reduceIte]
        omega
      · have ih := list_nodup_tset_sum_le cost vrTbl t0 v v' Δc hv hc tl htl_nd
        simp only [hkt, ↓reduceIte]
        omega

theorem vrCostSum_tset_le {α : Type} (cost : α → ℕ) (tc t0 : ℕ) (vrTbl : ℕ → Option α)
    (v v' : α) (Δc : ℕ) (hv : vrTbl t0 = some v) (hc : cost v' ≤ cost v + Δc) :
    vrCostSum cost tc (fun j => if j = t0 then some v' else vrTbl j) ≤
      vrCostSum cost tc vrTbl + Δc :=
  list_nodup_tset_sum_le cost vrTbl t0 v v' Δc hv hc (List.range (tc + 1)) List.nodup_range

end VrCostSum

/-! ## §1. Virtual-Party / Engine Invariants & Zero-Cost State/Config Expression Certs -/

section CkaHandlers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {B0 : ℕ}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {sMac : (s : I₁.smp.Samp) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {qMac : (g : I₁.Tag) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "CkaT" => Ty (Fig8CkaSig ℓ Pt)
local notation "ECtx" => fun Γ => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "MapD" => fun t => Ty.denote (mapTy (fSortCKA ℓ Pt) t)
local notation "MB" =>
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (I := I) (I₁ := I₁) sMac qMac
local notation "cpaE" =>
  Fig8CkaEngineSOK.cpaE (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0)
local notation "cpaC" =>
  Fig8CkaEngineSOK.cpaC (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0)
local notation "liftReE_cpa_noOp" =>
  Fig8CkaEngineSOK.liftReE_cpa_noOp (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I)
    (hw0 := hw0) (A := A) (Wd := Wd)

theorem cpaMB_noOp₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    {Q : ECtx Γ →
      MapD t → Prop}
    (e : Expr OO Γ t) (hno : Fig8CkaEngineSOK.exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((compilePureAuxExpr MB e).eval ρ)) :
    SOK P (cpaE MB e) Q 0 :=
  liftReE_cpa_noOp MB e hno hfits hpost

theorem cpaMB_noOp_eq₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    (e : Expr OO Γ t) (hno : Fig8CkaEngineSOK.exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB e) ρ) :
    SOK P (cpaE MB e)
      (fun ρ x => x = (compilePureAuxExpr MB e).eval ρ) 0 :=
  liftReE_cpa_noOp MB e hno hfits (fun _ _ _ => rfl)

theorem sessOK_le₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    {Q : ECtx Γ →
      MapD t → Prop}
    {B₀ B : ℕ} {c : Comp OO I₁ Γ t}
    (hB : B₀ ≤ B) (h : SOK P (cpaC MB c) Q B₀) :
    SOK P (cpaC MB c) Q B :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

theorem sessOK_conseqQ₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    {Q₀ Q : ECtx Γ →
      MapD t → Prop}
    {B₀ B : ℕ} {c : Comp OO I₁ Γ t}
    (hB : B₀ ≤ B) (hQ : ∀ ρ y, P ρ → Q₀ ρ y → Q ρ y)
    (h : SOK P (cpaC MB c) Q₀ B₀) :
    SOK P (cpaC MB c) Q B :=
  h.conseq (fun _ hp => hp) hQ hB

theorem sessOK_leE₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    {Q : ECtx Γ →
      MapD t → Prop}
    {B₀ B : ℕ} {e : Expr OO Γ t}
    (hB : B₀ ≤ B) (h : SOK P (cpaE MB e) Q B₀) :
    SOK P (cpaE MB e) Q B :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

theorem sessOK_conseqQE₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    {Q₀ Q : ECtx Γ →
      MapD t → Prop}
    {B₀ B : ℕ} {e : Expr OO Γ t}
    (hB : B₀ ≤ B) (hQ : ∀ ρ y, P ρ → Q₀ ρ y → Q ρ y)
    (h : SOK P (cpaE MB e) Q₀ B₀) :
    SOK P (cpaE MB e) Q B :=
  h.conseq (fun _ hp => hp) hQ hB

theorem cpaMB_some₀ {Γ : List CkaT} {ta : CkaT}
    {P : ECtx Γ → Prop}
    {Qa : ECtx Γ →
      MapD ta → Prop}
    {Ba : ℕ} {a : Expr OO Γ ta}
    (ha : SOK P (cpaE MB a) Qa Ba) :
    SOK P (cpaE MB (.some a))
      (fun ρ (o : Option (MapD ta)) => ∃ x, Qa ρ x ∧ o = some x) Ba :=
  Fig8CkaLiftE.liftReE_some (W := W) (K := K) (decT := decT) (hw0 := hw0) ha

theorem cpaMB_not₀ {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Qa : ECtx Γ → Bool → Prop}
    {Ba : ℕ} {a : Expr OO Γ .bool}
    (ha : SOK P (cpaE MB a) Qa Ba) :
    SOK P (cpaE MB (.not a)) (fun _ _ => True) Ba :=
  (Fig8CkaLiftE.liftReE_not (W := W) (K := K) (decT := decT) (hw0 := hw0) ha).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

theorem cpaMB_and₀ {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Ba Bb : ℕ} {a b : Expr OO Γ .bool}
    (ha : SOK P (cpaE MB a) (fun _ _ => True) Ba)
    (hb : SOK P (cpaE MB b) (fun _ _ => True) Bb) :
    SOK P (cpaE MB (.and a b)) (fun _ _ => True) (Ba + Bb) :=
  (Fig8CkaLiftE.liftReE_and (W := W) (K := K) (decT := decT) (hw0 := hw0) ha hb).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

theorem cpaMB_bool₀ {Γ : List CkaT}
    (P : ECtx Γ → Prop) (b : Bool) :
    SOK P (cpaE MB (.bool b)) (fun _ _ => True) 0 :=
  (Fig8CkaLiftE.liftReE_bool (W := W) (K := K) (decT := decT) (hw0 := hw0) P b).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

theorem cpaMB_unit₀ {Γ : List CkaT}
    (P : ECtx Γ → Prop) :
    SOK P (cpaE MB .unit) (fun _ y => y = ()) 0 :=
  Fig8CkaLiftE.liftReE_unit (W := W) (K := K) (decT := decT) (hw0 := hw0) P

theorem cpaMB_none₀ {Γ : List CkaT} (ta : CkaT)
    {P : ECtx Γ → Prop} :
    SOK P (cpaE MB (Expr.none (t := ta)))
      (fun _ (o : Option (MapD ta)) => o = none) 0 :=
  Fig8CkaLiftE.liftReE_none (W := W) (K := K) (decT := decT) (hw0 := hw0) P

theorem cpaMB_inl₀ {Γ : List CkaT}
    {ta : CkaT} (tb : CkaT)
    {P : ECtx Γ → Prop}
    {Qa : ECtx Γ →
      MapD ta → Prop}
    {Ba : ℕ} {a : Expr OO Γ ta}
    (ha : SOK P (cpaE MB a) Qa Ba) :
    SOK P (cpaE MB (Expr.inl (u := tb) a))
      (fun ρ (s : MapD ta ⊕ MapD tb) =>
        ∃ x, Qa ρ x ∧ s = .inl x) Ba :=
  Fig8CkaLiftE.liftReE_inl (W := W) (K := K) (decT := decT) (hw0 := hw0) ha

theorem cpaMB_inr₀ {Γ : List CkaT}
    (ta : CkaT) {tb : CkaT}
    {P : ECtx Γ → Prop}
    {Qb : ECtx Γ →
      MapD tb → Prop}
    {Bb : ℕ} {b : Expr OO Γ tb}
    (hb : SOK P (cpaE MB b) Qb Bb) :
    SOK P (cpaE MB (Expr.inr (t := ta) b))
      (fun ρ (s : MapD ta ⊕ MapD tb) =>
        ∃ y, Qb ρ y ∧ s = .inr y) Bb :=
  Fig8CkaLiftE.liftReE_inr (W := W) (K := K) (decT := decT) (hw0 := hw0) hb

theorem cpaMB_orE₀ {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Ba Bb : ℕ} {a b : Expr OO Γ .bool}
    (ha : SOK P (cpaE MB a) (fun _ _ => True) Ba)
    (hb : SOK P (cpaE MB b) (fun _ _ => True) Bb) :
    SOK P (cpaE MB (orE a b)) (fun _ _ => True) (Ba + Bb) :=
  cpaE_orE (M := MB) ha hb

theorem cpaMB_ret₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    {Q : ECtx Γ →
      MapD t → Prop} {B : ℕ}
    {e : Expr OO Γ t}
    (he : SOK P (cpaE MB e) Q B) :
    SOK P (cpaC MB (.ret e)) Q B :=
  cpaC_ret (M := MB) he

theorem cpaMB_bind₀ {Γ : List CkaT} {a b : CkaT}
    {P : ECtx Γ → Prop}
    {Qa : ECtx Γ →
      MapD a → Prop}
    {Q : ECtx Γ →
      MapD b → Prop}
    {Ba : ℕ} (Bb : ℕ) {ca : Comp OO I₁ Γ a} {cb : Comp OO I₁ (a :: Γ) b}
    (ha : SOK P (cpaC MB ca) Qa Ba)
    (hb : SOK
      (fun (ρ' : ECtx (a :: Γ)) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC MB cb)
      (fun (ρ' : ECtx (a :: Γ)) y =>
        Q (envTl ρ') y) Bb) :
    SOK P (cpaC MB (.bind ca cb)) Q (Ba + Bb) :=
  cpaC_bind (M := MB) ha hb

theorem cpaMB_ite₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    {Qb : ECtx Γ → Bool → Prop}
    {Q : ECtx Γ →
      MapD t → Prop}
    {Bb : ℕ} (Bbody : ℕ) {b : Expr OO Γ .bool} {ct cf : Comp OO I₁ Γ t}
    (hb : SOK P (cpaE MB b) Qb Bb)
    (ht : SOK (fun ρ => P ρ ∧ Qb ρ true) (cpaC MB ct) Q Bbody)
    (hf : SOK (fun ρ => P ρ ∧ Qb ρ false) (cpaC MB cf) Q Bbody) :
    SOK P (cpaC MB (.ite b ct cf)) Q (Bb + Bbody) :=
  cpaC_ite (M := MB) hb ht hf

theorem cpaMB_ite_u₀ {Γ : List CkaT} {t : CkaT}
    {P : ECtx Γ → Prop}
    {Q : ECtx Γ →
      MapD t → Prop}
    {Bb : ℕ} (Bbody : ℕ) {b : Expr OO Γ .bool} {ct cf : Comp OO I₁ Γ t}
    (hb : SOK P (cpaE MB b) (fun _ _ => True) Bb)
    (ht : SOK P (cpaC MB ct) Q Bbody)
    (hf : SOK P (cpaC MB cf) Q Bbody) :
    SOK P (cpaC MB (.ite b ct cf)) Q (Bb + Bbody) :=
  cpaC_ite_u (M := MB) hb ht hf

theorem cpaMB_caseOpt₀ {Γ : List CkaT} {a t : CkaT}
    {P : ECtx Γ → Prop}
    {Qe : ECtx Γ →
      Option (MapD a) → Prop}
    (Bbody : ℕ)
    (Qa : ECtx Γ →
      MapD a → Prop)
    {Q : ECtx Γ →
      MapD t → Prop}
    {Be : ℕ} {e : Expr OO Γ (.opt a)} {cn : Comp OO I₁ Γ t} {cs : Comp OO I₁ (a :: Γ) t}
    (he : SOK P (cpaE MB e) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (cpaC MB cn) Q Bbody)
    (hs : SOK
      (fun (ρ' : ECtx (a :: Γ)) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC MB cs)
      (fun (ρ' : ECtx (a :: Γ)) y =>
        Q (envTl ρ') y) Bbody) :
    SOK P (cpaC MB (.caseOpt e cn cs)) Q (Be + Bbody) :=
  cpaC_caseOpt (M := MB) he hSome hn hs

theorem cpaMB_pair₀ {Γ : List CkaT} {ta tb : CkaT}
    {P : ECtx Γ → Prop}
    {Qa : ECtx Γ →
      MapD ta → Prop}
    {Qb : ECtx Γ →
      MapD tb → Prop}
    {Ba Bb : ℕ} {a : Expr OO Γ ta} {b : Expr OO Γ tb}
    (ha : SOK P (cpaE MB a) Qa Ba)
    (hb : SOK P (cpaE MB b) Qb Bb) :
    SOK P (cpaE MB (.pair a b))
      (fun ρ (z : MapD ta × MapD tb) =>
        Qa ρ z.1 ∧ Qb ρ z.2) (Ba + Bb) :=
  liftReE_pair ha hb

theorem cpaMB_let₀ {Γ : List CkaT} {a b : CkaT}
    {P : ECtx Γ → Prop}
    {Qa : ECtx Γ →
      MapD a → Prop}
    {Q : ECtx Γ →
      MapD b → Prop}
    {Ba : ℕ} (Bb : ℕ) {arg : Expr OO Γ a} {cb : Comp OO I₁ (a :: Γ) b}
    (ha : SOK P (cpaE MB arg) Qa Ba)
    (hb : SOK
      (fun (ρ' : ECtx (a :: Γ)) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC MB cb)
      (fun (ρ' : ECtx (a :: Γ)) y =>
        Q (envTl ρ') y) Bb) :
    SOK P (cpaC MB (.bind (.ret arg) cb)) Q (Ba + Bb) :=
  cpaC_let (M := MB) ha hb

theorem cpaMB_caseSum₀ {Γ : List CkaT} {a b t : CkaT}
    {P : ECtx Γ → Prop}
    (Bbody : ℕ)
    (Qa : ECtx Γ →
      MapD a → Prop)
    (Qb : ECtx Γ →
      MapD b → Prop)
    {Q : ECtx Γ →
      MapD t → Prop}
    {Be : ℕ} {e : Expr OO Γ (.sum a b)}
    {cl : Comp OO I₁ (a :: Γ) t} {cr : Comp OO I₁ (b :: Γ) t}
    (he : SOK P (cpaE MB e)
      (fun ρ (s : MapD a ⊕ MapD b) =>
        match s with | .inl x => Qa ρ x | .inr y => Qb ρ y) Be)
    (hl : SOK
      (fun (ρ' : ECtx (a :: Γ)) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (cpaC MB cl)
      (fun (ρ' : ECtx (a :: Γ)) z =>
        Q (envTl ρ') z) Bbody)
    (hr : SOK
      (fun (ρ' : ECtx (b :: Γ)) =>
        P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (cpaC MB cr)
      (fun (ρ' : ECtx (b :: Γ)) z =>
        Q (envTl ρ') z) Bbody) :
    SOK P (cpaC MB (.caseSum e cl cr)) Q (Be + Bbody) :=
  cpaC_caseSum (M := MB) he (fun _ _ _ h => h) (fun _ _ _ h => h) hl hr

theorem cpaMB_iteE_u₀ {Γ : List CkaT} {a : CkaT}
    {P : ECtx Γ → Prop}
    {Q : ECtx Γ →
      MapD a → Prop}
    {Bb Bbody : ℕ} {b : Expr OO Γ .bool} {et ef : Expr OO Γ a}
    (hb : SOK P (cpaE MB b) (fun _ _ => True) Bb)
    (ht : SOK P (cpaE MB et) Q Bbody)
    (hf : SOK P (cpaE MB ef) Q Bbody) :
    SOK P (cpaE MB (.ite b et ef)) Q (Bb + Bbody) :=
  Fig8CkaLiftE.liftReE_ite_u hb ht hf

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

local notation "cpaMB_iteE_u" => cpaMB_iteE_u₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_noOp" => cpaMB_noOp₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_orE" => cpaMB_orE₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_ret" => cpaMB_ret₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_bind" => cpaMB_bind₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_ite" => cpaMB_ite₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_ite_u" => cpaMB_ite_u₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_caseOpt" => cpaMB_caseOpt₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_pair" => cpaMB_pair₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_let" => cpaMB_let₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_caseSum" => cpaMB_caseSum₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)

theorem exposeGoalP {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {Ix : Iface S T}
    {wx : ℕ} {encx : (b : S.Base) → S.den b → List Bool} {Ax : AnsPred Ix} {Wdx : SiteD O Ix}
    {Γx : List (Ty S)} {tx : Ty S}
    {Px : Env Γx → Prop} {cm : Comp O Ix Γx tx} {Qx : Env Γx → tx.denote → Prop} {Bx : ℕ}
    (h : let P_cur := Px; SessOK wx encx Ax Wdx P_cur cm Qx Bx) :
    SessOK wx encx Ax Wdx Px cm Qx Bx :=
  h


/-- Compiled `vpTblTy` value domain. -/
abbrev CVP (ℓ : ℕ) (Pt : Type) (γvT svT ssvT rsvT : Ty (Fig8CkaSig ℓ Pt)) :=
  Bool × (mapTy (fSortCKA ℓ Pt) svT).denote ×
    Option (mapTy (fSortCKA ℓ Pt) ssvT).denote ×
    (ℕ → Option (mapTy (fSortCKA ℓ Pt) rsvT).denote) ×
    (mapTy (fSortCKA ℓ Pt) γvT).denote ×
    Option Pt × ℕ

/-- Compiled `esTy` value domain `(g, (h, abort))`. -/
abbrev CES (ℓ : ℕ) (Pt : Type) (γvT svT ssvT rsvT hsT : Ty (Fig8CkaSig ℓ Pt)) :=
  CGs ℓ Pt (CVP ℓ Pt γvT svT ssvT rsvT) × ((mapTy (fSortCKA ℓ Pt) hsT).denote × Bool)

/-- Compiled `ckaPsTy` (`psTy`) value domain. -/
abbrev CPS (ℓ : ℕ) (Pt : Type) :=
  (mapTy (fSortCKA ℓ Pt)
    (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))).denote

/-- Compiled `ckaRrTy` (`rrTy`) value domain. -/
abbrev CRR (ℓ : ℕ) (Pt : Type) :=
  Unit ⊕ (ℕ × ℕ × Option (CM ℓ Pt))

/-- Compiled `ckaSMQ` value domain. -/
abbrev CSMQ (ℓ : ℕ) (Pt : Type) :=
  (mapTy (fSortCKA ℓ Pt)
    (ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))).denote

/-- Compiled `ckaSMR` value domain. -/
abbrev CSMR (ℓ : ℕ) (Pt : Type) :=
  (mapTy (fSortCKA ℓ Pt)
    (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))).denote

/-- Step-indexed invariant on a compiled virtual party `v : CVP`.
Tracks `tcur ≤ k`, `optPtBitsLe ptCap curCkaMsg`, `∀ j > tcur, vR j = none` (discharging
`Fig8RMatch` on `.cr`!), per-component invariants, and `vrCostSum ≤ rsvInit + k * rsvStep`
(discharging `Fig8CkaAdaptersSOK` Arm 2 skipped-key bounds automatically!). -/
@[expose] def VpInv {γvT svT ssvT rsvT : CkaT}
    (γOK : ℕ → MapD γvT → Prop)
    (svOK : ℕ → MapD svT → Prop)
    (ssvOK : ℕ → MapD ssvT → Prop)
    (rsvOK : ℕ → MapD rsvT → Prop)
    (rsvCost : MapD rsvT → ℕ)
    (rsvInit rsvStep ptCap k : ℕ)
    (v : CVP ℓ Pt γvT svT ssvT rsvT) : Prop :=
  v.2.2.2.2.2.2 ≤ k ∧
  optPtBitsLe ptCap v.2.2.2.2.2.1 ∧
  (∀ j, v.2.2.2.2.2.2 < j → v.2.2.2.1 j = none) ∧
  γOK k v.2.2.2.2.1 ∧
  svOK k v.2.1 ∧
  (∀ ss, v.2.2.1 = some ss → ssvOK k ss) ∧
  (∀ j ≤ v.2.2.2.2.2.2, ∀ rs, v.2.2.2.1 j = some rs → rsvOK k rs) ∧
  vrCostSum rsvCost v.2.2.2.2.2.2 v.2.2.2.1 ≤ rsvInit + k * rsvStep

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem VpInv.mono {γvT svT ssvT rsvT : CkaT}
    {γOK : ℕ → MapD γvT → Prop}
    {svOK : ℕ → MapD svT → Prop}
    {ssvOK : ℕ → MapD ssvT → Prop}
    {rsvOK : ℕ → MapD rsvT → Prop}
    {rsvCost : MapD rsvT → ℕ}
    {rsvInit rsvStep ptCap k k' : ℕ}
    (hk : k ≤ k')
    (hγ : ∀ x, γOK k x → γOK k' x)
    (hsv : ∀ x, svOK k x → svOK k' x)
    (hssv : ∀ x, ssvOK k x → ssvOK k' x)
    (hrsv : ∀ x, rsvOK k x → rsvOK k' x)
    {v : CVP ℓ Pt γvT svT ssvT rsvT}
    (hv : VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k v) :
    VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k' v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  exact ⟨le_trans h1 hk, h2, h3, hγ _ h4, hsv _ h5,
    fun ss hss => hssv _ (h6 ss hss),
    fun j hj rs hrs => hrsv _ (h7 j hj rs hrs),
    le_trans h8 (Nat.add_le_add_left (Nat.mul_le_mul_right rsvStep hk) rsvInit)⟩

/-- Step-indexed invariant on full engine state `es = (g, (h, abort))`. -/
@[expose] def EsInv {γvT svT ssvT rsvT hsT : CkaT}
    (γOK : ℕ → MapD γvT → Prop)
    (svOK : ℕ → MapD svT → Prop)
    (ssvOK : ℕ → MapD ssvT → Prop)
    (rsvOK : ℕ → MapD rsvT → Prop)
    (rsvCost : MapD rsvT → ℕ)
    (hsOK : ℕ → MapD hsT → Prop)
    (rsvInit rsvStep qep k rawCap mCap ptCap Bmax : ℕ)
    (es : CES ℓ Pt γvT svT ssvT rsvT hsT) : Prop :=
  CgsInv (VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k)
    qep k rawCap mCap ptCap Bmax es.1 ∧
  hsOK k es.2.1

/-- Monotonicity bundle for `(γOK, svOK, ssvOK, rsvOK, hsOK)` across steps `k ≤ k'`. -/
structure InvMono {γvT svT ssvT rsvT hsT : CkaT}
    (γOK : ℕ → MapD γvT → Prop)
    (svOK : ℕ → MapD svT → Prop)
    (ssvOK : ℕ → MapD ssvT → Prop)
    (rsvOK : ℕ → MapD rsvT → Prop)
    (hsOK : ℕ → MapD hsT → Prop) : Prop where
  γ_mono : ∀ {k k'} (_ : k ≤ k') {x}, γOK k x → γOK k' x
  sv_mono : ∀ {k k'} (_ : k ≤ k') {x}, svOK k x → svOK k' x
  ssv_mono : ∀ {k k'} (_ : k ≤ k') {x}, ssvOK k x → ssvOK k' x
  rsv_mono : ∀ {k k'} (_ : k ≤ k') {x}, rsvOK k x → rsvOK k' x
  hs_mono : ∀ {k k'} (_ : k ≤ k') {x}, hsOK k x → hsOK k' x

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem EsInv.mono {γvT svT ssvT rsvT hsT : CkaT}
    {γOK : ℕ → MapD γvT → Prop}
    {svOK : ℕ → MapD svT → Prop}
    {ssvOK : ℕ → MapD ssvT → Prop}
    {rsvOK : ℕ → MapD rsvT → Prop}
    {rsvCost : MapD rsvT → ℕ}
    {hsOK : ℕ → MapD hsT → Prop}
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    {rsvInit rsvStep qep k k' rawCap mCap ptCap Bmax : ℕ}
    (hk : k ≤ k')
    {es : CES ℓ Pt γvT svT ssvT rsvT hsT}
    (hes : EsInv γOK svOK ssvOK rsvOK rsvCost hsOK rsvInit rsvStep qep k rawCap mCap ptCap Bmax es) :
    EsInv γOK svOK ssvOK rsvOK rsvCost hsOK rsvInit rsvStep qep k' rawCap mCap ptCap Bmax es :=
  ⟨hes.1.mono_vp (fun _ hv => hv.mono hk
      (fun _ => hMono.γ_mono hk) (fun _ => hMono.sv_mono hk)
      (fun _ => hMono.ssv_mono hk) (fun _ => hMono.rsv_mono hk)) hk,
   hMono.hs_mono hk hes.2⟩

/-! ### `B = 0` Tuple, Party, & `modeCfgEC` Expression Certs -/

theorem esMk_sessOK {vpT hsT : CkaT}
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Qg : ECtx Γ →
      (mapTy (fSortCKA ℓ Pt) (cGsTy vpT)).denote → Prop}
    {Qh : ECtx Γ →
      MapD hsT → Prop}
    {Qab : ECtx Γ → Bool → Prop}
    {g : Expr OO Γ (cGsTy vpT)} {h : Expr OO Γ hsT} {ab : Expr OO Γ .bool} {Bg Bh Bab : ℕ}
    (hg : SOK P (cpaE MB g) Qg Bg)
    (hh : SOK P (cpaE MB h) Qh Bh)
    (hab : SOK P (cpaE MB ab) Qab Bab) :
    SOK P (cpaE MB (esMk g h ab))
      (fun ρ (es : (mapTy (fSortCKA ℓ Pt) (esTy vpT hsT)).denote) =>
        Qg ρ es.1 ∧ Qh ρ es.2.1 ∧ Qab ρ es.2.2) (Bg + Bh + Bab) :=
  (cpaMB_pair hg (cpaMB_pair hh hab)).conseq
    (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩) (by omega)

theorem esSetG_sessOK {vpT hsT : CkaT}
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Qg : ECtx Γ →
      (mapTy (fSortCKA ℓ Pt) (cGsTy vpT)).denote → Prop}
    {Qh : ECtx Γ →
      MapD hsT → Prop}
    {es : Expr OO Γ (esTy vpT hsT)} {g : Expr OO Γ (cGsTy vpT)} {Bes Bg : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun ρ (e : (mapTy (fSortCKA ℓ Pt) (esTy vpT hsT)).denote) => Qh ρ e.2.1) Bes)
    (hg : SOK P (cpaE MB g) Qg Bg) :
    SOK P (cpaE MB (esSetG es g))
      (fun ρ (e : (mapTy (fSortCKA ℓ Pt) (esTy vpT hsT)).denote) => Qg ρ e.1 ∧ Qh ρ e.2.1)
      (Bes + Bg) := by
  dsimp only [esSetG]
  refine cpaE_let_noOp (liftReE_pair hes hg) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨es0, g0⟩, _⟩
      exact ⟨hP.2.2, hP.2.1⟩)

theorem esSetH_sessOK {vpT hsT : CkaT}
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Qg : ECtx Γ →
      (mapTy (fSortCKA ℓ Pt) (cGsTy vpT)).denote → Prop}
    {Qh : ECtx Γ →
      MapD hsT → Prop}
    {es : Expr OO Γ (esTy vpT hsT)} {h : Expr OO Γ hsT} {Bes Bh : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun ρ (e : (mapTy (fSortCKA ℓ Pt) (esTy vpT hsT)).denote) => Qg ρ e.1) Bes)
    (hh : SOK P (cpaE MB h) Qh Bh) :
    SOK P (cpaE MB (esSetH es h))
      (fun ρ (e : (mapTy (fSortCKA ℓ Pt) (esTy vpT hsT)).denote) => Qg ρ e.1 ∧ Qh ρ e.2.1)
      (Bes + Bh) := by
  dsimp only [esSetH]
  refine cpaE_let_noOp (liftReE_pair hes hh) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨es0, h0⟩, _⟩
      exact ⟨hP.2.1, hP.2.2⟩)

theorem esSetAbort_sessOK {vpT hsT : CkaT}
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Qes : ECtx Γ →
      (mapTy (fSortCKA ℓ Pt) (cGsTy vpT)).denote × MapD hsT → Prop}
    {es : Expr OO Γ (esTy vpT hsT)} {ab : Expr OO Γ .bool} {Bes Bab : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun ρ (e : (mapTy (fSortCKA ℓ Pt) (esTy vpT hsT)).denote) => Qes ρ (e.1, e.2.1)) Bes)
    (hab : SOK P (cpaE MB ab) (fun _ _ => True) Bab) :
    SOK P (cpaE MB (esSetAbort es ab))
      (fun ρ (e : (mapTy (fSortCKA ℓ Pt) (esTy vpT hsT)).denote) => Qes ρ (e.1, e.2.1))
      (Bes + Bab) := by
  dsimp only [esSetAbort]
  refine cpaE_let_noOp (liftReE_pair hes hab) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨es0, ab0⟩, _⟩
      exact hP.2.1)

theorem esSetAbort_esInv {γvT svT ssvT rsvT hsT : CkaT}
    {γOK : ℕ → MapD γvT → Prop}
    {svOK : ℕ → MapD svT → Prop}
    {ssvOK : ℕ → MapD ssvT → Prop}
    {rsvOK : ℕ → MapD rsvT → Prop}
    {rsvCost : MapD rsvT → ℕ}
    {hsOK : ℕ → MapD hsT → Prop}
    {rsvInit rsvStep qep k rawCap mCap ptCap Bmax : ℕ}
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {es : Expr OO Γ (esTy (vpTblTy (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT)) hsT)}
    {ab : Expr OO Γ .bool} {Bes Bab : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun _ (e : CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        EsInv γOK svOK ssvOK rsvOK rsvCost hsOK rsvInit rsvStep qep k rawCap mCap ptCap Bmax e) Bes)
    (hab : SOK P (cpaE MB ab) (fun _ _ => True) Bab) :
    SOK P (cpaE MB (esSetAbort es ab))
      (fun _ (e : CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        EsInv γOK svOK ssvOK rsvOK rsvCost hsOK rsvInit rsvStep qep k rawCap mCap ptCap Bmax e)
      (Bes + Bab) := by
  dsimp only [esSetAbort]
  refine cpaE_let_noOp (liftReE_pair hes hab) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨es0, ab0⟩, _⟩
      exact hP.2.1)

theorem vpSetVR_sessOK {γvT svT ssvT rsvT : CkaT}
    {γOK : ℕ → MapD γvT → Prop}
    {svOK : ℕ → MapD svT → Prop}
    {ssvOK : ℕ → MapD ssvT → Prop}
    {rsvOK : ℕ → MapD rsvT → Prop}
    {rsvCost : MapD rsvT → ℕ}
    {rsvInit rsvStep ptCap k : ℕ}
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Qs : ECtx Γ → CVP ℓ Pt γvT svT ssvT rsvT → Prop}
    {Qv : ECtx Γ →
      (ℕ → Option (MapD rsvT)) → Prop}
    {s : Expr OO Γ (vpTblTy (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT))}
    {vR : Expr OO Γ (.tbl (.opt rsvT))} {Bs Bv : ℕ}
    (hs : SOK P (cpaE MB s) Qs Bs)
    (hv : SOK P (cpaE MB vR) Qv Bv)
    (hInv : ∀ ρ sv, P ρ → Qs ρ sv →
      VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k sv)
    (hVR : ∀ ρ sv vr', P ρ → Qs ρ sv → Qv ρ vr' →
      (∀ j, sv.2.2.2.2.2.2 < j → vr' j = none) ∧
      (∀ j ≤ sv.2.2.2.2.2.2, ∀ rs, vr' j = some rs → rsvOK k rs) ∧
      vrCostSum rsvCost sv.2.2.2.2.2.2 vr' ≤ rsvInit + k * rsvStep) :
    SOK P (cpaE MB (vpSetVR s vR))
      (fun _ sv => VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k sv) (Bs + Bv) := by
  dsimp only [vpSetVR]
  refine cpaE_let_noOp (liftReE_pair hs hv) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩, vrNew⟩, ρ_base⟩
      obtain ⟨h1, h2, _, h4, h5, h6, _, _⟩ := hInv ρ_base _ hP.1 hP.2.1
      obtain ⟨h3', h7', h8'⟩ := hVR ρ_base _ vrNew hP.1 hP.2.1 hP.2.2
      exact ⟨h1, h2, h3', h4, h5, h6, h7', h8'⟩)

theorem vpSetVS_sessOK {γvT svT ssvT rsvT : CkaT}
    {γOK : ℕ → MapD γvT → Prop}
    {svOK : ℕ → MapD svT → Prop}
    {ssvOK : ℕ → MapD ssvT → Prop}
    {rsvOK : ℕ → MapD rsvT → Prop}
    {rsvCost : MapD rsvT → ℕ}
    {rsvInit rsvStep ptCap k : ℕ}
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {s : Expr OO Γ (vpTblTy (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT))}
    {vS : Expr OO Γ (.opt ssvT)} {Bs Bv : ℕ}
    (hs : SOK P (cpaE MB s)
      (fun _ sv => VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k sv) Bs)
    (hv : SOK P (cpaE MB vS)
      (fun _ vo => ∀ ss, vo = some ss → ssvOK k ss) Bv) :
    SOK P (cpaE MB (vpSetVS s vS))
      (fun _ sv => VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k sv) (Bs + Bv) := by
  dsimp only [vpSetVS]
  refine cpaE_let_noOp (liftReE_pair hs hv) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩, vS0⟩, _⟩
      obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := hP.2.1
      exact ⟨h1, h2, h3, h4, h5, hP.2.2, h7, h8⟩)

theorem vpSetΓ_sessOK {γvT svT ssvT rsvT : CkaT}
    {γOK : ℕ → MapD γvT → Prop}
    {svOK : ℕ → MapD svT → Prop}
    {ssvOK : ℕ → MapD ssvT → Prop}
    {rsvOK : ℕ → MapD rsvT → Prop}
    {rsvCost : MapD rsvT → ℕ}
    {rsvInit rsvStep ptCap k : ℕ}
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {s : Expr OO Γ (vpTblTy (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT))}
    {γE : Expr OO Γ γvT} {Bs Bγ : ℕ}
    (hs : SOK P (cpaE MB s)
      (fun _ sv => VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k sv) Bs)
    (hγ : SOK P (cpaE MB γE) (fun _ γv => γOK k γv) Bγ) :
    SOK P (cpaE MB (vpSetΓ s γE))
      (fun _ sv => VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap k sv) (Bs + Bγ) := by
  dsimp only [vpSetΓ]
  refine cpaE_let_noOp (liftReE_pair hs hγ) rfl
    (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩, γNew⟩, _⟩
      obtain ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ := hP.2.1
      exact ⟨h1, h2, h3, hP.2.2, h5, h6, h7, h8⟩)

/-- `mkPartiesE` establishes `VpInv` at `k = 0` for both virtual parties `(vA, vB)` (`B = sum`). -/
theorem mkPartiesE_sessOK {γvT svT ssvT rsvT : CkaT}
    {γOK : ℕ → MapD γvT → Prop}
    {svOK : ℕ → MapD svT → Prop}
    {ssvOK : ℕ → MapD ssvT → Prop}
    {rsvOK : ℕ → MapD rsvT → Prop}
    {rsvCost : MapD rsvT → ℕ}
    {rsvInit rsvStep ptCap : ℕ}
    (hw64 : 64 ≤ w)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {γA γB : Expr OO Γ γvT} {σE : Expr OO Γ svT} {ssB : Expr OO Γ ssvT} {rsA : Expr OO Γ rsvT}
    {BγA BγB Bσ BssB BrsA : ℕ}
    (hγA : SOK P (cpaE MB γA) (fun _ x => γOK 0 x) BγA)
    (hγB : SOK P (cpaE MB γB) (fun _ x => γOK 0 x) BγB)
    (hσ : SOK P (cpaE MB σE) (fun _ x => svOK 0 x) Bσ)
    (hssB : SOK P (cpaE MB ssB) (fun _ x => ssvOK 0 x) BssB)
    (hrsA : SOK P (cpaE MB rsA)
      (fun _ x => rsvOK 0 x ∧ rsvCost x ≤ rsvInit) BrsA) :
    SOK P (cpaE MB (mkPartiesE γA γB σE ssB rsA))
      (fun _ (pair : CVP ℓ Pt γvT svT ssvT rsvT × CVP ℓ Pt γvT svT ssvT rsvT) =>
        VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap 0 pair.1 ∧
        VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep ptCap 0 pair.2)
      (BγA + BγB + Bσ + BssB + BrsA) := by
  have h0 : Fits w 0 := fits_small_of_hw64 hw64 (by norm_num)
  dsimp only [mkPartiesE]
  refine (cpaE_let_noOp
    (liftReE_pair hγA (liftReE_pair hγB (liftReE_pair hσ (liftReE_pair hssB hrsA)))) rfl
    ?_ ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · intro _ _ _
    exact ⟨⟨trivial, trivial, trivial, ⟨trivial, h0, trivial⟩, trivial, trivial, h0⟩,
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, h0⟩⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨γAv, γBv, σv, ssBv, rsAv⟩, _⟩
    obtain ⟨hγAv, hγBv, hσv, hssBv, hrsAv, hrcost⟩ := hP.2
    change rsvCost rsAv ≤ rsvInit at hrcost
    refine ⟨?_, ?_⟩
    · refine ⟨le_rfl, trivial, (fun j hj => ?_), hγAv, hσv, (fun _ h => by cases h),
        (fun j hj rs hrs => ?_), ?_⟩
      · change 0 < j at hj
        have hne : j ≠ 0 := by omega
        change (if j = 0 then some rsAv else none) = none
        simp [hne]
      · change j ≤ 0 at hj
        have hj0 : j = 0 := by omega
        subst hj0
        change (if (0 : ℕ) = 0 then some rsAv else none) = some rs at hrs
        simp only [↓reduceIte, Option.some.injEq] at hrs
        exact hrs ▸ hrsAv
      · change vrCostSum rsvCost 0 (fun i => if i = 0 then some rsAv else none) ≤ rsvInit + 0 * rsvStep
        rw [vrCostSum_zero_tset0]
        omega
    · refine ⟨le_rfl, trivial, (fun _ _ => rfl), hγBv, hσv,
        (fun ss hss => by injection hss with hss; exact hss ▸ hssBv),
        (fun _ _ _ hrs => by cases hrs), ?_⟩
      change vrCostSum rsvCost 0 (fun _ => none) ≤ rsvInit + 0 * rsvStep
      rw [vrCostSum_zero_none]
      exact Nat.zero_le _


/-- `modeCfgEC` `injectFullE` (`B = Be`). -/
theorem modeCfgEC_injectFullE_sessOK (mo : Mode) (htStar : Fits w mo.tStar)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {e : Expr OO Γ .nat} {Be : ℕ}
    (he : SOK P (cpaE MB e) (fun _ _ => True) Be) :
    SOK P (cpaE MB ((modeCfgEC OO mo).injectFullE e))
      (fun _ _ => True) Be := by
  dsimp only [modeCfgEC]
  cases mo.auth with
  | false => exact (liftReE_bool P false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le Be)
  | true =>
      simp only [↓reduceIte]
      exact (liftReE_eqN he (liftReE_nat P mo.tStar htStar)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- `modeCfgEC` `challOKE` (`B = Be`). -/
theorem modeCfgEC_challOKE_sessOK (mo : Mode) (htStar : Fits w mo.tStar)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {e : Expr OO Γ .nat} {Be : ℕ}
    (he : SOK P (cpaE MB e) (fun _ _ => True) Be) :
    SOK P (cpaE MB ((modeCfgEC OO mo).challOKE e))
      (fun _ _ => True) Be := by
  dsimp only [modeCfgEC]
  cases mo.auth with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (liftReE_eqN he (liftReE_nat P mo.tStar htStar)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  | true =>
      simp only [↓reduceIte]
      exact (liftReE_bool P false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le Be)

/-- `modeCfgEC` `challMsgE` (`B = Bb + max Bm1 Bm0`, preserves any message predicate `Qm`!). -/
theorem modeCfgEC_challMsgE_sessOK (mo : Mode)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {Qm : ECtx Γ → CM ℓ Pt → Prop}
    {e : Expr OO Γ .nat} {b : Expr OO Γ .bool} {m0 m1 : Expr OO Γ (.base .msg)}
    {Bb Bm0 Bm1 : ℕ}
    (hb : SOK P (cpaE MB b) (fun _ _ => True) Bb)
    (hm0 : SOK P (cpaE MB m0) Qm Bm0)
    (hm1 : SOK P (cpaE MB m1) Qm Bm1) :
    SOK P (cpaE MB ((modeCfgEC OO mo).challMsgE e b m0 m1))
      Qm (Bb + max Bm1 Bm0) := by
  dsimp only [modeCfgEC, Fig8CkaEngineSOK.cpaE, compilePureAuxExpr]
  exact liftReE_ite_u hb
    (hm1.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left _ _))
    (hm0.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right _ _))

/-- Bucket-auth `validGuessE Δ (optNatLit tL) t` `injectFullE` cert (`B = Bt`). -/
theorem validGuessE_optNatLit_sessOK (Δ : ℕ) (tL : Option ℕ)
    (hΔ : Fits w Δ) (htL : ∀ l, tL = some l → Fits w (l + Δ))
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {t : Expr OO Γ .nat} {Bt : ℕ}
    (ht : SOK P (cpaE MB t) (fun _ _ => True) Bt) :
    SOK P (cpaE MB (validGuessE Δ (optNatLit tL) t))
      (fun _ _ => True) Bt := by
  have htLo : SOK P (cpaE MB (optNatLit (Γ' := Γ) tL))
      (fun _ o => ∀ l, o = some l → Fits w (l + Δ)) 0 :=
    cpaMB_noOp (optNatLit (Γ' := Γ) tL)
      (by cases tL <;> rfl)
      (fun ρ _ _ => exprFitsW_optNatLit_cpa tL ρ fun l hl =>
        lt_of_le_of_lt (Nat.le_add_right l Δ) (htL l hl))
      (fun _ _ _ => by cases tL with
        | none => intro _ h; cases h
        | some l0 => intro l hl; injection hl with hl; subst hl; exact htL l0 rfl)
  dsimp only [validGuessE]
  refine (cpaE_let_noOp (Q := fun _ _ => True) (liftReE_pair htLo ht) rfl
    ?_ (fun _ _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  intro ρ hP _
  rcases ρ with _ | ⟨⟨tLo, tv⟩, _⟩
  dsimp only [compilePureAuxExpr, exprFitsW, Expr.eval, Expr.v0, Env.get]
  refine ⟨trivial, ?_⟩
  cases h : tLo with
  | none => exact trivial
  | some l => exact ⟨trivial, trivial, hΔ, hP.2.1 l h⟩

/-! ## §2. Monadic `SM/Engine` Handlers (`vSendStep1C` .. `implEC`) -/

section EngineMonadicHandlers

variable {γvT svT ssvT rsvT hsT : Ty (Fig8CkaSig ℓ Pt)}
  {γOK : ℕ → (mapTy (fSortCKA ℓ Pt) γvT).denote → Prop}
  {svOK : ℕ → (mapTy (fSortCKA ℓ Pt) svT).denote → Prop}
  {ssvOK : ℕ → (mapTy (fSortCKA ℓ Pt) ssvT).denote → Prop}
  {rsvOK : ℕ → (mapTy (fSortCKA ℓ Pt) rsvT).denote → Prop}
  {rsvCost : (mapTy (fSortCKA ℓ Pt) rsvT).denote → ℕ}
  {hsOK : ℕ → (mapTy (fSortCKA ℓ Pt) hsT).denote → Prop}
  {rsvInit rsvStep : ℕ}

local notation "vpT" =>
  vpTblTy (KC := BitVec 256) (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (CCoins := BitVec 256) (T := Pt) (I := Pt) (KR := BitVec 256) (RSt := BitVec 256)
    (K := BitVec 256) (SS := CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (RS := CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (M := CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)
    (E := ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT)

local notation "cpaMB_noOp_eq" => cpaMB_noOp_eq₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "sessOK_le" => sessOK_le₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "sessOK_conseqQ" => sessOK_conseqQ₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "sessOK_leE" => sessOK_leE₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "sessOK_conseqQE" => sessOK_conseqQE₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_some" => cpaMB_some₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_not" => cpaMB_not₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_and" => cpaMB_and₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_bool" => cpaMB_bool₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_unit" => cpaMB_unit₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_none" => cpaMB_none₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_inl" => cpaMB_inl₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "cpaMB_inr" => cpaMB_inr₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac)
local notation "liftReE_pair" => Fig8CkaLiftE.liftReE_pair (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_some" => Fig8CkaLiftE.liftReE_some (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_none" => Fig8CkaLiftE.liftReE_none (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_inl" => Fig8CkaLiftE.liftReE_inl (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_inr" => Fig8CkaLiftE.liftReE_inr (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_unit" => Fig8CkaLiftE.liftReE_unit (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_bool" => Fig8CkaLiftE.liftReE_bool (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_not" => Fig8CkaLiftE.liftReE_not (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_and" => Fig8CkaLiftE.liftReE_and (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_ite_u" => Fig8CkaLiftE.liftReE_ite_u (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (A := A) (Wd := Wd)
local notation "liftReE_compilePureAuxExpr_op" => Fig8CkaLiftE.liftReE_compilePureAuxExpr_op (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd)

local notation "VPI" => VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep
local notation "ESI" => EsInv γOK svOK ssvOK rsvOK rsvCost hsOK rsvInit rsvStep
local notation "CGSI" => fun ptCap k => CgsInv (VPI ptCap k)
local notation "HdrT" => ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ) (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
local notation "HdrCtT" => ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ) (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
local notation "PsT" => ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ) (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
local notation "SMQT" => ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ) (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)

/-- Transparent `startSend` hook `SessOK` obligation. -/
abbrev StartSendSpec (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (qep k rawCap mCap ptCap Bmax BstartSend : ℕ)
    (hsMid : MapD hsT → Prop) (rOK : Option (BitVec 256) → Prop) : Prop :=
  ∀ {Γh : List CkaT} {Ph : ECtx Γh → Prop}
    (hE : Expr OO Γh hsT) (ctxE : Expr OO Γh (cGsTy vpT)) (pE : Expr OO Γh .bool)
    (tE : Expr OO Γh .nat) (γE : Expr OO Γh γvT) (σE : Expr OO Γh svT)
    (rE : Expr OO Γh (.opt (.base .ccoins))),
    SOK Ph (cpaE MB hE) (fun _ hv => hsOK k hv) 0 →
    SOK Ph (cpaE MB ctxE) (fun _ gv => CGSI ptCap k qep (k + 1) rawCap mCap ptCap Bmax gv) 0 →
    SOK Ph (cpaE MB pE) (fun _ _ => True) 0 →
    SOK Ph (cpaE MB tE) (fun _ tv => tv ≤ k + 1) 0 →
    SOK Ph (cpaE MB γE) (fun _ γv => γOK k γv) 0 →
    SOK Ph (cpaE MB σE) (fun _ σv => svOK k σv) 0 →
    SOK Ph (cpaE MB rE) (fun _ rv => rOK rv) 0 →
    SOK Ph (cpaC MB (hk.startSend hE ctxE pE tE γE σE rE))
      (fun _ y => hsMid y.2 ∧ ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
        (BitCodec.encode T').length ≤ ptCap ∧ γOK (k + 1) γ' ∧ svOK (k + 1) σ' ∧ ssvOK k ss)
      BstartSend

/-- Transparent `fsSend` hook `SessOK` obligation. -/
abbrev FsSendSpec (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (qep k rawCap mCap ptCap Bmax BfsSend : ℕ)
    (hsMid : MapD hsT → Prop) (mOK : CM ℓ Pt → Prop)
    (pairOK : Option (CM ℓ Pt × CM ℓ Pt) → Prop) (ctOK : (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop) : Prop :=
  ∀ {Γh : List CkaT} {Ph : ECtx Γh → Prop}
    (hE : Expr OO Γh hsT) (ctxE : Expr OO Γh (cGsTy vpT)) (pE : Expr OO Γh .bool)
    (tE : Expr OO Γh .nat) (ssE : Expr OO Γh ssvT) (hdrE : Expr OO Γh HdrT)
    (mE : Expr OO Γh (.base .msg)) (pairE : Expr OO Γh (.opt (.prod (.base .msg) (.base .msg)))),
    SOK Ph (cpaE MB hE) (fun _ hv => hsMid hv) 0 →
    SOK Ph (cpaE MB ctxE) (fun _ gv => CGSI ptCap k qep (k + 1) rawCap mCap ptCap Bmax gv) 0 →
    SOK Ph (cpaE MB pE) (fun _ _ => True) 0 →
    SOK Ph (cpaE MB tE) (fun _ tv => tv ≤ k + 1) 0 →
    SOK Ph (cpaE MB ssE) (fun _ ssv => ssvOK k ssv) 0 →
    SOK Ph (cpaE MB hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe ptCap hd.2) 0 →
    SOK Ph (cpaE MB mE) (fun _ mv => mOK mv) 0 →
    SOK Ph (cpaE MB pairE) (fun _ pv => pairOK pv) 0 →
    SOK Ph (cpaC MB (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE))
      (fun _ y => hsOK (k + 1) y.2 ∧ ∀ v' ct, y.1 = some (v', ct) → ssvOK (k + 1) v' ∧ ctOK ct)
      BfsSend

/-- Transparent `startRecv` hook `SessOK` obligation. -/
abbrev StartRecvSpec (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (qep k rawCap mCap ptCap wPtCap Bmax BstartRecv : ℕ) (hsMid : MapD hsT → Prop) : Prop :=
  ∀ {Γh : List CkaT} {Ph : ECtx Γh → Prop}
    (hE : Expr OO Γh hsT) (ctxE : Expr OO Γh (cGsTy vpT)) (pE : Expr OO Γh .bool)
    (tE : Expr OO Γh .nat) (γE : Expr OO Γh γvT) (σE : Expr OO Γh svT) (tnE : Expr OO Γh (.base .t)),
    SOK Ph (cpaE MB hE) (fun _ hv => hsOK k hv) 0 →
    SOK Ph (cpaE MB ctxE) (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) 0 →
    SOK Ph (cpaE MB pE) (fun _ _ => True) 0 →
    SOK Ph (cpaE MB tE) (fun _ tv => tv ≤ k + 1) 0 →
    SOK Ph (cpaE MB γE) (fun _ γv => γOK k γv) 0 →
    SOK Ph (cpaE MB σE) (fun _ σv => svOK k σv) 0 →
    SOK Ph (cpaE MB tnE) (fun _ tnv => (BitCodec.encode tnv).length ≤ wPtCap) 0 →
    SOK Ph (cpaC MB (hk.startRecv hE ctxE pE tE γE σE tnE))
      (fun _ (y : Option (Option (MapD γvT × MapD svT × MapD rsvT)) × MapD hsT) =>
        hsMid y.2 ∧ ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) →
          γOK k γ' ∧ svOK k σ' ∧ rsvOK k rs ∧ rsvCost rs = 0)
      BstartRecv

/-- Transparent `fsRecv` hook `SessOK` obligation (parameterized by the `rsE` postcondition). -/
abbrev FsRecvSpec (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv : ℕ)
    (hsMid : MapD hsT → Prop) (rrMsgOK : ℕ × CM ℓ Pt → Prop)
    (rsReq : ∀ {Γh : List CkaT}, Expr OO Γh rsvT → ECtx Γh → MapD rsvT → Prop) : Prop :=
  ∀ {Γh : List CkaT} {Ph : ECtx Γh → Prop}
    (hE : Expr OO Γh hsT) (ctxE : Expr OO Γh (cGsTy vpT)) (pE : Expr OO Γh .bool)
    (tE : Expr OO Γh .nat) (rsE : Expr OO Γh rsvT) (hdrE : Expr OO Γh HdrT)
    (eE : Expr OO Γh (.base .ct)) (recE : Expr OO Γh (.opt cRecTy)),
    SOK Ph (cpaE MB hE) (fun _ hv => hsMid hv) 0 →
    SOK Ph (cpaE MB ctxE) (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) 0 →
    SOK Ph (cpaE MB pE) (fun _ _ => True) 0 →
    SOK Ph (cpaE MB tE) (fun _ tv => tv ≤ k + 1) 0 →
    SOK Ph (cpaE MB rsE) (rsReq rsE) 0 →
    SOK Ph (cpaE MB hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe wPtCap hd.2) 0 →
    SOK Ph (cpaE MB eE) (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ wLen) 0 →
    SOK Ph (cpaE MB recE) (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep k rawCap mCap ptCap r1) 0 →
    SOK Ph (cpaC MB (hk.fsRecv hE ctxE pE tE rsE hdrE eE recE))
      (fun ρh (y : Option (Option (MapD rsvT × ℕ × CM ℓ Pt)) × MapD hsT) =>
        hsOK (k + 1) y.2 ∧ ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
          rsvOK (k + 1) v' ∧ rsvCost v' ≤ rsvCost ((compilePureAuxExpr MB rsE).eval ρh) + rsvStep ∧
          rrMsgOK (idx, mOut))
      BfsRecv

/-- Transparent `commit` hook `SessOK` obligation. -/
abbrev CommitSpec (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (qep k rawCap mCap ptCap Bmax Bcommit : ℕ) : Prop :=
  ∀ {Γh : List CkaT} {Ph : ECtx Γh → Prop}
    (hE : Expr OO Γh hsT) (ctxE : Expr OO Γh (cGsTy vpT)) (pE : Expr OO Γh .bool)
    (oldE newE : Expr OO Γh vpT),
    SOK Ph (cpaE MB hE) (fun _ hv => hsOK (k + 1) hv) 0 →
    SOK Ph (cpaE MB ctxE) (fun _ gv => CGSI ptCap (k + 1) qep (k + 1) rawCap mCap ptCap Bmax gv) 0 →
    SOK Ph (cpaE MB pE) (fun _ _ => True) 0 →
    SOK Ph (cpaE MB oldE) (fun _ ov => VPI ptCap k ov) 0 →
    SOK Ph (cpaE MB newE) (fun _ nv => VPI ptCap (k + 1) nv) 0 →
    SOK Ph (cpaC MB (hk.commit hE ctxE pE oldE newE))
      (fun _ (y : Option (CVP ℓ Pt γvT svT ssvT rsvT) × MapD hsT) =>
        hsOK (k + 1) y.2 ∧ ∀ new', y.1 = some new' → VPI ptCap (k + 1) new')
      Bcommit

/-- Transparent `reveal` hook `SessOK` obligation. -/
abbrev RevealSpec (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (qep k rawCap mCap ptCap Bmax Breveal : ℕ) (psOK : CPS ℓ Pt → Prop) : Prop :=
  ∀ {Γh : List CkaT} {Ph : ECtx Γh → Prop}
    (hE : Expr OO Γh hsT) (ctxE : Expr OO Γh (cGsTy vpT)) (pE : Expr OO Γh .bool)
    (vpE : Expr OO Γh vpT),
    SOK Ph (cpaE MB hE) (fun _ hv => hsOK k hv) 0 →
    SOK Ph (cpaE MB ctxE) (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) 0 →
    SOK Ph (cpaE MB pE) (fun _ _ => True) 0 →
    SOK Ph (cpaE MB vpE) (fun _ v => VPI ptCap k v) 0 →
    SOK Ph (cpaC MB (hk.reveal hE ctxE pE vpE))
      (fun _ (y : Option (CPS ℓ Pt) × MapD hsT) =>
        hsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → psOK st)
      Breveal

local notation "StartSendH" => StartSendSpec (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK) (ssvOK := ssvOK) (rsvOK := rsvOK) (rsvCost := rsvCost) (hsOK := hsOK) (rsvInit := rsvInit) (rsvStep := rsvStep)
local notation "FsSendH" => FsSendSpec (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK) (ssvOK := ssvOK) (rsvOK := rsvOK) (rsvCost := rsvCost) (hsOK := hsOK) (rsvInit := rsvInit) (rsvStep := rsvStep)
local notation "StartRecvH" => StartRecvSpec (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK) (ssvOK := ssvOK) (rsvOK := rsvOK) (rsvCost := rsvCost) (hsOK := hsOK) (rsvInit := rsvInit) (rsvStep := rsvStep)
local notation "FsRecvH" => FsRecvSpec (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK) (ssvOK := ssvOK) (rsvOK := rsvOK) (rsvCost := rsvCost) (hsOK := hsOK) (rsvInit := rsvInit) (rsvStep := rsvStep)
local notation "CommitH" => CommitSpec (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK) (ssvOK := ssvOK) (rsvOK := rsvOK) (rsvCost := rsvCost) (hsOK := hsOK) (rsvInit := rsvInit) (rsvStep := rsvStep)
local notation "RevealH" => RevealSpec (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK) (ssvOK := ssvOK) (rsvOK := rsvOK) (rsvCost := rsvCost) (hsOK := hsOK) (rsvInit := rsvInit) (rsvStep := rsvStep)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem vpStep (hMono : InvMono γOK svOK ssvOK rsvOK hsOK) {ptCap k : ℕ}
    {v : CVP ℓ Pt γvT svT ssvT rsvT} (hv : VPI ptCap k v) : VPI ptCap (k + 1) v :=
  hv.mono (Nat.le_succ k) (fun _ => hMono.γ_mono (Nat.le_succ k))
    (fun _ => hMono.sv_mono (Nat.le_succ k)) (fun _ => hMono.ssv_mono (Nat.le_succ k))
    (fun _ => hMono.rsv_mono (Nat.le_succ k))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem cgsStep (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    {qep k kG kG' rawCap mCap ptCap Bmax : ℕ} (hk : kG ≤ kG')
    {g : CGs ℓ Pt (CVP ℓ Pt γvT svT ssvT rsvT)}
    (hg : CGSI ptCap k qep kG rawCap mCap ptCap Bmax g) :
    CGSI ptCap (k + 1) qep kG' rawCap mCap ptCap Bmax g :=
  hg.mono_vp (fun _ => vpStep hMono) hk

local macro "cpaProj" e:term:max hno:term:max hpost:term:max : term =>
  `(cpaMB_noOp $e (by exact $hno) (fun _ _ _ => by exact trivial) $hpost)

local macro "cpaTriv" e:term:max : term =>
  `(cpaMB_noOp $e (by exact rfl) (fun _ _ _ => by exact trivial) (fun _ _ _ => trivial))

local macro "peel " r:ident n:num : tactic => do
  let e ← `(Lean.Parser.Tactic.elimTarget| $r:ident)
  match n.getNat with
  | 1 => `(tactic| rcases $e with _ | ⟨_, _⟩)
  | 2 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _⟩⟩)
  | 3 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
  | 4 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩)
  | 5 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩)
  | 6 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩)
  | 7 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩)
  | _ => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩)

local macro "cP" n:num f:term:max : term =>
  `(cpaProj _ rfl (fun ρ hP _ => by peel ρ $n; exact $f hP))
local macro "cPE" n:num e:term:max f:term:max : term =>
  `(cpaProj $e rfl (fun ρ hP _ => by peel ρ $n; exact $f hP))
local macro "cPR" n:num f:term:max : term =>
  `(cpaProj _ rfl (fun ρ hP _ => by have _hx := $f ρ hP; peel ρ $n; exact _hx))

private theorem abortWin_ok {Γ : List CkaT} {P : ECtx Γ → Prop} {esE : Expr OO Γ (esTy vpT hsT)}
    (hes : SOK P (cpaE MB esE) (fun _ _ => True) 0) :
    SOK P (cpaE MB (orE (esAbort esE) (cGsWin (esG esE)))) (fun _ _ => True) 0 :=
  (cpaMB_orE ((Fig8CkaLiftE.liftReE_snd (Fig8CkaLiftE.liftReE_snd hes)) <~T le_rfl)
    ((Fig8CkaLiftE.liftReE_fst (Fig8CkaLiftE.liftReE_snd (Fig8CkaLiftE.liftReE_snd
      (Fig8CkaLiftE.liftReE_fst hes)))) <~T le_rfl)) <~T (by omega)

private theorem pGetSt_ok {qep k kG rawCap mCap ptCap Bmax : ℕ}
    {Γ : List CkaT} {P : ECtx Γ → Prop}
    {sE : Expr OO Γ (cGsTy vpT)} {pE : Expr OO Γ .bool}
    (hs : SOK P (cpaE MB sE) (fun _ gv => CGSI ptCap k qep kG rawCap mCap ptCap Bmax gv) 0)
    (hp : SOK P (cpaE MB pE) (fun _ _ => True) 0) :
    SOK P (cpaE MB (pGet (cGsSt sE) pE)) (fun _ sv => VPI ptCap k sv) 0 := by
  dsimp only [pGet, cGsSt]
  exact (cpaE_let_noOp (sMac := sMac) (qMac := qMac) (liftReE_pair (Fig8CkaLiftE.liftReE_fst hs) hp) rfl
    (fun ρ _ _ => by rcases ρ with _ | ⟨⟨_, pb⟩, _⟩; change Bool at pb; exact ⟨trivial, by cases pb <;> exact trivial⟩)
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨st, pb⟩, _⟩
      obtain ⟨_, hg, rfl⟩ := hP.2.1
      change Bool at pb
      cases pb <;> [exact hg.1; exact hg.2.1])) <~ (by omega : 0 + 0 ≤ 0)

private theorem retNoneEs_ok (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    {outT : CkaT} {qep k rawCap mCap ptCap Bmax B : ℕ}
    {Qout : MapD outT → Prop} {Γ : List CkaT} {P : ECtx Γ → Prop}
    {esE : Expr OO Γ (esTy vpT hsT)}
    (hes : SOK P (cpaE MB esE) (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) 0) :
    SOK P (cpaC MB (.ret (.pair (Expr.none (t := outT)) esE)))
      (fun _ (out : Option (MapD outT) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧ ∀ x, out.1 = some x → Qout x) B :=
  (cpaMB_ret (cpaMB_pair (cpaMB_none outT (P := P)) hes)).conseq (fun _ h => h)
    (fun _ _ _ ⟨ho, he⟩ => ⟨he.mono hMono (Nat.le_succ k), fun _ hx => by rw [ho] at hx; cases hx⟩) (Nat.zero_le _)

private theorem retAbortEs_ok (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    {outT : CkaT} {qep k rawCap mCap ptCap Bmax B : ℕ}
    {Qout : MapD outT → Prop} {Γ : List CkaT} {P : ECtx Γ → Prop}
    {esE : Expr OO Γ (esTy vpT hsT)}
    (hes : SOK P (cpaE MB esE) (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) 0) :
    SOK P (cpaC MB (.ret (.pair (Expr.none (t := outT)) (esSetAbort esE (.bool true)))))
      (fun _ (out : Option (MapD outT) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧ ∀ x, out.1 = some x → Qout x) B :=
  (cpaMB_ret (cpaMB_pair (cpaMB_none outT (P := P))
    (esSetAbort_esInv (sMac := sMac) (qMac := qMac)
      (hes.conseq (fun _ h => h) (fun _ _ _ h => h.mono hMono (Nat.le_succ k)) le_rfl)
      (cpaMB_bool P true)))).conseq (fun _ h => h)
    (fun _ _ _ ⟨ho, he⟩ => ⟨he, fun _ hx => by rw [ho] at hx; cases hx⟩) (Nat.zero_le _)

private theorem retNoneEsSetH_ok (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    {outT : CkaT} {qep k rawCap mCap ptCap Bmax B : ℕ}
    {Qout : MapD outT → Prop} {Γ : List CkaT} {P : ECtx Γ → Prop}
    {esE : Expr OO Γ (esTy vpT hsT)} {hE : Expr OO Γ hsT}
    (hes : SOK P (cpaE MB esE) (fun _ (ev : CES ℓ Pt γvT svT ssvT rsvT hsT) => CGSI ptCap k qep k rawCap mCap ptCap Bmax ev.1) 0)
    (hh : SOK P (cpaE MB hE) (fun _ hv => hsOK (k + 1) hv) 0) :
    SOK P (cpaC MB (.ret (.pair (Expr.none (t := outT)) (esMk (esG esE) hE (.bool true)))))
      (fun _ (out : Option (MapD outT) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧ ∀ x, out.1 = some x → Qout x) B :=
  (cpaMB_ret (cpaMB_pair (cpaMB_none outT (P := P))
    (esMk_sessOK (sMac := sMac) (qMac := qMac) (g := esG esE)
      ((Fig8CkaLiftE.liftReE_fst hes).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, h, heq⟩ => heq ▸ cgsStep hMono (Nat.le_succ k) h) le_rfl)
      hh (cpaMB_bool P true)))).conseq
    (fun _ h => h) (fun _ _ _ ⟨ho, hg, hh', _⟩ => ⟨⟨hg, hh'⟩, fun _ hx => by rw [ho] at hx; cases hx⟩)
    (Nat.zero_le _)

private theorem retRejInl_ok {qep k rawCap mCap ptCap Bmax B : ℕ}
    {rrMsgOK : ℕ × CM ℓ Pt → Prop} {Γ : List CkaT} {P : ECtx Γ → Prop}
    {esOutE : Expr OO Γ (esTy vpT hsT)}
    (hes : SOK P (cpaE MB esOutE) (fun _ ev => ESI qep (k + 1) rawCap mCap ptCap Bmax ev) 0) :
    SOK P (cpaC MB (.ret (.pair (.some (.inl (u := (.prod .nat (.prod .nat (.opt (.base .msg))) : CkaT)) .unit)) esOutE)))
      (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m'))) B :=
  (cpaMB_ret (cpaMB_pair (cpaMB_some (cpaMB_inl (.prod .nat (.prod .nat (.opt (.base .msg)))) (cpaMB_unit P))) hes)).conseq
    (fun _ h => h)
    (fun _ _ _ ⟨⟨_, ⟨_, _, huEq⟩, hoEq⟩, he⟩ =>
      ⟨he, fun _ hEq _ _ _ hInr => by rw [hoEq] at hEq; injection hEq with hEq; rw [← hEq, huEq] at hInr; cases hInr⟩)
    (Nat.zero_le _)

/-- **`vSendStep1C`** (`B = Bh + Bctx + Bp + Bs + Br + BstartSend`). -/
theorem vSendStep1C_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {qep k rawCap mCap ptCap Bmax BstartSend : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1))
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv)
    {rOK : Option (BitVec 256) → Prop}
    (hStartSend : StartSendH hk qep k rawCap mCap ptCap Bmax BstartSend hsMid rOK)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {h : Expr OO Γ hsT} {ctx : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool}
    {s : Expr OO Γ vpT} {r : Expr OO Γ (.opt (.base .ccoins))}
    {Bh Bctx Bp Bs Br : ℕ}
    (hh : SOK P (cpaE MB h) (fun _ hv => hsOK k hv) Bh)
    (hctx : SOK P (cpaE MB ctx)
      (fun _ gv => CGSI ptCap k qep (k + 1) rawCap mCap ptCap Bmax gv) Bctx)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hs : SOK P (cpaE MB s)
      (fun _ sv => VPI ptCap k sv) Bs)
    (hr : SOK P (cpaE MB r) (fun _ rv => rOK rv) Br) :
    SOK P (cpaC MB (vSendStep1C hk h ctx p s r))
      (fun _ (out : Option (CVP ℓ Pt γvT svT ssvT rsvT) × MapD hsT) =>
        hsMid out.2 ∧
        ∀ s1, out.1 = some s1 →
          VPI ptCap (k + 1) s1 ∧
          (∀ ss, s1.2.2.1 = some ss → ssvOK k ss))
      (Bh + Bctx + Bp + Bs + Br + BstartSend) := by
  have h1 : Fits w 1 := fits_small_of_hw64 hw64 (by norm_num)
  dsimp only [vSendStep1C]
  refine (cpaMB_let (Bb := BstartSend) (cpaMB_pair hh (cpaMB_pair hctx (cpaMB_pair hp (cpaMB_pair hs hr)))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod hsT (.prod (cGsTy vpT) (.prod .bool (.prod vpT (.opt (.base .ccoins)))))
  let s0E : Expr OO (tupTy :: Γ) vpT := .fst (.snd (.snd (.snd (.var .zero))))
  have hCond : SOK P1 (cpaE MB (sendsInE (vpId s0E) (.add (vpTcurNat s0E) (.nat 1)))) (fun _ _ => True) 0 :=
    cpaMB_noOp _ rfl (fun ρ hP _ => by
      peel ρ 1
      exact exprFitsW_sendsInE hw64 _ _ _ trivial ⟨trivial, h1, lt_of_le_of_lt (Nat.add_le_add_right hP.2.2.2.2.1.1 1) hk1⟩)
      (fun _ _ _ => trivial)
  refine (cpaMB_ite_u (Bbody := BstartSend) hCond ?_ ?_) <~ (by omega)
  · have hCall := hStartSend (Γh := tupTy :: Γ) (Ph := P1)
      (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
      (.add (vpTcurNat s0E) (.nat 1)) (vpΓ s0E) (vpRoot s0E) (.snd (.snd (.snd (.snd (.var .zero)))))
      (cP 1 (·.2.1)) (cP 1 (·.2.2.1)) (cpaTriv _)
      (cpaMB_noOp _ rfl
        (fun ρ hP _ => by peel ρ 1; exact ⟨trivial, h1, lt_of_le_of_lt (Nat.add_le_add_right hP.2.2.2.2.1.1 1) hk1⟩)
        (fun ρ hP _ => by peel ρ 1; exact Nat.add_le_add_right hP.2.2.2.2.1.1 1))
      (cP 1 (·.2.2.2.2.1.2.2.2.1)) (cP 1 (·.2.2.2.2.1.2.2.2.2.1)) (cP 1 (·.2.2.2.2.2))
    refine (cpaMB_bind (Bb := 0) hCall ?_) <~ (by omega)
    let resTy : CkaT := .prod (.opt (.prod γvT (.prod (.base .t) (.prod svT ssvT)))) hsT
    refine (cpaMB_caseOpt (Bbody := 0)
      (Qa := fun _ (x : MapD γvT × Pt × MapD svT × MapD ssvT) =>
        (BitCodec.encode x.2.1).length ≤ ptCap ∧ γOK (k + 1) x.1 ∧ svOK (k + 1) x.2.2.1 ∧ ssvOK k x.2.2.2)
      (cpaMB_noOp_eq (.fst (Expr.var (Γ := resTy :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
      (fun ρ' ⟨γ', T', σ', ss⟩ hP hEq => by peel ρ' 1; exact hP.2.2 γ' T' σ' ss hEq.symm)
      (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ' hP _ => by peel ρ' 1; exact ⟨hP.1.2.1, fun _ hs1 => by cases hs1⟩))) ?_) <~ (by omega)
    refine cpaMB_ret (cpaMB_noOp _ rfl
      (fun ρ'' hP _ => by
        peel ρ'' 3
        exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial,
          ⟨trivial, h1, lt_of_le_of_lt (Nat.add_le_add_right hP.1.1.2.2.2.2.1.1 1) hk1⟩⟩, trivial⟩) ?_)
    intro ρ'' hP _
    rcases ρ'' with _ | ⟨⟨γ', T', σ', ss⟩, _ | ⟨⟨_, h1v⟩, _ | ⟨⟨_, _, _, ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩, _⟩, _⟩⟩⟩
    change ℕ at tc0
    have hvp0 : VPI ptCap k (id0, rt0, vs0, vr0, γ0, cur0, tc0) := hP.1.1.2.2.2.2.1
    dsimp only [VpInv] at hvp0
    obtain ⟨htc, _, hvrNone, _, _, _, hvrOK, hvrSum⟩ := hvp0
    obtain ⟨hTLen, hγ', hσ', hss'⟩ := hP.2
    refine ⟨hP.1.2.1, fun s1 hs1 => ?_⟩
    injection hs1 with hs1; subst hs1
    change VPI ptCap (k + 1) (id0, σ', some ss, vr0, γ', some T', tc0 + 1) ∧
      ∀ ss0, some ss = some ss0 → ssvOK k ss0
    refine ⟨⟨Nat.add_le_add_right htc 1, hTLen, (fun j hj => hvrNone j (Nat.lt_trans (Nat.lt_succ_self tc0) hj)), hγ', hσ',
      (fun ss0 hss0 => by injection hss0 with hss0; exact hMono.ssv_mono (Nat.le_succ k) (hss0 ▸ hss')),
      (fun j hj rs hrs => by
        dsimp only at hrs
        by_cases hjeq : j = tc0 + 1
        · subst hjeq; rw [hvrNone (tc0 + 1) (Nat.lt_succ_self tc0)] at hrs; cases hrs
        · exact hMono.rsv_mono (Nat.le_succ k) (hvrOK j (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hj hjeq)) rs hrs)),
      by rw [vrCostSum_step_none rsvCost tc0 vr0 (hvrNone (tc0 + 1) (Nat.lt_succ_self tc0))]
         exact le_trans hvrSum (Nat.add_le_add_left (Nat.mul_le_mul_right rsvStep (Nat.le_succ k)) rsvInit)⟩,
      fun ss0 hss0 => by injection hss0 with hss0; exact hss0 ▸ hss'⟩
  · exact (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
      peel ρ 1; exact ⟨hMid0 _ hP.2.1, fun s1 hs1 => by
        injection hs1 with hs1; subst hs1; exact ⟨vpStep hMono hP.2.2.2.2.1, hP.2.2.2.2.1.2.2.2.2.2.1⟩⟩))) <~ (Nat.zero_le _)

/-- **`vSendC`** (`B = Bh + Bctx + Bp + Bs + Bm + Bpair + Br + BstartSend + max BdefE BfsSend`). -/
theorem vSendC_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {qep k rawCap mCap ptCap Bmax BstartSend BfsSend bBL bU64 bBV : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1))
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv)
    (hMid1 : ∀ hv, hsMid hv → hsOK (k + 1) hv)
    (hBL : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ bBL)
    (hU64 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ bU64)
    (hBV : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ bBV)
    {rOK : Option (BitVec 256) → Prop}
    {mOK : CM ℓ Pt → Prop}
    {pairOK : Option (CM ℓ Pt × CM ℓ Pt) → Prop}
    {ctOK : (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    (hDefCt : ctOK (0, (([], 0#64), 0#256)))
    (hStartSend : StartSendH hk qep k rawCap mCap ptCap Bmax BstartSend hsMid rOK)
    (hFsSend : FsSendH hk qep k rawCap mCap ptCap Bmax BfsSend hsMid mOK pairOK ctOK)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {h : Expr OO Γ hsT} {ctx : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool}
    {s : Expr OO Γ vpT} {m : Expr OO Γ (.base .msg)}
    {pair : Expr OO Γ (.opt (.prod (.base .msg) (.base .msg)))}
    {r : Expr OO Γ (.opt (.base .ccoins))}
    {Bh Bctx Bp Bs Bm Bpair Br : ℕ}
    (hh : SOK P (cpaE MB h) (fun _ hv => hsOK k hv) Bh)
    (hctx : SOK P (cpaE MB ctx)
      (fun _ gv => CGSI ptCap k qep (k + 1) rawCap mCap ptCap Bmax gv) Bctx)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hs : SOK P (cpaE MB s)
      (fun _ sv => VPI ptCap k sv) Bs)
    (hm : SOK P (cpaE MB m) (fun _ mv => mOK mv) Bm)
    (hpair : SOK P (cpaE MB pair) (fun _ pv => pairOK pv) Bpair)
    (hr : SOK P (cpaE MB r) (fun _ rv => rOK rv) Br) :
    SOK P (cpaC MB (vSendC hk h ctx p s m pair r))
      (fun _ (out : Option (CVP ℓ Pt γvT svT ssvT rsvT × CHdrCt ℓ Pt) ×
          MapD hsT) =>
        hsOK (k + 1) out.2 ∧
        ∀ s' hc, out.1 = some (s', hc) →
          VPI ptCap (k + 1) s' ∧
          hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2)
      (Bh + Bctx + Bp + Bs + Bm + Bpair + Br + BstartSend + max (bBL + bU64 + bBV) BfsSend) := by
  dsimp only [vSendC]
  refine (cpaMB_let (Bb := BstartSend + max (bBL + bU64 + bBV) BfsSend)
    (cpaMB_pair hh (cpaMB_pair hctx (cpaMB_pair hp (cpaMB_pair hs (cpaMB_pair hm (cpaMB_pair hpair hr)))))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod hsT (.prod (cGsTy vpT) (.prod .bool (.prod vpT
      (.prod (.base .msg) (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins)))))))
  have hStep1 := vSendStep1C_sessOK hMono hk hw64 hk1 hMid0 hStartSend (Γ := tupTy :: Γ) (P := P1)
    (cPE 1 (.fst (.var .zero)) (·.2.1)) (cPE 1 (.fst (.snd (.var .zero))) (·.2.2.1))
    (cpaTriv (.fst (.snd (.snd (.var .zero))))) (cPE 1 (.fst (.snd (.snd (.snd (.var .zero))))) (·.2.2.2.2.1))
    (cPE 1 (.snd (.snd (.snd (.snd (.snd (.snd (.var .zero))))))) (·.2.2.2.2.2.2.2))
  refine (cpaMB_bind (Bb := max (bBL + bU64 + bBV) BfsSend) hStep1 ?_) <~ (by omega)
  let step1Ty : CkaT := .prod (.opt vpT) hsT
  refine (cpaMB_caseOpt (Bbody := max (bBL + bU64 + bBV) BfsSend)
    (Qa := fun _ (s1 : CVP ℓ Pt γvT svT ssvT rsvT) =>
      VPI ptCap (k + 1) s1 ∧ (∀ ss, s1.2.2.1 = some ss → ssvOK k ss))
    (cpaMB_noOp_eq (.fst (Expr.var (Γ := step1Ty :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ' s1 hP hEq => by peel ρ' 1; exact hP.2.2 s1 hEq.symm)
    ((cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ' hP _ => by
      peel ρ' 1; exact ⟨hMid1 _ hP.1.2.1, fun _ _ hs' => by cases hs'⟩))) <~ (Nat.zero_le _))
    ?_) <~ (by omega)
  refine (cpaMB_caseOpt (Bbody := max (bBL + bU64 + bBV) BfsSend)
    (Qa := fun _ v => ssvOK k v)
    (cpaMB_noOp_eq (vpVS (Expr.var (Γ := vpT :: step1Ty :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ'' v hP hEq => by peel ρ'' 1; exact hP.2.2 v hEq.symm) ?_ ?_) <~ (by omega)
  · refine exposeGoalP ?_; intro P3n
    have hDefOp : SOK P3n (cpaE MB (Expr.op (O := OO) (Γ := vpT :: step1Ty :: tupTy :: Γ) CKAOp.defaultE .unit))
        (fun _ c => c = (0, (([], 0#64), 0#256))) (bBL + bU64 + bBV) :=
      (liftReE_compilePureAuxExpr_op MB CKAOp.defaultE .unit (OpPre := fun _ _ => True)
        (OpPost := fun _ _ y => y = (0, (([], 0#64), 0#256))) (liftReE_unit P3n)
        (defaultEExpr_sessOK hw64 hBL hU64 hBV) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ hy => hy)) <~ (by omega)
    let vp0_3 : Expr OO (vpT :: step1Ty :: tupTy :: Γ) vpT := .var .zero
    have hVp3 : SOK P3n (cpaE MB vp0_3) (fun _ s' => VPI ptCap (k + 1) s') 0 := cPE 1 vp0_3 (·.1.2.1)
    have hHd3 : SOK P3n (cpaE MB (.pair (vpTcurNat vp0_3) (vpTcur vp0_3)))
        (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe ptCap hd.2) 0 :=
      cpaMB_noOp (.pair (vpTcurNat vp0_3) (vpTcur vp0_3)) rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hP _ => by peel ρ 1; exact ⟨hP.1.2.1.1, hP.1.2.1.2.1⟩)
    exact (cpaMB_ret (cpaMB_pair (cpaMB_some (cpaMB_pair hVp3 (cpaMB_pair hHd3 hDefOp)))
        (cPE 2 (.snd (.var (.succ .zero))) (fun h => hMid1 _ h.1.1.2.1)))).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨⟨_, ⟨_, _⟩⟩, ⟨hs', hhd, hctEq⟩, hoEq⟩, hhOut⟩ =>
        ⟨hhOut, fun _ _ hEq => by
          rw [hoEq] at hEq; injection hEq with hEq; injection hEq with hsEq hhcEq; subst hsEq hhcEq hctEq
          exact ⟨hs', hhd.1, hhd.2, hDefCt⟩⟩)
      (by have := le_max_left (bBL + bU64 + bBV) BfsSend; omega)
  · refine exposeGoalP ?_; intro P3s
    have hCall := hFsSend (Γh := ssvT :: vpT :: step1Ty :: tupTy :: Γ) (Ph := P3s)
      (.snd (.var (.succ (.succ .zero)))) (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
      (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
      (vpTcurNat (.var (.succ .zero))) (.var .zero)
      (.pair (vpTcurNat (.var (.succ .zero))) (vpTcur (.var (.succ .zero))))
      (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero))))))))))
      (cP 3 (·.1.1.2.1)) (cP 4 (·.1.1.1.2.2.1)) (cpaTriv _) (cP 2 (·.1.2.1.1)) (cP 1 (·.2))
      (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by peel ρ 2; exact ⟨hP.1.2.1.1, hP.1.2.1.2.1⟩))
      (cP 4 (·.1.1.1.2.2.2.2.2.1)) (cP 4 (·.1.1.1.2.2.2.2.2.2.1))
    refine (cpaMB_bind (Bb := 0) hCall ?_) <~ (by have := le_max_right (bBL + bU64 + bBV) BfsSend; omega)
    let fsResTy : CkaT := .prod (.opt (.prod ssvT (.base .ct))) hsT
    refine (cpaMB_caseOpt (Bbody := 0)
      (Qa := fun _ (vc : MapD ssvT × (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ssvOK (k + 1) vc.1 ∧ ctOK vc.2)
      (cpaMB_noOp_eq (.fst (Expr.var (Γ := fsResTy :: ssvT :: vpT :: step1Ty :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
      (fun ρ ⟨v', ct⟩ hP hEq => by peel ρ 1; exact hP.2.2 v' ct hEq.symm)
      (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
        peel ρ 1; exact ⟨hP.1.2.1, fun _ _ hs' => by cases hs'⟩))) ?_) <~ (by omega)
    refine exposeGoalP ?_; intro P5
    have hVpUpd := vpSetVS_sessOK (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK) (ssvOK := ssvOK)
      (rsvOK := rsvOK) (rsvCost := rsvCost) (rsvInit := rsvInit) (rsvStep := rsvStep) (ptCap := ptCap) (k := k + 1)
      (Γ := .prod ssvT (.base .ct) :: fsResTy :: ssvT :: vpT :: step1Ty :: tupTy :: Γ) (P := P5)
      (s := .var (.succ (.succ (.succ .zero)))) (vS := .some (.fst (.var .zero)))
      (cP 4 (·.1.1.1.2.1))
      (cpaProj _ rfl (fun ρ hP _ => by peel ρ 1; intro ss hss; injection hss with hss; exact hss ▸ hP.2.1))
    have hHc5 : SOK P5 (cpaE MB (.pair (.pair (vpTcurNat (.var (.succ (.succ (.succ .zero)))))
        (vpTcur (.var (.succ (.succ (.succ .zero)))))) (.snd (.var .zero))))
        (fun _ (hc : CHdrCt ℓ Pt) => hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2) 0 :=
      cpaMB_noOp _ rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩)
        (fun ρ hP _ => by peel ρ 4; exact ⟨hP.1.1.1.2.1.1, hP.1.1.1.2.1.2.1, hP.2.2⟩)
    exact (cpaMB_ret (cpaMB_pair (cpaMB_some (cpaMB_pair hVpUpd hHc5))
        (cPE 2 (.snd (.var (.succ .zero))) (·.1.2.1)))).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨⟨_, _⟩, ⟨hs', hhc'⟩, hoEq⟩, hhOut⟩ =>
        ⟨hhOut, fun _ _ hEq => by
          rw [hoEq] at hEq; injection hEq with hEq; injection hEq with hsEq hhcEq; subst hsEq hhcEq
          exact ⟨hs', hhc'.1, hhc'.2.1, hhc'.2.2⟩⟩) (by omega)

/-- **`vRecvStep1C`** (`B = Bh + Bctx + Bp + Bs + Bc + BstartRecv`).
Preserves `vrCostSum ≤ rsvInit + k * rsvStep` (`startRecv` adds `0` skipped keys!) and ensures
`c.1.1 ≤ s1.tcur` whenever `c.1.1 ≤ s.tcur + 1`. -/
theorem vRecvStep1C_hsMid_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {qep k rawCap mCap ptCap wPtCap wLen Bmax BstartRecv : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1))
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv)
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv hsMid)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {h : Expr OO Γ hsT} {ctx : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool}
    {s : Expr OO Γ vpT} {c : Expr OO Γ (HdrCtT)}
    {Bh Bctx Bp Bs Bc : ℕ}
    (hh : SOK P (cpaE MB h) (fun _ hv => hsOK k hv) Bh)
    (hctx : SOK P (cpaE MB ctx)
      (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) Bctx)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hs : SOK P (cpaE MB s)
      (fun ρ (sv : CVP ℓ Pt γvT svT ssvT rsvT) =>
        VPI ptCap k sv ∧
        ((compilePureAuxExpr MB c).eval ρ).1.1 ≤ sv.2.2.2.2.2.2 + 1) Bs)
    (hc : SOK P (cpaE MB c)
      (fun ρ (cv : CHdrCt ℓ Pt) =>
        cv = (compilePureAuxExpr MB c).eval ρ ∧
        optPtBitsLe wPtCap cv.1.2 ∧ cv.2.2.1.1.length ≤ wLen) Bc) :
    SOK P (cpaC MB (vRecvStep1C hk h ctx p s c))
      (fun ρ (out : Option (Option (CVP ℓ Pt γvT svT ssvT rsvT)) ×
          MapD hsT) =>
        hsMid out.2 ∧
        ∀ inner s1, out.1 = some inner → inner = some s1 →
          VPI ptCap (k + 1) s1 ∧
          (∀ j ≤ s1.2.2.2.2.2.2, ∀ rs, s1.2.2.2.1 j = some rs → rsvOK k rs) ∧
          vrCostSum rsvCost s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ rsvInit + k * rsvStep ∧
          ((compilePureAuxExpr MB c).eval ρ).1.1 ≤ s1.2.2.2.2.2.2)
      (Bh + Bctx + Bp + Bs + Bc + BstartRecv) := by
  have h1 : Fits w 1 := fits_small_of_hw64 hw64 (by norm_num)
  dsimp only [vRecvStep1C]
  refine (cpaMB_let (Bb := BstartRecv) (cpaMB_pair hh (cpaMB_pair hctx (cpaMB_pair hp (cpaMB_pair hs hc)))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod hsT (.prod (cGsTy vpT) (.prod .bool (.prod vpT (HdrCtT))))
  let s0E : Expr OO (tupTy :: Γ) vpT := .fst (.snd (.snd (.snd (.var .zero))))
  let c0E : Expr OO (tupTy :: Γ) (HdrCtT) := .snd (.snd (.snd (.snd (.var .zero))))
  have hEqCond : SOK P1 (cpaE MB (.eqN (.fst (.fst c0E)) (.add (vpTcurNat s0E) (.nat 1))))
      (fun ρ' b => b = decide ((envHd ρ').2.2.2.2.1.1 = (envHd ρ').2.2.2.1.2.2.2.2.2.2 + 1)) 0 :=
    cpaMB_noOp _ rfl
      (fun ρ hP _ => by peel ρ 1; exact ⟨trivial, trivial, h1, lt_of_le_of_lt (Nat.add_le_add_right hP.2.2.2.2.1.1.1 1) hk1⟩)
      (fun ρ _ _ => by peel ρ 1; rfl)
  refine (cpaMB_ite (Bbody := BstartRecv) hEqCond ?_ ?_) <~ (by omega)
  · refine (cpaMB_caseOpt (Bbody := BstartRecv) (Qa := fun _ (tn : Pt) => (BitCodec.encode tn).length ≤ wPtCap)
      (cpaMB_noOp_eq (.snd (.fst c0E)) rfl (fun _ _ _ => trivial))
      (fun ρ tn hP hEq => by
        rcases ρ with _ | ⟨⟨_, _, _, _, ⟨_, tOpt⟩, _⟩, _⟩
        have hopt : optPtBitsLe wPtCap tOpt := hP.1.2.2.2.2.2.2.1
        change some tn = tOpt at hEq; rw [← hEq] at hopt; exact hopt)
      ((cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
        peel ρ 1; exact ⟨hMid0 _ hP.1.1.2.1, fun _ _ h1 h2 => by injection h1 with h1; subst h1; cases h2⟩))) <~ (Nat.zero_le _))
      ?_) <~ (by omega)
    refine exposeGoalP ?_; intro P2
    have hCall := hStartRecv (Γh := (.base .t) :: tupTy :: Γ) (Ph := P2)
      (.fst (.var (.succ .zero))) (.fst (.snd (.var (.succ .zero)))) (.fst (.snd (.snd (.var (.succ .zero)))))
      (.fst (.fst (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))
      (vpΓ (.fst (.snd (.snd (.snd (.var (.succ .zero)))))))
      (vpRoot (.fst (.snd (.snd (.snd (.var (.succ .zero))))))) (.var .zero)
      (cP 2 (·.1.1.2.1)) (cP 2 (·.1.1.2.2.1)) (cpaTriv _)
      (cpaProj _ rfl (fun ρ hP _ => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨_, _, _, ⟨_, _, _, _, _, _, tc0⟩, ⟨t0, _⟩, _⟩, _⟩⟩
        change ℕ at tc0 t0
        have htc : tc0 ≤ k := hP.1.1.2.2.2.2.1.1.1
        have heq : t0 = tc0 + 1 := of_decide_eq_true (show decide (t0 = tc0 + 1) = true from hP.1.2.symm)
        change t0 ≤ k + 1; omega))
      (cP 2 (·.1.1.2.2.2.2.1.1.2.2.2.1)) (cP 2 (·.1.1.2.2.2.2.1.1.2.2.2.2.1)) (cP 1 (·.2))
    refine (cpaMB_bind (Bb := 0) hCall ?_) <~ (by omega)
    let srResTy : CkaT := .prod (.opt (.opt (.prod γvT (.prod svT rsvT)))) hsT
    refine (cpaMB_caseOpt (Bbody := 0)
      (Qa := fun _ (inner : Option (MapD γvT × MapD svT × MapD rsvT)) =>
        ∀ γ' σ' rs, inner = some (γ', σ', rs) → γOK k γ' ∧ svOK k σ' ∧ rsvOK k rs ∧ rsvCost rs = 0)
      (cpaMB_noOp_eq (.fst (Expr.var (Γ := srResTy :: (.base .t) :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
      (fun ρ inner hP hEq γ' σ' rs hIn => by peel ρ 1; exact hP.2.2 inner γ' σ' rs hEq.symm hIn)
      (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
        peel ρ 1; exact ⟨hP.1.2.1, fun _ _ h1 _ => by cases h1⟩))) ?_) <~ (by omega)
    refine (cpaMB_caseOpt (Bbody := 0)
      (Qa := fun _ (x : MapD γvT × MapD svT × MapD rsvT) => γOK k x.1 ∧ svOK k x.2.1 ∧ rsvOK k x.2.2 ∧ rsvCost x.2.2 = 0)
      (cpaMB_noOp_eq (Expr.var (Γ := .opt (.prod γvT (.prod svT rsvT)) :: srResTy :: (.base .t) :: tupTy :: Γ) .zero) rfl (fun _ _ _ => trivial))
      (fun ρ ⟨γ', σ', rs⟩ hP hEq => by peel ρ 1; exact hP.2 γ' σ' rs hEq.symm)
      (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
        peel ρ 2; exact ⟨hP.1.1.2.1, fun _ _ h1 h2 => by injection h1 with h1; subst h1; cases h2⟩))) ?_) <~ (by omega)
    refine cpaMB_ret (cpaMB_noOp _ rfl
      (fun _ _ _ => ⟨⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩, trivial⟩) ?_)
    intro ρ5 hP _
    rcases ρ5 with _ | ⟨⟨γ', σ', rs⟩, _ | ⟨_, _ | ⟨⟨_, h1v⟩, _ | ⟨_,
      _ | ⟨⟨_, _, _, ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩, ⟨⟨t0, tOpt⟩, ct0⟩⟩, ρ_base⟩⟩⟩⟩⟩
    change ℕ at tc0 t0
    have hvp0 : VPI ptCap k (id0, rt0, vs0, vr0, γ0, cur0, tc0) := hP.1.1.1.1.1.2.2.2.2.1.1
    dsimp only [VpInv] at hvp0
    obtain ⟨htc, hcur, hvrNone, _, _, hvsOK, hvrOK, hvrSum⟩ := hvp0
    have heqT : t0 = tc0 + 1 := of_decide_eq_true (show decide (t0 = tc0 + 1) = true from hP.1.1.1.1.2.symm)
    have hcEq : ((t0, tOpt), ct0) = (compilePureAuxExpr MB c).eval ρ_base := hP.1.1.1.1.1.2.2.2.2.2.1
    obtain ⟨hγ', hσ', hrs', hcost0⟩ := hP.2
    refine ⟨hP.1.1.2.1, fun _ _ hOut1 hOut2 => ?_⟩
    injection hOut1 with hOut1; subst hOut1; injection hOut2 with hs1; subst hs1
    change VPI ptCap (k + 1) (id0, σ', vs0, (fun j => if j = t0 then some rs else vr0 j), γ', cur0, t0) ∧
      (∀ j ≤ t0, ∀ rs0, (if j = t0 then some rs else vr0 j) = some rs0 → rsvOK k rs0) ∧
      vrCostSum rsvCost t0 (fun j => if j = t0 then some rs else vr0 j) ≤ rsvInit + k * rsvStep ∧
      ((compilePureAuxExpr MB c).eval ρ_base).1.1 ≤ t0
    have hsum_k : vrCostSum rsvCost t0 (fun j => if j = t0 then some rs else vr0 j) ≤ rsvInit + k * rsvStep := by
      rw [heqT, vrCostSum_tset_succ_zero rsvCost tc0 vr0 rs hcost0]; exact hvrSum
    have hvrUpd : ∀ j ≤ t0, ∀ rs0, (if j = t0 then some rs else vr0 j) = some rs0 → rsvOK k rs0 := fun j hj rs0 hrs0 => by
      by_cases hjt : j = t0
      · subst hjt; simp only [↓reduceIte, Option.some.injEq] at hrs0; exact hrs0 ▸ hrs'
      · simp only [hjt, ↓reduceIte] at hrs0; exact hvrOK j (by omega) rs0 hrs0
    refine ⟨⟨by rw [heqT]; exact Nat.add_le_add_right htc 1, hcur,
      (fun j hj => by
        dsimp only at hj ⊢
        rw [ite_eq_right_iff.mpr (by omega)]; exact hvrNone j (by omega)),
      hMono.γ_mono (Nat.le_succ k) hγ', hMono.sv_mono (Nat.le_succ k) hσ',
      (fun ss hss => hMono.ssv_mono (Nat.le_succ k) (hvsOK ss hss)),
      (fun j hj rs0 hrs0 => hMono.rsv_mono (Nat.le_succ k) (hvrUpd j hj rs0 hrs0)),
      le_trans hsum_k (Nat.add_le_add_left (Nat.mul_le_mul_right rsvStep (Nat.le_succ k)) rsvInit)⟩,
      hvrUpd, hsum_k, by rw [← hcEq]⟩
  · refine (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) ?_)) <~ (Nat.zero_le _)
    intro ρ' hP _
    rcases ρ' with _ | ⟨⟨h0v, _, _, ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩, ⟨⟨t0, tOpt⟩, ct0⟩⟩, ρ_base⟩
    change ℕ at t0 tc0
    have hvp0 := hP.1.2.2.2.2.1.1
    have hle1 : ((compilePureAuxExpr MB c).eval ρ_base).1.1 ≤ tc0 + 1 := hP.1.2.2.2.2.1.2
    have hcEq : ((t0, tOpt), ct0) = (compilePureAuxExpr MB c).eval ρ_base := hP.1.2.2.2.2.2.1
    have hne : t0 ≠ tc0 + 1 := of_decide_eq_false (show decide (t0 = tc0 + 1) = false from hP.2.symm)
    rw [← hcEq] at hle1
    refine ⟨hMid0 h0v hP.1.2.1, fun _ _ h1 h2 => ?_⟩
    injection h1 with h1; subst h1; injection h2 with hs1; subst hs1
    exact ⟨vpStep hMono hvp0, hvp0.2.2.2.2.2.2.1, hvp0.2.2.2.2.2.2.2,
      by change ((compilePureAuxExpr MB c).eval ρ_base).1.1 ≤ tc0; rw [← hcEq]; exact Nat.le_of_lt_succ (lt_of_le_of_ne hle1 hne)⟩

theorem vRecvStep1C_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK) (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {qep k rawCap mCap ptCap wPtCap wLen Bmax BstartRecv : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1))
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv (hsOK k))
    {Γ : List CkaT} {P : ECtx Γ → Prop}
    {h : Expr OO Γ hsT} {ctx : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool}
    {s : Expr OO Γ vpT} {c : Expr OO Γ HdrCtT} {Bh Bctx Bp Bs Bc : ℕ}
    (hh : SOK P (cpaE MB h) (fun _ hv => hsOK k hv) Bh)
    (hctx : SOK P (cpaE MB ctx) (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) Bctx)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hs : SOK P (cpaE MB s) (fun ρ (sv : CVP ℓ Pt γvT svT ssvT rsvT) =>
      VPI ptCap k sv ∧ ((compilePureAuxExpr MB c).eval ρ).1.1 ≤ sv.2.2.2.2.2.2 + 1) Bs)
    (hc : SOK P (cpaE MB c) (fun ρ (cv : CHdrCt ℓ Pt) =>
      cv = (compilePureAuxExpr MB c).eval ρ ∧ optPtBitsLe wPtCap cv.1.2 ∧ cv.2.2.1.1.length ≤ wLen) Bc) :
    SOK P (cpaC MB (vRecvStep1C hk h ctx p s c))
      (fun ρ (out : Option (Option (CVP ℓ Pt γvT svT ssvT rsvT)) × MapD hsT) =>
        hsOK k out.2 ∧ ∀ inner s1, out.1 = some inner → inner = some s1 →
          VPI ptCap (k + 1) s1 ∧ (∀ j ≤ s1.2.2.2.2.2.2, ∀ rs, s1.2.2.2.1 j = some rs → rsvOK k rs) ∧
          vrCostSum rsvCost s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ rsvInit + k * rsvStep ∧
          ((compilePureAuxExpr MB c).eval ρ).1.1 ≤ s1.2.2.2.2.2.2)
      (Bh + Bctx + Bp + Bs + Bc + BstartRecv) :=
  vRecvStep1C_hsMid_sessOK hMono hk hw64 hk1 (hsMid := hsOK k) (fun _ h => h) hStartRecv hh hctx hp hs hc

-- Large 350-line nested `caseOpt`/`vpSetVR` handler proof (exceeds 200k default, ~230k heartbeats).
set_option maxHeartbeats 800000 in
/-- **`vRecvC` (`hsMid`-generalized)** (`B = Bh + Bctx + Bp + Bs + Bc + Brec + BstartRecv + BfsRecv`). -/
theorem vRecvC_hsMid_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {qep k rawCap mCap ptCap wPtCap wLen Bmax BstartRecv BfsRecv : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1))
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv)
    (hMid1 : ∀ hv, hsMid hv → hsOK (k + 1) hv)
    {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv hsMid)
    (hFsRecv : FsRecvH hk qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv hsMid rrMsgOK
      (fun rsE ρ rsv => rsvOK k rsv ∧ rsv = (compilePureAuxExpr MB rsE).eval ρ))
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {h : Expr OO Γ hsT} {ctx : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool}
    {s : Expr OO Γ vpT} {c : Expr OO Γ (HdrCtT)}
    {rec_ : Expr OO Γ (.opt cRecTy)}
    {Bh Bctx Bp Bs Bc Brec : ℕ}
    (hh : SOK P (cpaE MB h) (fun _ hv => hsOK k hv) Bh)
    (hctx : SOK P (cpaE MB ctx)
      (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) Bctx)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hs : SOK P (cpaE MB s)
      (fun _ sv => VPI ptCap k sv) Bs)
    (hc : SOK P (cpaE MB c)
      (fun _ (cv : CHdrCt ℓ Pt) => optPtBitsLe wPtCap cv.1.2 ∧ cv.2.2.1.1.length ≤ wLen) Bc)
    (hrec : SOK P (cpaE MB rec_)
      (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep k rawCap mCap ptCap r1) Brec) :
    SOK P (cpaC MB (vRecvC hk h ctx p s c rec_))
      (fun _ (out : Option (Option (CVP ℓ Pt γvT svT ssvT rsvT × ℕ × ℕ × CM ℓ Pt)) ×
          MapD hsT) =>
        hsOK (k + 1) out.2 ∧
        ∀ inner s2 t0 idx mOut, out.1 = some inner → inner = some (s2, t0, idx, mOut) →
          VPI ptCap (k + 1) s2 ∧
          t0 ≤ k + 1 ∧ rrMsgOK (idx, mOut))
      (Bh + Bctx + Bp + Bs + Bc + Brec + BstartRecv + BfsRecv) := by
  have h1 : Fits w 1 := fits_small_of_hw64 hw64 (by norm_num)
  dsimp only [vRecvC]
  refine (cpaMB_let (Bb := BstartRecv + BfsRecv)
    (cpaMB_pair hh (cpaMB_pair hctx (cpaMB_pair hp (cpaMB_pair hs (cpaMB_pair hc hrec))))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod hsT (.prod (cGsTy vpT) (.prod .bool (.prod vpT (.prod (HdrCtT) (.opt cRecTy)))))
  let s0E : Expr OO (tupTy :: Γ) vpT := .fst (.snd (.snd (.snd (.var .zero))))
  let c0E : Expr OO (tupTy :: Γ) (HdrCtT) := .fst (.snd (.snd (.snd (.snd (.var .zero)))))
  have hSends : SOK P1 (cpaE MB (sendsInE (vpId s0E) (.fst (.fst c0E))))
      (fun ρ' b => b = ((compilePureAuxExpr MB (sendsInE (vpId s0E) (.fst (.fst c0E)))).eval ρ')) 0 :=
    cpaMB_noOp _ rfl (fun _ _ _ => exprFitsW_sendsInE hw64 _ _ _ trivial trivial) (fun _ _ _ => rfl)
  have hLtGuard : SOK P1 (cpaE MB (.lt (.add (vpTcurNat s0E) (.nat 1)) (.fst (.fst c0E))))
      (fun ρ' b => b = decide ((envHd ρ').2.2.2.1.2.2.2.2.2.2 + 1 < (envHd ρ').2.2.2.2.1.1.1)) 0 :=
    cpaMB_noOp _ rfl
      (fun ρ hP _ => by peel ρ 1; exact ⟨⟨trivial, h1, lt_of_le_of_lt (Nat.add_le_add_right hP.2.2.2.2.1.1 1) hk1⟩, trivial⟩)
      (fun ρ _ _ => by peel ρ 1; rfl)
  refine (cpaMB_ite (Bbody := BstartRecv + BfsRecv) (cpaE_orE_eq (M := MB) hSends hLtGuard)
    ((cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
      peel ρ 1; exact ⟨hMono.hs_mono (Nat.le_succ k) hP.1.2.1,
        fun _ _ _ _ _ h1 h2 => by injection h1 with h1; subst h1; cases h2⟩))) <~ (Nat.zero_le _)) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1f
  have hStep1 := vRecvStep1C_hsMid_sessOK hMono hk (wPtCap := wPtCap) (wLen := wLen)
    hw64 hk1 hMid0 hStartRecv (Γ := tupTy :: Γ) (P := P1f) (c := c0E)
    (cPE 1 (.fst (.var .zero)) (·.1.2.1)) (cPE 1 (.fst (.snd (.var .zero))) (·.1.2.2.1))
    (cpaTriv (.fst (.snd (.snd (.var .zero)))))
    (cpaProj s0E rfl (fun ρ hP _ => by
      peel ρ 1
      exact ⟨hP.1.2.2.2.2.1, Nat.le_of_not_lt fun hlt => Bool.false_ne_true (hP.2.mpr (.inr (decide_eq_true hlt)))⟩))
    (cPE 1 c0E (fun h => ⟨rfl, h.1.2.2.2.2.2.1⟩))
  refine (cpaMB_bind (Bb := BfsRecv) hStep1 ?_) <~ (by omega)
  let st1Ty : CkaT := .prod (.opt (.opt vpT)) hsT
  refine (cpaMB_caseOpt (Bbody := BfsRecv)
    (Qa := fun (ρ1 : ECtx (st1Ty :: tupTy :: Γ)) (inner : Option (CVP ℓ Pt γvT svT ssvT rsvT)) =>
      ∀ s1, inner = some s1 →
        VPI ptCap (k + 1) s1 ∧ (∀ j ≤ s1.2.2.2.2.2.2, ∀ rs, s1.2.2.2.1 j = some rs → rsvOK k rs) ∧
        vrCostSum rsvCost s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ rsvInit + k * rsvStep ∧
        (envHd (envTl ρ1)).2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2)
    (cpaMB_noOp_eq (.fst (Expr.var (Γ := st1Ty :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ inner hP hEq s1 hs1 => by peel ρ 2; exact hP.2.2 inner s1 hEq.symm hs1)
    ((cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
      peel ρ 1; exact ⟨hMid1 _ hP.1.2.1, fun _ _ _ _ _ h1 _ => by cases h1⟩))) <~ (Nat.zero_le _)) ?_) <~ (by omega)
  refine (cpaMB_caseOpt (Bbody := BfsRecv)
    (Qa := fun (ρ2 : ECtx (.opt vpT :: st1Ty :: tupTy :: Γ)) (s1 : CVP ℓ Pt γvT svT ssvT rsvT) =>
      VPI ptCap (k + 1) s1 ∧ (∀ j ≤ s1.2.2.2.2.2.2, ∀ rs, s1.2.2.2.1 j = some rs → rsvOK k rs) ∧
      vrCostSum rsvCost s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ rsvInit + k * rsvStep ∧
      (envHd (envTl (envTl ρ2))).2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2)
    (cpaMB_noOp_eq (Expr.var (Γ := .opt vpT :: st1Ty :: tupTy :: Γ) .zero) rfl (fun _ _ _ => trivial))
    (fun ρ s1 hP hEq => by peel ρ 1; exact hP.2 s1 hEq.symm)
    ((cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
      peel ρ 2; exact ⟨hMid1 _ hP.1.1.2.1, fun _ _ _ _ _ h1 h2 => by injection h1 with h1; subst h1; cases h2⟩))) <~ (Nat.zero_le _)) ?_) <~ (by omega)
  refine (cpaMB_caseOpt (Bbody := BfsRecv)
    (Qa := fun (ρ3 : ECtx (vpT :: .opt vpT :: st1Ty :: tupTy :: Γ)) (v : MapD rsvT) =>
      rsvOK k v ∧ (envHd ρ3).2.2.2.1 (envHd (envTl (envTl (envTl ρ3)))).2.2.2.2.1.1.1 = some v)
    (cpaMB_noOp_eq (.tget (vpVR (Expr.var (Γ := vpT :: .opt vpT :: st1Ty :: tupTy :: Γ) .zero))
      (.fst (.fst (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))))))) rfl (fun _ _ _ => ⟨trivial, trivial⟩))
    (fun ρ v hP hEq => by peel ρ 4; exact ⟨hP.2.2.1 _ hP.2.2.2.2 v hEq.symm, hEq.symm⟩)
    ((cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
      peel ρ 3; exact ⟨hMid1 _ hP.1.1.1.2.1, fun _ _ _ _ _ h1 h2 => by injection h1 with h1; subst h1; cases h2⟩))) <~ (Nat.zero_le _)) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P4
  have hCall := hFsRecv (Γh := rsvT :: vpT :: .opt vpT :: st1Ty :: tupTy :: Γ) (Ph := P4)
    (.snd (.var (.succ (.succ (.succ .zero)))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))
    (.fst (.fst (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))))))
    (.var .zero)
    (.fst (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
    (.snd (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
    (.snd (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))))
    (cP 4 (·.1.1.1.2.1)) (cP 5 (·.1.1.1.1.1.2.2.1)) (cpaTriv _)
    (cP 5 (fun h => le_trans h.1.2.2.2.2 h.1.2.1.1)) (cP 1 (fun h => ⟨h.2.1, rfl⟩))
    (cP 5 (fun h => ⟨le_trans h.1.2.2.2.2 h.1.2.1.1, h.1.1.1.1.1.2.2.2.2.2.1.1⟩))
    (cP 5 (·.1.1.1.1.1.2.2.2.2.2.1.2)) (cP 5 (·.1.1.1.1.1.2.2.2.2.2.2))
  refine (cpaMB_bind (Bb := 0) hCall ?_) <~ (by omega)
  let frResTy : CkaT := .prod (.opt (.opt (.prod rsvT (.prod .nat (.base .msg))))) hsT
  refine (cpaMB_caseOpt (Bbody := 0)
    (Qa := fun (ρ5 : ECtx (frResTy :: rsvT :: vpT :: .opt vpT :: st1Ty :: tupTy :: Γ)) (inner : Option (MapD rsvT × ℕ × CM ℓ Pt)) =>
      ∀ v' idx mOut, inner = some (v', idx, mOut) →
        rsvOK (k + 1) v' ∧ rsvCost v' ≤ rsvCost (envHd (envTl ρ5)) + rsvStep ∧ rrMsgOK (idx, mOut))
    (cpaMB_noOp_eq (.fst (Expr.var (Γ := frResTy :: rsvT :: vpT :: .opt vpT :: st1Ty :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ inner hP hEq v' idx mOut hIn => by peel ρ 2; exact hP.2.2 inner v' idx mOut hEq.symm hIn)
    (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
      peel ρ 1; exact ⟨hP.1.2.1, fun _ _ _ _ _ h1 _ => by cases h1⟩))) ?_) <~ (by omega)
  refine (cpaMB_caseOpt (Bbody := 0)
    (Qa := fun (ρ6 : ECtx (.opt (.prod rsvT (.prod .nat (.base .msg))) :: frResTy :: rsvT :: vpT :: .opt vpT :: st1Ty :: tupTy :: Γ))
        (vim : MapD rsvT × ℕ × CM ℓ Pt) =>
      rsvOK (k + 1) vim.1 ∧ rsvCost vim.1 ≤ rsvCost (envHd (envTl (envTl ρ6))) + rsvStep ∧ rrMsgOK (vim.2.1, vim.2.2))
    (cpaMB_noOp_eq (Expr.var (Γ := .opt (.prod rsvT (.prod .nat (.base .msg))) :: frResTy :: rsvT :: vpT :: .opt vpT :: st1Ty :: tupTy :: Γ) .zero) rfl (fun _ _ _ => trivial))
    (fun ρ ⟨v', idx, mOut⟩ hP hEq => by peel ρ 1; exact hP.2 v' idx mOut hEq.symm)
    (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
      peel ρ 2; exact ⟨hP.1.1.2.1, fun _ _ _ _ _ h1 h2 => by injection h1 with h1; subst h1; cases h2⟩))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P7
  let vimTy : CkaT := .prod rsvT (.prod .nat (.base .msg))
  let ctx7 := vimTy :: .opt vimTy :: frResTy :: rsvT :: vpT :: .opt vpT :: st1Ty :: tupTy :: Γ
  let s1E7 : Expr OO ctx7 vpT := .var (.succ (.succ (.succ (.succ .zero))))
  let t0E7 : Expr OO ctx7 .nat :=
    .fst (.fst (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
  have hs2_7 := vpSetVR_sessOK (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK) (ssvOK := ssvOK)
    (rsvOK := rsvOK) (rsvCost := rsvCost) (rsvInit := rsvInit) (rsvStep := rsvStep) (ptCap := ptCap) (k := k + 1)
    (P := P7) (cpaMB_noOp_eq s1E7 rfl (fun _ _ _ => trivial))
    (cpaMB_noOp_eq (.tset (vpVR s1E7) t0E7 (.some (.fst (.var .zero)))) rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩))
    (fun ρ _ hP hEq => by peel ρ 5; exact hEq ▸ hP.1.1.1.1.2.1)
    (fun ρ7 sv vr' hP hEqS hEqV => by
      rcases ρ7 with _ | ⟨⟨v', idxv, mOutv⟩, _ | ⟨_, _ | ⟨⟨_, h2v⟩, _ | ⟨v0,
        _ | ⟨⟨id1, rt1, vs1, vr1, γ1, cur1, tc1⟩, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, s0, ⟨⟨t0, tOpt⟩, ct0⟩, rec0⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
      change ℕ at tc1 t0
      have hEqS' : sv = (id1, rt1, vs1, vr1, γ1, cur1, tc1) := hEqS
      have hEqV' : vr' = (fun j => if j = t0 then some v' else vr1 j) := hEqV
      have hvp1 : VPI ptCap (k + 1) (id1, rt1, vs1, vr1, γ1, cur1, tc1) := hP.1.1.1.1.2.1
      have hsum_k : vrCostSum rsvCost tc1 vr1 ≤ rsvInit + k * rsvStep := hP.1.1.1.1.2.2.2.1
      have ht0_le : t0 ≤ tc1 := hP.1.1.1.1.2.2.2.2
      have hv0_eq : vr1 t0 = some v0 := hP.1.1.1.2.2
      have hv'_ok : rsvOK (k + 1) v' := hP.2.1
      have hv'_cost : rsvCost v' ≤ rsvCost v0 + rsvStep := hP.2.2.1
      clear hP hEqS hEqV; subst hEqS' hEqV'
      obtain ⟨htc1, _, hvrNone1, _, _, _, hvrOK1, _⟩ := hvp1
      refine ⟨(fun j hj => by dsimp only at hj; change (if j = t0 then some v' else vr1 j) = none; rw [ite_eq_right_iff.mpr (by omega)]; exact hvrNone1 j hj),
        (fun j hj rs0 hrs0 => by
          by_cases hjt : j = t0
          · subst hjt; simp only [↓reduceIte, Option.some.injEq] at hrs0; exact hrs0 ▸ hv'_ok
          · simp only [hjt, ↓reduceIte] at hrs0; exact hvrOK1 j hj rs0 hrs0),
        ?_⟩
      have hstep := vrCostSum_tset_le rsvCost tc1 t0 vr1 v0 v' rsvStep hv0_eq hv'_cost
      have hmul : (k + 1) * rsvStep = k * rsvStep + rsvStep := Nat.succ_mul k rsvStep
      dsimp only; omega)
  have ht0_7 : SOK P7 (cpaE MB t0E7) (fun _ t0 => t0 ≤ k + 1) 0 :=
    cPE 8 t0E7 (fun h => le_trans h.1.1.1.1.2.2.2.2 h.1.1.1.1.2.1.1)
  have hMsg7 : SOK P7 (cpaE MB (.pair (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))) (fun _ p => rrMsgOK p) 0 :=
    cpaMB_noOp (.pair (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero)))) rfl
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hP _ => by peel ρ 1; exact hP.2.2.2)
  have hh2_7 : SOK P7 (cpaE MB (.snd (.var (.succ (.succ .zero))))) (fun _ hv => hsOK (k + 1) hv) 0 :=
    cPE 3 (.snd (.var (.succ (.succ .zero)))) (·.1.1.2.1)
  exact (cpaMB_ret (cpaMB_pair (cpaMB_some (cpaMB_some (cpaMB_pair hs2_7 (cpaMB_pair ht0_7 hMsg7)))) hh2_7)).conseq
    (fun _ h => h)
    (fun _ _ _ ⟨⟨_, ⟨_, ⟨hs2, ht0, hmsg⟩, hinEq⟩, hoEq⟩, hh2⟩ =>
      ⟨hh2, fun _ _ _ _ _ hOut1 hOut2 => by
        rw [hoEq] at hOut1; injection hOut1 with hOut1; rw [← hOut1, hinEq] at hOut2; injection hOut2 with hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hs2, ht0, hmsg⟩⟩)
    (by omega)

theorem vRecvC_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK) (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {qep k rawCap mCap ptCap wPtCap wLen Bmax BstartRecv BfsRecv : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1)) {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv (hsOK k))
    (hFsRecv : FsRecvH hk qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv (hsOK k) rrMsgOK
      (fun _ _ rsv => rsvOK k rsv))
    {Γ : List CkaT} {P : ECtx Γ → Prop}
    {h : Expr OO Γ hsT} {ctx : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool}
    {s : Expr OO Γ vpT} {c : Expr OO Γ HdrCtT} {rec_ : Expr OO Γ (.opt cRecTy)}
    {Bh Bctx Bp Bs Bc Brec : ℕ}
    (hh : SOK P (cpaE MB h) (fun _ hv => hsOK k hv) Bh)
    (hctx : SOK P (cpaE MB ctx) (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) Bctx)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hs : SOK P (cpaE MB s) (fun _ sv => VPI ptCap k sv) Bs)
    (hc : SOK P (cpaE MB c) (fun _ (cv : CHdrCt ℓ Pt) => optPtBitsLe wPtCap cv.1.2 ∧ cv.2.2.1.1.length ≤ wLen) Bc)
    (hrec : SOK P (cpaE MB rec_) (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep k rawCap mCap ptCap r1) Brec) :
    SOK P (cpaC MB (vRecvC hk h ctx p s c rec_))
      (fun _ (out : Option (Option (CVP ℓ Pt γvT svT ssvT rsvT × ℕ × ℕ × CM ℓ Pt)) × MapD hsT) =>
        hsOK (k + 1) out.2 ∧ ∀ inner s2 t0 idx mOut, out.1 = some inner → inner = some (s2, t0, idx, mOut) →
          VPI ptCap (k + 1) s2 ∧ t0 ≤ k + 1 ∧ rrMsgOK (idx, mOut))
      (Bh + Bctx + Bp + Bs + Bc + Brec + BstartRecv + BfsRecv) :=
  vRecvC_hsMid_sessOK hMono hk hw64 hk1 (hsMid := hsOK k) (fun _ h => h)
    (fun _ h => hMono.hs_mono (Nat.le_succ k) h) hStartRecv
    (fun hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE hrsE hhdrE heE hrecE =>
      hFsRecv hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE
        (hrsE.conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl) hhdrE heE hrecE)
    hh hctx hp hs hc hrec

/-- **`commitEC`** (`B = Bes + Bs + 2*Bp + Bold + 2*Bnew + 2*Bpos + Bcommit`). -/
theorem commitEC_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {L qep k rawCap mCap ptCap Bmax Bcommit : ℕ}
    (hL : Fits w (L + 1))
    (hCommit : CommitH hk qep k rawCap mCap ptCap Bmax Bcommit)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {es : Expr OO Γ (esTy vpT hsT)} {s : Expr OO Γ (cGsTy vpT)}
    {p : Expr OO Γ .bool} {old new : Expr OO Γ vpT} {pos : Expr OO Γ posTy}
    {Bes Bs Bp Bold Bnew Bpos : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun _ (ev : CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        CGSI ptCap k
          qep k rawCap mCap ptCap Bmax ev.1 ∧ hsOK (k + 1) ev.2.1) Bes)
    (hs : SOK P (cpaE MB s)
      (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) Bs)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp)
    (hold : SOK P (cpaE MB old)
      (fun _ ov => VPI ptCap k ov) Bold)
    (hnew : SOK P (cpaE MB new)
      (fun _ nv => VPI ptCap (k + 1) nv) Bnew)
    (hpos : SOK P (cpaE MB pos)
      (fun _ (ps : Bool × ℕ × ℕ) => ps.2.1 ≤ qep + 1 ∧ ps.2.2 ≤ Bmax) Bpos) :
    SOK P (cpaC MB (commitEC hk L es s p old new pos))
      (fun _ (out : Option (CGs ℓ Pt (CVP ℓ Pt γvT svT ssvT rsvT)) ×
          CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI
          qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ s_acc, out.1 = some s_acc →
          CGSI ptCap (k + 1)
            qep (k + 1) rawCap mCap ptCap Bmax s_acc)
      (Bes + Bs + 2 * Bp + Bold + 2 * Bnew + 2 * Bpos + Bcommit) := by
  have hAcc := cAcceptE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap (k + 1))
    (L := L) (qep := qep) (k := k + 1) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
    (s := s) (p := p) (st' := new) (pos := pos) hL
    (hs.conseq (fun _ h => h) (fun _ _ _ hg => cgsStep hMono (Nat.le_succ k) hg) le_rfl) hp hnew hpos
  dsimp only [commitEC]
  refine (cpaMB_let (Bb := Bcommit) (cpaMB_pair hes (cpaMB_pair hAcc (cpaMB_pair hp (cpaMB_pair hold hnew)))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod (esTy vpT hsT) (.prod (cGsTy vpT) (.prod .bool (.prod vpT vpT)))
  have hCall := hCommit (Γh := tupTy :: Γ) (Ph := P1)
    (esH (.fst (.var .zero))) (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
    (.fst (.snd (.snd (.snd (.var .zero))))) (.snd (.snd (.snd (.snd (.var .zero)))))
    (cP 1 (·.2.1.2)) (cP 1 (·.2.2.1)) (cpaTriv _) (cP 1 (·.2.2.2.2.1)) (cP 1 (·.2.2.2.2.2))
  refine (cpaMB_bind (Bb := 0) hCall ?_) <~ (by omega)
  let cmResTy : CkaT := .prod (.opt vpT) hsT
  refine (cpaMB_caseOpt (Bbody := 0) (Qa := fun _ new' => VPI ptCap (k + 1) new')
    (cpaMB_noOp_eq (.fst (Expr.var (Γ := cmResTy :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ new' hP hEq => by peel ρ 1; exact hP.2.2 new' hEq.symm)
    (retNoneEsSetH_ok hMono (cP 2 (·.1.1.2.1.1)) (cP 1 (·.1.2.1))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P2
  have hSetSt := cGsSetStP_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap (k + 1))
    (qep := qep) (k := k + 1) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
    (Γ := vpT :: cmResTy :: tupTy :: Γ) (P := P2)
    (s := .fst (.snd (.var (.succ (.succ .zero))))) (p := .fst (.snd (.snd (.var (.succ (.succ .zero)))))) (st' := .var .zero)
    (cP 3 (·.1.1.2.2.1)) (cpaTriv _) (cP 1 (·.2))
  exact sessOK_conseqQ (by omega)
    (fun _ _ _ ⟨⟨_, hs_acc, hoEq⟩, hesOut⟩ => ⟨hesOut, fun _ hs' => by rw [hoEq] at hs'; injection hs' with hs'; exact hs' ▸ hs_acc⟩)
    (cpaMB_ret (cpaMB_pair (cpaMB_some hSetSt)
      (cpaMB_noOp (esMk (esG (.fst (.var (.succ (.succ .zero))))) (.snd (.var (.succ .zero)))
        (esAbort (.fst (.var (.succ (.succ .zero)))))) rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ hP _ => by peel ρ 3; exact ⟨cgsStep hMono (Nat.le_succ k) hP.1.1.2.1.1, hP.1.2.1⟩))))

/-- Shared post-`cEpMgmtE` tail for `transmitEC_sessOK` (`isChall = false`) and `challEC_sessOK` (`isChall = true`). -/
private theorem sendTail_ok (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {L Δ qep k maxSkip rawCap mCap ptCap Bmax BstartSend BfsSend bBL bU64 bBV : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    {hsMid : MapD hsT → Prop} (hMid0 : ∀ hv, hsOK k hv → hsMid hv) (hMid1 : ∀ hv, hsMid hv → hsOK (k + 1) hv)
    (hBL : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ bBL)
    (hU64 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ bU64)
    (hBV : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ bBV)
    {rOK : Option (BitVec 256) → Prop} {mOK : CM ℓ Pt → Prop}
    {pairOK : Option (CM ℓ Pt × CM ℓ Pt) → Prop} {ctOK : (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    (hDefCt : ctOK (0, (([], 0#64), 0#256)))
    (hMsgLen : ∀ m : CM ℓ Pt, mOK m → m.1.2.1.length ≤ mCap ∧ optBytesLen m.1.2.2.2 ≤ mCap)
    (hCtRaw : ∀ c : (lctT (ℓ := ℓ) (Pt := Pt)).denote, ctOK c → c.2.1.1.length ≤ rawCap)
    (hStartSend : StartSendH hk qep k rawCap mCap ptCap Bmax BstartSend hsMid rOK)
    (hFsSend : FsSendH hk qep k rawCap mCap ptCap Bmax BfsSend hsMid mOK pairOK ctOK)
    {argT : CkaT} {Γ : List CkaT}
    {P2 : ECtx (cGsTy vpT :: .prod (esTy vpT hsT) (.prod .bool argT) :: Γ) → Prop}
    (hEs : ∀ ρ2, P2 ρ2 → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl ρ2)).1)
    (hS1 : ∀ ρ2, P2 ρ2 →
      CGSI ptCap k qep (k + 1) rawCap mCap ptCap Bmax (envHd ρ2) ∧
      (envHd ρ2).2.2.2.2.1.1 ≤ k ∧ (envHd ρ2).2.2.2.2.1.2 ≤ k ∧
      (envHd ρ2).2.2.2.2.2.2.1.length ≤ k ∧
      (∀ r ∈ (envHd ρ2).2.2.2.2.2.2.1, RecInv qep k rawCap mCap ptCap r) ∧
      (envHd ρ2).2.2.2.2.2.2.2.1.length ≤ k ∧
      (envHd ρ2).2.2.2.2.2.2.2.2.2.2.2.length ≤ k)
    (isChall : Bool)
    {mE : Expr OO (cGsTy vpT :: .prod (esTy vpT hsT) (.prod .bool argT) :: Γ) (.base .msg)}
    {pairE : Expr OO (cGsTy vpT :: .prod (esTy vpT hsT) (.prod .bool argT) :: Γ) (.opt (.prod (.base .msg) (.base .msg)))}
    {r0E : Expr OO (cGsTy vpT :: .prod (esTy vpT hsT) (.prod .bool argT) :: Γ) (.opt (.base .ccoins))}
    {mRecE : Expr OO (.prod vpT HdrCtT :: .prod (.opt (.prod vpT HdrCtT)) hsT :: cGsTy vpT :: .prod (esTy vpT hsT) (.prod .bool argT) :: Γ) (.base .msg)}
    (hm : SOK P2 (cpaE MB mE) (fun _ mv => mOK mv) 0)
    (hpair : SOK P2 (cpaE MB pairE) (fun _ pv => pairOK pv) 0)
    (hr : SOK P2 (cpaE MB r0E) (fun _ rv => rOK rv) 0)
    (hmRec : ∀ {P4 : ECtx (.prod vpT HdrCtT :: .prod (.opt (.prod vpT HdrCtT)) hsT :: cGsTy vpT :: .prod (esTy vpT hsT) (.prod .bool argT) :: Γ) → Prop},
      (∀ ρ4, P4 ρ4 → P2 (envTl (envTl ρ4))) → SOK P4 (cpaE MB mRecE) (fun _ mv => mOK mv) 0) :
    let tupTy : CkaT := .prod (esTy vpT hsT) (.prod .bool argT)
    let vsResTy : CkaT := .prod (.opt (.prod vpT HdrCtT)) hsT
    let es0_2 : Expr OO (cGsTy vpT :: tupTy :: Γ) (esTy vpT hsT) := .fst (.var (.succ .zero))
    let p0_2 : Expr OO (cGsTy vpT :: tupTy :: Γ) .bool := .fst (.snd (.var (.succ .zero)))
    let s1_4 : Expr OO (.prod vpT HdrCtT :: vsResTy :: cGsTy vpT :: tupTy :: Γ) (cGsTy vpT) := .var (.succ (.succ .zero))
    let p0_4 : Expr OO (.prod vpT HdrCtT :: vsResTy :: cGsTy vpT :: tupTy :: Γ) .bool := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
    SOK P2 (cpaC MB (.ite (leakDoomE L π (esG es0_2) (.var .zero))
        (.ret (.pair .none (esSetAbort es0_2 (.bool true))))
        (.bind (vSendC hk (esH es0_2) (.var .zero) p0_2 (pGet (cGsSt (.var .zero)) p0_2) mE pairE r0E)
          (.caseOpt (.fst .v0)
            (.ret (.pair .none (esMk (esG (.fst (.var (.succ (.succ .zero))))) (.snd .v0) (.bool true))))
            (.ret (.pair (.some (.snd .v0))
              (esMk (cRecordE L Δ s1_4 p0_4 (.fst .v0)
                (.pair (.pair p0_4 (.pair (pGet (cGsEpoch s1_4) p0_4) (.add (pGet (cGsIdx s1_4) p0_4) (.nat 1))))
                  (.pair mRecE (.snd .v0))) (.bool isChall))
                (.snd (.var (.succ .zero))) (esAbort (.fst (.var (.succ (.succ (.succ .zero)))))))))))))
      (fun _ (out : Option (CHdrCt ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2)
      (BstartSend + max (bBL + bU64 + bBV) BfsSend) := by
  have h1 : Fits w 1 := fits_small_of_hw64 hf.hw64 (by norm_num)
  let tupTy : CkaT := .prod (esTy vpT hsT) (.prod .bool argT)
  let vsResTy : CkaT := .prod (.opt (.prod vpT HdrCtT)) hsT
  have hDoom := leakDoomE_sessOK (sMac := sMac) (qMac := qMac) L π hf.fits_L hf.htStar hf.fits_tL
    (Γ := cGsTy vpT :: tupTy :: Γ) (P := P2) (g := esG (.fst (.var (.succ .zero)))) (g' := .var .zero) (cpaTriv _) (cpaTriv _)
  refine (cpaMB_ite_u (Bbody := BstartSend + max (bBL + bU64 + bBV) BfsSend) hDoom
    (retAbortEs_ok hMono (cPR 2 (fun ρ h => hEs ρ h))) ?_) <~ (by omega)
  have hSend := vSendC_sessOK hMono hk hf.hw64 hf.hk hMid0 hMid1 hBL hU64 hBV hDefCt hStartSend hFsSend
    (Γ := cGsTy vpT :: tupTy :: Γ) (P := P2)
    (h := esH (.fst (.var (.succ .zero)))) (ctx := .var .zero) (p := .fst (.snd (.var (.succ .zero))))
    (s := pGet (cGsSt (.var .zero)) (.fst (.snd (.var (.succ .zero))))) (m := mE) (pair := pairE) (r := r0E)
    (cPR 2 (fun ρ h => (hEs ρ h).2)) (cPR 1 (fun ρ h => (hS1 ρ h).1)) (cpaTriv _)
    (pGetSt_ok (cPR 1 (fun ρ h => (hS1 ρ h).1)) (cpaTriv _)) hm hpair hr
  refine (cpaMB_bind (Bb := 0) hSend ?_) <~ (by omega)
  refine (cpaMB_caseOpt (Bbody := 0)
    (Qa := fun _ (sc : CVP ℓ Pt γvT svT ssvT rsvT × CHdrCt ℓ Pt) =>
      VPI ptCap (k + 1) sc.1 ∧ sc.2.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap sc.2.1.2 ∧ ctOK sc.2.2)
    (cpaMB_noOp_eq (.fst (Expr.var (Γ := vsResTy :: cGsTy vpT :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ ⟨st', ct⟩ hP hEq => by peel ρ 1; exact hP.2.2 st' ct hEq.symm)
    (retNoneEsSetH_ok hMono (cPR 3 (fun ρ h => (hEs _ h.1.1).1)) (cP 1 (·.1.2.1))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P4
  let ctxRec := .prod vpT HdrCtT :: vsResTy :: cGsTy vpT :: tupTy :: Γ
  let s1Var : Expr OO ctxRec (cGsTy vpT) := .var (.succ (.succ .zero))
  let p0Var : Expr OO ctxRec .bool := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
  let recE : Expr OO ctxRec cRecTy :=
    .pair (.pair p0Var (.pair (pGet (cGsEpoch s1Var) p0Var) (.add (pGet (cGsIdx s1Var) p0Var) (.nat 1))))
      (.pair mRecE (.snd (.var .zero)))
  have hPos4 : SOK P4 (cpaE MB (.pair p0Var (.pair (pGet (cGsEpoch s1Var) p0Var) (.add (pGet (cGsIdx s1Var) p0Var) (.nat 1)))))
      (fun _ (ps : Bool × ℕ × ℕ) => ps.2.1 ≤ qep + 1 ∧ ps.2.2 ≤ k + 1) 0 :=
    cpaMB_noOp _ rfl
      (fun ρ4 hP _ => by
        have hS := hS1 _ hP.1.1
        rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, ⟨idxA, idxB⟩, _⟩, _ | ⟨⟨_, pb, _⟩, _⟩⟩⟩⟩
        change ℕ at idxA idxB; change Bool at pb
        refine ⟨trivial, exprFitsW_pGet_eval _ _ _ trivial trivial, exprFitsW_pGet_eval _ _ _ trivial trivial, h1, ?_⟩
        cases pb <;> [exact lt_of_le_of_lt (Nat.add_le_add_right hS.2.1 1) hf.hk;
          exact lt_of_le_of_lt (Nat.add_le_add_right hS.2.2.1 1) hf.hk])
      (fun ρ4 hP _ => by
        have hS := hS1 _ hP.1.1
        rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, ⟨epA, epB⟩, ⟨idxA, idxB⟩, _⟩, _ | ⟨⟨_, pb, _⟩, _⟩⟩⟩⟩
        change ℕ at epA epB idxA idxB; change Bool at pb
        cases pb <;> [exact ⟨hS.1.2.2.1, Nat.add_le_add_right hS.2.1 1⟩;
          exact ⟨hS.1.2.2.2.1, Nat.add_le_add_right hS.2.2.1 1⟩])
  have hCt4 : SOK P4 (cpaE MB (.snd (.var .zero)))
      (fun _ (hc : CHdrCt ℓ Pt) => optPtBitsLe ptCap hc.1.2 ∧ hc.2.2.1.1.length ≤ rawCap) 0 :=
    cPE 1 (.snd (.var .zero)) (fun h => ⟨h.2.2.2.1, hCtRaw _ h.2.2.2.2⟩)
  have hRecInv : SOK P4 (cpaE MB recE) (fun _ r => RecInv qep (k + 1) rawCap mCap ptCap r) 0 :=
    (cpaMB_pair hPos4 (cpaMB_pair (hmRec fun _ hP => hP.1.1) hCt4)).conseq (fun _ h => h)
      (fun _ ⟨_, _, _⟩ _ ⟨hp12, hmC, hct12⟩ => ⟨hp12.1, hp12.2, (hMsgLen _ hmC).1, (hMsgLen _ hmC).2, hct12.1, hct12.2⟩)
      (by omega)
  have hG' := cRecordE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap (k + 1))
    (L := L) (Δ := Δ) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
    hf.hk hf.hEpΔ (P := P4) (s := s1Var) (p := p0Var) (st' := .fst (.var .zero)) (r := recE) (isChall := .bool isChall)
    (cpaProj _ rfl (fun ρ hP _ => by
      have hS := hS1 _ hP.1.1; peel ρ 3
      exact ⟨cgsStep hMono le_rfl hS.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1⟩))
    (cpaTriv _) (cP 1 (·.2.1)) hRecInv (cpaMB_bool P4 isChall)
  have hHc4 : SOK P4 (cpaE MB (.snd (.var .zero)))
      (fun _ (hc : CHdrCt ℓ Pt) => hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2) 0 :=
    cPE 1 (.snd (.var .zero)) (fun h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  have hH4 : SOK P4 (cpaE MB (.snd (.var (.succ .zero)))) (fun _ hv => hsOK (k + 1) hv) 0 :=
    cPE 2 (.snd (.var (.succ .zero))) (·.1.2.1)
  exact (cpaMB_ret (cpaMB_pair (cpaMB_some hHc4)
      (esMk_sessOK (sMac := sMac) (qMac := qMac) (Qab := fun _ _ => True) hG' hH4
        (cpaTriv (esAbort (.fst (.var (.succ (.succ (.succ .zero)))))))))).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨ct, hct, hoEq⟩, hg', hh', _⟩ => ⟨⟨hg', hh'⟩, fun _ hEq => by rw [hoEq] at hEq; injection hEq with hEq; exact hEq ▸ hct⟩)
    (by omega)

/-- **`transmitEC`** (`B = Bes + Barg + BstartSend + max (bBL + bU64 + bBV) BfsSend`). -/
theorem transmitEC_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {L Δ qep k maxSkip rawCap mCap ptCap Bmax BstartSend BfsSend bBL bU64 bBV : ℕ}
    {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv)
    (hMid1 : ∀ hv, hsMid hv → hsOK (k + 1) hv)
    (hBL : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ bBL)
    (hU64 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ bU64)
    (hBV : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ bBV)
    {rOK : Option (BitVec 256) → Prop}
    {mOK : CM ℓ Pt → Prop}
    {pairOK : Option (CM ℓ Pt × CM ℓ Pt) → Prop}
    {ctOK : (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    (hPairNone : pairOK none)
    (hDefCt : ctOK (0, (([], 0#64), 0#256)))
    (hMsgLen : ∀ m : CM ℓ Pt, mOK m → m.1.2.1.length ≤ mCap ∧ optBytesLen m.1.2.2.2 ≤ mCap)
    (hCtRaw : ∀ c : (lctT (ℓ := ℓ) (Pt := Pt)).denote, ctOK c → c.2.1.1.length ≤ rawCap)
    (hStartSend : StartSendH hk qep k rawCap mCap ptCap Bmax BstartSend hsMid rOK)
    (hFsSend : FsSendH hk qep k rawCap mCap ptCap Bmax BfsSend hsMid mOK pairOK ctOK)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {es : Expr OO Γ (esTy vpT hsT)}
    {arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))}
    {Bes Barg : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (harg : SOK P (cpaE MB arg)
      (fun _ (av : Bool × CM ℓ Pt × Option (BitVec 256)) => mOK av.2.1 ∧ rOK av.2.2) Barg) :
    SOK P (cpaC MB (transmitEC hk L Δ qep π es arg))
      (fun _ (out : Option (CHdrCt ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI
          qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ hc, out.1 = some hc →
          hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2)
      (Bes + Barg + BstartSend + max (bBL + bU64 + bBV) BfsSend) := by
  dsimp only [transmitEC]
  refine (cpaMB_let (Bb := BstartSend + max (bBL + bU64 + bBV) BfsSend) (cpaMB_pair hes harg) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod (esTy vpT hsT) (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))
  let es0E : Expr OO (tupTy :: Γ) (esTy vpT hsT) := .fst (.var .zero)
  refine (cpaMB_ite_u (Bbody := BstartSend + max (bBL + bU64 + bBV) BfsSend) (abortWin_ok (cpaTriv es0E))
    (retNoneEs_ok hMono (cP 1 (·.2.1))) ?_) <~ (by omega)
  have hEp := cEpMgmtE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
    (Δ := Δ) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
    hf.hw64 hf.hk hf.hEpΔ (Γ := tupTy :: Γ) (P := P1)
    (s := esG es0E) (p := .fst (.snd (.var .zero))) (bad := isSomeE (.snd (.snd (.snd (.var .zero)))))
    (cP 1 (·.2.1.1)) (cpaTriv _)
    (cpaMB_noOp _ rfl (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _, _, r0⟩, _⟩; exact ⟨trivial, by cases r0 <;> exact trivial⟩) (fun _ _ _ => trivial))
  refine (cpaMB_caseOpt (Bbody := BstartSend + max (bBL + bU64 + bBV) BfsSend)
    (Qa := fun _ (s1 : CGs ℓ Pt (CVP ℓ Pt γvT svT ssvT rsvT)) =>
      CGSI ptCap k qep (k + 1) rawCap mCap ptCap Bmax s1 ∧
      s1.2.2.2.2.1.1 ≤ k ∧ s1.2.2.2.2.1.2 ≤ k ∧ s1.2.2.2.2.2.2.1.length ≤ k ∧
      (∀ r ∈ s1.2.2.2.2.2.2.1, RecInv qep k rawCap mCap ptCap r) ∧
      s1.2.2.2.2.2.2.2.1.length ≤ k ∧ s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ k)
    hEp (fun _ s1 _ h => h s1 rfl) (retNoneEs_ok hMono (cP 1 (·.1.2.1))) ?_) <~ (by omega)
  exact sendTail_ok hMono hk hf hMid0 hMid1 hBL hU64 hBV hDefCt hMsgLen hCtRaw hStartSend hFsSend
    (fun _ h => h.1.2.1) (fun _ h => h.2) false
    (cP 2 (·.1.2.2.1)) (cpaProj _ rfl fun _ _ _ => hPairNone) (cP 2 (·.1.2.2.2))
    (fun hP2 => cPR 4 (fun ρ h => (hP2 ρ h).1.2.2.1))

/-- **`challEC`** (`B = Bes + Barg + BstartSend + max (bBL + bU64 + bBV) BfsSend`). -/
theorem challEC_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (cfg : ConfigEC OO)
    {L Δ qep k maxSkip rawCap mCap ptCap Bmax BstartSend BfsSend bBL bU64 bBV : ℕ}
    {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv)
    (hMid1 : ∀ hv, hsMid hv → hsOK (k + 1) hv)
    (hBL : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ bBL)
    (hU64 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ bU64)
    (hBV : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ bBV)
    {rOK : Option (BitVec 256) → Prop}
    {mOK : CM ℓ Pt → Prop}
    {pairOK : Option (CM ℓ Pt × CM ℓ Pt) → Prop}
    {ctOK : (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    (hPairSome : ∀ m0 m1, mOK m0 → mOK m1 → pairOK (some (m0, m1)))
    (hDefCt : ctOK (0, (([], 0#64), 0#256)))
    (hMsgLen : ∀ m : CM ℓ Pt, mOK m → m.1.2.1.length ≤ mCap ∧ optBytesLen m.1.2.2.2 ≤ mCap)
    (hCtRaw : ∀ c : (lctT (ℓ := ℓ) (Pt := Pt)).denote, ctOK c → c.2.1.1.length ≤ rawCap)
    (hChallOK : ∀ {Γc : List CkaT}
        {Pc : ECtx Γc → Prop}
        (e : Expr OO Γc .nat),
      SOK Pc (cpaE MB e) (fun _ _ => True) 0 →
      SOK Pc (cpaE MB (cfg.challOKE e)) (fun _ _ => True) 0)
    (hChallMsg : ∀ {Γc : List CkaT}
        {Pc : ECtx Γc → Prop}
        (e : Expr OO Γc .nat) (b : Expr OO Γc .bool) (m0 m1 : Expr OO Γc (.base .msg)),
      SOK Pc (cpaE MB b) (fun _ _ => True) 0 →
      SOK Pc (cpaE MB m0) (fun _ mv => mOK mv) 0 →
      SOK Pc (cpaE MB m1) (fun _ mv => mOK mv) 0 →
      SOK Pc (cpaE MB (cfg.challMsgE e b m0 m1)) (fun _ mv => mOK mv) 0)
    (hStartSend : StartSendH hk qep k rawCap mCap ptCap Bmax BstartSend hsMid rOK)
    (hFsSend : FsSendH hk qep k rawCap mCap ptCap Bmax BfsSend hsMid mOK pairOK ctOK)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {es : Expr OO Γ (esTy vpT hsT)}
    {arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))}
    {Bes Barg : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (harg : SOK P (cpaE MB arg)
      (fun _ (av : Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) =>
        mOK av.2.1 ∧ mOK av.2.2.1 ∧ rOK av.2.2.2) Barg) :
    SOK P (cpaC MB (challEC hk L Δ qep cfg π es arg))
      (fun _ (out : Option (CHdrCt ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI
          qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ hc, out.1 = some hc →
          hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2)
      (Bes + Barg + BstartSend + max (bBL + bU64 + bBV) BfsSend) := by
  dsimp only [challEC]
  refine (cpaMB_let (Bb := BstartSend + max (bBL + bU64 + bBV) BfsSend) (cpaMB_pair hes harg) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod (esTy vpT hsT) (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))
  let es0E : Expr OO (tupTy :: Γ) (esTy vpT hsT) := .fst (.var .zero)
  refine (cpaMB_ite_u (Bbody := BstartSend + max (bBL + bU64 + bBV) BfsSend) (abortWin_ok (cpaTriv es0E))
    (retNoneEs_ok hMono (cP 1 (·.2.1))) ?_) <~ (by omega)
  have hEp := cEpMgmtE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
    (Δ := Δ) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
    hf.hw64 hf.hk hf.hEpΔ (Γ := tupTy :: Γ) (P := P1)
    (s := esG es0E) (p := .fst (.snd (.var .zero))) (bad := isSomeE (.snd (.snd (.snd (.snd (.var .zero))))))
    (cP 1 (·.2.1.1)) (cpaTriv _)
    (cpaMB_noOp _ rfl (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _, _, _, r0⟩, _⟩; exact ⟨trivial, by cases r0 <;> exact trivial⟩) (fun _ _ _ => trivial))
  refine (cpaMB_caseOpt (Bbody := BstartSend + max (bBL + bU64 + bBV) BfsSend)
    (Qa := fun _ (s1 : CGs ℓ Pt (CVP ℓ Pt γvT svT ssvT rsvT)) =>
      CGSI ptCap k qep (k + 1) rawCap mCap ptCap Bmax s1 ∧
      s1.2.2.2.2.1.1 ≤ k ∧ s1.2.2.2.2.1.2 ≤ k ∧ s1.2.2.2.2.2.2.1.length ≤ k ∧
      (∀ r ∈ s1.2.2.2.2.2.2.1, RecInv qep k rawCap mCap ptCap r) ∧
      s1.2.2.2.2.2.2.2.1.length ≤ k ∧ s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ k)
    hEp (fun _ s1 _ h => h s1 rfl) (retNoneEs_ok hMono (cP 1 (·.1.2.1))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P2
  have hSafeChall : SOK P2 (cpaE MB (orE (.not (cSafeChE Δ (.var .zero) (.fst (.snd (.var (.succ .zero))))))
      (.not (cfg.challOKE (pGet (cGsEpoch (.var .zero)) (.fst (.snd (.var (.succ .zero))))))))) (fun _ _ => True) 0 :=
    (cpaMB_orE (cpaMB_not (cSafeChE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
        (Δ := Δ) (qep := qep) (k := k + 1) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
        hf.hEpΔ (P := P2) (s := .var .zero) (p := .fst (.snd (.var (.succ .zero)))) (cP 1 (·.2.1)) (cpaTriv _)))
      (cpaMB_not (hChallOK (Pc := P2) _
        (cpaMB_noOp (pGet (cGsEpoch (.var .zero)) (.fst (.snd (.var (.succ .zero))))) rfl
          (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial) (fun _ _ _ => trivial))))) <~T (by omega)
  refine (cpaMB_ite_u (Bbody := BstartSend + max (bBL + bU64 + bBV) BfsSend) hSafeChall
    (retNoneEs_ok hMono (cP 2 (·.1.2.1))) ?_) <~ (by omega)
  exact sendTail_ok hMono hk hf hMid0 hMid1 hBL hU64 hBV hDefCt hMsgLen hCtRaw hStartSend hFsSend
    (fun _ h => h.1.2.1) (fun _ h => h.2) true
    (hChallMsg (Pc := P2) _ _ _ _ (cpaTriv _) (cP 2 (·.1.2.2.1)) (cP 2 (·.1.2.2.2.1)))
    (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by peel ρ 2; exact hPairSome _ _ hP.1.2.2.1 hP.1.2.2.2.1))
    (cP 2 (·.1.2.2.2.2))
    (fun hP2 => hChallMsg _ _ _ _ (cpaTriv _) (cPR 4 (fun ρ h => (hP2 ρ h).1.2.2.1)) (cPR 4 (fun ρ h => (hP2 ρ h).1.2.2.2.1)))

-- Large 460-line `deliverEC` handler case-split across `cInTransitE`, `vRecvC`, and `commitEC` (~260k heartbeats).
set_option maxHeartbeats 800000 in
/-- **`deliverEC`** (`B = Bes + Barg + k * (bPtEq + bSer + bU64 + bBv) + BstartRecv + BfsRecv + Bcommit + BeqM`).
`cInTransitE` scales with `k` at **`rawCap` (0 * `n` slope!)**, and `eqMExpr_sessOK_asym` runs
**at most once** at `(mOutCap, mCap)`! -/
theorem deliverEC_hsMid_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (cfg : ConfigEC OO)
    {L Δ qep k maxSkip rawCap mCap mOutCap ptCap wPtCap wLen Bmax : ℕ}
    {bPtEq bSer bU64 bBv bU32 bPq bBvM bAd bPl BstartRecv BfsRecv Bcommit : ℕ}
    {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) (hkBmax : k ≤ Bmax)
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv)
    (hMid1 : ∀ hv, hsMid hv → hsOK (k + 1) hv)
    (hsFitE : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hℓFit : Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)))
    (hmFit : Fits w (opFitsK * w * (1 + ((mOutCap + 31) / 32 + 1) + ((mCap + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap → (BitCodec.encode q).length ≤ wPtCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    (hU32 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32)
    (hPq : ∀ (x y : List (BitVec 8)), x.length ≤ mOutCap → y.length ≤ mCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bPq)
    (hBvM : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvM)
    (hAd : ∀ (x y : List (BitVec 8)), x.length ≤ mOutCap → y.length ≤ mCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bAd)
    (hPl : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ bPl)
    {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    (hRrMsg : ∀ idx mOut, rrMsgOK (idx, mOut) →
      idx ≤ Bmax ∧ mOut.1.2.1.length ≤ mOutCap ∧ optBytesLen mOut.1.2.2.2 ≤ mOutCap)
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv hsMid)
    (hFsRecv : FsRecvH hk qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv hsMid rrMsgOK
      (fun rsE ρ rsv => rsvOK k rsv ∧ rsv = (compilePureAuxExpr MB rsE).eval ρ))
    (hCommit : CommitH hk qep k rawCap mCap ptCap Bmax Bcommit)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {es : Expr OO Γ (esTy vpT hsT)}
    {arg : Expr OO Γ (.prod .bool (HdrCtT))}
    {Bes Barg : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (harg : SOK P (cpaE MB arg)
      (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) Barg) :
    SOK P (cpaC MB (deliverEC hk L maxSkip cfg es arg))
      (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI
          qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ rr, out.1 = some rr →
          ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m')))
      (Bes + Barg + k * (bPtEq + bSer + bU64 + bBv) +
        BstartRecv + BfsRecv + Bcommit + (bU32 + bPq + bBvM + bAd + bPl)) := by
  let Btail := k * (bPtEq + bSer + bU64 + bBv) + BstartRecv + BfsRecv + Bcommit + (bU32 + bPq + bBvM + bAd + bPl)
  let Bafter := BstartRecv + BfsRecv + Bcommit + (bU32 + bPq + bBvM + bAd + bPl)
  let BeqM := bU32 + bPq + bBvM + bAd + bPl
  dsimp only [deliverEC]
  refine (cpaMB_let (Bb := Btail) (cpaMB_pair hes harg) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod (esTy vpT hsT) (.prod .bool (HdrCtT))
  let es0E : Expr OO (tupTy :: Γ) (esTy vpT hsT) := .fst (.var .zero)
  refine (cpaMB_ite_u (Bbody := Btail) (abortWin_ok (cpaTriv es0E)) (retNoneEs_ok hMono (cP 1 (·.2.1))) ?_) <~ (by omega)
  have hInTr := (cInTransitE_sessOK (sMac := sMac) (qMac := qMac) hf.hw64 (vpOK := VPI ptCap k)
    (L := L) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap₁ := ptCap) (ptCap₂ := wPtCap)
    (wLen := wLen) (Bmax := Bmax) hf.fits_L hsFitE hPtEq hSer hU64 hBv
    (Γ := tupTy :: Γ) (P := P1) (s := esG es0E) (qParty := otherE (.fst (.snd (.var .zero)))) (c := .snd (.snd (.var .zero)))
    (cP 1 (·.2.1.1)) (cpaTriv _) (cP 1 (·.2.2))) <~ (by omega : 0 + 0 + 0 + k * (bPtEq + bSer + bU64 + bBv) ≤ k * (bPtEq + bSer + bU64 + bBv))
  refine (cpaMB_caseOpt (Bbody := Bafter) (Qa := fun _ r1 => RecInv qep k rawCap mCap ptCap r1)
    hInTr (fun _ r1 _ h => h r1 rfl) (retNoneEs_ok hMono (cP 1 (·.1.2.1))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P2
  have hRecv := vRecvC_hsMid_sessOK hMono hk (wPtCap := wPtCap) (wLen := wLen)
    hf.hw64 hf.hk hMid0 hMid1 hStartRecv hFsRecv (Γ := cRecTy :: tupTy :: Γ) (P := P2)
    (h := esH (.fst (.var (.succ .zero)))) (ctx := esG (.fst (.var (.succ .zero))))
    (p := .fst (.snd (.var (.succ .zero))))
    (s := pGet (cGsSt (esG (.fst (.var (.succ .zero))))) (.fst (.snd (.var (.succ .zero)))))
    (c := .snd (.snd (.var (.succ .zero)))) (rec_ := .some (.var .zero))
    (cP 2 (·.1.2.1.2)) (cP 2 (·.1.2.1.1)) (cpaTriv _) (pGetSt_ok (cP 2 (·.1.2.1.1)) (cpaTriv _))
    (cP 2 (·.1.2.2)) (cpaProj _ rfl (fun ρ hP _ r1 hr1 => by peel ρ 1; injection hr1 with hr1; exact hr1 ▸ hP.2))
  refine (cpaMB_bind (Bb := Bcommit + BeqM) hRecv ?_) <~ (by omega)
  let vrResTy : CkaT := .prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsT
  refine (cpaMB_caseOpt (Bbody := Bcommit + BeqM)
    (Qa := fun _ (inner : Option (CVP ℓ Pt γvT svT ssvT rsvT × ℕ × ℕ × CM ℓ Pt)) =>
      ∀ s2 t0 idx mOut, inner = some (s2, t0, idx, mOut) → VPI ptCap (k + 1) s2 ∧ t0 ≤ k + 1 ∧ rrMsgOK (idx, mOut))
    (cpaMB_noOp_eq (.fst (Expr.var (Γ := vrResTy :: cRecTy :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ inner hP hEq s2 t0 idx mOut hIn => by peel ρ 1; exact hP.2.2 inner s2 t0 idx mOut hEq.symm hIn)
    (retNoneEsSetH_ok hMono (cP 3 (·.1.1.1.2.1.1)) (cP 1 (·.1.2.1))) ?_) <~ (by omega)
  refine (cpaMB_caseOpt (Bbody := Bcommit + BeqM)
    (Qa := fun _ (stim : CVP ℓ Pt γvT svT ssvT rsvT × ℕ × ℕ × CM ℓ Pt) =>
      VPI ptCap (k + 1) stim.1 ∧ stim.2.1 ≤ k + 1 ∧ rrMsgOK (stim.2.2.1, stim.2.2.2))
    (cpaMB_noOp_eq (Expr.var (Γ := .opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) :: vrResTy :: cRecTy :: tupTy :: Γ) .zero) rfl (fun _ _ _ => trivial))
    (fun ρ ⟨s2, t0, idx, mOut⟩ hP hEq => by peel ρ 1; exact hP.2 s2 t0 idx mOut hEq.symm) ?_ ?_) <~ (by omega)
  · refine exposeGoalP ?_; intro P4n
    let ctxRej := .opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) :: vrResTy :: cRecTy :: tupTy :: Γ
    let s0Rej : Expr OO ctxRej (cGsTy vpT) := esG (.fst (.var (.succ (.succ (.succ .zero)))))
    have hMust := (cpaMB_and (cpaMB_bool P4n cfg.deliverWin)
      (cMustBeCorrectE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
        (L := L) (maxSkip := maxSkip) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
        hf.hw64 hf.hMaxAcc (P := P4n) (s := s0Rej) (p := .fst (.snd (.var (.succ (.succ (.succ .zero))))))
        (r := .var (.succ (.succ .zero))) (cP 4 (·.1.1.1.1.2.1.1)) (cpaTriv _) (cpaTriv _))) <~ (by omega : 0 + (0 + 0 + 0) ≤ 0)
    have hs0Mono : SOK P4n (cpaE MB s0Rej) (fun _ gv => CGSI ptCap (k + 1) qep (k + 1) rawCap mCap ptCap Bmax gv) 0 :=
      cP 4 (fun h => cgsStep hMono (Nat.le_succ k) h.1.1.1.1.2.1.1)
    have hGRej := cpaMB_iteE_u hMust ((cGsSetWin_sessOK (sMac := sMac) (qMac := qMac) hs0Mono (cpaMB_bool P4n true)) <~ le_rfl) hs0Mono
    exact retRejInl_ok ((esMk_sessOK (sMac := sMac) (qMac := qMac) (Qab := fun _ _ => True) hGRej
      (cPE 2 (.snd (.var (.succ .zero))) (·.1.1.2.1)) (cpaTriv _)).conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) (by omega))
  · refine exposeGoalP ?_; intro P5
    let stimTy : CkaT := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
    let ctxAcc := stimTy :: .opt stimTy :: vrResTy :: cRecTy :: tupTy :: Γ
    let es0Acc : Expr OO ctxAcc (esTy vpT hsT) := .fst (.var (.succ (.succ (.succ (.succ .zero)))))
    let s0Acc : Expr OO ctxAcc (cGsTy vpT) := esG es0Acc
    let p0Acc : Expr OO ctxAcc .bool := .fst (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
    have hCommitCall := commitEC_sessOK hMono hk hf.hL hCommit (Γ := ctxAcc) (P := P5)
      (es := esSetH es0Acc (.snd (.var (.succ (.succ .zero))))) (s := s0Acc) (p := p0Acc)
      (old := pGet (cGsSt s0Acc) p0Acc) (new := .fst (.var .zero)) (pos := cRecPos (.var (.succ (.succ (.succ .zero)))))
      (esSetH_sessOK (sMac := sMac) (qMac := qMac) (cP 5 (·.1.1.1.1.2.1.1)) (cP 3 (·.1.1.2.1)))
      (cP 5 (·.1.1.1.1.2.1.1)) (cpaTriv _) (pGetSt_ok (cP 5 (·.1.1.1.1.2.1.1)) (cpaTriv _))
      (cP 1 (·.2.1)) (cP 4 (fun h => ⟨h.1.1.1.2.1, le_trans h.1.1.1.2.2.1 hkBmax⟩))
    refine (cpaMB_bind (Bb := BeqM) hCommitCall ?_) <~ (by omega)
    let accResTy : CkaT := .prod (.opt (cGsTy vpT)) (esTy vpT hsT)
    refine (cpaMB_caseOpt (Bbody := BeqM)
      (Qa := fun _ s_acc => CGSI ptCap (k + 1) qep (k + 1) rawCap mCap ptCap Bmax s_acc)
      (cpaMB_noOp_eq (.fst (Expr.var (Γ := accResTy :: ctxAcc) .zero)) rfl (fun _ _ _ => trivial))
      (fun ρ s_acc hP hEq => by peel ρ 1; exact hP.2.2 s_acc hEq.symm)
      ((cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
        peel ρ 1; exact ⟨hP.1.2.1, fun _ h => by cases h⟩))) <~ (Nat.zero_le _)) ?_) <~ (by omega)
    refine exposeGoalP ?_; intro P7
    let ctxFin := cGsTy vpT :: accResTy :: ctxAcc
    let s0Fin : Expr OO ctxFin (cGsTy vpT) := esG (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    let p0Fin : Expr OO ctxFin .bool := .fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    let r1Fin : Expr OO ctxFin cRecTy := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
    let stimFin : Expr OO ctxFin stimTy := .var (.succ (.succ .zero))
    let t'Fin : Expr OO ctxFin .nat := .fst (.snd stimFin)
    let i'Fin : Expr OO ctxFin .nat := .fst (.snd (.snd stimFin))
    let m'Fin : Expr OO ctxFin (.base .msg) := .snd (.snd (.snd stimFin))
    have hMustFin := (cpaMB_and (cpaMB_bool P7 cfg.deliverWin)
      (cMustBeCorrectE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
        (L := L) (maxSkip := maxSkip) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
        hf.hw64 hf.hMaxAcc (P := P7) (s := s0Fin) (p := p0Fin) (r := r1Fin)
        (cP 7 (·.1.1.1.1.1.1.2.1.1)) (cpaTriv _) (cpaTriv _))) <~T (by omega : 0 + (0 + 0 + 0) ≤ 0)
    have hEqM : SOK P7 (cpaE MB (Expr.op (O := OO) CKAOp.eqM (.pair m'Fin (cRecMsg r1Fin)))) (fun _ _ => True) BeqM :=
      (liftReE_compilePureAuxExpr_op MB CKAOp.eqM (.pair m'Fin (cRecMsg r1Fin))
        (OpPre := fun (p : CM ℓ Pt × CM ℓ Pt) _ =>
          p.1.1.2.1.length ≤ mOutCap ∧ optBytesLen p.1.1.2.2.2 ≤ mOutCap ∧ p.2.1.2.1.length ≤ mCap ∧ optBytesLen p.2.1.2.2.2 ≤ mCap)
        (OpPost := fun _ _ _ => True)
        (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
          peel ρ 6; have hm1 := hRrMsg _ _ hP.1.1.2.2.2
          exact ⟨hm1.2.1, hm1.2.2, hP.1.1.1.1.1.2.2.2.1, hP.1.1.1.1.1.2.2.2.2.1⟩))
        (eqMExpr_sessOK_asym hf.hw64 hℓFit hmFit hU32 hPq hBvM hAd hPl)
        (fun _ _ _ h => h) (fun _ _ _ _ _ _ => trivial)) <~T (by omega)
    have hBad : SOK P7 (cpaE MB (.and (.and (.bool cfg.deliverWin) (cMustBeCorrectE L maxSkip s0Fin p0Fin r1Fin))
        (.not (.and (.eqN t'Fin (posEpoch (cRecPos r1Fin))) (.and (.eqN i'Fin (posIdx (cRecPos r1Fin)))
          (Expr.op (O := OO) CKAOp.eqM (.pair m'Fin (cRecMsg r1Fin)))))))) (fun _ _ => True) BeqM :=
      (cpaMB_and hMustFin (cpaMB_not (cpaMB_and
        (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
        (cpaMB_and (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun _ _ _ => trivial)) hEqM)))) <~T (by omega)
    have hsAccOK : SOK P7 (cpaE MB (.var .zero)) (fun _ gv => CGSI ptCap (k + 1) qep (k + 1) rawCap mCap ptCap Bmax gv) 0 := cP 1 (·.2)
    have hGFinal : SOK P7 (cpaE MB (.ite (.and (.and (.bool cfg.deliverWin) (cMustBeCorrectE L maxSkip s0Fin p0Fin r1Fin))
        (.not (.and (.eqN t'Fin (posEpoch (cRecPos r1Fin))) (.and (.eqN i'Fin (posIdx (cRecPos r1Fin)))
          (Expr.op (O := OO) CKAOp.eqM (.pair m'Fin (cRecMsg r1Fin)))))))
        (cGsSetWin (.var .zero) (.bool true)) (.var .zero)))
        (fun _ gv => CGSI ptCap (k + 1) qep (k + 1) rawCap mCap ptCap Bmax gv) BeqM :=
      (cpaMB_iteE_u hBad ((cGsSetWin_sessOK (sMac := sMac) (qMac := qMac) hsAccOK (cpaMB_bool P7 true)) <~ le_rfl) hsAccOK) <~ (by omega)
    have hMOut : SOK P7 (cpaE MB (.ite (cChallContainsE L s0Fin (cRecPos r1Fin)) .none (.some m'Fin)))
        (fun ρ7 (mo' : Option (CM ℓ Pt)) => ∀ m', mo' = some m' → m' = (envHd (envTl (envTl ρ7))).2.2.2) 0 :=
      (cpaMB_iteE_u
        ((cChallContainsE_sessOK (A := A) (Wd := Wd) (sMac := sMac) (qMac := qMac) L hf.fits_L (P := P7)
          (s := s0Fin) (pos := cRecPos r1Fin) (cpaTriv _) (cpaTriv _)) <~T (by omega : 0 + 0 + 0 ≤ 0))
        (cpaProj _ rfl fun _ _ _ _ hm => by cases hm)
        (cpaProj (.some m'Fin) rfl fun ρ _ _ _ hm => by peel ρ 3; exact Option.some.inj hm.symm)) <~ (by omega : 0 + max 0 0 ≤ 0)
    have ht7 : SOK P7 (cpaE MB t'Fin) (fun _ tv => tv ≤ k + 1) 0 := cPE 3 t'Fin (·.1.1.2.2.1)
    have hi7 : SOK P7 (cpaE MB i'Fin) (fun ρ7 iv => iv ≤ Bmax ∧ iv = (envHd (envTl (envTl ρ7))).2.2.1) 0 :=
      cPE 3 i'Fin (fun h => ⟨(hRrMsg _ _ h.1.1.2.2.2).1, rfl⟩)
    have hh7 : SOK P7 (cpaE MB (.snd (.var (.succ .zero)))) (fun _ (ev : CES ℓ Pt γvT svT ssvT rsvT hsT) => hsOK (k + 1) ev.2.1) 0 :=
      cPE 2 (.snd (.var (.succ .zero))) (·.1.2.1.2)
    exact (cpaMB_ret (cpaMB_pair (cpaMB_some (cpaMB_inr .unit (cpaMB_pair ht7 (cpaMB_pair hi7 hMOut))))
        (esSetG_sessOK (sMac := sMac) (qMac := qMac) hh7 hGFinal))).conseq (fun _ h => h)
      (fun ρ7 _ hP7 ⟨⟨_, ⟨⟨tv, iv, mo'⟩, ⟨htv, ⟨hivB, hivEq⟩, hmo'⟩, hrrEq⟩, hoEq⟩, hgF, hhF⟩ => by
        refine ⟨⟨hgF, hhF⟩, fun _ hEq _ _ _ hInr => ?_⟩
        rw [hoEq] at hEq; injection hEq with hEq; rw [← hEq, hrrEq] at hInr; injection hInr with hInr
        rcases hInr with ⟨rfl, rfl, rfl⟩
        exact ⟨htv, hivB, fun m' hm' => by rw [show iv = (envHd (envTl (envTl ρ7))).2.2.1 from hivEq, hmo' m' hm']; exact hP7.1.1.2.2.2⟩)
      (by omega)

-- Large 415-line `injectEC` handler case-split across `cInTransitE`, `vRecvC`, and `commitEC` (~240k heartbeats).
set_option maxHeartbeats 800000 in
/-- **`injectEC`** (`B = Bes + Barg + k * (bPtEq + bSer + bU64 + bBv) + BstartRecv + BfsRecv + Bcommit`). -/
theorem injectEC_hsMid_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (cfg : ConfigEC OO)
    {L Δ qep k maxSkip rawCap mCap mOutCap ptCap wPtCap wLen Bmax : ℕ}
    {bPtEq bSer bU64 bBv BstartRecv BfsRecv Bcommit : ℕ}
    {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv)
    (hMid1 : ∀ hv, hsMid hv → hsOK (k + 1) hv)
    (hsFitE : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap → (BitCodec.encode q).length ≤ wPtCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    (hRrMsg : ∀ idx mOut, rrMsgOK (idx, mOut) →
      idx ≤ Bmax ∧ mOut.1.2.1.length ≤ mOutCap ∧ optBytesLen mOut.1.2.2.2 ≤ mOutCap)
    (hInjFull : ∀ {Γc : List CkaT}
        {Pc : ECtx Γc → Prop}
        (e : Expr OO Γc .nat),
      SOK Pc (cpaE MB e) (fun _ _ => True) 0 →
      SOK Pc (cpaE MB (cfg.injectFullE e)) (fun _ _ => True) 0)
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv hsMid)
    (hFsRecv : FsRecvH hk qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv hsMid rrMsgOK
      (fun rsE ρ rsv => rsvOK k rsv ∧ rsv = (compilePureAuxExpr MB rsE).eval ρ))
    (hCommit : CommitH hk qep k rawCap mCap ptCap Bmax Bcommit)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {es : Expr OO Γ (esTy vpT hsT)}
    {arg : Expr OO Γ (.prod .bool (HdrCtT))}
    {Bes Barg : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (harg : SOK P (cpaE MB arg)
      (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) Barg) :
    SOK P (cpaC MB (injectEC hk L Δ qep cfg es arg))
      (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI
          qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ rr, out.1 = some rr →
          ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m')))
      (Bes + Barg + k * (bPtEq + bSer + bU64 + bBv) + BstartRecv + BfsRecv + Bcommit) := by
  let BInTr := k * (bPtEq + bSer + bU64 + bBv)
  let Bafter := BstartRecv + BfsRecv + Bcommit
  dsimp only [injectEC]
  refine (cpaMB_let (Bb := BInTr + Bafter) (cpaMB_pair hes harg) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod (esTy vpT hsT) (.prod .bool (HdrCtT))
  let es0E : Expr OO (tupTy :: Γ) (esTy vpT hsT) := .fst (.var .zero)
  let s0E : Expr OO (tupTy :: Γ) (cGsTy vpT) := esG es0E
  let p0E : Expr OO (tupTy :: Γ) .bool := .fst (.snd (.var .zero))
  let c0E : Expr OO (tupTy :: Γ) (HdrCtT) := .snd (.snd (.var .zero))
  have hInTr := cInTransitE_sessOK (sMac := sMac) (qMac := qMac) hf.hw64 (vpOK := VPI ptCap k)
    (L := L) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap₁ := ptCap) (ptCap₂ := wPtCap)
    (wLen := wLen) (Bmax := Bmax) hf.fits_L hsFitE hPtEq hSer hU64 hBv
    (Γ := tupTy :: Γ) (P := P1) (s := s0E) (qParty := otherE p0E) (c := c0E)
    (cP 1 (·.2.1.1)) (cpaTriv _) (cP 1 (·.2.2))
  have hIsSomeInTr : SOK P1 (cpaE MB (isSomeE (cInTransitE L s0E (otherE p0E) c0E))) (fun _ _ => True) BInTr := by
    dsimp only [Fig8CkaEngineSOK.cpaE, isSomeE, compilePureAuxExpr]
    exact (Fig8CkaLiftE.liftReE_caseOpt (Bbody := 0) (Qa := fun _ _ => True) hInTr (fun _ _ _ _ => trivial)
      ((liftReE_bool _ false) <~T le_rfl) ((liftReE_bool _ true) <~T le_rfl)) <~T (by omega)
  have hRefuse : SOK P1 (cpaE MB (orE (esAbort es0E) (orE (cGsWin s0E)
      (orE (isSomeE (cInTransitE L s0E (otherE p0E) c0E)) (.not (cSafeInjE Δ s0E)))))) (fun _ _ => True) BInTr :=
    (cpaMB_orE (cpaTriv _) (cpaMB_orE (cpaTriv _) (cpaMB_orE hIsSomeInTr
      (cpaMB_not (cSafeInjE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
        (Δ := Δ) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
        hf.hEpΔ (P := P1) (s := s0E) (cP 1 (·.2.1.1))))))) <~T (by omega)
  refine (cpaMB_ite_u (Bbody := Bafter) hRefuse (retNoneEs_ok hMono (cP 1 (·.2.1))) ?_) <~ (by omega)
  have hRecv := vRecvC_hsMid_sessOK hMono hk (wPtCap := wPtCap) (wLen := wLen)
    hf.hw64 hf.hk hMid0 hMid1 hStartRecv hFsRecv (Γ := tupTy :: Γ) (P := P1)
    (h := esH es0E) (ctx := s0E) (p := p0E) (s := pGet (cGsSt s0E) p0E) (c := c0E) (rec_ := .none)
    (cP 1 (·.2.1.2)) (cP 1 (·.2.1.1)) (cpaTriv _) (pGetSt_ok (cP 1 (·.2.1.1)) (cpaTriv _))
    (cP 1 (·.2.2)) (cpaProj _ rfl fun _ _ _ _ hr => by cases hr)
  refine (cpaMB_bind (Bb := Bcommit) hRecv ?_) <~ (by omega)
  let vrResTy : CkaT := .prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsT
  refine (cpaMB_caseOpt (Bbody := Bcommit)
    (Qa := fun _ (inner : Option (CVP ℓ Pt γvT svT ssvT rsvT × ℕ × ℕ × CM ℓ Pt)) =>
      ∀ s2 t0 idx mOut, inner = some (s2, t0, idx, mOut) → VPI ptCap (k + 1) s2 ∧ t0 ≤ k + 1 ∧ rrMsgOK (idx, mOut))
    (cpaMB_noOp_eq (.fst (Expr.var (Γ := vrResTy :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ inner hP hEq s2 t0 idx mOut hIn => by peel ρ 1; exact hP.2.2 inner s2 t0 idx mOut hEq.symm hIn)
    (retNoneEsSetH_ok hMono (cP 2 (·.1.1.2.1.1)) (cP 1 (·.1.2.1))) ?_) <~ (by omega)
  refine (cpaMB_caseOpt (Bbody := Bcommit)
    (Qa := fun _ (stim : CVP ℓ Pt γvT svT ssvT rsvT × ℕ × ℕ × CM ℓ Pt) =>
      VPI ptCap (k + 1) stim.1 ∧ stim.2.1 ≤ k + 1 ∧ rrMsgOK (stim.2.2.1, stim.2.2.2))
    (cpaMB_noOp_eq (Expr.var (Γ := .opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) :: vrResTy :: tupTy :: Γ) .zero) rfl (fun _ _ _ => trivial))
    (fun ρ ⟨s2, t0, idx, mOut⟩ hP hEq => by peel ρ 1; exact hP.2 s2 t0 idx mOut hEq.symm) ?_ ?_) <~ (by omega)
  · refine exposeGoalP ?_; intro P3n
    exact retRejInl_ok ((esSetH_sessOK (sMac := sMac) (qMac := qMac)
      (cPE 3 (.fst (.var (.succ (.succ .zero)))) (fun h => cgsStep hMono (Nat.le_succ k) h.1.1.1.2.1.1))
      (cPE 2 (.snd (.var (.succ .zero))) (·.1.1.2.1))) <~ (by omega))
  · refine exposeGoalP ?_; intro P4
    let stimTy : CkaT := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
    let ctxIj := stimTy :: .opt stimTy :: vrResTy :: tupTy :: Γ
    let es0Ij : Expr OO ctxIj (esTy vpT hsT) := .fst (.var (.succ (.succ (.succ .zero))))
    let s0Ij : Expr OO ctxIj (cGsTy vpT) := esG es0Ij
    let p0Ij : Expr OO ctxIj .bool := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
    let t'Ij : Expr OO ctxIj .nat := .fst (.snd (.var .zero))
    let i'Ij : Expr OO ctxIj .nat := .fst (.snd (.snd (.var .zero)))
    have hQepLt : SOK P4 (cpaE MB (.lt (.nat (qep + 1)) t'Ij)) (fun ρ4 b => b = decide (qep + 1 < (envHd ρ4).2.1)) 0 :=
      cpaMB_noOp _ rfl (fun _ _ _ => ⟨hf.fits_qep1, trivial⟩) (fun ρ _ _ => by peel ρ 1; rfl)
    refine (cpaMB_ite (Bbody := Bcommit) hQepLt ?_ ?_) <~ (by omega)
    · refine exposeGoalP ?_; intro P4t
      exact retRejInl_ok ((esSetH_sessOK (sMac := sMac) (qMac := qMac)
        (cPE 4 es0Ij (fun h => cgsStep hMono (Nat.le_succ k) h.1.1.1.1.2.1.1))
        (cPE 3 (.snd (.var (.succ (.succ .zero)))) (·.1.1.1.2.1))) <~ (by omega))
    · refine exposeGoalP ?_; intro P4f
      let posIj : Expr OO ctxIj posTy := .pair (otherE p0Ij) (.pair t'Ij i'Ij)
      have hTriv := cTrivialE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
        (L := L) (Δ := Δ) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
        hf.fits_L hf.hEpΔ (P := P4f) (s := s0Ij) (pos := posIj)
        (cP 4 (·.1.1.1.1.2.1.1)) (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ _ => trivial))
      refine (cpaMB_ite_u (Bbody := Bcommit) hTriv ?_ ?_) <~ (by omega)
      · have hCommitCall := commitEC_sessOK hMono hk hf.hL hCommit (Γ := ctxIj) (P := P4f)
          (es := esSetH es0Ij (.snd (.var (.succ (.succ .zero))))) (s := s0Ij) (p := p0Ij)
          (old := pGet (cGsSt s0Ij) p0Ij) (new := .fst (.var .zero)) (pos := posIj)
          (esSetH_sessOK (sMac := sMac) (qMac := qMac) (cPE 4 es0Ij (·.1.1.1.1.2.1.1)) (cPE 3 (.snd (.var (.succ (.succ .zero)))) (·.1.1.1.2.1)))
          (cP 4 (·.1.1.1.1.2.1.1)) (cpaTriv _) (pGetSt_ok (cP 4 (·.1.1.1.1.2.1.1)) (cpaTriv _))
          (cP 1 (·.1.2.1))
          (cpaMB_noOp posIj rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ hP _ => by
            peel ρ 1; exact ⟨Nat.le_of_not_lt (decide_eq_false_iff_not.mp hP.2.symm), (hRrMsg _ _ hP.1.2.2.2).1⟩))
        refine (cpaMB_bind (Bb := 0) hCommitCall ?_) <~ (by omega)
        let accResTy : CkaT := .prod (.opt (cGsTy vpT)) (esTy vpT hsT)
        refine (cpaMB_caseOpt (Bbody := 0)
          (Qa := fun _ s_acc => CGSI ptCap (k + 1) qep (k + 1) rawCap mCap ptCap Bmax s_acc)
          (cpaMB_noOp_eq (.fst (Expr.var (Γ := accResTy :: ctxIj) .zero)) rfl (fun _ _ _ => trivial))
          (fun ρ s_acc hP hEq => by peel ρ 1; exact hP.2.2 s_acc hEq.symm)
          (cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
            peel ρ 1; exact ⟨hP.1.2.1, fun _ h => by cases h⟩))) ?_) <~ (by omega)
        refine exposeGoalP ?_; intro P6
        have hOutIj : SOK P6 (cpaE MB (.some (.inr (t := .unit) (.pair (.fst (.snd (.var (.succ (.succ .zero)))))
            (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero)))))) (.some (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))))))
            (fun _ (o : Option (CRR ℓ Pt)) => ∀ rr, o = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
              t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m'))) 0 :=
          cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ hP _ rr hEq t' i' mo' hInr => by
            peel ρ 3; injection hEq with hEq; rw [← hEq] at hInr; injection hInr with hInr
            rcases hInr with ⟨rfl, rfl, rfl⟩
            exact ⟨hP.1.1.1.2.2.1, (hRrMsg _ _ hP.1.1.1.2.2.2).1, fun _ hm' => by injection hm' with hm'; exact hm' ▸ hP.1.1.1.2.2.2⟩)
        exact sessOK_conseqQ (by omega) (fun _ _ _ h => ⟨⟨h.2.1, h.2.2⟩, h.1⟩)
          (cpaMB_ret (cpaMB_pair hOutIj (esSetG_sessOK (sMac := sMac) (qMac := qMac)
            (cPE 2 (.snd (.var (.succ .zero))) (·.1.2.1.2)) (cPE 1 (.var .zero) (·.2)))))
      · have hs0Mono : SOK P4f (cpaE MB s0Ij) (fun _ gv => CGSI ptCap (k + 1) qep (k + 1) rawCap mCap ptCap Bmax gv) 0 :=
          cP 4 (fun h => cgsStep hMono (Nat.le_succ k) h.1.1.1.1.2.1.1)
        have hGIj := (cpaMB_iteE_u (hInjFull (Pc := P4f) t'Ij (cpaTriv _))
          ((cGsSetWin_sessOK (sMac := sMac) (qMac := qMac) hs0Mono (cpaMB_bool P4f true)) <~ le_rfl) hs0Mono) <~ (by omega : 0 + max 0 0 ≤ 0)
        have hesH4f : SOK P4f (cpaE MB (esSetH es0Ij (.snd (.var (.succ (.succ .zero))))))
            (fun _ (ev : CES ℓ Pt γvT svT ssvT rsvT hsT) => hsOK (k + 1) ev.2.1) 0 :=
          (esSetH_sessOK (sMac := sMac) (qMac := qMac) (P := P4f) (Qg := fun _ _ => True)
            (Qh := fun _ hv => hsOK (k + 1) hv) (cpaTriv es0Ij)
            (cPE 3 (.snd (.var (.succ (.succ .zero)))) (·.1.1.1.2.1))).conseq (fun _ h => h) (fun _ _ _ h => h.2) (by omega)
        exact retRejInl_ok ((esSetG_sessOK (sMac := sMac) (qMac := qMac) hesH4f hGIj) <~ (by omega))

theorem deliverEC_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK) (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (cfg : ConfigEC OO)
    {L Δ qep k maxSkip rawCap mCap mOutCap ptCap wPtCap wLen Bmax : ℕ}
    {bPtEq bSer bU64 bBv bU32 bPq bBvM bAd bPl BstartRecv BfsRecv Bcommit : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) (hkBmax : k ≤ Bmax)
    (hsFitE : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hℓFit : Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)))
    (hmFit : Fits w (opFitsK * w * (1 + ((mOutCap + 31) / 32 + 1) + ((mCap + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap → (BitCodec.encode q).length ≤ wPtCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    (hU32 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32)
    (hPq : ∀ (x y : List (BitVec 8)), x.length ≤ mOutCap → y.length ≤ mCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bPq)
    (hBvM : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvM)
    (hAd : ∀ (x y : List (BitVec 8)), x.length ≤ mOutCap → y.length ≤ mCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bAd)
    (hPl : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ bPl)
    {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    (hRrMsg : ∀ idx mOut, rrMsgOK (idx, mOut) → idx ≤ Bmax ∧ mOut.1.2.1.length ≤ mOutCap ∧ optBytesLen mOut.1.2.2.2 ≤ mOutCap)
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv (hsOK k))
    (hFsRecv : FsRecvH hk qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv (hsOK k) rrMsgOK (fun _ _ rsv => rsvOK k rsv))
    (hCommit : CommitH hk qep k rawCap mCap ptCap Bmax Bcommit)
    {Γ : List CkaT} {P : ECtx Γ → Prop} {es : Expr OO Γ (esTy vpT hsT)} {arg : Expr OO Γ (.prod .bool HdrCtT)} {Bes Barg : ℕ}
    (hes : SOK P (cpaE MB es) (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (harg : SOK P (cpaE MB arg) (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) Barg) :
    SOK P (cpaC MB (deliverEC hk L maxSkip cfg es arg))
      (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m')))
      (Bes + Barg + k * (bPtEq + bSer + bU64 + bBv) + BstartRecv + BfsRecv + Bcommit + (bU32 + bPq + bBvM + bAd + bPl)) :=
  deliverEC_hsMid_sessOK hMono hk cfg hf hkBmax (hsMid := hsOK k) (fun _ h => h)
    (fun _ h => hMono.hs_mono (Nat.le_succ k) h) hsFitE hℓFit hmFit hPtEq hSer hU64 hBv
    hU32 hPq hBvM hAd hPl hRrMsg hStartRecv
    (fun hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE hrsE hhdrE heE hrecE =>
      hFsRecv hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE
        (hrsE.conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl) hhdrE heE hrecE)
    hCommit hes harg

theorem injectEC_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK) (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (cfg : ConfigEC OO)
    {L Δ qep k maxSkip rawCap mCap mOutCap ptCap wPtCap wLen Bmax : ℕ}
    {bPtEq bSer bU64 bBv BstartRecv BfsRecv Bcommit : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    (hsFitE : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap → (BitCodec.encode q).length ≤ wPtCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    (hRrMsg : ∀ idx mOut, rrMsgOK (idx, mOut) → idx ≤ Bmax ∧ mOut.1.2.1.length ≤ mOutCap ∧ optBytesLen mOut.1.2.2.2 ≤ mOutCap)
    (hInjFull : ∀ {Γc : List CkaT} {Pc : ECtx Γc → Prop} (e : Expr OO Γc .nat),
      SOK Pc (cpaE MB e) (fun _ _ => True) 0 → SOK Pc (cpaE MB (cfg.injectFullE e)) (fun _ _ => True) 0)
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv (hsOK k))
    (hFsRecv : FsRecvH hk qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv (hsOK k) rrMsgOK (fun _ _ rsv => rsvOK k rsv))
    (hCommit : CommitH hk qep k rawCap mCap ptCap Bmax Bcommit)
    {Γ : List CkaT} {P : ECtx Γ → Prop} {es : Expr OO Γ (esTy vpT hsT)} {arg : Expr OO Γ (.prod .bool HdrCtT)} {Bes Barg : ℕ}
    (hes : SOK P (cpaE MB es) (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (harg : SOK P (cpaE MB arg) (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) Barg) :
    SOK P (cpaC MB (injectEC hk L Δ qep cfg es arg))
      (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m')))
      (Bes + Barg + k * (bPtEq + bSer + bU64 + bBv) + BstartRecv + BfsRecv + Bcommit) :=
  injectEC_hsMid_sessOK hMono hk cfg hf (hsMid := hsOK k) (fun _ h => h)
    (fun _ h => hMono.hs_mono (Nat.le_succ k) h) hsFitE hPtEq hSer hU64 hBv hRrMsg hInjFull
    hStartRecv
    (fun hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE hrsE hhdrE heE hrecE =>
      hFsRecv hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE
        (hrsE.conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl) hhdrE heE hrecE)
    hCommit hes harg

theorem deliverEC_eq_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK) (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (cfg : ConfigEC OO)
    {L Δ qep k maxSkip rawCap mCap mOutCap ptCap wPtCap wLen Bmax : ℕ}
    {bPtEq bSer bU64 bBv bU32 bPq bBvM bAd bPl BstartRecv BfsRecv Bcommit : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) (hkBmax : k ≤ Bmax)
    (hsFitE : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hℓFit : Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)))
    (hmFit : Fits w (opFitsK * w * (1 + ((mOutCap + 31) / 32 + 1) + ((mCap + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap → (BitCodec.encode q).length ≤ wPtCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    (hU32 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32)
    (hPq : ∀ (x y : List (BitVec 8)), x.length ≤ mOutCap → y.length ≤ mCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bPq)
    (hBvM : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvM)
    (hAd : ∀ (x y : List (BitVec 8)), x.length ≤ mOutCap → y.length ≤ mCap →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bAd)
    (hPl : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ bPl)
    {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    (hRrMsg : ∀ idx mOut, rrMsgOK (idx, mOut) → idx ≤ Bmax ∧ mOut.1.2.1.length ≤ mOutCap ∧ optBytesLen mOut.1.2.2.2 ≤ mOutCap)
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv (hsOK k))
    (hFsRecv : FsRecvH hk qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv (hsOK k) rrMsgOK
      (fun rsE ρh rsv => rsv = (compilePureAuxExpr MB rsE).eval ρh ∧ rsvOK k rsv))
    (hCommit : CommitH hk qep k rawCap mCap ptCap Bmax Bcommit)
    {Γ : List CkaT} {P : ECtx Γ → Prop} {es : Expr OO Γ (esTy vpT hsT)} {arg : Expr OO Γ (.prod .bool HdrCtT)} {Bes Barg : ℕ}
    (hes : SOK P (cpaE MB es) (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (harg : SOK P (cpaE MB arg) (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) Barg) :
    SOK P (cpaC MB (deliverEC hk L maxSkip cfg es arg))
      (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m')))
      (Bes + Barg + k * (bPtEq + bSer + bU64 + bBv) + BstartRecv + BfsRecv + Bcommit + (bU32 + bPq + bBvM + bAd + bPl)) :=
  deliverEC_hsMid_sessOK hMono hk cfg hf hkBmax (hsMid := hsOK k) (fun _ h => h)
    (fun _ h => hMono.hs_mono (Nat.le_succ k) h) hsFitE hℓFit hmFit hPtEq hSer hU64 hBv
    hU32 hPq hBvM hAd hPl hRrMsg hStartRecv
    (fun hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE hrsE hhdrE heE hrecE =>
      hFsRecv hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE
        (hrsE.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.2, h.1⟩) le_rfl) hhdrE heE hrecE)
    hCommit hes harg

theorem injectEC_eq_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK) (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT) (cfg : ConfigEC OO)
    {L Δ qep k maxSkip rawCap mCap mOutCap ptCap wPtCap wLen Bmax : ℕ}
    {bPtEq bSer bU64 bBv BstartRecv BfsRecv Bcommit : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    (hsFitE : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap → (BitCodec.encode q).length ≤ wPtCap →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    (hRrMsg : ∀ idx mOut, rrMsgOK (idx, mOut) → idx ≤ Bmax ∧ mOut.1.2.1.length ≤ mOutCap ∧ optBytesLen mOut.1.2.2.2 ≤ mOutCap)
    (hInjFull : ∀ {Γc : List CkaT} {Pc : ECtx Γc → Prop} (e : Expr OO Γc .nat),
      SOK Pc (cpaE MB e) (fun _ _ => True) 0 → SOK Pc (cpaE MB (cfg.injectFullE e)) (fun _ _ => True) 0)
    (hStartRecv : StartRecvH hk qep k rawCap mCap ptCap wPtCap Bmax BstartRecv (hsOK k))
    (hFsRecv : FsRecvH hk qep k rawCap mCap ptCap wPtCap wLen Bmax BfsRecv (hsOK k) rrMsgOK
      (fun rsE ρh rsv => rsv = (compilePureAuxExpr MB rsE).eval ρh ∧ rsvOK k rsv))
    (hCommit : CommitH hk qep k rawCap mCap ptCap Bmax Bcommit)
    {Γ : List CkaT} {P : ECtx Γ → Prop} {es : Expr OO Γ (esTy vpT hsT)} {arg : Expr OO Γ (.prod .bool HdrCtT)} {Bes Barg : ℕ}
    (hes : SOK P (cpaE MB es) (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (harg : SOK P (cpaE MB arg) (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) Barg) :
    SOK P (cpaC MB (injectEC hk L Δ qep cfg es arg))
      (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m')))
      (Bes + Barg + k * (bPtEq + bSer + bU64 + bBv) + BstartRecv + BfsRecv + Bcommit) :=
  injectEC_hsMid_sessOK hMono hk cfg hf (hsMid := hsOK k) (fun _ h => h)
    (fun _ h => hMono.hs_mono (Nat.le_succ k) h) hsFitE hPtEq hSer hU64 hBv hRrMsg hInjFull
    hStartRecv
    (fun hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE hrsE hhdrE heE hrecE =>
      hFsRecv hE ctxE pE tE rsE hdrE eE recE hhE hctxE hpE htE
        (hrsE.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.2, h.1⟩) le_rfl) hhdrE heE hrecE)
    hCommit hes harg

/-- **`corrEC`** (`B = Bes + Bp + Breveal`). -/
theorem corrEC_sessOK
    (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {L Δ qep k maxSkip rawCap mCap ptCap Bmax Breveal : ℕ}
    {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    {psOK : CPS ℓ Pt → Prop}
    (hReveal : RevealH hk qep k rawCap mCap ptCap Bmax Breveal psOK)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {es : Expr OO Γ (esTy vpT hsT)} {p : Expr OO Γ .bool} {Bes Bp : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (hp : SOK P (cpaE MB p) (fun _ _ => True) Bp) :
    SOK P (cpaC MB (corrEC hk L π es p))
      (fun _ (out : Option (CPS ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI
          qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ st, out.1 = some st → psOK st)
      (Bes + Bp + Breveal) := by
  dsimp only [corrEC]
  refine (cpaMB_let (Bb := Breveal) (cpaMB_pair hes hp) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  let tupTy : CkaT := .prod (esTy vpT hsT) .bool
  let es0E : Expr OO (tupTy :: Γ) (esTy vpT hsT) := .fst (.var .zero)
  let s0E : Expr OO (tupTy :: Γ) (cGsTy vpT) := esG es0E
  let p0E : Expr OO (tupTy :: Γ) .bool := .snd (.var .zero)
  have hRefuse : SOK P1 (cpaE MB (orE (esAbort es0E) (orE (cGsWin s0E) (.not (cCorrAllowedE L s0E p0E))))) (fun _ _ => True) 0 :=
    (cpaMB_orE (cpaTriv _) (cpaMB_orE (cpaTriv _)
      (cpaMB_not (cCorrAllowedE_sessOK (sMac := sMac) (qMac := qMac) L hf.fits_L (P := P1) (s := s0E) (p := p0E) (cpaTriv _) (cpaTriv _))))) <~T (by omega)
  refine (cpaMB_ite_u (Bbody := Breveal) hRefuse (retNoneEs_ok hMono (cP 1 (·.2.1))) ?_) <~ (by omega)
  have hAfter := cAfterCorrE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
    (L := L) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
    hf.fits_L hf.hk (P := P1) (s := s0E) (p := p0E) (cP 1 (·.2.1.1)) (cpaTriv _)
  have hDoom : SOK P1 (cpaE MB (orE (leakDoomE L π s0E (cAfterCorrE L s0E p0E)) (corrDoomE π s0E p0E))) (fun _ _ => True) 0 :=
    (cpaMB_orE (leakDoomE_sessOK (sMac := sMac) (qMac := qMac) L π hf.fits_L hf.htStar hf.fits_tL (P := P1)
        (g := s0E) (g' := cAfterCorrE L s0E p0E) (cpaTriv _) (hAfter <~T le_rfl))
      (corrDoomE_sessOK (sMac := sMac) (qMac := qMac) π hf.htStar hf.fits_tL (P := P1) (g := s0E) (p := p0E) (cpaTriv _) (cpaTriv _))) <~T (by omega)
  refine (cpaMB_ite_u (Bbody := Breveal) hDoom (retAbortEs_ok hMono (cP 1 (·.2.1))) ?_) <~ (by omega)
  have hCall := hReveal (Γh := tupTy :: Γ) (Ph := P1) (esH es0E) s0E p0E (pGet (cGsSt s0E) p0E)
    (cP 1 (·.2.1.2)) (cP 1 (·.2.1.1)) (cpaTriv _) (pGetSt_ok (cP 1 (·.2.1.1)) (cpaTriv _))
  refine (cpaMB_bind (Bb := 0) hCall ?_) <~ (by omega)
  let rvResTy : CkaT := .prod (.opt (PsT)) hsT
  refine (cpaMB_caseOpt (Bbody := 0) (Qa := fun _ st => psOK st)
    (cpaMB_noOp_eq (.fst (Expr.var (Γ := rvResTy :: tupTy :: Γ) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ st hP hEq => by peel ρ 1; exact hP.2.2 st hEq.symm)
    (retNoneEsSetH_ok hMono (cP 2 (·.1.1.2.1.1)) (cP 1 (·.1.2.1))) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P3
  have hAfterWk := (cAfterCorrE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap (k + 1))
    (L := L) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax)
    hf.fits_L hf.hk (Γ := PsT :: rvResTy :: tupTy :: Γ) (P := P3)
    (s := esG (.fst (.var (.succ (.succ .zero))))) (p := .snd (.var (.succ (.succ .zero))))
    (cP 3 (fun h => cgsStep hMono le_rfl h.1.1.2.1.1)) (cpaTriv _)) <~ (by omega : 0 + 0 ≤ 0)
  have hSt3 : SOK P3 (cpaE MB (.var .zero)) (fun _ st => psOK st) 0 := cPE 1 (.var .zero) (·.2)
  have hH3 : SOK P3 (cpaE MB (.snd (.var (.succ .zero)))) (fun _ hv => hsOK (k + 1) hv) 0 := cPE 2 (.snd (.var (.succ .zero))) (·.1.2.1)
  exact (cpaMB_ret (cpaMB_pair (cpaMB_some hSt3)
      (esMk_sessOK (sMac := sMac) (qMac := qMac) (Qab := fun _ _ => True) hAfterWk hH3 (cpaTriv _)))).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hst, hoEq⟩, hg1, hh1, _⟩ => ⟨⟨hg1, hh1⟩, fun _ hEq => by rw [hoEq] at hEq; injection hEq with hEq; exact hEq ▸ hst⟩)
    (by omega)

-- Top-level 5-arm `caseSum` dispatcher combining `transmitEC`, `challEC`, `deliverEC`, `injectEC`, `corrEC`.
set_option maxHeartbeats 800000 in
/-- **`implEC`** (`B = Bes + Bq + max Btr (max Bch (max Bdl (max Bij Bcr)))`):
combines all five handlers with tight `max` across the disjoint query arms! -/
theorem implEC_sessOK
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO) (π : Policy)
    {k rawCap mCap ptCap wPtCap wLen Bmax Btr Bch Bdl Bij Bcr : ℕ}
    {rOK : Option (BitVec 256) → Prop}
    {mOK : CM ℓ Pt → Prop}
    {ctOK : (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {rrMsgOK : ℕ × CM ℓ Pt → Prop}
    {psOK : CPS ℓ Pt → Prop}
    (hTr : ∀ {Γx : List CkaT}
        {Px : ECtx Γx → Prop}
        (esE : Expr OO Γx (esTy vpT hsT))
        (xE : Expr OO Γx (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))),
      SOK Px (cpaE MB esE)
        (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) 0 →
      SOK Px (cpaE MB xE)
        (fun _ (av : Bool × CM ℓ Pt × Option (BitVec 256)) => mOK av.2.1 ∧ rOK av.2.2) 0 →
      SOK Px (cpaC MB (transmitEC hk L Δ qep π esE xE))
        (fun _ (out : Option (CHdrCt ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
          ESI
            qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
          ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2) Btr)
    (hCh : ∀ {Γx : List CkaT}
        {Px : ECtx Γx → Prop}
        (esE : Expr OO Γx (esTy vpT hsT))
        (xE : Expr OO Γx (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))),
      SOK Px (cpaE MB esE)
        (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) 0 →
      SOK Px (cpaE MB xE)
        (fun _ (av : Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) =>
          mOK av.2.1 ∧ mOK av.2.2.1 ∧ rOK av.2.2.2) 0 →
      SOK Px (cpaC MB (challEC hk L Δ qep cfg π esE xE))
        (fun _ (out : Option (CHdrCt ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
          ESI
            qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
          ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2) Bch)
    (hDl : ∀ {Γx : List CkaT}
        {Px : ECtx Γx → Prop}
        (esE : Expr OO Γx (esTy vpT hsT))
        (xE : Expr OO Γx (.prod .bool (HdrCtT))),
      SOK Px (cpaE MB esE)
        (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) 0 →
      SOK Px (cpaE MB xE)
        (fun _ (av : Bool × CHdrCt ℓ Pt) =>
          optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) 0 →
      SOK Px (cpaC MB (deliverEC hk L maxSkip cfg esE xE))
        (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
          ESI
            qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
          ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m'))) Bdl)
    (hIj : ∀ {Γx : List CkaT}
        {Px : ECtx Γx → Prop}
        (esE : Expr OO Γx (esTy vpT hsT))
        (xE : Expr OO Γx (.prod .bool (HdrCtT))),
      SOK Px (cpaE MB esE)
        (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) 0 →
      SOK Px (cpaE MB xE)
        (fun _ (av : Bool × CHdrCt ℓ Pt) =>
          optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) 0 →
      SOK Px (cpaC MB (injectEC hk L Δ qep cfg esE xE))
        (fun _ (out : Option (CRR ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
          ESI
            qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
          ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m'))) Bij)
    (hCr : ∀ {Γx : List CkaT}
        {Px : ECtx Γx → Prop}
        (esE : Expr OO Γx (esTy vpT hsT)) (xE : Expr OO Γx .bool),
      SOK Px (cpaE MB esE)
        (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) 0 →
      SOK Px (cpaE MB xE) (fun _ _ => True) 0 →
      SOK Px (cpaC MB (corrEC hk L π esE xE))
        (fun _ (out : Option (CPS ℓ Pt) × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
          ESI
            qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
          ∀ st, out.1 = some st → psOK st) Bcr)
    {Γ : List CkaT}
    {P : ECtx Γ → Prop}
    {es : Expr OO Γ (esTy vpT hsT)}
    {q : Expr OO Γ (SMQT)} {Bes Bq : ℕ}
    (hes : SOK P (cpaE MB es)
      (fun _ ev => ESI qep k rawCap mCap ptCap Bmax ev) Bes)
    (hq : SOK P (cpaE MB q)
      (fun _ (qv : CSMQ ℓ Pt) =>
        match qv with
        | .inl (.inl (.inl (.inl x))) => mOK x.2.1 ∧ rOK x.2.2
        | .inl (.inl (.inl (.inr x))) => mOK x.2.1 ∧ mOK x.2.2.1 ∧ rOK x.2.2.2
        | .inl (.inl (.inr x)) => optPtBitsLe wPtCap x.2.1.2 ∧ x.2.2.2.1.1.length ≤ wLen
        | .inl (.inr x) => optPtBitsLe wPtCap x.2.1.2 ∧ x.2.2.2.1.1.length ≤ wLen
        | .inr _ => True) Bq) :
    SOK P (cpaC MB (implEC hk L Δ qep maxSkip cfg π es q))
      (fun _ (out : CSMR ℓ Pt × CES ℓ Pt γvT svT ssvT rsvT hsT) =>
        ESI
          qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inl (some hc)))) →
          hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2) ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inr (some hc)))) →
          hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2) ∧
        (∀ rr t' i' mo', out.1 = .inl (.inl (.inr (some rr))) → rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m'))) ∧
        (∀ rr t' i' mo', out.1 = .inl (.inr (some rr)) → rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ Bmax ∧ (∀ m', mo' = some m' → rrMsgOK (i', m'))) ∧
        (∀ st, out.1 = .inr (some st) → psOK st))
      (Bes + Bq + max Btr (max Bch (max Bdl (max Bij Bcr)))) := by
  let Bmax5 := max Btr (max Bch (max Bdl (max Bij Bcr)))
  dsimp only [implEC]
  refine (cpaMB_let (Bb := Bmax5) (cpaMB_pair hes hq) ?_) <~ (by omega)
  let tTr : CkaT := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let tCh : CkaT := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let tDl : CkaT := .prod .bool (HdrCtT)
  let tS3 : CkaT := .sum tTr tCh; let tS2 : CkaT := .sum tS3 tDl; let tS1 : CkaT := .sum tS2 tDl
  let tupTy : CkaT := .prod (esTy vpT hsT) (SMQT)
  let Qa4 {Γz : List CkaT} : ECtx Γz → (Bool × CM ℓ Pt × Option (BitVec 256)) → Prop := fun _ x => mOK x.2.1 ∧ rOK x.2.2
  let Qb4 {Γz : List CkaT} : ECtx Γz → (Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) → Prop := fun _ x => mOK x.2.1 ∧ mOK x.2.2.1 ∧ rOK x.2.2.2
  let Qb3 {Γz : List CkaT} : ECtx Γz → (Bool × CHdrCt ℓ Pt) → Prop := fun _ x => optPtBitsLe wPtCap x.2.1.2 ∧ x.2.2.2.1.1.length ≤ wLen
  let Qa3 {Γz : List CkaT} : ECtx Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa4 ρ x | Sum.inr y => Qb4 ρ y
  let Qa2 {Γz : List CkaT} : ECtx Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa3 ρ x | Sum.inr y => Qb3 ρ y
  let Qa1 {Γz : List CkaT} : ECtx Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa2 ρ x | Sum.inr y => Qb3 ρ y
  refine (cpaMB_caseSum (Bbody := Bmax5) Qa1 (fun _ (_ : Bool) => True)
    (cpaProj (.snd (Expr.var (Γ := tupTy :: Γ) .zero)) rfl (fun ρ hP _ => by rcases ρ with _ | ⟨⟨_, q0⟩, _⟩; rcases q0 with (((_ | _) | _) | _) | _ <;> exact hP.2.2)) ?_ ?_) <~ (by omega)
  · refine (cpaMB_caseSum (Bbody := Bmax5) Qa2 Qb3
      (cpaProj (.var .zero) rfl (fun ρ hP _ => by rcases ρ with _ | ⟨x, _⟩; rcases x with ((_ | _) | _) | _ <;> exact hP.2)) ?_ ?_) <~ (by omega)
    · refine (cpaMB_caseSum (Bbody := Bmax5) Qa3 Qb3
        (cpaProj (.var .zero) rfl (fun ρ hP _ => by rcases ρ with _ | ⟨x, _⟩; rcases x with (_ | _) | _ <;> exact hP.2)) ?_ ?_) <~ (by omega)
      · refine (cpaMB_caseSum (Bbody := Bmax5) Qa4 Qb4
          (cpaProj (.var .zero) rfl (fun ρ hP _ => by rcases ρ with _ | ⟨x, _⟩; rcases x with _ | _ <;> exact hP.2)) ?_ ?_) <~ (by omega)
        · refine exposeGoalP ?_; intro P5tr
          refine (cpaMB_bind (Bb := 0) (hTr (Γx := tTr :: tS3 :: tS2 :: tS1 :: tupTy :: Γ) (Px := P5tr)
            (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero) (cP 5 (·.1.1.1.1.2.1)) (cP 1 (·.2))) ?_) <~ (by sess_work_arith)
          exact cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
            rcases ρ with _ | ⟨⟨r0, es0⟩, _⟩
            dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get, envHd] at hP ⊢
            refine ⟨hP.2.1, fun _ h => ?_, (fun _ h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
            injection h with h; injection h with h; injection h with h; injection h with h; exact hP.2.2 _ h))
        · refine exposeGoalP ?_; intro P5ch
          refine (cpaMB_bind (Bb := 0) (hCh (Γx := tCh :: tS3 :: tS2 :: tS1 :: tupTy :: Γ) (Px := P5ch)
            (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero) (cP 5 (·.1.1.1.1.2.1)) (cP 1 (·.2))) ?_) <~ (by sess_work_arith)
          exact cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
            rcases ρ with _ | ⟨⟨r0, es0⟩, _⟩
            dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get, envHd] at hP ⊢
            refine ⟨hP.2.1, (fun _ h => by cases h), fun _ h => ?_, (fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
            injection h with h; injection h with h; injection h with h; injection h with h; exact hP.2.2 _ h))
      · refine exposeGoalP ?_; intro P4dl
        refine (cpaMB_bind (Bb := 0) (hDl (Γx := tDl :: tS2 :: tS1 :: tupTy :: Γ) (Px := P4dl)
          (.fst (.var (.succ (.succ (.succ .zero))))) (.var .zero) (cP 4 (·.1.1.1.2.1)) (cP 1 (·.2))) ?_) <~ (by sess_work_arith)
        exact cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
          rcases ρ with _ | ⟨⟨r0, es0⟩, _⟩
          dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get, envHd] at hP ⊢
          refine ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h), fun _ _ _ _ h => ?_, (fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
          injection h with h; injection h with h; injection h with h; exact hP.2.2 _ h _ _ _))
    · refine exposeGoalP ?_; intro P3ij
      refine (cpaMB_bind (Bb := 0) (hIj (Γx := tDl :: tS1 :: tupTy :: Γ) (Px := P3ij)
        (.fst (.var (.succ (.succ .zero)))) (.var .zero) (cP 3 (·.1.1.2.1)) (cP 1 (·.2))) ?_) <~ (by sess_work_arith)
      exact cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
        rcases ρ with _ | ⟨⟨r0, es0⟩, _⟩
        dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get, envHd] at hP ⊢
        refine ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ h => by cases h), fun _ _ _ _ h => ?_, (fun _ h => by cases h)⟩
        injection h with h; injection h with h; exact hP.2.2 _ h _ _ _))
  · refine exposeGoalP ?_; intro P2cr
    refine (cpaMB_bind (Bb := 0) (hCr (Γx := .bool :: tupTy :: Γ) (Px := P2cr)
      (.fst (.var (.succ .zero))) (.var .zero) (cP 2 (·.1.2.1)) (cpaTriv _)) ?_) <~ (by sess_work_arith)
    exact cpaMB_ret (cpaMB_noOp _ (by exact rfl) (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨r0, es0⟩, _⟩
      dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, Env.get, envHd] at hP ⊢
      refine ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h), fun _ h => ?_⟩
      injection h with h; exact hP.2.2 _ h))

end EngineMonadicHandlers

end CkaHandlers

end Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers
