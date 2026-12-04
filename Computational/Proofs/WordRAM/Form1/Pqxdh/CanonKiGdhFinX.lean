/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Dynamic `finish` `exactX` & `CompXB` bound for `canonKiTGdhR` (`CanonKiGdhFinX`)

Untrusted, proof-side only (`Computational/Proofs/`). Closes the dynamic `.finish` extra-time
obligation (`xFin`) for `#12` (`PQ-KI-SIM-gdh`, `canonKiTGdhR` / `gdh1KeyKindFinishCH` /
`gdhFinishKH`) against L5's exact `canonKeyIndNatFuels.gdhXF` polynomial:

```
kiGdhXF b = 1000000000 + 500000000 * (mOn * (mOn + 1)) + 50000000 * mOff
```

where `mOn = keyIndKindCounts b 0 = min b.q_on b.q_total` and
`mOff = keyIndKindCounts b 1 = min b.q_ro b.q_total`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhFinX


open OracleComp OracleSpec
open _root_.MainSecurity (ramWireMax)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ops PTag Sig
  Ty UniformSamplerTag Var atomicPureOps bundleT pqAtomicOps pqAtomicSig pqKeyIndCodec
  pqSigAndDdhIface)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Costed (PB pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedCtx embedTy exprRename
  exprRename_eval mapComp mapExpr tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (fgActiveTotalIndexCount
  gdh1KeyActiveStateTy genOpkActiveGdhB initPrin1KeyActiveGdhB)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdh1KeyKindBaseInit gdh1KeyKindInitC gdhKindGenOpkLeg gdhKindInitPrinLeg
  gdhKindRoArm gdhWrapDelegNoFgLeg initParams1KeyKindC liftSigDdhNoFgArm liftSigDdhSessArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindFinishCH gdh1KeyKindHandleCH
   gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindGenSpkLegH gdhKindInitiateSessLegH
   genSpk1KeyActiveGdhBH genSpkGdhActiveBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (atomicRNoneE
  dispatchKeyIndQ ren2 ren3 ren4 runAt2 runAt3 runAt4 wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  fgSessCtrTy gdhLift1Key keyIndKFuelsOfBudget liftGdhAtomic parsedMissRespSimE rawMissRespSimE
  ren1 roHitRespSimE roParsedPostPosShadowAtomicC roParsedShadowAtomicC roRawFallbackShadowAtomicC
  runAt1 simShadowAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
  (acceptNoOpkGdhShadowBH acceptOpkGdh2ShadowBH acceptOpkGdhCoreShadowBH extractMode0KCH
   gdhFinishKH initiateGdhActiveShadowInnerBH)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE_eval clampFixedVal
  clampFixedVal_bounded clampFixedVal_of_not_needsClamp clampIn1 clampPhase1 needsClamp renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exprExtra_eq_zero_of_noOp
  kiTComp kiTSupp kiTX kiTX_bind_le kiTX_bind_ret kiTX_caseOpt kiTX_findM_le kiTX_foldM_le
  kiTX_ite kiTX_mapM_le kiTX_query_ddh_32 kiTX_query_pow8_32 kiTX_query_x25519_32 kiTX_ret
  kiTX_runAt2 loopX_le_mul mem_kiTSupp_bind mem_kiTSupp_query_ptag_declLe mem_kiTSupp_ret)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite (kiNRAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (kiGdhEC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (canonKiTGdhR_compXB_finish)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
  (keyIndGame_roQuery_len_le_wireMax pqEMF_opX_pbytesDrop pqEMF_opX_pbytesEq_le
   pqEMF_opX_pbytesLit_le pqEMF_opX_pbytesTakeK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthR)

section
set_option allowUnsafeReducibility true
attribute [implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
end

private abbrev LPT := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT
private abbrev pqOps := _root_.SignalPqxdh.LegacyCosted.pqxdhOps
private abbrev primI := _root_.SignalPqxdh.LegacyCosted.pqPrimIface
private abbrev sigI := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
private abbrev gdhI := _root_.SignalPqxdh.LegacyCosted.pqGapDhIface

/-! ## 1. Exact L5 `gdhXF` Formula & Elementwise `GdhFinStateShort` Invariant -/

/-- Exact L5 `canonKeyIndNatFuels.gdhXF` budget expression (`PqCanonFuels.lean:1782`):
`1000000000 + 500000000 * (mOn * (mOn + 1)) + 50000000 * mOff` with
`mOn := keyIndKindCounts b 0 = min b.q_on b.q_total` and
`mOff := keyIndKindCounts b 1 = min b.q_ro b.q_total`. -/
@[expose] def kiGdhXF (b : QueryBudget) : ℕ :=
  let mOn := keyIndKindCounts b 0
  let mOff := keyIndKindCounts b 1
  1000000000 + 500000000 * (mOn * (mOn + 1)) + 50000000 * mOff

/-- Challenge-parameter byte-width invariant (`|paU|, |paV|, |paUp| ≤ 32`). -/
@[expose] def GdhParamsShort
    (pa : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy).denote) : Prop :=
  pa.1.length ≤ 32 ∧ pa.2.1.length ≤ 32 ∧ pa.2.2.1.length ≤ 32

/-- Base `KeyIndState` elementwise byte-width invariant for `gdh` finish & step preservation:
- `prinShort`: every honest principal's `peIkAPk` has length `≤ 32`;
- `spksShort`: every honest SPK bundle's `sbSpkSk` and `sbSpkPk` have length `≤ 32`;
- `sessShort`: every initiator session's hoisted `sePeerSpk` and `hdIkAPk (seHdr se)` have length `≤ 32`;
- `respsShort`: every responder session's `hdIkAPk (reHdr re)` has length `≤ 32`. -/
structure GdhBaseShort
    (bSt : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy).denote) : Prop where
  prinShort : ∀ e ∈ bSt.2.1, e.2.2.1.length ≤ 32
  spksShort : ∀ e ∈ bSt.2.2.1, e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32
  sessShort : ∀ se ∈ bSt.2.2.2.2.1,
    se.2.2.2.1.length ≤ 32 ∧ se.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.length ≤ 32
  respsShort : ∀ re ∈ bSt.2.2.2.2.2.1, re.2.2.2.2.2.1.1.length ≤ 32

/-- Simulator state (`FgKeyIndSimState`) elementwise width invariant:
`GdhBaseShort sm.1`, `∀ sec ∈ smLog, |sec| ≤ 116508`, and `∀ p ∈ smPows, |p.1|, |p.2| ≤ 32`. -/
structure GdhSimShort
    (sm : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy).denote) : Prop where
  baseShort : GdhBaseShort sm.1
  logShort : ∀ sec ∈ sm.2.2.2.1, sec.length ≤ 116508
  powsShort : ∀ p ∈ sm.2.2.2.2, p.1.length ≤ 32 ∧ p.2.length ≤ 32

/-- Full `canonKiTGdhR` state invariant (`gdh1KeyActiveKindStateTy.denote`) closing dynamic `.finish`
`exactX` (`≤ kiGdhXF b`) and preserved unconditionally from `GdhInHonest` across all 14 `handle`
arms under `encQ ≤ ramWireMax`. -/
@[expose] def GdhFinStateShort (s : gdh1KeyActiveKindStateTy.denote) : Prop :=
  GdhParamsShort s.1.1.1.1 ∧ GdhSimShort s.1.1.1.2

/-! ## 2. Bottom-Up Dynamic `kiTX` Bounds for `gdh1KeyKindFinishCH` -/

section FinishExactX

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd
  (Ext ddhQ dropB eCaseOpt eFind eMap eqB findMV findMapStepC gPrim hdIkAPk
   keyIndRespEntryTy keyIndSessionEntryTy letV bindV caseOptV litB logFindC lookupFromPowsE
   mapMV foldMV nat2Eq natEq paMode paU paV paramsTy qPow8 qX25519 reHdr reSid
   respBundleKeyE respDh1CandC sbSpkPk sbSpkSk seHdr sePeerSpk simTy slice32 smBase smLog
   smPows spkBundleEntryTy spkPowsC stResps stSess stSpks takeKB v)

/-! ### Shallow `liftGdhAtomic gdhLift1Key` `kiTX` & `kiTSupp` step combinators -/

private theorem kiTX_gdh_ret {w : ℕ} (hw : 0 < w) {Γ : List LPT} {τ : LPT}
    (e : Expr pqOps Γ τ) (ρ : Env (embedCtx Γ)) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (.ret e)) ρ = exprExtra (pqEMF w) (mapExpr e) ρ :=
  rfl

private theorem kiTX_gdh_letV {w : ℕ} (hw : 0 < w) {Γ : List LPT} {τ₁ τ₂ : LPT}
    (e : Expr pqOps Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqOps gdhI (τ₁ :: Γ) τ₂)
    (ρ : Env (embedCtx Γ)) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (letV e k)) ρ =
      exprExtra (pqEMF w) (mapExpr e) ρ +
        kiTX w hw (liftGdhAtomic gdhLift1Key (k .zero)) (.cons ((mapExpr e).eval ρ) ρ) :=
  kiTX_bind_ret hw (mapExpr e) (liftGdhAtomic gdhLift1Key (k .zero)) ρ

private theorem kiTX_gdh_bindV_le {w : ℕ} (hw : 0 < w) {Γ : List LPT} {τ₁ τ₂ : LPT}
    (c : Comp pqOps gdhI Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqOps gdhI (τ₁ :: Γ) τ₂)
    (ρ : Env (embedCtx Γ)) {B₁ B₂ : ℕ}
    (hc : kiTX w hw (liftGdhAtomic gdhLift1Key c) ρ ≤ B₁)
    (hk : ∀ x ∈ kiTSupp w hw (liftGdhAtomic gdhLift1Key c) ρ,
      kiTX w hw (liftGdhAtomic gdhLift1Key (k .zero)) (.cons x ρ) ≤ B₂) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (bindV c k)) ρ ≤ B₁ + B₂ :=
  kiTX_bind_le hw (liftGdhAtomic gdhLift1Key c) (liftGdhAtomic gdhLift1Key (k .zero)) ρ hc hk

private theorem kiTX_gdh_ite {w : ℕ} (hw : 0 < w) {Γ : List LPT} {τ : LPT}
    (b : Expr pqOps Γ .bool) (c d : Comp pqOps gdhI Γ τ) (ρ : Env (embedCtx Γ)) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (.ite b c d)) ρ =
      exprExtra (pqEMF w) (mapExpr b) ρ +
        (if (mapExpr b).eval ρ then kiTX w hw (liftGdhAtomic gdhLift1Key c) ρ
         else kiTX w hw (liftGdhAtomic gdhLift1Key d) ρ) :=
  rfl

private theorem kiTX_gdh_caseOptV {w : ℕ} (hw : 0 < w) {Γ : List LPT} {α τ : LPT}
    (o : Expr pqOps Γ (.opt α)) (kn : Comp pqOps gdhI Γ τ)
    (ks : Var (α :: Γ) α → Comp pqOps gdhI (α :: Γ) τ) (ρ : Env (embedCtx Γ)) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (caseOptV o kn ks)) ρ =
      exprExtra (pqEMF w) (mapExpr o) ρ +
        Option.elim ((mapExpr o).eval ρ)
          (kiTX w hw (liftGdhAtomic gdhLift1Key kn) ρ)
          (fun x => kiTX w hw (liftGdhAtomic gdhLift1Key (ks .zero)) (.cons x ρ)) :=
  rfl

private theorem kiTX_gdh_findMV_le {w : ℕ} (hw : 0 < w) {Γ : List LPT} {α : LPT}
    (K : ℕ) (xs : Expr pqOps Γ (.list α))
    (p : Var (α :: Γ) α → Comp pqOps gdhI (α :: Γ) .bool)
    (ρ : Env (embedCtx Γ)) {B : ℕ}
    (hp : ∀ x ∈ ((mapExpr xs).eval ρ).take K,
      kiTX w hw (liftGdhAtomic gdhLift1Key (p .zero)) (.cons x ρ) ≤ B) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (findMV K xs p)) ρ ≤
      exprExtra (pqEMF w) (mapExpr xs) ρ + K * B :=
  kiTX_findM_le hw K (mapExpr xs) (liftGdhAtomic gdhLift1Key (p .zero)) ρ hp

private theorem kiTX_gdh_mapMV_le {w : ℕ} (hw : 0 < w) {Γ : List LPT} {α β : LPT}
    (K : ℕ) (xs : Expr pqOps Γ (.list α))
    (f : Var (α :: Γ) α → Comp pqOps gdhI (α :: Γ) β)
    (ρ : Env (embedCtx Γ)) {B : ℕ}
    (hf : ∀ x ∈ ((mapExpr xs).eval ρ).take K,
      kiTX w hw (liftGdhAtomic gdhLift1Key (f .zero)) (.cons x ρ) ≤ B) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (mapMV K xs f)) ρ ≤
      exprExtra (pqEMF w) (mapExpr xs) ρ + K * B :=
  kiTX_mapM_le hw K (mapExpr xs) (liftGdhAtomic gdhLift1Key (f .zero)) ρ hf

private theorem kiTX_gdh_foldMV_le {w : ℕ} (hw : 0 < w) {Γ : List LPT} {α β : LPT}
    (K : ℕ) (xs : Expr pqOps Γ (.list α)) (init : Expr pqOps Γ β)
    (f : Var (α :: β :: Γ) α → Var (α :: β :: Γ) β → Comp pqOps gdhI (α :: β :: Γ) β)
    (ρ : Env (embedCtx Γ)) {B : ℕ}
    (hf : ∀ x ∈ ((mapExpr xs).eval ρ).take K, ∀ acc : (embedTy β).denote,
      kiTX w hw (liftGdhAtomic gdhLift1Key (f .zero (.succ .zero)))
        (.cons x (.cons acc ρ)) ≤ B) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (foldMV K xs init f)) ρ ≤
      exprExtra (pqEMF w) (mapExpr xs) ρ + exprExtra (pqEMF w) (mapExpr init) ρ + K * B :=
  kiTX_foldM_le hw K (mapExpr xs) (mapExpr init)
    (liftGdhAtomic gdhLift1Key (f .zero (.succ .zero))) ρ hf

private theorem kiTX_gdh_ddhQ_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List LPT}
    (uE vE zE : Expr pqOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Γ))
    (hu : ((mapExpr uE).eval ρ).length ≤ 32)
    (hv : ((mapExpr vE).eval ρ).length ≤ 32)
    (hz : ((mapExpr zE).eval ρ).length ≤ 32) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (ddhQ uE vE zE)) ρ ≤
      exprExtra (pqEMF w) (mapExpr uE) ρ + exprExtra (pqEMF w) (mapExpr vE) ρ +
        exprExtra (pqEMF w) (mapExpr zE) ρ + 232000 := by
  have h := kiTX_query_ddh_32 hw hw192 (.pair (mapExpr uE) (.pair (mapExpr vE) (mapExpr zE))) ρ
    hu hv hz
  exact h.trans (by
    change (exprExtra (pqEMF w) (mapExpr uE) ρ +
      (exprExtra (pqEMF w) (mapExpr vE) ρ + exprExtra (pqEMF w) (mapExpr zE) ρ)) + 232000 ≤ _
    omega)

private theorem kiTX_gdh_qPow8_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List LPT}
    (e : Expr pqOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Γ))
    (he : ((mapExpr e).eval ρ).length ≤ 32) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (gPrim (qPow8 e))) ρ ≤
      exprExtra (pqEMF w) (mapExpr e) ρ + 20300000 :=
  kiTX_query_pow8_32 hw hw192 (mapExpr e) ρ he

private theorem kiTX_gdh_qX25519_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List LPT}
    (skE pkE : Expr pqOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Γ))
    (hsk : ((mapExpr skE).eval ρ).length ≤ 32)
    (hpk : ((mapExpr pkE).eval ρ).length ≤ 32) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (gPrim (qX25519 (.pair skE pkE)))) ρ ≤
      exprExtra (pqEMF w) (mapExpr skE) ρ + exprExtra (pqEMF w) (mapExpr pkE) ρ + 20400000 := by
  have h := kiTX_query_x25519_32 hw hw192 (.pair (mapExpr skE) (mapExpr pkE)) ρ hsk hpk
  exact h.trans (by
    change (exprExtra (pqEMF w) (mapExpr skE) ρ + exprExtra (pqEMF w) (mapExpr pkE) ρ) +
      20400000 ≤ _
    omega)

private theorem findB_eval_mem {Sg : Sig} {O : Ops Sg} {Γ : List (Ty Sg)} {α : Ty Sg}
    (K : ℕ) (l : Expr O Γ (.list α)) (q : Expr O (α :: Γ) .bool) (ρ : Env Γ) {x : α.denote}
    (h : (Expr.findB K l q).eval ρ = some x) : x ∈ l.eval ρ := by
  change ((l.eval ρ).take K).find? (fun y => q.eval (.cons y ρ)) = some x at h
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some h)

private theorem gsupp_mapML_forall {Sg : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
    {A : AnsPred I} {α β : Type} (P : α → Prop) (Q : β → Prop)
    (f : α → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ x, P x → ∀ y ∈ gsupp I A (f x), Q y) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) →
      ∀ ys ∈ gsupp I A (_root_.ReductionDsl.mapML f xs), ∀ y ∈ ys, Q y
  | [], _, ys, hys, y, hy => by
      simp only [_root_.ReductionDsl.mapML] at hys
      rw [mem_gsupp_pure hys] at hy
      cases hy
  | x :: xs, hxs, ys, hys, y, hy => by
      simp only [_root_.ReductionDsl.mapML] at hys
      obtain ⟨hd, hhd, h1⟩ := mem_gsupp_bind hys
      obtain ⟨tl, htl, h2⟩ := mem_gsupp_bind h1
      rw [mem_gsupp_pure h2] at hy
      rcases List.mem_cons.mp hy with hyeq | hy'
      · subst hyeq
        exact hf x (hxs x List.mem_cons_self) y hhd
      · exact gsupp_mapML_forall P Q f hf xs (fun z hz => hxs z (List.mem_cons_of_mem x hz))
          tl htl y hy'

private theorem mem_kiTSupp_mapM_forall {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {α β : Ty pqAtomicSig}
    (K : ℕ) (l : Expr pqAtomicOps Γ (.list α))
    (f : Comp pqAtomicOps pqSigAndDdhIface (α :: Γ) β) (ρ : Env Γ)
    (P : α.denote → Prop) (Q : β.denote → Prop)
    (hl : ∀ x ∈ (l.eval ρ).take K, P x)
    (hf : ∀ x, P x → ∀ y ∈ kiTSupp w hw f (.cons x ρ), Q y)
    {ys : List β.denote}
    (hys : ys ∈ kiTSupp w hw (.mapM K l f) ρ) :
    ∀ y ∈ ys, Q y :=
  gsupp_mapML_forall P Q (fun x => wireEval (kiTComp w hw f) (.cons x ρ)) hf
    ((l.eval ρ).take K) hl ys hys

private theorem exprExtra_litB32_empty_le {w : ℕ} (hw64 : 64 ≤ w)
    {Γ : List LPT} (ρ : Env (embedCtx Γ)) :
    exprExtra (pqEMF w) (mapExpr (litB 32 [] (Γ := Γ))) ρ ≤ 50000 := by
  have h0 : exprExtra (pqEMF w) (mapExpr (litB 32 [] (Γ := Γ))) ρ =
      (pqEMF w).opX (.pbytesLit 32 []) () := by
    change 0 + (pqEMF w).opX (.pbytesLit 32 []) () = _
    exact Nat.zero_add _
  rw [h0]
  have h := pqEMF_opX_pbytesLit_le hw64 32 [] (by decide)
  exact h.trans (by decide : 1377 * (32 + 0) + 1377 * (1 + ((0 + 31) / 32 + 1)) ≤ 50000)

private theorem exprExtra_litB32_rep32_le {w : ℕ} (hw64 : 64 ≤ w)
    {Γ : List LPT} (ρ : Env (embedCtx Γ)) :
    exprExtra (pqEMF w) (mapExpr (litB 32 (List.replicate 32 0) (Γ := Γ))) ρ ≤ 100000 := by
  have h0 : exprExtra (pqEMF w) (mapExpr (litB 32 (List.replicate 32 0) (Γ := Γ))) ρ =
      (pqEMF w).opX (.pbytesLit 32 (List.replicate 32 0)) () := by
    change 0 + (pqEMF w).opX (.pbytesLit 32 (List.replicate 32 0)) () = _
    exact Nat.zero_add _
  rw [h0]
  have h := pqEMF_opX_pbytesLit_le hw64 32 (List.replicate 32 0) (by decide)
  have hl : (List.replicate 32 (0 : UInt8)).length = 32 := List.length_replicate
  rw [hl] at h
  exact h.trans (by decide : 1377 * (32 + 32) + 1377 * (1 + ((32 + 31) / 32 + 1)) ≤ 100000)

private theorem exprExtra_slice32_le (w off : ℕ) {Γ : List LPT} (sec : Bytes)
    (ρ : Env (embedCtx Γ)) :
    exprExtra (pqEMF w)
        (mapExpr (slice32 off (.var .zero : Expr pqOps (_root_.SignalPqxdh.LegacyCosted.B 192 :: Γ) _)))
        (.cons sec ρ) ≤
      76 * sec.length + 132 := by
  change ((0 + 0) + (pqEMF w).opX (.pbytesDrop 192) (off, sec)) +
    (pqEMF w).opX (.pbytesTakeK 192 32) (List.drop off sec) ≤ _
  rw [pqEMF_opX_pbytesDrop, pqEMF_opX_pbytesTakeK]
  have hd : (List.drop off sec).length ≤ sec.length := by simp
  omega

private theorem eval_slice32_len_le (off : ℕ) {Γ : List LPT} (sec : Bytes)
    (ρ : Env (embedCtx Γ)) :
    ((mapExpr (slice32 off (.var .zero : Expr pqOps (_root_.SignalPqxdh.LegacyCosted.B 192 :: Γ) _))).eval
        (.cons sec ρ)).length ≤ 32 := by
  change (List.take 32 (List.drop off sec)).length ≤ 32
  exact List.length_take_le 32 (List.drop off sec)

private theorem exprExtra_smLog_zero (w : ℕ) {Γ₂ Δ : List LPT} [Ext Γ₂ Δ]
    (sm : Var Γ₂ simTy) (ρ : Env (embedCtx Δ)) :
    exprExtra (pqEMF w) (mapExpr (smLog (v sm))) ρ = 0 :=
  exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ

private theorem exprExtra_cands_le (w K off : ℕ) {Γ₂ Δ : List LPT} [Ext Γ₂ Δ]
    (sm : Var Γ₂ simTy) (ρ : Env (embedCtx Δ))
    (hlog : ∀ sec ∈ ((mapExpr (v sm)).eval ρ).2.2.2.1, sec.length ≤ 116508) :
    exprExtra (pqEMF w) (mapExpr (eMap K (smLog (v sm)) fun sec => slice32 off (v sec))) ρ ≤
      K * 8854740 := by
  change exprExtra (pqEMF w) (mapExpr (smLog (v sm))) ρ +
    loopX K ((mapExpr (smLog (v sm))).eval ρ)
      (fun sec => exprExtra (pqEMF w) (mapExpr (slice32 off (.var .zero))) (.cons sec ρ)) ≤ _
  rw [exprExtra_smLog_zero, Nat.zero_add]
  refine loopX_le_mul K 8854740 _ _ fun sec hsec => ?_
  have hmem : sec ∈ ((mapExpr (v sm)).eval ρ).2.2.2.1 := List.mem_of_mem_take hsec
  have hlen := hlog sec hmem
  exact (exprExtra_slice32_le w off sec ρ).trans (by omega)

private theorem cands_mem_len_le_32 (K off : ℕ) {Γ₂ Δ : List LPT} [Ext Γ₂ Δ]
    (sm : Var Γ₂ simTy) (ρ : Env (embedCtx Δ)) {z : Bytes}
    (hz : z ∈ ((mapExpr (eMap K (smLog (v sm)) fun sec => slice32 off (v sec))).eval ρ).take K) :
    z.length ≤ 32 := by
  have hz' : z ∈ (((mapExpr (smLog (v sm))).eval ρ).take K).map
      (fun sec => (mapExpr (slice32 off (.var .zero))).eval (.cons sec ρ)) :=
    List.mem_of_mem_take hz
  obtain ⟨sec, -, rfl⟩ := List.mem_map.mp hz'
  exact eval_slice32_len_le off sec ρ

private theorem kiTX_logScan_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (K off : ℕ)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (ρ : Env (embedCtx Δ))
    (hpa : GdhParamsShort ((mapExpr (v pa)).eval ρ))
    (hlog : ∀ sec ∈ ((mapExpr (v sm)).eval ρ).2.2.2.1, sec.length ≤ 116508) :
    kiTX w hw (liftGdhAtomic gdhLift1Key
        (findMV K (eMap K (smLog (v sm)) fun sec => slice32 off (v sec)) fun z =>
          ddhQ (paU (v pa)) (paV (v pa)) (v z))) ρ ≤
      9086740 * K := by
  refine (kiTX_gdh_findMV_le hw K (eMap K (smLog (v sm)) fun sec => slice32 off (v sec))
    (fun z => ddhQ (paU (v pa)) (paV (v pa)) (v z)) ρ (B := 232000) ?_).trans ?_
  · intro z hz
    have hz32 := cands_mem_len_le_32 K off sm ρ hz
    have hddh := kiTX_gdh_ddhQ_32 hw hw192
      (paU (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) pa))
      (paV (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) pa))
      (.var .zero) (.cons z ρ) hpa.1 hpa.2.1 hz32
    have hnoU : exprExtra (pqEMF w)
        (mapExpr (paU (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) pa))) (.cons z ρ) = 0 :=
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
    have hnoV : exprExtra (pqEMF w)
        (mapExpr (paV (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) pa))) (.cons z ρ) = 0 :=
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
    have hnoZ : exprExtra (pqEMF w)
        (mapExpr (.var .zero : Expr pqOps (_root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) _))
        (.cons z ρ) = 0 := rfl
    rw [hnoU, hnoV, hnoZ] at hddh
    exact hddh
  · have hc := exprExtra_cands_le w K off sm ρ hlog
    omega

private theorem kiTX_logFindC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (K off : ℕ)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (ρ : Env (embedCtx Δ))
    (hpa : GdhParamsShort ((mapExpr (v pa)).eval ρ))
    (hlog : ∀ sec ∈ ((mapExpr (v sm)).eval ρ).2.2.2.1, sec.length ≤ 116508) :
    kiTX w (by omega) (liftGdhAtomic gdhLift1Key (logFindC K off pa sm)) ρ ≤
      100000 + 9086740 * K := by
  unfold logFindC
  refine (kiTX_gdh_bindV_le (by omega) _ _ ρ (B₁ := 9086740 * K) (B₂ := 100000)
    (kiTX_logScan_le (by omega) hw192 K off pa sm ρ hpa hlog) ?_).trans (by omega)
  intro found _
  rw [kiTX_gdh_ret]
  cases found with
  | none =>
      let ρn : Env (embedCtx (.opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)) :=
        .cons (none : Option Bytes) ρ
      change 0 + exprExtra (pqEMF w)
        (mapExpr (litB 32 (List.replicate 32 0)
          (Γ := .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ))) ρn ≤ 100000
      rw [Nat.zero_add]
      exact exprExtra_litB32_rep32_le hw64 ρn
  | some z =>
      let ρs : Env (embedCtx (.opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)) :=
        .cons (some z : Option Bytes) ρ
      have hz0 : exprExtra (pqEMF w)
          (mapExpr (eCaseOpt (v (.zero : Var (.opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ) _))
            (litB 32 (List.replicate 32 0)) fun z => v z)) ρs = 0 := rfl
      rw [hz0]; exact Nat.zero_le _

private theorem kiTX_spkPowsC_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (S : Setup) (K : ℕ)
    {Γ₂ Δ : List LPT} [Ext Γ₂ Δ]
    (sm : Var Γ₂ simTy) (ρ : Env (embedCtx Δ))
    (hspks : ∀ e ∈ ((mapExpr (v sm)).eval ρ).1.2.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (spkPowsC S K (stSpks (smBase (v sm))))) ρ ≤
      20300000 * K := by
  unfold spkPowsC
  refine (kiTX_gdh_mapMV_le hw (min K S.N_dh) (stSpks (smBase (v sm))) _ ρ (B := 20300000)
    ?_).trans ?_
  · intro sb hsb
    have hmem : sb ∈ ((mapExpr (v sm)).eval ρ).1.2.2.1 := List.mem_of_mem_take hsb
    have hpk := (hspks sb hmem).2
    let ρsb : Env (embedCtx (.prod (.prod .nat .nat) spkBundleEntryTy :: Δ)) := .cons sb ρ
    refine (kiTX_gdh_bindV_le hw (Γ := .prod (.prod .nat .nat) spkBundleEntryTy :: Δ)
      _ _ ρsb (B₁ := 20300000) (B₂ := 0) ?_ ?_).trans (by omega)
    · have hp := kiTX_gdh_qPow8_32 hw hw192 (sbSpkPk (.snd (.var .zero))) ρsb hpk
      have hno : exprExtra (pqEMF w) (mapExpr (sbSpkPk (.snd (.var .zero)))) ρsb = 0 :=
        exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
      rw [hno, Nat.zero_add] at hp
      exact hp
    · intro w0 _
      rw [kiTX_gdh_ret]
      let ρw : Env (embedCtx (_root_.SignalPqxdh.LegacyCosted.B 32 ::
          .prod (.prod .nat .nat) spkBundleEntryTy :: Δ)) := .cons w0 ρsb
      exact le_of_eq (exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρw)
  · have hno : exprExtra (pqEMF w) (mapExpr (stSpks (smBase (v sm)))) ρ = 0 :=
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ
    rw [hno, Nat.zero_add]
    have hm : min K S.N_dh * 20300000 ≤ K * 20300000 :=
      Nat.mul_le_mul_right 20300000 (Nat.min_le_left K S.N_dh)
    omega

private theorem mem_kiTSupp_spkPowsC_short {w : ℕ} (hw : 0 < w) (S : Setup) (K : ℕ)
    {Γ₂ Δ : List LPT} [Ext Γ₂ Δ]
    (sm : Var Γ₂ simTy) (ρ : Env (embedCtx Δ))
    (hspks : ∀ e ∈ ((mapExpr (v sm)).eval ρ).1.2.2.1,
      e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
    {spkPows : List (Bytes × Bytes)}
    (hsupp : spkPows ∈ kiTSupp w hw
      (liftGdhAtomic gdhLift1Key (spkPowsC S K (stSpks (smBase (v sm))))) ρ) :
    ∀ p ∈ spkPows, p.1.length ≤ 32 ∧ p.2.length ≤ 32 := by
  refine mem_kiTSupp_mapM_forall hw (min K S.N_dh)
    (mapExpr (stSpks (smBase (v sm))))
    (liftGdhAtomic gdhLift1Key
      (bindV (gPrim (qPow8 (sbSpkPk (.snd (.var .zero))))) fun w0 =>
        .ret (.pair (sbSpkSk (.snd (.var (.succ .zero)))) (v w0))))
    ρ
    (fun sb => sb.2.1.length ≤ 32 ∧ sb.2.2.1.length ≤ 32)
    (fun p => p.1.length ≤ 32 ∧ p.2.length ≤ 32)
    (fun sb hsb => hspks sb (List.mem_of_mem_take hsb))
    (fun sb hsb y hy => ?_) hsupp
  obtain ⟨w0, hw0, hy'⟩ := mem_kiTSupp_bind hw _ _ (.cons sb ρ) hy
  have hw0_len : w0.length ≤ 32 :=
    mem_kiTSupp_query_ptag_declLe hw .pow8 (mapExpr (sbSpkPk (.snd (.var .zero)))) (.cons sb ρ) hw0
  have hret := mem_kiTSupp_ret hw _ _ hy'
  subst hret
  exact ⟨hsb.1, hw0_len⟩

private theorem exprExtra_eqB_pair_le {w : ℕ} (hw64 : 64 ≤ w)
    {Γ : List LPT}
    (a b : Expr pqOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Γ))
    (ha0 : exprExtra (pqEMF w) (mapExpr a) ρ = 0)
    (hb0 : exprExtra (pqEMF w) (mapExpr b) ρ = 0)
    (hb : ((mapExpr b).eval ρ).length ≤ 32) :
    exprExtra (pqEMF w) (mapExpr (eqB a b)) ρ ≤ 139 := by
  change (exprExtra (pqEMF w) (mapExpr a) ρ + exprExtra (pqEMF w) (mapExpr b) ρ) +
    (pqEMF w).opX (.pbytesEq 32 32) ((mapExpr a).eval ρ, (mapExpr b).eval ρ) ≤ 139
  rw [ha0, hb0, Nat.zero_add]
  have heq := pqEMF_opX_pbytesEq_le w 32 32 ((mapExpr a).eval ρ) ((mapExpr b).eval ρ)
  have hmin : min ((mapExpr a).eval ρ).length ((mapExpr b).eval ρ).length ≤ 32 :=
    (Nat.min_le_right _ _).trans hb
  have hdiv : min ((mapExpr a).eval ρ).length ((mapExpr b).eval ρ).length / w = 0 :=
    Nat.div_eq_of_lt (by omega)
  rw [hdiv] at heq
  exact heq

private theorem exprExtra_find_eqB_snd_le {w : ℕ} (hw64 : 64 ≤ w) (M : ℕ)
    {Γ₁ Δ : List LPT} [Ext Γ₁ Δ]
    (pows : Var Γ₁ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (wSpk : Var Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Δ))
    (hwSpk : ((mapExpr (v wSpk)).eval ρ).length ≤ 32) :
    exprExtra (pqEMF w)
      (mapExpr (eFind M (v pows) fun p => eqB (.snd (v p)) (v wSpk))) ρ ≤
      139 * M := by
  change exprExtra (pqEMF w) (mapExpr (v pows)) ρ +
    loopX M ((mapExpr (v pows)).eval ρ)
      (fun p => exprExtra (pqEMF w)
        (mapExpr (eqB (.snd (.var .zero))
          (v (Δ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32)
              (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ) wSpk)))
        (.cons p ρ)) ≤ 139 * M
  have hp0 : exprExtra (pqEMF w) (mapExpr (v pows)) ρ = 0 :=
    exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ
  rw [hp0, Nat.zero_add]
  refine (loopX_le_mul M 139 _ _ fun p _ => ?_).trans (by omega)
  exact exprExtra_eqB_pair_le hw64 (.snd (.var .zero))
    (v (Δ := .prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ) wSpk)
    (.cons p ρ) rfl
    (exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _)
    hwSpk

private theorem eval_eCaseOpt {Γ : List LPT} {τ₁ τ₂ : LPT}
    (o : Expr pqOps Γ (.opt τ₁)) (kn : Expr pqOps Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Expr pqOps (τ₁ :: Γ) τ₂) (ρ : Env (embedCtx Γ)) :
    (mapExpr (eCaseOpt o kn ks)).eval ρ =
      match (mapExpr o).eval ρ with
      | none => (mapExpr kn).eval ρ
      | some a => (mapExpr (ks .zero)).eval (.cons a ρ) := by
  dsimp only [eCaseOpt, mapExpr, Expr.eval]
  cases (mapExpr o).eval ρ <;> rfl

private theorem exprExtra_lookupFromPowsE_le {w : ℕ} (hw64 : 64 ≤ w) (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spkPows : Var Γ₁ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (advPows : Var Γ₂ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (wSpk : Var Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Δ))
    (hwSpk : ((mapExpr (v wSpk)).eval ρ).length ≤ 32) :
    exprExtra (pqEMF w) (mapExpr (lookupFromPowsE S K spkPows advPows wSpk)) ρ ≤
      278 * K + 50000 := by
  have hf1 := exprExtra_find_eqB_snd_le hw64 (min K S.N_dh) spkPows wSpk ρ hwSpk
  have hf1' : exprExtra (pqEMF w)
      (mapExpr (eFind (min K S.N_dh) (v spkPows) fun p => eqB (.snd (v p)) (v wSpk))) ρ ≤
      139 * K :=
    hf1.trans (Nat.mul_le_mul_left 139 (Nat.min_le_left K S.N_dh))
  unfold lookupFromPowsE
  change exprExtra (pqEMF w)
      (mapExpr (eFind (min K S.N_dh) (v spkPows) fun p => eqB (.snd (v p)) (v wSpk))) ρ +
    Option.elim
      ((mapExpr (eFind (min K S.N_dh) (v spkPows) fun p => eqB (.snd (v p)) (v wSpk))).eval ρ)
      (exprExtra (pqEMF w)
        (mapExpr (eCaseOpt (eFind K (v advPows) fun p => eqB (.snd (v p)) (v wSpk))
          (litB 32 []) fun p => .fst (v p))) ρ)
      (fun p => exprExtra (pqEMF w) (mapExpr (.fst (.var .zero))) (.cons p ρ)) ≤ _
  cases (mapExpr (eFind (min K S.N_dh) (v spkPows) fun p => eqB (.snd (v p)) (v wSpk))).eval ρ with
  | some p =>
      dsimp only [Option.elim]
      have hz : exprExtra (pqEMF w) (mapExpr (.fst (.var .zero))) (.cons p ρ) = 0 := rfl
      rw [hz]; omega
  | none =>
      dsimp only [Option.elim]
      have hf2 := exprExtra_find_eqB_snd_le hw64 K advPows wSpk ρ hwSpk
      change _ +
        (exprExtra (pqEMF w)
          (mapExpr (eFind K (v advPows) fun p => eqB (.snd (v p)) (v wSpk))) ρ +
         Option.elim
          ((mapExpr (eFind K (v advPows) fun p => eqB (.snd (v p)) (v wSpk))).eval ρ)
          (exprExtra (pqEMF w) (mapExpr (litB 32 [])) ρ)
          (fun p => exprExtra (pqEMF w) (mapExpr (.fst (.var .zero))) (.cons p ρ))) ≤ _
      cases (mapExpr (eFind K (v advPows) fun p => eqB (.snd (v p)) (v wSpk))).eval ρ with
      | some p =>
          dsimp only [Option.elim]
          have hz : exprExtra (pqEMF w) (mapExpr (.fst (.var .zero))) (.cons p ρ) = 0 := rfl
          rw [hz]; omega
      | none =>
          dsimp only [Option.elim]
          have hlit := exprExtra_litB32_empty_le hw64 ρ
          omega

private theorem eval_lookupFromPowsE_len_le (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spkPows : Var Γ₁ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (advPows : Var Γ₂ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (wSpk : Var Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Δ))
    (hspk : ∀ p ∈ (mapExpr (v spkPows)).eval ρ, p.1.length ≤ 32 ∧ p.2.length ≤ 32)
    (hadv : ∀ p ∈ (mapExpr (v advPows)).eval ρ, p.1.length ≤ 32 ∧ p.2.length ≤ 32) :
    ((mapExpr (lookupFromPowsE S K spkPows advPows wSpk)).eval ρ).length ≤ 32 := by
  unfold lookupFromPowsE
  rw [eval_eCaseOpt]
  cases h1 : (mapExpr (eFind (min K S.N_dh) (v spkPows) fun p => eqB (.snd (v p)) (v wSpk))).eval ρ with
  | some p =>
      exact (hspk p (findB_eval_mem _ _ _ ρ h1)).1
  | none =>
      rw [eval_eCaseOpt]
      cases h2 : (mapExpr (eFind K (v advPows) fun p => eqB (.snd (v p)) (v wSpk))).eval ρ with
      | some p => exact (hadv p (findB_eval_mem _ _ _ ρ h2)).1
      | none => exact Nat.zero_le 32

private theorem kiTX_initDh1CandHC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spkPows : Var Γ₁ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (advPows : Var Γ₂ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (s : Var Δ keyIndSessionEntryTy) (ρ : Env (embedCtx Δ))
    (hspk : ∀ p ∈ (mapExpr (v spkPows)).eval ρ, p.1.length ≤ 32 ∧ p.2.length ≤ 32)
    (hadv : ∀ p ∈ (mapExpr (v advPows)).eval ρ, p.1.length ≤ 32 ∧ p.2.length ≤ 32)
    (hseSpk : ((mapExpr (v s)).eval ρ).2.2.2.1.length ≤ 32)
    (hseIk : ((mapExpr (v s)).eval ρ).2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.length ≤ 32) :
    kiTX w (by omega)
      (liftGdhAtomic gdhLift1Key
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandHC S K spkPows advPows s)) ρ ≤
      278 * K + 20450000 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandHC
  rw [kiTX_gdh_letV]
  have hno0 : exprExtra (pqEMF w) (mapExpr (sePeerSpk (v s))) ρ = 0 :=
    exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ
  rw [hno0, Nat.zero_add]
  set wSpkVal := (mapExpr (sePeerSpk (v s))).eval ρ
  have hwSpk : wSpkVal.length ≤ 32 := hseSpk
  have hlX := exprExtra_lookupFromPowsE_le hw64 S K spkPows advPows
    (.zero : Var (_root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) _) (.cons wSpkVal ρ) hwSpk
  have hlL := eval_lookupFromPowsE_len_le S K spkPows advPows
    (.zero : Var (_root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) _) (.cons wSpkVal ρ) hspk hadv
  have hnoIk : exprExtra (pqEMF w)
      (mapExpr (hdIkAPk (seHdr (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) s))))
      (.cons wSpkVal ρ) = 0 :=
    exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
  have hq := kiTX_gdh_qX25519_32 (w := w) (by omega) hw192
    (lookupFromPowsE S K spkPows advPows .zero)
    (hdIkAPk (seHdr (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) s)))
    (.cons wSpkVal ρ) hlL hseIk
  rw [hnoIk] at hq
  dsimp only at hq hlX ⊢
  omega

private theorem mem_kiTSupp_initDh1CandHC_len {w : ℕ} (hw : 0 < w) (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spkPows : Var Γ₁ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (advPows : Var Γ₂ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (s : Var Δ keyIndSessionEntryTy) (ρ : Env (embedCtx Δ)) {z : Bytes}
    (hz : z ∈ kiTSupp w hw
      (liftGdhAtomic gdhLift1Key
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandHC S K spkPows advPows s)) ρ) :
    z.length ≤ 32 := by
  obtain ⟨wSpkVal, -, hz'⟩ := mem_kiTSupp_bind hw _ _ ρ hz
  exact mem_kiTSupp_query_ptag_declLe hw .x25519 _ (.cons wSpkVal ρ) hz'

private theorem kiTX_respDh1CandC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spks : Var Γ₁ (.list (.prod (.prod .nat .nat) spkBundleEntryTy)))
    (r : Var Γ₂ keyIndRespEntryTy) (ρ : Env (embedCtx Δ))
    (hspks : ∀ e ∈ (mapExpr (v spks)).eval ρ, e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32)
    (hreIk : ((mapExpr (v r)).eval ρ).2.2.2.2.2.1.1.length ≤ 32) :
    kiTX w (by omega) (liftGdhAtomic gdhLift1Key (respDh1CandC S K spks r)) ρ ≤ 20450000 := by
  unfold respDh1CandC
  let spkSkE : Expr pqOps Δ (_root_.SignalPqxdh.LegacyCosted.B 32) :=
    eCaseOpt (eFind (min K S.N_dh) (v spks) fun sb =>
        nat2Eq (.fst (v sb))
          (respBundleKeyE (reSid (v (Δ := .prod (.prod .nat .nat) spkBundleEntryTy :: Δ) r))))
      (litB 32 [])
      fun sb => sbSpkSk (.snd (v sb))
  have hf_noOp : exprExtra (pqEMF w)
      (mapExpr (eFind (min K S.N_dh) (v spks) fun sb =>
        nat2Eq (.fst (v sb))
          (respBundleKeyE (reSid (v (Δ := .prod (.prod .nat .nat) spkBundleEntryTy :: Δ) r))))) ρ = 0 :=
    exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ
  have hsk_extra : exprExtra (pqEMF w) (mapExpr spkSkE) ρ ≤ 50000 := by
    change exprExtra (pqEMF w)
        (mapExpr (eFind (min K S.N_dh) (v spks) fun sb =>
          nat2Eq (.fst (v sb))
            (respBundleKeyE (reSid (v (Δ := .prod (.prod .nat .nat) spkBundleEntryTy :: Δ) r))))) ρ +
      Option.elim
        ((mapExpr (eFind (min K S.N_dh) (v spks) fun sb =>
          nat2Eq (.fst (v sb))
            (respBundleKeyE (reSid (v (Δ := .prod (.prod .nat .nat) spkBundleEntryTy :: Δ) r))))).eval ρ)
        (exprExtra (pqEMF w) (mapExpr (litB 32 [])) ρ)
        (fun sb => exprExtra (pqEMF w) (mapExpr (sbSpkSk (.snd (.var .zero)))) (.cons sb ρ)) ≤ 50000
    rw [hf_noOp, Nat.zero_add]
    cases (mapExpr (eFind (min K S.N_dh) (v spks) fun sb =>
        nat2Eq (.fst (v sb))
          (respBundleKeyE (reSid (v (Δ := .prod (.prod .nat .nat) spkBundleEntryTy :: Δ) r))))).eval ρ with
    | none => exact exprExtra_litB32_empty_le hw64 ρ
    | some sb =>
        dsimp only [Option.elim]
        exact (le_of_eq (exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl (.cons sb ρ))).trans
          (Nat.zero_le _)
  have hsk_len : ((mapExpr spkSkE).eval ρ).length ≤ 32 := by
    dsimp only [spkSkE]
    rw [eval_eCaseOpt]
    cases hf : (mapExpr (eFind (min K S.N_dh) (v spks) fun sb =>
        nat2Eq (.fst (v sb))
          (respBundleKeyE (reSid (v (Δ := .prod (.prod .nat .nat) spkBundleEntryTy :: Δ) r))))).eval ρ with
    | none => exact Nat.zero_le 32
    | some sb => exact (hspks sb (findB_eval_mem _ _ _ ρ hf)).1
  have hnoIk : exprExtra (pqEMF w) (mapExpr (hdIkAPk (reHdr (v r)))) ρ = 0 :=
    exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ
  have hq := kiTX_gdh_qX25519_32 (w := w) (by omega) hw192 spkSkE (hdIkAPk (reHdr (v r)))
    ρ hsk_len hreIk
  rw [hnoIk] at hq
  dsimp only [spkSkE] at hq hsk_extra ⊢
  omega

private theorem mem_kiTSupp_respDh1CandC_len {w : ℕ} (hw : 0 < w) (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spks : Var Γ₁ (.list (.prod (.prod .nat .nat) spkBundleEntryTy)))
    (r : Var Γ₂ keyIndRespEntryTy) (ρ : Env (embedCtx Δ)) {z : Bytes}
    (hz : z ∈ kiTSupp w hw (liftGdhAtomic gdhLift1Key (respDh1CandC S K spks r)) ρ) :
    z.length ≤ 32 :=
  mem_kiTSupp_query_ptag_declLe hw .x25519 _ ρ hz

private theorem kiTX_findMapStepC_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ paramsTy) (acc : Var Γ₂ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (cand : Comp pqOps gdhI Δ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ρ : Env (embedCtx Δ)) {B : ℕ}
    (hpa : GdhParamsShort ((mapExpr (v pa)).eval ρ))
    (hcand : kiTX w hw (liftGdhAtomic gdhLift1Key cand) ρ ≤ B)
    (hcand_len : ∀ z ∈ kiTSupp w hw (liftGdhAtomic gdhLift1Key cand) ρ, z.length ≤ 32) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (findMapStepC pa acc cand)) ρ ≤ B + 232000 := by
  unfold findMapStepC
  rw [kiTX_gdh_caseOptV]
  have hnoA : exprExtra (pqEMF w) (mapExpr (v acc)) ρ = 0 :=
    exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ
  rw [hnoA, Nat.zero_add]
  cases (mapExpr (v acc)).eval ρ with
  | some a =>
      dsimp only [Option.elim]
      rw [kiTX_gdh_ret]
      exact (le_of_eq (exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl (.cons a ρ))).trans
        (Nat.zero_le _)
  | none =>
      dsimp only [Option.elim]
      refine kiTX_gdh_bindV_le hw cand _ ρ hcand fun z hz => ?_
      have hz32 := hcand_len z hz
      let ρz : Env (embedCtx (_root_.SignalPqxdh.LegacyCosted.B 32 :: Δ)) := .cons z ρ
      refine (kiTX_gdh_bindV_le hw (Γ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ)
        _ _ ρz (B₁ := 232000) (B₂ := 0) ?_ ?_).trans (by omega)
      · have hddh := kiTX_gdh_ddhQ_32 hw hw192
          (paU (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) pa))
          (paV (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) pa))
          (.var .zero) ρz hpa.1 hpa.2.1 hz32
        have hnoU : exprExtra (pqEMF w)
            (mapExpr (paU (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) pa)))
            ρz = 0 :=
          exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
        have hnoV : exprExtra (pqEMF w)
            (mapExpr (paV (v (Δ := _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) pa)))
            ρz = 0 :=
          exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
        have hnoZ : exprExtra (pqEMF w)
            (mapExpr (.var .zero : Expr pqOps (_root_.SignalPqxdh.LegacyCosted.B 32 :: Δ) _))
            ρz = 0 := rfl
        rw [hnoU, hnoV, hnoZ] at hddh
        exact hddh
      · intro ok _
        rw [kiTX_gdh_ret]
        let ρok : Env (embedCtx (.bool :: _root_.SignalPqxdh.LegacyCosted.B 32 :: Δ)) :=
          .cons ok ρz
        exact le_of_eq (exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρok)

private theorem kiTX_gdh_caseOptV_zero_some {w : ℕ} (hw : 0 < w) {Γ : List LPT} {α τ : LPT}
    (kn : Comp pqOps gdhI (.opt α :: Γ) τ)
    (ks : Var (α :: .opt α :: Γ) α → Comp pqOps gdhI (α :: .opt α :: Γ) τ)
    (z : (embedTy α).denote) (ρ : Env (embedCtx Γ)) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (caseOptV (v (.zero : Var (.opt α :: Γ) (.opt α))) kn ks))
      (.cons (some z : Option (embedTy α).denote) ρ) =
      kiTX w hw (liftGdhAtomic gdhLift1Key (ks .zero))
        (.cons z (.cons (some z : Option (embedTy α).denote) ρ)) := by
  rw [kiTX_gdh_caseOptV (Γ := .opt α :: Γ)]
  exact Nat.zero_add _

private theorem kiTX_gdh_caseOptV_zero_none {w : ℕ} (hw : 0 < w) {Γ : List LPT} {α τ : LPT}
    (kn : Comp pqOps gdhI (.opt α :: Γ) τ)
    (ks : Var (α :: .opt α :: Γ) α → Comp pqOps gdhI (α :: .opt α :: Γ) τ)
    (ρ : Env (embedCtx Γ)) :
    kiTX w hw (liftGdhAtomic gdhLift1Key (caseOptV (v (.zero : Var (.opt α :: Γ) (.opt α))) kn ks))
      (.cons (none : Option (embedTy α).denote) ρ) =
      kiTX w hw (liftGdhAtomic gdhLift1Key kn)
        (.cons (none : Option (embedTy α).denote) ρ) := by
  rw [kiTX_gdh_caseOptV (Γ := .opt α :: Γ)]
  exact Nat.zero_add _

private theorem kiTX_extractMode0_sessFold_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γp Γa Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γp Δ] [Ext Γa Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy)
    (spkPows : Var Γp (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (advPows : Var Γa (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (ρ : Env (embedCtx Δ))
    (hpa : GdhParamsShort ((mapExpr (v pa)).eval ρ))
    (hsm : GdhSimShort ((mapExpr (v sm)).eval ρ))
    (hspk : ∀ p ∈ (mapExpr (v spkPows)).eval ρ, p.1.length ≤ 32 ∧ p.2.length ≤ 32)
    (hadv : ∀ p ∈ (mapExpr (v advPows)).eval ρ, p.1.length ≤ 32 ∧ p.2.length ≤ 32) :
    kiTX w (by omega)
      (liftGdhAtomic gdhLift1Key
        (foldMV (min K S.N_dh) (stSess (smBase (v sm))) .none fun s acc =>
          findMapStepC pa acc
            (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandHC S K spkPows advPows s)))
      ρ ≤ K * (278 * K + 20682000) := by
  refine (kiTX_gdh_foldMV_le (by omega) (min K S.N_dh)
    (stSess (smBase (v sm))) .none _ ρ (B := 278 * K + 20682000) ?_).trans ?_
  · intro se hse acc
    have hseMem : se ∈ ((mapExpr (v sm)).eval ρ).1.2.2.2.2.1 := List.mem_of_mem_take hse
    have hseB := hsm.baseShort.sessShort se hseMem
    let ρs : Env (embedCtx (keyIndSessionEntryTy ::
        .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)) := .cons se (.cons acc ρ)
    exact (kiTX_findMapStepC_le (by omega) hw192
      (Γ₂ := keyIndSessionEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
      (Δ := keyIndSessionEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
      pa (.succ .zero)
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initDh1CandHC S K spkPows advPows .zero)
      ρs (by exact hpa)
      (kiTX_initDh1CandHC_le hw64 hw192 S K
        (Δ := keyIndSessionEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
        spkPows advPows .zero ρs (by exact hspk) (by exact hadv) hseB.1 hseB.2)
      (fun z hz => mem_kiTSupp_initDh1CandHC_len (by omega) S K
        (Δ := keyIndSessionEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
        spkPows advPows .zero ρs hz)).trans
      (by omega)
  · have hnoL : exprExtra (pqEMF w) (mapExpr (stSess (smBase (v sm)))) ρ = 0 :=
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ
    rw [hnoL]
    change 0 + min K S.N_dh * (278 * K + 20682000) ≤ _
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_right _ (Nat.min_le_left K S.N_dh)

private theorem kiTX_extractMode0_respFold_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Γs Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γs Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy)
    (spks : Var Γs (.list (.prod (.prod .nat .nat) spkBundleEntryTy)))
    (ρ : Env (embedCtx Δ))
    (hpa : GdhParamsShort ((mapExpr (v pa)).eval ρ))
    (hsm : GdhSimShort ((mapExpr (v sm)).eval ρ))
    (hspks : ∀ e ∈ (mapExpr (v spks)).eval ρ, e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32) :
    kiTX w (by omega)
      (liftGdhAtomic gdhLift1Key
        (foldMV (min K S.N_sess_tot) (stResps (smBase (v sm))) .none fun r acc =>
          findMapStepC pa acc (respDh1CandC S K spks r)))
      ρ ≤ K * 20682000 := by
  refine (kiTX_gdh_foldMV_le (by omega) (min K S.N_sess_tot)
    (stResps (smBase (v sm))) .none _ ρ (B := 20682000) ?_).trans ?_
  · intro re hre acc
    have hreMem : re ∈ ((mapExpr (v sm)).eval ρ).1.2.2.2.2.2.1 := List.mem_of_mem_take hre
    have hreB := hsm.baseShort.respsShort re hreMem
    let ρr : Env (embedCtx (keyIndRespEntryTy ::
        .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)) := .cons re (.cons acc ρ)
    exact (kiTX_findMapStepC_le (by omega) hw192
      (Γ₂ := keyIndRespEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
      (Δ := keyIndRespEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
      pa (.succ .zero)
      (respDh1CandC S K spks .zero) ρr (by exact hpa)
      (kiTX_respDh1CandC_le hw64 hw192 S K
        (Γ₂ := keyIndRespEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
        (Δ := keyIndRespEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
        spks .zero ρr (by exact hspks) hreB)
      (fun z hz => mem_kiTSupp_respDh1CandC_len (by omega) S K
        (Γ₂ := keyIndRespEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
        (Δ := keyIndRespEntryTy :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
        spks .zero ρr hz)).trans (by omega)
  · have hnoR : exprExtra (pqEMF w) (mapExpr (stResps (smBase (v sm)))) ρ = 0 :=
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl ρ
    rw [hnoR]
    change 0 + min K S.N_sess_tot * 20682000 ≤ _
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_right _ (Nat.min_le_left K S.N_sess_tot)

private theorem kiTX_extractMode0KCH_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Δ : List LPT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (ρ : Env (embedCtx Δ))
    (hpa : GdhParamsShort ((mapExpr (v pa)).eval ρ))
    (hsm : GdhSimShort ((mapExpr (v sm)).eval ρ)) :
    kiTX w (by omega) (liftGdhAtomic gdhLift1Key (extractMode0KCH S f pa sm)) ρ ≤
      100000 + 278 * (f.kOn * f.kOn) + 61664000 * f.kOn + 9086740 * f.kOff := by
  unfold extractMode0KCH
  refine (kiTX_gdh_bindV_le (by omega) _ _ ρ (B₁ := 9086740 * f.kOff)
    (B₂ := 100000 + 278 * (f.kOn * f.kOn) + 61664000 * f.kOn)
    (kiTX_logScan_le (by omega) hw192 f.kOff 32 pa sm ρ hpa hsm.logShort) fun f1 _ => ?_).trans (by omega)
  cases f1 with
  | some z =>
      rw [kiTX_gdh_caseOptV_zero_some, kiTX_gdh_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]; exact Nat.zero_le _
  | none =>
      rw [kiTX_gdh_caseOptV_zero_none]
      refine (kiTX_gdh_bindV_le (by omega) _ _ _ (B₁ := 20300000 * f.kOn)
        (B₂ := 100000 + 278 * (f.kOn * f.kOn) + 41364000 * f.kOn)
        (kiTX_spkPowsC_le (by omega) hw192 S f.kOn sm _ (by exact hsm.baseShort.spksShort))
        fun spkPows hspkSupp => ?_).trans (by omega)
      have hspkShort := mem_kiTSupp_spkPowsC_short (by omega) S f.kOn sm _ (by exact hsm.baseShort.spksShort) hspkSupp
      rw [kiTX_gdh_letV, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl, Nat.zero_add]
      refine le_trans (kiTX_gdh_bindV_le (by omega) _ _ _
        (B₁ := f.kOn * (278 * f.kOn + 20682000)) (B₂ := 100000 + f.kOn * 20682000)
        (kiTX_extractMode0_sessFold_le hw64 hw192 S f.kOn pa sm
          (Δ := .list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)) ::
            .list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)) ::
            .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
          (.zero : Var (_ :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ) _)
          (.zero : Var (_ :: _ :: .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ) _)
          _ hpa hsm hspkShort hsm.powsShort)
        fun f2 _ => ?_) (by have : f.kOn * (278 * f.kOn + 20682000) = 278 * (f.kOn * f.kOn) + 20682000 * f.kOn := by ring
                            omega)
      cases f2 with
      | some z =>
          rw [kiTX_gdh_caseOptV_zero_some, kiTX_gdh_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]; exact Nat.zero_le _
      | none =>
          rw [kiTX_gdh_caseOptV_zero_none, kiTX_gdh_letV, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl, Nat.zero_add]
          refine le_trans (kiTX_gdh_bindV_le (by omega) _ _ _ (B₁ := f.kOn * 20682000) (B₂ := 100000)
            (kiTX_extractMode0_respFold_le hw64 hw192 S f.kOn pa sm
              (Δ := .list (.prod (.prod .nat .nat) spkBundleEntryTy) ::
                .opt (_root_.SignalPqxdh.LegacyCosted.B 32) ::
                .list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)) ::
                .list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)) ::
                .opt (_root_.SignalPqxdh.LegacyCosted.B 32) :: Δ)
              .zero _ hpa hsm hsm.baseShort.spksShort)
            fun f3 _ => ?_) (by omega)
          rw [kiTX_gdh_ret]
          cases f3 with
          | none =>
              change 0 + exprExtra (pqEMF w) (mapExpr (litB 32 (List.replicate 32 0))) _ ≤ 100000
              rw [Nat.zero_add]; exact exprExtra_litB32_rep32_le hw64 _
          | some z =>
              exact (le_of_eq (rfl : exprExtra (pqEMF w) (mapExpr (eCaseOpt (.var .zero) (litB 32 (List.replicate 32 0)) fun z => v z)) _ = 0)).trans (Nat.zero_le _)

/-- Tight dynamic `kiTX` bound on `gdhFinishKH S f` (`≤ 100_000 + 278 * kOn^2 + 61_664_000 * kOn +
9_086_740 * kOff`). -/
theorem kiTX_gdhFinishKH_tight_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (f : KeyIndKFuels)
    (st : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy).denote)
    (bo : (embedTy .bool).denote)
    (hpa : GdhParamsShort st.1) (hsm : GdhSimShort st.2) :
    kiTX w (by omega) (liftGdhAtomic gdhLift1Key (gdhFinishKH S f))
      (.cons st (.cons bo .nil) :
        Env (embedCtx [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool])) ≤
      100000 + 278 * (f.kOn * f.kOn) + 61664000 * f.kOn + 9086740 * f.kOff := by
  set ρ0 : Env (embedCtx [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool]) :=
    .cons st (.cons bo .nil)
  unfold gdhFinishKH
  rw [kiTX_gdh_letV (Γ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool])]
  have hz1 : exprExtra (pqEMF w)
      (mapExpr (.fst (v (.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool] _))))
      ρ0 = 0 := rfl
  have he1 : (mapExpr (.fst (v (.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool] _)))).eval
      ρ0 = st.1 := rfl
  rw [hz1, he1, Nat.zero_add]
  set ρ1 : Env (embedCtx [paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool]) :=
    .cons st.1 ρ0
  rw [kiTX_gdh_letV (Γ := [paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool])]
  have hz2 : exprExtra (pqEMF w)
      (mapExpr (.snd (v (Δ := paramsTy :: [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool])
        (.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool] _))))
      ρ1 = 0 := rfl
  have he2 : (mapExpr (.snd (v (Δ := paramsTy :: [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool])
      (.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool] _)))).eval
      ρ1 = st.2 := rfl
  rw [hz2, he2, Nat.zero_add]
  set ρf : Env (embedCtx [simTy, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool]) :=
    Env.cons st.2 ρ1
  let paV : Var [paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool] paramsTy := .zero
  let smV : Var [simTy, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool] simTy := .zero
  rw [kiTX_gdh_ite]
  have hnb0 : exprExtra (pqEMF w)
      (mapExpr (natEq (paMode (v (Δ := [simTy, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool]) paV)) (.nat 0))) ρf = 0 :=
    exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
  rw [hnb0, Nat.zero_add]
  split_ifs
  · exact kiTX_extractMode0KCH_le hw64 hw192 S f paV smV ρf hpa hsm
  · rw [kiTX_gdh_ite]
    have hnb1 : exprExtra (pqEMF w)
        (mapExpr (natEq (paMode (v (Δ := [simTy, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool]) paV)) (.nat 1))) ρf = 0 :=
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
    rw [hnb1, Nat.zero_add]
    split_ifs
    · exact (kiTX_logFindC_le hw64 hw192 f.kOff 96 paV smV ρf (by exact hpa)
        (by exact hsm.logShort)).trans (by omega)
    · rw [kiTX_gdh_ite]
      have hnb2 : exprExtra (pqEMF w)
          (mapExpr (natEq (paMode (v (Δ := [simTy, paramsTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy, .bool]) paV)) (.nat 2))) ρf = 0 :=
        exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _
      rw [hnb2, Nat.zero_add]
      split_ifs
      · exact (kiTX_logFindC_le hw64 hw192 f.kOff 64 paV smV ρf (by exact hpa)
          (by exact hsm.logShort)).trans (by omega)
      · exact (kiTX_logFindC_le hw64 hw192 f.kOff 128 paV smV ρf (by exact hpa)
          (by exact hsm.logShort)).trans (by omega)

/-- Tight dynamic `kiTX` bound on `gdh1KeyKindFinishCH S b` (`> 5.5×` slack on `mOff`, `> 8×` slack
on `mOn * (mOn + 1)`, `10,000×` slack on the constant term). -/
theorem kiTX_gdh1KeyKindFinishCH_tight_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget) (s : gdh1KeyActiveKindStateTy.denote) (bo : Bool)
    (hs : GdhFinStateShort s) :
    let mOn := keyIndKindCounts b 0
    let mOff := keyIndKindCounts b 1
    kiTX w (by omega) (gdh1KeyKindFinishCH S b)
      (.cons s (.cons (bo : (Ty.bool : Ty pqAtomicSig).denote) .nil)) ≤
      100000 + 278 * (mOn * mOn) + 61664000 * mOn + 9086740 * mOff := by
  intro mOn mOff
  set ρ0 : Env [gdh1KeyActiveKindStateTy, .bool] :=
    .cons s (.cons (bo : (Ty.bool : Ty pqAtomicSig).denote) .nil)
  unfold gdh1KeyKindFinishCH
  rw [kiTX_runAt2 (w := w) (by omega) (.fst (.fst (.fst .v0))) .v1
    (liftGdhAtomic gdhLift1Key (gdhFinishKH S (keyIndKFuelsOfBudget S b))) ρ0]
  have ha : exprExtra (pqEMF w) (.fst (.fst (.fst .v0))) ρ0 = 0 := rfl
  have hb : exprExtra (pqEMF w) .v1 ρ0 = 0 := rfl
  rw [ha, hb, Nat.zero_add]
  exact kiTX_gdhFinishKH_tight_le hw64 hw192 S (keyIndKFuelsOfBudget S b) s.1.1.1 bo hs.1 hs.2

/-- **Main dynamic `exactX` bound for `(canonKiTGdhR S b w hw).finish`** against L5's exact `kiGdhXF b`
expression `1000000000 + 500000000 * (mOn * (mOn + 1)) + 50000000 * mOff`! -/
theorem canonKiTGdhR_finish_exactX_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget) (s : (canonKiTGdhR S b w (by omega)).σ.denote)
    (bo : (Ty.bool : Ty pqAtomicSig).denote)
    (hs : GdhFinStateShort s) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiTGdhR S b w (by omega)).finish (.cons s (.cons bo .nil)) ≤
      kiGdhXF b := by
  have ht := kiTX_gdh1KeyKindFinishCH_tight_le hw64 hw192 S b s bo hs
  dsimp only [kiGdhXF] at ht ⊢
  set mOn := keyIndKindCounts b 0
  set mOff := keyIndKindCounts b 1
  have hquad : 278 * (mOn * mOn) + 61664000 * mOn ≤ 500000000 * (mOn * (mOn + 1)) := by
    have h1 : 278 * (mOn * mOn) + 61664000 * mOn ≤ 61664278 * (mOn * (mOn + 1)) := by
      have heq : 61664278 * (mOn * (mOn + 1)) = 61664278 * (mOn * mOn) + 61664278 * mOn := by
        ring
      rw [heq]
      omega
    exact h1.trans (Nat.mul_le_mul_right _ (by decide))
  exact ht.trans (by omega)

end FinishExactX


end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhFinX
