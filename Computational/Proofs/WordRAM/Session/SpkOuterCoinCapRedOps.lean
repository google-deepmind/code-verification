/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SpkHaltedTier1 and v1SessionRedsHaltedClamped appear in exported RedOps/size/cost/query theorems
public import Computational.Proofs.WordRAM.Session.SpkWidthCapOps  -- proof-setup: allow-public-import spkCapOpB and spkPureCapB appear in exported RedOps theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import sessSmallHmacOpB appears in exported spkCapOpB_imp_sessSmallHmacOpB
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SpkExtCode

/-!
# Width-Capped Operator Coverage for SPK & OuterCoin (`Session/SpkOuterCoinCapRedOps`)

**Not trusted.** Proves width-capped `RedOps (fun o => spkCapOpB o = true)` on all five `SessG ℓ`
reductions (`epoch0Red`, `uniformStartRed`, `spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`) and their
dynamic-identity wrappers, plus `reSamp_liftSessCoinBaseRed_capOps` and
`spkCapOpB_imp_sessSmallHmacOpB`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount toU8 v1SessionRedsHaltedClamped)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig Ty Var
  atomicSessionOps atomicSig coinOnlyIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface emptyE2EIface
  liftCompCoins liftCompEmpty liftExpr liftOpExpr liftPureOpExpr liftSampComp renComp renExpr
  wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrfProgHaltedTier1
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2StepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode compCoinToPrf
  prfOracleMode prgCoinMode)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt mkSpkCostedRedsHalted_spkLeakRed qepClamp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric
  (AstCostSpec astCompM astExprM badOpSpec compOps_of_badOp_zero)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampR)
open Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps (compOps_atomicDraw256
  compOps_drReceiveC compOps_drSendC compOps_spqrRecvComp compOps_spqrSendComp e2eCapOpB e2ePureCapB
  exprOps_expectedAddrsE exprOps_sendAddrsE)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynHop2PrfRedKTier1
  dynHop2PrgRedKTier1 dynSpkLeakRedTier1 dynUniformStartRed redOps_dynPatchInitOnlyRed)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt
  liftSessCoinBaseRed noSamp ptStblC sessCoinBaseIface sessTblC withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftOpPred
  v1SessionRedsHaltedClamped_epoch0Red v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (Hop2PrfWidthCapOps Hop2PrgWidthCapOps
  SpkLeakWidthCapOps spkCapOpB spkPureCapB)

namespace Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps

/-! ## §1. Local Bridge Hooks & `dropSamplePtC` / `reSampR` Preservation -/

section CapBridge

private theorem badOp_zero_of_exprOps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I : Iface S T) (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => p o = true) e → astExprM (badOpSpec I p) e ≤ 0 := by
  intro Γ t e
  induction e with
  | op o a ih =>
    intro ⟨ho, ha⟩; have := ih ha
    simp only [astExprM]; change (if p o = true then 0 else 1) + _ ≤ 0
    rw [ho]; simp; omega
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact Nat.le_refl 0
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    intro h; have := ih h; simp only [astExprM]; change 0 + _ ≤ 0; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩; have := ih1 h1; have := ih2 h2; simp only [astExprM]
    change 0 + _ + _ ≤ 0; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    intro ⟨h1, h2, h3⟩; have := ih1 h1; have := ih2 h2; have := ih3 h3; simp only [astExprM]
    change 0 + _ + _ + _ ≤ 0; omega

private theorem badOp_zero_of_compOps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I : Iface S T) (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => p o = true) c → astCompM (badOpSpec I p) c ≤ 0 := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
    intro h; have := badOp_zero_of_exprOps I p e h
    simp only [astCompM]; change 0 + _ ≤ 0; omega
  | bind _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩; have := ih1 h1; have := ih2 h2
    simp only [astCompM]; change 0 + _ + _ ≤ 0; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    intro ⟨hb, h1, h2⟩
    have := badOp_zero_of_exprOps I p b hb; have := ih1 h1; have := ih2 h2
    simp only [astCompM]; change 0 + _ + _ + _ ≤ 0; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    intro ⟨he, hb⟩; have := badOp_zero_of_exprOps I p e he; have := ih hb
    simp only [astCompM]; change 0 + _ + _ ≤ 0; omega
  | consumeFirstM _ l _ mk ih =>
    intro ⟨hl, hp, hm⟩
    have := badOp_zero_of_exprOps I p l hl; have := ih hp; have := badOp_zero_of_exprOps I p mk hm
    simp only [astCompM]; change 0 + _ + _ + _ ≤ 0; omega
  | foldM _ l z _ ih =>
    intro ⟨hl, hz, hf⟩
    have := badOp_zero_of_exprOps I p l hl; have := badOp_zero_of_exprOps I p z hz; have := ih hf
    simp only [astCompM]; change 0 + _ + _ + _ ≤ 0; omega

private theorem astExprM_badOp_congrI {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec.{0, 0} ι₁} {T₂ : OracleSpec.{0, 0} ι₂}
    (I₁ : Iface S T₁) (I₂ : Iface S T₂) (p : O.Op → Bool) :
    ∀ {Γ t} (e : Expr O Γ t), astExprM (badOpSpec I₁ p) e = astExprM (badOpSpec I₂ p) e := by
  intro Γ t e
  induction e <;> simp_all only [astExprM, badOpSpec]

private theorem astExprM_renExpr {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I0 : Iface S0 T} (sp : AstCostSpec S0 O0 I0) :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t),
      astExprM sp (renExpr f e) = astExprM sp e := by
  intro Γ₁ Γ₂ t f e
  induction e generalizing Γ₂ <;> simp_all only [renExpr, astExprM]

private theorem astCompM_renComp {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I0 : Iface S0 T} (sp : AstCostSpec S0 O0 I0) :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t),
      astCompM sp (renComp f c) = astCompM sp c := by
  intro Γ₁ Γ₂ t f c
  induction c generalizing Γ₂ <;> simp_all only [renComp, astCompM, astExprM_renExpr]

private theorem astExprM_wk1Expr {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I0 : Iface S0 T} (sp : AstCostSpec S0 O0 I0) {a b : Ty S0} {Γ : List (Ty S0)}
    (e : Expr O0 [a] b) :
    astExprM sp (wk1Expr (Γ := Γ) e) = astExprM sp e :=
  astExprM_renExpr sp _ e

private theorem astCompM_wk1Comp {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I0 : Iface S0 T} (sp : AstCostSpec S0 O0 I0) {a b : Ty S0} {Γ : List (Ty S0)}
    (c : Comp O0 I0 [a] b) :
    astCompM sp (wk1Comp (Γ := Γ) c) = astCompM sp c :=
  astCompM_renComp sp _ c

private theorem ast_compCoinToPrf {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O0 : Ops (atomicSig ℓ Pt)} (p : O0.Op → Bool) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O0 (coinOnlyIface ℓ Pt) Γ t),
      astCompM (badOpSpec (ReductionDsl.extractPtPrfIface ℓ Pt) p) (compCoinToPrf c) =
        astCompM (badOpSpec (coinOnlyIface ℓ Pt) p) c := by
  intro Γ t c
  induction c with
  | ret e | sample _ e =>
    dsimp only [compCoinToPrf, astCompM]
    rw [astExprM_badOp_congrI _ _ p e]; rfl
  | query g _ => exact g.elim
  | bind _ _ ih1 ih2 =>
    dsimp only [compCoinToPrf, astCompM]; rw [ih1, ih2]; rfl
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    dsimp only [compCoinToPrf, astCompM]; rw [astExprM_badOp_congrI _ _ p b, ih1, ih2]; rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    dsimp only [compCoinToPrf, astCompM]; rw [astExprM_badOp_congrI _ _ p e, ih]; rfl
  | consumeFirstM _ l _ mk ih =>
    dsimp only [compCoinToPrf, astCompM]
    rw [astExprM_badOp_congrI _ _ p l, astExprM_badOp_congrI _ _ p mk, ih]; rfl
  | foldM _ l z _ ih =>
    dsimp only [compCoinToPrf, astCompM]
    rw [astExprM_badOp_congrI _ _ p l, astExprM_badOp_congrI _ _ p z, ih]; rfl

private theorem ast_idKeyLitE {ℓ : ℕ} {Pt : Type} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (ik : IdentityKey) :
    astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT)))
      (idKeyLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) ik) ≤ 0 := by
  apply badOp_zero_of_exprOps
  have hlen : (toU8 ik.publicKey.bytes.toList).length = 32 := by simp [toU8]
  exact ⟨rfl, by simp [e2eCapOpB, e2ePureCapB, compLitK, hlen], trivial⟩

private theorem ast_idKeyPairLitE {ℓ : ℕ} {Pt : Type} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (idA idB : IdentityKey) :
    astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT)))
      (idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) idA idB) ≤ 0 := by
  have hA := ast_idKeyLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT) I0 (Γ := Γ) idA
  have hB := ast_idKeyLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT) I0 (Γ := Γ) idB
  simp only [idKeyPairLitE, astExprM, badOpSpec] at hA hB ⊢; omega

private theorem ast_atomicDraw256 {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)} (p : O'.Op → Bool)
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I : Iface (atomicSig ℓ Pt) T)
    (h : I.smp = ReductionDsl.atomicSamplers ℓ Pt) {Γ : List (Ty (atomicSig ℓ Pt))} :
    astCompM (badOpSpec I p)
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.atomicDraw256
        (I := I) h (Γ := Γ)) ≤ 0 :=
  badOp_zero_of_compOps I p _ (compOps_atomicDraw256 (fun o => p o = true) h)

private theorem ast_sendAddrsE {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
      (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) isB) ≤
      astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
        isB := by
  have h0 : astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT)))
      (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := Γ) (.bool false)) ≤ 0 :=
    badOp_zero_of_exprOps I0 _ _ (exprOps_sendAddrsE (.bool false) trivial)
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE, astExprM] at h0 ⊢
  change 0 + astExprM _ isB + _ + _ ≤ _
  change 0 + 0 + _ + _ ≤ 0 at h0; omega

private theorem ast_expectedAddrsE {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool) :
    astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
      (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) isB) ≤
      astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
        isB := by
  have h0 : astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT)))
      (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := Γ) (.bool false)) ≤ 0 :=
    badOp_zero_of_exprOps I0 _ _ (exprOps_expectedAddrsE (.bool false) trivial)
  dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE, astExprM] at h0 ⊢
  change 0 + astExprM _ isB + _ + _ ≤ _
  change 0 + 0 + _ + _ ≤ 0 at h0; omega

private theorem ast_spqrSendComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (e) :
    astCompM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
      (Computational.Proofs.E2E.Dsl.SpqrSim.spqrSendComp (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) I0 (Γ := Γ) e) ≤
      astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
        e := by
  auto_ast

private theorem ast_spqrRecvComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (e) :
    astCompM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
      (Computational.Proofs.E2E.Dsl.SpqrSim.spqrRecvComp (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) I0 (Γ := Γ) e) ≤
      astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
        e := by
  auto_ast

private theorem ast_drSendC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (e) :
    astCompM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
      (Computational.Proofs.E2E.Dsl.DrSessionSim.drSendC
        (Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT) I0 (Γ := Γ) e) ≤
      astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
        e := by
  have _hSA := @ast_sendAddrsE ℓ Pt P C K decT encT
  have _hSpqrS := @ast_spqrSendComp ℓ Pt P C K decT encT
  auto_ast

private theorem ast_drReceiveC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I0 : Iface (e2eSig ℓ) T)
    {Γ : List (Ty (e2eSig ℓ))} (e) :
    astCompM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
      (Computational.Proofs.E2E.Dsl.DrSessionSim.drReceiveC
        (Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT) I0 (Γ := Γ) e) ≤
      astExprM (badOpSpec I0 (e2eCapOpB (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)))
        e := by
  have _hEA := @ast_expectedAddrsE ℓ Pt P C K decT encT
  have _hSpqrR := @ast_spqrRecvComp ℓ Pt P C K decT encT
  auto_ast

theorem compOps_dropSamplePtC_coin_cap {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (P : O'.Op → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O' (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact hc | exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_coin_cap P c h.1 hc.1,
        compOps_dropSamplePtC_coin_cap P k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_coin_cap P c h.1 hc.2.1,
        compOps_dropSamplePtC_coin_cap P d h.2 hc.2.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc => ⟨hc.1, compOps_dropSamplePtC_coin_cap P body h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_coin_cap P p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_coin_cap P f h hc.2.2⟩

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem ast_liftPureOpExpr_spk {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface (atomicSig ℓ Pt) T) {Γ : List (Ty (atomicSig ℓ Pt))}
    (p : Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) (p.dom ℓ))) :
    astExprM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (liftPureOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) p a) ≤
      (if e2ePureCapB p = true then 0 else 1) +
        astExprM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) a := by
  cases p <;>
    (dsimp only [liftPureOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPureOp, astExprM];
     exact Nat.add_le_add_right (by
       dsimp only [badOpSpec, spkCapOpB, spkPureCapB, e2ePureCapB, compLitK]
       simp only [decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
       exact Nat.le_refl _) _)

private theorem ast_liftOpExpr_spk {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface (atomicSig ℓ Pt) T) {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (e2eOps ℓ zeroPqxdhPrims C K decT encT).Op)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        ((e2eOps ℓ zeroPqxdhPrims C K decT encT).dom o))) :
    astExprM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a) ≤
      (if e2eCapOpB (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
          (encT := encT) o = true then 0 else 1) +
        astExprM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) a := by
  rcases o with p | (cc | c)
  · exact ast_liftPureOpExpr_spk I' p a
  · cases cc <;> simp only [liftOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCurveOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessCurveOp,
      astExprM] <;> change 0 + _ ≤ 0 + _ <;> exact Nat.le_refl _
  · cases c <;>
      (dsimp only [liftOpExpr,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessPureOp,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessSymOp,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.sessSpqrKemOp,
        astExprM];
       change 0 + _ ≤ 0 + _; exact Nat.le_refl _)

private theorem ast_liftExpr_spk {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface (atomicSig ℓ Pt) T) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t) :
    astExprM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) e) ≤
      astExprM (badOpSpec (emptyE2EIface I') (e2eCapOpB (ℓ := ℓ) (P := zeroPqxdhPrims)
        (C := C) (K := K) (decT := decT) (encT := encT))) e := by
  induction e with
  | op o a ih =>
    simp only [liftExpr, astExprM]
    have h := ast_liftOpExpr_spk I' o (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) a)
    change _ ≤ (if _ = true then 0 else 1) + _
    omega
  | var _ | unit | bool _ | nat _ | none | nil => exact Nat.le_refl 0
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    simp only [liftExpr, astExprM]; change 0 + _ ≤ 0 + _; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    simp only [liftExpr, astExprM]; change 0 + _ + _ ≤ 0 + _ + _; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [liftExpr, astExprM]; change 0 + _ + _ + _ ≤ 0 + _ + _ + _; omega

private theorem ast_liftCompEmpty_spk {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface (atomicSig ℓ Pt) T) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t) :
    astCompM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := I') c) ≤
      astCompM (badOpSpec (emptyE2EIface I') (e2eCapOpB (ℓ := ℓ) (P := zeroPqxdhPrims)
        (C := C) (K := K) (decT := decT) (encT := encT))) c := by
  have hE := fun {Γ' t'} (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ' t') =>
    ast_liftExpr_spk (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' e
  induction c with
  | ret e =>
    have := hE e; simp only [liftCompEmpty, astCompM]; change 0 + _ ≤ 0 + _; omega
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | bind _ _ ih1 ih2 => simp only [liftCompEmpty, astCompM]; change 0 + _ + _ ≤ 0 + _ + _; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have := hE b; simp only [liftCompEmpty, astCompM]; change 0 + _ + _ + _ ≤ 0 + _ + _ + _; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := hE e; simp only [liftCompEmpty, astCompM]; change 0 + _ + _ ≤ 0 + _ + _; omega
  | consumeFirstM _ l _ mk ih =>
    have := hE l; have := hE mk
    simp only [liftCompEmpty, astCompM]; change 0 + _ + _ + _ ≤ 0 + _ + _ + _; omega
  | foldM _ l z _ ih =>
    have := hE l; have := hE z
    simp only [liftCompEmpty, astCompM]; change 0 + _ + _ + _ ≤ 0 + _ + _ + _; omega

private theorem ast_liftSampComp_spk [SampleableType Pt] {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface (atomicSig ℓ Pt) T) (hsmp : I'.smp = ReductionDsl.atomicSamplers ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} (s) (a) :
    astCompM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (liftSampComp (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' hsmp (Γ := Γ) s a) ≤
      astExprM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) a := by
  rcases I' with ⟨_, _, _, _, _, _, _, _, _⟩; dsimp only at hsmp; subst hsmp
  rcases s with _ | _ | (_ | _) <;> exact Nat.le_of_eq (Nat.zero_add _)

private theorem ast_liftCompCoins_spk [SampleableType Pt] {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I' : Iface (atomicSig ℓ Pt) T) (hsmp : I'.smp = ReductionDsl.atomicSamplers ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface I') Γ t) :
    astCompM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := I') hsmp c) ≤
      astCompM (badOpSpec (coinE2EIface I') (e2eCapOpB (ℓ := ℓ) (P := zeroPqxdhPrims)
        (C := C) (K := K) (decT := decT) (encT := encT))) c := by
  have hE : ∀ {Γ' t'} (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ' t'),
      astExprM (badOpSpec I' (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) e) ≤
        astExprM (badOpSpec (coinE2EIface I') (e2eCapOpB (ℓ := ℓ) (P := zeroPqxdhPrims)
          (C := C) (K := K) (decT := decT) (encT := encT))) e := fun e => by
    rw [← astExprM_badOp_congrI (emptyE2EIface I') (coinE2EIface I') _ e]
    exact ast_liftExpr_spk I' e
  induction c with
  | ret e => have := hE e; simp only [liftCompCoins, astCompM]; change 0 + _ ≤ 0 + _; omega
  | sample s e =>
    have h1 := ast_liftSampComp_spk (Dh := Dh) (encPt := encPt) (lam := lam) I' hsmp s
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e)
    have h2 := hE e
    simp only [liftCompCoins, astCompM] at h1 ⊢; change _ ≤ 0 + _; omega
  | query g _ => exact g.elim
  | bind _ _ ih1 ih2 => simp only [liftCompCoins, astCompM]; change 0 + _ + _ ≤ 0 + _ + _; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have := hE b; simp only [liftCompCoins, astCompM]; change 0 + _ + _ + _ ≤ 0 + _ + _ + _; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := hE e; simp only [liftCompCoins, astCompM]; change 0 + _ + _ ≤ 0 + _ + _; omega
  | consumeFirstM _ l _ mk ih =>
    have := hE l; have := hE mk; simp only [liftCompCoins, astCompM]; change 0 + _ + _ + _ ≤ 0 + _ + _ + _; omega
  | foldM _ l z _ ih =>
    have := hE l; have := hE z; simp only [liftCompCoins, astCompM]; change 0 + _ + _ + _ ≤ 0 + _ + _ + _; omega

/-- **`reSampR` + `liftSessCoinBaseRed` maps `RedOps spkCapOpB` to `sessLiftOpPred spkPureCapB`.** -/
theorem reSamp_liftSessCoinBaseRed_capOps [SampleableType Pt]
    (f : SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => spkPureCapB o = true))
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => spkPureCapB o = true)
  have hPost : TblPostOps P_pure (sessTblC ℓ Pt C K Dh encPt encT decT lam) := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) ho
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, spkCapOpB o = true →
      (sessTblC ℓ Pt C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := by
    rintro ((((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _) hQ
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (coinOnlyIface ℓ Pt) Γ t) hc =>
    compOps_liftC (I := coinOnlyIface ℓ Pt) (Emb := coinEmb (sessPrimSpec ℓ Pt))
      (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (stbl := ptStblC ℓ Pt)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R) :=
    ⟨compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1, (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

end CapBridge

/-! ## §2. Unconditional `RedOps spkCapOpB` for All 5 `SessG ℓ` Reductions -/

section AllFive

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local macro "with_spk_ast_hyps" C:ident K:ident Dh:ident encPt:ident encT:ident decT:ident lam:ident : tactic => `(tactic| (
  have _hRenE := @astExprM_renExpr
  have _hRenC := @astCompM_renComp
  have _hWkE := @astExprM_wk1Expr
  have _hWkC := @astCompM_wk1Comp
  have _hLE := @ast_liftExpr_spk ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hLCE := @ast_liftCompEmpty_spk ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam
  have _hLCC := @ast_liftCompCoins_spk ℓ Pt _ _ $C $K $Dh $encPt $encT $decT $lam _
  have _hId := @ast_idKeyLitE ℓ Pt $C $K $decT $encT
  have _hIdP := @ast_idKeyPairLitE ℓ Pt $C $K $decT $encT
  have _hDraw := @ast_atomicDraw256 ℓ Pt _
  have _hSA := @ast_sendAddrsE ℓ Pt zeroPqxdhPrims $C $K $decT $encT
  have _hEA := @ast_expectedAddrsE ℓ Pt zeroPqxdhPrims $C $K $decT $encT
  have _hSpqrS := @ast_spqrSendComp ℓ Pt zeroPqxdhPrims $C $K $decT $encT
  have _hSpqrR := @ast_spqrRecvComp ℓ Pt zeroPqxdhPrims $C $K $decT $encT
  have _hDrS := @ast_drSendC ℓ Pt zeroPqxdhPrims $C $K $decT $encT
  have _hDrR := @ast_drReceiveC ℓ Pt zeroPqxdhPrims $C $K $decT $encT))

theorem v1SessionRedsHaltedClamped_epoch0Red_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).epoch0Red := by
  rw [v1SessionRedsHaltedClamped_epoch0Red]; unfold epoch0DistinguisherProgHalted
  split_ifs
  · exact ⟨compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast)⟩
  · exact ⟨compOps_of_badOp_zero _ _ (by auto_ast),
      compOps_of_badOp_zero _ _ (by auto_ast), compOps_of_badOp_zero _ _ (by auto_ast)⟩

theorem v1SessionRedsHaltedClamped_uniformStartRed_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).uniformStartRed := by
  rw [v1SessionRedsHaltedClamped_uniformStartRed]; unfold uniformStartRedHalted
  split_ifs
  · exact ⟨compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast)⟩
  · exact ⟨compOps_of_badOp_zero _ _ (by auto_ast),
      compOps_of_badOp_zero _ _ (by auto_ast), compOps_of_badOp_zero _ _ (by auto_ast)⟩

theorem v1SpkHaltedTier1_spkLeakRed_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed := by
  dsimp only [v1SpkHaltedTier1]; rw [mkSpkCostedRedsHalted_spkLeakRed]; unfold spkLeakRedHaltedTier1
  split_ifs
  · exact ⟨compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast)⟩
  · exact ⟨compOps_of_badOp_zero _ _ (by auto_ast),
      compOps_of_badOp_zero _ _ (by auto_ast), compOps_of_badOp_zero _ _ (by auto_ast)⟩

private theorem ast_hop2StepTrackC
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (hEmbed : ∀ {Γ t} (c : Comp _ (coinOnlyIface ℓ Pt) Γ t),
      astCompM (badOpSpec I (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) (M.embedCoin c) ≤
      astCompM (badOpSpec (coinOnlyIface ℓ Pt) (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
        (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) c)
    (hStep : ∀ {Γ} (c1E : Expr _ Γ _) (qE : Expr _ Γ _),
      astCompM (badOpSpec I (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) (M.stepC c1E qE) ≤
      astExprM (badOpSpec I (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) c1E +
      astExprM (badOpSpec I (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) qE)
    (q qep k : ℕ) :
    astCompM (badOpSpec I (spkCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (hop2StepTrackC C K Dh encPt encT decT lam M q qep k) ≤ 0 := by
  with_spk_ast_hyps C K Dh encPt encT decT lam
  auto_ast

theorem v1SpkHaltedTier1_hop2PrgRedK_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    RedOps (fun o => spkCapOpB o = true)
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK k) := by
  dsimp only [v1SpkHaltedTier1]; rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk]
  unfold spkHop2PrgProgHaltedTier1
  split_ifs
  · exact ⟨compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (ast_hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode
        (fun _ => Nat.le_refl _) (fun _ _ => by auto_ast) q (qepClamp qep q) k),
      compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast)⟩
  · exact ⟨compOps_of_badOp_zero _ _ (by auto_ast),
      compOps_of_badOp_zero _ _ (by auto_ast), compOps_of_badOp_zero _ _ (by auto_ast)⟩

theorem v1SpkHaltedTier1_hop2PrfRedK_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    RedOps (fun o => spkCapOpB o = true)
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK k) := by
  dsimp only [v1SpkHaltedTier1]; rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk]
  unfold spkHop2PrfProgHaltedTier1
  split_ifs
  · exact ⟨compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast),
      compOps_of_badOp_zero _ _ (ast_hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode
        (fun c => Nat.le_of_eq (ast_compCoinToPrf _ c)) (fun _ _ => by auto_ast) q (qepClamp qep q) k),
      compOps_of_badOp_zero _ _ (by with_spk_ast_hyps C K Dh encPt encT decT lam; auto_ast)⟩
  · exact ⟨compOps_of_badOp_zero _ _ (by auto_ast),
      compOps_of_badOp_zero _ _ (by auto_ast), compOps_of_badOp_zero _ _ (by auto_ast)⟩

end AllFive

/-! ## §3. Dynamic-Identity Wrappers (`dynPatchInitOnlyRed`) & `sessSmallHmacOpB` Bridge -/

section DynWrappers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]

theorem pureOpLiftSession_ops_spkCapOpB (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (p : AtomicPureOp) (hp : p = .idKeySerialize ∨ p = .bytesCat 33 33) :
    ExprOps (fun o => spkCapOpB o = true)
      ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩

theorem dynEpoch0Red_capOps [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam)
    (v1SessionRedsHaltedClamped_epoch0Red_capOps C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)

theorem dynUniformStartRed_capOps [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam)
    (v1SessionRedsHaltedClamped_uniformStartRed_capOps C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)

theorem spkLeak_widthCapOps : SpkLeakWidthCapOps := fun _ _ _ _ _ C K Dh encPt encT decT lam qep q =>
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam)
    (v1SpkHaltedTier1_spkLeakRed_capOps C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)

theorem hop2Prg_widthCapOps : Hop2PrgWidthCapOps := by
  intro ℓ Pt _ _ _ C K Dh encPt encT decT lam qep q k hk
  have h0 := v1SpkHaltedTier1_hop2PrgRedK_capOps (ℓ := ℓ) (Pt := Pt) C K
    defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  dsimp only [v1SpkHaltedTier1] at h0
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk] at h0
  exact redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam) h0

theorem hop2Prf_widthCapOps : Hop2PrfWidthCapOps := by
  intro ℓ Pt _ _ _ C K Dh encPt encT decT lam qep q k hk
  have h0 := v1SpkHaltedTier1_hop2PrfRedK_capOps (ℓ := ℓ) (Pt := Pt) C K
    defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  dsimp only [v1SpkHaltedTier1] at h0
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk] at h0
  exact redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam) h0

theorem spkCapOpB_imp_sessSmallHmacOpB {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (ho : spkCapOpB o = true) :
    sessSmallHmacOpB o = true := by
  rcases o with (((p | (_ | o)) | _) | _) | _
  · rfl
  · rfl
  · cases o <;> first | rfl | exact ho
  all_goals rfl

end DynWrappers

end Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
