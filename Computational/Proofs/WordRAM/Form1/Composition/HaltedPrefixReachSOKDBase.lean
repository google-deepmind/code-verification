/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryModelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Layout  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.ReductionDsl.IoCapTables
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LinkSlices

/-!
# Pre-Lift `SatG`, `e2ePureHooksG`, `SOKG`, `SOKPre`, & `e2eOps` Evaluators (`HaltedPrefixReachSOKDBase`)

Untrusted, proofs only (`Computational/Proofs/`). Module 1 of the `#67` (`COMP-SESS-1`) Track A
`SOKPre` split:

* Wide-window (`64 ≤ w ≤ 192`) `SatG` backed directly by `SpkSessOKLib.GhostSnapWFW` at offset
  `2 ^ 20`, plus `e2ePureHooksG` soundness for `.ghostStateSplit` and `.ghostStateJoin`.
* `Comp.inlR` / `compUnInl` / `QueriesIn` transfers, `AnsPred` monotonicity (`gsupp` covariance and
  `compFitsW` contravariance on `QueriesIn`), `SOKG`, `aExprPre`, `aCompPre`, `SOKPre`, and
  polymorphic `sokPre_to_pure_ans` / `sokPre_liftPureRed2_ans`.
* `castExpr`-free `e2eOps` abstract evaluators (`aExprE2E`, `aCompE2ESess`, `aCompE2ECoin`) and
  cut combinators on `SOKPre`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (Primitives)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eOps e2eSig partyToBool)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs SessG)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPqxdhOp AtomicPureOp AtomicSort AtomicSpqrKemOp
  AtomicSymOp B BV128 BV256 Comp E2ESessionTag Env Expr GhostStT IdKey Iface Ops PB PK PlainT Sig Ty
  U32 UniformSamplerTag Var anyML atomicE2EOps atomicPureOps atomicSig bits consumeFirstML
  drRecvChainT drSenderChainT e2eSessionTargetIface findML foldML get_top2Ren ghostJoinEval
  ghostPartsT ghostSplitEval ghostStBlocks ghostStIo iterM liftRen mapML recvResultT top2Ren)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr lift1Comp liftE2EExpr
  liftSessionComp liftSessionTag)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy wk1Comp
  wk1Expr wk1Ren)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (SnapWFProd)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2ePbTake e2eRawTbl e2eRest
  modelRawTbl pqxdhRawEntry pqxdhRawPost)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_anyME compFitsW_bindE
  compFitsW_caseOptE compFitsW_caseSumE compFitsW_consumeFirstME compFitsW_findME
  compFitsW_foldMInvE compFitsW_iteE compFitsW_iterInvE compFitsW_mapME compFitsW_queryE
  compFitsW_retE compFitsW_sampleE compFitsW_val)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_consumeFirstML_mem
  gsupp_findML_mem gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  encode_privateKey_eq_bytesToKey32)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard exprFitsW
  gsupp opFitsK wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps OpHooks Sat Shp foldr_idx le_max_left
  le_max_right le_refl loopOk loopShp loop_family sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks overrideHooks)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.UnifSamp (sampleIndex_succ_eq sampleIndex_zero_eq)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpCod_adm e2eOpCod_layEnc
  e2eOpCod_noNatTag e2eOpGuardCap e2eOpGuardCap_le_18ell_23 prefixLiftAnsPred prefixWireAnsEnc
  shortAnsAt_prefixWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  e2eSessionWireBijR prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl exprUnInl
  exprUnInl_eval)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (compFitsW_renameM exprFitsW_renameM
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (isOuterPureExtra outerPureHooks
  outerPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  caps_ofCapAndNat natLeavesLt_of_layNoNatTag ofCapAndNat sat_ofCapAndNat_of_layEnc)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostSnapPartsShpW
  ghostSnapWFW_pq_enc_len_le ghostSnapWFW_sat_parts)

theorem wireEval_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t)
    (h : CompOps (IsInlOp (O₁ := O₁) (O₂ := O₂)) c) (ρ : Env Γ) :
    wireEval (compUnInl c h) ρ = wireEval c ρ :=
  AutoCompHaltedPrefixDynXCoreBase.wireEval_compUnInl' c h ρ

theorem queriesIn_inlR {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S₀ T') (Rt : RestQ S₀ T') {U : I'.Tag → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t) (h : QueriesIn U c) :
    QueriesIn (Sum.elim U (fun _ => False)) (Comp.inlR I' Rt c) :=
  (Computational.Proofs.WordRAM.Compile.LiftOpsOn.queriesIn_inlR I' Rt c).2 h

theorem queriesIn_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I Γ t) {Δ : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (h : QueriesIn U c) : QueriesIn U (Comp.renameM ξ c) :=
  (Computational.Proofs.WordRAM.Compile.LiftOpsOn.queriesIn_renameM c ξ).2 h

theorem queriesIn_guardQ {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {I' : Iface S₀ T'} {U : I'.Tag → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (c : Comp O I' Γ t)
    (hc : QueriesIn U c) :
    QueriesIn U (guardQ tbl e c) := by
  unfold guardQ
  split_ifs
  · trivial
  · exact hc

theorem queriesIn_isLeft_liftE {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      QueriesIn (fun g : (withOpQ I E tbl stbl).Tag => Sum.isLeft g = true) (liftE I E tbl stbl e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .op o a => by
      dsimp only [liftE]
      split_ifs with h
      · exact ⟨queriesIn_isLeft_liftE I E tbl stbl a, rfl, trivial⟩
      · exact queriesIn_guardQ tbl _ _ ⟨queriesIn_isLeft_liftE I E tbl stbl a, trivial⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a =>
      queriesIn_guardQ tbl _ _ ⟨queriesIn_isLeft_liftE I E tbl stbl a, trivial⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b =>
      queriesIn_guardQ tbl _ _
        ⟨queriesIn_isLeft_liftE I E tbl stbl a,
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl b), trivial⟩
  | _, _, .ite c a b =>
      queriesIn_guardQ tbl _ _
        ⟨queriesIn_isLeft_liftE I E tbl stbl c,
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl a),
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl b)⟩
  | _, _, .caseOpt e n s =>
      queriesIn_guardQ tbl _ _
        ⟨queriesIn_isLeft_liftE I E tbl stbl e,
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl n),
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl s)⟩
  | _, _, .caseSum e l r =>
      queriesIn_guardQ tbl _ _
        ⟨queriesIn_isLeft_liftE I E tbl stbl e,
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl l),
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl r)⟩
  | _, _, .letE e b =>
      queriesIn_guardQ tbl _ _
        ⟨queriesIn_isLeft_liftE I E tbl stbl e, queriesIn_isLeft_liftE I E tbl stbl b⟩
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      queriesIn_guardQ tbl _ _
        ⟨queriesIn_isLeft_liftE I E tbl stbl l,
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl p)⟩
  | _, _, .foldrB _ l z f =>
      queriesIn_guardQ tbl _ _
        ⟨queriesIn_isLeft_liftE I E tbl stbl l,
         trivial,
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl z),
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl f)⟩
  | _, _, .tset m i a =>
      queriesIn_guardQ tbl _ _
        ⟨queriesIn_isLeft_liftE I E tbl stbl m,
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl i),
         queriesIn_renameM _ _ (queriesIn_isLeft_liftE I E tbl stbl a),
         trivial⟩

theorem qFree_castExpr {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    (tbl : OpQTbl O₀ T') {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Γ t₁) :
    qFree tbl (castExpr h e) = qFree tbl e :=
  AutoCompHaltedPrefixDynXCoreBase.qFree_castExpr tbl h e

private theorem liftRen_bridge_eq {S₀ : Sig} {Γ₁ Γ₂ : List (Ty S₀)} {u : Ty S₀}
    (f : ∀ {t}, Var Γ₁ t → Var Γ₂ t) :
    (fun ⦃_t⦄ (v : Var (u :: Γ₁) _t) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
    liftRen (fun ⦃_t⦄ v => f v) := by
  funext _ v; cases v <;> rfl

theorem renExpr_eq_rename {S₀ : Sig} {O₀ : Ops S₀} :
    ∀ {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
      (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O₀ Γ₁ t),
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr f e =
        Expr.renameM (fun ⦃_⦄ v => f v) e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .op _ a | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a
  | _, _, _, f, .not a | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a
  | _, _, _, f, .inr a | _, _, _, f, .some a | _, _, _, f, .len a | _, _, _, f, .tconst a => by
      simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
        Expr.renameM, renExpr_eq_rename f a]
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .appendL _ a b | _, _, _, f, .tget a b => by
      simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
        Expr.renameM, renExpr_eq_rename f a, renExpr_eq_rename f b]
  | _, _, _, f, .ite a b c | _, _, _, f, .tset a b c => by
      simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
        Expr.renameM, renExpr_eq_rename f a, renExpr_eq_rename f b, renExpr_eq_rename f c]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
      simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
        Expr.renameM, renExpr_eq_rename f a, renExpr_eq_rename _ b, liftRen_bridge_eq]
  | _, _, _, f, .caseOpt e n s => by
      simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
        Expr.renameM, renExpr_eq_rename f e, renExpr_eq_rename f n, renExpr_eq_rename _ s,
        liftRen_bridge_eq]
  | _, _, _, f, .caseSum e l r => by
      simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
        Expr.renameM, renExpr_eq_rename f e, renExpr_eq_rename _ l, renExpr_eq_rename _ r,
        liftRen_bridge_eq]
  | _, _, _, f, .foldrB _ l z g => by
      simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
        Expr.renameM, renExpr_eq_rename f l, renExpr_eq_rename f z, renExpr_eq_rename _ g,
        liftRen_bridge_eq]

theorem renComp_eq_renameM {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O₀ I₀ Γ₁ t) :
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c =
      Comp.renameM (fun ⦃_⦄ v => f v) c :=
  HaltedKindDrSimSOKD.renComp_eq_renameM f c

theorem reSampC_renameM {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (f : SampFn I₀) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (c : Comp O₀ I₀ Γ t)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      reSampC f (Comp.renameM ξ c) = Comp.renameM ξ (reSampC f c)
  | _, _, _, .ret _, _ | _, _, _, .sample _ _, _ | _, _, _, .query _ _, _ => rfl
  | _, _, _, .bind c k, ξ => by
      simp only [Comp.renameM, reSampC, reSampC_renameM f c ξ, reSampC_renameM f k (liftRen ξ)]
  | _, _, _, .ite _ c d, ξ => by
      simp only [Comp.renameM, reSampC, reSampC_renameM f c ξ, reSampC_renameM f d ξ]
  | _, _, _, .caseOpt _ n s, ξ => by
      simp only [Comp.renameM, reSampC, reSampC_renameM f n ξ, reSampC_renameM f s (liftRen ξ)]
  | _, _, _, .caseSum _ l r, ξ => by
      simp only [Comp.renameM, reSampC, reSampC_renameM f l (liftRen ξ),
        reSampC_renameM f r (liftRen ξ)]
  | _, _, _, .iter _ _ b, ξ | _, _, _, .findM _ _ b, ξ | _, _, _, .anyM _ _ b, ξ
  | _, _, _, .mapM _ _ b, ξ | _, _, _, .consumeFirstM _ _ b _, ξ => by
      simp only [Comp.renameM, reSampC, reSampC_renameM f b (liftRen ξ)]
  | _, _, _, .foldM _ _ _ g, ξ => by
      simp only [Comp.renameM, reSampC, reSampC_renameM f g (liftRen (liftRen ξ))]

private theorem qFree_rename {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    (tbl : OpQTbl O₀ T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O₀ Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      qFree tbl (Expr.renameM ξ e) = qFree tbl e
  | _, _, _, .var _, _ | _, _, _, .unit, _ | _, _, _, .bool _, _ | _, _, _, .nat _, _
  | _, _, _, .none, _ | _, _, _, .nil, _ => rfl
  | _, _, _, .op _ a, ξ => by simp only [Expr.renameM, qFree, qFree_rename tbl a ξ]
  | _, _, _, .mulK _ a, ξ | _, _, _, .divK _ a, ξ | _, _, _, .modK _ a, ξ | _, _, _, .not a, ξ
  | _, _, _, .fst a, ξ | _, _, _, .snd a, ξ | _, _, _, .inl a, ξ | _, _, _, .inr a, ξ
  | _, _, _, .some a, ξ | _, _, _, .len a, ξ | _, _, _, .tconst a, ξ =>
      qFree_rename tbl a ξ
  | _, _, _, .add a b, ξ | _, _, _, .sub a b, ξ | _, _, _, .lt a b, ξ | _, _, _, .eqN a b, ξ
  | _, _, _, .and a b, ξ | _, _, _, .pair a b, ξ | _, _, _, .cons a b, ξ | _, _, _, .take a b, ξ
  | _, _, _, .appendL _ a b, ξ | _, _, _, .tget a b, ξ => by
      simp only [Expr.renameM, qFree, qFree_rename tbl a ξ, qFree_rename tbl b ξ]
  | _, _, _, .letE a b, ξ | _, _, _, .findB _ a b, ξ | _, _, _, .anyB _ a b, ξ
  | _, _, _, .mapB _ a b, ξ => by
      simp only [Expr.renameM, qFree, qFree_rename tbl a ξ, qFree_rename tbl b (liftRen ξ)]
  | _, _, _, .ite a b c, ξ | _, _, _, .tset a b c, ξ => by
      simp only [Expr.renameM, qFree, qFree_rename tbl a ξ, qFree_rename tbl b ξ,
        qFree_rename tbl c ξ]
  | _, _, _, .caseOpt a b c, ξ => by
      simp only [Expr.renameM, qFree, qFree_rename tbl a ξ, qFree_rename tbl b ξ,
        qFree_rename tbl c (liftRen ξ)]
  | _, _, _, .caseSum a b c, ξ => by
      simp only [Expr.renameM, qFree, qFree_rename tbl a ξ, qFree_rename tbl b (liftRen ξ),
        qFree_rename tbl c (liftRen ξ)]
  | _, _, _, .foldrB _ a b c, ξ => by
      simp only [Expr.renameM, qFree, qFree_rename tbl a ξ, qFree_rename tbl b ξ,
        qFree_rename tbl c (liftRen (liftRen ξ))]

set_option linter.unusedSimpArgs false in
private theorem expr_renameM_comp {S₀ : Sig} {O₀ : Ops S₀} :
    ∀ {Γ Δ Θ : List (Ty S₀)} {t : Ty S₀} (e : Expr O₀ Γ t)
      (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u),
      Expr.renameM ξ₂ (Expr.renameM ξ₁ e) = Expr.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) e := by
  have hLR : ∀ {Γ Δ Θ : List (Ty S₀)} {a : Ty S₀}
      (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u),
      (fun ⦃u⦄ (v : Var (a :: Γ) u) => liftRen ξ₂ (liftRen ξ₁ v)) =
        liftRen (fun ⦃u⦄ v => ξ₂ (ξ₁ v)) := by
    intro _ _ _ _ _ _; funext _ v; cases v <;> rfl
  intro Γ Δ Θ t e
  induction e generalizing Δ Θ <;> intro ξ₁ ξ₂ <;> simp [Expr.renameM, hLR, *]

set_option linter.unusedSimpArgs false in
private theorem renameM_comp {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} :
    ∀ {Γ Δ Θ : List (Ty S₀)} {t : Ty S₀} (c : Comp O₀ I₀ Γ t)
      (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u),
      Comp.renameM ξ₂ (Comp.renameM ξ₁ c) = Comp.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) c := by
  have hLR : ∀ {Γ Δ Θ : List (Ty S₀)} {a : Ty S₀}
      (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u),
      (fun ⦃u⦄ (v : Var (a :: Γ) u) => liftRen ξ₂ (liftRen ξ₁ v)) =
        liftRen (fun ⦃u⦄ v => ξ₂ (ξ₁ v)) := by
    intro _ _ _ _ _ _; funext _ v; cases v <;> rfl
  intro Γ Δ Θ t c
  induction c generalizing Δ Θ <;> intro ξ₁ ξ₂ <;> simp [Comp.renameM, expr_renameM_comp, hLR, *]

private theorem guardQ_rename {S₀ : Sig} {O₀ : Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I₀ : Iface S₀ T} {E₀ : TEmbed T T'} (tbl : OpQTbl O₀ T')
    {stbl : SampQTbl I₀ T'} {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O₀ Γ t) (c : Comp O₀ (withOpQ I₀ E₀ tbl stbl) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    guardQ tbl (Expr.renameM ξ e) (Comp.renameM ξ c) =
      Comp.renameM ξ (guardQ tbl e c) := by
  unfold guardQ; rw [qFree_rename]
  by_cases h : qFree tbl e = true <;> simp [h, Comp.renameM]

private theorem liftE_rename {S₀ : Sig} {O₀ : Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I₀ : Iface S₀ T) (E₀ : TEmbed T T') (tbl : OpQTbl O₀ T')
    (stbl : SampQTbl I₀ T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O₀ Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftE I₀ E₀ tbl stbl (Expr.renameM ξ e) = Comp.renameM ξ (liftE I₀ E₀ tbl stbl e) := by
  have hPostE : ∀ {Γ Δ : List (Ty S₀)} {o : O₀.Op}
      (io : Computational.Proofs.ReductionDsl.OpQuery.OpQ O₀ T' o)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      Expr.renameM (liftRen (liftRen ξ)) (io.postE Γ) = io.postE Δ := by
    intro Γ Δ o io ξ
    unfold Computational.Proofs.ReductionDsl.OpQuery.OpQ.postE
    rw [expr_renameM_comp]
    congr 1; funext u v
    rcases v with _ | ⟨_ | v⟩
    · rfl
    · rfl
    · nomatch v
  have hLR1 : ∀ {Γ Δ : List (Ty S₀)} {a : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (fun ⦃u⦄ (v : Var Γ u) => liftRen ξ (Var.succ (u := a) v)) =
      (fun ⦃u⦄ v => Var.succ (u := a) (ξ v)) := by
    intro _ _ _ _; funext _ _; rfl
  have hLRWk2 : ∀ {Γ Δ : List (Ty S₀)} {a b : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (fun ⦃u⦄ (v : Var Γ u) => liftRen (liftRen ξ) (Var.succ (u := a) (Var.succ (u := b) v))) =
      (fun ⦃u⦄ v => Var.succ (u := a) (Var.succ (u := b) (ξ v))) := by
    intro _ _ _ _ _; funext _ _; rfl
  have hLR2 : ∀ {Γ Δ : List (Ty S₀)} {a b : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
        liftRen (liftRen ξ) (liftRen (fun ⦃_⦄ w => Var.succ (u := b) w) v)) =
      (fun ⦃u⦄ v => liftRen (fun ⦃_⦄ w => Var.succ (u := b) w) (liftRen ξ v)) := by
    intro _ _ _ _ _; funext _ v; cases v <;> rfl
  have hLR3 : ∀ {Γ Δ : List (Ty S₀)} {a b c d e : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (fun ⦃u⦄ (v : Var (a :: b :: Γ) u) =>
        liftRen (liftRen (fun ⦃_⦄ w =>
          Var.succ (u := c) (Var.succ (u := d) (Var.succ (u := e) w))))
          (liftRen (liftRen ξ) v)) =
      (fun ⦃u⦄ v =>
        liftRen (liftRen (liftRen (liftRen (liftRen ξ))))
          (liftRen (liftRen (fun ⦃_⦄ w =>
            Var.succ (u := c) (Var.succ (u := d) (Var.succ (u := e) w)))) v)) := by
    intro _ _ _ _ _ _ _ _; funext _ v; cases v with
    | zero => rfl
    | succ v1 => cases v1 <;> rfl
  intro Γ Δ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a ih =>
      intro ξ
      change (if h : (tbl o).isSome then
          Comp.bind (liftE I₀ E₀ tbl stbl (Expr.renameM ξ a))
            (.bind (.query (I := withOpQ I₀ E₀ tbl stbl) (.inl ⟨o, h⟩) (.var .zero))
              (.ret (((tbl o).get h).postE Δ)))
        else guardQ tbl (Expr.renameM ξ (.op o a))
          (.bind (liftE I₀ E₀ tbl stbl (Expr.renameM ξ a)) (.ret (.op o (.var .zero))))) =
        Comp.renameM ξ (if h : (tbl o).isSome then
          Comp.bind (liftE I₀ E₀ tbl stbl a)
            (.bind (.query (I := withOpQ I₀ E₀ tbl stbl) (.inl ⟨o, h⟩) (.var .zero))
              (.ret (((tbl o).get h).postE _)))
        else guardQ tbl (.op o a) (.bind (liftE I₀ E₀ tbl stbl a) (.ret (.op o (.var .zero)))))
      by_cases h : (tbl o).isSome = true
      · simp only [h, ↓reduceDIte, Comp.renameM, ih ξ]
        exact congrArg (Comp.bind _)
          (congrArg (Comp.bind (.query (I := withOpQ I₀ E₀ tbl stbl) (.inl ⟨o, h⟩) (.var .zero)))
            (congrArg Comp.ret (hPostE ((tbl o).get h) ξ).symm))
      · simp only [h, Bool.false_eq_true, ↓reduceDIte]
        refine (congrArg _ ?_).trans (guardQ_rename tbl _ _ ξ)
        simp only [Comp.renameM, ih ξ]; rfl
  | mulK n a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.mulK n a))) ?_).trans
        (guardQ_rename tbl (.mulK n a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | divK n a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.divK n a))) ?_).trans
        (guardQ_rename tbl (.divK n a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | modK n a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.modK n a))) ?_).trans
        (guardQ_rename tbl (.modK n a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | not a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.not a))) ?_).trans
        (guardQ_rename tbl (.not a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | fst a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.fst a))) ?_).trans
        (guardQ_rename tbl (.fst a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | snd a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.snd a))) ?_).trans
        (guardQ_rename tbl (.snd a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | inl a ih =>
      intro ξ
      by_cases h : qFree tbl a = true <;>
        simp only [Expr.renameM, liftRen, liftE, guardQ, qFree, qFree_rename, h, Bool.false_eq_true,
          ↓reduceIte, Comp.renameM, ih ξ]
  | inr a ih =>
      intro ξ
      by_cases h : qFree tbl a = true <;>
        simp only [Expr.renameM, liftRen, liftE, guardQ, qFree, qFree_rename, h, Bool.false_eq_true,
          ↓reduceIte, Comp.renameM, ih ξ]
  | some a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.some a))) ?_).trans
        (guardQ_rename tbl (.some a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | len a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.len a))) ?_).trans
        (guardQ_rename tbl (.len a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | tconst a ih =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.tconst a))) ?_).trans
        (guardQ_rename tbl (.tconst a) _ ξ); simp only [Comp.renameM, ih ξ]; rfl
  | add a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.add a b))) ?_).trans
        (guardQ_rename tbl (.add a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | sub a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.sub a b))) ?_).trans
        (guardQ_rename tbl (.sub a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | lt a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.lt a b))) ?_).trans
        (guardQ_rename tbl (.lt a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | eqN a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.eqN a b))) ?_).trans
        (guardQ_rename tbl (.eqN a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | and a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.and a b))) ?_).trans
        (guardQ_rename tbl (.and a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | pair a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.pair a b))) ?_).trans
        (guardQ_rename tbl (.pair a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | cons a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.cons a b))) ?_).trans
        (guardQ_rename tbl (.cons a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | take a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.take a b))) ?_).trans
        (guardQ_rename tbl (.take a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | appendL K a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.appendL K a b))) ?_).trans
        (guardQ_rename tbl (.appendL K a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | tget a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.tget a b))) ?_).trans
        (guardQ_rename tbl (.tget a b) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, renameM_comp, hLR1]; rfl
  | letE a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.letE a b))) ?_).trans
        (guardQ_rename tbl (.letE a b) _ ξ)
      simp only [Comp.renameM, iha ξ, ihb (liftRen ξ)]
  | ite a b c iha ihb ihc =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.ite a b c))) ?_).trans
        (guardQ_rename tbl (.ite a b c) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, ihc ξ, renameM_comp, hLR1]; rfl
  | tset a b c iha ihb ihc =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.tset a b c))) ?_).trans
        (guardQ_rename tbl (.tset a b c) _ ξ)
      simp only [Comp.renameM, Comp.wk1, Comp.wk2, iha ξ, ihb ξ, ihc ξ, renameM_comp,
        hLR1, hLRWk2]; rfl
  | caseOpt a b c iha ihb ihc =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.caseOpt a b c))) ?_).trans
        (guardQ_rename tbl (.caseOpt a b c) _ ξ)
      simp only [Comp.renameM, Comp.wk1, iha ξ, ihb ξ, ihc (liftRen ξ), renameM_comp,
        hLR1, hLR2]; rfl
  | caseSum a b c iha ihb ihc =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.caseSum a b c))) ?_).trans
        (guardQ_rename tbl (.caseSum a b c) _ ξ)
      simp only [Comp.renameM, iha ξ, ihb (liftRen ξ), ihc (liftRen ξ), renameM_comp, hLR2]; rfl
  | findB K a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.findB K a b))) ?_).trans
        (guardQ_rename tbl (.findB K a b) _ ξ)
      simp only [Comp.renameM, iha ξ, ihb (liftRen ξ), renameM_comp, hLR2]; rfl
  | anyB K a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.anyB K a b))) ?_).trans
        (guardQ_rename tbl (.anyB K a b) _ ξ)
      simp only [Comp.renameM, iha ξ, ihb (liftRen ξ), renameM_comp, hLR2]; rfl
  | mapB K a b iha ihb =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.mapB K a b))) ?_).trans
        (guardQ_rename tbl (.mapB K a b) _ ξ)
      simp only [Comp.renameM, iha ξ, ihb (liftRen ξ), renameM_comp, hLR2]; rfl
  | foldrB K a b c iha ihb ihc =>
      intro ξ; refine (congrArg (guardQ tbl (Expr.renameM ξ (.foldrB K a b c))) ?_).trans
        (guardQ_rename tbl (.foldrB K a b c) _ ξ)
      simp only [Comp.renameM, Comp.wk2, iha ξ, ihb ξ, ihc (liftRen (liftRen ξ)),
        renameM_comp, hLRWk2, hLR3]; rfl

theorem liftC_renameM {S₀ : Sig} {O₀ : Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I₀ : Iface S₀ T) (E₀ : TEmbed T T') (tbl : OpQTbl O₀ T')
    (stbl : SampQTbl I₀ T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (c : Comp O₀ I₀ Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftC I₀ E₀ tbl stbl (Comp.renameM ξ c) = Comp.renameM ξ (liftC I₀ E₀ tbl stbl c) := by
  have hLR1 : ∀ {Γ Δ : List (Ty S₀)} {a : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (fun ⦃u⦄ (v : Var Γ u) => liftRen ξ (Var.succ (u := a) v)) =
      (fun ⦃u⦄ v => Var.succ (u := a) (ξ v)) := by
    intro _ _ _ _; funext _ _; rfl
  have hLR2 : ∀ {Γ Δ : List (Ty S₀)} {a b : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
        liftRen (liftRen ξ) (liftRen (fun ⦃_⦄ w => Var.succ (u := b) w) v)) =
      (fun ⦃u⦄ v => liftRen (fun ⦃_⦄ w => Var.succ (u := b) w) (liftRen ξ v)) := by
    intro _ _ _ _ _; funext _ v; cases v <;> rfl
  have hLRCons : ∀ {Γ Δ : List (Ty S₀)} {a b c d : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
        liftRen (fun ⦃_⦄ w => Var.succ (u := b) (Var.succ (u := c) (Var.succ (u := d) w)))
          (liftRen ξ v)) =
      (fun ⦃u⦄ v =>
        liftRen (liftRen (liftRen (liftRen ξ)))
          (liftRen (fun ⦃_⦄ w => Var.succ (u := b) (Var.succ (u := c) (Var.succ (u := d) w))) v)) := by
    intro _ _ _ _ _ _ _; funext _ v; cases v <;> rfl
  have hLRFold : ∀ {Γ Δ : List (Ty S₀)} {a b c d : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (fun ⦃u⦄ (v : Var (a :: b :: Γ) u) =>
        liftRen (liftRen (fun ⦃_⦄ w => Var.succ (u := c) (Var.succ (u := d) w)))
          (liftRen (liftRen ξ) v)) =
      (fun ⦃u⦄ v =>
        liftRen (liftRen (liftRen (liftRen ξ)))
          (liftRen (liftRen (fun ⦃_⦄ w => Var.succ (u := c) (Var.succ (u := d) w))) v)) := by
    intro _ _ _ _ _ _ _; funext _ v; cases v with
    | zero => rfl
    | succ v1 => cases v1 <;> rfl
  intro Γ Δ t c
  induction c generalizing Δ with
  | ret e => intro ξ; exact liftE_rename I₀ E₀ tbl stbl e ξ
  | bind c k ihc ihk =>
      intro ξ; simp only [Comp.renameM, liftC, ihc ξ, ihk (liftRen ξ)]
  | ite b c d ihc ihd =>
      intro ξ
      dsimp only [Comp.renameM, liftC]
      rw [qFree_rename]
      split_ifs
      · simp only [Comp.renameM, ihc ξ, ihd ξ]
      · simp only [Comp.renameM, Comp.wk1, liftE_rename, ihc ξ, ihd ξ, renameM_comp, hLR1,
          Expr.renameM]; rfl
  | caseOpt e n s ihn ihs =>
      intro ξ
      dsimp only [Comp.renameM, liftC]
      rw [qFree_rename]
      split_ifs
      · simp only [Comp.renameM, ihn ξ, ihs (liftRen ξ)]
      · simp only [Comp.renameM, Comp.wk1, liftE_rename, ihn ξ, ihs (liftRen ξ), renameM_comp,
          hLR1, hLR2, Expr.renameM]; rfl
  | caseSum e l r ihl ihr =>
      intro ξ
      dsimp only [Comp.renameM, liftC]
      rw [qFree_rename]
      split_ifs
      · simp only [Comp.renameM, ihl (liftRen ξ), ihr (liftRen ξ)]
      · simp only [Comp.renameM, liftE_rename, ihl (liftRen ξ), ihr (liftRen ξ), renameM_comp,
          hLR2, Expr.renameM]; rfl
  | sample s e =>
      intro ξ
      dsimp only [Comp.renameM, liftC]
      rw [qFree_rename]
      by_cases hs : (stbl s).isSome = true <;> by_cases hqf : qFree tbl e = true
      · simp only [hs, hqf, ↓reduceDIte, ↓reduceIte, Comp.renameM]; rfl
      · simp only [hs, hqf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.renameM,
          liftE_rename]; rfl
      · simp only [hs, hqf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.renameM]; rfl
      · simp only [hs, hqf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.renameM,
          liftE_rename]; rfl
  | query g e =>
      intro ξ
      dsimp only [Comp.renameM, liftC]
      rw [qFree_rename]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte, Comp.renameM]; rfl
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte, Comp.renameM, liftE_rename]; rfl
  | iter _ e b ih | findM _ e b ih | anyM _ e b ih | mapM _ e b ih =>
      intro ξ
      dsimp only [Comp.renameM, liftC]
      rw [qFree_rename]
      split_ifs
      · simp only [Comp.renameM, ih (liftRen ξ)]
      · simp only [Comp.renameM, liftE_rename, ih (liftRen ξ), renameM_comp, hLR2, Expr.renameM]
        rfl
  | consumeFirstM _ l p mk ih =>
      intro ξ
      dsimp only [Comp.renameM, liftC]
      rw [qFree_rename, qFree_rename]
      split_ifs
      · simp only [Comp.renameM, ih (liftRen ξ)]
      · simp only [Comp.renameM, liftE_rename, ih (liftRen ξ), renameM_comp, hLR2, hLRCons,
          Expr.renameM]; rfl
  | foldM _ l z g ih =>
      intro ξ
      dsimp only [Comp.renameM, liftC]
      rw [qFree_rename, qFree_rename]
      split_ifs
      · simp only [Comp.renameM, ih (liftRen (liftRen ξ))]
      · simp only [Comp.renameM, Comp.wk1, liftE_rename, ih (liftRen (liftRen ξ)), renameM_comp,
          hLR1, hLRFold, Expr.renameM]; rfl

/-! ## §0. `AnsPred` Monotonicity (`gsupp` Covariance & `compFitsW` Contravariance on `QueriesIn`) -/

private theorem mem_gsupp_pure_self {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

private theorem mem_gsupp_bind_iff {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (f : α → OracleComp (unifSpec + wireSpec I) β) (y : β) :
    y ∈ gsupp I A (oa >>= f) ↔ ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (f x) := by
  refine ⟨mem_gsupp_bind, ?_⟩
  rintro ⟨x, hx, hy⟩
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, hy⟩

private theorem gsupp_coins_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A₁ A₂ : AnsPred I) {α : Type} (p : ProbComp α) :
    ∀ y ∈ gsupp I A₁ (simulateQ (wireCoins I) p), y ∈ gsupp I A₂ (simulateQ (wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro y hy
      rw [simulateQ_pure] at hy ⊢
      cases mem_gsupp_pure hy
      exact mem_gsupp_pure_self A₂ a
  | query_bind t mx ih =>
      intro y hy
      rw [simulateQ_query_bind] at hy ⊢
      obtain ⟨u, hu, hy'⟩ := (mem_gsupp_bind_iff A₁ _ _ y).1 hy
      refine (mem_gsupp_bind_iff A₂ _ _ y).2 ⟨u, ?_, ih u y hy'⟩
      change some u ∈ support (simulateQ (ansGuard I A₁)
        (query (spec := unifSpec + wireSpec I) (.inl (OracleSpec.query t).input))).run at hu
      change some u ∈ support (simulateQ (ansGuard I A₂)
        (query (spec := unifSpec + wireSpec I) (.inl (OracleSpec.query t).input))).run
      rw [simulateQ_HasQuery_query] at hu ⊢
      exact hu

private theorem gsupp_query_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} {g : I.Tag} {x : (I.dom g).denote}
    (hSub : ∀ y, A₁ g x y → A₂ g x y) :
    ∀ y ∈ gsupp I A₁ (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩)),
      y ∈ gsupp I A₂ (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩)) := by
  classical
  intro y hy
  have hy2 : A₂ g x y := hSub y (gsupp_query_inr_subset A₁ g x hy)
  show (some y : Option ((unifSpec + wireSpec I).Range (.inr ⟨g, x⟩))) ∈
    support (simulateQ (ansGuard I A₂)
      (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩))).run
  rw [simulateQ_HasQuery_query]
  simp only [ansGuard, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
    Option.elim_some, mem_support_bind_iff]
  refine ⟨y, mem_support_query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) y, ?_⟩
  rw [ite_eq_left hy2]; simp [OptionT.run_pure]

private theorem gsupp_iterM_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} {α : Type} {f : α → OracleComp (unifSpec + wireSpec I) α}
    (hf : ∀ a y, y ∈ gsupp I A₁ (f a) → y ∈ gsupp I A₂ (f a)) :
    ∀ (n : ℕ) (a y : α), y ∈ gsupp I A₁ (iterM f n a) → y ∈ gsupp I A₂ (iterM f n a)
  | 0, a, y, hy => by
      cases mem_gsupp_pure hy
      exact mem_gsupp_pure_self A₂ a
  | n + 1, a, y, hy => by
      simp only [iterM] at hy ⊢
      obtain ⟨a', ha', hy'⟩ := (mem_gsupp_bind_iff A₁ _ _ y).1 hy
      exact (mem_gsupp_bind_iff A₂ _ _ y).2 ⟨a', hf a a' ha', gsupp_iterM_mono hf n a' y hy'⟩

private theorem gsupp_findML_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool} {l : List α}
    (hp : ∀ x ∈ l, ∀ b ∈ gsupp I A₁ (p x), b ∈ gsupp I A₂ (p x)) :
    ∀ y ∈ gsupp I A₁ (findML p l), y ∈ gsupp I A₂ (findML p l) := by
  induction l with
  | nil =>
      intro y hy; cases mem_gsupp_pure hy
      exact mem_gsupp_pure_self A₂ none
  | cons x xs ih =>
      intro y hy
      simp only [findML] at hy ⊢
      obtain ⟨b, hb, hy'⟩ := (mem_gsupp_bind_iff A₁ _ _ y).1 hy
      refine (mem_gsupp_bind_iff A₂ _ _ y).2 ⟨b, hp x List.mem_cons_self b hb, ?_⟩
      cases b
      · exact ih (fun z hz => hp z (List.mem_cons_of_mem x hz)) y hy'
      · cases mem_gsupp_pure hy'
        exact mem_gsupp_pure_self A₂ (some x)

private theorem gsupp_anyML_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool} {l : List α}
    (hp : ∀ x ∈ l, ∀ b ∈ gsupp I A₁ (p x), b ∈ gsupp I A₂ (p x)) :
    ∀ y ∈ gsupp I A₁ (anyML p l), y ∈ gsupp I A₂ (anyML p l) := by
  induction l with
  | nil =>
      intro y hy; cases mem_gsupp_pure hy
      exact mem_gsupp_pure_self A₂ false
  | cons x xs ih =>
      intro y hy
      simp only [anyML] at hy ⊢
      obtain ⟨b, hb, hy'⟩ := (mem_gsupp_bind_iff A₁ _ _ y).1 hy
      refine (mem_gsupp_bind_iff A₂ _ _ y).2 ⟨b, hp x List.mem_cons_self b hb, ?_⟩
      cases b
      · exact ih (fun z hz => hp z (List.mem_cons_of_mem x hz)) y hy'
      · cases mem_gsupp_pure hy'
        exact mem_gsupp_pure_self A₂ true

private theorem gsupp_mapML_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} {α β : Type} {f : α → OracleComp (unifSpec + wireSpec I) β} {l : List α}
    (hf : ∀ x ∈ l, ∀ b ∈ gsupp I A₁ (f x), b ∈ gsupp I A₂ (f x)) :
    ∀ ys ∈ gsupp I A₁ (mapML f l), ys ∈ gsupp I A₂ (mapML f l) := by
  induction l with
  | nil =>
      intro ys hys; cases mem_gsupp_pure hys
      exact mem_gsupp_pure_self A₂ []
  | cons x xs ih =>
      intro ys hys
      simp only [mapML] at hys ⊢
      obtain ⟨b, hb, hys'⟩ := (mem_gsupp_bind_iff A₁ _ _ ys).1 hys
      obtain ⟨bs, hbs, hys''⟩ := (mem_gsupp_bind_iff A₁ _ _ ys).1 hys'
      cases mem_gsupp_pure hys''
      refine (mem_gsupp_bind_iff A₂ _ _ (b :: bs)).2 ⟨b, hf x List.mem_cons_self b hb, ?_⟩
      refine (mem_gsupp_bind_iff A₂ _ _ (b :: bs)).2
        ⟨bs, ih (fun z hz => hf z (List.mem_cons_of_mem x hz)) bs hbs, ?_⟩
      exact mem_gsupp_pure_self A₂ (b :: bs)

private theorem gsupp_consumeFirstML_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool} {mk : α → α}
    {l : List α}
    (hp : ∀ x ∈ l, ∀ b ∈ gsupp I A₁ (p x), b ∈ gsupp I A₂ (p x)) :
    ∀ y ∈ gsupp I A₁ (consumeFirstML p mk l), y ∈ gsupp I A₂ (consumeFirstML p mk l) := by
  induction l with
  | nil =>
      intro y hy; cases mem_gsupp_pure hy
      exact mem_gsupp_pure_self A₂ (false, [])
  | cons x xs ih =>
      intro y hy
      simp only [consumeFirstML] at hy ⊢
      obtain ⟨b, hb, hy'⟩ := (mem_gsupp_bind_iff A₁ _ _ y).1 hy
      refine (mem_gsupp_bind_iff A₂ _ _ y).2 ⟨b, hp x List.mem_cons_self b hb, ?_⟩
      cases b
      · obtain ⟨r, hr, hy''⟩ := (mem_gsupp_bind_iff A₁ _ _ y).1 hy'
        cases mem_gsupp_pure hy''
        refine (mem_gsupp_bind_iff A₂ _ _ (r.1, x :: r.2)).2
          ⟨r, ih (fun z hz => hp z (List.mem_cons_of_mem x hz)) r hr, ?_⟩
        exact mem_gsupp_pure_self A₂ (r.1, x :: r.2)
      · cases mem_gsupp_pure hy'
        exact mem_gsupp_pure_self A₂ (true, mk x :: xs)

private theorem gsupp_foldML_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} {α β : Type} {f : α → β → OracleComp (unifSpec + wireSpec I) β} {l : List α}
    (hf : ∀ x ∈ l, ∀ acc y, y ∈ gsupp I A₁ (f x acc) → y ∈ gsupp I A₂ (f x acc)) :
    ∀ (acc y : β), y ∈ gsupp I A₁ (foldML f acc l) → y ∈ gsupp I A₂ (foldML f acc l) := by
  induction l with
  | nil =>
      intro acc y hy; cases mem_gsupp_pure hy
      exact mem_gsupp_pure_self A₂ acc
  | cons x xs ih =>
      intro acc y hy
      simp only [foldML] at hy ⊢
      obtain ⟨acc', hacc', hy'⟩ := (mem_gsupp_bind_iff A₁ _ _ y).1 hy
      exact (mem_gsupp_bind_iff A₂ _ _ y).2
        ⟨acc', hf x List.mem_cons_self acc acc' hacc',
          ih (fun z hz => hf z (List.mem_cons_of_mem x hz)) acc' y hy'⟩

/-- Covariance of `gsupp` along `A₁ ≤ A₂` restricted to tags in `QueriesIn U c`. -/
theorem gsupp_mono_on_queriesIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} {A₁ A₂ : AnsPred I}
    (hSub : ∀ g, U g → ∀ x y, A₁ g x y → A₂ g x y) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      QueriesIn U c → ∀ (ρ : Env Γ) (y : t.denote),
        y ∈ gsupp I A₁ (wireEval c ρ) → y ∈ gsupp I A₂ (wireEval c ρ)
  | _, _, .ret e, _, ρ, y, hy => by
      dsimp only [wireEval] at hy ⊢
      cases mem_gsupp_pure hy
      exact mem_gsupp_pure_self A₂ (e.eval ρ)
  | _, _, .sample _ _, _, _, y, hy => gsupp_coins_mono A₁ A₂ _ y hy
  | _, _, .query g _, hg, _, y, hy => gsupp_query_mono (hSub g hg _) y hy
  | _, _, .bind c k, hq, ρ, y, hy => by
      dsimp only [wireEval] at hy ⊢
      obtain ⟨x, hx, hy'⟩ := (mem_gsupp_bind_iff A₁ _ _ y).1 hy
      exact (mem_gsupp_bind_iff A₂ _ _ y).2
        ⟨x, gsupp_mono_on_queriesIn hSub c hq.1 ρ x hx,
          gsupp_mono_on_queriesIn hSub k hq.2 (.cons x ρ) y hy'⟩
  | _, _, .ite _ c d, hq, ρ, y, hy => by
      dsimp only [wireEval] at hy ⊢
      split_ifs at hy ⊢
      · exact gsupp_mono_on_queriesIn hSub c hq.1 ρ y hy
      · exact gsupp_mono_on_queriesIn hSub d hq.2 ρ y hy
  | _, _, .caseOpt e n s, hq, ρ, y, hy => by
      dsimp only [wireEval] at hy ⊢
      cases hx : e.eval ρ <;> simp only [hx] at hy ⊢
      · exact gsupp_mono_on_queriesIn hSub n hq.1 ρ y hy
      · exact gsupp_mono_on_queriesIn hSub s hq.2 (.cons _ ρ) y hy
  | _, _, .caseSum e l r, hq, ρ, y, hy => by
      dsimp only [wireEval] at hy ⊢
      cases hx : e.eval ρ <;> simp only [hx] at hy ⊢
      · exact gsupp_mono_on_queriesIn hSub l hq.1 (.cons _ ρ) y hy
      · exact gsupp_mono_on_queriesIn hSub r hq.2 (.cons _ ρ) y hy
  | _, _, .iter n e body, hb, ρ, y, hy =>
      gsupp_iterM_mono (fun a => gsupp_mono_on_queriesIn hSub body hb (.cons a ρ)) n (e.eval ρ) y hy
  | _, _, .findM _ _ p, hp, ρ, y, hy =>
      gsupp_findML_mono (fun x _ => gsupp_mono_on_queriesIn hSub p hp (.cons x ρ)) y hy
  | _, _, .anyM _ _ p, hp, ρ, y, hy =>
      gsupp_anyML_mono (fun x _ => gsupp_mono_on_queriesIn hSub p hp (.cons x ρ)) y hy
  | _, _, .mapM _ _ f, hf, ρ, y, hy =>
      gsupp_mapML_mono (fun x _ => gsupp_mono_on_queriesIn hSub f hf (.cons x ρ)) y hy
  | _, _, .consumeFirstM _ _ p _, hp, ρ, y, hy =>
      gsupp_consumeFirstML_mono (fun x _ => gsupp_mono_on_queriesIn hSub p hp (.cons x ρ)) y hy
  | _, _, .foldM _ _ z f, hf, ρ, y, hy =>
      gsupp_foldML_mono (fun x _ acc => gsupp_mono_on_queriesIn hSub f hf (.cons x (.cons acc ρ)))
        (z.eval ρ) y hy

/-- Contravariance of `compFitsW` along `A₁ ≤ A₂` restricted to tags in `QueriesIn U c`. -/
theorem compFitsW_anti_on_queriesIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    {U : I.Tag → Prop} {A₁ A₂ : AnsPred I}
    (hSub : ∀ g, U g → ∀ x y, A₁ g x y → A₂ g x y) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      QueriesIn U c → ∀ (ρ : Env Γ),
        compFitsW w enc A₂ c ρ → compFitsW w enc A₁ c ρ
  | _, _, .ret _, _, _, h => h
  | _, _, .sample _ _, _, _, h => h
  | _, _, .query g _, hg, _, h => ⟨h.1, fun y hy => h.2 y (hSub g hg _ y hy)⟩
  | _, _, .bind c k, hq, ρ, hf =>
      ⟨compFitsW_anti_on_queriesIn w enc hSub c hq.1 ρ hf.1,
        fun x hx =>
          let ⟨hvx, hfkx⟩ := hf.2 x (gsupp_mono_on_queriesIn hSub c hq.1 ρ x hx)
          ⟨hvx, compFitsW_anti_on_queriesIn w enc hSub k hq.2 (.cons x ρ) hfkx⟩⟩
  | _, _, .ite _ c d, hq, ρ, hf => by
      refine ⟨hf.1, ?_⟩
      have hbr := hf.2
      split_ifs at hbr ⊢
      · exact compFitsW_anti_on_queriesIn w enc hSub c hq.1 ρ hbr
      · exact compFitsW_anti_on_queriesIn w enc hSub d hq.2 ρ hbr
  | _, _, .caseOpt e n s, hq, ρ, hf =>
      ⟨hf.1, by
        have hbr := hf.2
        cases hx : e.eval ρ <;> rw [hx] at hbr
        · exact compFitsW_anti_on_queriesIn w enc hSub n hq.1 ρ hbr
        · exact compFitsW_anti_on_queriesIn w enc hSub s hq.2 (.cons _ ρ) hbr⟩
  | _, _, .caseSum e l r, hq, ρ, hf =>
      ⟨hf.1, by
        have hbr := hf.2
        cases hx : e.eval ρ <;> rw [hx] at hbr
        · exact compFitsW_anti_on_queriesIn w enc hSub l hq.1 (.cons _ ρ) hbr
        · exact compFitsW_anti_on_queriesIn w enc hSub r hq.2 (.cons _ ρ) hbr⟩
  | _, _, .iter _ e body, hb, ρ, hf =>
      ⟨hf.1, hf.2.1, fun j hj a ha =>
        let ha₂ := gsupp_iterM_mono (fun s => gsupp_mono_on_queriesIn hSub body hb (.cons s ρ))
          j (e.eval ρ) a ha
        let ⟨hva, hfb⟩ := hf.2.2 j hj a ha₂
        ⟨hva, compFitsW_anti_on_queriesIn w enc hSub body hb (.cons a ρ) hfb⟩⟩
  | _, _, .findM _ _ p, hp, ρ, hf =>
      ⟨hf.1, hf.2.1, fun x hx => compFitsW_anti_on_queriesIn w enc hSub p hp (.cons x ρ) (hf.2.2 x hx)⟩
  | _, _, .anyM _ _ p, hp, ρ, hf =>
      ⟨hf.1, hf.2.1, fun x hx => compFitsW_anti_on_queriesIn w enc hSub p hp (.cons x ρ) (hf.2.2 x hx)⟩
  | _, _, .mapM _ _ f, hf', ρ, hf =>
      ⟨hf.1, hf.2.1, fun x hx => compFitsW_anti_on_queriesIn w enc hSub f hf' (.cons x ρ) (hf.2.2 x hx)⟩
  | _, _, .consumeFirstM _ _ p _, hp, ρ, hf =>
      ⟨hf.1, hf.2.1, fun x hx =>
        ⟨compFitsW_anti_on_queriesIn w enc hSub p hp (.cons x ρ) (hf.2.2 x hx).1, (hf.2.2 x hx).2⟩⟩
  | _, _, .foldM _ _ z f, hf', ρ, hf =>
      ⟨hf.1, hf.2.1, hf.2.2.1, fun j hj x hx acc hacc =>
        let hacc₂ := gsupp_foldML_mono
          (fun s _ b => gsupp_mono_on_queriesIn hSub f hf' (.cons s (.cons b ρ)))
          (z.eval ρ) acc hacc
        let ⟨hva, hff⟩ := hf.2.2.2 j hj x hx acc hacc₂
        ⟨hva, compFitsW_anti_on_queriesIn w enc hSub f hf' (.cons x (.cons acc ρ)) hff⟩⟩

/-- Active tags emitted by `liftC ... (noStbl _)` inside `prefixLiftIface`: only `.inl (.inl _)`
(`MPrimG` tabled ops) and `.inl (.inr (.inr _))` (`SessG` session queries). -/
@[expose] def PrefixLiftActiveTag {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} :
    (prefixLiftIface ℓ Pt MP w hw0).Tag → Prop
  | .inl (.inl _) => True
  | .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr _)) => True
  | .inr _ => False

private theorem queriesIn_noStbl_liftE {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    QueriesIn (fun g : (withOpQ I₀ E tbl (noStbl I₀)).Tag =>
      match g with | .inl _ => True | .inr (.inl _) => False | .inr (.inr _) => True)
      (liftE I₀ E tbl (noStbl I₀) e) := by
  have hL := queriesIn_isLeft_liftE I₀ E tbl (noStbl I₀) e
  exact QueriesIn.mono (by rintro (_ | (_ | _)) h <;> [trivial; cases h; trivial]) _ hL

private theorem queriesIn_noStbl_liftC {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I₀ Γ t),
      QueriesIn (fun g : (withOpQ I₀ E tbl (noStbl I₀)).Tag =>
        match g with | .inl _ => True | .inr (.inl _) => False | .inr (.inr _) => True)
        (liftC I₀ E tbl (noStbl I₀) c)
  | _, _, .ret e => queriesIn_noStbl_liftE I₀ E tbl e
  | _, _, .bind c k => ⟨queriesIn_noStbl_liftC I₀ E tbl c, queriesIn_noStbl_liftC I₀ E tbl k⟩
  | _, _, .ite b c d => by
      dsimp only [liftC]; split_ifs
      · exact ⟨queriesIn_noStbl_liftC I₀ E tbl c, queriesIn_noStbl_liftC I₀ E tbl d⟩
      · exact ⟨queriesIn_noStbl_liftE I₀ E tbl b,
          queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl c),
          queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl d)⟩
  | _, _, .caseOpt e n s => by
      dsimp only [liftC]; split_ifs
      · exact ⟨queriesIn_noStbl_liftC I₀ E tbl n, queriesIn_noStbl_liftC I₀ E tbl s⟩
      · exact ⟨queriesIn_noStbl_liftE I₀ E tbl e,
          queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl n),
          queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl s)⟩
  | _, _, .caseSum e l r => by
      dsimp only [liftC]; split_ifs
      · exact ⟨queriesIn_noStbl_liftC I₀ E tbl l, queriesIn_noStbl_liftC I₀ E tbl r⟩
      · exact ⟨queriesIn_noStbl_liftE I₀ E tbl e,
          queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl l),
          queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl r)⟩
  | _, _, .sample _ e => by
      dsimp only [liftC, noStbl, Option.isSome, guardQ]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte, QueriesIn]
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨queriesIn_noStbl_liftE I₀ E tbl e, trivial⟩
  | _, _, .query _ e => by
      dsimp only [liftC, guardQ]
      by_cases hqf : qFree tbl e = true
      · simp only [hqf, ↓reduceIte, QueriesIn]
      · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨queriesIn_noStbl_liftE I₀ E tbl e, trivial⟩
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftC]; split_ifs
      · exact queriesIn_noStbl_liftC I₀ E tbl b
      · exact ⟨queriesIn_noStbl_liftE I₀ E tbl e,
          queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl b)⟩
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftC]; split_ifs
      · exact queriesIn_noStbl_liftC I₀ E tbl p
      · exact ⟨queriesIn_noStbl_liftE I₀ E tbl l,
          ⟨queriesIn_renameM _ _ (queriesIn_noStbl_liftE I₀ E tbl mk), trivial⟩,
          ⟨trivial, queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl p)⟩,
          trivial⟩
  | _, _, .foldM _ l z f => by
      dsimp only [liftC]; split_ifs
      · exact queriesIn_noStbl_liftC I₀ E tbl f
      · exact ⟨queriesIn_noStbl_liftE I₀ E tbl l,
          queriesIn_renameM _ _ (queriesIn_noStbl_liftE I₀ E tbl z),
          queriesIn_renameM _ _ (queriesIn_noStbl_liftC I₀ E tbl f)⟩

theorem queriesIn_prefixLiftActiveTag_inlR {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c₀ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t) :
    QueriesIn (PrefixLiftActiveTag (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw0 := hw0))
      (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c₀))) :=
  QueriesIn.mono (by rintro (⟨_ | (_ | _)⟩ | _) h <;> exact h) _
    (queriesIn_inlR (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)))
      (e2eRest ℓ Pt (SessG ℓ)) _
      (queriesIn_noStbl_liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c₀)))
/-! ### 3.0 `exprUnInl` / `compUnInl` Equivalence for `exprFitsW` and `compFitsW` -/

theorem exprFitsW_exprUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} (w : ℕ)
    (enc : (b : S₀.Base) → S₀.den b → List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t)
    (h : ExprOps IsInlOp e) (ρ : Env Γ) :
    exprFitsW w enc (exprUnInl e h) ρ ↔ exprFitsW w enc e ρ :=
  HaltedKindPureSubprogsSOKDKi.exprFitsW_exprUnInl e h ρ

theorem compFitsW_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp c) (ρ : Env Γ),
      compFitsW w enc A (compUnInl c h) ρ ↔ compFitsW w enc A c ρ
  | _, _, .ret e, h, ρ => exprFitsW_exprUnInl w enc e h ρ
  | _, _, .sample _ e, h, ρ => by
      simp only [compUnInl, compFitsW, exprUnInl_eval e h ρ, exprFitsW_exprUnInl w enc e h ρ]
  | _, _, .query _ e, h, ρ => by
      simp only [compUnInl, compFitsW, exprUnInl_eval e h ρ, exprFitsW_exprUnInl w enc e h ρ]
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, compFitsW, wireEval_compUnInl c h.1 ρ,
        compFitsW_compUnInl w enc A c h.1 ρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        and_congr_right fun _ => compFitsW_compUnInl w enc A k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, compFitsW, exprUnInl_eval b h.1 ρ, exprFitsW_exprUnInl w enc b h.1 ρ]
      cases b.eval ρ <;>
        simp [compFitsW_compUnInl w enc A c h.2.1 ρ, compFitsW_compUnInl w enc A d h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, compFitsW, exprUnInl_eval e h.1 ρ, exprFitsW_exprUnInl w enc e h.1 ρ]
      cases e.eval ρ with
      | none => simp [compFitsW_compUnInl w enc A n h.2.1 ρ]
      | some x => simp [compFitsW_compUnInl w enc A s h.2.2 (.cons x ρ)]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, compFitsW, exprUnInl_eval e h.1 ρ, exprFitsW_exprUnInl w enc e h.1 ρ]
      cases e.eval ρ with
      | inl x => simp [compFitsW_compUnInl w enc A l h.2.1 (.cons x ρ)]
      | inr y => simp [compFitsW_compUnInl w enc A r h.2.2 (.cons y ρ)]
  | _, _, .iter _ e body, h, ρ => by
      have hb : (fun a => wireEval (compUnInl body h.2) (.cons a ρ)) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_compUnInl body h.2 (.cons a ρ)
      simp only [compUnInl, compFitsW, exprUnInl_eval e h.1 ρ, exprFitsW_exprUnInl w enc e h.1 ρ, hb]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun _ _ =>
        forall₂_congr fun a _ => and_congr_right fun _ =>
          compFitsW_compUnInl w enc A body h.2 (.cons a ρ)
  | _, _, .findM _ l p, h, ρ | _, _, .anyM _ l p, h, ρ | _, _, .mapM _ l p, h, ρ => by
      simp only [compUnInl, compFitsW, exprUnInl_eval l h.1 ρ, exprFitsW_exprUnInl w enc l h.1 ρ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        compFitsW_compUnInl w enc A p h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
      simp only [compUnInl, compFitsW, exprUnInl_eval l h.1 ρ, exprFitsW_exprUnInl w enc l h.1 ρ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        and_congr (compFitsW_compUnInl w enc A p h.2.1 (.cons x ρ))
          (exprFitsW_exprUnInl w enc mk h.2.2 (.cons x ρ))
  | _, _, .foldM _ l z f, h, ρ => by
      have hf : (fun x acc => wireEval (compUnInl f h.2.2) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_compUnInl f h.2.2 (.cons x (.cons acc ρ))
      simp only [compUnInl, compFitsW, exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ,
        exprFitsW_exprUnInl w enc l h.1 ρ, exprFitsW_exprUnInl w enc z h.2.1 ρ, hf]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
          forall₂_congr fun acc _ => and_congr_right fun _ =>
            compFitsW_compUnInl w enc A f h.2.2 (.cons x (.cons acc ρ))

/-! ### 3.1 Wide-Window `GhostSnapWFW`, `SatG` (`2 ^ 20` Offset), and `e2ePureHooksG` (`64 ≤ w ≤ 192`) -/

theorem ghostSnapWFW_mono_ep {E₁ E₂ : ℕ} (hE : E₁ ≤ E₂) {g : GhostState Bytes}
    (hg : GhostSnapWFW E₁ g) : GhostSnapWFW E₂ g :=
  ⟨hg.1, hg.2.1.trans hE, fun ep hm => (hg.2.2.1 ep hm).trans hE, hg.2.2.2.1, hg.2.2.2.2⟩

/-- Shape of `ghostPartsT` produced by `ghostSplitEval` on any `GhostSnapWFW E` state. -/
@[expose] def ghostPartsShpOf {ℓ : ℕ} {Pt : Type} (E : ℕ) :
    Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  ghostSnapPartsShpW E

theorem ghostWFAt_sat_parts {ℓ E : ℕ} {Pt : Type} [BitCodec Pt]
    {g : GhostState Bytes} (hg : GhostSnapWFW E g) :
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostPartsShpOf E) (ghostSplitEval g) :=
  ghostSnapWFW_sat_parts hg

theorem sum_map_le_mul {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_map_le_mul c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem length_flatMap_le_mul {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := length_flatMap_le_mul c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem foldr_max_le {α : Type} (m : ℕ) (f : α → ℕ) :
    ∀ (xs : List α) (z : ℕ), z ≤ m → (∀ x ∈ xs, f x ≤ m) →
      xs.foldr (fun x acc => max acc (f x)) z ≤ m
  | [], _, hz, _ => hz
  | a :: l, z, hz, h =>
      max_le (foldr_max_le m f l z hz fun x hx => h x (List.mem_cons_of_mem a hx))
        (h a List.mem_cons_self)

theorem opt_io_le {S₀ : Sig} {t : Ty S₀} {c : ℕ} (o : Option t.denote)
    (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with
  | none => exact Nat.le_add_right 1 c
  | some a => exact Nat.add_le_add_left (h a rfl) 1

theorem prod_io_le {S₀ : Sig} {a b : Ty S₀} {x : (a.prod b).denote} {ca cb : ℕ}
    (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

theorem list_io_le {S₀ : Sig} {a : Ty S₀} (c m : ℕ) (xs : List a.denote)
    (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m :=
  Nat.add_le_add_left ((sum_map_le_mul c a.io xs h).trans (Nat.mul_le_mul_left c hm)) 1

theorem bits_le_192_of_le_pow191 {n : ℕ} (hn : n ≤ 2 ^ 191) : bits n ≤ 192 :=
  (bits_mono hn).trans (by decide : bits (2 ^ 191) ≤ 192)

/-- Direct `ioW` bound (`≤ 2 ^ 22`) for `.ghostStateSplit` under `GhostSnapWFW E g` with `E ≤ 2 ^ 191`. -/
theorem ghostWFAt_ioW_split {ℓ E : ℕ} {Pt : Type} [BitCodec Pt]
    (hE : E ≤ 2 ^ 191) {g : GhostState Bytes} (hg : GhostSnapWFW E g) :
    (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 := by
  obtain ⟨_, hpqBytes⟩ := ghostSnapWFW_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨hrcLen, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  have hepIo : bits g.epoch / 256 + 1 ≤ 2 := by
    have := bits_le_192_of_le_pow191 (hep.trans hE); omega
  have hcEpsSum : ((g.chainEpochs : List ℕ).map fun e => bits e / 256 + 1).sum ≤
      2 * g.chainEpochs.length :=
    sum_map_le_mul 2 (fun e => bits e / 256 + 1) g.chainEpochs
      (fun e he => by have := bits_le_192_of_le_pow191 ((hcEps e he).trans hE); omega)
  have hrcSum : (g.session.receiverChains.map fun rc =>
      8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤
      5 * (8 + 2000 * 3) := by
    have hm := sum_map_le_mul 6008
      (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
      g.session.receiverChains (fun rc hrc => by
        obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
        have hmkSum := sum_map_le_mul 3
          (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator =>
            (mk.seed.length + 31) / 32 + 2)
          rc.messageKeys (fun mk hmk => by rw [hmkS mk hmk])
        omega)
    omega
  have hgio : ghostStIo g ≤ 2 ^ 18 := by
    unfold ghostStIo
    omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 18 := by
    have hrem := opt_io_le (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) g.session.remoteIdentity
      fun _ _ => le_rfl
    have hsc := opt_io_le (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8)
      (Option.map
        (fun sc : CryptoGames.LibsignalSession.SenderChain =>
          ((sc.ratchetKey.publicKey,
            CryptoGames.HKDF.bytesToKey32 sc.ratchetKey.privateKey.bytes.toList),
           (sc.chainKey.key, sc.chainKey.index)))
        g.session.senderChain) fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := atomicSig ℓ Pt)).list).io g.chainEpochs ≤ 1 + 2 * 5 :=
      list_io_le (a := Ty.nat (S := atomicSig ℓ Pt)) 2 5 g.chainEpochs hcEpsLen fun e he => by
        show bits e / 256 + 1 ≤ 2
        have := bits_le_192_of_le_pow191 ((hcEps e he).trans hE); omega
    have hrcs : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io
        ((g.session.receiverChains.take 5).map fun rc =>
          (rc.senderRatchetKey,
           (rc.chainKey.map (fun ck => (ck.key, ck.index)),
            rc.messageKeys.map (fun mk => (CryptoGames.HKDF.bytesToKey32 mk.seed, mk.counter))))) ≤
        1 + 6010 * 5 :=
      list_io_le 6010 5 _ (by rw [List.length_map]; exact List.length_take_le 5 _) fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨rc, hrc, rfl⟩ := hx
        have hmkL := (hrcEl rc (List.mem_of_mem_take hrc)).1
        exact (prod_io_le (ca := 2) le_rfl
          (prod_io_le (opt_io_le (c := 3) _ fun _ _ => le_rfl)
            (list_io_le 3 2000 _ (by rw [List.length_map]; exact hmkL) fun _ _ => le_rfl))).trans
          (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io g.session.pqRatchetState ≤ 2 ^ 17 + 1 := by
      show (g.session.pqRatchetState.length + 31) / 32 + 1 ≤ 2 ^ 17 + 1; omega
    exact (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 2) le_rfl
      (prod_io_le hrem (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 1) le_rfl
        (prod_io_le (ca := 1) le_rfl (prod_io_le hepIo (prod_io_le hcEpsIo
          (prod_io_le hsc (prod_io_le hrcs hpqIo))))))))))).trans (by decide)
  change ghostStIo g + (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 22
  omega

/-- Direct `Sat (aEnc ℓ Pt) (.base .ghostSt) (2 ^ 20, 2 ^ 25)` bound for any `GhostSnapWFW E g`
with `E ≤ 2 ^ 191`. -/
theorem ghostSnapWFW_sat_2pow20 {ℓ E : ℕ} {Pt : Type} [BitCodec Pt]
    (hE : E ≤ 2 ^ 191) {g : GhostState Bytes} (hg : GhostSnapWFW E g) :
    Sat (aEnc ℓ Pt) (.base .ghostSt) (2 ^ 20, 2 ^ 25) g := by
  obtain ⟨_, hpqBytes⟩ := ghostSnapWFW_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨hrcLen, hrcEl⟩, hep, hcEps, hcEpsLen, hencLen⟩ := hg
  refine ⟨?_, hencLen⟩
  show ghostStBlocks g ≤ 2 ^ 20
  unfold ghostStBlocks
  have hpqB : (g.session.pqRatchetState.length + 31) / 32 ≤ 2 ^ 20 := by omega
  have hrcB : g.session.receiverChains.foldr
      (fun rc acc => max acc (rc.messageKeys.foldr
        (fun mk m => max m ((mk.seed.length + 31) / 32)) rc.messageKeys.length))
      g.session.receiverChains.length ≤ 2 ^ 20 :=
    foldr_max_le (2 ^ 20) _ g.session.receiverChains g.session.receiverChains.length
      (hrcLen.trans (by decide)) fun rc hrc => by
        obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
        exact foldr_max_le (2 ^ 20) _ rc.messageKeys rc.messageKeys.length
          (hmkL.trans (by decide)) fun mk hmk => by rw [hmkS mk hmk]; decide
  have hceB : g.chainEpochs.foldr (fun e acc => max acc (bits e)) g.chainEpochs.length ≤ 2 ^ 20 :=
    foldr_max_le (2 ^ 20) _ g.chainEpochs g.chainEpochs.length (hcEpsLen.trans (by decide))
      fun e he => (bits_le_192_of_le_pow191 ((hcEps e he).trans hE)).trans (by decide)
  have hepB : bits g.epoch ≤ 2 ^ 20 :=
    (bits_le_192_of_le_pow191 (hep.trans hE)).trans (by decide)
  exact max_le (by decide) (max_le hpqB (max_le hrcB (max_le hceB hepB)))

/-- Admissible input shape for `.ghostStateJoin` at epoch ceiling `E` (`pqSt` up to `352000` bytes
from `.spqrStateJoin`, `.spqrV1InitOp`, or `.bytesLit 32 []`). -/
@[expose] def ghostJoinInShp {ℓ : ℕ} {Pt : Type} (E : ℕ) :
    Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
    (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (E, ((5, E), (scShp, ((5, rcShp), (11000, 9 * 352000 + 1))))))))))))

/-- Direct `GhostWFAt E`, `Sat (11000 + E, 2 ^ 25)`, and `ioW ≤ 2 ^ 20` bound for `ghostJoinEval p`
whenever `Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinInShp E) p` and `E ≤ 2 ^ 191`. -/
theorem ghostJoinEval_wfAt_and_io {ℓ E : ℕ} {Pt : Type} [BitCodec Pt]
    (hE : E ≤ 2 ^ 191)
    {p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinInShp E) p) :
    GhostSnapWFW E (ghostJoinEval p) ∧
      Sat (aEnc ℓ Pt) (.base .ghostSt) (2 ^ 20 + E, 2 ^ 25) (ghostJoinEval p) ∧
      (atomicPureOps ℓ Pt).ioW .ghostStateJoin p ≤ 2 ^ 20 := by
  rcases p with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B, ghostJoinInShp,
    Sat, atomicSig] at hp
  obtain ⟨-, -, -, -, -, -, -, hep, ⟨hcEpsLen, hcEps⟩, -, ⟨hrcsLen, hrcsEl⟩, _, hpqEnc⟩ := hp
  have hSnap : SnapWFProd (ghostJoinEval
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
    refine ⟨by dsimp only [ghostJoinEval]; rw [List.length_map]; exact List.length_take_le 5 rcs, ?_⟩
    intro rc hrc
    dsimp only [ghostJoinEval] at hrc
    rw [List.mem_map] at hrc
    obtain ⟨⟨srk, ck?, mks⟩, htake, rfl⟩ := hrc
    have hmem : (srk, (ck?, mks)) ∈ rcs := List.mem_of_mem_take htake
    have hmkLen := (hrcsEl _ hmem).2.2.1
    refine ⟨by rw [List.length_map]; exact hmkLen, ?_⟩
    intro mk hmk
    rw [List.mem_map] at hmk
    obtain ⟨⟨sd, ctr⟩, _, rfl⟩ := hmk
    simp [CryptoGames.HMAC.keyToBytes32]
  set g := ghostJoinEval (ℓ := ℓ) (Pt := Pt)
    (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  have hpqLen : pqSt.length ≤ 352000 := by
    have h9 := aEnc_bytes_length ℓ Pt 32 pqSt
    omega
  have hencLen : (BitCodec.encode g).length ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have hpB : ([partyToBool g.party]).length = 1 := rfl
    have hver : (BitCodec.encode g.session.sessionVersion).length = 32 := encode_bv_length _
    have hloc : (BitCodec.encode g.session.localIdentity).length = 256 := encode_identityKey_len _
    have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
      cases g.session.remoteIdentity with
      | none => decide
      | some ik => change (true :: BitCodec.encode ik).length ≤ 257; simp [encode_identityKey_len]
    have hrk : (BitCodec.encode g.session.rootKey).length = 256 := encode_bv_length _
    have hpc : (BitCodec.encode g.session.previousCounter).length = 32 := encode_bv_length _
    have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
      cases g.session.senderChain with
      | none => decide
      | some sc =>
          rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
          change (true :: ((BitCodec.encode pub ++ BitCodec.encode priv) ++
            (BitCodec.encode ck ++ BitCodec.encode idx))).length ≤ 801
          have hpriv : (BitCodec.encode priv).length = 256 := by
            rw [← encode_privateKey_eq_bytesToKey32, encode_bv_length]
          simp only [List.length_cons, List.length_append, pk_len, hpriv, encode_bv_length]
          omega
    have hdrop : ((g.session.receiverChains.drop 5).flatMap fun rc =>
        true :: BitCodec.encode rc).length = 0 := by
      rw [List.drop_eq_nil_of_le hSnap.1]; rfl
    have hrcsFlat : (((g.session.receiverChains.take 5).flatMap fun rc =>
        true :: BitCodec.encode rc)).length ≤ 5 * (1 + 256 + 290 + (2000 * 322 + 1)) := by
      have ht5 : (g.session.receiverChains.take 5).length ≤ 5 := List.length_take_le 5 _
      have hfl := length_flatMap_le_mul 644548 (fun rc => true :: BitCodec.encode rc)
        (g.session.receiverChains.take 5) (fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc (List.mem_of_mem_take hrc)
          rcases rc with ⟨srk, ck?, mks⟩
          dsimp only at hmkL hmkS
          have hck : (BitCodec.encode ck?).length ≤ 290 := by
            cases ck? with
            | none => decide
            | some ck =>
                rcases ck with ⟨k, i⟩
                change (true :: (BitCodec.encode k ++ BitCodec.encode i)).length ≤ 290
                simp only [List.length_cons, List.length_append, encode_bv_length]
                omega
          have hmks : (BitCodec.encode mks).length ≤ 2000 * 322 + 1 := by
            rw [encodeList_eq_flatMap]
            simp only [List.length_append, List.length_singleton]
            have hfl2 := length_flatMap_le_mul 322 (fun mk => true :: BitCodec.encode mk) mks
              (fun mk hmk => by
                have hs := hmkS mk hmk
                rcases mk with ⟨sd, ctr⟩
                dsimp only at hs
                change (true :: (BitCodec.encode sd ++ BitCodec.encode ctr)).length ≤ 322
                have hsd : (BitCodec.encode sd).length = 9 * sd.length + 1 :=
                  aEnc_bytes_length ℓ Pt 32 sd
                simp only [List.length_cons, List.length_append, hsd, hs, encode_bv_length]
                omega)
            omega
          change (true :: (BitCodec.encode srk ++ (BitCodec.encode ck? ++ BitCodec.encode mks))).length ≤ 644548
          simp only [List.length_cons, List.length_append, pk_len]
          omega)
      omega
    have hpqB : (BitCodec.encode g.session.pqRatchetState).length ≤ 9 * 352000 + 1 := hpqEnc
    have hepB : (BitCodec.encode g.epoch).length ≤ 2 * 192 + 2 := by
      have hgep : g.epoch = ep := rfl
      have h1 := encode_nat_length_le ep
      have h2 := bits_le_192_of_le_pow191 (hep.trans hE)
      rw [hgep]; omega
    have hcEpsB : ((g.chainEpochs.flatMap fun e => true :: BitCodec.encode e)).length ≤
        5 * 387 := by
      have hfl := length_flatMap_le_mul 387 (fun e : ℕ => true :: BitCodec.encode e) g.chainEpochs
        (fun e he => by
          have h1 := encode_nat_length_le e
          have h2 := bits_le_192_of_le_pow191 ((hcEps e he).trans hE)
          simp only [List.length_cons]; omega)
      have hceL : g.chainEpochs.length = cEps.length := rfl
      omega
    simp only [List.length_append, List.length_cons, List.length_nil] at heq
    omega
  have hgBlk : ghostStBlocks g ≤ 11000 := by
    unfold ghostStBlocks
    have hpqB : (g.session.pqRatchetState.length + 31) / 32 ≤ 11000 := by
      change (pqSt.length + 31) / 32 ≤ 11000; omega
    have hrcB : g.session.receiverChains.foldr
        (fun rc acc => max acc (rc.messageKeys.foldr
          (fun mk m => max m ((mk.seed.length + 31) / 32)) rc.messageKeys.length))
        g.session.receiverChains.length ≤ 11000 :=
      foldr_max_le 11000 _ g.session.receiverChains g.session.receiverChains.length
        (hSnap.1.trans (by decide)) fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc hrc
          exact foldr_max_le 11000 _ rc.messageKeys rc.messageKeys.length
            (hmkL.trans (by decide)) fun mk hmk => by rw [hmkS mk hmk]; decide
    have hceB : g.chainEpochs.foldr (fun e acc => max acc (bits e)) g.chainEpochs.length ≤ 11000 :=
      foldr_max_le 11000 _ g.chainEpochs g.chainEpochs.length (hcEpsLen.trans (by decide))
        fun e he => (bits_le_192_of_le_pow191 ((hcEps e he).trans hE)).trans (by decide)
    have hepB : bits g.epoch ≤ 11000 :=
      (bits_le_192_of_le_pow191 (hep.trans hE)).trans (by decide)
    exact max_le (by decide) (max_le hpqB (max_le hrcB (max_le hceB hepB)))
  have hgSat : Sat (aEnc ℓ Pt) (.base .ghostSt) (2 ^ 20 + E, 2 ^ 25) g :=
    ⟨hgBlk.trans ((by decide : 11000 ≤ 2 ^ 20).trans (Nat.le_add_right (2 ^ 20) E)), hencLen⟩
  have hepIo : bits ep / 256 + 1 ≤ 2 := by
    have := bits_le_192_of_le_pow191 (hep.trans hE); omega
  have hcEpsSum : ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum ≤ 10 := by
    have hm := sum_map_le_mul 2 (fun e : ℕ => bits e / 256 + 1) cEps
      (fun e he => by have := bits_le_192_of_le_pow191 ((hcEps e he).trans hE); omega)
    have hceL : (cEps : List ℕ).length ≤ 5 := hcEpsLen
    omega
  have hgio : ghostStIo g ≤ 2 ^ 18 := by
    have hrcSum : (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤ 30040 := by
      obtain ⟨hrcLen, hrcEl⟩ := hSnap
      have hm := sum_map_le_mul 6008
        (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
          8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
        g.session.receiverChains (fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
          have hmkSum := sum_map_le_mul 3
            (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator =>
              (mk.seed.length + 31) / 32 + 2)
            rc.messageKeys (fun mk hmk => by rw [hmkS mk hmk])
          omega)
      omega
    change 16 + ((pqSt.length + 31) / 32 + 1) +
      (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum +
      ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum + (bits ep / 256 + 1) ≤ 2 ^ 18
    omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      2 ^ 18 := by
    have hrem := opt_io_le (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) remId? fun _ _ => le_rfl
    have hsc := opt_io_le (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8) sc? fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := atomicSig ℓ Pt)).list).io cEps ≤ 1 + 2 * 5 :=
      list_io_le 2 5 cEps hcEpsLen fun e he => by
        show bits e / 256 + 1 ≤ 2
        have := bits_le_192_of_le_pow191 ((hcEps e he).trans hE); omega
    have hrcsIo : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io rcs ≤ 1 + 6010 * 5 :=
      list_io_le 6010 5 rcs hrcsLen fun x hx =>
        (prod_io_le (ca := 2) le_rfl
          (prod_io_le (opt_io_le (c := 3) x.2.1 fun _ _ => le_rfl)
            (list_io_le 3 2000 x.2.2 (hrcsEl x hx).2.2.1 fun _ _ => le_rfl))).trans
          (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io pqSt ≤ 11001 := by
      show (pqSt.length + 31) / 32 + 1 ≤ 11001; omega
    exact (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 2) le_rfl
      (prod_io_le hrem (prod_io_le (ca := 1) le_rfl (prod_io_le (ca := 1) le_rfl
        (prod_io_le (ca := 1) le_rfl (prod_io_le hepIo (prod_io_le hcEpsIo
          (prod_io_le hsc (prod_io_le hrcsIo hpqIo))))))))))).trans (by decide)
  refine ⟨⟨hSnap, hep, hcEps, hcEpsLen, hencLen⟩, hgSat, ?_⟩
  change (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io _ + ghostStIo g ≤ 2 ^ 20
  omega

/-- Ghost-aware shape satisfaction predicate `SatG`: on `.base .ghostSt`, checks encoded bit length
`≤ e` and, whenever `e ≤ 2 ^ 25` (all local `e2eGsTy` states use `(11000 + E, 2 ^ 25)`),
additionally records `Sat (aEnc ℓ Pt)` and `GhostWFAt (b - 11000) g` (external `.cr` query responses
have `e = nIO ≥ 2 ^ 28 > 2 ^ 25`, where only encoded bit length `≤ nIO` is required!). -/
@[expose] def SatG (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → t.denote → Prop
  | .base .ghostSt, s, g =>
      (aEnc ℓ Pt .ghostSt g).length ≤ (show ℕ × ℕ from s).2 ∧
        ((show ℕ × ℕ from s).2 ≤ 2 ^ 25 →
          Sat (aEnc ℓ Pt) (.base .ghostSt) s g ∧
            GhostSnapWFW ((show ℕ × ℕ from s).1 - 2 ^ 20) g)
  | .base b, s, v => Sat (aEnc ℓ Pt) (.base b) s v
  | .unit, _, _ => True
  | .bool, _, _ => True
  | .nat, s, n => n ≤ (show ℕ from s)
  | .opt _, _, none => True
  | .opt t, s, some x => SatG ℓ Pt t s x
  | .prod t u, s, (x, y) => SatG ℓ Pt t s.1 x ∧ SatG ℓ Pt u s.2 y
  | .sum t _, s, .inl x => SatG ℓ Pt t s.1 x
  | .sum _ u, s, .inr y => SatG ℓ Pt u s.2 y
  | .list t, s, xs => xs.length ≤ (show ℕ from s.1) ∧ ∀ x ∈ xs, SatG ℓ Pt t s.2 x
  | .tbl t, s, f => ∀ i, SatG ℓ Pt t s (f i)

@[expose] def EnvSatG (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    {Γ : List (Ty (atomicSig ℓ Pt))} → AEnv Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons s ε, .cons v ρ => SatG ℓ Pt t s v ∧ EnvSatG ℓ Pt ε ρ

theorem envSatG_get (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (ρ : Env Γ)
      (v : Var Γ t), EnvSatG ℓ Pt ε ρ → SatG ℓ Pt t (ε.get v) (ρ.get v)
  | _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ε, .cons _ ρ, .succ v, h => envSatG_get ℓ Pt ε ρ v h.2

theorem valFitsW_of_satG {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t) (v : t.denote),
      Caps w t s → SatG ℓ Pt t s v → ValFitsW w (aEnc ℓ Pt) t v
  | .base b, s, v, hc, hs => by
      by_cases hb : b = .ghostSt
      · subst hb; exact Nat.lt_of_le_of_lt hs.1 hc
      · have hs' : Sat (aEnc ℓ Pt) (.base b) s v := by
          cases b <;> first | exact False.elim (hb rfl) | exact hs
        exact valFitsW_of_sat (enc := aEnc ℓ Pt) w (.base b) s v hc hs'
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, hc, hs => Nat.lt_of_le_of_lt hs hc
  | .opt _, _, none, _, _ => trivial
  | .opt t, s, some x, hc, hs => valFitsW_of_satG t s x hc hs
  | .prod t u, s, (x, y), hc, hs =>
      ⟨valFitsW_of_satG t s.1 x hc.1 hs.1, valFitsW_of_satG u s.2 y hc.2 hs.2⟩
  | .sum t _, s, .inl x, hc, hs => valFitsW_of_satG t s.1 x hc.1 hs
  | .sum _ u, s, .inr y, hc, hs => valFitsW_of_satG u s.2 y hc.2 hs
  | .list t, s, xs, hc, hs =>
      ⟨Nat.lt_of_le_of_lt hs.1 hc.1, fun x hx => valFitsW_of_satG t s.2 x hc.2 (hs.2 x hx)⟩
  | .tbl t, s, f, hc, hs => fun i _ => valFitsW_of_satG t s (f i) hc (hs i)

theorem satG_mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s₁ s₂ : Shp t) (v : t.denote),
      Shp.Le t s₁ s₂ → SatG ℓ Pt t s₁ v → SatG ℓ Pt t s₂ v
  | .base b, s₁, s₂, v, hle, h => by
      by_cases hb : b = .ghostSt
      · subst hb
        exact ⟨h.1.trans hle.2, fun he2 =>
          let ⟨hs1, hwf1⟩ := h.2 (hle.2.trans he2)
          ⟨sat_mono (aEnc ℓ Pt) (.base .ghostSt) s₁ s₂ v hle hs1,
           ghostSnapWFW_mono_ep (Nat.sub_le_sub_right hle.1 (2 ^ 20)) hwf1⟩⟩
      · cases b <;> first
          | exact False.elim (hb rfl)
          | exact sat_mono (aEnc ℓ Pt) _ s₁ s₂ v hle h
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, hle, h => Nat.le_trans h hle
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, s₁, s₂, some x, hle, h => satG_mono t s₁ s₂ x hle h
  | .prod t u, s₁, s₂, (x, y), hle, h =>
      ⟨satG_mono t s₁.1 s₂.1 x hle.1 h.1, satG_mono u s₁.2 s₂.2 y hle.2 h.2⟩
  | .sum t _, s₁, s₂, .inl x, hle, h => satG_mono t s₁.1 s₂.1 x hle.1 h
  | .sum _ u, s₁, s₂, .inr y, hle, h => satG_mono u s₁.2 s₂.2 y hle.2 h
  | .list t, s₁, s₂, xs, hle, h =>
      ⟨Nat.le_trans h.1 hle.1, fun x hx => satG_mono t s₁.2 s₂.2 x hle.2 (h.2 x hx)⟩
  | .tbl t, s₁, s₂, f, hle, h => fun i => satG_mono t s₁ s₂ (f i) hle (h i)

theorem satG_max_left {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (a b : Shp t) (v : t.denote) (h : SatG ℓ Pt t a v) :
    SatG ℓ Pt t (Shp.max t a b) v :=
  satG_mono t a (Shp.max t a b) v (le_max_left t a b) h

theorem satG_max_right {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (a b : Shp t) (v : t.denote) (h : SatG ℓ Pt t b v) :
    SatG ℓ Pt t (Shp.max t a b) v :=
  satG_mono t b (Shp.max t a b) v (le_max_right t a b) h

/-- Structural predicate testing that `t` contains no `.base .ghostSt` leaf, so `SatG = Sat`. -/
@[expose] def noGhostSt {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base .ghostSt => false
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => noGhostSt t
  | .prod t u | .sum t u => noGhostSt t && noGhostSt u

theorem satG_iff_sat_of_noGhostSt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t) (v : t.denote),
      noGhostSt t = true → (SatG ℓ Pt t s v ↔ Sat (aEnc ℓ Pt) t s v)
  | .base .ghostSt, _, _, h => Bool.noConfusion h
  | .base b, _, _, _ => by cases b <;> first | exact False.elim (Bool.noConfusion ‹_›) | exact Iff.rfl
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ => Iff.rfl
  | .opt _, _, none, _ => Iff.rfl
  | .opt t, s, some x, h => satG_iff_sat_of_noGhostSt t s x h
  | .prod t u, s, (x, y), h =>
      and_congr (satG_iff_sat_of_noGhostSt t s.1 x (Bool.and_eq_true_iff.1 h).1)
        (satG_iff_sat_of_noGhostSt u s.2 y (Bool.and_eq_true_iff.1 h).2)
  | .sum t _, s, .inl x, h => satG_iff_sat_of_noGhostSt t s.1 x (Bool.and_eq_true_iff.1 h).1
  | .sum _ u, s, .inr y, h => satG_iff_sat_of_noGhostSt u s.2 y (Bool.and_eq_true_iff.1 h).2
  | .list t, s, xs, h =>
      and_congr_right fun _ => forall₂_congr fun x _ => satG_iff_sat_of_noGhostSt t s.2 x h
  | .tbl t, s, f, h => forall_congr' fun i => satG_iff_sat_of_noGhostSt t s (f i) h

/-- Pure boolean test checking `Shp.Le ghostPartsT s (ghostJoinInShp E)` and `E ≤ 2 ^ 191`. -/
@[expose] def ghostJoinShpOk {ℓ : ℕ} {Pt : Type}
    (s : Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt))) : Bool :=
  let epB : ℕ := s.2.2.2.2.2.2.2.1
  let ceLen : ℕ := s.2.2.2.2.2.2.2.2.1.1
  let ceEl : ℕ := s.2.2.2.2.2.2.2.2.1.2
  let sc := s.2.2.2.2.2.2.2.2.2.1
  let rcs := s.2.2.2.2.2.2.2.2.2.2.1
  let pq := s.2.2.2.2.2.2.2.2.2.2.2
  let E := max epB ceEl
  decide (E ≤ 2 ^ 191 ∧
    s.2.1.1 ≤ 1 ∧ s.2.1.2 ≤ 32 ∧
    s.2.2.1.1 ≤ 2 ∧ s.2.2.1.2 ≤ 256 ∧
    s.2.2.2.1.1 ≤ 2 ∧ s.2.2.2.1.2 ≤ 256 ∧
    s.2.2.2.2.1.1 ≤ 1 ∧ s.2.2.2.2.1.2 ≤ 256 ∧
    s.2.2.2.2.2.1.1 ≤ 1 ∧ s.2.2.2.2.2.1.2 ≤ 32 ∧
    ceLen ≤ 5 ∧
    sc.1.1.1 ≤ 2 ∧ sc.1.1.2 ≤ 256 ∧ sc.1.2.1 ≤ 1 ∧ sc.1.2.2 ≤ 256 ∧
    sc.2.1.1 ≤ 1 ∧ sc.2.1.2 ≤ 256 ∧ sc.2.2.1 ≤ 1 ∧ sc.2.2.2 ≤ 32 ∧
    rcs.1 ≤ 5 ∧
    rcs.2.1.1 ≤ 2 ∧ rcs.2.1.2 ≤ 256 ∧
    rcs.2.2.1.1.1 ≤ 1 ∧ rcs.2.2.1.1.2 ≤ 256 ∧ rcs.2.2.1.2.1 ≤ 1 ∧ rcs.2.2.1.2.2 ≤ 32 ∧
    rcs.2.2.2.1 ≤ 2000 ∧
    rcs.2.2.2.2.1.1 ≤ 1 ∧ rcs.2.2.2.2.1.2 ≤ 256 ∧
    rcs.2.2.2.2.2.1 ≤ 1 ∧ rcs.2.2.2.2.2.2 ≤ 32 ∧
    pq.1 ≤ 11000 ∧ pq.2 ≤ 9 * 352000 + 1)

/-- Tighten fixed-width word/key/`Plain` leaves to their exact constant shapes and byte-slice
block counts to `min s.1 ((s.2 / 9) / k + 1)` whenever `SatG` holds. -/
@[expose] def tightenShp (ℓ : ℕ) {Pt : Type} :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → Shp t
  | .base (.pbytes k), s => (min s.1 ((s.2 / 9) / k.val + 1), s.2)
  | .base (.bytes k), s => (min s.1 ((s.2 / 9) / k.val + 1), s.2)
  | .base .pu32, _ | .base .u32, _ => (1, 32)
  | .base .u8, _ => (1, 8)
  | .base .u64, _ => (1, 64)
  | .base .bv128, _ => (1, 128)
  | .base .bv256, _ => (1, 256)
  | .base .bv512, _ => (2, 512)
  | .base .pk, _ | .base .idKey, _ => (2, 256)
  | .base .plain, _ => (ℓ / 32 + 1, 8 * ℓ)
  | .base _, s => s
  | .unit, _ | .bool, _ => ()
  | .nat, s => s
  | .opt t, s | .tbl t, s => tightenShp ℓ t s
  | .prod t u, s => (tightenShp ℓ t s.1, tightenShp ℓ u s.2)
  | .sum t u, s => (tightenShp ℓ t s.1, tightenShp ℓ u s.2)
  | .list t, s => (s.1, tightenShp ℓ t s.2)

theorem satG_tightenShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t) (v : t.denote),
      SatG ℓ Pt t s v → SatG ℓ Pt t (tightenShp ℓ t s) v
  | .base b, s, v, hs => by
      cases b with
      | pbytes k =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks] at hs ⊢
          have h9 := aEnc_pbytes_length ℓ Pt k v
          have hx : v.length ≤ s.2 / 9 := by omega
          have hblk : (v.length + k.val - 1) / k.val ≤ (s.2 / 9) / k.val + 1 := by
            calc (v.length + k.val - 1) / k.val
                ≤ (s.2 / 9 + k.val) / k.val := Nat.div_le_div_right (by have := k.pos; omega)
              _ = (s.2 / 9) / k.val + 1 := Nat.add_div_right _ k.pos
          exact ⟨le_min hs.1 hblk, hs.2⟩
      | bytes k =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks] at hs ⊢
          have h9 := aEnc_bytes_length ℓ Pt k v
          have hx : v.length ≤ s.2 / 9 := by omega
          have hblk : (v.length + k.val - 1) / k.val ≤ (s.2 / 9) / k.val + 1 := by
            calc (v.length + k.val - 1) / k.val
                ≤ (s.2 / 9 + k.val) / k.val := Nat.div_le_div_right (by have := k.pos; omega)
              _ = (s.2 / 9) / k.val + 1 := Nat.add_div_right _ k.pos
          exact ⟨le_min hs.1 hblk, hs.2⟩
      | pu32 | u32 =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 32 from encode_bv_length _]⟩
      | u8 =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 8 from encode_bv_length _]⟩
      | u64 =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 64 from encode_bv_length _]⟩
      | bv128 =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 128 from encode_bv_length _]⟩
      | bv256 =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 256 from encode_bv_length _]⟩
      | bv512 =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 512 from encode_bv_length _]⟩
      | pk =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨by decide, by change (BitCodec.encode v).length ≤ 256; rw [pk_len]⟩
      | idKey =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨by decide, by change (BitCodec.encode v).length ≤ 256; rw [encode_identityKey_len]⟩
      | plain =>
          dsimp only [tightenShp, SatG, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 8 * ℓ; rw [encode_plain_len]⟩
      | fin _ | pt | ghostSt | binSt => exact hs
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, hs => hs
  | .opt _, _, none, _ => trivial
  | .opt t, s, some x, hs => satG_tightenShp t s x hs
  | .prod t u, s, (x, y), hs => ⟨satG_tightenShp t s.1 x hs.1, satG_tightenShp u s.2 y hs.2⟩
  | .sum t _, s, .inl x, hs => satG_tightenShp t s.1 x hs
  | .sum _ u, s, .inr y, hs => satG_tightenShp u s.2 y hs
  | .list t, s, xs, hs => ⟨hs.1, fun x hx => satG_tightenShp t s.2 x (hs.2 x hx)⟩
  | .tbl t, s, f, hs => fun i => satG_tightenShp t s (f i) (hs i)

@[expose] def minLayBits {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → ℕ
  | .base .u32 | .base .pu32 => 32
  | .base .u64 => 64
  | .base .bv256 => 256
  | .prod t u => minLayBits t + minLayBits u
  | _ => 0

theorem minLayBits_le_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (v : t.denote),
      minLayBits t ≤ (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v).length
  | .base b, ha, v => by
      cases b with
      | u32 | pu32 | u64 | bv256 =>
          simp only [minLayBits, sLayPt, layEnc]
          exact le_of_eq (encode_bv_length _).symm
      | _ => exact Nat.zero_le _
  | .prod t u, ha, (a, b) => by
      obtain ⟨hat, hau⟩ := Bool.and_eq_true_iff.1 ha
      simp only [minLayBits, sLayPt, layEnc, List.length_append]
      exact Nat.add_le_add (minLayBits_le_layEnc t hat a) (minLayBits_le_layEnc u hau b)
  | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, _
  | .sum _ _, _, _ | .list _, _, _ | .tbl _, _, _ => Nat.zero_le _

theorem layEncList_minBits_lt {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} {L : Lay t} {m : ℕ}
    (hm : ∀ x, m ≤ (layEnc enc L x).length) :
    ∀ l : List t.denote, l.length * (m + 1) < (layEncList enc L l).length
  | [] => by simp [layEncList]
  | a :: l => by
      have ih := layEncList_minBits_lt hm l
      have ha := hm a
      simp only [layEncList, List.length_cons, List.length_append, Nat.succ_mul]
      omega

theorem layEncList_mem_le {S₀ : Sig} (enc : (b : S₀.Base) → S₀.den b → List Bool)
    {t : Ty S₀} (L : Lay t) :
    ∀ (l : List t.denote) (x : t.denote), x ∈ l →
      (layEnc enc L x).length ≤ (layEncList enc L l).length
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | a :: l, x, hx => by
      simp only [layEncList, List.length_cons, List.length_append]
      rcases List.mem_cons.1 hx with rfl | hm
      · omega
      · have := layEncList_mem_le enc L l x hm; omega

@[expose] def ofCapTight (ℓ capBits capNat : ℕ) {Pt : Type} :
    (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base b => tightenShp ℓ (.base b) (capBits + 2, capBits)
  | .unit | .bool => ()
  | .nat => capNat
  | .opt t | .tbl t => ofCapTight ℓ capBits capNat t
  | .prod t u | .sum t u => (ofCapTight ℓ capBits capNat t, ofCapTight ℓ capBits capNat u)
  | .list t => (capBits / (minLayBits t + 1), ofCapTight ℓ capBits capNat t)

theorem adm_noGhostSt {ℓ : ℕ} {Pt : Type} :
    ∀ t : Ty (atomicSig ℓ Pt), adm ℓ Pt t = true → noGhostSt t = true
  | .base b, h => by cases b <;> first | rfl | simp [adm, Computational.Proofs.WordRAM.Native.SessLay.aFrame] at h
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, h | .list t, h => adm_noGhostSt t h
  | .prod t u, h | .sum t u, h =>
      Bool.and_eq_true_iff.2 ⟨adm_noGhostSt t (Bool.and_eq_true_iff.1 h).1,
        adm_noGhostSt u (Bool.and_eq_true_iff.1 h).2⟩
  | .tbl _, h => (adm_noTbl _ h).elim

theorem satG_ofCapTight_of_layEnc {ℓ capBits capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (v : t.denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v).length ≤ capBits →
      NatLeavesLt (capNat + 1) t v →
      SatG ℓ Pt t (ofCapTight ℓ capBits capNat t) v
  | .base b, ha, v, hlen, hnl => by
      have hs := sat_ofCapAndNat_of_layEnc (.base b) ha v hlen hnl
      have hng := adm_noGhostSt (.base b) ha
      exact satG_tightenShp (.base b) _ v ((satG_iff_sat_of_noGhostSt (.base b) _ v hng).2 hs)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, hnl => Nat.lt_succ_iff.mp hnl
  | .opt _, _, none, _, _ => trivial
  | .opt t, ha, some a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact satG_ofCapTight_of_layEnc t ha a (Nat.le_of_succ_le hlen) hnl
  | .prod t u, ha, (a, b), hlen, hnl => by
      obtain ⟨hat, hau⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layEnc, List.length_append] at hlen
      exact ⟨satG_ofCapTight_of_layEnc t hat a (by omega) hnl.1,
             satG_ofCapTight_of_layEnc u hau b (by omega) hnl.2⟩
  | .sum t _, ha, .inl a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact satG_ofCapTight_of_layEnc t (Bool.and_eq_true_iff.1 ha).1 a (Nat.le_of_succ_le hlen) hnl
  | .sum _ u, ha, .inr b, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact satG_ofCapTight_of_layEnc u (Bool.and_eq_true_iff.1 ha).2 b (Nat.le_of_succ_le hlen) hnl
  | .list t, ha, l, hlen, hnl => by
      simp only [sLayPt, layEnc] at hlen
      have hmul := Nat.le_of_lt ((layEncList_minBits_lt (minLayBits_le_layEnc t ha) l).trans_le hlen)
      refine ⟨(Nat.le_div_iff_mul_le (by omega)).2 hmul, fun x hx =>
        satG_ofCapTight_of_layEnc t ha x
          ((layEncList_mem_le _ _ l x hx).trans hlen) (hnl x hx)⟩
  | .tbl _, ha, _, _, _ => by simp [adm] at ha

/-- Pure `OpHooks` extending `outerPureHooks` with wide-window `.ghostStateSplit` and
`.ghostStateJoin` shapes and `ioW` bounds (`64 ≤ w ≤ 192`). -/
@[expose] def e2ePureHooksG (ℓ : ℕ) (Pt : Type) : OpHooks (atomicPureOps ℓ Pt) where
  opShp
    | .ghostStateSplit, s =>
        let sb : ℕ × ℕ := s
        if decide (sb.2 ≤ 2 ^ 25 ∧ sb.1 - 2 ^ 20 ≤ 2 ^ 191) then
          ghostPartsShpOf (sb.1 - 2 ^ 20)
        else
          (outerPureHooks ℓ Pt).opShp .ghostStateSplit s
    | .ghostStateJoin, s =>
        if ghostJoinShpOk s then
          let epB : ℕ := s.2.2.2.2.2.2.2.1
          let ceEl : ℕ := s.2.2.2.2.2.2.2.2.1.2
          (2 ^ 20 + max epB ceEl, 2 ^ 25)
        else
          (0, 2 ^ 193)
    | .encodeSessionRecord, s => (outerPureHooks ℓ Pt).opShp .encodeSessionRecord s
    | o, s => tightenShp ℓ _ ((outerPureHooks ℓ Pt).opShp o s)
  opIo
    | .ghostStateSplit, s =>
        let sb : ℕ × ℕ := s
        if decide (sb.2 ≤ 2 ^ 25 ∧ sb.1 - 2 ^ 20 ≤ 2 ^ 191) then
          2 ^ 22
        else
          2 ^ 193
    | .ghostStateJoin, s =>
        if ghostJoinShpOk s then
          2 ^ 20
        else
          2 ^ 193
    | .encodeSessionRecord, _ => 2 ^ 193
    | o, s => (outerPureHooks ℓ Pt).opIo o s

theorem e2ePureHooksG_sound {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o))
    (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hx : SatG ℓ Pt _ s x)
    (hf : Fits w (opFitsK * w * ((e2ePureHooksG ℓ Pt).opIo o s + 1))) :
    SatG ℓ Pt _ ((e2ePureHooksG ℓ Pt).opShp o s) ((atomicPureOps ℓ Pt).eval o x) ∧
      (atomicPureOps ℓ Pt).ioW o x ≤ (e2ePureHooksG ℓ Pt).opIo o s := by
  have hnot193 : ¬ Fits w (opFitsK * w * (2 ^ 193 + 1)) := by
    intro hlt
    have hw0 : 0 < w := by omega
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have hmul : 2 ^ 193 + 1 ≤ opFitsK * w * (2 ^ 193 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hw0)
    have hlt' : opFitsK * w * (2 ^ 193 + 1) < 2 ^ w := hlt
    omega
  by_cases h1 : o = .ghostStateSplit
  · subst h1
    dsimp only [e2ePureHooksG] at hf ⊢
    by_cases hc : (show ℕ × ℕ from s).2 ≤ 2 ^ 25 ∧ (show ℕ × ℕ from s).1 - 2 ^ 20 ≤ 2 ^ 191
    · simp only [decide_eq_true hc, ↓reduceIte]
      have hgWF : GhostSnapWFW ((show ℕ × ℕ from s).1 - 2 ^ 20) x := (hx.2 hc.1).2
      refine ⟨(satG_iff_sat_of_noGhostSt _ _ _ rfl).2 (ghostWFAt_sat_parts hgWF),
        ghostWFAt_ioW_split hc.2 hgWF⟩
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hf
      exact (hnot193 hf).elim
  · by_cases h2 : o = .ghostStateJoin
    · subst h2
      dsimp only [e2ePureHooksG] at hf ⊢
      by_cases hc : ghostJoinShpOk s = true
      · simp only [hc, ↓reduceIte]
        have hd := of_decide_eq_true hc
        have hSatIn : Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt))
            (ghostJoinInShp (max s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.1.2)) x := by
          have hxSat := (satG_iff_sat_of_noGhostSt _ s x rfl).1 hx
          refine sat_mono (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) s _ x ?_ hxSat
          dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B,
            ghostJoinInShp, Shp.Le]
          exact ⟨trivial, ⟨hd.2.1, hd.2.2.1⟩, ⟨hd.2.2.2.1, hd.2.2.2.2.1⟩,
            ⟨hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1⟩, ⟨hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1⟩,
            ⟨hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1⟩, trivial,
            Nat.le_max_left _ _, ⟨hd.2.2.2.2.2.2.2.2.2.2.2.1, Nat.le_max_right _ _⟩,
            ⟨⟨⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
              ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
             ⟨⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
              ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩⟩,
            ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
             ⟨⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
              ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
             ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
              ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩⟩,
            ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
        obtain ⟨hgWF, hgSat, hio⟩ := ghostJoinEval_wfAt_and_io hd.1 hSatIn
        dsimp only [atomicPureOps, AtomicPureOp.eval, SatG]
        refine ⟨⟨hgSat.2, fun _ => ⟨hgSat, ?_⟩⟩, hio⟩
        simpa [Nat.add_sub_cancel_left] using hgWF
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf
        exact (hnot193 hf).elim
    · by_cases h3 : o = .encodeSessionRecord
      · subst h3
        exact (hnot193 hf).elim
      · have hShp : (e2ePureHooksG ℓ Pt).opShp o s =
            tightenShp ℓ _ ((outerPureHooks ℓ Pt).opShp o s) := by
          cases o <;>
            first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | exact False.elim (h3 rfl) | rfl
        have hIo : (e2ePureHooksG ℓ Pt).opIo o s = (outerPureHooks ℓ Pt).opIo o s := by
          cases o <;>
            first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | exact False.elim (h3 rfl) | rfl
        have hngDom : noGhostSt ((atomicPureOps ℓ Pt).dom o) = true := by
          cases o <;>
            first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | exact False.elim (h3 rfl) | rfl
        have hngCod : noGhostSt ((atomicPureOps ℓ Pt).cod o) = true := by
          cases o <;>
            first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | exact False.elim (h3 rfl) | rfl
        rw [hShp, hIo]
        have hOut := outerPureHooks_sound ℓ Pt hPt o s x
          ((satG_iff_sat_of_noGhostSt _ s x hngDom).1 hx)
        exact ⟨satG_tightenShp _ _ _ ((satG_iff_sat_of_noGhostSt _ _ _ hngCod).2 hOut.1), hOut.2⟩

/-! ### 3.2 `Comp.inlR` Transfers, `SOKG` Combinators, & Pre-Lift `aExprPre` / `aCompPre` -/

abbrev inlWireImpl {S₀ : Sig} {ι' : Type} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T') (Rt : RestQ S₀ T') :=
  AutoCompHaltedPrefixDynXCoreBase.inlWireImpl I₀ Rt

theorem wireEval_inlR {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T') (Rt : RestQ S₀ T') {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I₀ Γ t) (ρ : Env Γ) :
    wireEval (Comp.inlR I₀ Rt c) ρ = simulateQ (inlWireImpl I₀ Rt) (wireEval c ρ) :=
  AutoCompHaltedPrefixDynXCoreBase.wireEval_inlR I₀ Rt c ρ

theorem gsupp_simulateQ_inlWireImpl {S₀ : Sig} {ι' : Type} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T') (Rt : RestQ S₀ T') (A : AnsPred (Iface.addRest I₀ Rt))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₀) α) :
    gsupp (Iface.addRest I₀ Rt) A (simulateQ (inlWireImpl I₀ Rt) oa) =
      gsupp I₀ (fun g => A (.inl g)) oa :=
  AutoCompHaltedPrefixDynXCoreBase.gsupp_simulateQ_inlWireImpl I₀ Rt A oa

theorem gsupp_inlR {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T') (Rt : RestQ S₀ T') (A : AnsPred (Iface.addRest I₀ Rt))
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I₀ Γ t) (ρ : Env Γ) :
    gsupp (Iface.addRest I₀ Rt) A (wireEval (Comp.inlR I₀ Rt c) ρ) =
      gsupp I₀ (fun g => A (.inl g)) (wireEval c ρ) := by
  rw [wireEval_inlR, gsupp_simulateQ_inlWireImpl]

theorem compFitsW_inlR {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T') (Rt : RestQ S₀ T') (w : ℕ)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred (Iface.addRest I₀ Rt)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I₀ Γ t) (ρ : Env Γ),
      compFitsW w enc A (Comp.inlR I₀ Rt c) ρ ↔ compFitsW w enc (fun g => A (.inl g)) c ρ
  | _, _, .ret _, _ => Iff.rfl
  | _, _, .sample _ _, _ => Iff.rfl
  | _, _, .query _ _, _ => Iff.rfl
  | _, _, .bind c k, ρ => by
      simp only [Comp.inlR, compFitsW, gsupp_inlR, compFitsW_inlR I₀ Rt w enc A c ρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        and_congr_right fun _ => compFitsW_inlR I₀ Rt w enc A k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      simp only [Comp.inlR, compFitsW]
      cases b.eval ρ <;>
        simp [compFitsW_inlR I₀ Rt w enc A c ρ, compFitsW_inlR I₀ Rt w enc A d ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [Comp.inlR, compFitsW]
      cases e.eval ρ with
      | none => exact and_congr_right fun _ => compFitsW_inlR I₀ Rt w enc A n ρ
      | some x => exact and_congr_right fun _ => compFitsW_inlR I₀ Rt w enc A s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      simp only [Comp.inlR, compFitsW]
      cases e.eval ρ with
      | inl x => exact and_congr_right fun _ => compFitsW_inlR I₀ Rt w enc A l (.cons x ρ)
      | inr y => exact and_congr_right fun _ => compFitsW_inlR I₀ Rt w enc A r (.cons y ρ)
  | _, _, .iter n e body, ρ => by
      have hiter : ∀ j, gsupp (Iface.addRest I₀ Rt) A
          (iterM (fun a => wireEval (Comp.inlR I₀ Rt body) (.cons a ρ)) j (e.eval ρ)) =
          gsupp I₀ (fun g => A (.inl g))
            (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
        intro j
        have heq : iterM (fun a => wireEval (Comp.inlR I₀ Rt body) (.cons a ρ)) j (e.eval ρ) =
            simulateQ (inlWireImpl I₀ Rt)
              (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
          induction j with
          | zero => simp [iterM]
          | succ m ih =>
              rw [Computational.Proofs.WordRAM.Compile.CompFitsVal.iterM_succ_right,
                Computational.Proofs.WordRAM.Compile.CompFitsVal.iterM_succ_right,
                ih, simulateQ_bind]
              exact bind_congr fun a => wireEval_inlR I₀ Rt body (.cons a ρ)
        rw [heq, gsupp_simulateQ_inlWireImpl]
      simp only [Comp.inlR, compFitsW, hiter]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun _ _ =>
        forall₂_congr fun a _ => and_congr_right fun _ =>
          compFitsW_inlR I₀ Rt w enc A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ => by
      simp only [Comp.inlR, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        compFitsW_inlR I₀ Rt w enc A p (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => by
      simp only [Comp.inlR, compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        and_congr_left fun _ => compFitsW_inlR I₀ Rt w enc A p (.cons x ρ)
  | _, _, .foldM _ l z f, ρ => by
      have hfold : ∀ j, gsupp (Iface.addRest I₀ Rt) A
          (foldML (fun x acc => wireEval (Comp.inlR I₀ Rt f) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
          gsupp I₀ (fun g => A (.inl g))
            (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take j)) := by
        intro j
        have heq : ∀ (xs : List _) (acc : _),
            foldML (fun x a => wireEval (Comp.inlR I₀ Rt f) (.cons x (.cons a ρ))) acc xs =
              simulateQ (inlWireImpl I₀ Rt)
                (foldML (fun x a => wireEval f (.cons x (.cons a ρ))) acc xs) := by
          intro xs
          induction xs with
          | nil => intro acc; simp [foldML]
          | cons x xs ih =>
              intro acc
              simp only [foldML, wireEval_inlR I₀ Rt f (.cons x (.cons acc ρ)), simulateQ_bind]
              exact bind_congr fun acc' => ih acc'
        rw [heq, gsupp_simulateQ_inlWireImpl]
      simp only [Comp.inlR, compFitsW, hfold]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
          forall₂_congr fun acc _ => and_congr_right fun _ =>
            compFitsW_inlR I₀ Rt w enc A f (.cons x (.cons acc ρ))

/-- Pullback of a concrete environment along a variable renaming `ξ`. -/
@[expose] def renEnv {S₀ : Sig} :
    ∀ {Γ Δ : List (Ty S₀)}, (∀ ⦃u⦄, Var Γ u → Var Δ u) → Env Δ → Env Γ
  | [], _, _, _ => .nil
  | _ :: _, _, ξ, ρ' => .cons (ρ'.get (ξ .zero)) (renEnv (fun ⦃_⦄ v => ξ (.succ v)) ρ')

theorem renEnv_get {S₀ : Sig} :
    ∀ {Γ Δ : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ' : Env Δ)
      {u : Ty S₀} (v : Var Γ u),
      (renEnv ξ ρ').get v = ρ'.get (ξ v)
  | _ :: _, _, _, _, _, .zero => rfl
  | _ :: _, _, ξ, ρ', _, .succ v => renEnv_get (fun ⦃_⦄ w => ξ (.succ w)) ρ' v

theorem envFitsW_renEnv {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) :
    ∀ {Γ Δ : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ' : Env Δ),
      EnvFitsW w enc ρ' → EnvFitsW w enc (renEnv ξ ρ')
  | [], _, _, _, _ => trivial
  | _ :: _, _, ξ, ρ', hρ' =>
      ⟨envFitsW_get w enc ρ' (ξ .zero) hρ',
       envFitsW_renEnv w enc (fun ⦃_⦄ v => ξ (.succ v)) ρ' hρ'⟩

theorem envSatG_renEnv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Γ) (ε' : AEnv Δ)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ε'.get (ξ v) = ε.get v) →
      EnvSatG ℓ Pt ε' ρ' → EnvSatG ℓ Pt ε (renEnv ξ ρ')
  | [], _, .nil, _, _, _, _, _ => trivial
  | _ :: _, _, .cons s ε, ε', ξ, ρ', hξ, hρ' => by
      have hs0 : ε'.get (ξ .zero) = s := hξ .zero
      exact ⟨hs0 ▸ envSatG_get ℓ Pt ε' ρ' (ξ .zero) hρ',
        envSatG_renEnv ε ε' (fun ⦃_⦄ v => ξ (.succ v)) ρ' (fun _ v => hξ (.succ v)) hρ'⟩

/-- Semantic `compFitsW` + `SatG` obligation under `EnvFitsW` and `EnvSatG` (zero intermediate
`Caps` side conditions!). -/
@[expose] def SOKG {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (w : ℕ) (A : AnsPred I) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ε : AEnv Γ) (c : Comp O I Γ t) (U : Shp t) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
    compFitsW w (aEnc ℓ Pt) A c ρ ∧
      ∀ y ∈ gsupp I A (wireEval c ρ), SatG ℓ Pt t U y

theorem sokG_mono {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {c : Comp O I Γ t} {U₁ U₂ : Shp t}
    (hle : Shp.Le t U₁ U₂) (hc : SOKG w A ε c U₁) : SOKG w A ε c U₂ :=
  fun ρ hF hS =>
    let ⟨hf, hs⟩ := hc ρ hF hS
    ⟨hf, fun y hy => satG_mono t U₁ U₂ y hle (hs y hy)⟩

theorem sokG_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {ε' : AEnv Δ} {c : Comp O I Γ t} {U : Shp t}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ε'.get (ξ v) = ε.get v)
    (hc : SOKG w A ε c U) : SOKG w A ε' (c.renameM ξ) U :=
  fun ρ' hF' hS' => by
    have hget : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (renEnv ξ ρ').get v :=
      fun _ v => (renEnv_get ξ ρ' v).symm
    obtain ⟨hf, hs⟩ := hc (renEnv ξ ρ') (envFitsW_renEnv w (aEnc ℓ Pt) ξ ρ' hF')
      (envSatG_renEnv ε ε' ξ ρ' hξ hS')
    refine ⟨(compFitsW_renameM w (aEnc ℓ Pt) A c ξ (renEnv ξ ρ') ρ' hget).2 hf, ?_⟩
    rw [wireEval_renameM c ξ (renEnv ξ ρ') ρ' hget]
    exact hs

theorem sokG_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t} {U₁ : Shp a} {U : Shp t}
    (hc : SOKG w A ε c U₁) (hk : SOKG w A (.cons U₁ ε) k U) :
    SOKG w A ε (.bind c k) U :=
  fun ρ hF hS => by
    obtain ⟨fc, sc⟩ := hc ρ hF hS
    refine ⟨compFitsW_bindE hF fc fun x hx hFx => (hk (.cons x ρ) hFx ⟨sc x hx, hS⟩).1,
      fun y hy => ?_⟩
    obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
    have hFx : EnvFitsW w (aEnc ℓ Pt) (.cons x ρ) :=
      ⟨compFitsW_val w (aEnc ℓ Pt) A c ρ hF fc x hx, hF⟩
    exact (hk (.cons x ρ) hFx ⟨sc x hx, hS⟩).2 y hy'

theorem sokG_ite_expr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Uc Ud : Shp t}
    (hb : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ → exprFitsW w (aEnc ℓ Pt) b ρ)
    (hc : SOKG w A ε c Uc) (hd : SOKG w A ε d Ud) :
    SOKG w A ε (.ite b c d) (Shp.max t Uc Ud) :=
  fun ρ hF hS => by
    refine ⟨compFitsW_iteE (hb ρ hF hS) (fun _ => (hc ρ hF hS).1) (fun _ => (hd ρ hF hS).1),
      fun y hy => ?_⟩
    simp only [wireEval] at hy
    split at hy
    · exact satG_max_left t Uc Ud y ((hc ρ hF hS).2 y hy)
    · exact satG_max_right t Uc Ud y ((hd ρ hF hS).2 y hy)

theorem sokG_caseOpt_expr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Se : Shp a} {Un Us : Shp t}
    (he : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ SatG ℓ Pt (.opt a) Se (e.eval ρ))
    (hn : SOKG w A ε n Un) (hs : SOKG w A (.cons Se ε) s Us) :
    SOKG w A ε (.caseOpt e n s) (Shp.max t Un Us) :=
  fun ρ hF hS => by
    obtain ⟨fe, se⟩ := he ρ hF hS
    refine ⟨compFitsW_caseOptE hF fe (fun _ => (hn ρ hF hS).1)
      (fun x hx hFx => by rw [hx] at se; exact (hs (.cons x ρ) hFx ⟨se, hS⟩).1), fun y hy => ?_⟩
    simp only [wireEval] at hy
    rcases hx : e.eval ρ with _ | x
    · rw [hx] at hy
      exact satG_max_left t Un Us y ((hn ρ hF hS).2 y hy)
    · rw [hx] at se hy
      have hve := exprFitsW_val w (aEnc ℓ Pt) e ρ hF fe
      have hvx : ValFitsW w (aEnc ℓ Pt) a x := by simpa [ValFitsW, hx] using hve
      exact satG_max_right t Un Us y ((hs (.cons x ρ) ⟨hvx, hF⟩ ⟨se, hS⟩).2 y hy)

theorem sokG_caseSum_expr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Se : Shp (.sum a b)} {Ul Ur : Shp t}
    (he : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ SatG ℓ Pt (.sum a b) Se (e.eval ρ))
    (hl : SOKG w A (.cons Se.1 ε) l Ul) (hr : SOKG w A (.cons Se.2 ε) r Ur) :
    SOKG w A ε (.caseSum e l r) (Shp.max t Ul Ur) :=
  fun ρ hF hS => by
    obtain ⟨fe, se⟩ := he ρ hF hS
    refine ⟨compFitsW_caseSumE hF fe
      (fun x hx hFx => by rw [hx] at se; exact (hl (.cons x ρ) hFx ⟨se, hS⟩).1)
      (fun y hy hFy => by rw [hy] at se; exact (hr (.cons y ρ) hFy ⟨se, hS⟩).1), fun z hz => ?_⟩
    simp only [wireEval] at hz
    have hve := exprFitsW_val w (aEnc ℓ Pt) e ρ hF fe
    rcases hx : e.eval ρ with x | y
    · rw [hx] at se hz
      have hvx : ValFitsW w (aEnc ℓ Pt) a x := by simpa [ValFitsW, hx] using hve
      exact satG_max_left t Ul Ur z ((hl (.cons x ρ) ⟨hvx, hF⟩ ⟨se, hS⟩).2 z hz)
    · rw [hx] at se hz
      have hvy : ValFitsW w (aEnc ℓ Pt) b y := by simpa [ValFitsW, hx] using hve
      exact satG_max_right t Ul Ur z ((hr (.cons y ρ) ⟨hvy, hF⟩ ⟨se, hS⟩).2 z hz)

theorem sokG_findM_expr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool} {Sl : Shp (.list a)}
    (hK : Fits w K)
    (hl : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
      exprFitsW w (aEnc ℓ Pt) l ρ ∧ SatG ℓ Pt (.list a) Sl (l.eval ρ))
    (hp : SOKG w A (.cons Sl.2 ε) p ()) :
    SOKG w A ε (.findM K l p) Sl.2 :=
  fun ρ hF hS => by
    obtain ⟨fl, sl⟩ := hl ρ hF hS
    refine ⟨compFitsW_findME hF hK fl fun x hx hFx =>
      (hp (.cons x ρ) hFx ⟨sl.2 x (List.mem_of_mem_take hx), hS⟩).1, fun y hy => ?_⟩
    simp only [wireEval] at hy
    rcases y with _ | v
    · trivial
    · exact sl.2 v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy))

theorem sokG_anyM_expr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool} {Sl : Shp (.list a)}
    (hK : Fits w K)
    (hl : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
      exprFitsW w (aEnc ℓ Pt) l ρ ∧ SatG ℓ Pt (.list a) Sl (l.eval ρ))
    (hp : SOKG w A (.cons Sl.2 ε) p ()) :
    SOKG w A ε (.anyM K l p) () :=
  fun ρ hF hS => by
    obtain ⟨fl, sl⟩ := hl ρ hF hS
    exact ⟨compFitsW_anyME hF hK fl fun x hx hFx =>
      (hp (.cons x ρ) hFx ⟨sl.2 x (List.mem_of_mem_take hx), hS⟩).1, fun _ _ => trivial⟩

theorem sokG_mapM_expr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr O Γ (.list a)} {f : Comp O I (a :: Γ) b}
    {Sl : Shp (.list a)} {Uf : Shp b}
    (hK : Fits w K)
    (hl : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
      exprFitsW w (aEnc ℓ Pt) l ρ ∧ SatG ℓ Pt (.list a) Sl (l.eval ρ))
    (hf : SOKG w A (.cons Sl.2 ε) f Uf) :
    SOKG w A ε (.mapM K l f) ((min K Sl.1 : ℕ), Uf) :=
  fun ρ hF hS => by
    obtain ⟨fl, sl⟩ := hl ρ hF hS
    have hvl := exprFitsW_val w (aEnc ℓ Pt) l ρ hF fl
    refine ⟨compFitsW_mapME hF hK fl fun x hx hFx =>
      (hf (.cons x ρ) hFx ⟨sl.2 x (List.mem_of_mem_take hx), hS⟩).1, fun y hy => ?_⟩
    simp only [wireEval] at hy
    obtain ⟨hlen, hm⟩ := gsupp_mapML_mem A _ _ y hy
    refine ⟨by rw [hlen, List.length_take]; exact min_le_min le_rfl sl.1, fun z hz => ?_⟩
    obtain ⟨x, hx, hzx⟩ := hm z hz
    have hxm := List.mem_of_mem_take hx
    exact (hf (.cons x ρ) ⟨hvl.2 x hxm, hF⟩ ⟨sl.2 x hxm, hS⟩).2 z hzx

theorem sokG_iter_expr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {n : ℕ} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    {Se : Shp t} (sh : ℕ → Shp t) {U : Shp t}
    (hn : Fits w n)
    (he : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ SatG ℓ Pt t Se (e.eval ρ))
    (h0 : Shp.Le t Se (sh 0))
    (hb : ∀ j < n, SOKG w A (.cons (sh j) ε) body (sh (j + 1)))
    (hout : Shp.Le t (sh n) U) :
    SOKG w A ε (.iter n e body) U :=
  fun ρ hF hS => by
    obtain ⟨fe, se⟩ := he ρ hF hS
    have hve := exprFitsW_val w (aEnc ℓ Pt) e ρ hF fe
    have hfit : compFitsW w (aEnc ℓ Pt) A (.iter n e body) ρ :=
      compFitsW_iterInvE (fun j a => SatG ℓ Pt t (sh j) a) hF hn fe
        (satG_mono t Se (sh 0) _ h0 se)
        fun j hj a ha hFa => hb j hj (.cons a ρ) hFa ⟨ha, hS⟩
    refine ⟨hfit, fun y hy => ?_⟩
    simp only [wireEval] at hy
    have hinv : ∀ j ≤ n, ∀ a ∈ gsupp I A (iterM (fun a' => wireEval body (.cons a' ρ)) j (e.eval ρ)),
        ValFitsW w (aEnc ℓ Pt) t a ∧ SatG ℓ Pt t (sh j) a := by
      intro j
      induction j with
      | zero =>
          intro _ a ha
          cases mem_gsupp_pure ha
          exact ⟨hve, satG_mono t Se (sh 0) _ h0 se⟩
      | succ j ih =>
          intro hj a ha
          rw [Computational.Proofs.WordRAM.Compile.CompFitsVal.iterM_succ_right] at ha
          obtain ⟨a₀, ha₀, hstep⟩ := mem_gsupp_bind ha
          obtain ⟨hva₀, hsa₀⟩ := ih (by omega) a₀ ha₀
          obtain ⟨hbf, hbs⟩ := hb j (by omega) (.cons a₀ ρ) ⟨hva₀, hF⟩ ⟨hsa₀, hS⟩
          exact ⟨compFitsW_val w (aEnc ℓ Pt) A body (.cons a₀ ρ) ⟨hva₀, hF⟩ hbf a hstep,
            hbs a hstep⟩
    exact satG_mono t (sh n) U y hout (hinv n le_rfl y hy).2

/-- Output shape of `atomicE2EOps` ops (pure ops via `e2ePureHooksG`, tabled ops via `modelRawTbl` +
`pqxdhRawPost`). -/
@[expose] def e2eTblOpShp (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) →
      Shp ((atomicE2EOps ℓ (Pt := Pt) P C K decT encT).dom o) →
      Shp ((atomicE2EOps ℓ (Pt := Pt) P C K decT encT).cod o)
  | .inl (.inl p), s => (e2ePureHooksG ℓ Pt).opShp p s
  | .inl (.inr .decEncCheck), _ | .inl (.inr .checkRatchetKeyOnCurve), _ => ()
  | .inr (.inl (.inl .ptEncPk)), _ => (2, 256)
  | .inr (.inl (.inr .ptDecPk)), _ => (1, 512)
  | .inr (.inr (.inl .aes256CbcEnc)), _ => (ℓ + 150, 9 * ℓ + 1024)
  | .inr (.inr (.inl .aes256CbcDec)), _ => (ℓ / 32 + 1, 8 * ℓ)
  | .inr (.inr (.inl .signalMsgEncode)), _ => (2 * ℓ + 950, 18 * ℓ + 8192)
  | .inr (.inr (.inl .sessionKeyPairGen)), _ => ((2, 256), (1, 256))
  | .inr (.inr (.inl .sessionRootCreateChain)), _ => ((1, 256), (1, 256))
  | .inr (.inr (.inl .chainStep)), _ => (((1, 256), (1, 32)), (1, 256))
  | .inr (.inr (.inl .deriveMsgKeys)), _ => ((1, 256), ((1, 256), ((1, 128), (1, 32))))
  | .inr (.inr (.inl .signalMsgVerifyMac)), _ => ()
  | .inr (.inr (.inl (.hmacSha256Op _))), _ => (1, 256)
  | .inr (.inr (.inl .aes256EncBlock)), _ | .inr (.inr (.inl .aes256DecBlock)), _ => (1, 128)
  | .inr (.inr (.inr (.inl .spqrV1InitOp))), _ => (228, 2 ^ 16)
  | .inr (.inr (.inr (.inl osp))), _ =>
      ofCapTight ℓ
        (e2eOpGuardCap ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inr (.inr (.inr (.inl osp)))))
        0 (AtomicSpqrKemOp.cod ℓ Pt osp)
  | .inr (.inr (.inr (.inr .x25519))), _
  | .inr (.inr (.inr (.inr .x25519Base))), _
  | .inr (.inr (.inr (.inr .pow8))), _
  | .inr (.inr (.inr (.inr .sigPkGen))), _ => (1, 9 * 32 + 1)
  | .inr (.inr (.inr (.inr .isCanonical))), _ | .inr (.inr (.inr (.inr .sigVerify))), _ => ()
  | .inr (.inr (.inr (.inr .sigSign))), _ => (1, 9 * 64 + 1)
  | .inr (.inr (.inr (.inr .kemKeyGen))), _ => ((1, 9 * 1568 + 1), (1, 9 * 3168 + 1))
  | .inr (.inr (.inr (.inr .kemEncaps))), _ => ((1, 9 * 32 + 1), (1, 9 * 1568 + 1))
  | .inr (.inr (.inr (.inr .kemDecaps))), _ => (1, 9 * 32 + 1)
  | .inr (.inr (.inr (.inr .hkdfDerive96))), _ =>
      ((1, 9 * 32 + 1), ((1, 9 * 32 + 1), (1, 9 * 32 + 1)))

@[expose] def e2ePreOpObl (w ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) →
      Shp ((atomicE2EOps ℓ (Pt := Pt) P C K decT encT).dom o) → Prop
  | .inl (.inl p), s =>
      Caps w (AtomicPureOp.cod ℓ Pt p) ((e2ePureHooksG ℓ Pt).opShp p s) ∧
        Fits w (opFitsK * w * ((e2ePureHooksG ℓ Pt).opIo p s + 1))
  | o', _ => isNonHmacE2EOp o' = true

/-- Pre-lift abstract expression evaluator on `atomicE2EOps`. -/
@[expose] def aExprPre (w ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      AEnv Γ →
      Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t →
      Shp t × Prop
  | _, _, ε, .var v => (ε.get v, True)
  | _, _, _, .unit => ((), True)
  | _, _, _, .bool _ => ((), True)
  | _, _, _, .nat n => (n, Fits w n)
  | _, _, ε, .add a b =>
      let ra := aExprPre w ℓ MP ε a; let rb := aExprPre w ℓ MP ε b
      (ra.1 + rb.1, ra.2 ∧ rb.2 ∧ Fits w (ra.1 + rb.1))
  | _, _, ε, .sub a b =>
      let ra := aExprPre w ℓ MP ε a; let rb := aExprPre w ℓ MP ε b
      (ra.1, ra.2 ∧ rb.2)
  | _, _, ε, .mulK k a =>
      let ra := aExprPre w ℓ MP ε a
      (k * ra.1, Fits w k ∧ ra.2 ∧ Fits w (k * ra.1))
  | _, _, ε, .divK k a =>
      let ra := aExprPre w ℓ MP ε a
      (ra.1 / k, Fits w k ∧ ra.2)
  | _, _, ε, .modK k a =>
      let ra := aExprPre w ℓ MP ε a
      (if k = 0 then ra.1 else min ra.1 (k - 1), Fits w k ∧ ra.2)
  | _, _, ε, .lt a b | _, _, ε, .eqN a b | _, _, ε, .and a b =>
      ((), (aExprPre w ℓ MP ε a).2 ∧ (aExprPre w ℓ MP ε b).2)
  | _, _, ε, .not a => ((), (aExprPre w ℓ MP ε a).2)
  | _, t, ε, .ite c a b =>
      let ra := aExprPre w ℓ MP ε a; let rb := aExprPre w ℓ MP ε b
      (Shp.max t ra.1 rb.1, (aExprPre w ℓ MP ε c).2 ∧ ra.2 ∧ rb.2)
  | _, _, ε, .pair a b =>
      let ra := aExprPre w ℓ MP ε a; let rb := aExprPre w ℓ MP ε b
      ((ra.1, rb.1), ra.2 ∧ rb.2)
  | _, _, ε, .fst a => let ra := aExprPre w ℓ MP ε a; (ra.1.1, ra.2)
  | _, _, ε, .snd a => let ra := aExprPre w ℓ MP ε a; (ra.1.2, ra.2)
  | _, .sum _ u, ε, .inl a =>
      let ra := aExprPre w ℓ MP ε a; ((ra.1, Shp.zero u), ra.2)
  | _, .sum t _, ε, .inr a =>
      let ra := aExprPre w ℓ MP ε a; ((Shp.zero t, ra.1), ra.2)
  | _, .opt t, _, .none => (Shp.zero t, True)
  | _, .opt t, ε, .some a =>
      let ra := aExprPre w ℓ MP ε a; (show Shp t from ra.1, ra.2)
  | _, u, ε, .caseOpt (t := t) e n s =>
      let re := aExprPre w ℓ MP ε e
      let rn := aExprPre w ℓ MP ε n
      let rs := aExprPre w ℓ MP (.cons (show Shp t from re.1) ε) s
      (Shp.max u rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | _, v, ε, .caseSum e l r =>
      let re := aExprPre w ℓ MP ε e
      let rl := aExprPre w ℓ MP (.cons re.1.1 ε) l
      let rr := aExprPre w ℓ MP (.cons re.1.2 ε) r
      (Shp.max v rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | _, _, ε, .letE e b =>
      let re := aExprPre w ℓ MP ε e
      let rb := aExprPre w ℓ MP (.cons re.1 ε) b
      (rb.1, re.2 ∧ rb.2)
  | _, _, ε, .op o a =>
      let ra := aExprPre w ℓ MP ε a
      (e2eTblOpShp ℓ o ra.1, ra.2 ∧ e2ePreOpObl w ℓ o ra.1)
  | _, .list t, _, .nil => (((0 : ℕ), Shp.zero t), True)
  | _, .list t, ε, .cons a b =>
      let ra := aExprPre w ℓ MP ε a; let rb := aExprPre w ℓ MP ε b
      (((rb.1.1 + 1 : ℕ), Shp.max t ra.1 rb.1.2), ra.2 ∧ rb.2 ∧ Fits w (rb.1.1 + 1))
  | _, _, ε, .len a => let ra := aExprPre w ℓ MP ε a; (ra.1.1, ra.2)
  | _, _, ε, .take a b =>
      let ra := aExprPre w ℓ MP ε a; let rb := aExprPre w ℓ MP ε b
      (((min ra.1 rb.1.1 : ℕ), rb.1.2), ra.2 ∧ rb.2)
  | _, .list t, ε, .appendL K a b =>
      let ra := aExprPre w ℓ MP ε a; let rb := aExprPre w ℓ MP ε b
      (((min K (ra.1.1 + rb.1.1) : ℕ), Shp.max t ra.1.2 rb.1.2), Fits w K ∧ ra.2 ∧ rb.2)
  | _, _, ε, .findB K l p =>
      let rl := aExprPre w ℓ MP ε l
      (rl.1.2, Fits w K ∧ rl.2 ∧ (aExprPre w ℓ MP (.cons rl.1.2 ε) p).2)
  | _, _, ε, .anyB K l p =>
      let rl := aExprPre w ℓ MP ε l
      ((), Fits w K ∧ rl.2 ∧ (aExprPre w ℓ MP (.cons rl.1.2 ε) p).2)
  | _, _, ε, .mapB K l f =>
      let rl := aExprPre w ℓ MP ε l
      let rf := aExprPre w ℓ MP (.cons rl.1.2 ε) f
      (((min K rl.1.1 : ℕ), rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | _, u, ε, .foldrB K l z f =>
      let rl := aExprPre w ℓ MP ε l; let rz := aExprPre w ℓ MP ε z
      let B := fun s => aExprPre w ℓ MP (.cons rl.1.2 (.cons s ε)) f
      (loopShp u B rz.1 (min K rl.1.1),
        qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.foldrB K l z f) = true ∧
          Fits w K ∧ rl.2 ∧ rz.2 ∧ loopOk u B rz.1 (min K rl.1.1) (fun _ => True))
  | _, .tbl t, ε, .tconst a =>
      let ra := aExprPre w ℓ MP ε a
      (show Shp (.tbl t) from ra.1, ra.2)
  | _, _, ε, .tget m i =>
      let rm := aExprPre w ℓ MP ε m
      (rm.1, rm.2 ∧ (aExprPre w ℓ MP ε i).2)
  | _, .tbl t, ε, .tset m i a =>
      let rm := aExprPre w ℓ MP ε m; let ra := aExprPre w ℓ MP ε a
      (Shp.max t rm.1 ra.1, rm.2 ∧ (aExprPre w ℓ MP ε i).2 ∧ ra.2)

theorem envSatG_cons {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {sa : Shp a} {ε : AEnv Γ} {x : a.denote} {ρ : Env Γ}
    (hx : SatG ℓ Pt a sa x) (hρ : EnvSatG ℓ Pt ε ρ) :
    EnvSatG ℓ Pt (.cons sa ε) (.cons x ρ) :=
  ⟨hx, hρ⟩

/-- Direct soundness of `aExprPre` on `qFree` expressions (no tabled ops). -/
theorem aExprPre_sound_qFree {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
      (ε : AEnv Γ) (ρ : Env Γ),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true →
      EnvSatG ℓ Pt ε ρ → (aExprPre w ℓ MP ε e).2 →
        exprFitsW w (aEnc ℓ Pt) e ρ ∧ SatG ℓ Pt t (aExprPre w ℓ MP ε e).1 (e.eval ρ) := by
  intro Γ t e
  induction e with
  | var v => intro ε ρ _ hρ _; exact ⟨trivial, envSatG_get ℓ Pt ε ρ v hρ⟩
  | unit | bool _ | none => intro _ _ _ _ _; exact ⟨trivial, trivial⟩
  | nil => intro _ _ _ _ _; exact ⟨trivial, Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | nat _ => intro _ _ _ _ hok; exact ⟨hok, le_rfl⟩
  | add a b iha ihb =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fa, sa⟩ := iha ε ρ hq1 hρ hok.1
      obtain ⟨fb, sb⟩ := ihb ε ρ hq2 hρ hok.2.1
      exact ⟨⟨fa, fb, Nat.lt_of_le_of_lt (Nat.add_le_add sa sb) hok.2.2⟩, Nat.add_le_add sa sb⟩
  | sub a b iha ihb =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fa, sa⟩ := iha ε ρ hq1 hρ hok.1
      exact ⟨⟨fa, (ihb ε ρ hq2 hρ hok.2).1⟩, (Nat.sub_le _ _).trans sa⟩
  | mulK k a iha =>
      intro ε ρ hqf hρ hok
      obtain ⟨fa, sa⟩ := iha ε ρ hqf hρ hok.2.1
      exact ⟨⟨hok.1, fa, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k sa) hok.2.2⟩,
        Nat.mul_le_mul_left k sa⟩
  | divK k a iha =>
      intro ε ρ hqf hρ hok
      obtain ⟨fa, sa⟩ := iha ε ρ hqf hρ hok.2
      exact ⟨⟨hok.1, fa⟩, Nat.div_le_div_right sa⟩
  | modK k a iha =>
      intro ε ρ hqf hρ hok
      obtain ⟨fa, sa⟩ := iha ε ρ hqf hρ hok.2
      refine ⟨⟨hok.1, fa⟩, ?_⟩
      dsimp only [Expr.eval, aExprPre]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [↓reduceIte, Nat.mod_zero]; exact sa
      · rw [ite_eq_right (Nat.ne_of_gt hk)]
        exact le_min ((Nat.mod_le _ k).trans sa) (Nat.le_pred_of_lt (Nat.mod_lt _ hk))
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      exact ⟨⟨(iha ε ρ hq1 hρ hok.1).1, (ihb ε ρ hq2 hρ hok.2).1⟩, trivial⟩
  | not a iha =>
      intro ε ρ hqf hρ hok
      exact ⟨(iha ε ρ hqf hρ hok).1, trivial⟩
  | ite c a b ihc iha ihb =>
      intro ε ρ hqf hρ hok
      have ⟨h12, hqb⟩ := Bool.and_eq_true_iff.1 hqf
      have ⟨hqc, hqa⟩ := Bool.and_eq_true_iff.1 h12
      obtain ⟨fc, _⟩ := ihc ε ρ hqc hρ hok.1
      obtain ⟨fa, sa⟩ := iha ε ρ hqa hρ hok.2.1
      obtain ⟨fb, sb⟩ := ihb ε ρ hqb hρ hok.2.2
      refine ⟨⟨fc, by split <;> assumption⟩, ?_⟩
      simp only [Expr.eval]
      split
      · exact satG_max_left _ _ _ _ sa
      · exact satG_max_right _ _ _ _ sb
  | pair a b iha ihb =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fa, sa⟩ := iha ε ρ hq1 hρ hok.1
      obtain ⟨fb, sb⟩ := ihb ε ρ hq2 hρ hok.2
      exact ⟨⟨fa, fb⟩, sa, sb⟩
  | fst a iha =>
      intro ε ρ hqf hρ hok
      obtain ⟨fa, sa⟩ := iha ε ρ hqf hρ hok
      exact ⟨fa, sa.1⟩
  | snd a iha =>
      intro ε ρ hqf hρ hok
      obtain ⟨fa, sa⟩ := iha ε ρ hqf hρ hok
      exact ⟨fa, sa.2⟩
  | inl a iha | inr a iha | some a iha | tconst a iha =>
      intro ε ρ hqf hρ hok
      obtain ⟨fa, sa⟩ := iha ε ρ hqf hρ hok
      first | exact ⟨fa, sa⟩ | exact ⟨fa, fun _ => sa⟩
  | caseOpt e n s ihe ihn ihs =>
      intro ε ρ hqf hρ hok
      have ⟨h12, hqs⟩ := Bool.and_eq_true_iff.1 hqf
      have ⟨hqe, hqn⟩ := Bool.and_eq_true_iff.1 h12
      obtain ⟨fe, se⟩ := ihe ε ρ hqe hρ hok.1
      refine ⟨⟨fe, ?_⟩, ?_⟩
      · rcases hx : e.eval ρ with _ | x
        · exact (ihn ε ρ hqn hρ hok.2.1).1
        · rw [hx] at se
          exact (ihs (.cons _ ε) (.cons x ρ) hqs (envSatG_cons se hρ) hok.2.2).1
      · simp only [Expr.eval]
        rcases hx : e.eval ρ with _ | x
        · exact satG_max_left _ _ _ _ (ihn ε ρ hqn hρ hok.2.1).2
        · rw [hx] at se
          exact satG_max_right _ _ _ _
            (ihs (.cons _ ε) (.cons x ρ) hqs (envSatG_cons se hρ) hok.2.2).2
  | caseSum e l r ihe ihl ihr =>
      intro ε ρ hqf hρ hok
      have ⟨h12, hqr⟩ := Bool.and_eq_true_iff.1 hqf
      have ⟨hqe, hql⟩ := Bool.and_eq_true_iff.1 h12
      obtain ⟨fe, se⟩ := ihe ε ρ hqe hρ hok.1
      refine ⟨⟨fe, ?_⟩, ?_⟩
      · rcases hx : e.eval ρ with x | y
        · rw [hx] at se
          exact (ihl (.cons _ ε) (.cons x ρ) hql (envSatG_cons se hρ) hok.2.1).1
        · rw [hx] at se
          exact (ihr (.cons _ ε) (.cons y ρ) hqr (envSatG_cons se hρ) hok.2.2).1
      · simp only [Expr.eval]
        rcases hx : e.eval ρ with x | y
        · rw [hx] at se
          exact satG_max_left _ _ _ _
            (ihl (.cons _ ε) (.cons x ρ) hql (envSatG_cons se hρ) hok.2.1).2
        · rw [hx] at se
          exact satG_max_right _ _ _ _
            (ihr (.cons _ ε) (.cons y ρ) hqr (envSatG_cons se hρ) hok.2.2).2
  | letE e b ihe ihb =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fe, se⟩ := ihe ε ρ hq1 hρ hok.1
      obtain ⟨fb, sb⟩ := ihb (.cons _ ε) (.cons (e.eval ρ) ρ) hq2 (envSatG_cons se hρ) hok.2
      exact ⟨⟨fe, fb⟩, sb⟩
  | op o a iha =>
      intro ε ρ hqf hρ hok
      obtain ⟨hnotTbl, hqa⟩ := Bool.and_eq_true_iff.1 hqf
      rcases o with (p | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
      · obtain ⟨fa, sa⟩ := iha ε ρ hqa hρ hok.1
        obtain ⟨sout, hio⟩ := e2ePureHooksG_sound hw64 hw192 hPt p _ (a.eval ρ) sa hok.2.2
        exact ⟨⟨fa, valFitsW_of_satG _ _ _ hok.2.1 sout,
          Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio 1)) hok.2.2⟩,
          sout⟩
      all_goals simp [modelRawTbl, e2eRawTbl] at hnotTbl
  | cons a b iha ihb =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fa, sa⟩ := iha ε ρ hq1 hρ hok.1
      obtain ⟨fb, sb⟩ := ihb ε ρ hq2 hρ hok.2.1
      refine ⟨⟨fa, fb, Nat.lt_of_le_of_lt (Nat.add_le_add_right sb.1 1) hok.2.2⟩,
        Nat.add_le_add_right sb.1 1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact satG_max_left _ _ _ _ sa
      · exact satG_max_right _ _ _ _ (sb.2 x hx')
  | len a iha =>
      intro ε ρ hqf hρ hok
      obtain ⟨fa, sa⟩ := iha ε ρ hqf hρ hok
      exact ⟨fa, sa.1⟩
  | take a b iha ihb =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fa, sa⟩ := iha ε ρ hq1 hρ hok.1
      obtain ⟨fb, sb⟩ := ihb ε ρ hq2 hρ hok.2
      refine ⟨⟨fa, fb⟩, ?_, fun x hx => sb.2 x (List.mem_of_mem_take hx)⟩
      dsimp only [Expr.eval, aExprPre]
      rw [List.length_take]
      exact min_le_min sa sb.1
  | appendL K a b iha ihb =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fa, sa⟩ := iha ε ρ hq1 hρ hok.2.1
      obtain ⟨fb, sb⟩ := ihb ε ρ hq2 hρ hok.2.2
      refine ⟨⟨hok.1, fa, fb⟩,
        by simp only [Expr.eval, List.length_take, List.length_append]
           exact min_le_min le_rfl (Nat.add_le_add sa.1 sb.1),
        fun y hy => ?_⟩
      rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
      · exact satG_max_left _ _ _ _ (sa.2 y hy)
      · exact satG_max_right _ _ _ _ (sb.2 y hy)
  | findB K l p ihl ihp =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fl, sl⟩ := ihl ε ρ hq1 hρ hok.2.1
      refine ⟨⟨hok.1, fl, fun x hx =>
        (ihp (.cons _ ε) (.cons x ρ) hq2
          (envSatG_cons (sl.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2).1⟩, ?_⟩
      simp only [Expr.eval]
      rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
      · trivial
      · exact sl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | anyB K l p ihl ihp =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fl, sl⟩ := ihl ε ρ hq1 hρ hok.2.1
      exact ⟨⟨hok.1, fl, fun x hx =>
        (ihp (.cons _ ε) (.cons x ρ) hq2
          (envSatG_cons (sl.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2).1⟩,
        trivial⟩
  | mapB K l f ihl ihf =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fl, sl⟩ := ihl ε ρ hq1 hρ hok.2.1
      have hf := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihf (.cons _ ε) (.cons x ρ) hq2
          (envSatG_cons (sl.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2
      refine ⟨⟨hok.1, fl, fun x hx => (hf x hx).1⟩,
        by simp only [Expr.eval, List.length_map, List.length_take]; exact min_le_min le_rfl sl.1,
        fun y hy => ?_⟩
      simp only [Expr.eval, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (hf x hx).2
  | foldrB K l z f ihl ihz ihf =>
      intro ε ρ hqf hρ hok
      have ⟨h12, hqf'⟩ := Bool.and_eq_true_iff.1 hqf
      have ⟨hql, hqz⟩ := Bool.and_eq_true_iff.1 h12
      obtain ⟨fl, sl⟩ := ihl ε ρ hql hρ hok.2.2.1
      obtain ⟨fz, sz⟩ := ihz ε ρ hqz hρ hok.2.2.2.1
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2.2.2
      have hstep : ∀ j x acc, j < min K (aExprPre w ℓ MP ε l).1.1 → x ∈ (l.eval ρ).take K →
          SatG ℓ Pt _ (sh j) acc → exprFitsW w (aEnc ℓ Pt) f (.cons x (.cons acc ρ)) ∧
            SatG ℓ Pt _ (sh (j + 1)) (f.eval (.cons x (.cons acc ρ))) := by
        intro j x acc hj hx hacc
        obtain ⟨ff, sf⟩ := ihf (.cons _ (.cons _ ε)) (.cons x (.cons acc ρ)) hqf'
          (envSatG_cons (sl.2 x (List.mem_of_mem_take hx)) (envSatG_cons hacc hρ)) (hb j hj).1
        exact ⟨ff, satG_mono _ _ _ _ (hb j hj).2 sf⟩
      have hfold := foldr_idx (fun j b => SatG ℓ Pt _ (sh j) b) (fun x => x ∈ (l.eval ρ).take K)
        (fun y acc => f.eval (.cons y (.cons acc ρ))) (min K (aExprPre w ℓ MP ε l).1.1) (z.eval ρ)
        (satG_mono _ _ _ _ h0 sz) (fun j x b hj hx hb' => (hstep j x b hj hx hb').2)
      have hlen : ((l.eval ρ).take K).length ≤ min K (aExprPre w ℓ MP ε l).1.1 := by
        rw [List.length_take]; exact min_le_min le_rfl sl.1
      refine ⟨⟨hok.2.1, fl, fz, fun j x hx => ?_⟩,
        satG_mono _ _ _ _ (hout _ hlen) (hfold _ (fun y hy => hy) hlen)⟩
      have hxm : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
      have hjl : j < ((l.eval ρ).take K).length := by
        rcases Nat.lt_or_ge j ((l.eval ρ).take K).length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hx; cases hx
      have hdl : (((l.eval ρ).take K).drop (j + 1)).length < min K (aExprPre w ℓ MP ε l).1.1 := by
        rw [List.length_drop]; omega
      exact (hstep _ x _ hdl hxm (hfold _ (fun y hy => List.mem_of_mem_drop hy)
        (Nat.le_of_lt hdl))).1
  | tget m i ihm ihi =>
      intro ε ρ hqf hρ hok
      obtain ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.1 hqf
      obtain ⟨fm, sm⟩ := ihm ε ρ hq1 hρ hok.1
      exact ⟨⟨fm, (ihi ε ρ hq2 hρ hok.2).1⟩, sm _⟩
  | tset m i a ihm ihi iha =>
      intro ε ρ hqf hρ hok
      have ⟨h12, hqa⟩ := Bool.and_eq_true_iff.1 hqf
      have ⟨hqm, hqi⟩ := Bool.and_eq_true_iff.1 h12
      obtain ⟨fm, sm⟩ := ihm ε ρ hqm hρ hok.1
      obtain ⟨fa, sa⟩ := iha ε ρ hqa hρ hok.2.2
      refine ⟨⟨fm, (ihi ε ρ hqi hρ hok.2.1).1, fa⟩, fun j => ?_⟩
      simp only [Expr.eval]
      split
      · exact satG_max_right _ _ _ _ sa
      · exact satG_max_left _ _ _ _ (sm j)

/-! ### 3.3 `sokG_tabledOp`, `sokG_liftE`, `aCompPre`, `sokG_liftC`, & `SOKPre` -/

abbrev I_lift (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) :=
  withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))

abbrev A_lift (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) (capS : ℕ) : AnsPred (I_lift ℓ Pt MP w hw0) :=
  fun g => prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) capS (.inl g)

theorem pbTake_post_ok {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (k : ℕ+) (hk : k.val ≤ 3168) {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) Γ (PB k)) (ρ : Env Γ)
    (fe : exprFitsW w (aEnc ℓ Pt) e ρ)
    (hlen : (aEnc ℓ Pt (.pbytes k) (e.eval ρ)).length ≤ 2 ^ 17) :
    exprFitsW w (aEnc ℓ Pt) (e2ePbTake ℓ Pt P C K decT encT k k e) ρ ∧
      SatG ℓ Pt (PB k) (1, 9 * k.val + 1) ((e2ePbTake ℓ Pt P C K decT encT k k e).eval ρ) := by
  have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have htake : ((e.eval ρ).take k.val).length ≤ k.val := List.length_take_le _ _
  have hkc : k.val > 0 := k.pos
  have hblk_out : (((e.eval ρ).take k.val).length + k.val - 1) / k.val ≤ 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hkc).2 (by rw [Nat.succ_mul]; omega))
  have henc_out : (aEnc ℓ Pt (.pbytes k) ((e.eval ρ).take k.val)).length ≤ 9 * k.val + 1 := by
    rw [aEnc_pbytes_length]; omega
  have hsat : SatG ℓ Pt (PB k) (1, 9 * k.val + 1)
      ((e2ePbTake ℓ Pt P C K decT encT k k e).eval ρ) := ⟨hblk_out, henc_out⟩
  have hfit_out : ValFitsW w (aEnc ℓ Pt) (PB k)
      ((e2ePbTake ℓ Pt P C K decT encT k k e).eval ρ) :=
    Nat.lt_of_le_of_lt henc_out (by omega)
  have hlen' : 9 * (e.eval ρ).length + 1 ≤ 2 ^ 17 := by
    have := hlen; rw [aEnc_pbytes_length] at this; exact this
  have hblk_in : ((e.eval ρ).length + k.val - 1) / k.val ≤ 2 ^ 17 :=
    (Nat.div_le_self _ _).trans (by omega)
  have hSatIn : SatG ℓ Pt (PB k) ((2 ^ 17 : ℕ), (2 ^ 17 : ℕ)) (e.eval ρ) := ⟨hblk_in, hlen⟩
  have hOpFits : Fits w (opFitsK * w *
      ((e2ePureHooksG ℓ Pt).opIo (.pbytesTakeK k k) ((2 ^ 17 : ℕ), (2 ^ 17 : ℕ)) + 1)) := by
    have hio_le : (e2ePureHooksG ℓ Pt).opIo (.pbytesTakeK k k) ((2 ^ 17 : ℕ), (2 ^ 17 : ℕ)) ≤
        2 ^ 26 := by
      dsimp only [e2ePureHooksG, outerPureHooks, overrideHooks,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
        Computational.Proofs.WordRAM.Session.OuterDFSimHooks.isOuterPureExtra,
        Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
        Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
        Computational.Proofs.WordRAM.Compile.NatRangeHooks.fitB, Ty.ioCap, AtomicSort.ioCap,
        AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.cost, PB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hkm : k.val * (2 ^ 17 + (k.val + k.val)) ≤ 3168 * (2 ^ 17 + 6336) :=
        Nat.mul_le_mul hk (by omega)
      omega
    unfold Fits opFitsK
    have : 16 * w *
        ((e2ePureHooksG ℓ Pt).opIo (.pbytesTakeK k k) ((2 ^ 17 : ℕ), (2 ^ 17 : ℕ)) + 1) ≤
        16 * 192 * (2 ^ 26 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    omega
  obtain ⟨_, hio⟩ := e2ePureHooksG_sound hw64 hw192 hPt (.pbytesTakeK k k)
    ((2 ^ 17 : ℕ), (2 ^ 17 : ℕ)) (e.eval ρ) hSatIn hOpFits
  exact ⟨⟨fe, hfit_out,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio 1)) hOpFits⟩,
    hsat⟩

theorem sokG_tabledOp {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Γ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (s : Shp ((atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o)) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw64
    let io := (modelRawTbl ℓ Pt (SessG ℓ) MP o).get ho
    SOKG w (A_lift ℓ Pt MP w hw0 capS) (.cons s ε)
      (.bind (.query (I := I_lift ℓ Pt MP w hw0) (.inl ⟨o, ho⟩) (.var .zero))
        (.ret (io.postE Γ)))
      (e2eTblOpShp ℓ o s) := by
  intro hw0 io ρ' hF' hS'
  rcases ρ' with _ | ⟨x, ρ⟩
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt512 p).trans (by decide)
  have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hgCapLe : e2eOpGuardCap ℓ o ≤ 18 * ℓ + 2 ^ 23 := e2eOpGuardCap_le_18ell_23 ℓ o
  have hgCapFit : Fits w (e2eOpGuardCap ℓ o) := by
    unfold Fits at hcapFit ⊢; omega
  let codT := (e2eIface ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0)).cod
    (.inl (.inl ⟨o, ho⟩))
  have hRawA : ∀ y : ((I_lift ℓ Pt MP w hw0).cod (.inl ⟨o, ho⟩)).denote,
      A_lift ℓ Pt MP w hw0 capS (.inl ⟨o, ho⟩) x y →
      ValFitsW w (aEnc ℓ Pt) io.raw y ∧
        Sat (aEnc ℓ Pt) io.raw (ofCapAndNat (e2eOpGuardCap ℓ o) 0 io.raw) y ∧
        SatG ℓ Pt codT (ofCapTight ℓ (e2eOpGuardCap ℓ o) 0 codT) y := by
    intro y hAy
    dsimp only [A_lift, prefixLiftAnsPred] at hAy
    have hShort := (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 (hAy hnh)
    have hAdm : adm ℓ Pt codT = true := e2eOpCod_adm MP (e2eSessionTargetIfaceR ℓ Pt w hw0) o ho
    have hNoNat := e2eOpCod_noNatTag MP (e2eSessionTargetIfaceR ℓ Pt w hw0) o ho
    let y' : codT.denote := y
    have hLayEq :
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt codT (adm_noTbl codT hAdm)) y' =
          prefixWireAnsEnc ℓ Pt
            ((prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl ⟨o, ho⟩)) x)
            ((prefixWireBij ℓ Pt MP w hw0).ansFwd (.inl (.inl ⟨o, ho⟩)) x y) := by
      rw [sLayPt_layEnc_eq_sLay]
      have h1 := e2eOpCod_layEnc MP (e2eSessionTargetIfaceR ℓ Pt w hw0)
        (e2eSessionWireBijR ℓ Pt w hw0) o ho x y'
      simpa only [prefixWireBij] using h1.trans (by
        rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
        · exact Bool.noConfusion ho
        all_goals rfl)
    have hLen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt codT (adm_noTbl codT hAdm)) y').length ≤
        e2eOpGuardCap ℓ o := by
      rw [hLayEq]; exact hShort
    have hNl := natLeavesLt_of_layNoNatTag 1 _ hNoNat y'
    have hSat := sat_ofCapAndNat_of_layEnc codT hAdm y' hLen hNl
    have hSatT := satG_ofCapTight_of_layEnc codT hAdm y' hLen hNl
    exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w codT _ y'
      (caps_ofCapAndNat hgCapFit (Nat.two_pow_pos w) codT) hSat, hSat, hSatT⟩
  have hRaw : ∀ y ∈ gsupp (I_lift ℓ Pt MP w hw0) (A_lift ℓ Pt MP w hw0 capS)
      (wireEval (.query (I := I_lift ℓ Pt MP w hw0)
        (O := atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl ⟨o, ho⟩) (.var .zero)) (.cons x ρ)),
      ValFitsW w (aEnc ℓ Pt) io.raw y ∧
        Sat (aEnc ℓ Pt) io.raw (ofCapAndNat (e2eOpGuardCap ℓ o) 0 io.raw) y ∧
        SatG ℓ Pt codT (ofCapTight ℓ (e2eOpGuardCap ℓ o) 0 codT) y :=
    fun y hy => hRawA y (gsupp_query_inr_subset _ _ _ hy)
  have hPost : ∀ y : io.raw.denote,
      ValFitsW w (aEnc ℓ Pt) io.raw y →
      Sat (aEnc ℓ Pt) io.raw (ofCapAndNat (e2eOpGuardCap ℓ o) 0 io.raw) y →
      SatG ℓ Pt codT (ofCapTight ℓ (e2eOpGuardCap ℓ o) 0 codT) y →
        exprFitsW w (aEnc ℓ Pt) (io.postE Γ) (.cons y (.cons x ρ)) ∧
          SatG ℓ Pt _ (e2eTblOpShp ℓ o s) ((io.postE Γ).eval (.cons y (.cons x ρ))) := by
    intro y hyF hyS hyST
    have htop := get_top2Ren y x ρ
    suffices h0 : exprFitsW w (aEnc ℓ Pt) io.post (.cons y (.cons x .nil)) ∧
        SatG ℓ Pt _ (e2eTblOpShp ℓ o s) (io.post.eval (.cons y (.cons x .nil))) by
      exact ⟨(exprFitsW_renameM w (aEnc ℓ Pt) io.post top2Ren (.cons y (.cons x .nil))
        (.cons y (.cons x ρ)) htop).2 h0.1,
        by dsimp only [OpQ.postE]; rw [Expr.renameM_eval io.post htop]; exact h0.2⟩
    rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
    · exact Bool.noConfusion ho
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post,
        atomicE2EOps, _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPtEncOps,
        e2eTblOpShp, SatG, Sat, PK] at y hyF hyS ⊢
      let yPk : PublicKey := y
      refine ⟨trivial, le_rfl, ?_⟩
      change (BitCodec.encode yPk).length ≤ 256
      rw [pk_len]
    · dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post,
        atomicE2EOps, _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPtDecOps,
        e2eTblOpShp, SatG, Sat, _root_.ReductionDsl.PtT] at y hyF hyS ⊢
      refine ⟨trivial, ?_⟩
      rcases y with _ | p
      · trivial
      · exact ⟨le_rfl, hPt512 p⟩
    · cases os with
      | aes256CbcEnc =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eOpGuardCap, ofCapAndNat, e2eTblOpShp, SatG, Sat, B] at y hyF hyS ⊢
          refine ⟨trivial, ?_, hyS.2⟩
          have he : 9 * y.length + 1 ≤ 9 * ℓ + 1024 := by
            have := hyS.2; rw [aEnc_bytes_length] at this; exact this
          show (y.length + 31) / 32 ≤ ℓ + 150
          omega
      | aes256CbcDec =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eTblOpShp, SatG, Sat, PlainT] at y hyF hyS ⊢
          refine ⟨trivial, ?_⟩
          rcases y with _ | m
          · trivial
          · exact ⟨le_rfl, by change (BitCodec.encode m).length ≤ 8 * ℓ; rw [encode_plain_len]⟩
      | signalMsgEncode =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eOpGuardCap, ofCapAndNat, e2eTblOpShp, SatG, Sat, B] at y hyF hyS ⊢
          refine ⟨trivial, ?_, hyS.2⟩
          have he : 9 * y.length + 1 ≤ 18 * ℓ + 8192 := by
            have := hyS.2; rw [aEnc_bytes_length] at this; exact this
          show (y.length + 31) / 32 ≤ 2 * ℓ + 950
          omega
      | sessionKeyPairGen =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eTblOpShp, SatG, Sat, PK, BV256] at y hyF hyS ⊢
          exact ⟨trivial, ⟨le_rfl, by change (BitCodec.encode y.1).length ≤ 256; rw [pk_len]⟩,
            ⟨le_rfl, by change (BitCodec.encode y.2).length ≤ 256; rw [encode_bv_length]⟩⟩
      | sessionRootCreateChain =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eTblOpShp, SatG, Sat, BV256] at y hyF hyS ⊢
          refine ⟨trivial, ?_⟩
          rcases y with _ | ⟨a, b⟩
          · trivial
          · exact ⟨⟨le_rfl, by change (BitCodec.encode a).length ≤ 256; rw [encode_bv_length]⟩,
              ⟨le_rfl, by change (BitCodec.encode b).length ≤ 256; rw [encode_bv_length]⟩⟩
      | chainStep =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eTblOpShp, SatG, Sat, BV256, U32] at y hyF hyS ⊢
          refine ⟨trivial, ?_⟩
          rcases y with _ | ⟨⟨a, c⟩, b⟩
          · trivial
          · exact ⟨⟨⟨le_rfl, by change (BitCodec.encode a).length ≤ 256; rw [encode_bv_length]⟩,
              ⟨le_rfl, by change (BitCodec.encode c).length ≤ 32; rw [encode_bv_length]⟩⟩,
              ⟨le_rfl, by change (BitCodec.encode b).length ≤ 256; rw [encode_bv_length]⟩⟩
      | deriveMsgKeys =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eTblOpShp, SatG, Sat, BV256, BV128, U32] at y hyF hyS ⊢
          rcases y with ⟨k1, ⟨k2, ⟨k3, k4⟩⟩⟩
          exact ⟨trivial,
            ⟨le_rfl, by change (BitCodec.encode k1).length ≤ 256; rw [encode_bv_length]⟩,
            ⟨le_rfl, by change (BitCodec.encode k2).length ≤ 256; rw [encode_bv_length]⟩,
            ⟨le_rfl, by change (BitCodec.encode k3).length ≤ 128; rw [encode_bv_length]⟩,
            ⟨le_rfl, by change (BitCodec.encode k4).length ≤ 32; rw [encode_bv_length]⟩⟩
      | signalMsgVerifyMac => exact ⟨trivial, trivial⟩
      | hmacSha256Op _ =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eTblOpShp, SatG, Sat, BV256] at y hyF hyS ⊢
          exact ⟨trivial, le_rfl, by change (BitCodec.encode y).length ≤ 256; rw [encode_bv_length]⟩
      | aes256EncBlock | aes256DecBlock =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSymOp.cod,
            e2eTblOpShp, SatG, Sat, BV128] at y hyF hyS ⊢
          exact ⟨trivial, le_rfl, by change (BitCodec.encode y).length ≤ 128; rw [encode_bv_length]⟩
    · cases osp with
      | spqrV1InitOp =>
          dsimp only [io, modelRawTbl, e2eRawTbl, Option.get, OpQ.raw, OpQ.post, AtomicSpqrKemOp.cod,
            e2eOpGuardCap, ofCapAndNat, e2eTblOpShp, SatG, Sat, B] at y hyF hyS ⊢
          refine ⟨trivial, ?_, hyS.2⟩
          have he : 9 * y.length + 1 ≤ 65536 := by
            have := hyS.2; rw [aEnc_bytes_length] at this; exact this
          show (y.length + 31) / 32 ≤ 228
          omega
      | _ => exact ⟨trivial, hyST⟩
    · cases op with
      | isCanonical | sigVerify =>
          dsimp only [io, modelRawTbl, e2eRawTbl, pqxdhRawEntry, pqxdhRawPost, Option.get, OpQ.raw,
            OpQ.post] at y hyF hyS ⊢
          exact ⟨trivial, trivial⟩
      | x25519 | x25519Base | sigPkGen =>
          dsimp only [io, modelRawTbl, e2eRawTbl, pqxdhRawEntry, pqxdhRawPost, Option.get, OpQ.raw,
            OpQ.post, AtomicPqxdhOp.cod, e2eOpGuardCap, ofCapAndNat, Sat] at y hyF hyS ⊢
          exact pbTake_post_ok hw64 hw192 hPt768 32 (by decide) (.var .zero) (.cons y (.cons x .nil))
            trivial (hyS.2.trans (by decide : 1024 ≤ 2 ^ 17))
      | pow8 =>
          dsimp only [io, modelRawTbl, e2eRawTbl, pqxdhRawEntry, pqxdhRawPost, Option.get, OpQ.raw,
            OpQ.post, AtomicPqxdhOp.cod, e2eOpGuardCap, ofCapAndNat, Sat] at y hyF hyS ⊢
          exact pbTake_post_ok hw64 hw192 hPt768 32 (by decide) (.var .zero) (.cons y (.cons x .nil))
            trivial hyS.2
      | sigSign =>
          dsimp only [io, modelRawTbl, e2eRawTbl, pqxdhRawEntry, pqxdhRawPost, Option.get, OpQ.raw,
            OpQ.post, AtomicPqxdhOp.cod, e2eOpGuardCap, ofCapAndNat, Sat] at y hyF hyS ⊢
          exact pbTake_post_ok hw64 hw192 hPt768 64 (by decide) (.var .zero) (.cons y (.cons x .nil))
            trivial (hyS.2.trans (by decide : 1024 ≤ 2 ^ 17))
      | kemKeyGen =>
          dsimp only [io, modelRawTbl, e2eRawTbl, pqxdhRawEntry, pqxdhRawPost, Option.get, OpQ.raw,
            OpQ.post, AtomicPqxdhOp.cod, e2eOpGuardCap, ofCapAndNat, Sat] at y hyF hyS ⊢
          have p1 := pbTake_post_ok (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) hw64 hw192 hPt768 1568 (by decide)
            (.fst (.var .zero)) (.cons y (.cons x .nil)) trivial
            (hyS.1.2.trans (by decide : 65536 ≤ 2 ^ 17))
          have p2 := pbTake_post_ok (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) hw64 hw192 hPt768 3168 (by decide)
            (.snd (.var .zero)) (.cons y (.cons x .nil)) trivial
            (hyS.2.2.trans (by decide : 65536 ≤ 2 ^ 17))
          exact ⟨⟨p1.1, p2.1⟩, p1.2, p2.2⟩
      | kemEncaps =>
          dsimp only [io, modelRawTbl, e2eRawTbl, pqxdhRawEntry, pqxdhRawPost, Option.get, OpQ.raw,
            OpQ.post, AtomicPqxdhOp.cod, e2eOpGuardCap, ofCapAndNat, Sat] at y hyF hyS ⊢
          rcases y with _ | ⟨ss, ct⟩
          · exact ⟨⟨trivial, trivial⟩, trivial⟩
          · let yOpt : (Ty.opt (.prod (PB (ℓ := ℓ) (Pt := Pt) 32)
              (PB (ℓ := ℓ) (Pt := Pt) 1568))).denote := some (ss, ct)
            have p1 := pbTake_post_ok (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) hw64 hw192 hPt768 32 (by decide)
              (.fst (.var .zero)) (.cons (ss, ct) (.cons yOpt (.cons x .nil))) trivial
              (hyS.1.2.trans (by decide : 65536 ≤ 2 ^ 17))
            have p2 := pbTake_post_ok (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) hw64 hw192 hPt768 1568 (by decide)
              (.snd (.var .zero)) (.cons (ss, ct) (.cons yOpt (.cons x .nil))) trivial
              (hyS.2.2.trans (by decide : 65536 ≤ 2 ^ 17))
            exact ⟨⟨trivial, p1.1, p2.1⟩, p1.2, p2.2⟩
      | kemDecaps =>
          dsimp only [io, modelRawTbl, e2eRawTbl, pqxdhRawEntry, pqxdhRawPost, Option.get, OpQ.raw,
            OpQ.post, AtomicPqxdhOp.cod, e2eOpGuardCap, ofCapAndNat, Sat] at y hyF hyS ⊢
          rcases y with _ | ss
          · exact ⟨⟨trivial, trivial⟩, trivial⟩
          · let yOpt : (Ty.opt (PB (ℓ := ℓ) (Pt := Pt) 32)).denote := some ss
            have hss : (aEnc ℓ Pt (.pbytes 32) ss).length ≤ 1024 := hyS.2
            have p1 := pbTake_post_ok (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) hw64 hw192 hPt768 32 (by decide)
              (.var .zero) (.cons ss (.cons yOpt (.cons x .nil))) trivial
              (hss.trans (by decide : 1024 ≤ 2 ^ 17))
            exact ⟨⟨trivial, p1.1⟩, p1.2⟩
      | hkdfDerive96 =>
          dsimp only [io, modelRawTbl, e2eRawTbl, pqxdhRawEntry, pqxdhRawPost, Option.get, OpQ.raw,
            OpQ.post, AtomicPqxdhOp.cod, _root_.ReductionDsl.drKeyT, e2eOpGuardCap, ofCapAndNat, Sat] at y hyF hyS ⊢
          have hy1 : (aEnc ℓ Pt (.pbytes 32) y.1).length ≤ 1024 := hyS.1.2
          have hy2 : (aEnc ℓ Pt (.pbytes 32) y.2.1).length ≤ 1024 := hyS.2.1.2
          have hy3 : (aEnc ℓ Pt (.pbytes 32) y.2.2).length ≤ 1024 := hyS.2.2.2
          have p1 := pbTake_post_ok (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) hw64 hw192 hPt768 32 (by decide)
            (.fst (.var .zero)) (.cons y (.cons x .nil)) trivial
            (hy1.trans (by decide : 1024 ≤ 2 ^ 17))
          have p2 := pbTake_post_ok (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) hw64 hw192 hPt768 32 (by decide)
            (.fst (.snd (.var .zero))) (.cons y (.cons x .nil)) trivial
            (hy2.trans (by decide : 1024 ≤ 2 ^ 17))
          have p3 := pbTake_post_ok (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) hw64 hw192 hPt768 32 (by decide)
            (.snd (.snd (.var .zero))) (.cons y (.cons x .nil)) trivial
            (hy3.trans (by decide : 1024 ≤ 2 ^ 17))
          exact ⟨⟨p1.1, p2.1, p3.1⟩, p1.2, p2.2, p3.2⟩
  refine ⟨compFitsW_bindE hF' (compFitsW_queryE trivial fun y hAy => (hRawA y hAy).1)
    fun y hy hFy => compFitsW_retE (hPost y (hRaw y hy).1 (hRaw y hy).2.1 (hRaw y hy).2.2).1,
    fun z hz => ?_⟩
  obtain ⟨y, hy, hz'⟩ := mem_gsupp_bind hz
  cases mem_gsupp_pure hz'
  exact (hPost y (hRaw y hy).1 (hRaw y hy).2.1 (hRaw y hy).2.2).2

theorem sokG_ret_qFree {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ε : AEnv Γ)
    (e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (hok : (aExprPre w ℓ MP ε e).2) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw64
    SOKG w (A_lift ℓ Pt MP w hw0 capS) ε (.ret e) (aExprPre w ℓ MP ε e).1 := by
  intro hw0 ρ _ hS
  obtain ⟨fe, se⟩ := aExprPre_sound_qFree MP hw64 hw192 hPt e ε ρ hqf hS hok
  exact ⟨fe, fun y hy => by cases mem_gsupp_pure hy; exact se⟩

theorem aenv_liftWk1 {S₀ : Sig} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {sa : Shp a} {sb : Shp b} {ε : AEnv Γ} :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u),
      (AEnv.cons sa (AEnv.cons sb ε)).get (liftRen (fun ⦃_⦄ w => .succ w) v) =
        (AEnv.cons sa ε).get v
  | _, .zero => rfl
  | _, .succ _ => rfl

theorem sokG_liftE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw64
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
      (ε : AEnv Γ),
      (aExprPre w ℓ MP ε e).2 →
        SOKG w (A_lift ℓ Pt MP w hw0 capS) ε
          (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e)
          (aExprPre w ℓ MP ε e).1 := by
  intro hw0 Γ t e
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt512 p).trans (by decide)
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  have hG : ∀ {Δ u} (ex : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Δ u)
      (c : Comp (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ)) tbl (noStbl _)) Δ u)
      (ε : AEnv Δ), (aExprPre w ℓ MP ε ex).2 →
      SOKG w (A_lift ℓ Pt MP w hw0 capS) ε c (aExprPre w ℓ MP ε ex).1 →
      SOKG w (A_lift ℓ Pt MP w hw0 capS) ε (guardQ tbl ex c) (aExprPre w ℓ MP ε ex).1 :=
    fun ex c ε hok hc => by
      by_cases hqf : qFree tbl ex = true
      · rw [guardQ, ite_eq_left hqf]; exact sokG_ret_qFree MP hw64 hw192 hPt768 ε ex hqf hok
      · rw [guardQ, ite_eq_right hqf]; exact hc
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      intro ε hok
      exact sokG_ret_qFree MP hw64 hw192 hPt768 ε _ rfl hok
  | mulK k a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.2.1)
        (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.mulK k (.var .zero)) rfl ⟨hok.1, trivial, hok.2.2⟩)
  | divK k a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.2)
        (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.divK k (.var .zero)) rfl ⟨hok.1, trivial⟩)
  | modK k a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.2)
        (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.modK k (.var .zero)) rfl ⟨hok.1, trivial⟩)
  | not a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok) (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.not (.var .zero)) rfl trivial)
  | fst a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok) (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.fst (.var .zero)) rfl trivial)
  | snd a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok) (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.snd (.var .zero)) rfl trivial)
  | @inl _ _ u a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok)
        (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.inl (u := u) (.var .zero)) rfl trivial)
  | @inr _ t _ a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok)
        (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.inr (t := t) (.var .zero)) rfl trivial)
  | some a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok) (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.some (.var .zero)) rfl trivial)
  | len a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok) (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.len (.var .zero)) rfl trivial)
  | tconst a iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok) (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.tconst (.var .zero)) rfl trivial)
  | add a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2.1))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.add (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial, hok.2.2⟩))
  | cons a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2.1))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.cons (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial, hok.2.2⟩))
  | appendL K a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.2.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2.2))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.appendL K (.var (.succ .zero)) (.var .zero)) rfl
            ⟨hok.1, trivial, trivial⟩))
  | sub a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.sub (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial⟩))
  | lt a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.lt (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial⟩))
  | eqN a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.eqN (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial⟩))
  | and a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.and (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial⟩))
  | pair a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.pair (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial⟩))
  | take a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.take (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial⟩))
  | tget a b iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (iha ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2))
          (sokG_ret_qFree MP hw64 hw192 hPt768 _ (.tget (.var (.succ .zero)) (.var .zero)) rfl
            ⟨trivial, trivial⟩))
  | tset m i a ihm ihi iha =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (ihm ε hok.1)
        (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihi ε hok.2.1))
          (sokG_bind (sokG_renameM (fun _ v => .succ (.succ v)) (fun _ _ => rfl) (iha ε hok.2.2))
            (sokG_ret_qFree MP hw64 hw192 hPt768 _
              (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)) rfl
              ⟨trivial, trivial, trivial⟩)))
  | ite c a b ihc iha ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (ihc ε hok.1)
        (sokG_ite_expr (fun _ _ _ => trivial)
          (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (iha ε hok.2.1))
          (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihb ε hok.2.2)))
  | caseOpt e n s ihe ihn ihs =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (ihe ε hok.1)
        (sokG_caseOpt_expr (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
          (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihn ε hok.2.1))
          (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihs (.cons _ ε) hok.2.2)))
  | caseSum e l r ihe ihl ihr =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (ihe ε hok.1)
        (sokG_caseSum_expr (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
          (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihl (.cons _ ε) hok.2.1))
          (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihr (.cons _ ε) hok.2.2)))
  | letE e b ihe ihb =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (ihe ε hok.1) (ihb (.cons _ ε) hok.2)
  | op o a iha =>
      intro ε hok; dsimp only [liftE]
      by_cases ho : (tbl o).isSome = true
      · rw [dite_eq_left ho]; dsimp only [aExprPre] at hok ⊢
        have hnh : isNonHmacE2EOp o = true := by
          rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
          · simp [tbl, modelRawTbl, e2eRawTbl] at ho
          all_goals exact hok.2
        exact sokG_bind (iha ε hok.1)
          (sokG_tabledOp MP hw64 hw192 hPt512 hcap8ℓ hcapFit ε o ho hnh _)
      · rw [dite_eq_right ho]
        by_cases hqf : qFree tbl (.op o a) = true
        · rw [guardQ, ite_eq_left hqf]; exact sokG_ret_qFree MP hw64 hw192 hPt768 ε _ hqf hok
        · rw [guardQ, ite_eq_right hqf]; dsimp only [aExprPre] at hok ⊢
          exact sokG_bind (iha ε hok.1)
            (sokG_ret_qFree MP hw64 hw192 hPt768 (.cons (aExprPre w ℓ MP ε a).1 ε)
              (.op o (.var .zero))
              (by dsimp only [qFree]; cases h : (tbl o).isSome <;> [rfl; exact False.elim (ho h)])
              ⟨trivial, hok.2⟩)
  | findB K l p ihl ihp =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (ihl ε hok.2.1)
        (sokG_findM_expr hok.1 (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
          (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihp (.cons _ ε) hok.2.2)))
  | anyB K l p ihl ihp =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (ihl ε hok.2.1)
        (sokG_anyM_expr hok.1 (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
          (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihp (.cons _ ε) hok.2.2)))
  | mapB K l f ihl ihf =>
      intro ε hok; refine hG _ _ ε hok ?_; dsimp only [aExprPre] at hok ⊢
      exact sokG_bind (ihl ε hok.2.1)
        (sokG_mapM_expr hok.1 (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
          (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihf (.cons _ ε) hok.2.2)))
  | foldrB K l z f _ _ _ =>
      intro ε hok; dsimp only [liftE]
      have hqf : qFree tbl (.foldrB K l z f) = true := hok.1
      rw [guardQ, ite_eq_left hqf]
      exact sokG_ret_qFree MP hw64 hw192 hPt768 ε _ hqf hok

/-- Output shape for `e2eSessionTargetIface` queries under `A_lift` (`capS ≥ 18 * ℓ + 2 ^ 26`). -/
@[expose] def ansShpSess (w ℓ capS : ℕ) {Pt : Type} :
    (g : E2ESessionTag) → Shp ((e2eSessionTargetIface ℓ Pt).cod g)
  | .tr => ((capS / 9) / 32 + 1, capS)
  | .ch => ((capS / 9) / 32 + 1, capS)
  | .dl => ((), ((2 ^ w - 1 : ℕ), ((2 ^ w - 1 : ℕ), ((ℓ / 32 + 1 : ℕ), 8 * ℓ))))
  | .ij => ((), ((2 ^ w - 1 : ℕ), ((2 ^ w - 1 : ℕ), ((ℓ / 32 + 1 : ℕ), 8 * ℓ))))
  | .cr => (0, capS)

/-- Output shape for `atomicBaseSamplers` / `e2eSessionReSampFn` samplers. -/
@[expose] def smpShpAtom (ℓ : ℕ) {Pt : Type} :
    (s : UniformSamplerTag AtomicBaseUnif) → Shp ((e2eSessionTargetIface ℓ Pt).smp.sTy s)
  | .bool => ()
  | .index N => N - 1
  | .base .bv128 => (1, 128)
  | .base .bv256 => (1, 256)
  | .base .bv512 => (2, 512)

@[expose] def smpPreOk (w : ℕ) : UniformSamplerTag AtomicBaseUnif → Prop
  | .index N => Fits w (N - 1)
  | _ => True

/-- Pre-lift abstract computation evaluator on `e2eSessionTargetIface`. -/
@[expose] def aCompPre (w ℓ capS : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      AEnv Γ →
      Comp (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ t →
      Shp t × Prop
  | _, _, ε, .ret e => aExprPre w ℓ MP ε e
  | _, _, ε, .bind c k =>
      let rc := aCompPre w ℓ capS MP ε c
      let rk := aCompPre w ℓ capS MP (.cons rc.1 ε) k
      (rk.1, rc.2 ∧ rk.2)
  | _, t, ε, .ite b c d =>
      let rc := aCompPre w ℓ capS MP ε c
      let rd := aCompPre w ℓ capS MP ε d
      (Shp.max t rc.1 rd.1, (aExprPre w ℓ MP ε b).2 ∧ rc.2 ∧ rd.2)
  | _, u, ε, .caseOpt (t := t) e n s =>
      let re := aExprPre w ℓ MP ε e
      let rn := aCompPre w ℓ capS MP ε n
      let rs := aCompPre w ℓ capS MP (.cons (show Shp t from re.1) ε) s
      (Shp.max u rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | _, v, ε, .caseSum e l r =>
      let re := aExprPre w ℓ MP ε e
      let rl := aCompPre w ℓ capS MP (.cons re.1.1 ε) l
      let rr := aCompPre w ℓ capS MP (.cons re.1.2 ε) r
      (Shp.max v rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | _, _, ε, .sample s e =>
      (smpShpAtom ℓ s, (aExprPre w ℓ MP ε e).2 ∧ smpPreOk w s)
  | _, _, ε, .query g e => (ansShpSess w ℓ capS g, (aExprPre w ℓ MP ε e).2)
  | _, t, ε, .iter n e body =>
      let re := aExprPre w ℓ MP ε e
      let B := fun s => aCompPre w ℓ capS MP (.cons s ε) body
      (loopShp t B re.1 n, Fits w n ∧ re.2 ∧ loopOk t B re.1 n (fun _ => True))
  | _, _, ε, .findM K l p =>
      let rl := aExprPre w ℓ MP ε l
      (rl.1.2, Fits w K ∧ rl.2 ∧ (aCompPre w ℓ capS MP (.cons rl.1.2 ε) p).2)
  | _, _, ε, .anyM K l p =>
      let rl := aExprPre w ℓ MP ε l
      ((), Fits w K ∧ rl.2 ∧ (aCompPre w ℓ capS MP (.cons rl.1.2 ε) p).2)
  | _, _, ε, .mapM K l f =>
      let rl := aExprPre w ℓ MP ε l
      let rf := aCompPre w ℓ capS MP (.cons rl.1.2 ε) f
      (((min K rl.1.1 : ℕ), rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | _, .prod .bool (.list t), ε, .consumeFirstM K l p mk =>
      let rl := aExprPre w ℓ MP ε l
      let rmk := aExprPre w ℓ MP (.cons rl.1.2 ε) mk
      (((), (rl.1.1, Shp.max t rl.1.2 rmk.1)),
        (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) l &&
          qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) mk) = true ∧
          Fits w K ∧ rl.2 ∧ (aCompPre w ℓ capS MP (.cons rl.1.2 ε) p).2 ∧ rmk.2)
  | _, u, ε, .foldM K l z f =>
      let rl := aExprPre w ℓ MP ε l; let rz := aExprPre w ℓ MP ε z
      let B := fun s => aCompPre w ℓ capS MP (.cons rl.1.2 (.cons s ε)) f
      (loopShp u B rz.1 (min K rl.1.1),
        (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) l &&
          qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) z) = true ∧
          Fits w K ∧ rl.2 ∧ rz.2 ∧ loopOk u B rz.1 (min K rl.1.1) (fun _ => True))
theorem sokG_sample_atom {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Γ)
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2eSessionTargetIface ℓ Pt).smp.sDom s))
    (he : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hs : smpPreOk w s) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw64
    SOKG w (A_lift ℓ Pt MP w hw0 capS) ε
      (.sample (I := I_lift ℓ Pt MP w hw0) s e) (smpShpAtom ℓ s) := by
  intro hw0 ρ hF hS
  have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hCaps : Caps w ((I_lift ℓ Pt MP w hw0).smp.sTy s) (smpShpAtom ℓ s) := by
    cases s with
    | bool => trivial
    | index N => exact hs
    | base b =>
        cases b <;>
          (dsimp only [I_lift, withOpQ, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
            smpShpAtom, AtomicBaseUnif.sort, Caps]; unfold Fits; omega)
  have hSat : ∀ y ∈ support ((I_lift ℓ Pt MP w hw0).smp.samp s (e.eval ρ)),
      SatG ℓ Pt ((I_lift ℓ Pt MP w hw0).smp.sTy s) (smpShpAtom ℓ s) y := by
    intro y hmem
    cases s with
    | bool => trivial
    | index N =>
        cases N with
        | zero =>
            dsimp only [I_lift, withOpQ, e2eSessionTargetIfaceR, reSampI, e2eSessionReSampFn,
              Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampR, e2eSessionTargetIface,
              smpShpAtom, SatG, Sat] at y hmem ⊢
            rw [sampleIndex_zero_eq, support_pure] at hmem
            have hy0 : (y : ℕ) = 0 := hmem
            exact le_of_eq hy0
        | succ m =>
            dsimp only [I_lift, withOpQ, e2eSessionTargetIfaceR, reSampI, e2eSessionReSampFn,
              Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampR, e2eSessionTargetIface,
              smpShpAtom, SatG, Sat] at y hmem ⊢
            rw [sampleIndex_succ_eq, support_map] at hmem
            obtain ⟨u, _, rfl⟩ := hmem
            exact Nat.le_of_lt_succ u.isLt
    | base b =>
        cases b
        · dsimp only [I_lift, withOpQ, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
            smpShpAtom, SatG, Sat, AtomicBaseUnif.sort] at y ⊢
          exact ⟨le_rfl, by change (BitCodec.encode y).length ≤ 128; rw [encode_bv_length]⟩
        · dsimp only [I_lift, withOpQ, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
            smpShpAtom, SatG, Sat, AtomicBaseUnif.sort] at y ⊢
          exact ⟨le_rfl, by change (BitCodec.encode y).length ≤ 256; rw [encode_bv_length]⟩
        · dsimp only [I_lift, withOpQ, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
            smpShpAtom, SatG, Sat, AtomicBaseUnif.sort] at y ⊢
          exact ⟨le_rfl, by change (BitCodec.encode y).length ≤ 512; rw [encode_bv_length]⟩
  exact ⟨compFitsW_sampleE (he ρ hF hS) fun y hy => valFitsW_of_satG _ _ y hCaps (hSat y hy),
    fun y hy => hSat y (gsupp_coins_subset _ _ hy)⟩

theorem sokG_query_sess {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Γ)
    (g : E2ESessionTag)
    (e : Expr (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2eSessionTargetIface ℓ Pt).dom g))
    (he : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ → exprFitsW w (aEnc ℓ Pt) e ρ) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw64
    SOKG w (A_lift ℓ Pt MP w hw0 capS) ε
      (.query (I := I_lift ℓ Pt MP w hw0) (.inr (.inr g)) e) (ansShpSess w ℓ capS g) := by
  intro hw0 ρ hF hS
  have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hCaps : Caps w ((I_lift ℓ Pt MP w hw0).cod (.inr (.inr g))) (ansShpSess w ℓ capS g) := by
    rcases g with _ | _ | _ | _ | _
    · exact hcapFit
    · exact hcapFit
    · dsimp only [I_lift, withOpQ, Sum.elim, e2eSessionTargetIfaceR, reSampI,
        e2eSessionTargetIface, ansShpSess, recvResultT, PlainT, Caps]
      unfold Fits at hcapFit ⊢
      exact ⟨trivial, by omega, by omega, by omega⟩
    · dsimp only [I_lift, withOpQ, Sum.elim, e2eSessionTargetIfaceR, reSampI,
        e2eSessionTargetIface, ansShpSess, recvResultT, PlainT, Caps]
      unfold Fits at hcapFit ⊢
      exact ⟨trivial, by omega, by omega, by omega⟩
    · exact hcapFit
  have hSatA : ∀ y : ((I_lift ℓ Pt MP w hw0).cod (.inr (.inr g))).denote,
      A_lift ℓ Pt MP w hw0 capS (.inr (.inr g)) (e.eval ρ) y →
      SatG ℓ Pt ((I_lift ℓ Pt MP w hw0).cod (.inr (.inr g))) (ansShpSess w ℓ capS g) y := by
    intro y hAy
    rcases g with _ | _ | _ | _ | _
    · -- `.tr`
      dsimp only [A_lift, prefixLiftAnsPred] at hAy
      have hShort := (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hAy
      dsimp only [I_lift, withOpQ, Sum.elim, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
        ansShpSess, SatG, Sat, B] at y ⊢
      rcases y with _ | bs
      · trivial
      · have hbs0 : (true :: BitCodec.encode bs).length ≤ capS := hShort
        have ha : aEnc ℓ Pt (.bytes 32) bs = BitCodec.encode (bs : Bytes) := rfl
        have hbs : (aEnc ℓ Pt (.bytes 32) bs).length + 1 ≤ capS := by
          rw [ha]; simpa only [List.length_cons] using hbs0
        rw [aEnc_bytes_length] at hbs
        have hbl : bs.length ≤ capS / 9 := by omega
        refine ⟨?_, ?_⟩
        · show (bs.length + 31) / 32 ≤ (capS / 9) / 32 + 1
          calc (bs.length + 31) / 32
              ≤ (capS / 9 + 32) / 32 := Nat.div_le_div_right (by omega)
            _ = (capS / 9) / 32 + 1 := Nat.add_div_right _ (by decide)
        · change (aEnc ℓ Pt (.bytes 32) bs).length ≤ capS
          rw [aEnc_bytes_length]; omega
    · -- `.ch`
      dsimp only [A_lift, prefixLiftAnsPred] at hAy
      have hShort := (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hAy
      dsimp only [I_lift, withOpQ, Sum.elim, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
        ansShpSess, SatG, Sat, B] at y ⊢
      rcases y with _ | bs
      · trivial
      · have hbs0 : (true :: BitCodec.encode bs).length ≤ capS := hShort
        have ha : aEnc ℓ Pt (.bytes 32) bs = BitCodec.encode (bs : Bytes) := rfl
        have hbs : (aEnc ℓ Pt (.bytes 32) bs).length + 1 ≤ capS := by
          rw [ha]; simpa only [List.length_cons] using hbs0
        rw [aEnc_bytes_length] at hbs
        have hbl : bs.length ≤ capS / 9 := by omega
        refine ⟨?_, ?_⟩
        · show (bs.length + 31) / 32 ≤ (capS / 9) / 32 + 1
          calc (bs.length + 31) / 32
              ≤ (capS / 9 + 32) / 32 := Nat.div_le_div_right (by omega)
            _ = (capS / 9) / 32 + 1 := Nat.add_div_right _ (by decide)
        · change (aEnc ℓ Pt (.bytes 32) bs).length ≤ capS
          rw [aEnc_bytes_length]; omega
    · -- `.dl`
      dsimp only [A_lift, prefixLiftAnsPred] at hAy
      obtain ⟨_, hrr⟩ := hAy
      dsimp only [I_lift, withOpQ, Sum.elim, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
        ansShpSess, recvResultT, PlainT, SatG, Sat] at y hrr ⊢
      rcases y with _ | (_ | ⟨t, i, m?⟩)
      · trivial
      · trivial
      · refine ⟨Nat.le_pred_of_lt hrr.1, Nat.le_pred_of_lt hrr.2, ?_⟩
        rcases m? with _ | m
        · trivial
        · exact ⟨le_rfl, by change (BitCodec.encode m).length ≤ 8 * ℓ; rw [encode_plain_len]⟩
    · -- `.ij`
      dsimp only [A_lift, prefixLiftAnsPred] at hAy
      obtain ⟨_, hrr⟩ := hAy
      dsimp only [I_lift, withOpQ, Sum.elim, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
        ansShpSess, recvResultT, PlainT, SatG, Sat] at y hrr ⊢
      rcases y with _ | (_ | ⟨t, i, m?⟩)
      · trivial
      · trivial
      · refine ⟨Nat.le_pred_of_lt hrr.1, Nat.le_pred_of_lt hrr.2, ?_⟩
        rcases m? with _ | m
        · trivial
        · exact ⟨le_rfl, by change (BitCodec.encode m).length ≤ 8 * ℓ; rw [encode_plain_len]⟩
    · -- `.cr`
      dsimp only [A_lift, prefixLiftAnsPred] at hAy
      have hShort := (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hAy
      dsimp only [I_lift, withOpQ, Sum.elim, e2eSessionTargetIfaceR, reSampI, e2eSessionTargetIface,
        ansShpSess, SatG, GhostStT] at y ⊢
      rcases y with _ | gSt
      · trivial
      · have hg : (true :: BitCodec.encode gSt).length ≤ capS := hShort
        rw [List.length_cons] at hg
        refine ⟨?_, fun hle => ?_⟩
        · change (BitCodec.encode gSt).length ≤ capS; omega
        · change capS ≤ 2 ^ 25 at hle; omega
  exact ⟨compFitsW_queryE (he ρ hF hS) fun y hAy => valFitsW_of_satG _ _ y hCaps (hSatA y hAy),
    fun y hy => hSatA y (gsupp_query_inr_subset _ _ _ hy)⟩

theorem liftC_sample_pos {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} (s : I₀.smp.Samp) (e : Expr O Γ (I₀.smp.sDom s))
    (hqf : qFree tbl e = true) :
    liftC I₀ E₀ tbl (noStbl I₀) (.sample s e) =
      .sample (I := withOpQ I₀ E₀ tbl (noStbl I₀)) s e := by
  dsimp only [liftC, noStbl, Option.isSome]
  simp only [hqf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; rfl

theorem liftC_sample_neg {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} (s : I₀.smp.Samp) (e : Expr O Γ (I₀.smp.sDom s))
    (hqf : ¬qFree tbl e = true) :
    liftC I₀ E₀ tbl (noStbl I₀) (.sample s e) =
      .bind (liftE I₀ E₀ tbl (noStbl I₀) e)
        (.sample (I := withOpQ I₀ E₀ tbl (noStbl I₀)) s (.var .zero)) := by
  dsimp only [liftC, noStbl, Option.isSome]
  simp only [hqf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

theorem liftC_query_pos {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} (g : I₀.Tag) (e : Expr O Γ (I₀.dom g))
    (hqf : qFree tbl e = true) :
    liftC I₀ E₀ tbl (noStbl I₀) (.query g e) =
      .query (I := withOpQ I₀ E₀ tbl (noStbl I₀)) (.inr (.inr g)) e := by
  dsimp only [liftC]
  simp only [hqf, ↓reduceIte]; rfl

theorem liftC_query_neg {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} (g : I₀.Tag) (e : Expr O Γ (I₀.dom g))
    (hqf : ¬qFree tbl e = true) :
    liftC I₀ E₀ tbl (noStbl I₀) (.query g e) =
      .bind (liftE I₀ E₀ tbl (noStbl I₀) e)
        (.query (I := withOpQ I₀ E₀ tbl (noStbl I₀)) (.inr (.inr g)) (.var .zero)) := by
  dsimp only [liftC]
  simp only [hqf, Bool.false_eq_true, ↓reduceIte]

/-- Semantic `SOKG` lifted directly onto pre-`reSampC` computations on `e2eSessionTargetIface`. -/
@[expose] def SOKPre {Pt : Type} [BitCodec Pt]
    (w ℓ capS : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ε : AEnv Γ)
    (c : Comp (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (U : Shp t) : Prop :=
  SOKG w (A_lift ℓ Pt MP w hw0 capS) ε
    (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c))
    U

theorem sokPre_of_aCompPre {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw64
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ t)
      (ε : AEnv Γ),
      (aCompPre w ℓ capS MP ε c).2 →
        SOKPre w ℓ capS MP hw0 ε c (aCompPre w ℓ capS MP ε c).1 := by
  intro hw0 Γ t c
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt512 p).trans (by decide)
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  induction c with
  | ret e =>
      intro ε hok; dsimp only [aCompPre] at hok ⊢
      exact sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit e ε hok
  | bind c k ihc ihk =>
      intro ε hok; dsimp only [aCompPre] at hok ⊢
      exact sokG_bind (ihc ε hok.1) (ihk (.cons _ ε) hok.2)
  | ite b c d ihc ihd =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      by_cases hqf : qFree tbl b = true
      · rw [ite_eq_left hqf]
        exact sokG_ite_expr
          (fun ρ _ hS => (aExprPre_sound_qFree MP hw64 hw192 hPt768 b ε ρ hqf hS hok.1).1)
          (ihc ε hok.2.1) (ihd ε hok.2.2)
      · rw [ite_eq_right hqf]
        exact sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit b ε hok.1)
          (sokG_ite_expr (fun _ _ _ => trivial)
            (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihc ε hok.2.1))
            (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihd ε hok.2.2)))
  | caseOpt e n s ihn ihs =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      by_cases hqf : qFree tbl e = true
      · rw [ite_eq_left hqf]
        exact sokG_caseOpt_expr
          (fun ρ _ hS => aExprPre_sound_qFree MP hw64 hw192 hPt768 e ε ρ hqf hS hok.1)
          (ihn ε hok.2.1) (ihs (.cons _ ε) hok.2.2)
      · rw [ite_eq_right hqf]
        exact sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit e ε hok.1)
          (sokG_caseOpt_expr (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
            (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) (ihn ε hok.2.1))
            (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihs (.cons _ ε) hok.2.2)))
  | caseSum e l r ihl ihr =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      by_cases hqf : qFree tbl e = true
      · rw [ite_eq_left hqf]
        exact sokG_caseSum_expr
          (fun ρ _ hS => aExprPre_sound_qFree MP hw64 hw192 hPt768 e ε ρ hqf hS hok.1)
          (ihl (.cons _ ε) hok.2.1) (ihr (.cons _ ε) hok.2.2)
      · rw [ite_eq_right hqf]
        exact sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit e ε hok.1)
          (sokG_caseSum_expr (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
            (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihl (.cons _ ε) hok.2.1))
            (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihr (.cons _ ε) hok.2.2)))
  | sample s e =>
      intro ε hok; dsimp only [SOKPre, aCompPre] at hok ⊢
      by_cases hqf : qFree tbl e = true
      · exact (liftC_sample_pos (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            tbl s e hqf).symm ▸ sokG_sample_atom MP hw64 ε s e
          (fun ρ _ hS => (aExprPre_sound_qFree MP hw64 hw192 hPt768 e ε ρ hqf hS hok.1).1) hok.2
      · exact (liftC_sample_neg (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            tbl s e hqf).symm ▸
          sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit e ε hok.1)
            (sokG_sample_atom MP hw64 _ s (.var .zero) (fun _ _ _ => trivial) hok.2)
  | query g e =>
      intro ε hok; dsimp only [SOKPre, aCompPre] at hok ⊢
      by_cases hqf : qFree tbl e = true
      · exact (liftC_query_pos (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            tbl g e hqf).symm ▸ sokG_query_sess MP hw64 hcap8ℓ hcapFit ε g e
          (fun ρ _ hS => (aExprPre_sound_qFree MP hw64 hw192 hPt768 e ε ρ hqf hS hok).1)
      · exact (liftC_query_neg (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            tbl g e hqf).symm ▸
          sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit e ε hok)
            (sokG_query_sess MP hw64 hcap8ℓ hcapFit _ g (.var .zero) (fun _ _ _ => trivial))
  | iter n e body ihb =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2
      have hbody : ∀ j < n, SOKG w (A_lift ℓ Pt MP w hw0 capS) (.cons (sh j) ε)
          (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ)) tbl (noStbl _)
            (reSampC (e2eSessionReSampFn ℓ Pt w hw0) body)) (sh (j + 1)) :=
        fun j hj => sokG_mono (hb j hj).2 (ihb (.cons (sh j) ε) (hb j hj).1)
      by_cases hqf : qFree tbl e = true
      · rw [ite_eq_left hqf]
        exact sokG_iter_expr sh hok.1
          (fun ρ _ hS => aExprPre_sound_qFree MP hw64 hw192 hPt768 e ε ρ hqf hS hok.2.1)
          h0 hbody (hout n le_rfl)
      · rw [ite_eq_right hqf]
        exact sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit e ε hok.2.1)
          (sokG_iter_expr sh hok.1 (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩) h0
            (fun j hj => sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (hbody j hj))
            (hout n le_rfl))
  | findM K l p ihp =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      by_cases hqf : qFree tbl l = true
      · rw [ite_eq_left hqf]
        exact sokG_findM_expr hok.1
          (fun ρ _ hS => aExprPre_sound_qFree MP hw64 hw192 hPt768 l ε ρ hqf hS hok.2.1)
          (ihp (.cons _ ε) hok.2.2)
      · rw [ite_eq_right hqf]
        exact sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit l ε hok.2.1)
          (sokG_findM_expr hok.1 (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
            (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihp (.cons _ ε) hok.2.2)))
  | anyM K l p ihp =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      by_cases hqf : qFree tbl l = true
      · rw [ite_eq_left hqf]
        exact sokG_anyM_expr hok.1
          (fun ρ _ hS => aExprPre_sound_qFree MP hw64 hw192 hPt768 l ε ρ hqf hS hok.2.1)
          (ihp (.cons _ ε) hok.2.2)
      · rw [ite_eq_right hqf]
        exact sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit l ε hok.2.1)
          (sokG_anyM_expr hok.1 (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
            (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihp (.cons _ ε) hok.2.2)))
  | mapM K l f ihf =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      by_cases hqf : qFree tbl l = true
      · rw [ite_eq_left hqf]
        exact sokG_mapM_expr hok.1
          (fun ρ _ hS => aExprPre_sound_qFree MP hw64 hw192 hPt768 l ε ρ hqf hS hok.2.1)
          (ihf (.cons _ ε) hok.2.2)
      · rw [ite_eq_right hqf]
        exact sokG_bind (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit l ε hok.2.1)
          (sokG_mapM_expr hok.1 (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
            (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 (ihf (.cons _ ε) hok.2.2)))
  | consumeFirstM K l p mk ihp =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      rw [ite_eq_left hok.1]
      obtain ⟨hql, hqmk⟩ := Bool.and_eq_true_iff.1 hok.1
      intro ρ hF hS
      obtain ⟨fl, sl⟩ := aExprPre_sound_qFree MP hw64 hw192 hPt768 l ε ρ hql hS hok.2.2.1
      refine ⟨compFitsW_consumeFirstME hF hok.2.1 fl fun x hx hFx => ?_, fun y hy => ?_⟩
      · have hsx := sl.2 x (List.mem_of_mem_take hx)
        exact ⟨(ihp (.cons _ ε) hok.2.2.2.1 (.cons x ρ) hFx (envSatG_cons hsx hS)).1,
          (aExprPre_sound_qFree MP hw64 hw192 hPt768 mk (.cons _ ε) (.cons x ρ) hqmk
            (envSatG_cons hsx hS) hok.2.2.2.2).1⟩
      · simp only [wireEval] at hy
        obtain ⟨hlen, hm⟩ := gsupp_consumeFirstML_mem _ _ _ _ y hy
        refine ⟨trivial, by rw [hlen]; exact (List.length_take_le' K (l.eval ρ)).trans sl.1,
          fun z hz => ?_⟩
        obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
        · exact satG_max_left _ _ _ _ (sl.2 _ (List.mem_of_mem_take hx))
        · have hsx := sl.2 x (List.mem_of_mem_take hx)
          exact satG_max_right _ _ _ _
            (aExprPre_sound_qFree MP hw64 hw192 hPt768 mk (.cons _ ε) (.cons x ρ) hqmk
              (envSatG_cons hsx hS) hok.2.2.2.2).2
  | foldM K l z f ihf =>
      intro ε hok; dsimp only [SOKPre, reSampC, liftC, aCompPre] at hok ⊢
      rw [ite_eq_left hok.1]
      obtain ⟨hql, hqz⟩ := Bool.and_eq_true_iff.1 hok.1
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2.2.2
      intro ρ hF hS
      obtain ⟨fl, sl⟩ := aExprPre_sound_qFree MP hw64 hw192 hPt768 l ε ρ hql hS hok.2.2.1
      obtain ⟨fz, sz⟩ := aExprPre_sound_qFree MP hw64 hw192 hPt768 z ε ρ hqz hS hok.2.2.2.1
      have hvl := exprFitsW_val w (aEnc ℓ Pt) l ρ hF fl
      have hvz := exprFitsW_val w (aEnc ℓ Pt) z ρ hF fz
      have hfit := compFitsW_foldMInvE (fun j acc => j ≤ (l.eval ρ).length → SatG ℓ Pt _ (sh j) acc)
        hF hok.2.1 fl fz (fun _ => satG_mono _ _ _ _ h0 sz)
        (fun j hj x hx acc hacc hEnv => by
          have hxm : x ∈ l.eval ρ := List.mem_of_getElem? hx
          have hjl : j < (l.eval ρ).length := by
            rcases Nat.lt_or_ge j (l.eval ρ).length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hx; cases hx
          have hjm : j < min K (aExprPre w ℓ MP ε l).1.1 := by
            have hsl1 : (l.eval ρ).length ≤ (aExprPre w ℓ MP ε l).1.1 := sl.1
            omega
          have ⟨hff, hfs⟩ := ihf (.cons _ (.cons _ ε)) (hb j hjm).1
            (.cons x (.cons acc ρ)) hEnv (envSatG_cons (sl.2 x hxm)
              (envSatG_cons (hacc (Nat.le_of_lt hjl)) hS))
          exact ⟨hff, fun acc' hacc' _ => satG_mono _ _ _ _ (hb j hjm).2 (hfs acc' hacc')⟩)
        (fun j _ hge acc _ hle => absurd hle (by omega))
      refine ⟨hfit, fun y hy => ?_⟩
      simp only [wireEval] at hy
      have hlen : ((l.eval ρ).take K).length ≤ min K (aExprPre w ℓ MP ε l).1.1 := by
        rw [List.length_take]; exact min_le_min le_rfl sl.1
      have hInv : ∀ (xs : List _) (j : ℕ), j + xs.length ≤ min K (aExprPre w ℓ MP ε l).1.1 →
          (∀ x ∈ xs, x ∈ l.eval ρ) → ∀ acc, ValFitsW w (aEnc ℓ Pt) _ acc →
          SatG ℓ Pt _ (sh j) acc →
          ∀ acc' ∈ gsupp (I_lift ℓ Pt MP w hw0) (A_lift ℓ Pt MP w hw0 capS)
            (foldML (fun x a => wireEval
              (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ)) tbl (noStbl _)
                (reSampC (e2eSessionReSampFn ℓ Pt w hw0) f)) (.cons x (.cons a ρ))) acc xs),
          SatG ℓ Pt _ (sh (j + xs.length)) acc' := by
        intro xs
        induction xs with
        | nil =>
            intro j _ _ acc _ hacc acc' hacc'
            cases mem_gsupp_pure hacc'
            simpa using hacc
        | cons x xs ih =>
            intro j hj hmem acc hvacc hacc acc' hacc'
            simp only [foldML] at hacc'
            obtain ⟨acc₁, hacc₁, hrest⟩ := mem_gsupp_bind hacc'
            have hxm := hmem x List.mem_cons_self
            have hEnv1 : EnvFitsW w (aEnc ℓ Pt) (.cons x (.cons acc ρ)) :=
              ⟨hvl.2 x hxm, hvacc, hF⟩
            have hjm : j < min K (aExprPre w ℓ MP ε l).1.1 := by
              simp only [List.length_cons] at hj; omega
            obtain ⟨hff, hfs⟩ := ihf (.cons _ (.cons _ ε)) (hb j hjm).1
              (.cons x (.cons acc ρ)) hEnv1 (envSatG_cons (sl.2 x hxm) (envSatG_cons hacc hS))
            have hvacc₁ := compFitsW_val w (aEnc ℓ Pt) _ _ (.cons x (.cons acc ρ)) hEnv1 hff
              acc₁ hacc₁
            have hsacc₁ := satG_mono _ _ _ _ (hb j hjm).2 (hfs acc₁ hacc₁)
            have hres := ih (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
              (fun x' hx' => hmem x' (List.mem_cons_of_mem _ hx')) acc₁ hvacc₁ hsacc₁ acc' hrest
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hres
      have hOut := hInv ((l.eval ρ).take K) 0 (by simpa using hlen)
        (fun x hx => List.mem_of_mem_take hx) (z.eval ρ) hvz (satG_mono _ _ _ _ h0 sz) y hy
      exact satG_mono _ _ _ _ (hout _ hlen) (by simpa using hOut)

theorem sokPre_mono {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {c : _} {U₁ U₂ : Shp t}
    (hle : Shp.Le t U₁ U₂) (hc : SOKPre w ℓ capS MP hw0 ε c U₁) :
    SOKPre w ℓ capS MP hw0 ε c U₂ :=
  sokG_mono hle hc

theorem sokPre_bind {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {c : _} {k : _} {U₁ : Shp a} {U : Shp t}
    (hc : SOKPre w ℓ capS MP hw0 ε c U₁)
    (hk : SOKPre w ℓ capS MP hw0 (.cons U₁ ε) k U) :
    SOKPre w ℓ capS MP hw0 ε (.bind c k) U :=
  sokG_bind hc hk

/-! ### 3.4 Cut Combinators on `SOKPre` and `e2eOps` Lifting Bridge -/

theorem envFitsW_cons {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {a : Ty S₀} {Γ : List (Ty S₀)} {x : a.denote} {ρ : Env Γ}
    (hx : ValFitsW w enc a x) (hρ : EnvFitsW w enc ρ) :
    EnvFitsW w enc (.cons x ρ) :=
  ⟨hx, hρ⟩

theorem shp_max_idem {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.Le t (Shp.max t s s) s
  | .base _, s => by dsimp only [Shp.Le, Shp.max]; exact ⟨by omega, by omega⟩
  | .unit, _ | .bool, _ => trivial
  | .nat, s => by dsimp only [Shp.Le, Shp.max]; omega
  | .opt t, s | .tbl t, s => shp_max_idem t s
  | .prod t u, s | .sum t u, s => ⟨shp_max_idem t s.1, shp_max_idem u s.2⟩
  | .list t, s => ⟨by dsimp only [Shp.Le, Shp.max]; omega, shp_max_idem t s.2⟩

theorem sokG_ret {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr O Γ t} {U : Shp t}
    (he : ∀ ρ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ SatG ℓ Pt t U (e.eval ρ)) :
    SOKG w A ε (.ret e) U :=
  fun ρ hF hS => by
    obtain ⟨hf, hs⟩ := he ρ hF hS
    refine ⟨hf, fun y hy => ?_⟩
    simp only [wireEval] at hy
    cases mem_gsupp_pure hy
    exact hs

theorem liftE_of_qFree {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (hqf : qFree tbl e = true) :
    liftE I₀ E₀ tbl stbl e = .ret e :=
  AutoCompHaltedPrefixDynXCoreBase.liftE_of_qFree I₀ E₀ tbl stbl e hqf

theorem sokPre_qFree_ret {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : _} {U : Shp t}
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) U)
    {ρ : Env Γ} (hF : EnvFitsW w (aEnc ℓ Pt) ρ) (hS : EnvSatG ℓ Pt ε ρ) :
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ SatG ℓ Pt t U (e.eval ρ) := by
  dsimp only [SOKPre, reSampC, liftC] at he
  rw [liftE_of_qFree _ _ _ _ e hqf] at he
  obtain ⟨hf, hs⟩ := he ρ hF hS
  exact ⟨hf, hs (e.eval ρ) (by simp [wireEval, gsupp])⟩

theorem sokPre_of_qFree_ret {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : _} {U : Shp t}
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (h : ∀ ρ : Env Γ, EnvFitsW w (aEnc ℓ Pt) ρ → EnvSatG ℓ Pt ε ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ SatG ℓ Pt t U (e.eval ρ)) :
    SOKPre w ℓ capS MP hw0 ε (.ret e) U := by
  dsimp only [SOKPre, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ e hqf]
  intro ρ hF hS
  obtain ⟨hf, hs⟩ := h ρ hF hS
  refine ⟨hf, fun y hy => ?_⟩
  simp only [wireEval] at hy
  cases mem_gsupp_pure hy
  exact hs

theorem sokPre_of_aExprPre {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : _} {U : Shp t}
    (hok : (aExprPre w ℓ MP ε e).2)
    (hle : Shp.Le t (aExprPre w ℓ MP ε e).1 U) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret e) U :=
  sokPre_mono hle (sokG_liftE MP hw64 hw192 hPt512 hcap8ℓ hcapFit e ε hok)

theorem sokPre_renameM {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε₁ : AEnv Γ} {ε₂ : AEnv Δ} {c : _} {U : Shp t}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (hξ : ∀ u (v : Var Γ u), ε₂.get (ξ v) = ε₁.get v)
    (hc : SOKPre w ℓ capS MP hw0 ε₁ c U) :
    SOKPre w ℓ capS MP hw0 ε₂ (Comp.renameM ξ c) U := by
  dsimp only [SOKPre]
  have hRe : (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (Comp.renameM ξ c) :
      Comp _ (e2eSessionTargetIfaceR ℓ Pt w hw0) Δ t) =
      Comp.renameM ξ (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c) :=
    reSampC_renameM (e2eSessionReSampFn ℓ Pt w hw0) c ξ
  have hLift : liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (Comp.renameM ξ c)) =
      Comp.renameM ξ (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)) :=
    (congrArg (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)) hRe).trans
      (liftC_renameM (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c) ξ)
  rw [hLift]
  exact sokG_renameM ξ hξ hc

theorem sokPre_wk1Comp {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {Sa : Shp a} {ε : AEnv Γ} {c : Comp _ _ [a] b} {U : Shp b}
    (hc : SOKPre w ℓ capS MP hw0 (.cons Sa .nil) c U) :
    SOKPre w ℓ capS MP hw0 (.cons Sa ε)
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp c) U := by
  unfold Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp
  rw [renComp_eq_renameM wk1Ren]
  exact sokPre_renameM (fun ⦃_⦄ v => wk1Ren v)
    (fun _ v => by cases v with | zero => rfl | succ v' => nomatch v') hc

theorem sokPre_wk1Expr {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {Sa : Shp a} {ε : AEnv Γ} {e : Expr _ [a] b} {U : Shp b}
    (he : SOKPre w ℓ capS MP hw0 (.cons Sa .nil) (.ret e) U) :
    SOKPre w ℓ capS MP hw0 (.cons Sa ε)
      (.ret (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Expr e)) U := by
  unfold Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Expr
  rw [renExpr_eq_rename wk1Ren]
  exact sokPre_renameM (fun ⦃_⦄ v => wk1Ren v)
    (fun _ v => by cases v with | zero => rfl | succ v' => nomatch v') he

theorem sokPre_ret_letE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ a} {b : Expr _ (a :: Γ) t} {U₁ : Shp a} {U : Shp t}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) U₁)
    (hb : SOKPre w ℓ capS MP hw0 (.cons U₁ ε) (.ret b) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.letE e b)) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.letE e b) = true
  · obtain ⟨hqe, hqb⟩ := Bool.and_eq_true_iff.1 hqf
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret hqe he hF hS
    have ve := exprFitsW_val w (aEnc ℓ Pt) e ρ hF fe
    obtain ⟨fb, sb⟩ := sokPre_qFree_ret hqb hb (envFitsW_cons ve hF) (envSatG_cons se hS)
    exact ⟨⟨fe, fb⟩, sb⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind he hb

theorem sokPre_ret_pair {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {ea : Expr _ Γ a} {eb : Expr _ Γ b} {Ua : Shp a} {Ub : Shp b}
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret ea) Ua)
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret eb) Ub) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.pair ea eb)) (Ua, Ub) := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.pair ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hqf
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fa, sa⟩ := sokPre_qFree_ret hqa ha hF hS
    obtain ⟨fb, sb⟩ := sokPre_qFree_ret hqb hb hF hS
    exact ⟨⟨fa, fb⟩, ⟨sa, sb⟩⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind ha (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hb)
      (sokG_ret fun _ _ hS => ⟨⟨trivial, trivial⟩, ⟨envSatG_get ℓ Pt _ _ (.succ .zero) hS,
        envSatG_get ℓ Pt _ _ .zero hS⟩⟩))

theorem sokPre_ret_ite {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {c : Expr _ Γ .bool} {a b : Expr _ Γ t} {U : Shp t}
    (hc : SOKPre w ℓ capS MP hw0 ε (.ret c) ())
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret a) U)
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret b) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.ite c a b)) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.ite c a b) = true
  · obtain ⟨⟨hqc, hqa⟩, hqb⟩ :=
      (Bool.and_eq_true_iff.1 hqf).imp_left Bool.and_eq_true_iff.1
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fc, _⟩ := sokPre_qFree_ret hqc hc hF hS
    obtain ⟨fa, sa⟩ := sokPre_qFree_ret hqa ha hF hS
    obtain ⟨fb, sb⟩ := sokPre_qFree_ret hqb hb hF hS
    exact ⟨⟨fc, by split <;> assumption⟩, by dsimp only [Expr.eval]; split <;> assumption⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    refine sokG_bind hc (sokG_mono (shp_max_idem t U) (sokG_ite_expr (fun _ _ _ => trivial)
      (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) ha)
      (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hb)))

theorem sokPre_ret_caseOpt {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ (.opt a)} {n : Expr _ Γ t} {s : Expr _ (a :: Γ) t}
    {Ue : Shp (.opt a)} {U : Shp t}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) Ue)
    (hn : SOKPre w ℓ capS MP hw0 ε (.ret n) U)
    (hs : SOKPre w ℓ capS MP hw0 (.cons (show Shp a from Ue) ε) (.ret s) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.caseOpt e n s)) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.caseOpt e n s) = true
  · obtain ⟨⟨hqe, hqn⟩, hqs⟩ :=
      (Bool.and_eq_true_iff.1 hqf).imp_left Bool.and_eq_true_iff.1
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret hqe he hF hS
    have ve := exprFitsW_val w (aEnc ℓ Pt) e ρ hF fe
    refine ⟨⟨fe, ?_⟩, ?_⟩
    · rcases hx : e.eval ρ with _ | x
      · exact (sokPre_qFree_ret hqn hn hF hS).1
      · rw [hx] at ve se
        exact (sokPre_qFree_ret hqs hs (envFitsW_cons ve hF) (envSatG_cons se hS)).1
    · dsimp only [Expr.eval]
      rcases hx : e.eval ρ with _ | x
      · exact (sokPre_qFree_ret hqn hn hF hS).2
      · rw [hx] at ve se
        exact (sokPre_qFree_ret hqs hs (envFitsW_cons ve hF) (envSatG_cons se hS)).2
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    refine sokG_bind he (sokG_mono (shp_max_idem t U)
      (sokG_caseOpt_expr (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
        (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hn)
        (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hs)))

theorem sokPre_ret_caseSum {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ (.sum a b)} {l : Expr _ (a :: Γ) t} {r : Expr _ (b :: Γ) t}
    {Ue : Shp (.sum a b)} {U : Shp t}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) Ue)
    (hl : SOKPre w ℓ capS MP hw0 (.cons Ue.1 ε) (.ret l) U)
    (hr : SOKPre w ℓ capS MP hw0 (.cons Ue.2 ε) (.ret r) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.caseSum e l r)) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.caseSum e l r) = true
  · obtain ⟨⟨hqe, hql⟩, hqr⟩ :=
      (Bool.and_eq_true_iff.1 hqf).imp_left Bool.and_eq_true_iff.1
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret hqe he hF hS
    have ve := exprFitsW_val w (aEnc ℓ Pt) e ρ hF fe
    refine ⟨⟨fe, ?_⟩, ?_⟩
    · rcases hx : e.eval ρ with x | y
      · rw [hx] at ve se
        exact (sokPre_qFree_ret hql hl (envFitsW_cons ve hF) (envSatG_cons se hS)).1
      · rw [hx] at ve se
        exact (sokPre_qFree_ret hqr hr (envFitsW_cons ve hF) (envSatG_cons se hS)).1
    · dsimp only [Expr.eval]
      rcases hx : e.eval ρ with x | y
      · rw [hx] at ve se
        exact (sokPre_qFree_ret hql hl (envFitsW_cons ve hF) (envSatG_cons se hS)).2
      · rw [hx] at ve se
        exact (sokPre_qFree_ret hqr hr (envFitsW_cons ve hF) (envSatG_cons se hS)).2
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    refine sokG_bind he (sokG_mono (shp_max_idem t U)
      (sokG_caseSum_expr (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
        (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hl)
        (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hr)))

theorem sokPre_ite_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {b : Expr _ Γ .bool} {c d : _} {U : Shp t}
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret b) ())
    (hc : SOKPre w ℓ capS MP hw0 ε c U)
    (hd : SOKPre w ℓ capS MP hw0 ε d U) :
    SOKPre w ℓ capS MP hw0 ε (.ite b c d) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  dsimp only [SOKPre, reSampC, liftC]
  by_cases hqf : qFree tbl b = true
  · rw [ite_eq_left hqf]
    exact sokG_mono (shp_max_idem t U)
      (sokG_ite_expr (fun _ hF hS => (sokPre_qFree_ret hqf hb hF hS).1) hc hd)
  · rw [ite_eq_right hqf]
    exact sokG_bind hb (sokG_mono (shp_max_idem t U)
      (sokG_ite_expr (fun _ _ _ => trivial)
        (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hc)
        (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hd)))

theorem sokPre_caseOpt_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ (.opt a)} {n : _} {s : _} {Ue : Shp (.opt a)} {U : Shp t}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) Ue)
    (hn : SOKPre w ℓ capS MP hw0 ε n U)
    (hs : SOKPre w ℓ capS MP hw0 (.cons (show Shp a from Ue) ε) s U) :
    SOKPre w ℓ capS MP hw0 ε (.caseOpt e n s) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  dsimp only [SOKPre, reSampC, liftC]
  by_cases hqf : qFree tbl e = true
  · rw [ite_eq_left hqf]
    exact sokG_mono (shp_max_idem t U)
      (sokG_caseOpt_expr (fun _ hF hS => sokPre_qFree_ret hqf he hF hS) hn hs)
  · rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_mono (shp_max_idem t U)
      (sokG_caseOpt_expr (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
        (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hn)
        (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hs)))

theorem sokPre_caseSum_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ (.sum a b)} {l : _} {r : _} {Ue : Shp (.sum a b)} {U : Shp t}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) Ue)
    (hl : SOKPre w ℓ capS MP hw0 (.cons Ue.1 ε) l U)
    (hr : SOKPre w ℓ capS MP hw0 (.cons Ue.2 ε) r U) :
    SOKPre w ℓ capS MP hw0 ε (.caseSum e l r) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  dsimp only [SOKPre, reSampC, liftC]
  by_cases hqf : qFree tbl e = true
  · rw [ite_eq_left hqf]
    exact sokG_mono (shp_max_idem t U)
      (sokG_caseSum_expr (fun _ hF hS => sokPre_qFree_ret hqf he hF hS) hl hr)
  · rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_mono (shp_max_idem t U)
      (sokG_caseSum_expr (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
        (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hl)
        (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hr)))

theorem sokPre_ret_foldrB_qFree {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {z : Expr _ Γ u}
    {f : Expr _ (a :: u :: Γ) u} {L : ℕ} {Sel : Shp a} {U : Shp u}
    (sh : ℕ → Shp u)
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.foldrB K l z f) = true)
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) (L, Sel))
    (hz : SOKPre w ℓ capS MP hw0 ε (.ret z) (sh 0))
    (hf : ∀ j < min K L, SOKPre w ℓ capS MP hw0 (.cons Sel (.cons (sh j) ε)) (.ret f) (sh (j + 1)))
    (hout : ∀ j ≤ min K L, Shp.Le u (sh j) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.foldrB K l z f)) U := by
  obtain ⟨⟨hql, hqz⟩, hqf'⟩ :=
    (Bool.and_eq_true_iff.1 hqf).imp_left Bool.and_eq_true_iff.1
  refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
  obtain ⟨fl, sl⟩ := sokPre_qFree_ret hql hl hF hS
  obtain ⟨fz, sz⟩ := sokPre_qFree_ret hqz hz hF hS
  have vl := exprFitsW_val w (aEnc ℓ Pt) l ρ hF fl
  have vz := exprFitsW_val w (aEnc ℓ Pt) z ρ hF fz
  have hstep : ∀ j x acc, j < min K L → x ∈ (l.eval ρ).take K →
      ValFitsW w (aEnc ℓ Pt) u acc → SatG ℓ Pt u (sh j) acc →
        exprFitsW w (aEnc ℓ Pt) f (.cons x (.cons acc ρ)) ∧
          ValFitsW w (aEnc ℓ Pt) u (f.eval (.cons x (.cons acc ρ))) ∧
          SatG ℓ Pt u (sh (j + 1)) (f.eval (.cons x (.cons acc ρ))) := by
    intro j x acc hj hx vacc sacc
    have xm := List.mem_of_mem_take hx
    obtain ⟨ff, sf⟩ := sokPre_qFree_ret hqf' (hf j hj)
      (envFitsW_cons (vl.2 x xm) (envFitsW_cons vacc hF))
      (envSatG_cons (sl.2 x xm) (envSatG_cons sacc hS))
    exact ⟨ff, exprFitsW_val w (aEnc ℓ Pt) f (.cons x (.cons acc ρ))
      (envFitsW_cons (vl.2 x xm) (envFitsW_cons vacc hF)) ff, sf⟩
  have hfold := Computational.Proofs.WordRAM.Compile.NatRange.foldr_idx
    (fun j b => ValFitsW w (aEnc ℓ Pt) u b ∧ SatG ℓ Pt u (sh j) b)
    (fun x => x ∈ (l.eval ρ).take K)
    (fun y acc => f.eval (.cons y (.cons acc ρ)))
    (min K L) (z.eval ρ) ⟨vz, sz⟩
    (fun j x b hj hx ⟨vb, sb⟩ => ⟨(hstep j x b hj hx vb sb).2.1, (hstep j x b hj hx vb sb).2.2⟩)
  have hlen : ((l.eval ρ).take K).length ≤ min K L := by
    rw [List.length_take]; exact min_le_min le_rfl sl.1
  refine ⟨⟨hK, fl, fz, fun j x hx => ?_⟩,
    satG_mono u _ U _ (hout _ hlen) (hfold _ (fun y hy => hy) hlen).2⟩
  have hxm : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
  have hjl : j < ((l.eval ρ).take K).length := by
    rcases Nat.lt_or_ge j ((l.eval ρ).take K).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  have hdl : (((l.eval ρ).take K).drop (j + 1)).length < min K L := by
    rw [List.length_drop]; omega
  have hd := hfold _ (fun y hy => List.mem_of_mem_drop hy) (Nat.le_of_lt hdl)
  exact (hstep _ x _ hdl hxm hd.1 hd.2).1

theorem sokPre_findM_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {p : _} {Sl : Shp (.list a)} {U : Shp (.opt a)}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (.cons Sl.2 ε) p ())
    (hout : Shp.Le (.opt a) Sl.2 U) :
    SOKPre w ℓ capS MP hw0 ε (.findM K l p) U := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  dsimp only [SOKPre, reSampC, liftC]
  by_cases hqf : qFree tbl l = true
  · rw [ite_eq_left hqf]
    exact sokG_mono hout
      (sokG_findM_expr hK (fun _ hF hS => sokPre_qFree_ret hqf hl hF hS) hp)
  · rw [ite_eq_right hqf]
    exact sokG_mono hout (sokG_bind hl (sokG_findM_expr hK
      (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
      (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hp)))

theorem sokPre_anyM_any {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {p : _} {Sl : Shp (.list a)}
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (.cons Sl.2 ε) p ()) :
    SOKPre w ℓ capS MP hw0 ε (.anyM K l p) () := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  dsimp only [SOKPre, reSampC, liftC]
  by_cases hqf : qFree tbl l = true
  · rw [ite_eq_left hqf]
    exact sokG_anyM_expr hK (fun _ hF hS => sokPre_qFree_ret hqf hl hF hS) hp
  · rw [ite_eq_right hqf]
    exact sokG_bind hl (sokG_anyM_expr hK
      (fun _ _ hS => ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)
      (sokG_renameM (liftRen (fun _ v => .succ v)) aenv_liftWk1 hp))

theorem sokPre_ret_findB_qFree {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {p : Expr _ (a :: Γ) .bool}
    {Sl : Shp (.list a)} {U : Shp (.opt a)}
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.findB K l p) = true)
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (.cons Sl.2 ε) (.ret p) ())
    (hout : Shp.Le (.opt a) Sl.2 U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.findB K l p)) U := by
  obtain ⟨hql, hqp⟩ := Bool.and_eq_true_iff.1 hqf
  refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
  obtain ⟨fl, sl⟩ := sokPre_qFree_ret hql hl hF hS
  have vl := exprFitsW_val w (aEnc ℓ Pt) l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => ?_⟩, ?_⟩
  · have xm := List.mem_of_mem_take hx
    exact (sokPre_qFree_ret hqp hp (envFitsW_cons (vl.2 x xm) hF)
      (envSatG_cons (sl.2 x xm) hS)).1
  · dsimp only [Expr.eval]
    rcases hfind : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | x
    · trivial
    · exact satG_mono a Sl.2 U x hout (sl.2 x (List.mem_of_mem_take (List.mem_of_find?_eq_some hfind)))

theorem sokPre_ret_anyB_qFree {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {p : Expr _ (a :: Γ) .bool}
    {Sl : Shp (.list a)}
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.anyB K l p) = true)
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) Sl)
    (hp : SOKPre w ℓ capS MP hw0 (.cons Sl.2 ε) (.ret p) ()) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.anyB K l p)) () := by
  obtain ⟨hql, hqp⟩ := Bool.and_eq_true_iff.1 hqf
  refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
  obtain ⟨fl, sl⟩ := sokPre_qFree_ret hql hl hF hS
  have vl := exprFitsW_val w (aEnc ℓ Pt) l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => ?_⟩, trivial⟩
  have xm := List.mem_of_mem_take hx
  exact (sokPre_qFree_ret hqp hp (envFitsW_cons (vl.2 x xm) hF)
    (envSatG_cons (sl.2 x xm) hS)).1

theorem sokPre_ret_mapB_qFree {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {K : ℕ} {l : Expr _ Γ (.list a)} {f : Expr _ (a :: Γ) b}
    {Sl : Shp (.list a)} {Uf : Shp b} {U : Shp (.list b)}
    (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.mapB K l f) = true)
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP hw0 ε (.ret l) Sl)
    (hf : SOKPre w ℓ capS MP hw0 (.cons Sl.2 ε) (.ret f) Uf)
    (hout : Shp.Le (.list b) ((min K Sl.1 : ℕ), Uf) U) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.mapB K l f)) U := by
  obtain ⟨hql, hqf'⟩ := Bool.and_eq_true_iff.1 hqf
  refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
  obtain ⟨fl, sl⟩ := sokPre_qFree_ret hql hl hF hS
  have vl := exprFitsW_val w (aEnc ℓ Pt) l ρ hF fl
  have hmem : ∀ x ∈ (l.eval ρ).take K,
      exprFitsW w (aEnc ℓ Pt) f (.cons x ρ) ∧ SatG ℓ Pt b Uf (f.eval (.cons x ρ)) := fun x hx => by
    have xm := List.mem_of_mem_take hx
    exact sokPre_qFree_ret hqf' hf (envFitsW_cons (vl.2 x xm) hF) (envSatG_cons (sl.2 x xm) hS)
  refine ⟨⟨hK, fl, fun x hx => (hmem x hx).1⟩, satG_mono (.list b) _ U _ hout ⟨?_, fun y hy => ?_⟩⟩
  · simp only [Expr.eval, List.length_map, List.length_take]
    exact min_le_min le_rfl sl.1
  · simp only [Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hmem x hx).2

/-! ### 3.5 `castExpr`-Free `e2eOps` Abstract Evaluators (`aExprE2E`, `sokPre_e2eExpr`) -/

@[expose] def qFreeE2E {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      Expr (e2eOps ℓ P C K decT encT) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFreeE2E a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b =>
      qFreeE2E a && qFreeE2E b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b =>
      qFreeE2E c && qFreeE2E a && qFreeE2E b
  | _, _, .op o a =>
      match o with
      | .inl _ => qFreeE2E a
      | .inr _ => false

theorem qFree_liftE2EExpr_aux {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) e) = qFreeE2E e := by
  intro Γ t e
  induction e with
  | op o a iha =>
      dsimp only [liftE2EExpr]
      rw [qFree_castExpr]
      dsimp only [qFree]
      rw [qFree_castExpr, iha,
        Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl_isSome]
      rcases o with o | (cc | c)
      · exact Bool.true_and _
      · exact Bool.false_and _
      · cases c <;> exact Bool.false_and _
  | _ => simp [liftE2EExpr, qFree, qFreeE2E, *]

@[simp] theorem cast_rfl_eq {α : Type} (h : α = α) (x : α) : cast h x = x := by
  have : h = rfl := Subsingleton.elim _ _
  subst this; rfl

theorem aCompPre_castComp {w ℓ capS : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (h : t₁ = t₂) (ε : AEnv Γ)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t₁) :
    aCompPre w ℓ capS MP ε
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp h c) =
      (cast (congrArg Shp h) (aCompPre w ℓ capS MP ε c).1, (aCompPre w ℓ capS MP ε c).2) := by
  cases h; rfl

/-- Direct op evaluator on `e2eOps` matching `e2eTblOpShp` & `e2ePreOpObl`. -/
@[expose] def e2eOpEvalE2E (w ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op)
    (s : Shp (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom o))) :
    Shp (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).cod o)) × Prop :=
  let o' := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o
  let s' := cast (congrArg Shp (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_dom
    (Pt := Pt) o)) s
  (cast (congrArg Shp (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_cod
      (Pt := Pt) o).symm) (e2eTblOpShp ℓ o' s'),
   e2ePreOpObl w ℓ o' s')

/-- `castExpr`-free abstract evaluator on `Expr (e2eOps ...) Γ t`. -/
@[expose] def aExprE2E (w ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t →
      Shp (liftTy (Pt := Pt) t) × Prop
  | _, _, ε, .var v =>
      (ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar v), True)
  | _, _, _, .unit => ((), True)
  | _, _, _, .bool _ => ((), True)
  | _, _, _, .nat n => (n, Fits w n)
  | _, _, ε, .add a b =>
      let ra := aExprE2E w ℓ MP ε a; let rb := aExprE2E w ℓ MP ε b
      (ra.1 + rb.1, ra.2 ∧ rb.2 ∧ Fits w (ra.1 + rb.1))
  | _, _, ε, .sub a b =>
      let ra := aExprE2E w ℓ MP ε a; let rb := aExprE2E w ℓ MP ε b
      (ra.1, ra.2 ∧ rb.2)
  | _, _, ε, .mulK k a =>
      let ra := aExprE2E w ℓ MP ε a
      (k * ra.1, Fits w k ∧ ra.2 ∧ Fits w (k * ra.1))
  | _, _, ε, .divK k a =>
      let ra := aExprE2E w ℓ MP ε a
      (ra.1 / k, Fits w k ∧ ra.2)
  | _, _, ε, .modK k a =>
      let ra := aExprE2E w ℓ MP ε a
      (if k = 0 then ra.1 else min ra.1 (k - 1), Fits w k ∧ ra.2)
  | _, _, ε, .lt a b | _, _, ε, .eqN a b | _, _, ε, .and a b =>
      ((), (aExprE2E w ℓ MP ε a).2 ∧ (aExprE2E w ℓ MP ε b).2)
  | _, _, ε, .not a => ((), (aExprE2E w ℓ MP ε a).2)
  | _, t, ε, .ite c a b =>
      let ra := aExprE2E w ℓ MP ε a; let rb := aExprE2E w ℓ MP ε b
      (Shp.max (liftTy (Pt := Pt) t) ra.1 rb.1, (aExprE2E w ℓ MP ε c).2 ∧ ra.2 ∧ rb.2)
  | _, _, ε, .pair a b =>
      let ra := aExprE2E w ℓ MP ε a; let rb := aExprE2E w ℓ MP ε b
      ((ra.1, rb.1), ra.2 ∧ rb.2)
  | _, _, ε, .fst a => let ra := aExprE2E w ℓ MP ε a; (ra.1.1, ra.2)
  | _, _, ε, .snd a => let ra := aExprE2E w ℓ MP ε a; (ra.1.2, ra.2)
  | _, .sum _ u, ε, .inl a =>
      let ra := aExprE2E w ℓ MP ε a; ((ra.1, Shp.zero (liftTy (Pt := Pt) u)), ra.2)
  | _, .sum t _, ε, .inr a =>
      let ra := aExprE2E w ℓ MP ε a; ((Shp.zero (liftTy (Pt := Pt) t), ra.1), ra.2)
  | _, .opt t, _, .none => (Shp.zero (liftTy (Pt := Pt) t), True)
  | _, .opt t, ε, .some a =>
      let ra := aExprE2E w ℓ MP ε a; (show Shp (liftTy (Pt := Pt) t) from ra.1, ra.2)
  | Γ, u, ε, .caseOpt (t := t) e n s =>
      let re := aExprE2E w ℓ MP ε e
      let rn := aExprE2E w ℓ MP ε n
      let rs := aExprE2E w ℓ MP (Γ := t :: Γ) (.cons (show Shp (liftTy (Pt := Pt) t) from re.1) ε) s
      (Shp.max (liftTy (Pt := Pt) u) rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | Γ, v, ε, .caseSum (t := t) (u := u) e l r =>
      let re := aExprE2E w ℓ MP ε e
      let rl := aExprE2E w ℓ MP (Γ := t :: Γ) (.cons re.1.1 ε) l
      let rr := aExprE2E w ℓ MP (Γ := u :: Γ) (.cons re.1.2 ε) r
      (Shp.max (liftTy (Pt := Pt) v) rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | Γ, _, ε, .letE (t := t) e b =>
      let re := aExprE2E w ℓ MP ε e
      let rb := aExprE2E w ℓ MP (Γ := t :: Γ) (.cons re.1 ε) b
      (rb.1, re.2 ∧ rb.2)
  | _, _, ε, .op o a =>
      let ra := aExprE2E w ℓ MP ε a
      let ro := e2eOpEvalE2E w ℓ o ra.1
      (ro.1, ra.2 ∧ ro.2)
  | _, .list t, _, .nil => (((0 : ℕ), Shp.zero (liftTy (Pt := Pt) t)), True)
  | _, .list t, ε, .cons a b =>
      let ra := aExprE2E w ℓ MP ε a; let rb := aExprE2E w ℓ MP ε b
      (((rb.1.1 + 1 : ℕ), Shp.max (liftTy (Pt := Pt) t) ra.1 rb.1.2),
        ra.2 ∧ rb.2 ∧ Fits w (rb.1.1 + 1))
  | _, _, ε, .len a => let ra := aExprE2E w ℓ MP ε a; (ra.1.1, ra.2)
  | _, _, ε, .take a b =>
      let ra := aExprE2E w ℓ MP ε a; let rb := aExprE2E w ℓ MP ε b
      (((min ra.1 rb.1.1 : ℕ), rb.1.2), ra.2 ∧ rb.2)
  | _, .list t, ε, .appendL K a b =>
      let ra := aExprE2E w ℓ MP ε a; let rb := aExprE2E w ℓ MP ε b
      (((min K (ra.1.1 + rb.1.1) : ℕ), Shp.max (liftTy (Pt := Pt) t) ra.1.2 rb.1.2),
        Fits w K ∧ ra.2 ∧ rb.2)
  | Γ, .opt t, ε, .findB K l p =>
      let rl := aExprE2E w ℓ MP ε l
      (rl.1.2, Fits w K ∧ rl.2 ∧ (aExprE2E w ℓ MP (Γ := t :: Γ) (.cons rl.1.2 ε) p).2)
  | Γ, _, ε, .anyB (t := t) K l p =>
      let rl := aExprE2E w ℓ MP ε l
      ((), Fits w K ∧ rl.2 ∧ (aExprE2E w ℓ MP (Γ := t :: Γ) (.cons rl.1.2 ε) p).2)
  | Γ, _, ε, .mapB (t := t) K l f =>
      let rl := aExprE2E w ℓ MP ε l
      let rf := aExprE2E w ℓ MP (Γ := t :: Γ) (.cons rl.1.2 ε) f
      (((min K rl.1.1 : ℕ), rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | Γ, u, ε, .foldrB (t := t) K l z f =>
      let rl := aExprE2E w ℓ MP ε l; let rz := aExprE2E w ℓ MP ε z
      let B := fun s => aExprE2E w ℓ MP (Γ := t :: u :: Γ) (.cons rl.1.2 (.cons s ε)) f
      (loopShp (liftTy (Pt := Pt) u) B rz.1 (min K rl.1.1),
        qFreeE2E (.foldrB K l z f) = true ∧
          Fits w K ∧ rl.2 ∧ rz.2 ∧ loopOk (liftTy (Pt := Pt) u) B rz.1 (min K rl.1.1) (fun _ => True))
  | _, .tbl t, ε, .tconst a =>
      let ra := aExprE2E w ℓ MP ε a
      (show Shp (.tbl (liftTy (Pt := Pt) t)) from ra.1, ra.2)
  | _, _, ε, .tget m i =>
      let rm := aExprE2E w ℓ MP ε m
      (rm.1, rm.2 ∧ (aExprE2E w ℓ MP ε i).2)
  | _, .tbl t, ε, .tset m i a =>
      let rm := aExprE2E w ℓ MP ε m; let ra := aExprE2E w ℓ MP ε a
      (Shp.max (liftTy (Pt := Pt) t) rm.1 ra.1, rm.2 ∧ (aExprE2E w ℓ MP ε i).2 ∧ ra.2)

theorem aExprPre_castExpr {w ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (h : t₁ = t₂) (ε : AEnv Γ)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t₁) :
    aExprPre w ℓ MP ε (castExpr h e) =
      (cast (congrArg Shp h) (aExprPre w ℓ MP ε e).1, (aExprPre w ℓ MP ε e).2) := by
  cases h; rfl

theorem liftE2EOp_dr_eq_aux {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) :
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EOp (Pt := Pt) o =
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o := by
  rcases o with o | cc | c
  · cases o <;> rfl
  · cases cc <;> rfl
  · cases c <;> rfl

theorem aExprPre_liftE2EExpr_aux {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (ε : AEnv (liftCtx (Pt := Pt) Γ))
      (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      aExprPre w ℓ MP ε (liftE2EExpr (Pt := Pt) e) = aExprE2E w ℓ MP ε e := by
  intro Γ t ε e
  induction e with
  | op o a iha =>
      dsimp only [liftE2EExpr, aExprE2E, e2eOpEvalE2E]
      rw [aExprPre_castExpr]
      dsimp only [aExprPre]
      rw [aExprPre_castExpr, iha ε]
  | foldrB K l z f ihl ihz ihf =>
      dsimp only [liftE2EExpr, aExprPre, aExprE2E]
      have hqf := qFree_liftE2EExpr_aux MP (.foldrB K l z f)
      dsimp only [liftE2EExpr] at hqf
      rw [hqf, ihl ε, ihz ε]
      have hB : (fun s => aExprPre w ℓ MP (.cons (aExprE2E w ℓ MP ε l).1.2 (.cons s ε))
            (liftE2EExpr (Pt := Pt) f)) =
          (fun s => aExprE2E w ℓ MP (Γ := _ :: _ :: _) (.cons (aExprE2E w ℓ MP ε l).1.2 (.cons s ε)) f) :=
        funext fun s => ihf (.cons _ (.cons s ε))
      rw [hB]
  | _ => simp [liftE2EExpr, aExprPre, aExprE2E, *]

theorem sokPre_e2eExpr_aux {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {U : Shp (liftTy (Pt := Pt) t)}
    (hok : (aExprE2E w ℓ MP ε e).2)
    (hle : Shp.Le (liftTy (Pt := Pt) t) (aExprE2E w ℓ MP ε e).1 U) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (liftE2EExpr (Pt := Pt) e)) U := by
  refine sokPre_of_aExprPre MP hw64 hw192 hPt512 hcap8ℓ hcapFit ?_ ?_
  · rw [aExprPre_liftE2EExpr_aux]; exact hok
  · rw [aExprPre_liftE2EExpr_aux]; exact hle

theorem sokPre_lift1Comp {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {ε : AEnv Γ}
    {argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a)}
    {body : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) [a] b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {U : Shp (liftTy (Pt := Pt) b)}
    (harg : SOKPre w ℓ capS MP hw0 ε (.ret argE) Sa)
    (hbody : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) [a]) (.cons Sa .nil)
      (liftSessionComp (Pt := Pt) body) U) :
    SOKPre w ℓ capS MP hw0 ε (lift1Comp argE body) U :=
  sokPre_bind harg (sokPre_wk1Comp hbody)

theorem sokPre_lift1Expr {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {ε : AEnv Γ}
    {argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a)}
    {body : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b}
    {Sa : Shp (liftTy (Pt := Pt) a)} {U : Shp (liftTy (Pt := Pt) b)}
    (harg : SOKPre w ℓ capS MP hw0 ε (.ret argE) Sa)
    (hbody : SOKPre w ℓ capS MP hw0 (Γ := liftCtx (Pt := Pt) [a]) (.cons Sa .nil)
      (.ret (liftE2EExpr (Pt := Pt) body)) U) :
    SOKPre w ℓ capS MP hw0 ε
      (.ret (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Expr argE body)) U :=
  sokPre_ret_letE harg (sokPre_wk1Expr hbody)

@[expose] def smpShpE2E (ℓ : ℕ) (Pt : Type)
    (s : _root_.ReductionDsl.UniformSamplerTag CryptoVerification.E2E.Costed.E2EUnifBase) :
    Shp (liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSamplers ℓ).sTy s)) :=
  cast (congrArg Shp
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSamp_sTy (Pt := Pt) s).symm)
    (smpShpAtom ℓ (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSamp s))

@[expose] def ansShpSessE2E (w ℓ capS : ℕ) (Pt : Type)
    (g : CryptoVerification.E2E.Costed.E2ESessionTag) :
    Shp (liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).cod g)) :=
  cast (congrArg Shp
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionTag_cod (Pt := Pt) g).symm)
    (ansShpSess w ℓ capS (liftSessionTag g))

@[expose] def aCompE2ESess (w ℓ capS : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t →
      Shp (liftTy (Pt := Pt) t) × Prop
  | _, _, ε, .ret e => aExprE2E w ℓ MP ε e
  | Γ, _, ε, .bind (t := a) c k =>
      let rc := aCompE2ESess w ℓ capS MP ε c
      let rk := aCompE2ESess w ℓ capS MP (Γ := a :: Γ) (.cons rc.1 ε) k
      (rk.1, rc.2 ∧ rk.2)
  | _, t, ε, .ite b c d =>
      let rc := aCompE2ESess w ℓ capS MP ε c
      let rd := aCompE2ESess w ℓ capS MP ε d
      (Shp.max (liftTy (Pt := Pt) t) rc.1 rd.1, (aExprE2E w ℓ MP ε b).2 ∧ rc.2 ∧ rd.2)
  | Γ, u, ε, .caseOpt (t := a) e n s =>
      let re := aExprE2E w ℓ MP ε e
      let rn := aCompE2ESess w ℓ capS MP ε n
      let rs := aCompE2ESess w ℓ capS MP (Γ := a :: Γ) (.cons (show Shp (liftTy (Pt := Pt) a) from re.1) ε) s
      (Shp.max (liftTy (Pt := Pt) u) rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | Γ, v, ε, .caseSum (t := a) (u := b) e l r =>
      let re := aExprE2E w ℓ MP ε e
      let rl := aCompE2ESess w ℓ capS MP (Γ := a :: Γ) (.cons re.1.1 ε) l
      let rr := aCompE2ESess w ℓ capS MP (Γ := b :: Γ) (.cons re.1.2 ε) r
      (Shp.max (liftTy (Pt := Pt) v) rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | _, _, ε, .sample s e =>
      (smpShpE2E ℓ Pt s,
        (aExprE2E w ℓ MP ε e).2 ∧
          smpPreOk w (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSamp s))
  | _, _, ε, .query g e =>
      (ansShpSessE2E w ℓ capS Pt g, (aExprE2E w ℓ MP ε e).2)
  | Γ, t, ε, .iter n e body =>
      let re := aExprE2E w ℓ MP ε e
      let B := fun s => aCompE2ESess w ℓ capS MP (Γ := t :: Γ) (.cons s ε) body
      (loopShp (liftTy (Pt := Pt) t) B re.1 n,
        Fits w n ∧ re.2 ∧ loopOk (liftTy (Pt := Pt) t) B re.1 n (fun _ => True))
  | Γ, _, ε, .findM (t := a) K l p =>
      let rl := aExprE2E w ℓ MP ε l
      (rl.1.2, Fits w K ∧ rl.2 ∧
        (aCompE2ESess w ℓ capS MP (Γ := a :: Γ) (.cons rl.1.2 ε) p).2)
  | Γ, _, ε, .anyM (t := a) K l p =>
      let rl := aExprE2E w ℓ MP ε l
      ((), Fits w K ∧ rl.2 ∧
        (aCompE2ESess w ℓ capS MP (Γ := a :: Γ) (.cons rl.1.2 ε) p).2)
  | Γ, _, ε, .mapM (t := a) K l f =>
      let rl := aExprE2E w ℓ MP ε l
      let rf := aCompE2ESess w ℓ capS MP (Γ := a :: Γ) (.cons rl.1.2 ε) f
      (((min K rl.1.1 : ℕ), rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | Γ, .prod .bool (.list t), ε, .consumeFirstM K l p mk =>
      let rl := aExprE2E w ℓ MP ε l
      let rmk := aExprE2E w ℓ MP (Γ := t :: Γ) (.cons rl.1.2 ε) mk
      (((), (rl.1.1, Shp.max (liftTy (Pt := Pt) t) rl.1.2 rmk.1)),
        (qFreeE2E l && qFreeE2E mk) = true ∧ Fits w K ∧ rl.2 ∧
          (aCompE2ESess w ℓ capS MP (Γ := t :: Γ) (.cons rl.1.2 ε) p).2 ∧ rmk.2)
  | Γ, u, ε, .foldM (t := a) K l z f =>
      let rl := aExprE2E w ℓ MP ε l
      let rz := aExprE2E w ℓ MP ε z
      let B := fun s => aCompE2ESess w ℓ capS MP (Γ := a :: u :: Γ) (.cons rl.1.2 (.cons s ε)) f
      (loopShp (liftTy (Pt := Pt) u) B rz.1 (min K rl.1.1),
        (qFreeE2E l && qFreeE2E z) = true ∧ Fits w K ∧ rl.2 ∧ rz.2 ∧
          loopOk (liftTy (Pt := Pt) u) B rz.1 (min K rl.1.1) (fun _ => True))

theorem aCompPre_liftSessionComp {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (ε : AEnv (liftCtx (Pt := Pt) Γ))
      (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t),
      aCompPre w ℓ capS MP ε (liftSessionComp (Pt := Pt) c) = aCompE2ESess w ℓ capS MP ε c := by
  intro Γ t ε c
  induction c with
  | ret e => exact aExprPre_liftE2EExpr_aux MP ε e
  | sample s e =>
      dsimp only [liftSessionComp, aCompE2ESess]
      rw [aCompPre_castComp]
      dsimp only [aCompPre]
      rw [aExprPre_castExpr, aExprPre_liftE2EExpr_aux]; rfl
  | query g e =>
      dsimp only [liftSessionComp, aCompE2ESess]
      rw [aCompPre_castComp]
      dsimp only [aCompPre]
      rw [aExprPre_castExpr, aExprPre_liftE2EExpr_aux]; rfl
  | iter n e body ihb =>
      dsimp only [liftSessionComp, aCompPre, aCompE2ESess]
      rw [aExprPre_liftE2EExpr_aux]
      have hB : (fun s => aCompPre w ℓ capS MP (.cons s ε) (liftSessionComp (Pt := Pt) body)) =
          (fun s => aCompE2ESess w ℓ capS MP (Γ := _ :: _) (.cons s ε) body) :=
        funext fun s => ihb (.cons s ε)
      rw [hB]
  | consumeFirstM K l p mk ihp =>
      dsimp only [liftSessionComp, aCompPre, aCompE2ESess]
      rw [qFree_liftE2EExpr_aux, qFree_liftE2EExpr_aux, aExprPre_liftE2EExpr_aux,
        ihp (.cons _ ε),
        aExprPre_liftE2EExpr_aux MP (Γ := _ :: _) (.cons _ ε) mk]
  | foldM K l z f ihf =>
      dsimp only [liftSessionComp, aCompPre, aCompE2ESess]
      rw [qFree_liftE2EExpr_aux, qFree_liftE2EExpr_aux, aExprPre_liftE2EExpr_aux,
        aExprPre_liftE2EExpr_aux]
      have hB : (fun s => aCompPre w ℓ capS MP
            (.cons (aExprE2E w ℓ MP ε l).1.2 (.cons s ε)) (liftSessionComp (Pt := Pt) f)) =
          (fun s => aCompE2ESess w ℓ capS MP (Γ := _ :: _ :: _)
            (.cons (aExprE2E w ℓ MP ε l).1.2 (.cons s ε)) f) :=
        funext fun s => ihf (.cons _ (.cons s ε))
      rw [hB]
  | _ => simp [liftSessionComp, aCompPre, aCompE2ESess, aExprPre_liftE2EExpr_aux, *]

theorem sokPre_of_aCompE2ESess {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t}
    {U : Shp (liftTy (Pt := Pt) t)}
    (hok : (aCompE2ESess w ℓ capS MP ε c).2)
    (hle : Shp.Le (liftTy (Pt := Pt) t) (aCompE2ESess w ℓ capS MP ε c).1 U) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε
      (liftSessionComp (Pt := Pt) c) U := by
  refine sokPre_mono (by rw [aCompPre_liftSessionComp]; exact hle)
    (sokPre_of_aCompPre MP hw64 hw192 hPt512 hcap8ℓ hcapFit _ ε ?_)
  rw [aCompPre_liftSessionComp]; exact hok

theorem sokPre_sample_e2e_aux {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (s : _root_.ReductionDsl.UniformSamplerTag CryptoVerification.E2E.Costed.E2EUnifBase)
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((CryptoVerification.E2E.Costed.e2eSamplers ℓ).sDom s))
    {U : Shp (liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSamplers ℓ).sTy s))}
    (he : (aExprE2E w ℓ MP ε e).2)
    (hsmp : smpPreOk w (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSamp s))
    (hle : Shp.Le _ (smpShpE2E ℓ Pt s) U) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε
      (liftSessionComp (Pt := Pt) (.sample s e)) U :=
  sokPre_of_aCompE2ESess MP hw64 hw192 hPt512 hcap8ℓ hcapFit (c := .sample s e)
    (by dsimp only [aCompE2ESess]; exact ⟨he, hsmp⟩) hle

@[expose] def aCompE2ECoin (w ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) Γ t →
      Shp (liftTy (Pt := Pt) t) × Prop
  | _, _, ε, .ret e => aExprE2E w ℓ MP ε e
  | Γ, _, ε, .bind (t := a) c k =>
      let rc := aCompE2ECoin w ℓ MP ε c
      let rk := aCompE2ECoin w ℓ MP (Γ := a :: Γ) (.cons rc.1 ε) k
      (rk.1, rc.2 ∧ rk.2)
  | _, t, ε, .ite b c d =>
      let rc := aCompE2ECoin w ℓ MP ε c
      let rd := aCompE2ECoin w ℓ MP ε d
      (Shp.max (liftTy (Pt := Pt) t) rc.1 rd.1, (aExprE2E w ℓ MP ε b).2 ∧ rc.2 ∧ rd.2)
  | Γ, u, ε, .caseOpt (t := a) e n s =>
      let re := aExprE2E w ℓ MP ε e
      let rn := aCompE2ECoin w ℓ MP ε n
      let rs := aCompE2ECoin w ℓ MP (Γ := a :: Γ) (.cons (show Shp (liftTy (Pt := Pt) a) from re.1) ε) s
      (Shp.max (liftTy (Pt := Pt) u) rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | Γ, v, ε, .caseSum (t := a) (u := b) e l r =>
      let re := aExprE2E w ℓ MP ε e
      let rl := aCompE2ECoin w ℓ MP (Γ := a :: Γ) (.cons re.1.1 ε) l
      let rr := aCompE2ECoin w ℓ MP (Γ := b :: Γ) (.cons re.1.2 ε) r
      (Shp.max (liftTy (Pt := Pt) v) rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | _, _, ε, .sample s e =>
      (smpShpE2E ℓ Pt s,
        (aExprE2E w ℓ MP ε e).2 ∧
          smpPreOk w (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSamp s))
  | _, _, _, .query q _ => Empty.elim q
  | Γ, t, ε, .iter n e body =>
      let re := aExprE2E w ℓ MP ε e
      let B := fun s => aCompE2ECoin w ℓ MP (Γ := t :: Γ) (.cons s ε) body
      (loopShp (liftTy (Pt := Pt) t) B re.1 n,
        Fits w n ∧ re.2 ∧ loopOk (liftTy (Pt := Pt) t) B re.1 n (fun _ => True))
  | Γ, _, ε, .findM (t := a) K l p =>
      let rl := aExprE2E w ℓ MP ε l
      (rl.1.2, Fits w K ∧ rl.2 ∧
        (aCompE2ECoin w ℓ MP (Γ := a :: Γ) (.cons rl.1.2 ε) p).2)
  | Γ, _, ε, .anyM (t := a) K l p =>
      let rl := aExprE2E w ℓ MP ε l
      ((), Fits w K ∧ rl.2 ∧
        (aCompE2ECoin w ℓ MP (Γ := a :: Γ) (.cons rl.1.2 ε) p).2)
  | Γ, _, ε, .mapM (t := a) K l f =>
      let rl := aExprE2E w ℓ MP ε l
      let rf := aCompE2ECoin w ℓ MP (Γ := a :: Γ) (.cons rl.1.2 ε) f
      (((min K rl.1.1 : ℕ), rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | Γ, .prod .bool (.list t), ε, .consumeFirstM K l p mk =>
      let rl := aExprE2E w ℓ MP ε l
      let rmk := aExprE2E w ℓ MP (Γ := t :: Γ) (.cons rl.1.2 ε) mk
      (((), (rl.1.1, Shp.max (liftTy (Pt := Pt) t) rl.1.2 rmk.1)),
        (qFreeE2E l && qFreeE2E mk) = true ∧ Fits w K ∧ rl.2 ∧
          (aCompE2ECoin w ℓ MP (Γ := t :: Γ) (.cons rl.1.2 ε) p).2 ∧ rmk.2)
  | Γ, u, ε, .foldM (t := a) K l z f =>
      let rl := aExprE2E w ℓ MP ε l
      let rz := aExprE2E w ℓ MP ε z
      let B := fun s => aCompE2ECoin w ℓ MP (Γ := a :: u :: Γ) (.cons rl.1.2 (.cons s ε)) f
      (loopShp (liftTy (Pt := Pt) u) B rz.1 (min K rl.1.1),
        (qFreeE2E l && qFreeE2E z) = true ∧ Fits w K ∧ rl.2 ∧ rz.2 ∧
          loopOk (liftTy (Pt := Pt) u) B rz.1 (min K rl.1.1) (fun _ => True))

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
