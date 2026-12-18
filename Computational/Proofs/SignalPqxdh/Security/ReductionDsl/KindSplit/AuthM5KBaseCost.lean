/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseRo
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Cost, Size, `.random64`, and Query Bounds for `AuthM5KBase`

Provides modular step-cost, syntax-tree size, literal-size, `.random64`-coin, and primitive-query
bounds for every shared Audit M5 building block in `AuthM5KBase`:
- atomic shadow RO arms and sync (`roM5ShadowArmC`, `roRootM5ShadowArmC`, `syncM5ShadowRespC`),
- generic `liftM5Comp1` / `liftM5PrimChal1` transfer lemmas,
- shared one-key M5 base handlers (`m5InitPrin1KeyB`, `m5CorruptB`, `m5GenSpkB`, `m5GenOpkB`,
  `m5RegisterB`),
- shared M5 send/recv prepare, finish, cache, schedule, and finalize blocks.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup Bytes authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle
  PTag PSamp B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface pqAtomicSig pqAtomicOps PB bits drKeyT)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  TagLift AtomicIface embedTy mapExpr mapComp exprRename compRename
  exprRename_cost exprRename_size mapExpr_size exprLitSize compLitSize pqOpLitSize
  compRename_cost compRename_size compRename_queries
  mapComp_cost_two_mul_le mapComp_size_le mapComp_queries_le
  sampR64W r64W)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  roAvlTy roRootAvlTy roBothAvlTy roListAtomicTy roRootListAtomicTy authRespAtomicTy
  liftExpr1 liftExpr2 aNoneAtomicE aDrKeyAtomicE aRootKdfAtomicE
  roShadowStepC roRootShadowStepC syncRoBothC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseRo (
  roShadowStepC_queries_zero roShadowStepC_cost_le roShadowStepC_size_le
  roRootShadowStepC_queries_zero roRootShadowStepC_cost_le roRootShadowStepC_size_le
  syncRoBothC_queries_zero syncRoBothC_cost_le syncRoBothC_size_le)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV findMV anyMV consumeFirstMV
  eLet eCaseOpt eCaseSum eFind eAny eMap litB bytesLen bytesBeq bytesBeqWM u32OfNat u32Beq
  boolOr boolBeq natEq nat2Eq nat3Eq bytes2Eq optU32Eq sidEq kyberEq kyberCheckE
  isSomeE optFst optSnd encEC encKEM firstMsgADE buildSecretsE takeKB catB
  samplePrim queryPrim liftPrimComp primW primWS
  drKeyTy msgKeysTy authStateTy authHybridStateTy sendQTy recvQTy sessionIdTy recvFinishTagTy
  preKeyBundleTy
  peMk peUpd peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peCorrupted
  sbMk sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk
  oeMk oeUpd oeOpkSk oeOpkPk oeConsumed
  pkbIkB pkbSpkId pkbSpkB pkbSpkSig pkbOpkB? pkbPqspkId pkbPqspkB pkbPqspkSig
  hdrIkAPk hdrEkAPk hdrSpkId hdrOpkId? hdrPqspkId hdrKemCt hdMk
  pkmHdr pkmEphAPk pkmPqRatchetMsg pkmAeadCt pmMk
  buMk seMk soMk snoMk roMk rnoMk soMarkMatched snoMarkMatched ikrMk rkrMk iasMk
  soA0 soB0 soSb soOb soA1 soPk1 soCt soM soMatched
  snoA0 snoB0 snoSb snoA1 snoPk1 snoCt snoM snoMatched
  roBCorr roA0 roB0 roSb roOb roA1 roPk1 roCt roM
  rnoBCorr rnoA0 rnoB0 rnoSb rnoA1 rnoPk1 rnoCt rnoM
  aseEkASk aseFresh aseSpkHonest asePqspkHonest aseChallenged
  ikrPqspkPk ikrKemCt ikrKemSs rkrPqspkPk rkrKemCt rkrKemSs
  bytesCons bytesVarint eLet2 widenB optU32Eq optU32Eq_cost bits_4096
  iasSid iasIkAPk iasPeerIkPk iasPeerSpkPk iasPeerOpkPk? iasEkAPk iasPeerPqspkPk iasKemCt
  iasEphAPk iasDrKey iasRk1 iasMkSeed iasCk1_1
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples
  asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
  asRoCache asRootRoCache asAdvKeys stMk stUpd
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd
  aNone aInitPrin aPk aCorr aBundle aSendFresh aSendUnfresh aRecvHonest aRecvUnfresh
  findHonestC isAdvRegC isGameSpkC isGameOpkC koskBundleOkC koskSenderOkC resolveSigPkC
  checkBundleProvenanceExactC checkBundleSpkHonIdealC matchIdealAuthHandshakeC
  matchSentOPKC matchSentNoOPKC hkdfRoC rootRoC
  allHonestEcPksAuthDslK hasDuplicateBytesDsl hasBadSigAuthDsl
  hasKemPkCollisionAuthDsl hasBadKemShCrRecordsDsl notAllChallengedCleanDsl
  bits_0 bits_32 authMaxMsgLen_val authMaxWireLen_val
  cost_boolOr cost_boolBeq cost_litB cost_catB cost_encEC cost_encKEM cost_takeKB
  cost_bytesLen cost_bytesBeq cost_bytesBeqWM cost_u32OfNat cost_u32Beq
  cost_samplePrim cost_queryPrim cost_letC cost_liftPrimComp
  firstMsgADE_cost buildSecretsE_cost sidEq_cost kyberCheckE_cost
  koskBundleOkC_cost koskSenderOkC_cost checkBundleProvenanceExactC_cost
  matchIdealAuthHandshakeC_cost hkdfRoC_cost rootRoC_cost
  hasDuplicateBytesDsl_cost hasBadSigAuthDsl_cost hasKemPkCollisionAuthDsl_cost
  hasBadKemShCrRecordsDsl_cost notAllChallengedCleanDsl_cost
  queries_letC koskBundleOkC_queries koskSenderOkC_queries
  checkBundleProvenanceExactC_queries matchIdealAuthHandshakeC_queries)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  roCacheLegTy rootRoCacheLegTy idealRootCacheTy m5MkSaltCacheTy authM5StateTy bKeyTy mkKeyTy
  m5Hyb m5Irc m5Mkc m5Base m5Upd m5SetBase bKeyEq mkKeyEq isTargetB2RootKeyE
  authM5AtomicTy authM5ShadowStTy m5RoCacheE m5RootRoCacheE m5HasWonE m5SetRoCacheE
  m5SetRootRoCacheE roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1
  liftM5PrimChal1 m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsSid pmsUEntry pmsPeer? pmsFlags pmsIsFresh pmsIsIdeal pmsSpkHon
  pmsOpkHon pmsPqspkHon pmsBundle pmsM01 pmsKeys7 pmsEkASk pmsEkAPk pmsSs pmsKemCt
  pmsEphASk pmsEphAPk pmsSpqrCoins pmsDrKey pmsRkCk pmsRk1 pmsCk1_0 pmsMsgPlain pmsCaches
  pmsRoCache pmsRootRoCache m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  finishNonIdealSendKC finishUnifSendKC m5RecvSchedResTy preparedM5RecvTy pmrSecrets pmrDhR
  pmrAd pmrMsg pmrMatched? pmrSameEph pmrHstDec prepareAuthM5RecvKC finishAuthM5RecvKC
  evalIdealRootCacheKC evalMkSaltCacheKC evalCorruptedTailKC finishRecvG3_7TailKC
  evalRecvScheduleG3_7KC finalizeAuthM5BodyKC finalizeAuthM5HybKC finalizeAuthM5ClosedKC)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astExprM astCompW astExprW sqWeightSpec)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## Section 1: Generic `liftPrimComp` / `liftM5*` and Atomic Shadow RO Bounds -/

theorem liftPrimComp_size {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := C) c).size = c.size := by
  induction c <;> simp only [liftPrimComp, Comp.size, *]

theorem liftPrimComp_litSize {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (liftPrimComp (C := C) c) = compLitSize c := by
  induction c <;> simp only [liftPrimComp, compLitSize, *]

theorem liftPrimComp_queries {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ)
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := C) c).queries w ws = c.queries (fun g => w (.inl g)) ws := by
  induction c <;> simp only [liftPrimComp, Comp.queries, *]

theorem liftM5Comp1_cost_two_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (liftM5Comp1 tl c e).cost ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W tl.hsmp) := by
  have hM := mapComp_cost_two_mul_le tl c
  simp only [liftM5Comp1, Comp.cost, compRename_cost]
  omega

theorem liftM5Comp1_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5Comp1 tl c e).size ≤ e.size + 2 + 10 * c.size + compLitSize c := by
  have hM := mapComp_size_le tl htl c
  simp only [liftM5Comp1, Comp.size, compRename_size]
  omega

theorem liftM5Comp1_queries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5Comp1 tl c e).queries w' (fun _ => 0) ≤ c.queries w ws := by
  have hM := mapComp_queries_le tl w ws w' hw c
  simp only [liftM5Comp1, Comp.queries, compRename_queries, Nat.zero_add]
  exact hM

theorem liftM5PrimChal1_cost_two_mul_le {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    2 * (liftM5PrimChal1 tl c e).cost ≤
      2 * e.cost + 4 + 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) := by
  have h := liftM5Comp1_cost_two_mul_le tl (liftPrimComp (C := C) c) e
  have hq : (liftPrimComp (C := C) c).queries (fun _ => 0) (sampR64W tl.hsmp) =
      c.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) :=
    liftPrimComp_queries (C := C) (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) c
  rw [cost_liftPrimComp, hq] at h
  exact h

theorem liftM5PrimChal1_size_le {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (htl : tl.QuerySizeLe) {a r : PT}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5PrimChal1 tl c e).size ≤ e.size + 2 + 10 * c.size + compLitSize c := by
  have h := liftM5Comp1_size_le tl htl (liftPrimComp (C := C) c) e
  rw [liftPrimComp_size, liftPrimComp_litSize] at h
  exact h

theorem liftM5PrimChal1_queries_le {C : ChallengerOracle}
    {A : AtomicIface (_root_.SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ)
    (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : (pqChalIface C).Tag) (e : Expr pqAtomicOps Γ (embedTy ((pqChalIface C).dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5PrimChal1 tl c e).queries w' (fun _ => 0) ≤ c.queries (fun g => w (.inl g)) ws := by
  have h := liftM5Comp1_queries_le tl w ws w' hw (liftPrimComp (C := C) c) e
  rw [liftPrimComp_queries] at h
  exact h

private theorem liftExpr1_cost_le {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) {C : ℕ}
    (hc : (mapExpr e).cost + 1 ≤ C) : (liftExpr1 e argE).cost ≤ argE.cost + C := by
  simp only [liftExpr1, Expr.cost, exprRename_cost]; omega

private theorem liftExpr1_size_le {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) {S : ℕ}
    (hs : e.size + exprLitSize e + 1 ≤ S) : (liftExpr1 e argE).size ≤ argE.size + S := by
  simp only [liftExpr1, Expr.size, exprRename_size, mapExpr_size]; omega

private theorem liftExpr2_cost_le {a b c : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (a0 : Expr pqAtomicOps Γ (embedTy a)) (a1 : Expr pqAtomicOps Γ (embedTy b)) {C : ℕ}
    (hc : (mapExpr e).cost + 2 ≤ C) : (liftExpr2 e a0 a1).cost ≤ a0.cost + a1.cost + C := by
  simp only [liftExpr2, Expr.cost, exprRename_cost]; omega

private theorem liftExpr2_size_le {a b c : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (a0 : Expr pqAtomicOps Γ (embedTy a)) (a1 : Expr pqAtomicOps Γ (embedTy b)) {S : ℕ}
    (hs : e.size + exprLitSize e + 2 ≤ S) : (liftExpr2 e a0 a1).size ≤ a0.size + a1.size + S := by
  simp only [liftExpr2, Expr.size, exprRename_size, mapExpr_size]; omega

theorem m5RoCacheE_cost {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5RoCacheE mstE).cost ≤ mstE.cost + 25 := by unfold m5RoCacheE; apply liftExpr1_cost_le; decide

theorem m5RootRoCacheE_cost {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5RootRoCacheE mstE).cost ≤ mstE.cost + 26 := by unfold m5RootRoCacheE; apply liftExpr1_cost_le; decide

theorem m5HasWonE_cost {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5HasWonE mstE).cost ≤ mstE.cost + 10 := by unfold m5HasWonE; apply liftExpr1_cost_le; decide

theorem m5SetRoCacheE_cost {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) :
    (m5SetRoCacheE mstE roE).cost ≤ mstE.cost + roE.cost + 270 := by
  unfold m5SetRoCacheE; exact Nat.le_trans (liftExpr2_cost_le (C := 270) _ _ _ (by decide)) (by omega)

theorem m5SetRootRoCacheE_cost {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy) :
    (m5SetRootRoCacheE mstE rootE).cost ≤ mstE.cost + rootE.cost + 270 := by
  unfold m5SetRootRoCacheE; exact Nat.le_trans (liftExpr2_cost_le (C := 270) _ _ _ (by decide)) (by omega)

theorem m5RoCacheE_size {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5RoCacheE mstE).size ≤ mstE.size + 30 := by unfold m5RoCacheE; apply liftExpr1_size_le; decide

theorem m5RootRoCacheE_size {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5RootRoCacheE mstE).size ≤ mstE.size + 30 := by unfold m5RootRoCacheE; apply liftExpr1_size_le; decide

theorem m5HasWonE_size {Γ : List (Ty pqAtomicSig)} (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    (m5HasWonE mstE).size ≤ mstE.size + 12 := by unfold m5HasWonE; apply liftExpr1_size_le; decide

theorem m5SetRoCacheE_size {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) :
    (m5SetRoCacheE mstE roE).size ≤ mstE.size + roE.size + 280 := by
  unfold m5SetRoCacheE; exact Nat.le_trans (liftExpr2_size_le (S := 280) _ _ _ (by decide)) (by omega)

theorem m5SetRootRoCacheE_size {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy) :
    (m5SetRootRoCacheE mstE rootE).size ≤ mstE.size + rootE.size + 280 := by
  unfold m5SetRootRoCacheE; exact Nat.le_trans (liftExpr2_size_le (S := 280) _ _ _ (by decide)) (by omega)

private theorem aDrKeyAtomicE_cs {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (drKeyT (ℓ := 0) (Pt := Empty))) :
    (aDrKeyAtomicE e).cost ≤ e.cost + 15 ∧ (aDrKeyAtomicE e).size ≤ e.size + 15 :=
  ⟨by unfold aDrKeyAtomicE; apply liftExpr1_cost_le; decide, by unfold aDrKeyAtomicE; apply liftExpr1_size_le; decide⟩

private theorem aRootKdfAtomicE_cs {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (aRootKdfAtomicE e).cost ≤ e.cost + 25 ∧ (aRootKdfAtomicE e).size ≤ e.size + 25 :=
  ⟨by unfold aRootKdfAtomicE; apply liftExpr1_cost_le; decide, by unfold aRootKdfAtomicE; apply liftExpr1_size_le; decide⟩

theorem roM5ShadowArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roM5ShadowArmC A checkAuth cap msE secE).queries w (fun _ => 0) = 0 := by
  cases checkAuth <;> simp [roM5ShadowArmC, Comp.queries, roShadowStepC_queries_zero]

theorem roM5ShadowArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roM5ShadowArmC A checkAuth cap msE secE).cost ≤ 4420 * bits cap + 1540 + msE.cost + secE.cost := by
  unfold roM5ShadowArmC
  let Γ1 := Ty.prod authM5ShadowStTy (PB 192) :: Γ
  let Γ2 := Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy) :: Γ1
  have hw := m5HasWonE_cost (Γ := Γ1) (.fst (.fst .v0))
  have h1 := roShadowStepC_cost_le A cap (Γ := Γ1) (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
  have h2 := m5RoCacheE_cost (Γ := Γ1) (.fst (.fst .v0))
  have h3 := (aDrKeyAtomicE_cs (Γ := Γ2) (.fst .v0)).1
  have h4 := m5SetRoCacheE_cost (Γ := Γ2) (.fst (.fst .v1)) (.fst (.snd .v0))
  cases checkAuth <;> (
    dsimp only [aNoneAtomicE, Expr.v0, Expr.v1] at hw h1 h2 h3 h4 ⊢
    simp only [Bool.false_eq_true, ite_true, ite_false, Comp.cost, Expr.cost] at hw h1 h2 h3 h4 ⊢
    omega)

theorem roM5ShadowArmC_var_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (hms : msE.cost ≤ 5) (hsec : secE.cost ≤ 5) :
    (roM5ShadowArmC A checkAuth cap msE secE).cost ≤ 4420 * bits cap + 1550 := by
  have := roM5ShadowArmC_cost_le A checkAuth cap msE secE; omega

theorem roM5ShadowArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roM5ShadowArmC A checkAuth cap msE secE).size ≤ 2360 + 2 * bits (avlHeightCap cap) + msE.size + secE.size := by
  unfold roM5ShadowArmC
  let Γ1 := Ty.prod authM5ShadowStTy (PB 192) :: Γ
  let Γ2 := Ty.prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy) :: Γ1
  have hw := m5HasWonE_size (Γ := Γ1) (.fst (.fst .v0))
  have h1 := roShadowStepC_size_le A cap (Γ := Γ1) (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
  have h2 := m5RoCacheE_size (Γ := Γ1) (.fst (.fst .v0))
  have h3 := (aDrKeyAtomicE_cs (Γ := Γ2) (.fst .v0)).2
  have h4 := m5SetRoCacheE_size (Γ := Γ2) (.fst (.fst .v1)) (.fst (.snd .v0))
  cases checkAuth <;> (
    dsimp only [aNoneAtomicE, Expr.v0, Expr.v1] at hw h1 h2 h3 h4 ⊢
    simp only [Bool.false_eq_true, ite_true, ite_false, Comp.size, Expr.size] at hw h1 h2 h3 h4 ⊢
    omega)

theorem roRootM5ShadowArmC_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (w : A.toIface.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).queries w (fun _ => 0) = 0 := by
  cases checkAuth <;> simp [roRootM5ShadowArmC, Comp.queries, roRootShadowStepC_queries_zero]

theorem roRootM5ShadowArmC_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).cost ≤ 4080 * bits cap + 1150 + msE.cost + inpE.cost := by
  unfold roRootM5ShadowArmC
  let Γ1 := Ty.prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ
  let Γ2 := Ty.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy) :: Γ1
  have hw := m5HasWonE_cost (Γ := Γ1) (.fst (.fst .v0))
  have h1 := roRootShadowStepC_cost_le A cap (Γ := Γ1) (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd
      (.fst .v0))) (.snd .v0)
  have h2 := m5RootRoCacheE_cost (Γ := Γ1) (.fst (.fst .v0))
  have h3 := (aRootKdfAtomicE_cs (Γ := Γ2) (.fst .v0)).1
  have h4 := m5SetRootRoCacheE_cost (Γ := Γ2) (.fst (.fst .v1)) (.fst (.snd .v0))
  cases checkAuth <;> (
    dsimp only [aNoneAtomicE, Expr.v0, Expr.v1] at hw h1 h2 h3 h4 ⊢
    simp only [Bool.false_eq_true, ite_true, ite_false, Comp.cost, Expr.cost] at hw h1 h2 h3 h4 ⊢
    omega)

theorem roRootM5ShadowArmC_var_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (hms : msE.cost ≤ 5) (hinp : inpE.cost ≤ 5) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).cost ≤ 4420 * bits cap + 1350 := by
  have := roRootM5ShadowArmC_cost_le A checkAuth cap msE inpE; have := _root_.ReductionDsl.one_le_bits cap; omega

theorem roRootM5ShadowArmC_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (roRootM5ShadowArmC A checkAuth cap msE inpE).size ≤ 2410 + 2 * bits (avlHeightCap cap) + msE.size + inpE.size := by
  unfold roRootM5ShadowArmC
  let Γ1 := Ty.prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ
  let Γ2 := Ty.prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy) :: Γ1
  have hw := m5HasWonE_size (Γ := Γ1) (.fst (.fst .v0))
  have h1 := roRootShadowStepC_size_le A cap (Γ := Γ1) (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd
      (.fst .v0))) (.snd .v0)
  have h2 := m5RootRoCacheE_size (Γ := Γ1) (.fst (.fst .v0))
  have h3 := (aRootKdfAtomicE_cs (Γ := Γ2) (.fst .v0)).2
  have h4 := m5SetRootRoCacheE_size (Γ := Γ2) (.fst (.fst .v1)) (.fst (.snd .v0))
  cases checkAuth <;> (
    dsimp only [aNoneAtomicE, Expr.v0, Expr.v1] at hw h1 h2 h3 h4 ⊢
    simp only [Bool.false_eq_true, ite_true, ite_false, Comp.size, Expr.size] at hw h1 h2 h3 h4 ⊢
    omega)

theorem syncM5ShadowRespC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncM5ShadowRespC (I := I) cap rsmE roBothE).queries w ws = 0 := by
  simp [syncM5ShadowRespC, Comp.queries, syncRoBothC_queries_zero]

theorem syncM5ShadowRespC_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncM5ShadowRespC (I := I) cap rsmE roBothE).cost ≤ 8500 * bits cap + 2050 + rsmE.cost + roBothE.cost := by
  unfold syncM5ShadowRespC
  let Γ1 := Ty.prod (.prod authRespAtomicTy authM5AtomicTy) roBothAvlTy :: Γ
  have h1 := syncRoBothC_cost_le (I := I) cap (Γ := Γ1) (m5RoCacheE (.snd (.fst .v0))) (m5RootRoCacheE (.snd
      (.fst .v0))) (.snd .v0)
  have h2 := m5RoCacheE_cost (Γ := Γ1) (.snd (.fst .v0))
  have h3 := m5RootRoCacheE_cost (Γ := Γ1) (.snd (.fst .v0))
  dsimp only [Expr.v0, Expr.v1] at h1 h2 h3 ⊢; simp only [Comp.cost, Expr.cost] at h1 h2 h3 ⊢; omega

theorem syncM5ShadowRespC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncM5ShadowRespC (I := I) cap rsmE roBothE).size ≤ 3860 + 4 * bits (avlHeightCap cap) + rsmE.size + roBothE.size := by
  unfold syncM5ShadowRespC
  let Γ1 := Ty.prod (.prod authRespAtomicTy authM5AtomicTy) roBothAvlTy :: Γ
  have h1 := syncRoBothC_size_le (I := I) cap (Γ := Γ1) (m5RoCacheE (.snd (.fst .v0))) (m5RootRoCacheE (.snd
      (.fst .v0))) (.snd .v0)
  have h2 := m5RoCacheE_size (Γ := Γ1) (.snd (.fst .v0))
  have h3 := m5RootRoCacheE_size (Γ := Γ1) (.snd (.fst .v0))
  dsimp only [Expr.v0, Expr.v1] at h1 h2 h3 ⊢; simp only [Comp.size, Expr.size] at h1 h2 h3 ⊢; omega

/-! ## Section 2: `AstMetric` Specs & Helpers for `pqxdhOps` -/

@[local simp] private theorem samplePrim_r64_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W rfl) = r64W s := rfl

@[local simp] private theorem queryPrim_r64_eq {Γ : List PT} (g : PTag)
    (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W rfl) = 0 := rfl

@[local simp] private theorem samplePrim_prim_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl

@[local simp] private theorem queryPrim_prim_eq {Γ : List PT} (g : PTag)
    (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries primW primWS = 1 := rfl

@[local simp] private theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).cost = 1 := rfl

private theorem bool_ite_eq_cond {α : Sort*} (b : Bool) (t e : α) :
    (if b = true then t else e) = cond b t e := by
  cases b <;> rfl

@[local simp] private theorem m5_pqxdhOps_opSize_inl (o : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

@[local simp] private theorem m5_pqxdhOps_opSize_inr (o : _root_.SignalPqxdh.LegacyCosted.UOp) :
    pqxdhOps.opSize (@Sum.inr _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

private def sizeSpec {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := bits; cNone := 1; cNil := 1
  cOp := fun o => pqxdhOps.opSize o + 1
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK := bits; cDivK := bits; cModK := bits
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1
  cTake := 1; cTget := 1; cLetE := 1
  cAppendL := fun k => bits k + 1; cFindB := fun k => bits k + 1
  cAnyB := fun k => bits k + 1; cMapB := fun k => bits k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 1; cFoldrB := fun k => bits k + 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1
  cIter := fun k => bits k + 1; cFindM := fun k => bits k + 1
  cAnyM := fun k => bits k + 1; cMapM := fun k => bits k + 1
  cConsumeFirstM := fun k => bits k + 1; cFoldM := fun k => bits k + 1

private theorem expr_size_eq_astM {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    e.size = astExprM (sizeSpec I) e := by
  induction e <;> simp only [Expr.size, astExprM, *] <;> dsimp only [sizeSpec] <;> omega

private theorem comp_size_eq_astM {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    c.size = astCompM (sizeSpec I) c := by
  induction c <;> simp only [Comp.size, astCompM, ← expr_size_eq_astM I, *] <;>
    dsimp only [sizeSpec] <;> omega

private def litSpec {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 0; cUnit := 0; cBool := 0; cNat := fun _ => 0; cNone := 0; cNil := 0
  cOp := pqOpLitSize
  cNot := 0; cFst := 0; cSnd := 0; cInl := 0; cInr := 0; cSome := 0; cLen := 0; cTconst := 0
  cMulK := fun _ => 0; cDivK := fun _ => 0; cModK := fun _ => 0
  cAdd := 0; cSub := 0; cLt := 0; cEqN := 0; cAnd := 0; cPair := 0; cCons := 0
  cTake := 0; cTget := 0; cLetE := 0
  cAppendL := fun _ => 0; cFindB := fun _ => 0; cAnyB := fun _ => 0; cMapB := fun _ => 0
  cIte := 0; cCaseOpt := 0; cCaseSum := 0; cTset := 0; cFoldrB := fun _ => 0
  cRet := 0; cBind := 0; cCIte := 0; cCCaseOpt := 0; cCCaseSum := 0
  cSample := fun _ => 0; cQuery := fun _ => 0
  cIter := fun _ => 0; cFindM := fun _ => 0; cAnyM := fun _ => 0; cMapM := fun _ => 0
  cConsumeFirstM := fun _ => 0; cFoldM := fun _ => 0

private theorem expr_lit_eq_astM {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    exprLitSize e = astExprM (litSpec I) e := by
  induction e <;> simp only [exprLitSize, astExprM, *] <;> dsimp only [litSpec] at * <;> omega

private theorem comp_lit_le_astM {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    compLitSize c ≤ astCompM (litSpec I) c := by
  induction c <;> simp only [compLitSize, astCompM, ← expr_lit_eq_astM I, *] <;>
    dsimp only [litSpec] at * <;> omega

private theorem astM_let1_guard_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sp : AstCostSpec pqSig pqxdhOps I) {Γ : List PT} {a t : PT}
    (e : Expr pqxdhOps Γ a) (checkAuth : Bool)
    (c : Expr pqxdhOps (a :: Γ) .bool) (r : Expr pqxdhOps (a :: Γ) t)
    (body : Comp pqxdhOps I (a :: Γ) t) :
    astCompM sp (.bind (.ret e) ((if checkAuth then fun b => .ite c (.ret r) b else id) body)) ≤
      astCompM sp (.bind (.ret e) (.ite c (.ret r) body)) := by
  cases checkAuth <;> simp only [Bool.false_eq_true, ↓reduceIte, id, astCompM] <;> omega

private theorem astM_let2_guard_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sp : AstCostSpec pqSig pqxdhOps I) {Γ : List PT} {a b t : PT}
    (e₁ : Expr pqxdhOps Γ a) (e₂ : Expr pqxdhOps (a :: Γ) b) (checkAuth : Bool)
    (c : Expr pqxdhOps (b :: a :: Γ) .bool) (r : Expr pqxdhOps (b :: a :: Γ) t)
    (body : Comp pqxdhOps I (b :: a :: Γ) t) :
    astCompM sp (.bind (.ret e₁) (.bind (.ret e₂)
      ((if checkAuth then fun k => .ite c (.ret r) k else id) body))) ≤
      astCompM sp (.bind (.ret e₁) (.bind (.ret e₂) (.ite c (.ret r) body))) := by
  cases checkAuth <;> simp only [Bool.false_eq_true, ↓reduceIte, id, astCompM] <;> omega

private theorem astW_let1_guard_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sp : AstCostSpec pqSig pqxdhOps I) {Γ : List PT} {a t : PT}
    (e : Expr pqxdhOps Γ a) (checkAuth : Bool)
    (c : Expr pqxdhOps (a :: Γ) .bool) (r : Expr pqxdhOps (a :: Γ) t)
    (body : Comp pqxdhOps I (a :: Γ) t) :
    astCompW sp (.bind (.ret e) ((if checkAuth then fun b => .ite c (.ret r) b else id) body)) ≤
      astCompW sp (.bind (.ret e) (.ite c (.ret r) body)) := by
  cases checkAuth <;> simp only [Bool.false_eq_true, ↓reduceIte, id, astCompW] <;> omega

private theorem astW_let2_guard_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sp : AstCostSpec pqSig pqxdhOps I) {Γ : List PT} {a b t : PT}
    (e₁ : Expr pqxdhOps Γ a) (e₂ : Expr pqxdhOps (a :: Γ) b) (checkAuth : Bool)
    (c : Expr pqxdhOps (b :: a :: Γ) .bool) (r : Expr pqxdhOps (b :: a :: Γ) t)
    (body : Comp pqxdhOps I (b :: a :: Γ) t) :
    astCompW sp (.bind (.ret e₁) (.bind (.ret e₂)
      ((if checkAuth then fun k => .ite c (.ret r) k else id) body))) ≤
      astCompW sp (.bind (.ret e₁) (.bind (.ret e₂) (.ite c (.ret r) body))) := by
  cases checkAuth <;> simp only [Bool.false_eq_true, ↓reduceIte, id, astCompW] <;> omega

private def costSpec {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := bits; cNone := 1; cNil := 1
  cOp := pqxdhOps.cost
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK := bits; cDivK := bits; cModK := bits
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1
  cTake := 1; cTget := 64; cLetE := 1
  cAppendL := fun k => k + 1; cFindB := fun k => k + 1
  cAnyB := fun k => k + 1; cMapB := fun k => k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 128; cFoldrB := fun k => k + 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := I.smp.sCost; cQuery := I.qCost
  cIter := fun k => k + 1; cFindM := fun k => k + 1
  cAnyM := fun k => k + 1; cMapM := fun k => k + 1
  cConsumeFirstM := fun k => k + 1; cFoldM := fun k => k + 1

private theorem expr_cost_eq_astW {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    e.cost = astExprW (costSpec I) e := by
  induction e <;>
    simp only [Expr.cost, astExprW, *] <;>
    dsimp only [costSpec] <;>
    (try rw [Nat.mul_add, Nat.mul_one]) <;> omega

private theorem comp_cost_eq_astW {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    c.cost = astCompW (costSpec I) c := by
  induction c <;>
    simp only [Comp.cost, astCompW, ← expr_cost_eq_astW I, *] <;>
    dsimp only [costSpec] <;>
    (try rw [Nat.mul_add, Nat.mul_one]) <;> omega

private theorem expr_sqWeight_zero {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    astExprW (sqWeightSpec I ws w) e = 0 := by
  induction e <;> simp only [astExprW, *] <;> dsimp only [sqWeightSpec] <;> omega

private theorem comp_queries_eq_astW {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    c.queries w ws = astCompW (sqWeightSpec I ws w) c := by
  induction c <;>
    simp only [Comp.queries, astCompW, expr_sqWeight_zero, *] <;>
    dsimp only [sqWeightSpec] <;> simp only [Nat.zero_add, Nat.add_zero]

/-! ### Shared Base M5 Handlers (`m5InitPrin1KeyB`, `m5CorruptB`, `m5GenSpkB`, `m5GenOpkB`, `m5RegisterB`) -/

theorem m5InitPrin1KeyB_cost_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).cost ≤ 600 + K * 20 := by
  rw [comp_cost_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5CorruptB_cost_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).cost ≤ 600 + K * 60 := by
  rw [comp_cost_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5GenSpkB_cost_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).cost ≤ 12000 + K * 40 := by
  rw [comp_cost_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5GenOpkB_cost_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).cost ≤ 600 + K * 40 := by
  rw [comp_cost_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5RegisterB_cost_le (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).cost ≤ 600 := by
  rw [comp_cost_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5InitPrin1KeyB_r64_eq (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero ((astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5CorruptB_r64_eq (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero ((astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5GenSpkB_r64_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) ≤ 3 := by
  rw [comp_queries_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5GenOpkB_r64_eq (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero ((astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5RegisterB_r64_eq (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero ((astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5InitPrin1KeyB_prim_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).queries primW primWS ≤ 1 := by
  rw [comp_queries_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5CorruptB_prim_eq (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).queries primW primWS = 0 := by
  rw [comp_queries_eq_astW]; exact Nat.eq_zero_of_le_zero ((astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5GenSpkB_prim_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).queries primW primWS ≤ 4 := by
  rw [comp_queries_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5GenOpkB_prim_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).queries primW primWS ≤ 1 := by
  rw [comp_queries_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

theorem m5RegisterB_prim_le (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).queries primW primWS ≤ 2 := by
  rw [comp_queries_eq_astW]; exact (astW_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)

/-! ### Section 3: Shared M5 Expressions, Send Prepare & Finish Bounds -/

theorem bKeyEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ bKeyTy) :
    (bKeyEq a b).cost ≤ a.cost + b.cost + 200 := by
  rw [expr_cost_eq_astW pqPrimIface, expr_cost_eq_astW pqPrimIface a, expr_cost_eq_astW pqPrimIface b]
  auto_ast

theorem mkKeyEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ mkKeyTy) :
    (mkKeyEq a b).cost ≤ 2 * a.cost + 2 * b.cost + 300 := by
  rw [expr_cost_eq_astW pqPrimIface, expr_cost_eq_astW pqPrimIface a, expr_cost_eq_astW pqPrimIface b]
  auto_ast

theorem isTargetB2RootKeyE_cost {Γ : List PT} (tk? : Expr pqxdhOps Γ (.opt bKeyTy))
    (rk : Expr pqxdhOps Γ (B 32)) :
    (isTargetB2RootKeyE tk? rk).cost ≤ tk?.cost + rk.cost + 90 := by
  rw [expr_cost_eq_astW pqPrimIface, expr_cost_eq_astW pqPrimIface tk?, expr_cost_eq_astW pqPrimIface rk]
  auto_ast

theorem m5PersistPreparedSendE_cost {Γ : List PT}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy) :
    (m5PersistPreparedSendE mst p).cost ≤ mst.cost + p.cost + 400 := by
  rw [expr_cost_eq_astW pqPrimIface, expr_cost_eq_astW pqPrimIface mst, expr_cost_eq_astW pqPrimIface p]
  auto_ast

theorem finishAuthM5SendNoPE_cost {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) :
    (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).cost ≤
      p.cost + mst.cost + mkSeed.cost + ck1_1.cost + spqrSalt?.cost + pqMsg.cost +
      mk.cost + ad.cost + aeadCt.cost + msgPlain.cost + 9500 := by
  rw [expr_cost_eq_astW pqPrimIface, expr_cost_eq_astW pqPrimIface p, expr_cost_eq_astW pqPrimIface mst,
    expr_cost_eq_astW pqPrimIface mkSeed, expr_cost_eq_astW pqPrimIface ck1_1,
    expr_cost_eq_astW pqPrimIface spqrSalt?, expr_cost_eq_astW pqPrimIface pqMsg,
    expr_cost_eq_astW pqPrimIface mk, expr_cost_eq_astW pqPrimIface ad,
    expr_cost_eq_astW pqPrimIface aeadCt, expr_cost_eq_astW pqPrimIface msgPlain]
  auto_ast

theorem prepareAuthM5SendKC_cost_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).cost ≤
      idealFreshAead.cost + 35000 + K_on * 3600 + min K_on S.N_dh * 1900 + K_ro * 550 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface idealFreshAead]
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  refine (astW_let2_guard_le _ _ _ _ _ _ _).trans ?_
  cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem prepareAuthM5SendKC_r64_eq (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  refine Nat.eq_zero_of_le_zero ((astW_let2_guard_le _ _ _ _ _ _ _).trans ?_)
  cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem prepareAuthM5SendKC_prim_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).queries primW primWS ≤
      min K_on S.N_dh * 20 + 13 := by
  rw [comp_queries_eq_astW]
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  refine (astW_let2_guard_le _ _ _ _ _ _ _).trans ?_
  cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem finishNonIdealSendKC_cost_le {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).cost ≤ 68000 := by
  rw [comp_cost_eq_astW]; auto_ast

theorem finishNonIdealSendKC_r64_eq {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem finishNonIdealSendKC_prim_le {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).queries primW primWS ≤ 5 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem finishUnifSendKC_cost_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).cost ≤ 95000 := by
  rw [comp_cost_eq_astW]; auto_ast

theorem finishUnifSendKC_r64_eq {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem finishUnifSendKC_prim_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).queries primW primWS ≤ 5 := by
  rw [comp_queries_eq_astW]; auto_ast

/-! ### Section 4: Shared M5 Recv Prepare, Finish, Cache, Schedule, and Finalize Bounds -/

theorem prepareAuthM5RecvKC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).cost ≤
      34000 + K_on * 260 + min K_on S.N_dh * 8100 := by
  rw [comp_cost_eq_astW]
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  refine (astW_let2_guard_le _ _ _ _ _ _ _).trans ?_
  cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem prepareAuthM5RecvKC_r64_eq (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  refine Nat.eq_zero_of_le_zero ((astW_let2_guard_le _ _ _ _ _ _ _).trans ?_)
  cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem prepareAuthM5RecvKC_prim_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).queries primW primWS ≤
      min K_on S.N_dh * 14 + 11 := by
  rw [comp_queries_eq_astW]
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  refine (astW_let2_guard_le _ _ _ _ _ _ _).trans ?_
  cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem finishAuthM5RecvKC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).cost ≤
      schedRes.cost + 800 + K_on * 50 + min K_on S.N_dh * 20100 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface schedRes]
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  unfold finishAuthM5RecvKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem finishAuthM5RecvKC_r64_eq (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; unfold finishAuthM5RecvKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem finishAuthM5RecvKC_prim_le (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).queries primW primWS ≤
      min K_on S.N_dh * 12 := by
  rw [comp_queries_eq_astW]
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  unfold finishAuthM5RecvKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem evalIdealRootCacheKC_cost_le (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K_on irc sid dh).cost ≤ irc.cost + sid.cost + dh.cost + 160 + K_on * 150 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface irc, expr_cost_eq_astW pqPrimIface sid,
    expr_cost_eq_astW pqPrimIface dh]
  auto_ast

theorem evalIdealRootCacheKC_r64_eq (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K_on irc sid dh).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem evalIdealRootCacheKC_prim_eq (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K_on irc sid dh).queries primW primWS = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem evalMkSaltCacheKC_cost_le (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32)) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).cost ≤
      mkc.cost + sid.cost + effSalt.cost + 180 + K_on * 150 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface mkc, expr_cost_eq_astW pqPrimIface sid,
    expr_cost_eq_astW pqPrimIface effSalt]
  auto_ast

theorem evalMkSaltCacheKC_r64_eq (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32)) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem evalMkSaltCacheKC_prim_eq (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32)) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).queries primW primWS = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem evalCorruptedTailKC_cost_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).cost ≤
      drKey.cost + rk1.cost + ck1_0.cost + ad.cost + pqMsg.cost + aeadCt.cost + 50000 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface drKey, expr_cost_eq_astW pqPrimIface rk1,
    expr_cost_eq_astW pqPrimIface ck1_0, expr_cost_eq_astW pqPrimIface ad,
    expr_cost_eq_astW pqPrimIface pqMsg, expr_cost_eq_astW pqPrimIface aeadCt]
  auto_ast

theorem evalCorruptedTailKC_r64_eq {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem evalCorruptedTailKC_prim_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).queries primW primWS ≤ 5 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem finishRecvG3_7TailKC_cost_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).cost ≤
      drKey.cost + rk1.cost + mkSeed.cost + ck1_1.cost + ad.cost + pqMsg.cost + aeadCt.cost +
      roC.cost + rootC.cost + irc.cost + mkc.cost + 50000 := by
  rw [comp_cost_eq_astW, expr_cost_eq_astW pqPrimIface drKey, expr_cost_eq_astW pqPrimIface rk1,
    expr_cost_eq_astW pqPrimIface mkSeed, expr_cost_eq_astW pqPrimIface ck1_1,
    expr_cost_eq_astW pqPrimIface ad, expr_cost_eq_astW pqPrimIface pqMsg,
    expr_cost_eq_astW pqPrimIface aeadCt, expr_cost_eq_astW pqPrimIface roC,
    expr_cost_eq_astW pqPrimIface rootC, expr_cost_eq_astW pqPrimIface irc,
    expr_cost_eq_astW pqPrimIface mkc]
  auto_ast

theorem finishRecvG3_7TailKC_r64_eq {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem finishRecvG3_7TailKC_prim_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).queries
      primW primWS ≤ 3 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem evalRecvScheduleG3_7KC_cost_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).cost ≤
      52000 + K_on * 160 + K_ro * 550 := by
  rw [comp_cost_eq_astW]; auto_ast

theorem evalRecvScheduleG3_7KC_r64_eq (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem evalRecvScheduleG3_7KC_prim_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).queries primW primWS ≤ 5 := by
  rw [comp_queries_eq_astW]; auto_ast

theorem finalizeAuthM5HybKC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) {Γ : List PT} :
    (finalizeAuthM5HybKC checkAuth S K_on (Γ := Γ)).cost ≤
      120 + min K_on S.N_dh * 420 + min K_on S.N_dh ^ 2 * 1088 + K_on * 100 + K_on ^ 2 * 9511 := by
  have hBody : (finalizeAuthM5BodyKC checkAuth S K_on (Γ := Γ)).cost ≤
      70 + min K_on S.N_dh * 48 + (4 * min K_on S.N_dh) ^ 2 * 68 + K_on * 100 + K_on ^ 2 * 9511 := by
    simp only [finalizeAuthM5BodyKC, bool_ite_eq_cond]
    cases checkAuth <;>
      (dsimp only [cond];
       simp only [hasDuplicateBytesDsl_cost, hasBadSigAuthDsl_cost,
        hasKemPkCollisionAuthDsl_cost, hasBadKemShCrRecordsDsl_cost, notAllChallengedCleanDsl_cost,
        asHasWonAuth, cost_boolOr, cost_boolBeq, cost_samplePrim, PSamp.cost,
        _root_.SignalPqxdh.LegacyCosted.Ty.wd, Comp.cost, Expr.cost, PNat.val_ofNat]; omega)
  simp only [finalizeAuthM5HybKC, allHonestEcPksAuthDslK, ahsBase, asPrincipals,
    asSpkBundles, asOpkEntries, asSessions, peIkAPk, sbSpkPk, oeOpkPk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseEkASk,
    cost_queryPrim, _root_.SignalPqxdh.LegacyCosted.Ty.wd, Comp.cost, Expr.cost, PNat.val_ofNat]
  have hSq : (4 * min K_on S.N_dh) ^ 2 * 68 = min K_on S.N_dh ^ 2 * 1088 := by ring
  omega

theorem finalizeAuthM5ClosedKC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).cost ≤
      150 + min K_on S.N_dh * 420 + min K_on S.N_dh ^ 2 * 1088 + K_on * 100 + K_on ^ 2 * 9511 := by
  have h := finalizeAuthM5HybKC_cost_le checkAuth S K_on (Γ := [.prod authM5StateTy (.prod .bool .bool)])
  simp only [finalizeAuthM5ClosedKC, m5Hyb, Comp.cost, Expr.cost]
  omega

theorem finalizeAuthM5ClosedKC_r64_eq (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]; unfold finalizeAuthM5ClosedKC finalizeAuthM5HybKC finalizeAuthM5BodyKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem finalizeAuthM5ClosedKC_prim_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).queries primW primWS ≤ min K_on S.N_dh * 5 := by
  rw [comp_queries_eq_astW]
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  unfold finalizeAuthM5ClosedKC finalizeAuthM5HybKC finalizeAuthM5BodyKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

/-! ### Section 5: Syntax-Tree Size and Literal-Size Bounds for `pqxdhOps` Blocks -/

theorem m5InitPrin1KeyB_size_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).size ≤ 300 + bits K ∧
    compLitSize (m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)) ≤ 10 := by
  constructor
  · rw [comp_size_eq_astM]; exact (astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)
  · exact (comp_lit_le_astM _).trans ((astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5CorruptB_size_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5CorruptB checkAuth K mst u (Δ := Δ)).size ≤ 350 + 2 * bits K ∧
    compLitSize (m5CorruptB checkAuth K mst u (Δ := Δ)) ≤ 10 := by
  constructor
  · rw [comp_size_eq_astM]; exact (astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)
  · exact (comp_lit_le_astM _).trans ((astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5GenSpkB_size_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenSpkB checkAuth K mst x (Δ := Δ)).size ≤ 450 + 2 * bits K ∧
    compLitSize (m5GenSpkB checkAuth K mst x (Δ := Δ)) ≤ 20 := by
  constructor
  · rw [comp_size_eq_astM]; exact (astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)
  · exact (comp_lit_le_astM _).trans ((astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5GenOpkB_size_le (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5GenOpkB checkAuth K mst x (Δ := Δ)).size ≤ 350 + bits K ∧
    compLitSize (m5GenOpkB checkAuth K mst x (Δ := Δ)) ≤ 10 := by
  constructor
  · rw [comp_size_eq_astM]; exact (astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)
  · exact (comp_lit_le_astM _).trans ((astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem m5RegisterB_size_le (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (m5RegisterB checkAuth mst sk (Δ := Δ)).size ≤ 300 ∧
    compLitSize (m5RegisterB checkAuth mst sk (Δ := Δ)) ≤ 10 := by
  constructor
  · rw [comp_size_eq_astM]; exact (astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast)
  · exact (comp_lit_le_astM _).trans ((astM_let1_guard_le _ _ _ _ _ _).trans (by auto_ast))

theorem bKeyEq_size_le {Γ : List PT} (a b : Expr pqxdhOps Γ bKeyTy) :
    (bKeyEq a b).size ≤ a.size + b.size + 160 ∧
    exprLitSize (bKeyEq a b) = exprLitSize a + exprLitSize b := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface, expr_size_eq_astM pqPrimIface a, expr_size_eq_astM pqPrimIface b]
    auto_ast
  · simp [bKeyEq, eLet, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
      eCaseSum, sidEq, nat2Eq, nat3Eq, natEq, bytesBeq, exprLitSize, pqOpLitSize, v]

theorem mkKeyEq_size_le {Γ : List PT} (a b : Expr pqxdhOps Γ mkKeyTy) :
    (mkKeyEq a b).size ≤ 2 * a.size + 2 * b.size + 200 ∧
    exprLitSize (mkKeyEq a b) = 2 * exprLitSize a + 2 * exprLitSize b := by
  have h := bKeyEq_size_le (.fst a) (.fst b)
  simp [mkKeyEq, bytesBeq, Expr.size, exprLitSize, pqOpLitSize] at h ⊢; omega

theorem isTargetB2RootKeyE_size_le {Γ : List PT} (tk? : Expr pqxdhOps Γ (.opt bKeyTy))
    (rk : Expr pqxdhOps Γ (B 32)) :
    (isTargetB2RootKeyE tk? rk).size ≤ tk?.size + rk.size + 30 ∧
    exprLitSize (isTargetB2RootKeyE tk? rk) = exprLitSize tk? + exprLitSize rk := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface, expr_size_eq_astM pqPrimIface tk?, expr_size_eq_astM pqPrimIface rk]
    auto_ast
  · simp [isTargetB2RootKeyE, eLet, eCaseOpt, eCaseSum, bytesBeq, exprLitSize, pqOpLitSize, v]

theorem m5PersistPreparedSendE_size_le {Γ : List PT}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy) :
    (m5PersistPreparedSendE mst p).size ≤ mst.size + p.size + 320 ∧
    exprLitSize (m5PersistPreparedSendE mst p) = exprLitSize mst + exprLitSize p := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface, expr_size_eq_astM pqPrimIface mst, expr_size_eq_astM pqPrimIface p]
    auto_ast
  · simp [m5PersistPreparedSendE, m5SetBase, m5Base, m5Hyb, m5Upd, m5Irc, m5Mkc,
      ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
      stUpd, stMk, pmsRoCache, pmsRootRoCache, pmsCaches,
      asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
      asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
      asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
      asAdvKeys, eLet, exprLitSize, v]

set_option linter.unusedSimpArgs false in
theorem finishAuthM5SendNoPE_size_le {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) :
    (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).size ≤
      p.size + mst.size + mkSeed.size + ck1_1.size + spqrSalt?.size + pqMsg.size +
      mk.size + ad.size + aeadCt.size + msgPlain.size + 950 ∧
    exprLitSize (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst) =
      exprLitSize p + exprLitSize mst + exprLitSize mkSeed + exprLitSize ck1_1 +
      exprLitSize spqrSalt? + exprLitSize pqMsg + exprLitSize mk + exprLitSize ad +
      exprLitSize aeadCt + exprLitSize msgPlain := by
  constructor
  · rw [expr_size_eq_astM pqPrimIface, expr_size_eq_astM pqPrimIface p, expr_size_eq_astM pqPrimIface mst,
      expr_size_eq_astM pqPrimIface mkSeed, expr_size_eq_astM pqPrimIface ck1_1,
      expr_size_eq_astM pqPrimIface spqrSalt?, expr_size_eq_astM pqPrimIface pqMsg,
      expr_size_eq_astM pqPrimIface mk, expr_size_eq_astM pqPrimIface ad,
      expr_size_eq_astM pqPrimIface aeadCt, expr_size_eq_astM pqPrimIface msgPlain]
    auto_ast
  · simp only [finishAuthM5SendNoPE, m5Hyb, m5Upd, m5Irc, m5Mkc,
      ahsBase, ahsUpd, ahsMk, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
      stUpd, stMk, pmsSid, pmsUEntry, pmsPeer?, pmsFlags, pmsIsFresh, pmsIsIdeal,
      pmsSpkHon, pmsOpkHon, pmsPqspkHon, pmsBundle, pmsM01, pmsKeys7,
      pmsEkASk, pmsEkAPk, pmsSs, pmsKemCt, pmsEphASk, pmsEphAPk, pmsDrKey, pmsRk1,
      pmsCk1_0, pmsRoCache, pmsRootRoCache, pmsCaches,
      peIkAPk, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB,
      hdMk, pmMk, seMk, soMk, snoMk, ikrMk, iasMk, aSendFresh, aSendUnfresh,
      isSomeE, optFst, optSnd, bytesBeq,
      asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
      asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
      asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
      asAdvKeys, eLet, eCaseOpt, exprLitSize, pqOpLitSize, v, Nat.add_zero, Nat.zero_add]
    omega

theorem prepareAuthM5SendKC_size_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).size ≤
      idealFreshAead.size + 1350 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x) ≤
      exprLitSize idealFreshAead + 100 := by
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface idealFreshAead]
    refine (astM_let2_guard_le _ _ _ _ _ _ _).trans ?_
    cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
  · rw [expr_lit_eq_astM pqPrimIface idealFreshAead]
    refine (comp_lit_le_astM _).trans ((astM_let2_guard_le _ _ _ _ _ _ _).trans ?_)
    cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem finishNonIdealSendKC_size_le {Γ₁ Γ₂ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishNonIdealSendKC p mst (Δ := Δ)).size ≤ 1600 ∧
    compLitSize (finishNonIdealSendKC p mst (Δ := Δ)) ≤ 50 := by
  constructor
  · rw [comp_size_eq_astM]; auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

theorem finishUnifSendKC_size_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (nonB2 : Var Γ₃ (.list (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishUnifSendKC p mst nonB2 (Δ := Δ)).size ≤ 2700 ∧
    compLitSize (finishUnifSendKC p mst nonB2 (Δ := Δ)) ≤ 60 := by
  constructor
  · rw [comp_size_eq_astM]; auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

theorem prepareAuthM5RecvKC_size_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).size ≤
      1400 + 8 * bits K_on + 4 * bits (min K_on S.N_dh) ∧
    compLitSize (prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)) ≤ 100 := by
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  constructor
  · rw [comp_size_eq_astM]
    refine (astM_let2_guard_le _ _ _ _ _ _ _).trans ?_
    cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
  · refine (comp_lit_le_astM _).trans ((astM_let2_guard_le _ _ _ _ _ _ _).trans ?_)
    cases opk <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

theorem finishAuthM5RecvKC_size_le (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] :
    (finishAuthM5RecvKC checkAuth S K_on tag schedRes).size ≤
      schedRes.size + 2300 + 2 * bits K_on + 6 * bits (min K_on S.N_dh) ∧
    compLitSize (finishAuthM5RecvKC checkAuth S K_on tag schedRes) ≤ exprLitSize schedRes + 20 := by
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface schedRes]
    unfold finishAuthM5RecvKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
  · rw [expr_lit_eq_astM pqPrimIface schedRes]; refine (comp_lit_le_astM _).trans ?_
    unfold finishAuthM5RecvKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

set_option linter.unusedSimpArgs false in
theorem evalIdealRootCacheKC_size_le (K_on : ℕ) {Γ : List PT}
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (dh : Expr pqxdhOps Γ (B 32)) :
    (evalIdealRootCacheKC K_on irc sid dh).size ≤ irc.size + sid.size + dh.size + 180 + bits K_on ∧
    compLitSize (evalIdealRootCacheKC K_on irc sid dh) = exprLitSize irc + exprLitSize sid + exprLitSize dh := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface irc, expr_size_eq_astM pqPrimIface sid,
      expr_size_eq_astM pqPrimIface dh]
    auto_ast
  · simp only [evalIdealRootCacheKC, letV, bindV, caseOptV, eFind, sidEq, eLet2, eLet, eCaseSum,
      nat3Eq, nat2Eq, natEq, bytesBeq, samplePrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      compLitSize, exprLitSize, pqOpLitSize, v, Nat.add_zero, Nat.zero_add]
    omega

set_option linter.unusedSimpArgs false in
theorem evalMkSaltCacheKC_size_le (K_on : ℕ) {Γ : List PT}
    (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) (sid : Expr pqxdhOps Γ sessionIdTy)
    (effSalt : Expr pqxdhOps Γ (B 32)) :
    (evalMkSaltCacheKC K_on mkc sid effSalt).size ≤ mkc.size + sid.size + effSalt.size + 180 + bits K_on ∧
    compLitSize (evalMkSaltCacheKC K_on mkc sid effSalt) = exprLitSize mkc + exprLitSize sid + exprLitSize effSalt := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface mkc, expr_size_eq_astM pqPrimIface sid,
      expr_size_eq_astM pqPrimIface effSalt]
    auto_ast
  · simp only [evalMkSaltCacheKC, letV, bindV, caseOptV, eFind, sidEq, eLet2, eLet, eCaseSum,
      nat3Eq, nat2Eq, natEq, bytesBeq, samplePrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      compLitSize, exprLitSize, pqOpLitSize, v, Nat.add_zero, Nat.zero_add]
    omega

set_option linter.unusedSimpArgs false in
theorem evalCorruptedTailKC_size_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 ck1_0 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt).size ≤
      drKey.size + rk1.size + ck1_0.size + ad.size + pqMsg.size + aeadCt.size + 100 ∧
    compLitSize (evalCorruptedTailKC drKey rk1 ck1_0 ad pqMsg aeadCt) =
      exprLitSize drKey + exprLitSize rk1 + exprLitSize ck1_0 +
      exprLitSize ad + exprLitSize pqMsg + exprLitSize aeadCt := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface drKey, expr_size_eq_astM pqPrimIface rk1,
      expr_size_eq_astM pqPrimIface ck1_0, expr_size_eq_astM pqPrimIface ad,
      expr_size_eq_astM pqPrimIface pqMsg, expr_size_eq_astM pqPrimIface aeadCt]
    auto_ast
  · simp only [evalCorruptedTailKC, letV, bindV, caseOptV, queryPrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      compLitSize, exprLitSize, v, Nat.add_zero, Nat.zero_add]
    omega

set_option linter.unusedSimpArgs false in
theorem finishRecvG3_7TailKC_size_le {Γ : List PT}
    (drKey : Expr pqxdhOps Γ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (ad : Expr pqxdhOps Γ (B 8318)) (pqMsg aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (roC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.roCacheLegTy)
    (rootC : Expr pqxdhOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.rootRoCacheLegTy)
    (irc : Expr pqxdhOps Γ idealRootCacheTy) (mkc : Expr pqxdhOps Γ m5MkSaltCacheTy) :
    (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc).size ≤
      drKey.size + rk1.size + mkSeed.size + ck1_1.size + ad.size + pqMsg.size + aeadCt.size +
      roC.size + rootC.size + irc.size + mkc.size + 200 ∧
    compLitSize (finishRecvG3_7TailKC drKey rk1 mkSeed ck1_1 ad pqMsg aeadCt roC rootC irc mkc) =
      exprLitSize drKey + exprLitSize rk1 + exprLitSize mkSeed + exprLitSize ck1_1 +
      exprLitSize ad + exprLitSize pqMsg + exprLitSize aeadCt +
      exprLitSize roC + exprLitSize rootC + exprLitSize irc + exprLitSize mkc := by
  constructor
  · rw [comp_size_eq_astM, expr_size_eq_astM pqPrimIface drKey, expr_size_eq_astM pqPrimIface rk1,
      expr_size_eq_astM pqPrimIface mkSeed, expr_size_eq_astM pqPrimIface ck1_1,
      expr_size_eq_astM pqPrimIface ad, expr_size_eq_astM pqPrimIface pqMsg,
      expr_size_eq_astM pqPrimIface aeadCt, expr_size_eq_astM pqPrimIface roC,
      expr_size_eq_astM pqPrimIface rootC, expr_size_eq_astM pqPrimIface irc,
      expr_size_eq_astM pqPrimIface mkc]
    auto_ast
  · simp only [finishRecvG3_7TailKC, letV, bindV, caseOptV, queryPrim,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      compLitSize, exprLitSize, v, Nat.add_zero, Nat.zero_add]
    omega

theorem evalRecvScheduleG3_7KC_size_le (K_on K_ro : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)).size ≤ 1200 + bits K_on + 2 * bits K_ro ∧
    compLitSize (evalRecvScheduleG3_7KC K_on K_ro mst p (Δ := Δ)) ≤ 10 := by
  constructor
  · rw [comp_size_eq_astM]; auto_ast
  · exact (comp_lit_le_astM _).trans (by auto_ast)

theorem finalizeAuthM5ClosedKC_size_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) :
    (finalizeAuthM5ClosedKC checkAuth S K_on).size ≤ 650 + 8 * bits K_on + 10 * bits (min K_on S.N_dh) ∧
    compLitSize (finalizeAuthM5ClosedKC checkAuth S K_on) ≤ 10 := by
  have _hm : K_on.min S.N_dh = min K_on S.N_dh := rfl
  have _hB4 : bits (4 * min K_on S.N_dh) ≤ bits (min K_on S.N_dh) + 3 := by
    have h1 := _root_.ReductionDsl.bits_mul 4 (min K_on S.N_dh)
    have h4 : bits 4 = 3 := by decide
    omega
  have _hB4' : bits (4 * K_on.min S.N_dh) ≤ bits (min K_on S.N_dh) + 3 := _hB4
  constructor
  · rw [comp_size_eq_astM]; unfold finalizeAuthM5ClosedKC finalizeAuthM5HybKC finalizeAuthM5BodyKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)
  · refine (comp_lit_le_astM _).trans ?_; unfold finalizeAuthM5ClosedKC finalizeAuthM5HybKC finalizeAuthM5BodyKC; cases checkAuth <;> (simp only [Bool.false_eq_true, ↓reduceIte]; auto_ast)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
