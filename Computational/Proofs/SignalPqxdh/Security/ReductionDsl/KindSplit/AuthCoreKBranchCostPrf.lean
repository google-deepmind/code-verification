/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Two-Fuel `AuthPrf` and `AuthAead` Branch Bounds

Step-cost, `.random64`-coin, primitive-query, AST-size, and byte-literal-size bounds over
`pqxdhOps` for the two-fuel `(K_on, K_ro)` handshake arms `authCkSendKB`, `authCkRecvKB`,
`authMkSendPreKB`, `authMkRecvPreKB`, `cpaSendSlotKB`, and `cpaRecvKC`, proved via
`PqAstSpecs`, `AuthCoreKBranchCost.HsBranchBounds`, and `auto_ast`. Exports compositional
`Prf5Ast` bundles for the shared receive-finish and CPA-finish helpers reused by
`AuthCoreKBranchCostPrfH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrf

open _root_.ReductionDsl (Ty Var Expr Comp bits bits_mono)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (sampR64W compLitSize exprLitSize)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqPrimIface B PSamp primIfacePrimQueryWeight samplerZeroQueryWeight
  pqBytesOps pqU32Ops)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  authHybridStateFixedTy prfMkCoreTy authSlotStateTy sessionIdTy preKeyMsgTy
  preparedAuthRecvTy drKeyTy msgKeysTy authMkSaltCacheTy recvFinishTagTy recvFinishResTy
  Ext sendQTy recvQTy PT v bindV letV caseOptV caseSumV findMV consumeFirstMV
  eLet eLet2 eCaseOpt eCaseSum eMap
  bits_0 bits_1 authMaxWireLen_val
  cost_samplePrim cost_queryPrim cost_letC
  firstMsgADE_cost recvFinishTagRunC recvFinishTagRunC_cost recvFinishTagRunC_queries
  finishAuthRecvCkC finishAuthRecvMkC finishRecvUnmatchedMkPreC
  findHonestC matchSentOPKC matchSentNoOPKC
  mkcSecb mkcIdx mkcSentChal mkcFhst mkcMk
  parKEntry parHstDec parFinishTag
  peIkAPk peCorrupted sbSpkPk sbPqspkPk oeOpkSk oeOpkPk oeMk oeUpd
  hdrIkAPk hdrEkAPk hdrKemCt pkmHdr pkmEphAPk pkmPqRatchetMsg pkmAeadCt
  soA0 soB0 soSb soOb soA1 soPk1 soCt soM soMatched soMarkMatched
  snoA0 snoB0 snoSb snoA1 snoPk1 snoCt snoM snoMatched snoMarkMatched
  roBCorr roA0 roB0 roSb roOb roA1 roPk1 roCt roM
  rnoBCorr rnoA0 rnoB0 rnoSb rnoA1 rnoPk1 rnoCt rnoM
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asSessions
  asUsedSendSessions asUsedRecvOPK asUsedRecvNoOPK
  asSentOPKEvents asSentNoOPKEvents asRecvdOPKEvents asRecvdNoOPKEvents
  asAdvKeys asRoCache asRootRoCache
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd
  ahsfHybrid ahsfRecvCount ahsfMkSaltCache ahsfSlots ahsfMk ahsfMkSlots ahsfUpdSlots
  assNext assSendOpk assSendNoOpk assRecv assMk emptyAuthSlotStE
  lookupSendSlotE lookupSendSlotOrZeroE allocSendSlotE allocRecvSlotE
  natEq natLt nat2Eq nat3Eq boolOr bytesBeq bytesBeqWM queryPrim
  stMk stUpd roMk rnoMk aNone aRecvHonest aRecvUnfresh)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (
  cpaPayloadTy finishCpaC finishCpaC_cost finishCpaC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  authCkSendKB authCkRecvKB authMkSendPreKB authMkRecvPreKB cpaSendSlotKB cpaRecvKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCost (
  HsBranchBounds hsBranchBounds_of_ast)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslCostSpec dslSizeSpec litSpec
  expr_cost_eq_astW expr_size_eq_astM expr_lit_eq_astM
  comp_cost_eq_astW comp_queries_eq_astW comp_size_eq_astM comp_lit_le_astM)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (
  astExprW astExprM astCompW astCompM sqWeightSpec)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

section PrfBranchBounds

/-! ### Shared helpers (prefixed exports reused by `AuthCoreKCost` and `AuthCoreKBranchCostPrfH`) -/

theorem brPrf_lookupSendSlotE_cost {Γ : List PT}
    (ss : Expr pqxdhOps Γ authSlotStateTy) (sid : Expr pqxdhOps Γ sessionIdTy) :
    (lookupSendSlotE ss sid).cost = ss.cost + sid.cost + 148 := by
  simp only [lookupSendSlotE, eLet2, eLet, eCaseSum, assSendOpk, assSendNoOpk, v, Expr.cost]
  omega

theorem brPrf_lookupSendSlotOrZeroE_cost {Γ : List PT}
    (ss : Expr pqxdhOps Γ authSlotStateTy) (sid : Expr pqxdhOps Γ sessionIdTy) :
    (lookupSendSlotOrZeroE ss sid).cost = ss.cost + sid.cost + 150 := by
  simp only [lookupSendSlotOrZeroE, brPrf_lookupSendSlotE_cost, eCaseOpt, v, Expr.cost, bits_0]
  omega

theorem brPrf_allocSendSlotE_cost {Γ : List PT}
    (ss : Expr pqxdhOps Γ authSlotStateTy) (sid : Expr pqxdhOps Γ sessionIdTy) :
    (allocSendSlotE ss sid).cost = ss.cost + sid.cost + 436 := by
  simp only [allocSendSlotE, eLet2, eLet, eCaseSum, eCaseOpt, assMk, assNext, assSendOpk,
    assSendNoOpk, assRecv, v, Expr.cost, bits_0, bits_1]
  omega

theorem brPrf_allocRecvSlotE_cost {Γ : List PT}
    (ss : Expr pqxdhOps Γ authSlotStateTy) (rc : Expr pqxdhOps Γ .nat) :
    (allocRecvSlotE ss rc).cost = ss.cost + rc.cost + 231 := by
  simp only [allocRecvSlotE, eLet2, eLet, eCaseOpt, assMk, assNext, assSendOpk,
    assSendNoOpk, assRecv, v, Expr.cost, bits_1]
  omega

theorem brPrf_finishAuthRecvCkC_cost_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p).cost =
      drKey.cost + rk1.cost + spqrSalt?.cost + rc'.cost + p.cost + 51320 + K * 39 + min K S.N_dh * 20010 := by
  simp only [finishAuthRecvCkC, bindV, letV, eCaseOpt, firstMsgADE_cost, recvFinishTagRunC_cost,
    ahsBase, parHstDec, parFinishTag, parKEntry, hdrIkAPk, pkmHdr, peIkAPk, pkmEphAPk, pkmPqRatchetMsg,
    pkmAeadCt, asRoCache, asRootRoCache, ahsfMk, ahsfMkSlots, emptyAuthSlotStE, assMk, cost_letC,
    cost_queryPrim, v, Comp.cost, Expr.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd, PNat.val_ofNat,
    bits_0, authMaxWireLen_val]
  omega

theorem brPrf_finishAuthRecvMkC_cost_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32)) (rc' : Expr pqxdhOps Δ .nat)
    (cache' : Expr pqxdhOps Δ authMkSaltCacheTy) (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks).cost =
      drKey.cost + rk1.cost + ck1_1.cost + rc'.cost + cache'.cost + mks.cost + 51172 + K * 39 +
        min K S.N_dh * 20010 := by
  simp only [finishAuthRecvMkC, bindV, letV, eCaseOpt, firstMsgADE_cost, recvFinishTagRunC_cost,
    ahsBase, parHstDec, parFinishTag, parKEntry, hdrIkAPk, pkmHdr, peIkAPk, pkmEphAPk, pkmPqRatchetMsg,
    pkmAeadCt, asRoCache, asRootRoCache, ahsfMk, ahsfMkSlots, emptyAuthSlotStE, assMk, cost_letC,
    cost_queryPrim, v, Comp.cost, Expr.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd, PNat.val_ofNat,
    bits_0, authMaxWireLen_val]
  omega

theorem brPrf_finishRecvUnmatchedMkPreC_cost_tight (S : Setup) (K : Nat)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy)
    (prep : Var Γ₃ preparedAuthRecvTy) (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rSlot rc' : Expr pqxdhOps Δ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc').cost =
      drKey.cost + rk1.cost + spqrSalt?.cost + rSlot.cost + rc'.cost + 51501 + K * 39 +
        min K S.N_dh * 20010 := by
  simp only [finishRecvUnmatchedMkPreC, bindV, letV, natEq, natLt, brPrf_finishAuthRecvMkC_cost_tight,
    mkcSecb, mkcIdx, mkcSentChal, mkcFhst, ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots,
    ahsfUpdSlots, ahsfMkSlots, mkcMk, cost_letC, cost_samplePrim, cost_queryPrim, PSamp.cost,
    _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Comp.cost, Expr.cost, PNat.val_ofNat]
  omega

theorem brPrf_recvFinishTagRunC_size (S : Setup) (K : Nat) {Γ₁ Δ : List PT}
    (tag : Var Γ₁ recvFinishTagTy) (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    (recvFinishTagRunC S K tag res?).size = res?.size + bits K + 4 * bits (min K S.N_dh) + 1864 := by
  simp only [recvFinishTagRunC, findHonestC, matchSentOPKC, matchSentNoOPKC, letV, bindV, caseOptV,
    caseSumV, findMV, consumeFirstMV, eMap, nat3Eq, nat2Eq, natEq, boolOr, queryPrim, bytesBeq,
    bytesBeqWM, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, ahsMk, ahsUpd,
    stMk, stUpd, oeMk, oeUpd, soMarkMatched, snoMarkMatched,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asSentOPKEvents, asSentNoOPKEvents,
    asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
    peCorrupted, peIkAPk, sbSpkPk, sbPqspkPk, oeOpkSk, oeOpkPk,
    hdrIkAPk, hdrEkAPk, hdrKemCt, pkmHdr, roMk, rnoMk, aNone, aRecvHonest, aRecvUnfresh,
    soA0, soB0, soSb, soOb, soA1, soPk1, soCt, soM, soMatched,
    snoA0, snoB0, snoSb, snoA1, snoPk1, snoCt, snoM, snoMatched,
    roBCorr, roA0, roB0, roSb, roOb, roA1, roPk1, roCt, roM,
    rnoBCorr, rnoA0, rnoB0, rnoSb, rnoA1, rnoPk1, rnoCt, rnoM, v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size, Expr.size,
    pqxdhOps, _root_.ReductionDsl.Ops.sum, pqBytesOps, pqU32Ops, Sum.elim]
  omega

theorem brPrf_recvFinishTagRunC_r64 (S : Setup) (K : Nat) {Γ₁ Δ : List PT}
    (tag : Var Γ₁ recvFinishTagTy) (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    (recvFinishTagRunC S K tag res?).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brPrf_recvFinishTagRunC_litSize (S : Setup) (K : Nat) {Γ₁ Δ : List PT}
    (tag : Var Γ₁ recvFinishTagTy) (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    compLitSize (recvFinishTagRunC S K tag res?) = exprLitSize res? := by
  have hLe : compLitSize (recvFinishTagRunC S K tag res?) ≤ exprLitSize res? := by
    rw [expr_lit_eq_astM pqPrimIface]
    exact (comp_lit_le_astM _).trans (by auto_ast)
  have hGe : exprLitSize res? ≤ compLitSize (recvFinishTagRunC S K tag res?) :=
    Nat.le_add_right _ _
  omega

/-! ### Compositional 5-metric `AstMetric` caches (shared with `AuthCoreKBranchCostPrfH`) -/

/-- Bundled 5-metric `AstMetric` upper bounds for a legacy `pqxdhOps`/`pqPrimIface` computation,
    exported for compositional `auto_ast` reuse in `AuthCoreKBranchCostPrfH`. -/
structure Prf5Ast {Γ : List PT} {r : PT} (c : Comp pqxdhOps pqPrimIface Γ r)
    (C R Q Z L : ℕ) : Prop where
  /-- Step-cost bound under `dslCostSpec pqPrimIface`. -/
  cost_ast : astCompW (dslCostSpec pqPrimIface) c ≤ C
  /-- `.random64`-sample bound under `sqWeightSpec`. -/
  r64_ast : astCompW (sqWeightSpec pqPrimIface (sampR64W (I := pqPrimIface) rfl) (fun _ => 0)) c ≤ R
  /-- Primitive-query bound under `sqWeightSpec`. -/
  queries_ast :
    astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight) c ≤ Q
  /-- Syntax-tree size bound under `dslSizeSpec pqPrimIface`. -/
  size_ast : astCompM (dslSizeSpec pqPrimIface) c ≤ Z
  /-- Byte-literal size bound under `litSpec pqPrimIface`. -/
  lit_ast : astCompM (litSpec pqPrimIface) c ≤ L

/-- Compositional 5-metric `AstMetric` bounds for `recvFinishTagRunC`. -/
theorem brPrf_recvFinishTagRunC_ast (S : Setup) (K : Nat) {Γ₁ Δ : List PT}
    (tag : Var Γ₁ recvFinishTagTy) (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    Prf5Ast (recvFinishTagRunC S K tag res?)
      (astExprW (dslCostSpec pqPrimIface) res? + 350 + K * 39 + min K S.N_dh * 20010)
      0
      (min K S.N_dh * 12)
      (astExprM (dslSizeSpec pqPrimIface) res? + bits K + 4 * bits (min K S.N_dh) + 1864)
      (astExprM (litSpec pqPrimIface) res?) where
  cost_ast := by
    rw [← comp_cost_eq_astW, ← expr_cost_eq_astW pqPrimIface]
    exact (recvFinishTagRunC_cost S K tag res?).le
  r64_ast := by
    rw [← comp_queries_eq_astW]
    exact (brPrf_recvFinishTagRunC_r64 S K tag res?).le
  queries_ast := by
    rw [← comp_queries_eq_astW]
    exact (recvFinishTagRunC_queries S K tag res?).le
  size_ast := by
    rw [← comp_size_eq_astM, ← expr_size_eq_astM pqPrimIface]
    exact (brPrf_recvFinishTagRunC_size S K tag res?).le
  lit_ast := by auto_ast

/-- Compositional 5-metric `AstMetric` bounds for `finishAuthRecvMkC`. -/
theorem brPrf_finishAuthRecvMkC_ast (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32))
    (rc' : Expr pqxdhOps Δ .nat) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy)
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Prf5Ast (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks)
      (astExprW (dslCostSpec pqPrimIface) drKey + astExprW (dslCostSpec pqPrimIface) rk1 +
        astExprW (dslCostSpec pqPrimIface) ck1_1 + astExprW (dslCostSpec pqPrimIface) rc' +
        astExprW (dslCostSpec pqPrimIface) cache' + astExprW (dslCostSpec pqPrimIface) mks +
        51172 + K * 39 + min K S.N_dh * 20010)
      0
      (1 + min K S.N_dh * 12)
      (astExprM (dslSizeSpec pqPrimIface) drKey + astExprM (dslSizeSpec pqPrimIface) rk1 +
        astExprM (dslSizeSpec pqPrimIface) ck1_1 + astExprM (dslSizeSpec pqPrimIface) rc' +
        astExprM (dslSizeSpec pqPrimIface) cache' + astExprM (dslSizeSpec pqPrimIface) mks +
        bits K + 4 * bits (min K S.N_dh) + 2150)
      (astExprM (litSpec pqPrimIface) drKey + astExprM (litSpec pqPrimIface) rk1 +
        astExprM (litSpec pqPrimIface) ck1_1 + astExprM (litSpec pqPrimIface) rc' +
        astExprM (litSpec pqPrimIface) cache' + astExprM (litSpec pqPrimIface) mks + 100) := by
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] => (brPrf_recvFinishTagRunC_ast S K (Δ := Δ') t r).cost_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] => (brPrf_recvFinishTagRunC_ast S K (Δ := Δ') t r).r64_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] => (brPrf_recvFinishTagRunC_ast S K (Δ := Δ') t r).queries_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] => (brPrf_recvFinishTagRunC_ast S K (Δ := Δ') t r).size_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] => (brPrf_recvFinishTagRunC_ast S K (Δ := Δ') t r).lit_ast
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

/-- Compositional 5-metric `AstMetric` bounds for `finishRecvUnmatchedMkPreC`. -/
theorem brPrf_finishRecvUnmatchedMkPreC_ast (S : Setup) (K : Nat)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy)
    (prep : Var Γ₃ preparedAuthRecvTy) (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rSlot rc' : Expr pqxdhOps Δ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Prf5Ast (finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc')
      (astExprW (dslCostSpec pqPrimIface) drKey + astExprW (dslCostSpec pqPrimIface) rk1 +
        astExprW (dslCostSpec pqPrimIface) spqrSalt? + astExprW (dslCostSpec pqPrimIface) rSlot +
        astExprW (dslCostSpec pqPrimIface) rc' + 51501 + K * 39 + min K S.N_dh * 20010)
      0
      (2 + min K S.N_dh * 12)
      (astExprM (dslSizeSpec pqPrimIface) drKey + astExprM (dslSizeSpec pqPrimIface) rk1 +
        astExprM (dslSizeSpec pqPrimIface) spqrSalt? + astExprM (dslSizeSpec pqPrimIface) rSlot +
        astExprM (dslSizeSpec pqPrimIface) rc' + 3 * bits K + 12 * bits (min K S.N_dh) + 6700)
      (astExprM (litSpec pqPrimIface) drKey + astExprM (litSpec pqPrimIface) rk1 +
        astExprM (litSpec pqPrimIface) spqrSalt? + astExprM (litSpec pqPrimIface) rSlot +
        astExprM (litSpec pqPrimIface) rc' + 300) := by
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K (Δ := Δ') m p d r1 c1 rc ca mk).cost_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K (Δ := Δ') m p d r1 c1 rc ca mk).r64_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K (Δ := Δ') m p d r1 c1 rc ca mk).queries_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K (Δ := Δ') m p d r1 c1 rc ca mk).size_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K (Δ := Δ') m p d r1 c1 rc ca mk).lit_ast
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

private theorem brPrf_finishCpaC_ast {Γ₁ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B _root_.SignalPqxdh.authMaxWireLen))
    [Ext Γ₁ Δ] :
    Prf5Ast (finishCpaC fhst fresh isIdeal p aeadCt)
      (astExprW (dslCostSpec pqPrimIface) fresh + astExprW (dslCostSpec pqPrimIface) isIdeal +
        astExprW (dslCostSpec pqPrimIface) p + astExprW (dslCostSpec pqPrimIface) aeadCt + 13006)
      0
      0
      (astExprM (dslSizeSpec pqPrimIface) fresh + astExprM (dslSizeSpec pqPrimIface) isIdeal +
        astExprM (dslSizeSpec pqPrimIface) p + astExprM (dslSizeSpec pqPrimIface) aeadCt + 1500)
      (astExprM (litSpec pqPrimIface) fresh + astExprM (litSpec pqPrimIface) isIdeal +
        astExprM (litSpec pqPrimIface) p + astExprM (litSpec pqPrimIface) aeadCt + 100) where
  cost_ast := by
    rw [← comp_cost_eq_astW, ← expr_cost_eq_astW pqPrimIface, ← expr_cost_eq_astW pqPrimIface,
      ← expr_cost_eq_astW pqPrimIface, ← expr_cost_eq_astW pqPrimIface]
    exact (finishCpaC_cost fhst fresh isIdeal p aeadCt).le
  r64_ast := by auto_ast
  queries_ast := by
    rw [← comp_queries_eq_astW]
    exact (finishCpaC_queries fhst fresh isIdeal p aeadCt).le
  size_ast := by auto_ast
  lit_ast := by auto_ast

/-! ### Public branch bounds -/

section AuthCkSendKB
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
  (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
  (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
  [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]

private theorem authCkSendKB_bounds :
    HsBranchBounds (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x)
      (81800 + 13469 * K_on + 16000 * min K_on S.N_dh + 531 * K_ro)
      2 (20 + 26 * min K_on S.N_dh) (12000 + 30 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem authCkSendKB_cost_le :
    (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x).cost ≤
      81800 + 13469 * K_on + 16000 * min K_on S.N_dh + 531 * K_ro :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x).1

theorem authCkSendKB_r64_le :
    (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x).2.1

theorem authCkSendKB_queries_prim_le :
    (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 + 26 * min K_on S.N_dh :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x).2.2.1

theorem authCkSendKB_size_le :
    (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x).size ≤ 12000 + 30 * bits K_on + 10 * bits K_ro :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x).2.2.2.1

theorem authCkSendKB_litSize_le :
    compLitSize (authCkSendKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x) ≤ 4000 :=
  (authCkSendKB_bounds S K_on K_ro opk idx chalP fhst x).2.2.2.2

end AuthCkSendKB

section AuthCkRecvKB
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
  (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32)))
  (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ recvQTy)
  [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]

private theorem authCkRecvKB_bounds :
    HsBranchBounds (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x)
      (67200 + 13469 * K_on + 28000 * min K_on S.N_dh + 531 * K_ro)
      2 (20 + 26 * min K_on S.N_dh) (20000 + 64 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem authCkRecvKB_cost_le :
    (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x).cost ≤
      67200 + 13469 * K_on + 28000 * min K_on S.N_dh + 531 * K_ro :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x).1

theorem authCkRecvKB_r64_le :
    (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x).2.1

theorem authCkRecvKB_queries_prim_le :
    (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 + 26 * min K_on S.N_dh :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x).2.2.1

theorem authCkRecvKB_size_le :
    (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x).size ≤ 20000 + 64 * bits K_on + 10 * bits K_ro :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x).2.2.2.1

theorem authCkRecvKB_litSize_le :
    compLitSize (authCkRecvKB S K_on K_ro opk (Δ := Δ) idx chalP fhst x) ≤ 4000 :=
  (authCkRecvKB_bounds S K_on K_ro opk idx chalP fhst x).2.2.2.2

end AuthCkRecvKB

section AuthMkSendPreKB
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
  (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]

private theorem authMkSendPreKB_bounds :
    HsBranchBounds (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x)
      (81800 + 9469 * K_on + 16000 * min K_on S.N_dh + 531 * K_ro)
      2 (20 + 26 * min K_on S.N_dh) (12000 + 50 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem authMkSendPreKB_cost_le :
    (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x).cost ≤
      81800 + 9469 * K_on + 16000 * min K_on S.N_dh + 531 * K_ro :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x).1

theorem authMkSendPreKB_r64_le :
    (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x).2.1

theorem authMkSendPreKB_queries_prim_le :
    (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 + 26 * min K_on S.N_dh :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x).2.2.1

theorem authMkSendPreKB_size_le :
    (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x).size ≤ 12000 + 50 * bits K_on + 10 * bits K_ro :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x).2.2.2.1

theorem authMkSendPreKB_litSize_le :
    compLitSize (authMkSendPreKB S K_on K_ro opk (Δ := Δ) core x) ≤ 4000 :=
  (authMkSendPreKB_bounds S K_on K_ro opk core x).2.2.2.2

end AuthMkSendPreKB

section AuthMkRecvPreKB
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
  (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]

private theorem authMkRecvPreKB_bounds :
    HsBranchBounds (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x)
      (67400 + 9469 * K_on + 28000 * min K_on S.N_dh + 531 * K_ro)
      2 (20 + 26 * min K_on S.N_dh) (40000 + 100 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).cost_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).r64_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).queries_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).size_ast
  have _ := fun {Γt Δ'} (t : Var Γt _) r [Ext Γt Δ'] =>
    (brPrf_recvFinishTagRunC_ast S K_on (Δ := Δ') t r).lit_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).cost_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).r64_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).queries_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).size_ast
  have _ := fun {Γm Γp Δ'} (m : Var Γm _) (p : Var Γp _) d r1 c1 rc ca mk [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishAuthRecvMkC_ast S K_on (Δ := Δ') m p d r1 c1 rc ca mk).lit_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).cost_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).r64_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).queries_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).size_ast
  have _ := fun {Γc Γm Γp Δ'} (co : Var Γc _) (m : Var Γm _) (p : Var Γp _) d r1 s? rs rc
      [Ext Γc Δ'] [Ext Γm Δ'] [Ext Γp Δ'] =>
    (brPrf_finishRecvUnmatchedMkPreC_ast S K_on (Δ := Δ') co m p d r1 s? rs rc).lit_ast
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem authMkRecvPreKB_cost_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x).cost ≤
      67400 + 9469 * K_on + 28000 * min K_on S.N_dh + 531 * K_ro :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x).1

theorem authMkRecvPreKB_r64_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x).2.1

theorem authMkRecvPreKB_queries_prim_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 20 + 26 * min K_on S.N_dh :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x).2.2.1

theorem authMkRecvPreKB_size_le :
    (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x).size ≤ 40000 + 100 * bits K_on + 10 * bits K_ro :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x).2.2.2.1

theorem authMkRecvPreKB_litSize_le :
    compLitSize (authMkRecvPreKB S K_on K_ro opk (Δ := Δ) core x) ≤ 4000 :=
  (authMkRecvPreKB_bounds S K_on K_ro opk core x).2.2.2.2

end AuthMkRecvPreKB

section CpaSendSlotKB
variable (S : Setup) (K_on K_ro : ℕ) (opk allowPause : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
  (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
  (fhst : Var Γ₃ authHybridStateFixedTy) (x : Var Γ₄ sendQTy)
  [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]

private theorem cpaSendSlotKB_bounds :
    HsBranchBounds (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x)
      (85900 + 3969 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro)
      2 (25 + 20 * min K_on S.N_dh) (12000 + 30 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ := fun {Γf Δ'} (fh : Var Γf _) fr id p ct [Ext Γf Δ'] =>
    (brPrf_finishCpaC_ast (Δ := Δ') fh fr id p ct).cost_ast
  have _ := fun {Γf Δ'} (fh : Var Γf _) fr id p ct [Ext Γf Δ'] =>
    (brPrf_finishCpaC_ast (Δ := Δ') fh fr id p ct).r64_ast
  have _ := fun {Γf Δ'} (fh : Var Γf _) fr id p ct [Ext Γf Δ'] =>
    (brPrf_finishCpaC_ast (Δ := Δ') fh fr id p ct).queries_ast
  have _ := fun {Γf Δ'} (fh : Var Γf _) fr id p ct [Ext Γf Δ'] =>
    (brPrf_finishCpaC_ast (Δ := Δ') fh fr id p ct).size_ast
  have _ := fun {Γf Δ'} (fh : Var Γf _) fr id p ct [Ext Γf Δ'] =>
    (brPrf_finishCpaC_ast (Δ := Δ') fh fr id p ct).lit_ast
  cases allowPause
  · simp only [cpaSendSlotKB, AuthCoreKArmsBase.cpaSendSlotKB,
      Bool.false_eq_true, ↓reduceIte, id_eq]
    exact hsBranchBounds_of_ast _
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  · simp only [cpaSendSlotKB, AuthCoreKArmsBase.cpaSendSlotKB, ↓reduceIte]
    exact hsBranchBounds_of_ast _
      (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem cpaSendSlotKB_cost_le :
    (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x).cost ≤
      85900 + 3969 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x).1

theorem cpaSendSlotKB_r64_le :
    (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x).2.1

theorem cpaSendSlotKB_queries_prim_le :
    (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 25 + 20 * min K_on S.N_dh :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x).2.2.1

theorem cpaSendSlotKB_size_le :
    (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x).size ≤
      12000 + 30 * bits K_on + 10 * bits K_ro :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x).2.2.2.1

theorem cpaSendSlotKB_litSize_le :
    compLitSize (cpaSendSlotKB S K_on K_ro opk allowPause (Δ := Δ) idx ns fhst x) ≤ 4000 :=
  (cpaSendSlotKB_bounds S K_on K_ro opk allowPause idx ns fhst x).2.2.2.2

end CpaSendSlotKB

section CpaRecvKC
variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
  (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]

private theorem cpaRecvKC_bounds :
    HsBranchBounds (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x)
      (83800 + 3969 * K_on + 1540 * min K_on S.N_dh + 7450 * min K_on S.N_sess_tot + 531 * K_ro)
      2 (25 + 20 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (12000 + 30 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ : bits (min K_on S.N_sess_tot) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact hsBranchBounds_of_ast _
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)

theorem cpaRecvKC_cost_le :
    (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x).cost ≤
      83800 + 3969 * K_on + 1540 * min K_on S.N_dh + 7450 * min K_on S.N_sess_tot + 531 * K_ro :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x).1

theorem cpaRecvKC_r64_le :
    (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x).2.1

theorem cpaRecvKC_queries_prim_le :
    (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      25 + 20 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x).2.2.1

theorem cpaRecvKC_size_le :
    (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x).size ≤ 12000 + 30 * bits K_on + 10 * bits K_ro :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x).2.2.2.1

theorem cpaRecvKC_litSize_le :
    compLitSize (cpaRecvKC S K_on K_ro opk (Δ := Δ) fhst x) ≤ 4000 :=
  (cpaRecvKC_bounds S K_on K_ro opk fhst x).2.2.2.2

end CpaRecvKC

end PrfBranchBounds

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostPrf
