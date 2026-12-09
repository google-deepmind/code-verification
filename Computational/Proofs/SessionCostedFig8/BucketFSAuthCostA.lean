/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8ExcessCosts -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFs -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostWBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds

/-!
# Generic Weighted Step-Cost Bound for `BucketPRNGAuth.redFSAuthMultiBucketProg`
-/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthCostA

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open _root_.ReductionDsl (Sig Ty Var Ops Iface Expr Comp bits)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM.Construction (Header healEpoch)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (bits_le_succ_nat)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (fsMultiQueryC fsMultiQueryC_tr
  fsMultiQueryC_ch fsMultiQueryC_cs fsMultiQueryC_cr fsMultiQueryC_dl fsMultiQueryC_ij)
open Computational.Proofs.SessionCostedFig8.CostWEngine (HooksCostWBounded bits_healEpoch_le_getD
  optNatLit_costW_le validGuessE3_costW_le cEpMgmtE3_costW_le cRecordE3_costW_le
  cCorrAllowedE_costW_le cAfterCorrE_costW_le cAuthOKE3_costW_le vSendC_costW_le
  deliverEC_bucket_costW_le injectEC_bucket_costW_le box_le
  compCostW_bind_le compCostW_ite_le compCostW_caseOpt_le compCostW_caseSum_le)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (
  redFSAuthMultiBucketProg postLeakBucketE pbaTableLookupE pbaTableEntryTy mbHsCache
  mbHsTableTbl mbHsSessionsTbl mbHsBook mbHsLfWin mbHsMk mbHsSetCache mbHsSetTableAt
  mbHsSetSessionsAt mbHsSetBookAt mbHsGetBookAt mbHsSetLfWin mbHsEmptyE lookupMultiBucketFC
  sessionsMemBucketE sessionsIdxOfBucketE sessionsLenBucketE sessionsAppendOneBucketE
  regSessMultiBucketE regSessOptMultiBucketE validGuessBucketParAuthE rootFSMultiBucketAuthC
  fsMultiBucketAuthStartSendC isHonestHdrMultiBucketE fsMultiBucketAuthStartRecvC
  fsTransFindBucketE fsTransFilterBucketE fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC
  fsMultiBucketAuthCommitC rangeListBucketC isExtMultiBucketEntryE anyExtMultiBucketVRE
  unliftMultiBucketEntryE unliftMultiBucketVRE fsMultiBucketAuthRevealC hooksFSMultiBucketAuthC
  initFSMultiBucketAuthEStateC fsMultiBucketVpTy fsMultiBucketHsTy fsMultiBucketRedEsTy
  fsaeadMultiBucketIface)

section GenericCkaCostW

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => _root_.CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  _root_.CryptoGames.PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM_cka" =>
  @fsaeadMultiBucketIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "mVpT" => @fsMultiBucketVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsT" => @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E

private theorem postLeakBucketE_costW_le (B0 : ℕ) (tL : Option ℕ) {vpT : Ty S_cka} {Γ'}
    (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) :
    exprCostW (ckaOpC B0) (postLeakBucketE tL ctx) ≤
      exprCostW (ckaOpC B0) ctx + bits (tL.getD 0) + 25 := by
  cases tL <;> rdsl_costW_le [postLeakBucketE, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.Engine.optNatLit, Option.getD,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

private theorem validGuessBucketParAuthE_costW_le (B0 : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (tE : Expr OO_cka Γ' .nat) : exprCostW (ckaOpC B0) (validGuessBucketParAuthE 1 tL par tE) ≤
      4 * exprCostW (ckaOpC B0) tE + 2 * bits (tL.getD 0) + 80 := by
  cases tL <;> cases par <;> rdsl_costW_le [validGuessBucketParAuthE,
    _root_.CryptoGames.SM.validGuessE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.receiverOfE,
    _root_.CryptoGames.SM.senderOfE, _root_.CryptoGames.SM.Engine.optNatLit, Option.getD]

private theorem pbaTableLookupE_costW_le (B0 L : ℕ) {Γ'}
    (tblE : Expr OO_cka Γ' (.list (@Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.pbaTableEntryTy
      KC Γ CCoins T I KR RSt K SS RS M E))) (ikE : Expr OO_cka Γ' (.base .i)) :
    exprCostW (ckaOpC B0) (pbaTableLookupE L tblE ikE) ≤
      exprCostW (ckaOpC B0) tblE + exprCostW (ckaOpC B0) ikE + 30 * L + 20 := by
  rdsl_costW_le [pbaTableLookupE, ckaOpC, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

private theorem lookupMultiBucketFC_costW_le (B0 L qep qR : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (lookupMultiBucketFC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L hE tE ikE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) tE + exprCostW (ckaOpC B0) ikE +
        30 * L + 700 := by
  let Γ0 := Ty.prod mbHsT (.prod .nat (.base .i)) :: Γ'
  have hlk := pbaTableLookupE_costW_le B0 L
    ((.tget (mbHsTableTbl (.fst .v0)) (.fst (.snd .v0))) : Expr OO_cka Γ0 _) (.snd (.snd .v0))
  simp only [mbHsTableTbl, rdsl_costW, Nat.reduceAdd] at hlk
  rdsl_costW_le [lookupMultiBucketFC, mbHsSetTableAt, mbHsMk, mbHsCache, mbHsTableTbl,
    mbHsSessionsTbl, mbHsBook, mbHsLfWin, ckaSampC]

private theorem regSessMultiBucketE_costW_le (B0 L : ℕ) (gMain : Bool) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    exprCostW (ckaOpC B0) (regSessMultiBucketE L gMain tL hE tE ikE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) tE + exprCostW (ckaOpC B0) ikE +
        250 * L + bits (healEpoch tL) + 1500 := by
  have hbL := bits_le_succ_nat L
  cases gMain <;> rdsl_costW_le [regSessMultiBucketE, sessionsMemBucketE, sessionsIdxOfBucketE,
    sessionsLenBucketE, sessionsAppendOneBucketE, mbHsSetSessionsAt, mbHsMk, mbHsCache,
    mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin, _root_.CryptoGames.SM.orE,
    ckaOpC, Bool.false_eq_true, show max 1 1 = 1 from rfl, show max 1 3 = 3 from rfl, ↓reduceIte]

private theorem regSessOptMultiBucketE_costW_le (B0 L : ℕ) (gMain : Bool) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (tE : Expr OO_cka Γ' .nat)
    (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    exprCostW (ckaOpC B0) (regSessOptMultiBucketE L gMain tL hE tE sidE) ≤
      2 * exprCostW (ckaOpC B0) hE + 2 * exprCostW (ckaOpC B0) tE + exprCostW (ckaOpC B0) sidE +
        500 * L + 2 * bits (healEpoch tL) + 3100 := by
  let Γ0 : List (Ty S_cka) := .base .i :: .prod mbHsT (.prod .nat (.opt (.base .i))) :: Γ'
  have hreg := regSessMultiBucketE_costW_le B0 L gMain tL
    ((.fst .v1) : Expr OO_cka Γ0 _) (.fst (.snd .v1)) .v0
  simp only [rdsl_costW, Nat.reduceAdd] at hreg
  rdsl_costW_le [regSessOptMultiBucketE]

private theorem rootFSMultiBucketAuthC_costW_le (B0 L qep qR : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (hE : Expr OO_cka Γ' mbHsT) (tE : Expr OO_cka Γ' .nat) (plE : Expr OO_cka Γ' .bool)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (rootFSMultiBucketAuthC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L 1 qep tL par hE tE plE ikE σE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) tE + exprCostW (ckaOpC B0) plE +
        exprCostW (ckaOpC B0) ikE + exprCostW (ckaOpC B0) σE +
        30 * L + bits qep + 2 * bits (tL.getD 0) + 2 * bits (healEpoch tL) + 1600 := by
  have hbq1 := bits_succ_le qep
  let Γ0 := Ty.prod mbHsT (.prod .nat (.prod .bool (.prod (.base .i) (.base .sig)))) :: Γ'
  have hvg := validGuessBucketParAuthE_costW_le B0 tL par ((.fst (.snd .v0)) : Expr OO_cka Γ0 _)
  have hlk := lookupMultiBucketFC_costW_le (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR
    ((.fst .v0) : Expr OO_cka Γ0 _) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0))))
  simp only [rdsl_costW, Nat.reduceAdd] at hvg hlk
  rdsl_costW_le [rootFSMultiBucketAuthC, _root_.CryptoGames.SM.orE, ckaOpC, ckaSampC]

private theorem mbHsGetBookAt_costW (B0 : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (idxE : Expr OO_cka Γ' .nat) :
    exprCostW (ckaOpC B0) (mbHsGetBookAt hE idxE) =
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) idxE + 74 := by
  rdsl_costW_le [mbHsGetBookAt, mbHsBook, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

private theorem mbHsSetBookAt_costW (B0 : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (idxE : Expr OO_cka Γ' .nat) (entryE : Expr OO_cka Γ' _) :
    exprCostW (ckaOpC B0) (mbHsSetBookAt hE idxE entryE) =
      5 * exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) idxE +
        exprCostW (ckaOpC B0) entryE + 147 := by
  rdsl_costW_le [mbHsSetBookAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl,
    mbHsBook, mbHsLfWin]

private theorem fsMultiBucketAuthStartSendC_costW_le (B0 L qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par : Bool) {Γ'} (hE : Expr OO_cka Γ' mbHsT)
    (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpT))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (fsMultiBucketAuthStartSendC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L 1 qep gMain tL par hE ctxE pE tE γE σE rE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) ctxE + exprCostW (ckaOpC B0) pE +
        exprCostW (ckaOpC B0) tE + exprCostW (ckaOpC B0) γE + exprCostW (ckaOpC B0) σE +
        exprCostW (ckaOpC B0) rE +
        3700 * L + bits qep + 3 * bits (tL.getD 0) + 16 * bits (healEpoch tL) + 27000 := by
  let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT)
      (.prod .nat (.prod (.base .γ) (.prod (.base .sig) (.opt (.base .ccoins))))))
  let Γ0 : List (Ty S_cka) := .base .ccoins :: tupT :: Γ'
  let Γ1 : List (Ty S_cka) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mbHsT :: Γ0
  have hpl := postLeakBucketE_costW_le B0 tL (vpT := mVpT) ((.fst (.snd .v1)) : Expr OO_cka Γ0 _)
  have hrt := rootFSMultiBucketAuthC_costW_le (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR tL par
    ((.fst .v1) : Expr OO_cka Γ0 _) (.fst (.snd (.snd .v1))) (postLeakBucketE tL (.fst (.snd .v1)))
    (.snd (.snd (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.ckaSend
      (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)))) (.fst (.snd (.snd (.snd (.snd .v1)))))
  have hreg := regSessOptMultiBucketE_costW_le B0 L gMain tL
    ((.snd .v0) : Expr OO_cka Γ1 _) (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0)))
  simp only [ckaOpC, rdsl_costW, Nat.reduceAdd] at hpl hrt hreg
  rdsl_costW_le [fsMultiBucketAuthStartSendC, mbHsSetCache, mbHsMk, mbHsCache, mbHsTableTbl,
    mbHsSessionsTbl, mbHsBook, mbHsLfWin, ckaOpC, ckaSampC]

private theorem fsMultiBucketAuthStartRecvC_costW_le (B0 L qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par : Bool) {Γ'} (hE : Expr OO_cka Γ' mbHsT)
    (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpT))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig))
    (tnE : Expr OO_cka Γ' (.base .t)) : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (fsMultiBucketAuthStartRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L 1 qep gMain tL par hE ctxE pE tE γE σE tnE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) ctxE + exprCostW (ckaOpC B0) pE +
        exprCostW (ckaOpC B0) tE + exprCostW (ckaOpC B0) γE + exprCostW (ckaOpC B0) σE +
        exprCostW (ckaOpC B0) tnE +
        800 * L + bits qep + 6 * bits (tL.getD 0) + 6 * bits (healEpoch tL) + 10000 := by
  have hbq1 := bits_succ_le qep
  let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT)
      (.prod .nat (.prod (.base .γ) (.prod (.base .sig) (.base .t)))))
  let Γ0 : List (Ty S_cka) := tupT :: Γ'
  let Γ1 : List (Ty S_cka) := .prod (.base .k) mbHsT :: Γ0
  have hpl := postLeakBucketE_costW_le B0 tL (vpT := mVpT) ((.fst (.snd .v0)) : Expr OO_cka Γ0 _)
  have hvg3 := validGuessE3_costW_le B0 tL ((.fst (.snd (.snd .v0))) : Expr OO_cka Γ0 _)
  have hvgP := validGuessBucketParAuthE_costW_le B0 tL par ((.fst (.snd (.snd .v0))) : Expr OO_cka Γ0 _)
  have hlk := lookupMultiBucketFC_costW_le (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR
    ((.fst .v0) : Expr OO_cka Γ0 _) (.fst (.snd (.snd .v0)))
    (.snd (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.ckaReceive
      (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))))
  have hreg := regSessMultiBucketE_costW_le B0 L false tL
    ((.snd .v0) : Expr OO_cka Γ1 _) (.fst (.snd (.snd .v1)))
    (.snd (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.ckaReceive
      (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))))
  simp only [ckaOpC, rdsl_costW, Nat.reduceAdd] at hpl hvg3 hvgP hlk hreg
  rcases box_le hpl with ⟨cpl, hpl_eq, hpl⟩
  rcases box_le hvg3 with ⟨cv3, hv3_eq, hvg3⟩
  rcases box_le hvgP with ⟨cvP, hvP_eq, hvgP⟩
  rcases box_le hlk with ⟨clk, hlk_eq, hlk⟩
  rcases box_le hreg with ⟨creg, hreg_eq, hreg⟩
  rdsl_costW_le [fsMultiBucketAuthStartRecvC, mbHsCache, ckaOpC,
    hpl_eq.eq, hv3_eq.eq, hvP_eq.eq, hlk_eq.eq, hreg_eq.eq]

private theorem cSafeChE3_costW_le {vpT : Ty S_cka} (B0 : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (p : Expr OO_cka Γ' .bool) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cSafeChE (2 + 1) s p) ≤
      2 * exprCostW (ckaOpC B0) s + 2 * exprCostW (ckaOpC B0) p + 100 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cSafeChE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.Engine.cGsTL, _root_.CryptoGames.SM.Engine.cGsEpoch]

private theorem fsMultiBucketAuthFsSendC_costW_le (B0 qep qR : ℕ) (la : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpT))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (ssvE : Expr OO_cka Γ' (.sum (.base .ss) .nat))
    (hdrE : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E))
    (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (fsMultiBucketAuthFsSendC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) 1 la hE ctxE pE tE ssvE hdrE mE pairE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) ctxE + exprCostW (ckaOpC B0) pE +
        exprCostW (ckaOpC B0) tE + exprCostW (ckaOpC B0) ssvE + exprCostW (ckaOpC B0) hdrE +
        exprCostW (ckaOpC B0) mE + exprCostW (ckaOpC B0) pairE +
        20 * B0 + 12 * bits qep + 3000 * qR + 2060000 := by
  have hbq1 := bits_succ_le qep
  let hdrT := _root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
  let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT)
    (.prod .bool (.prod (.sum (.base .ss) .nat) (.prod hdrT
      (.prod (.base .msg) (.opt (.prod (.base .msg) (.base .msg))))))))
  let Γ1 : List (Ty S_cka) := .nat :: tupT :: Γ'
  have hsc1 := cSafeChE3_costW_le (vpT := mVpT) B0
    ((.fst (.snd .v1)) : Expr OO_cka Γ1 _) (.fst (.snd (.snd .v1)))
  simp only [rdsl_costW, Nat.reduceAdd] at hsc1
  rcases box_le hsc1 with ⟨csc, hsc_eq, hsc1⟩
  rdsl_costW_le [fsMultiBucketAuthFsSendC, mbHsGetBookAt_costW, mbHsSetBookAt_costW,
    fsMultiQueryC_cs, fsMultiQueryC_tr, fsMultiQueryC_ch, ckaOpC, hsc_eq.eq]

private theorem fsTransFindBucketE_costW_le (B0 L : ℕ) {Γ'}
    (trE : Expr OO_cka Γ' (.list (@Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.fsMultiBucketTransEntryTy
      KC Γ CCoins T I KR RSt K SS RS M E)))
    (hcE : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    exprCostW (ckaOpC B0) (fsTransFindBucketE L trE hcE) ≤
      exprCostW (ckaOpC B0) trE + exprCostW (ckaOpC B0) hcE + 220 * L + 40 := by
  rdsl_costW_le [fsTransFindBucketE, _root_.CryptoGames.SM.Engine.hdrCtEqE,
    _root_.CryptoGames.SM.Engine.optTEqE, ckaOpC, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

private theorem fsTransFilterBucketE_costW_le (B0 L : ℕ) {Γ'}
    (trE : Expr OO_cka Γ' (.list (@Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.fsMultiBucketTransEntryTy
      KC Γ CCoins T I KR RSt K SS RS M E))) (dropE : Expr OO_cka Γ' .nat) :
    exprCostW (ckaOpC B0) (fsTransFilterBucketE L trE dropE) ≤
      exprCostW (ckaOpC B0) trE + exprCostW (ckaOpC B0) dropE + 30 * L + 30 := by
  rdsl_costW_le [fsTransFilterBucketE, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

private theorem fsMultiBucketAuthFsRecvC_costW_le (B0 L qep qR : ℕ) (la : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpT))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' (.sum (.base .rs) .nat))
    (hdrE : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E))
    (eE : Expr OO_cka Γ' (.base .ct))
    (recE : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (fsMultiBucketAuthFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B0 la 1 hE ctxE pE tE rsvE hdrE eE recE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) ctxE + exprCostW (ckaOpC B0) pE +
        exprCostW (ckaOpC B0) tE + exprCostW (ckaOpC B0) rsvE + exprCostW (ckaOpC B0) hdrE +
        exprCostW (ckaOpC B0) eE + exprCostW (ckaOpC B0) recE +
        20 * B0 + 3 * bits B0 + 1050 * L + 12 * bits qep + 4000 * qR + 3600000 := by
  have hbq1 := bits_succ_le qep
  have hb3 : bits (2 + 1) = 2 := rfl
  let hdrT := _root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
  let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT)
    (.prod .nat (.prod (.sum (.base .rs) .nat) (.prod hdrT
      (.prod (.base .ct) (.opt _root_.CryptoGames.SM.Engine.cRecTy))))))
  let rrT : Ty S_cka := .sum .unit (.prod .nat (.opt (.base .msg)))
  let Γ_inr : List (Ty S_cka) := .nat :: tupT :: Γ'
  let Γ_ok : List (Ty S_cka) := .prod .bool mbHsT :: Γ_inr
  let Γ_res : List (Ty S_cka) := .prod .nat (.opt (.base .msg)) :: rrT :: .opt rrT :: Γ_ok
  have htf0 := fsTransFindBucketE_costW_le B0 L
    ((.snd (.snd (mbHsGetBookAt (.fst .v1) .v0))) : Expr OO_cka Γ_inr _)
    (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))
  have htf_ok := fsTransFindBucketE_costW_le B0 L
    ((.snd (.snd (mbHsGetBookAt (.fst .v2) .v1))) : Expr OO_cka Γ_ok _)
    (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))
  have htf1 := fsTransFindBucketE_costW_le B0 L
    ((.snd (.snd (mbHsGetBookAt (.fst .v5) .v4))) : Expr OO_cka Γ_res _)
    (.pair (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))
  have htflt := fsTransFilterBucketE_costW_le B0 L
    ((.snd (.snd (mbHsGetBookAt (.snd .v3) .v4))) : Expr OO_cka Γ_res _)
    (.caseOpt (fsTransFindBucketE L (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
      (.pair (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
      (.fst .v0) (.fst .v0))
  simp only [mbHsGetBookAt_costW, rdsl_costW, Nat.reduceAdd] at htf0 htf_ok htf1 htflt
  rcases box_le htf0 with ⟨c0, h0_eq, htf0⟩
  rcases box_le htf_ok with ⟨cok, hok_eq, htf_ok⟩
  rcases box_le htf1 with ⟨c1, h1_eq, htf1⟩
  rcases box_le htflt with ⟨cflt, hflt_eq, htflt⟩
  dsimp only [fsMultiBucketAuthFsRecvC]
  refine le_trans (compCostW_bind_le _ _
    (exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) ctxE + exprCostW (ckaOpC B0) tE +
      exprCostW (ckaOpC B0) rsvE + exprCostW (ckaOpC B0) hdrE +
      exprCostW (ckaOpC B0) eE + exprCostW (ckaOpC B0) recE + 15)
    (20 * B0 + 3 * bits B0 + 1050 * L + 12 * bits qep + 4000 * qR + 3599975) (by rdsl_costW_le)
    (le_trans (compCostW_caseSum_le _ _ _ 10
      (20 * B0 + 3 * bits B0 + 1050 * L + 12 * bits qep + 4000 * qR + 3599955) (by rdsl_costW_le) ?_
      (le_trans (compCostW_bind_le _ _
        (10 * B0 + 250 * L + 6 * bits qep + 1500 * qR + 55000)
        (10 * B0 + 800 * L + 6 * bits qep + 2500 * qR + 3535000)
        (le_trans (compCostW_caseOpt_le _ _ _ (250 * L + 200)
          (10 * B0 + 6 * bits qep + 1500 * qR + 54750) (by rw [h0_eq.eq]; omega) ?_ (by rdsl_costW_le)) (by omega))
        (le_trans (compCostW_ite_le _ _ _ 10
          (10 * B0 + 800 * L + 6 * bits qep + 2500 * qR + 3530000) (by rdsl_costW_le) (by rdsl_costW_le)
          (le_trans (compCostW_bind_le _ _
            (10 * B0 + 250 * L + 6 * bits qep + 2500 * qR + 3505000) (500 * L + 20000) ?_ ?_) (by omega)))
          (by omega))) (by omega))) (by omega))) (by omega)
  all_goals
    simp only [mbHsGetBookAt_costW, mbHsSetBookAt_costW, mbHsSetBookAt, mbHsSetLfWin,
      mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin,
      fsMultiQueryC_cs, fsMultiQueryC_ij, fsMultiQueryC_dl,
      _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.Engine.cGsTL,
      _root_.CryptoGames.SM.isSomeE, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.minN,
      _root_.CryptoGames.SM.Engine.cRecMsg, ckaOpC,
      h0_eq.eq, hok_eq.eq, h1_eq.eq, hflt_eq.eq, hb3, rdsl_costW, Nat.reduceAdd]
    generalize bits B0 = bB at *
    omega

private theorem rangeListBucketC_costW_le (B0 L qep qR : ℕ) {Γ' : List (Ty S_cka)} :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (rangeListBucketC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L (Γ' := Γ')) ≤ 20 * L + 20 := by
  rdsl_costW_le [rangeListBucketC]

private theorem anyExtMultiBucketVRE_costW_le (B0 L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO_cka Γ' (.list .nat)) :
    exprCostW (ckaOpC B0) (anyExtMultiBucketVRE L vRE rngE) ≤
      exprCostW (ckaOpC B0) vRE + exprCostW (ckaOpC B0) rngE + 110 * L + 20 := by
  rdsl_costW_le [anyExtMultiBucketVRE, isExtMultiBucketEntryE,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

private theorem unliftMultiBucketVRE_costW_le (B0 L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO_cka Γ' (.list .nat)) :
    exprCostW (ckaOpC B0) (unliftMultiBucketVRE L vRE rngE) ≤
      exprCostW (ckaOpC B0) vRE + exprCostW (ckaOpC B0) rngE + 260 * L + 20 := by
  rdsl_costW_le [unliftMultiBucketVRE, unliftMultiBucketEntryE,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

private theorem fsMultiBucketAuthRevealC_costW_le (B0 L qep qR : ℕ) (gMain la : Bool)
    (tL : Option ℕ) {Γ'} (hE : Expr OO_cka Γ' mbHsT)
    (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpT))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpT) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (fsMultiBucketAuthRevealC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L gMain la tL hE ctxE pE vpE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) ctxE + exprCostW (ckaOpC B0) pE +
        exprCostW (ckaOpC B0) vpE +
        10 * B0 + 450 * L + 6 * bits qep + 2 * bits (healEpoch tL) + 1500 * qR + 60000 := by
  have hbq1 := bits_succ_le qep
  let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT) mVpT)
  let Γ0 : List (Ty S_cka) :=
    .opt (.base .ss) :: .prod (.opt (.opt (.base .ss))) mbHsT :: tupT :: Γ'
  let Γ1 : List (Ty S_cka) := .list .nat :: Γ0
  have hrng := rangeListBucketC_costW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR (Γ' := Γ0)
  have hany := anyExtMultiBucketVRE_costW_le B0 L
    ((_root_.CryptoGames.SM.Engine.vpVR (.snd (.snd .v3))) : Expr OO_cka Γ1 _) .v0
  have hunl := unliftMultiBucketVRE_costW_le B0 L
    ((_root_.CryptoGames.SM.Engine.vpVR (.snd (.snd .v3))) : Expr OO_cka Γ1 _) .v0
  simp only [_root_.CryptoGames.SM.Engine.vpVR, rdsl_costW, Nat.reduceAdd] at hany hunl
  rcases box_le hrng with ⟨_, hrng_eq, hrng⟩
  rcases box_le hany with ⟨_, hany_eq, hany⟩
  rcases box_le hunl with ⟨_, hunl_eq, hunl⟩
  rdsl_costW_le [fsMultiBucketAuthRevealC, _root_.CryptoGames.SM.Engine.vpTcurNat,
    _root_.CryptoGames.SM.Engine.vpVS, _root_.CryptoGames.SM.Engine.vpVR,
    _root_.CryptoGames.SM.Engine.vpΓ, _root_.CryptoGames.SM.Engine.vpRoot,
    _root_.CryptoGames.SM.Engine.vpId, _root_.CryptoGames.SM.Engine.vpTcur,
    _root_.CryptoGames.SM.Engine.vpMk, _root_.CryptoGames.SM.Engine.realPartyE,
    _root_.CryptoGames.SM.Engine.cGsEpoch, _root_.CryptoGames.SM.maxN,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.orE,
    mbHsGetBookAt_costW, mbHsSetBookAt_costW, fsMultiQueryC_cs,
    hrng_eq.eq, hany_eq.eq, hunl_eq.eq]

private theorem initFSMultiBucketAuthEStateC_costW_le (B0 L qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par : Bool) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (initFSMultiBucketAuthEStateC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L 1 qep gMain tL par bE) ≤ exprCostW (ckaOpC B0) bE +
        2600 * L + bits qep + 2 * bits (tL.getD 0) + 12 * bits (healEpoch tL) + 25000 := by
  let Γ0 : List (Ty S_cka) := .base .kc :: .base .kr :: .bool :: Γ'
  let Γ1 : List (Ty S_cka) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mbHsT :: Γ0
  have hrt := rootFSMultiBucketAuthC_costW_le (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR tL par
    (mbHsEmptyE : Expr OO_cka Γ0 _) (.nat 0) (.bool false)
    (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.lamI .unit)
    (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.prngInit .v1)
  have hreg := regSessOptMultiBucketE_costW_le B0 L true tL
    ((.snd .v0) : Expr OO_cka Γ1 _) (.nat 0) (.snd (.snd (.fst .v0)))
  simp only [mbHsEmptyE, mbHsMk, ckaOpC, rdsl_costW, Nat.reduceAdd] at hrt hreg
  rcases box_le hrt with ⟨_, hrt_eq, hrt⟩
  rcases box_le hreg with ⟨_, hreg_eq, hreg⟩
  cases gMain <;> rdsl_costW_le [initFSMultiBucketAuthEStateC, _root_.CryptoGames.SM.Engine.mkPartiesE,
    _root_.CryptoGames.SM.Engine.cGsInitE, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.vpMk,
    mbHsEmptyE, mbHsMk, ↓reduceIte, Bool.false_eq_true, ckaOpC, ckaSampC,
    hrt_eq.eq, hreg_eq.eq]

private theorem hooksFSMultiBucketAuthC_costWBounded (B0 L qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) : HooksCostWBounded B0 ckaSampC (fsMultiQueryC qep qR B0)
      (hooksFSMultiBucketAuthC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B0 1 qep gMain tL par la)
      (3700 * L + bits qep + 6 * bits (tL.getD 0) + 15 * bits (healEpoch tL) + 27010)
      (20 * B0 + 12 * bits qep + 3000 * qR + 2060000)
      (20 * B0 + 3 * bits B0 + 1050 * L + 12 * bits qep + 4000 * qR + 3600000) 10
      (10 * B0 + 450 * L + 6 * bits qep + 2 * bits (healEpoch tL) + 1500 * qR + 60000) := by
  have hbH := bits_healEpoch_le_getD tL
  exact ⟨
    fun h ctx p t γv σ r =>
      (fsMultiBucketAuthStartSendC_costW_le B0 L qep qR gMain tL par h ctx p t γv σ r).trans (by omega),
    fun h ctx p t γv σ tn =>
      (fsMultiBucketAuthStartRecvC_costW_le B0 L qep qR gMain tL par h ctx p t γv σ tn).trans (by omega),
    fun h ctx p t ss hdr m pair =>
      (fsMultiBucketAuthFsSendC_costW_le B0 qep qR la h ctx p t ss hdr m pair).trans (by omega),
    fun h ctx p t rs hdr e rec_ =>
      (fsMultiBucketAuthFsRecvC_costW_le B0 L qep qR la h ctx p t rs hdr e rec_).trans (by omega),
    fun h ctx p old new => by rdsl_costW_le [hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC],
    fun h ctx p vp =>
      (fsMultiBucketAuthRevealC_costW_le B0 L qep qR gMain la tL h ctx p vp).trans (by omega)⟩

private theorem isHonestHdrMultiBucketE_costW_le (B0 : ℕ) {Γ'} (hE : Expr OO_cka Γ' mbHsT)
    (hdrE : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    exprCostW (ckaOpC B0) (isHonestHdrMultiBucketE hE hdrE) ≤
      exprCostW (ckaOpC B0) hE + exprCostW (ckaOpC B0) hdrE + 150 := by
  rdsl_costW_le [isHonestHdrMultiBucketE, mbHsCache, ckaOpC]

/-- Generic weighted step-cost bound for `redFSAuthMultiBucketProg`. -/
theorem redFSAuthMultiBucketProg_generic_costW_le
    (B0 L qep qR maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := redFSAuthMultiBucketProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B0 1 qep maxSkip gMain la tL par
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.init +
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.finish ≤
          2800 * L + bits qep + 6 * bits (tL.getD 0) + 12 * bits (healEpoch tL) + 30000 ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.handle ≤
        20 * B0 + 3 * bits B0 + 16000 * L + 16 * bits qep + 10 * bits (tL.getD 0) +
          15 * bits (healEpoch tL) + bits maxSkip + 4000 * qR + 3800000 := by
  have hhk := hooksFSMultiBucketAuthC_costWBounded (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR gMain tL par la
  constructor
  · have hinit := initFSMultiBucketAuthEStateC_costW_le (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR gMain tL par
      ((.bool false) : Expr OO_cka [.unit] _)
    let Γf : List (Ty S_cka) :=
      .nat :: .prod (_root_.CryptoGames.SM.Engine.esTy mVpT mbHsT) (.opt .nat) ::
        [@fsMultiBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E, .bool]
    have hopt := optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) (Γ' := Γf) tL
    have haok := cAuthOKE3_costW_le (vpT := mVpT) B0 L
      ((_root_.CryptoGames.SM.Engine.optNatLit tL) : Expr OO_cka Γf _) .v0
      (_root_.CryptoGames.SM.Engine.esG (.fst .v1))
    have hb3 : bits (2 + 1) = 2 := rfl
    simp only [_root_.CryptoGames.SM.Engine.esG, hb3, rdsl_costW, Nat.reduceAdd] at hinit haok
    rcases box_le hinit with ⟨_, hinit_eq, hinit⟩
    rcases box_le hopt with ⟨_, hopt_eq, hopt⟩
    rcases box_le haok with ⟨_, haok_eq, haok⟩
    rdsl_costW_le [redFSAuthMultiBucketProg, mbHsLfWin, _root_.CryptoGames.SM.Engine.esAbort,
      _root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH,
      _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.senderOfE, hb3,
      hinit_eq.eq, hopt_eq.eq, haok_eq.eq]
  · let esT := _root_.CryptoGames.SM.Engine.esTy mVpT mbHsT
    let stT := @fsMultiBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E
    let qT := _root_.CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
    let hdrCtT := _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
    let psT := _root_.CryptoGames.CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
    let Γh0 : List (Ty S_cka) := .prod esT (.prod (.opt .nat) qT) :: [stT, qT]
    let trQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
    let chQ : Ty S_cka := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
    let dlQ : Ty S_cka := .prod .bool hdrCtT
    let Γ_tr0 : List (Ty S_cka) :=
      trQ :: .sum trQ chQ :: .sum (.sum trQ chQ) dlQ :: .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γh0
    let Γ_tr1 : List (Ty S_cka) := trQ :: Γ_tr0
    let Γ_tr2 : List (Ty S_cka) := _root_.CryptoGames.SM.Engine.cGsTy mVpT :: Γ_tr1
    let Γ_tr3 : List (Ty S_cka) :=
      .prod mVpT hdrCtT :: .prod (.opt (.prod mVpT hdrCtT)) mbHsT :: Γ_tr2
    let Γ_dl : List (Ty S_cka) :=
      dlQ :: .sum (.sum trQ chQ) dlQ :: .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γh0
    let Γ_ij0 : List (Ty S_cka) := dlQ :: .sum (.sum (.sum trQ chQ) dlQ) dlQ :: Γh0
    let Γ_cr : List (Ty S_cka) := .bool :: Γh0
    have hepm := cEpMgmtE3_costW_le (vpT := mVpT) B0 qep
      ((_root_.CryptoGames.SM.Engine.esG (.fst .v5)) : Expr OO_cka Γ_tr1 _)
      (.fst .v0) (_root_.CryptoGames.SM.isSomeE (.snd (.snd .v0)))
    have hvs := vSendC_costW_le
      (hooksFSMultiBucketAuthC L B0 1 qep gMain tL par la) hhk (Γ' := Γ_tr2)
      (_root_.CryptoGames.SM.Engine.esH (.fst .v6)) .v0 (.fst .v1)
      (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt .v0) (.fst .v1))
      (.fst (.snd .v1)) .none (.snd (.snd .v1))
    have hrec := cRecordE3_costW_le (vpT := mVpT) B0 L ((.v2) : Expr OO_cka Γ_tr3 _)
      (.fst .v3) (.fst .v0)
      (.pair (.pair (.fst .v3) (.pair (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsEpoch .v2) (.fst .v3))
        (.add (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsIdx .v2) (.fst .v3)) (.nat 1))))
        (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false)
    have hdl := deliverEC_bucket_costW_le
      (hooksFSMultiBucketAuthC L B0 1 qep gMain tL par la) L maxSkip tL hhk (Γ' := Γ_dl)
      (.fst .v3) .v0
    have hhh := isHonestHdrMultiBucketE_costW_le B0
      ((_root_.CryptoGames.SM.Engine.esH (.fst .v3)) :
        Expr OO_cka (.prod (.opt (_root_.CryptoGames.CKA.ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E)) esT :: Γ_ij0) _)
      (.fst (.snd .v1))
    have hij := injectEC_bucket_costW_le
      (hooksFSMultiBucketAuthC L B0 1 qep gMain tL par la) L qep tL hhk (Γ' := Γ_ij0) (.fst .v2) .v0
    have hca := cCorrAllowedE_costW_le (vpT := mVpT) B0 L
      ((_root_.CryptoGames.SM.Engine.esG (.fst .v1)) : Expr OO_cka Γ_cr _) .v0
    have hac := cAfterCorrE_costW_le (vpT := mVpT) B0 L
      ((_root_.CryptoGames.SM.Engine.esG (.fst .v3)) :
        Expr OO_cka (psT :: .prod (.opt psT) mbHsT :: Γ_cr) _) .v2
    have hrv := fsMultiBucketAuthRevealC_costW_le (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR gMain la tL
      ((_root_.CryptoGames.SM.Engine.esH (.fst .v1)) : Expr OO_cka Γ_cr _)
      (_root_.CryptoGames.SM.Engine.esG (.fst .v1)) .v0
      (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v1))) .v0)
    simp only [_root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH,
      _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsEpoch,
      _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.pGet,
      _root_.CryptoGames.SM.isSomeE, rdsl_costW, Nat.reduceAdd]
      at hepm hvs hrec hdl hhh hij hca hac hrv
    rcases box_le hepm with ⟨cepm, hepm_eq, hepm⟩
    rcases box_le hvs with ⟨cvs, hvs_eq, hvs⟩
    rcases box_le hrec with ⟨crec, hrec_eq, hrec⟩
    rcases box_le hdl with ⟨cdl, hdl_eq, hdl⟩
    rcases box_le hhh with ⟨chh, hhh_eq, hhh⟩
    rcases box_le hij with ⟨cij, hij_eq, hij⟩
    rcases box_le hca with ⟨cca, hca_eq, hca⟩
    rcases box_le hac with ⟨cac, hac_eq, hac⟩
    rcases box_le hrv with ⟨crv, hrv_eq, hrv⟩
    let K0 : ℕ := 20 * B0 + 3 * bits B0 + 16000 * L + 16 * bits qep + 10 * bits (tL.getD 0) +
      15 * bits (healEpoch tL) + bits maxSkip + 4000 * qR
    dsimp only [redFSAuthMultiBucketProg]
    refine le_trans (compCostW_bind_le _ _ 10 (K0 + 3799985) (by rdsl_costW_le)
      (le_trans (compCostW_caseSum_le _ _ _ 4 (K0 + 3799975) (by rdsl_costW_le)
        (le_trans (compCostW_caseSum_le _ _ _ 2 (K0 + 3799965) (by rdsl_costW_le)
          (le_trans (compCostW_caseSum_le _ _ _ 2 (K0 + 3799955) (by rdsl_costW_le)
            (le_trans (compCostW_caseSum_le _ _ _ 2 (K0 + 3799945) (by rdsl_costW_le) ?_ ?_)
              (by omega)) ?_)
            (by omega)) ?_)
          (by omega)) ?_)
        (by omega))) (by dsimp [K0]; omega)
    all_goals
      dsimp only [K0]
      simp only [_root_.CryptoGames.SM.Engine.esMk,
        _root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH,
        _root_.CryptoGames.SM.Engine.esAbort, _root_.CryptoGames.SM.Engine.cGsWin,
        _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsEpoch,
        _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.vpTcurNat,
        _root_.CryptoGames.SM.isSomeE, _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.pGet,
        hepm_eq.eq, hvs_eq.eq, hrec_eq.eq, hdl_eq.eq, hhh_eq.eq, hij_eq.eq, hca_eq.eq, hac_eq.eq,
        hrv_eq.eq, rdsl_costW, Nat.reduceAdd]
      generalize bits B0 = bB at *
      omega

end GenericCkaCostW

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthCostA
