/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFs -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.SessionCostedFig8.SizeWSimp

/-!
# Generic Weighted AST-Size Bound for `BucketPRNGAuth.redFSAuthMultiBucketProg`
-/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthCostB

public section

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Var Ops Iface Expr Comp bits)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM.Construction (Header healEpoch)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)
open Computational.Proofs.SessionCostedFig8.Bundles (compSizeW ckaOpS ckaSampS exprSizeW)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFs (fsMultiQueryS fsMultiQueryS_apply)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded optNatLit_sizeW
  vSendC_sizeW_le)
open Computational.Proofs.SessionCostedFig8.CostWEngine (validGuessE3_sizeW_le cEpMgmtE3_sizeW_le
  cRecordE3_sizeW_le cCorrAllowedE_sizeW_le cAfterCorrE_sizeW_le cAuthOKE3_sizeW_le
  deliverEC_bucket_sizeW_le injectEC_bucket_sizeW_le)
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

section GenericCkaSizeW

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

private theorem postLeakBucketE_sizeW_le (B0 : ℕ) (tL : Option ℕ) {vpT : Ty S_cka} {Γ'}
    (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) :
    exprSizeW (ckaOpS B0) (postLeakBucketE tL ctx) ≤
      exprSizeW (ckaOpS B0) ctx + bits (tL.getD 0) + 25 := by
  cases tL <;> rdsl_sizeW_le [postLeakBucketE, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.Engine.optNatLit, Option.getD]

private theorem validGuessBucketParAuthE_sizeW_le (B0 : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (tE : Expr OO_cka Γ' .nat) :
    exprSizeW (ckaOpS B0) (validGuessBucketParAuthE 1 tL par tE) ≤
      8 * exprSizeW (ckaOpS B0) tE + 4 * bits (tL.getD 0) + 120 := by
  cases tL <;> cases par <;> rdsl_sizeW_le [validGuessBucketParAuthE,
    _root_.CryptoGames.SM.validGuessE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.receiverOfE,
    _root_.CryptoGames.SM.senderOfE, _root_.CryptoGames.SM.Engine.optNatLit, Option.getD]

private theorem pbaTableLookupE_sizeW_le (B0 L : ℕ) {Γ'}
    (tblE : Expr OO_cka Γ' (.list (@Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.pbaTableEntryTy
      KC Γ CCoins T I KR RSt K SS RS M E)))
    (ikE : Expr OO_cka Γ' (.base .i)) :
    exprSizeW (ckaOpS B0) (pbaTableLookupE L tblE ikE) ≤
      exprSizeW (ckaOpS B0) tblE + exprSizeW (ckaOpS B0) ikE + bits L + 400 := by
  rdsl_sizeW_le [pbaTableLookupE, ckaOpS]

private theorem lookupMultiBucketFC_sizeW_le (B0 L qep qR : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (lookupMultiBucketFC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L hE tE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        bits L + 600 := by
  let Γ0 := Ty.prod mbHsT (.prod .nat (.base .i)) :: Γ'
  have hlk := pbaTableLookupE_sizeW_le B0 L
    ((.tget (mbHsTableTbl (.fst .v0)) (.fst (.snd .v0))) : Expr OO_cka Γ0 _) (.snd (.snd .v0))
  simp only [mbHsTableTbl, rdsl_sizeW, Nat.reduceAdd] at hlk
  rdsl_sizeW_le [lookupMultiBucketFC, mbHsSetTableAt, mbHsMk, mbHsCache, mbHsTableTbl,
    mbHsSessionsTbl, mbHsBook, mbHsLfWin, ckaSampS]

private theorem regSessMultiBucketE_sizeW_le (B0 L : ℕ) (gMain : Bool) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    exprSizeW (ckaOpS B0) (regSessMultiBucketE L gMain tL hE tE ikE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE) +
        6 * bits L + 2 * bits (healEpoch tL) + 2500 := by
  cases gMain <;> rdsl_sizeW_le [regSessMultiBucketE, sessionsMemBucketE, sessionsIdxOfBucketE,
    sessionsLenBucketE, sessionsAppendOneBucketE, mbHsSetSessionsAt, mbHsMk, mbHsCache,
    mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin, _root_.CryptoGames.SM.orE,
    ckaOpS, Bool.false_eq_true, ↓reduceIte]

private theorem regSessOptMultiBucketE_sizeW_le (B0 L : ℕ) (gMain : Bool) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsT) (tE : Expr OO_cka Γ' .nat)
    (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    exprSizeW (ckaOpS B0) (regSessOptMultiBucketE L gMain tL hE tE sidE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) sidE) +
        12 * bits L + 4 * bits (healEpoch tL) + 5200 := by
  let Γ0 : List (Ty S_cka) := .base .i :: .prod mbHsT (.prod .nat (.opt (.base .i))) :: Γ'
  have hreg := regSessMultiBucketE_sizeW_le B0 L gMain tL
    ((.fst .v1) : Expr OO_cka Γ0 _) (.fst (.snd .v1)) .v0
  simp only [rdsl_sizeW, Nat.reduceAdd] at hreg
  rdsl_sizeW_le [regSessOptMultiBucketE]

private theorem rootFSMultiBucketAuthC_sizeW_le (B0 L qep qR : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (hE : Expr OO_cka Γ' mbHsT) (tE : Expr OO_cka Γ' .nat) (plE : Expr OO_cka Γ' .bool)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (rootFSMultiBucketAuthC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L 1 qep tL par hE tE plE ikE σE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) plE +
        exprSizeW (ckaOpS B0) ikE + exprSizeW (ckaOpS B0) σE +
        2 * bits L + 3 * bits qep + 4 * bits (tL.getD 0) + 3 * bits (healEpoch tL) + 5000 := by
  have hbq1 := bits_succ_le qep
  let Γ0 := Ty.prod mbHsT (.prod .nat (.prod .bool (.prod (.base .i) (.base .sig)))) :: Γ'
  have hvg := validGuessBucketParAuthE_sizeW_le B0 tL par ((.fst (.snd .v0)) : Expr OO_cka Γ0 _)
  have hlk := lookupMultiBucketFC_sizeW_le (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR
    ((.fst .v0) : Expr OO_cka Γ0 _) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0))))
  simp only [rdsl_sizeW, Nat.reduceAdd] at hvg hlk
  rdsl_sizeW_le [rootFSMultiBucketAuthC, _root_.CryptoGames.SM.orE, ckaOpS, ckaSampS]

private theorem fsTransFindBucketE_sizeW_le (B0 L : ℕ) {Γ'}
    (trE : Expr OO_cka Γ' (.list (@Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.fsMultiBucketTransEntryTy
      KC Γ CCoins T I KR RSt K SS RS M E)))
    (hcE : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    exprSizeW (ckaOpS B0) (fsTransFindBucketE L trE hcE) ≤
      exprSizeW (ckaOpS B0) trE + exprSizeW (ckaOpS B0) hcE + bits L + 1000 := by
  rdsl_sizeW_le [fsTransFindBucketE, _root_.CryptoGames.SM.Engine.hdrCtEqE,
    _root_.CryptoGames.SM.Engine.optTEqE, ckaOpS]

private theorem fsTransFilterBucketE_sizeW_le (B0 L : ℕ) {Γ'}
    (trE : Expr OO_cka Γ' (.list (@Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.fsMultiBucketTransEntryTy
      KC Γ CCoins T I KR RSt K SS RS M E))) (dropE : Expr OO_cka Γ' .nat) :
    exprSizeW (ckaOpS B0) (fsTransFilterBucketE L trE dropE) ≤
      exprSizeW (ckaOpS B0) trE + exprSizeW (ckaOpS B0) dropE + bits L + 100 := by
  rdsl_sizeW_le [fsTransFilterBucketE]

private theorem rangeListBucketC_sizeW_le (B0 L qep qR : ℕ) {Γ' : List (Ty S_cka)} :
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (rangeListBucketC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L (Γ' := Γ')) ≤ bits L + 30 := by
  rdsl_sizeW_le [rangeListBucketC]

private theorem anyExtMultiBucketVRE_sizeW_le (B0 L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO_cka Γ' (.list .nat)) :
    exprSizeW (ckaOpS B0) (anyExtMultiBucketVRE L vRE rngE) ≤
      exprSizeW (ckaOpS B0) vRE + exprSizeW (ckaOpS B0) rngE + bits L + 100 := by
  rdsl_sizeW_le [anyExtMultiBucketVRE, isExtMultiBucketEntryE]

private theorem unliftMultiBucketVRE_sizeW_le (B0 L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO_cka Γ' (.list .nat)) :
    exprSizeW (ckaOpS B0) (unliftMultiBucketVRE L vRE rngE) ≤
      exprSizeW (ckaOpS B0) vRE + exprSizeW (ckaOpS B0) rngE + bits L + 150 := by
  rdsl_sizeW_le [unliftMultiBucketVRE, unliftMultiBucketEntryE]

private theorem fsMultiBucketAuthRevealC_sizeW_le (B0 L qep qR : ℕ) (gMain la : Bool)
    (tL : Option ℕ) {Γ'} (hE : Expr OO_cka Γ' mbHsT)
    (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpT))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpT) :
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (fsMultiBucketAuthRevealC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L gMain la tL hE ctxE pE vpE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) vpE +
        16 * bits (qep + qR + B0 + 1) + 3 * bits L + 2 * bits (healEpoch tL) + 17000 := by
  let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT) mVpT)
  let Γ0 : List (Ty S_cka) :=
    .opt (.base .ss) :: .prod (.opt (.opt (.base .ss))) mbHsT :: tupT :: Γ'
  let Γ1 : List (Ty S_cka) := .list .nat :: Γ0
  have hrng := rangeListBucketC_sizeW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR (Γ' := Γ0)
  have hany := anyExtMultiBucketVRE_sizeW_le B0 L
    ((_root_.CryptoGames.SM.Engine.vpVR (.snd (.snd .v3))) : Expr OO_cka Γ1 _) .v0
  have hunl := unliftMultiBucketVRE_sizeW_le B0 L
    ((_root_.CryptoGames.SM.Engine.vpVR (.snd (.snd .v3))) : Expr OO_cka Γ1 _) .v0
  simp only [_root_.CryptoGames.SM.Engine.vpVR, rdsl_sizeW, Nat.reduceAdd] at hany hunl
  rdsl_sizeW_le [fsMultiBucketAuthRevealC, _root_.CryptoGames.SM.Engine.vpTcurNat,
    _root_.CryptoGames.SM.Engine.vpVS, _root_.CryptoGames.SM.Engine.vpVR,
    _root_.CryptoGames.SM.Engine.vpΓ, _root_.CryptoGames.SM.Engine.vpRoot,
    _root_.CryptoGames.SM.Engine.vpId, _root_.CryptoGames.SM.Engine.vpTcur,
    _root_.CryptoGames.SM.Engine.realPartyE, _root_.CryptoGames.SM.Engine.vpMk,
    _root_.CryptoGames.SM.Engine.cGsEpoch, _root_.CryptoGames.SM.maxN,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.orE,
    mbHsGetBookAt, mbHsSetBookAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
    mbHsLfWin, fsMultiQueryS_apply]

private theorem hooksFSMultiBucketAuthC_sr_sizeBounded (B0 L qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) :
    HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      { hooksFSMultiBucketAuthC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
          (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
          (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
          (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
          (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B0 1 qep gMain tL par la with
        startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h)
        reveal := fun h _ _ _ => .ret (.pair .none h) }
      (24 * bits L + 4 * bits qep + 16 * bits (tL.getD 0) + 18 * bits (healEpoch tL) + 20000)
      (48 * bits (qep + qR + B0 + 1) + 39000)
      (48 * bits (qep + qR + B0 + 1) + 5 * bits B0 + 5 * bits L + 45000) := by
  refine ⟨fun _ _ _ _ _ _ _ => by rdsl_sizeW_le, ?_, ?_, ?_,
    fun _ _ _ _ _ => by rdsl_sizeW_le [hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC],
    fun _ _ _ _ => by rdsl_sizeW_le⟩
  · intro Γ' hE ctxE pE tE γE σE tnE
    have hbq1 := bits_succ_le qep
    let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT)
        (.prod .nat (.prod (.base .γ) (.prod (.base .sig) (.base .t)))))
    let Γ0 : List (Ty S_cka) := tupT :: Γ'
    let Γ1 : List (Ty S_cka) := .prod (.base .k) mbHsT :: Γ0
    have hpl := postLeakBucketE_sizeW_le B0 tL (vpT := mVpT) ((.fst (.snd .v0)) : Expr OO_cka Γ0 _)
    have hvg3 := validGuessE3_sizeW_le B0 tL ((.fst (.snd (.snd .v0))) : Expr OO_cka Γ0 _)
    have hvgP := validGuessBucketParAuthE_sizeW_le B0 tL par ((.fst (.snd (.snd .v0))) : Expr OO_cka Γ0 _)
    have hlk := lookupMultiBucketFC_sizeW_le (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR
      ((.fst .v0) : Expr OO_cka Γ0 _) (.fst (.snd (.snd .v0)))
      (.snd (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.ckaReceive
        (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))))
    have hreg := regSessMultiBucketE_sizeW_le B0 L false tL
      ((.snd .v0) : Expr OO_cka Γ1 _) (.fst (.snd (.snd .v1)))
      (.snd (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.ckaReceive
        (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))))
    simp only [ckaOpS, rdsl_sizeW, Nat.reduceAdd] at hpl hvg3 hvgP hlk hreg
    rdsl_sizeW_le [hooksFSMultiBucketAuthC, fsMultiBucketAuthStartRecvC, mbHsCache, ckaOpS]
  · intro Γ' hE ctxE pE tE ssvE hdrE mE pairE
    rdsl_sizeW_le [hooksFSMultiBucketAuthC, fsMultiBucketAuthFsSendC,
      _root_.CryptoGames.SM.Engine.cSafeChE, _root_.CryptoGames.SM.healedByE,
      _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet,
      _root_.CryptoGames.SM.Engine.cGsTL, _root_.CryptoGames.SM.Engine.cGsEpoch,
      mbHsGetBookAt, mbHsSetBookAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
      mbHsLfWin, ckaOpS, fsMultiQueryS_apply]
  · intro Γ' hE ctxE pE tE rsvE hdrE eE recE
    let hdrT := _root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
    let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT)
        (.prod .nat (.prod (.sum (.base .rs) .nat) (.prod hdrT
          (.prod (.base .ct) (.opt _root_.CryptoGames.SM.Engine.cRecTy))))))
    let rrT : Ty S_cka := .sum .unit (.prod .nat (.opt (.base .msg)))
    let Γ_inr : List (Ty S_cka) := .nat :: tupT :: Γ'
    let Γ_ok : List (Ty S_cka) := .prod .bool mbHsT :: Γ_inr
    let Γ_res : List (Ty S_cka) := .prod .nat (.opt (.base .msg)) :: rrT :: .opt rrT :: Γ_ok
    have htf0 := fsTransFindBucketE_sizeW_le B0 L
      ((.snd (.snd (mbHsGetBookAt (.fst .v1) .v0))) : Expr OO_cka Γ_inr _)
      (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))
    have htf_ok := fsTransFindBucketE_sizeW_le B0 L
      ((.snd (.snd (mbHsGetBookAt (.fst .v2) .v1))) : Expr OO_cka Γ_ok _)
      (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))
    have htf1 := fsTransFindBucketE_sizeW_le B0 L
      ((.snd (.snd (mbHsGetBookAt (.fst .v5) .v4))) : Expr OO_cka Γ_res _)
      (.pair (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))
    have htflt := fsTransFilterBucketE_sizeW_le B0 L
      ((.snd (.snd (mbHsGetBookAt (.snd .v3) .v4))) : Expr OO_cka Γ_res _)
      (.caseOpt (fsTransFindBucketE L (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
        (.pair (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
        (.fst .v0) (.fst .v0))
    simp only [mbHsGetBookAt, mbHsBook, rdsl_sizeW, Nat.reduceAdd] at htf0 htf_ok htf1 htflt
    simp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthFsRecvC,
      _root_.CryptoGames.SM.Engine.cRecMsg, _root_.CryptoGames.SM.healedByE,
      _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet,
      _root_.CryptoGames.SM.Engine.cGsTL, _root_.CryptoGames.SM.Engine.cGsEpoch,
      mbHsGetBookAt, mbHsSetBookAt, mbHsSetLfWin, mbHsMk, mbHsCache, mbHsTableTbl,
      mbHsSessionsTbl, mbHsBook, mbHsLfWin, ckaOpS, fsMultiQueryS_apply,
      rdsl_sizeW, Nat.reduceAdd]
    generalize bits B0 = bB at *
    omega

private theorem hooksFSMultiBucketAuthC_sizeBounded (B0 L qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) :
    HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (hooksFSMultiBucketAuthC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B0 1 qep gMain tL par la)
      (16 * bits (qep + qR + B0 + 1) + 90 * bits L + 4 * bits qep + 16 * bits (tL.getD 0) +
        35 * bits (healEpoch tL) + 50000)
      (48 * bits (qep + qR + B0 + 1) + 39000)
      (48 * bits (qep + qR + B0 + 1) + 5 * bits B0 + 5 * bits L + 45000) := by
  have hsr := hooksFSMultiBucketAuthC_sr_sizeBounded (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR gMain tL par la
  refine ⟨?_, fun hE ctxE pE tE γE σE tnE => (hsr.startRecv_le hE ctxE pE tE γE σE tnE).trans (by omega),
    hsr.fsSend_le, hsr.fsRecv_le,
    fun hE ctxE pE oldE newE => (hsr.commit_le hE ctxE pE oldE newE).trans (by omega),
    fun hE ctxE pE vpE => (fsMultiBucketAuthRevealC_sizeW_le B0 L qep qR gMain la tL hE ctxE pE vpE).trans (by omega)⟩
  intro Γ' hE ctxE pE tE γE σE rE
  let tupT : Ty S_cka := .prod mbHsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy mVpT)
      (.prod .nat (.prod (.base .γ) (.prod (.base .sig) (.opt (.base .ccoins))))))
  let Γ0 : List (Ty S_cka) := .base .ccoins :: tupT :: Γ'
  let Γ1 : List (Ty S_cka) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mbHsT :: Γ0
  have hpl := postLeakBucketE_sizeW_le B0 tL (vpT := mVpT) ((.fst (.snd .v1)) : Expr OO_cka Γ0 _)
  have hrt := rootFSMultiBucketAuthC_sizeW_le (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR tL par
    ((.fst .v1) : Expr OO_cka Γ0 _) (.fst (.snd (.snd .v1))) (postLeakBucketE tL (.fst (.snd .v1)))
    (.snd (.snd (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.ckaSend
      (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)))) (.fst (.snd (.snd (.snd (.snd .v1)))))
  have hreg := regSessOptMultiBucketE_sizeW_le B0 L gMain tL
    ((.snd .v0) : Expr OO_cka Γ1 _) (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0)))
  simp only [ckaOpS, rdsl_sizeW, Nat.reduceAdd] at hpl hrt hreg
  rdsl_sizeW_le [hooksFSMultiBucketAuthC, fsMultiBucketAuthStartSendC, mbHsSetCache, mbHsMk,
    mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin, ckaOpS, ckaSampS]

private theorem initFSMultiBucketAuthEStateC_sizeW_le (B0 L qep qR : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par : Bool) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (initFSMultiBucketAuthEStateC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L 1 qep gMain tL par bE) ≤
      exprSizeW (ckaOpS B0) bE +
        65 * bits L + 4 * bits qep + 6 * bits (tL.getD 0) + 25 * bits (healEpoch tL) + 40000 := by
  let Γ0 : List (Ty S_cka) := .base .kc :: .base .kr :: .bool :: Γ'
  let Γ1 : List (Ty S_cka) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mbHsT :: Γ0
  have hrt := rootFSMultiBucketAuthC_sizeW_le (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR tL par
    (mbHsEmptyE : Expr OO_cka Γ0 _) (.nat 0) (.bool false)
    (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.lamI .unit)
    (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.prngInit .v1)
  have hreg := regSessOptMultiBucketE_sizeW_le B0 L true tL
    ((.snd .v0) : Expr OO_cka Γ1 _) (.nat 0) (.snd (.snd (.fst .v0)))
  simp only [mbHsEmptyE, mbHsMk, ckaOpS, rdsl_sizeW, Nat.reduceAdd] at hrt hreg
  cases gMain <;> rdsl_sizeW_le [initFSMultiBucketAuthEStateC, _root_.CryptoGames.SM.Engine.mkPartiesE,
    _root_.CryptoGames.SM.Engine.cGsInitE, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.vpMk,
    mbHsEmptyE, mbHsMk, ↓reduceIte, Bool.false_eq_true, ckaOpS, ckaSampS]

/-- Generic weighted AST-size bound for `redFSAuthMultiBucketProg`. -/
theorem redFSAuthMultiBucketProg_generic_sizeW_le
    (B0 L qep qR maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := redFSAuthMultiBucketProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B0 1 qep maxSkip gMain la tL par
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.finish ≤
        280 * bits (qep + qR + B0 + 1) + 12 * bits B0 + 290 * bits L + 45 * bits qep +
          130 * bits (tL.getD 0) + 140 * bits (healEpoch tL) + 10 * bits maxSkip + 410000 := by
  intro R
  let Ho := 16 * bits (qep + qR + B0 + 1) + 90 * bits L + 4 * bits qep + 16 * bits (tL.getD 0) +
    35 * bits (healEpoch tL) + 50000
  let Ho_sr := 24 * bits L + 4 * bits qep + 16 * bits (tL.getD 0) + 18 * bits (healEpoch tL) + 20000
  let Ho_cm := 10
  let Hs := 48 * bits (qep + qR + B0 + 1) + 39000
  let Hr := 48 * bits (qep + qR + B0 + 1) + 5 * bits B0 + 5 * bits L + 45000
  have hhk := hooksFSMultiBucketAuthC_sizeBounded (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR gMain tL par la
  have hhk_sr := hooksFSMultiBucketAuthC_sr_sizeBounded (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR gMain tL par la
  have hhk_cm : HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      { hooksFSMultiBucketAuthC L B0 1 qep gMain tL par la with
        startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
        startRecv := fun h _ _ _ _ _ _ => .ret (.pair .none h),
        reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_cm Hs Hr :=
    ⟨fun _ _ _ _ _ _ _ => by rdsl_sizeW_le, fun _ _ _ _ _ _ _ => by rdsl_sizeW_le,
      hhk_sr.fsSend_le, hhk_sr.fsRecv_le,
      fun _ _ _ _ _ => by rdsl_sizeW_le [hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC],
      fun _ _ _ _ => by rdsl_sizeW_le⟩
  have hIF :
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.init +
        compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.finish ≤
        78 * bits L + 4 * bits qep + 15 * bits (tL.getD 0) + 25 * bits (healEpoch tL) + 42000 := by
    have hinit := initFSMultiBucketAuthEStateC_sizeW_le (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR gMain tL par
      ((.bool false) : Expr OO_cka [.unit] _)
    let Γf : List (Ty S_cka) :=
      .nat :: .prod (_root_.CryptoGames.SM.Engine.esTy mVpT mbHsT) (.opt .nat) ::
        [@fsMultiBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E, .bool]
    have haok := cAuthOKE3_sizeW_le (vpT := mVpT) B0 L
      ((_root_.CryptoGames.SM.Engine.optNatLit tL) : Expr OO_cka Γf _) .v0
      (_root_.CryptoGames.SM.Engine.esG (.fst .v1))
    simp only [_root_.CryptoGames.SM.Engine.esG, optNatLit_sizeW, rdsl_sizeW, Nat.reduceAdd]
      at hinit haok
    simp only [R, redFSAuthMultiBucketProg, mbHsLfWin, _root_.CryptoGames.SM.Engine.esAbort,
      _root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH,
      _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.senderOfE,
      rdsl_sizeW, Nat.reduceAdd]
    (try split_ifs at haok) <;> omega
  have hH :
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.handle ≤
        190 * bits (qep + qR + B0 + 1) + 10 * bits B0 + 210 * bits L + 25 * bits qep +
          60 * bits (tL.getD 0) + 80 * bits (healEpoch tL) + 10 * bits maxSkip + 315000 := by
    let esT := _root_.CryptoGames.SM.Engine.esTy mVpT mbHsT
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
    have hepm := cEpMgmtE3_sizeW_le (vpT := mVpT) B0 qep
      ((_root_.CryptoGames.SM.Engine.esG (.fst .v5)) : Expr OO_cka Γ_tr1 _)
      (.fst .v0) (_root_.CryptoGames.SM.isSomeE (.snd (.snd .v0)))
    have hvs := vSendC_sizeW_le
      (hooksFSMultiBucketAuthC L B0 1 qep gMain tL par la) Ho Hs Hr hhk (Γ' := Γ_tr2)
      (_root_.CryptoGames.SM.Engine.esH (.fst .v6)) .v0 (.fst .v1)
      (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt .v0) (.fst .v1))
      (.fst (.snd .v1)) .none (.snd (.snd .v1))
    have hrec := cRecordE3_sizeW_le (vpT := mVpT) B0 L ((.v2) : Expr OO_cka Γ_tr3 _)
      (.fst .v3) (.fst .v0)
      (.pair (.pair (.fst .v3) (.pair (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsEpoch .v2) (.fst .v3))
        (.add (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsIdx .v2) (.fst .v3)) (.nat 1))))
        (.pair (.fst (.snd .v3)) (.snd .v0))) (.bool false)
    have hdl := deliverEC_bucket_sizeW_le
      (hooksFSMultiBucketAuthC L B0 1 qep gMain tL par la) Ho_sr Ho_cm Hs Hr L maxSkip tL
      hhk_sr hhk_cm (Γ' := Γ_dl) (.fst .v3) .v0
    have hij := injectEC_bucket_sizeW_le
      (hooksFSMultiBucketAuthC L B0 1 qep gMain tL par la) Ho_sr Ho_cm Hs Hr L qep tL
      hhk_sr hhk_cm (Γ' := Γ_ij0) (.fst .v2) .v0
    have hca := cCorrAllowedE_sizeW_le (vpT := mVpT) B0 L
      ((_root_.CryptoGames.SM.Engine.esG (.fst .v1)) : Expr OO_cka Γ_cr _) .v0
    have hac := cAfterCorrE_sizeW_le (vpT := mVpT) B0 L
      ((_root_.CryptoGames.SM.Engine.esG (.fst .v3)) :
        Expr OO_cka (psT :: .prod (.opt psT) mbHsT :: Γ_cr) _) .v2
    have hrv := fsMultiBucketAuthRevealC_sizeW_le (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) B0 L qep qR gMain la tL
      ((_root_.CryptoGames.SM.Engine.esH (.fst .v1)) : Expr OO_cka Γ_cr _)
      (_root_.CryptoGames.SM.Engine.esG (.fst .v1)) .v0
      (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v1))) .v0)
    simp only [Ho, Ho_sr, Ho_cm, Hs, Hr, _root_.CryptoGames.SM.Engine.esG,
      _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.cGsSt,
      _root_.CryptoGames.SM.Engine.cGsEpoch, _root_.CryptoGames.SM.Engine.cGsIdx,
      _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.isSomeE, rdsl_sizeW, Nat.reduceAdd]
      at hepm hvs hrec hdl hij hca hac hrv
    simp only [R, redFSAuthMultiBucketProg, isHonestHdrMultiBucketE, mbHsCache, ckaOpS,
      _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.esG,
      _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.esAbort,
      _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsSt,
      _root_.CryptoGames.SM.Engine.cGsEpoch, _root_.CryptoGames.SM.Engine.cGsIdx,
      _root_.CryptoGames.SM.Engine.vpTcurNat, _root_.CryptoGames.SM.isSomeE,
      _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.pGet, rdsl_sizeW, Nat.reduceAdd]
    generalize bits (qep + qR + B0 + 1) = bQ at *
    generalize bits B0 = bB at *
    generalize bits L = bL at *
    generalize bits qep = bq at *
    generalize bits (tL.getD 0) = bTL at *
    generalize bits (healEpoch tL) = bTH at *
    generalize bits maxSkip = bSk at *
    omega
  dsimp only
  omega

end GenericCkaSizeW

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthCostB
