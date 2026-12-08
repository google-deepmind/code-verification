/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds  -- proof-setup: allow-public-import ckaOpS/exprSizeW/cAuthOKE_any_cost_le in exported bounds
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFs  -- proof-setup: allow-public-import multi-FS interfaces in exported bounds
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import bucket multi-FS init/finish expressions in exported bounds
public import Computational.Proofs.ReductionDsl.Fig8ExcessCosts  -- proof-setup: allow-public-import compExcessUB/exprExcessUB/ckaOpC/ckaSampC in exported bounds
public import Computational.Proofs.SessionCostedFig8.ProgSizeBounds  -- proof-setup: allow-public-import exprSizeW/compSizeW/bits_* in exported bounds
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SessionCostedFig8.BundlesAuxSize
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.GameHop.ReductionDsl.CostUB

/-!
# `init` / `finish` static cost and excess bounds for Multi-FS `DeliverForge` (`OuterDFSimHCostFs`)

Internal helper module supporting `Session/OuterDFSimHCost`: exposes non-private copies of the
`init` and `finish` cost/excess bounds from `DFProgFsStage2Bounds` without editing existing files.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp ckaOps ckaSamplers ckaSig)
open CryptoGames.PRFPRNG (FSHdrTag prngOps prngSamplers)
open CryptoGames.SM (boolEq healedByE leN ltOptE maxN optNatEqE orE receiverOfE senderOfE validGuessE)
open CryptoGames.SM.Construction (Header Mode finishFSMultiE fsMultiDFBucketEsTy
  fsMultiDFBucketHsBook fsMultiDFBucketHsCache fsMultiDFBucketHsEmptyE fsMultiDFBucketHsLfWin
  fsMultiDFBucketHsMk fsMultiDFBucketHsSessionsTbl fsMultiDFBucketHsSetSessionsAt
  fsMultiDFBucketHsSetTableAt fsMultiDFBucketHsTableTbl fsMultiDFBucketHsTy fsMultiDFVpTy
  fsMultiEsTy fsMultiHsBook fsMultiHsCache fsMultiHsEmptyE fsMultiHsLfWin fsMultiHsMk
  fsMultiHsSessions fsMultiHsSetSessions fsMultiHsSetTable fsMultiHsTable fsMultiHsTy fsMultiVpTy
  fsTableEntryTy fsaeadMultiHeaderAdDFIface fsaeadMultiHeaderAdIface healEpoch
  initFSMultiDFBucketPaperEStateC initFSMultiEStateC lookupMultiDFBucketFC lookupMultiFC
  redFSAuthDFPaperMultiBucketProgGen regSessMultiDFBucketE regSessMultiE regSessOptMultiDFBucketE
  regSessOptMultiE rootFSMultiC rootFSMultiDFBucketPaperC sessionsAppendOneE sessionsIdxOfE
  sessionsLenE sessionsMemE tableLookupE validGuessBucketParPaperE)
open CryptoGames.SM.Engine (Policy authOutE cAuthOKE cCanonE cGsCorrs cGsInitE cGsLeaks cGsMk
  cGsWin esAbort esG esH esMk mkPartiesE optNatLit vpMk)
open ReductionDsl (Comp Env Expr GameCodec Iface Ops Sig Ty Var bits bits_le_succ bits_mono)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpS ckaSampS compSizeW exprSizeW)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (bits_zero bits_one bits_two
  bits_three bits_four pureEngineExprs_sizeW_le
  compSizeW_ret compSizeW_bind compSizeW_ite compSizeW_caseOpt compSizeW_sample
  exprSizeW_v0 exprSizeW_v1 exprSizeW_v2 exprSizeW_v3 exprSizeW_v4 exprSizeW_v5 exprSizeW_var
  exprSizeW_unit exprSizeW_bool exprSizeW_nat exprSizeW_none exprSizeW_nil exprSizeW_add
  exprSizeW_sub exprSizeW_modK exprSizeW_mulK exprSizeW_lt exprSizeW_eqN exprSizeW_not exprSizeW_and
  exprSizeW_ite exprSizeW_pair exprSizeW_fst exprSizeW_snd exprSizeW_inl exprSizeW_inr
  exprSizeW_some exprSizeW_cons exprSizeW_caseOpt exprSizeW_letE exprSizeW_op
  exprSizeW_anyB exprSizeW_findB exprSizeW_foldrB exprSizeW_tconst exprSizeW_tget
  exprSizeW_tset)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (cAuthOKE_any_cost_le)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (authOutE_cost_le esAbort_cost esG_cost
  esH_cost v0_cost v1_cost v2_cost v3_cost v4_cost v5_cost)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC compExcessUB
  exprExcessUB optNatLit_excessUB pureEngineExprs_excessUB
  compExcessUB_ret compExcessUB_bind compExcessUB_ite compExcessUB_caseOpt compExcessUB_sample
  exprExcessUB_v0 exprExcessUB_v1 exprExcessUB_v2 exprExcessUB_v3 exprExcessUB_var
  exprExcessUB_unit exprExcessUB_bool exprExcessUB_nat exprExcessUB_none exprExcessUB_nil
  exprExcessUB_add exprExcessUB_sub exprExcessUB_modK exprExcessUB_mulK exprExcessUB_lt
  exprExcessUB_eqN exprExcessUB_not exprExcessUB_and exprExcessUB_ite exprExcessUB_pair
  exprExcessUB_fst exprExcessUB_snd exprExcessUB_inl exprExcessUB_inr exprExcessUB_some
  exprExcessUB_cons exprExcessUB_caseOpt exprExcessUB_letE exprExcessUB_op exprExcessUB_anyB
  exprExcessUB_findB exprExcessUB_foldrB exprExcessUB_tconst exprExcessUB_tget exprExcessUB_tset)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHCostFs

section MultiInitFinish

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ}
  {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt}
  {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS}
  {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool}
  {eqI : I → I → Bool}
  {eqM : M → M → Bool}
  {eqE : E → E → Bool}
  {lam : I}
  {defaultE : E}
  {sampKR : ProbComp KR}
  {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I}
  {sampK : ProbComp K}

local notation "S_cka" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "mHsTy" => fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" => fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mEsTy" => fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => fsMultiDFBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbVpTy" => fsMultiDFVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbEsTy" => fsMultiDFBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E

local notation "tableLookupE'" =>
  tableLookupE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
local notation "lookupMultiFC'" =>
  lookupMultiFC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)
local notation "regSessMultiE'" =>
  regSessMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
local notation "regSessOptMultiE'" =>
  regSessOptMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
local notation "rootFSMultiC'" =>
  rootFSMultiC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)
local notation "initFSMultiEStateC'" =>
  initFSMultiEStateC (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
local notation "finishFSMultiE'" =>
  finishFSMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
local notation "lookupMultiDFBucketFC'" =>
  lookupMultiDFBucketFC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)
local notation "regSessMultiDFBucketE'" =>
  regSessMultiDFBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
local notation "regSessOptMultiDFBucketE'" =>
  regSessOptMultiDFBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
local notation "rootFSMultiDFBucketPaperC'" =>
  rootFSMultiDFBucketPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)
local notation "initFSMultiDFBucketPaperEStateC'" =>
  initFSMultiDFBucketPaperEStateC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

set_option linter.unusedSimpArgs false in
private theorem tableLookupE_bounds (B0 L : ℕ) {Γ'}
    (tblE : Expr OO_cka Γ' (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (ikE : Expr OO_cka Γ' (.base .i)) :
    (tableLookupE' L tblE ikE).cost ≤ tblE.cost + ikE.cost + 30 * L + 20 ∧
    exprExcessUB (ckaOpC B0) (tableLookupE' L tblE ikE) ≤
      exprExcessUB (ckaOpC B0) tblE + exprExcessUB (ckaOpC B0) ikE + 10 * L ∧
    exprSizeW (ckaOpS B0) (tableLookupE' L tblE ikE) ≤
      exprSizeW (ckaOpS B0) tblE + exprSizeW (ckaOpS B0) ikE + bits L + 400 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [tableLookupE, prngOps, ckaOps, Expr.cost, v0_cost, v1_cost, v2_cost,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]; omega
  · simp only [tableLookupE, ckaOpC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
      exprExcessUB_var, exprExcessUB_none, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst,
      exprExcessUB_snd, exprExcessUB_some, exprExcessUB_letE, exprExcessUB_op, exprExcessUB_foldrB,
      Nat.reduceAdd]; omega
  · simp only [tableLookupE, ckaOpS, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_var,
      exprSizeW_none, exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_some,
      exprSizeW_letE, exprSizeW_op, exprSizeW_foldrB, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem lookupMultiFC_bounds (B0 L : ℕ) {qC : FSHdrTag → ℕ} {qS : FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ikE : Expr OO_cka Γ' (.base .i)) :
    (lookupMultiFC' L hE ikE).cost ≤ hE.cost + ikE.cost + 30 * L + 80 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC (lookupMultiFC' L hE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ikE + 10 * L + 210 ∧
    compSizeW (ckaOpS B0) ckaSampS qS (lookupMultiFC' L hE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ikE + bits L + 800 := by
  let Γ0 : List (Ty S_cka) := .prod mHsTy (.base .i) :: Γ'
  have ⟨htlC, htlE, htlS⟩ := tableLookupE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L (Γ' := Γ0) (fsMultiHsTable (.fst .v0)) (.snd .v0)
  refine ⟨?_, ?_, ?_⟩
  · simp only [fsMultiHsTable, Expr.cost, v0_cost, Nat.reduceAdd] at htlC
    simp only [lookupMultiFC, fsMultiHsSetTable, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
      fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin, fsaeadMultiHeaderAdIface, prngSamplers,
      ckaSamplers, Comp.cost, Expr.cost, v0_cost, v1_cost, Nat.max_def, Nat.reduceLeDiff,
      ↓reduceIte, Nat.reduceAdd]; omega
  · simp only [fsMultiHsTable, exprExcessUB_v0, exprExcessUB_fst, exprExcessUB_snd,
      Nat.reduceAdd] at htlE
    simp only [lookupMultiFC, fsMultiHsSetTable, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
      fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin, ckaSampC, exprExcessUB_v0, exprExcessUB_v1,
      exprExcessUB_unit, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_cons,
      compExcessUB_ret, compExcessUB_bind, compExcessUB_caseOpt, compExcessUB_sample,
      Nat.reduceAdd]; omega
  · simp only [fsMultiHsTable, exprSizeW_v0, exprSizeW_fst, exprSizeW_snd, Nat.reduceAdd] at htlS
    simp only [lookupMultiFC, fsMultiHsSetTable, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
      fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin, ckaSampS, exprSizeW_v0, exprSizeW_v1,
      exprSizeW_unit, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_cons, compSizeW_ret,
      compSizeW_bind, compSizeW_caseOpt, compSizeW_sample, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem regSessMultiE_bounds (B0 L : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ikE : Expr OO_cka Γ' (.base .i)) :
    (regSessMultiE' L hE ikE).cost ≤ hE.cost + ikE.cost + 90 * L + 120 ∧
    exprExcessUB (ckaOpC B0) (regSessMultiE' L hE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ikE + 20 * L ∧
    exprSizeW (ckaOpS B0) (regSessMultiE' L hE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ikE + 4 * bits L + 900 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [regSessMultiE, sessionsMemE, sessionsIdxOfE, sessionsLenE, sessionsAppendOneE,
      fsMultiHsSessions, fsMultiHsSetSessions, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
      fsMultiHsBook, fsMultiHsLfWin, orE, prngOps, ckaOps, Expr.cost, v0_cost, v1_cost, v2_cost,
      bits_zero, bits_one, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [regSessMultiE, sessionsMemE, sessionsIdxOfE, sessionsLenE, sessionsAppendOneE,
      fsMultiHsSessions, fsMultiHsSetSessions, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
      fsMultiHsBook, fsMultiHsLfWin, orE, ckaOpC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
      exprExcessUB_var, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_nil, exprExcessUB_add,
      exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_cons,
      exprExcessUB_letE, exprExcessUB_op, exprExcessUB_foldrB, Nat.reduceAdd]; omega
  · simp only [regSessMultiE, sessionsMemE, sessionsIdxOfE, sessionsLenE, sessionsAppendOneE,
      fsMultiHsSessions, fsMultiHsSetSessions, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable,
      fsMultiHsBook, fsMultiHsLfWin, orE, ckaOpS, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2,
      exprSizeW_var, exprSizeW_bool, exprSizeW_nat, exprSizeW_nil, exprSizeW_add, exprSizeW_ite,
      exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_cons, exprSizeW_letE, exprSizeW_op,
      exprSizeW_foldrB, bits_zero, bits_one, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem regSessOptMultiE_bounds (B0 L : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (regSessOptMultiE' L hE sidE).cost ≤ hE.cost + sidE.cost + 180 * L + 280 ∧
    exprExcessUB (ckaOpC B0) (regSessOptMultiE' L hE sidE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) sidE + 40 * L ∧
    exprSizeW (ckaOpS B0) (regSessOptMultiE' L hE sidE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) sidE + 8 * bits L + 1900 := by
  let Γ0 : List (Ty S_cka) := .base .i :: .prod mHsTy (.opt (.base .i)) :: Γ'
  have ⟨hrC, hrE, hrS⟩ := regSessMultiE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L (Γ' := Γ0) (.fst .v1) .v0
  refine ⟨?_, ?_, ?_⟩
  · simp only [Expr.cost, v0_cost, v1_cost, Nat.reduceAdd] at hrC
    simp only [regSessOptMultiE, Expr.cost, v0_cost, v1_cost, Nat.max_def, Nat.reduceLeDiff,
      ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_fst, Nat.reduceAdd] at hrE
    simp only [regSessOptMultiE, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_none,
      exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some,
      exprExcessUB_caseOpt, exprExcessUB_letE, Nat.reduceAdd]; omega
  · simp only [exprSizeW_v0, exprSizeW_v1, exprSizeW_fst, Nat.reduceAdd] at hrS
    simp only [regSessOptMultiE, exprSizeW_v0, exprSizeW_v1, exprSizeW_none, exprSizeW_pair,
      exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_caseOpt, exprSizeW_letE,
      Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem rootFSMultiC_bounds (B0 L : ℕ) (mo : Mode)
    {qC : FSHdrTag → ℕ} {qS : FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (tE : Expr OO_cka Γ' .nat)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (rootFSMultiC' L mo hE tE ikE σE).cost ≤
      hE.cost + tE.cost + ikE.cost + σE.cost + 30 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 260 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC (rootFSMultiC' L mo hE tE ikE σE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE +
        exprExcessUB (ckaOpC B0) ikE + exprExcessUB (ckaOpC B0) σE + 10 * L + 1200 ∧
    compSizeW (ckaOpS B0) ckaSampS qS (rootFSMultiC' L mo hE tE ikE σE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        exprSizeW (ckaOpS B0) σE + bits L + 4 * bits mo.tStar + 4 * bits mo.tH + 3800 := by
  let Γ0 : List (Ty S_cka) := .prod mHsTy (.prod .nat (.prod (.base .i) (.base .sig))) :: Γ'
  have ⟨hlkC, hlkE, hlkS⟩ := lookupMultiFC_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) (qC := qC) (qS := qS)
    B0 L (Γ' := Γ0) (.fst .v0) (.fst (.snd (.snd .v0)))
  refine ⟨?_, ?_, ?_⟩
  · simp only [Expr.cost, v0_cost, Nat.reduceAdd] at hlkC
    simp only [rootFSMultiC, fsaeadMultiHeaderAdIface, prngSamplers, prngOps, ckaSamplers, ckaOps,
      Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, Nat.reduceAdd]; omega
  · simp only [exprExcessUB_v0, exprExcessUB_fst, exprExcessUB_snd, Nat.reduceAdd] at hlkE
    simp only [rootFSMultiC, ckaOpC, ckaSampC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
      exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_lt,
      exprExcessUB_eqN, exprExcessUB_and, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_some, exprExcessUB_op, compExcessUB_ret, compExcessUB_bind, compExcessUB_ite,
      compExcessUB_sample, Nat.reduceAdd]; omega
  · simp only [exprSizeW_v0, exprSizeW_fst, exprSizeW_snd, Nat.reduceAdd] at hlkS
    simp only [rootFSMultiC, ckaOpS, ckaSampS, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2,
      exprSizeW_unit, exprSizeW_bool, exprSizeW_nat, exprSizeW_none, exprSizeW_lt, exprSizeW_eqN,
      exprSizeW_and, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_op,
      compSizeW_ret, compSizeW_bind, compSizeW_ite, compSizeW_sample, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
theorem initFSMultiEStateC_bounds (B0 L : ℕ) (mo : Mode)
    {qC : FSHdrTag → ℕ} {qS : FSHdrTag → ℕ} {Γ'} (bE : Expr OO_cka Γ' .bool) :
    (initFSMultiEStateC' L mo bE).cost ≤
      bE.cost + 1500 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 4000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC (initFSMultiEStateC' L mo bE) ≤
      exprExcessUB (ckaOpC B0) bE + 350 * L + 4000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS (initFSMultiEStateC' L mo bE) ≤
      exprSizeW (ckaOpS B0) bE + 65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + 25000 := by
  let Γ0 : List (Ty S_cka) := .base .kc :: .base .kr :: .bool :: Γ'
  let Γ1 : List (Ty S_cka) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mHsTy :: Γ0
  have ⟨hrtC, hrtE, hrtS⟩ := rootFSMultiC_bounds (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) (qC := qC) (qS := qS) B0 L mo
    (Γ' := Γ0) fsMultiHsEmptyE (.nat 0) (Expr.op (O := OO_cka) CKAOp.lamI .unit)
    (Expr.op (O := OO_cka) CKAOp.prngInit .v1)
  have ⟨hregC, hregE, hregS⟩ := regSessOptMultiE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L (Γ' := Γ1) (.snd .v0) (.snd (.snd (.fst .v0)))
  refine ⟨?_, ?_, ?_⟩
  · simp only [fsMultiHsEmptyE, fsMultiHsMk, prngOps, ckaOps, Expr.cost, v0_cost, v1_cost,
      bits_zero, Nat.reduceAdd] at hrtC hregC
    simp only [initFSMultiEStateC, fsMultiHsEmptyE, fsMultiHsMk, mkPartiesE, cGsInitE, cGsMk,
      esMk, vpMk, fsaeadMultiHeaderAdIface, prngSamplers, prngOps, ckaSamplers, ckaOps,
      Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, v3_cost, bits_zero, Nat.max_def,
      Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]; omega
  · simp only [fsMultiHsEmptyE, fsMultiHsMk, ckaOpC, exprExcessUB_v0, exprExcessUB_v1,
      exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_nil,
      exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_op, exprExcessUB_tconst,
      Nat.reduceAdd] at hrtE hregE
    simp only [initFSMultiEStateC, fsMultiHsEmptyE, fsMultiHsMk, mkPartiesE, cGsInitE, cGsMk,
      esMk, vpMk, ckaOpC, ckaSampC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2,
      exprExcessUB_v3, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none,
      exprExcessUB_nil, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_inl, exprExcessUB_inr, exprExcessUB_some, exprExcessUB_caseOpt,
      exprExcessUB_letE, exprExcessUB_op, exprExcessUB_tconst, exprExcessUB_tset, compExcessUB_ret,
      compExcessUB_bind, compExcessUB_sample, Nat.reduceAdd]; omega
  · simp only [fsMultiHsEmptyE, fsMultiHsMk, ckaOpS, exprSizeW_v0, exprSizeW_v1, exprSizeW_unit,
      exprSizeW_bool, exprSizeW_nat, exprSizeW_none, exprSizeW_nil, exprSizeW_pair, exprSizeW_fst,
      exprSizeW_snd, exprSizeW_op, exprSizeW_tconst, bits_zero, Nat.reduceAdd] at hrtS hregS
    simp only [initFSMultiEStateC, fsMultiHsEmptyE, fsMultiHsMk, mkPartiesE, cGsInitE, cGsMk,
      esMk, vpMk, ckaOpS, ckaSampS, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_v3,
      exprSizeW_var, exprSizeW_unit, exprSizeW_bool, exprSizeW_nat, exprSizeW_none, exprSizeW_nil,
      exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_inl, exprSizeW_inr,
      exprSizeW_some, exprSizeW_caseOpt, exprSizeW_letE, exprSizeW_op, exprSizeW_tconst,
      exprSizeW_tset, compSizeW_ret, compSizeW_bind, compSizeW_sample, bits_zero,
      Nat.reduceAdd]; omega

theorem finishFSMultiE_bounds (B0 L Δ : ℕ) (pol : Policy) (la : Bool) (hΔ : Δ = 2 ∨ Δ = 3)
    {Γ'} (es : Expr OO_cka Γ' mEsTy) :
    (finishFSMultiE' L Δ pol la es).cost ≤
      es.cost + 100 * L + 2 * bits (pol.tL.getD 0) + 2 * bits pol.tStar + 500 ∧
    exprExcessUB (ckaOpC B0) (finishFSMultiE' L Δ pol la es) ≤ exprExcessUB (ckaOpC B0) es ∧
    exprSizeW (ckaOpS B0) (finishFSMultiE' L Δ pol la es) ≤
      6 * exprSizeW (ckaOpS B0) es + 12 * bits L + 6 * bits (pol.tL.getD 0) +
        6 * bits pol.tStar + 500 := by
  cases la
  · have hc0 := authOutE_cost_le (O' := OO_cka) (vpT := mVpTy) (hsT := mHsTy) L pol es
    have he0 := (pureEngineExprs_excessUB (ckaOpC B0) L 3 0 pol es).1
    have hs0 := (pureEngineExprs_sizeW_le (ckaOpS B0) L pol es).1
    rcases hΔ with rfl | rfl
    · have hEqC : (authOutE L 2 pol es).cost = (authOutE L 3 pol es).cost := rfl
      have hEqE : exprExcessUB (ckaOpC B0) (authOutE L 2 pol es) =
          exprExcessUB (ckaOpC B0) (authOutE L 3 pol es) := rfl
      have hEqS : exprSizeW (ckaOpS B0) (authOutE L 2 pol es) =
          exprSizeW (ckaOpS B0) (authOutE L 3 pol es) := rfl
      simp only [finishFSMultiE, Bool.false_eq_true, ↓reduceIte, hEqC, hEqE, hEqS]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [finishFSMultiE, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, by omega⟩
  · simp only [finishFSMultiE, ↓reduceIte, fsMultiHsLfWin, esH, Expr.cost,
      exprExcessUB_fst, exprExcessUB_snd, exprSizeW_fst, exprSizeW_snd]
    exact ⟨by omega, by omega, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem validGuessBucketParPaperE_bounds (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    (validGuessBucketParPaperE 4 tL par e).cost ≤ 3 * e.cost + (2 * bits (tL.getD 0) + 80) ∧
    exprExcessUB (ckaOpC B0) (validGuessBucketParPaperE 4 tL par e) ≤
      4 * exprExcessUB (ckaOpC B0) e ∧
    exprSizeW (ckaOpS B0) (validGuessBucketParPaperE 4 tL par e) ≤
      4 * exprSizeW (ckaOpS B0) e + (4 * bits (tL.getD 0) + 150) := by
  have hb5 : bits 5 = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · cases tL <;> cases par <;> ·
      simp only [validGuessBucketParPaperE, validGuessE, healedByE, optNatEqE, ltOptE, leN, maxN,
        boolEq, receiverOfE, senderOfE, optNatLit, Option.getD, Expr.cost, dsl_cost, v0_cost,
        v1_cost, bits_zero, bits_one, bits_two, bits_three, bits_four, hb5, Nat.reduceAdd]; omega
  · cases tL <;> cases par <;> ·
      simp only [validGuessBucketParPaperE, validGuessE, healedByE, optNatEqE, ltOptE, leN, maxN,
        boolEq, receiverOfE, senderOfE, optNatLit_excessUB, exprExcessUB_v0, exprExcessUB_v1,
        exprExcessUB_var, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_add, exprExcessUB_modK,
        exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite,
        exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_caseOpt,
        exprExcessUB_letE, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega
  · cases tL <;> cases par <;> ·
      simp only [validGuessBucketParPaperE, validGuessE, healedByE, optNatEqE, ltOptE, leN, maxN,
        boolEq, receiverOfE, senderOfE, optNatLit, Option.getD, exprSizeW_v0, exprSizeW_v1,
        exprSizeW_var, exprSizeW_bool, exprSizeW_nat, exprSizeW_none, exprSizeW_add, exprSizeW_modK,
        exprSizeW_lt, exprSizeW_eqN, exprSizeW_not, exprSizeW_and, exprSizeW_ite, exprSizeW_pair,
        exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_caseOpt, exprSizeW_letE, bits_zero,
        bits_one, bits_two, bits_three, bits_four, hb5, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem lookupMultiDFBucketFC_bounds (B0 L : ℕ) {qC : FSHdrTag → ℕ} {qS : FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    (lookupMultiDFBucketFC' L hE tE ikE).cost ≤ hE.cost + tE.cost + ikE.cost + 30 * L + 400 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC (lookupMultiDFBucketFC' L hE tE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ikE +
        10 * L + 210 ∧
    compSizeW (ckaOpS B0) ckaSampS qS (lookupMultiDFBucketFC' L hE tE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        bits L + 800 := by
  let Γ0 : List (Ty S_cka) := .prod mbHsTy (.prod .nat (.base .i)) :: Γ'
  have ⟨htlC, htlE, htlS⟩ := tableLookupE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L (Γ' := Γ0)
    (.tget (fsMultiDFBucketHsTableTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
  refine ⟨?_, ?_, ?_⟩
  · simp only [fsMultiDFBucketHsTableTbl, Expr.cost, v0_cost, Nat.reduceAdd] at htlC
    simp only [lookupMultiDFBucketFC, fsMultiDFBucketHsSetTableAt, fsMultiDFBucketHsMk,
      fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl,
      fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin, fsaeadMultiHeaderAdDFIface,
      fsaeadMultiHeaderAdIface, prngSamplers, prngOps, ckaSamplers, ckaOps, Comp.cost, Expr.cost,
      v0_cost, v1_cost, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]; omega
  · simp only [fsMultiDFBucketHsTableTbl, exprExcessUB_v0, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_tget, Nat.reduceAdd] at htlE
    simp only [lookupMultiDFBucketFC, fsMultiDFBucketHsSetTableAt, fsMultiDFBucketHsMk,
      fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl,
      fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin, ckaSampC, exprExcessUB_v0, exprExcessUB_v1,
      exprExcessUB_unit, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_cons,
      exprExcessUB_tget, exprExcessUB_tset, compExcessUB_ret, compExcessUB_bind,
      compExcessUB_caseOpt, compExcessUB_sample, Nat.reduceAdd]; omega
  · simp only [fsMultiDFBucketHsTableTbl, exprSizeW_v0, exprSizeW_fst, exprSizeW_snd,
      exprSizeW_tget, Nat.reduceAdd] at htlS
    simp only [lookupMultiDFBucketFC, fsMultiDFBucketHsSetTableAt, fsMultiDFBucketHsMk,
      fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl,
      fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin, ckaSampS, exprSizeW_v0, exprSizeW_v1,
      exprSizeW_unit, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_cons, exprSizeW_tget,
      exprSizeW_tset, compSizeW_ret, compSizeW_bind, compSizeW_caseOpt, compSizeW_sample,
      Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem regSessMultiDFBucketE_bounds (B0 L : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    (regSessMultiDFBucketE' L tL hE tE ikE).cost ≤
      hE.cost + tE.cost + ikE.cost + 120 * L + 2 * bits (healEpoch tL) + 600 ∧
    exprExcessUB (ckaOpC B0) (regSessMultiDFBucketE' L tL hE tE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ikE +
        20 * L ∧
    exprSizeW (ckaOpS B0) (regSessMultiDFBucketE' L tL hE tE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        6 * bits L + 2 * bits (healEpoch tL) + 800 := by
  have hbLm1 : bits (L - 1) ≤ bits L := bits_mono (Nat.sub_le L 1)
  have hbLs : bits L ≤ L + 1 := bits_le_succ L
  refine ⟨?_, ?_, ?_⟩
  · simp only [regSessMultiDFBucketE, sessionsMemE, sessionsIdxOfE, sessionsLenE, sessionsAppendOneE,
      fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsSetSessionsAt, fsMultiDFBucketHsMk,
      fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsBook,
      fsMultiDFBucketHsLfWin, orE, prngOps, ckaOps, Expr.cost, v0_cost, v1_cost, v2_cost, bits_zero,
      bits_one, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [regSessMultiDFBucketE, sessionsMemE, sessionsIdxOfE, sessionsLenE, sessionsAppendOneE,
      fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsSetSessionsAt, fsMultiDFBucketHsMk,
      fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsBook,
      fsMultiDFBucketHsLfWin, orE, prngOps, ckaOpC, exprExcessUB_v0, exprExcessUB_v1,
      exprExcessUB_v2, exprExcessUB_var, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_nil,
      exprExcessUB_add, exprExcessUB_sub, exprExcessUB_mulK, exprExcessUB_ite, exprExcessUB_pair,
      exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_cons, exprExcessUB_letE, exprExcessUB_op,
      exprExcessUB_foldrB, exprExcessUB_tget, exprExcessUB_tset, Nat.reduceAdd]; omega
  · simp only [regSessMultiDFBucketE, sessionsMemE, sessionsIdxOfE, sessionsLenE, sessionsAppendOneE,
      fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsSetSessionsAt, fsMultiDFBucketHsMk,
      fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsBook,
      fsMultiDFBucketHsLfWin, orE, prngOps, ckaOpS, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2,
      exprSizeW_var, exprSizeW_bool, exprSizeW_nat, exprSizeW_nil, exprSizeW_add, exprSizeW_sub,
      exprSizeW_mulK, exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_cons,
      exprSizeW_letE, exprSizeW_op, exprSizeW_foldrB, exprSizeW_tget, exprSizeW_tset, bits_zero,
      bits_one, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem regSessOptMultiDFBucketE_bounds (B0 L : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat)
    (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (regSessOptMultiDFBucketE' L tL hE tE sidE).cost ≤
      hE.cost + tE.cost + sidE.cost + 240 * L + 4 * bits (healEpoch tL) + 1300 ∧
    exprExcessUB (ckaOpC B0) (regSessOptMultiDFBucketE' L tL hE tE sidE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) sidE +
        40 * L ∧
    exprSizeW (ckaOpS B0) (regSessOptMultiDFBucketE' L tL hE tE sidE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) sidE +
        12 * bits L + 4 * bits (healEpoch tL) + 1700 := by
  let Γ0 : List (Ty S_cka) := .base .i :: .prod mbHsTy (.prod .nat (.opt (.base .i))) :: Γ'
  have ⟨hrC, hrE, hrS⟩ := regSessMultiDFBucketE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L tL (Γ' := Γ0) (.fst .v1) (.fst (.snd .v1)) .v0
  refine ⟨?_, ?_, ?_⟩
  · simp only [Expr.cost, v0_cost, v1_cost, Nat.reduceAdd] at hrC
    simp only [regSessOptMultiDFBucketE, Expr.cost, v0_cost, v1_cost, Nat.max_def, Nat.reduceLeDiff,
      ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_fst, exprExcessUB_snd,
      Nat.reduceAdd] at hrE
    simp only [regSessOptMultiDFBucketE, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_none,
      exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some,
      exprExcessUB_caseOpt, exprExcessUB_letE, Nat.reduceAdd]; omega
  · simp only [exprSizeW_v0, exprSizeW_v1, exprSizeW_fst, exprSizeW_snd, Nat.reduceAdd] at hrS
    simp only [regSessOptMultiDFBucketE, exprSizeW_v0, exprSizeW_v1, exprSizeW_none,
      exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_caseOpt,
      exprSizeW_letE, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem rootFSMultiDFBucketPaperC_bounds (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC : FSHdrTag → ℕ} {qS : FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (plE : Expr OO_cka Γ' .bool)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (rootFSMultiDFBucketPaperC' L 4 qep tL par hE tE plE ikE σE).cost ≤
      hE.cost + tE.cost + plE.cost + ikE.cost + σE.cost + 30 * L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 700 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (rootFSMultiDFBucketPaperC' L 4 qep tL par hE tE plE ikE σE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) plE +
        exprExcessUB (ckaOpC B0) ikE + exprExcessUB (ckaOpC B0) σE + 20 * L + 2500 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (rootFSMultiDFBucketPaperC' L 4 qep tL par hE tE plE ikE σE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) plE +
        exprSizeW (ckaOpS B0) ikE + exprSizeW (ckaOpS B0) σE + 2 * bits L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 4600 := by
  let Γ0 : List (Ty S_cka) := .prod mbHsTy (.prod .nat (.prod (.base .i) (.prod (.base .sig) .bool))) :: Γ'
  have ⟨hvgC, hvgE, hvgS⟩ := validGuessBucketParPaperE_bounds (ckaInitA := ckaInitA)
    (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 tL par (Γ' := Γ0) (.fst (.snd .v0))
  have ⟨hlkC, hlkE, hlkS⟩ := lookupMultiDFBucketFC_bounds (ckaInitA := ckaInitA)
    (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) (qC := qC) (qS := qS)
    B0 L (Γ' := Γ0) (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
  refine ⟨?_, ?_, ?_⟩
  · simp only [prngSamplers, prngOps, ckaSamplers, ckaOps, Expr.cost, v0_cost,
      Nat.reduceAdd] at hvgC hlkC
    simp only [rootFSMultiDFBucketPaperC, orE, fsaeadMultiHeaderAdDFIface, fsaeadMultiHeaderAdIface,
      prngSamplers, prngOps, ckaSamplers, ckaOps, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [prngOps, ckaOpC, exprExcessUB_v0, exprExcessUB_fst, exprExcessUB_snd,
      Nat.reduceAdd] at hvgE hlkE
    simp only [rootFSMultiDFBucketPaperC, orE, prngOps, ckaOpC, ckaSampC, exprExcessUB_v0,
      exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat,
      exprExcessUB_none, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and,
      exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some,
      exprExcessUB_op, compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_sample,
      Nat.reduceAdd]; omega
  · simp only [prngOps, ckaOpS, exprSizeW_v0, exprSizeW_fst, exprSizeW_snd,
      Nat.reduceAdd] at hvgS hlkS
    simp only [rootFSMultiDFBucketPaperC, orE, prngOps, ckaOpS, ckaSampS, exprSizeW_v0,
      exprSizeW_v1, exprSizeW_v2, exprSizeW_unit, exprSizeW_bool, exprSizeW_nat, exprSizeW_none,
      exprSizeW_lt, exprSizeW_eqN, exprSizeW_not, exprSizeW_and, exprSizeW_ite, exprSizeW_pair,
      exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_op, compSizeW_ret, compSizeW_bind,
      compSizeW_ite, compSizeW_sample, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
theorem initFSMultiDFBucketPaperEStateC_bounds (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC : FSHdrTag → ℕ} {qS : FSHdrTag → ℕ} :
    (initFSMultiDFBucketPaperEStateC' L 4 qep tL par (Γ' := [.unit]) (.bool false)).cost ≤
      2000 * L + bits (qep + 1) + 25 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 12000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (initFSMultiDFBucketPaperEStateC' L 4 qep tL par (Γ' := [.unit]) (.bool false)) ≤
      300 * L + 6000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (initFSMultiDFBucketPaperEStateC' L 4 qep tL par (Γ' := [.unit]) (.bool false)) ≤
      70 * bits L + bits (qep + 1) + 25 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 20000 := by
  let Γ3 : List (Ty S_cka) := .base .kc :: .base .kr :: .bool :: [.unit]
  let Γ4 : List (Ty S_cka) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mbHsTy :: Γ3
  have ⟨hrtC, hrtE, hrtS⟩ := rootFSMultiDFBucketPaperC_bounds (ckaInitA := ckaInitA)
    (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
    (qC := qC) (qS := qS) B0 L qep tL par (Γ' := Γ3)
    fsMultiDFBucketHsEmptyE (.nat 0) (.bool false)
    (Expr.op (O := OO_cka) CKAOp.lamI .unit) (Expr.op (O := OO_cka) CKAOp.prngInit .v1)
  have ⟨hrgC, hrgE, hrgS⟩ := regSessOptMultiDFBucketE_bounds (ckaInitA := ckaInitA)
    (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L tL (Γ' := Γ4)
    (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0)))
  refine ⟨?_, ?_, ?_⟩
  · simp only [fsMultiDFBucketHsEmptyE, fsMultiDFBucketHsMk, prngSamplers, prngOps, ckaSamplers,
      ckaOps, Expr.cost, v0_cost, v1_cost, bits_zero, Nat.reduceAdd] at hrtC hrgC
    simp only [initFSMultiDFBucketPaperEStateC, fsMultiDFBucketHsEmptyE, fsMultiDFBucketHsMk,
      mkPartiesE, vpMk, cGsInitE, cGsMk, esMk, fsaeadMultiHeaderAdDFIface, fsaeadMultiHeaderAdIface,
      prngSamplers, prngOps, ckaSamplers, ckaOps, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost,
      v3_cost, bits_zero, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]; omega
  · simp only [fsMultiDFBucketHsEmptyE, fsMultiDFBucketHsMk, prngOps, ckaOpC, exprExcessUB_v0,
      exprExcessUB_v1, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none,
      exprExcessUB_nil, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_op,
      exprExcessUB_tconst, Nat.reduceAdd] at hrtE hrgE
    simp only [initFSMultiDFBucketPaperEStateC, fsMultiDFBucketHsEmptyE, fsMultiDFBucketHsMk,
      mkPartiesE, vpMk, cGsInitE, cGsMk, esMk, fsaeadMultiHeaderAdDFIface, fsaeadMultiHeaderAdIface,
      prngOps, ckaOpC, ckaSampC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3,
      exprExcessUB_var, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none,
      exprExcessUB_nil, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_inl, exprExcessUB_inr, exprExcessUB_some, exprExcessUB_caseOpt,
      exprExcessUB_letE, exprExcessUB_op, exprExcessUB_tconst, exprExcessUB_tset, compExcessUB_ret,
      compExcessUB_bind, compExcessUB_sample, Nat.reduceAdd]; omega
  · simp only [fsMultiDFBucketHsEmptyE, fsMultiDFBucketHsMk, prngOps, ckaOpS, exprSizeW_v0,
      exprSizeW_v1, exprSizeW_unit, exprSizeW_bool, exprSizeW_nat, exprSizeW_none, exprSizeW_nil,
      exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_op, exprSizeW_tconst, bits_zero,
      Nat.reduceAdd] at hrtS hrgS
    simp only [initFSMultiDFBucketPaperEStateC, fsMultiDFBucketHsEmptyE, fsMultiDFBucketHsMk,
      mkPartiesE, vpMk, cGsInitE, cGsMk, esMk, fsaeadMultiHeaderAdDFIface, fsaeadMultiHeaderAdIface,
      prngOps, ckaOpS, ckaSampS, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_v3,
      exprSizeW_var, exprSizeW_unit, exprSizeW_bool, exprSizeW_nat, exprSizeW_none, exprSizeW_nil,
      exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_inl, exprSizeW_inr,
      exprSizeW_some, exprSizeW_caseOpt, exprSizeW_letE, exprSizeW_op, exprSizeW_tconst,
      exprSizeW_tset, compSizeW_ret, compSizeW_bind, compSizeW_sample, bits_zero,
      Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
theorem bucketMultiFinish_bounds (L B0 qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool)
    {qC : FSHdrTag → ℕ} {qS : FSHdrTag → ℕ} :
    let R := redFSAuthDFPaperMultiBucketProgGen
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B0 1 4 qep maxSkip la tL par
    R.finish.cost ≤ 240 * L + 2 * bits (tL.getD 0) + 400 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC R.finish ≤ 30 ∧
    compSizeW (ckaOpS B0) ckaSampS qS R.finish ≤ 10 * bits L + 4 * bits (tL.getD 0) + 700 := by
  let Γf : List (Ty S_cka) := .nat :: .prod mbEsTy (.opt .nat) :: [.prod mbEsTy (.opt .nat), .bool]
  have hAuth := cAuthOKE_any_cost_le (O' := OO_cka) (vpT := mbVpTy) L 3 (by omega)
    (Γ' := Γf) (optNatLit tL) .v0 (esG (hsT := mbHsTy) (.fst .v1))
  have hOpt : (optNatLit (O' := OO_cka) (Γ' := Γf) tL).cost ≤ bits (tL.getD 0) + 2 := by
    cases tL <;> simp only [optNatLit, Option.getD, Expr.cost, bits_zero] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [redFSAuthDFPaperMultiBucketProgGen]
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    simp only [fsMultiDFBucketHsLfWin, esG_cost, esH_cost, esAbort_cost, cGsWin,
      Comp.cost, Expr.cost, dsl_cost, v0_cost, v1_cost, Nat.reduceAdd] at hAuth ⊢; omega
  · dsimp only [redFSAuthDFPaperMultiBucketProgGen]
    simp only [fsMultiDFBucketHsLfWin, cAuthOKE, cCanonE, validGuessE, healedByE, optNatEqE,
      ltOptE, leN, maxN, boolEq, receiverOfE, esAbort, cGsWin, esG, esH, cGsLeaks, cGsCorrs,
      optNatLit_excessUB, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3,
      exprExcessUB_var, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_add,
      exprExcessUB_modK, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and,
      exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some,
      exprExcessUB_caseOpt, exprExcessUB_letE, exprExcessUB_anyB, exprExcessUB_foldrB,
      compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_caseOpt,
      Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega
  · dsimp only [redFSAuthDFPaperMultiBucketProgGen]
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    cases tL <;> ·
      simp only [fsMultiDFBucketHsLfWin, cAuthOKE, cCanonE, validGuessE, healedByE, optNatEqE,
        ltOptE, leN, maxN, boolEq, receiverOfE, Option.getD, optNatLit, esAbort, cGsWin, esG, esH,
        cGsLeaks, cGsCorrs, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_v3, exprSizeW_var,
        exprSizeW_bool, exprSizeW_nat, exprSizeW_none, exprSizeW_add, exprSizeW_modK, exprSizeW_lt,
        exprSizeW_eqN, exprSizeW_not, exprSizeW_and, exprSizeW_ite, exprSizeW_pair, exprSizeW_fst,
        exprSizeW_snd, exprSizeW_some, exprSizeW_caseOpt, exprSizeW_letE, exprSizeW_anyB,
        exprSizeW_foldrB, compSizeW_ret, compSizeW_bind, compSizeW_ite, compSizeW_caseOpt,
        bits_zero, bits_one, bits_two, bits_three, bits_four, Nat.reduceAdd]; omega

end MultiInitFinish

end Computational.Proofs.WordRAM.Session.OuterDFSimHCostFs
