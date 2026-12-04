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
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM.Construction (Header healEpoch)
open _root_.ReductionDsl (Sig Ops Ty Var Env Expr Comp Iface GameCodec bits bits_le_succ)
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

local notation "S_cka" => _root_.CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  _root_.CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM_fs" =>
  _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK
local notation "mHsTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mEsTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E


set_option linter.unusedSimpArgs false in
private theorem tableLookupE_bounds (B0 L : ℕ) {Γ'}
    (tblE : Expr OO_cka Γ' (.list (_root_.CryptoGames.SM.Construction.fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (ikE : Expr OO_cka Γ' (.base .i)) :
    (_root_.CryptoGames.SM.Construction.tableLookupE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) L tblE ikE).cost ≤ tblE.cost + ikE.cost + 30 * L + 20 ∧
    exprExcessUB (ckaOpC B0)
      (_root_.CryptoGames.SM.Construction.tableLookupE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L tblE ikE) ≤
      exprExcessUB (ckaOpC B0) tblE + exprExcessUB (ckaOpC B0) ikE + 10 * L ∧
    exprSizeW (ckaOpS B0)
      (_root_.CryptoGames.SM.Construction.tableLookupE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L tblE ikE) ≤
      exprSizeW (ckaOpS B0) tblE + exprSizeW (ckaOpS B0) ikE + bits L + 400 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.tableLookupE, _root_.CryptoGames.PRFPRNG.prngOps,
      _root_.CryptoGames.CKA.ckaOps, Expr.cost, v0_cost, v1_cost, v2_cost,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.tableLookupE, ckaOpC,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_var, exprExcessUB_none,
      exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some,
      exprExcessUB_letE, exprExcessUB_op, exprExcessUB_foldrB, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.tableLookupE, ckaOpS,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_var, exprSizeW_none, exprSizeW_ite,
      exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_letE, exprSizeW_op,
      exprSizeW_foldrB, Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in
private theorem lookupMultiFC_bounds (B0 L : ℕ) {qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ}
    {qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ikE : Expr OO_cka Γ' (.base .i)) :
    (_root_.CryptoGames.SM.Construction.lookupMultiFC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L hE ikE).cost ≤
      hE.cost + ikE.cost + 30 * L + 80 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.lookupMultiFC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L hE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ikE + 10 * L + 210 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (_root_.CryptoGames.SM.Construction.lookupMultiFC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L hE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ikE + bits L + 800 := by
  let Γ0 : List (Ty S_cka) := .prod mHsTy (.base .i) :: Γ'
  have htl := tableLookupE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L (Γ' := Γ0)
    (_root_.CryptoGames.SM.Construction.fsMultiHsTable (.fst .v0)) (.snd .v0)
  rcases htl with ⟨htlC, htlE, htlS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiHsTable, Expr.cost, v0_cost, Nat.reduceAdd] at htlC
    simp only [_root_.CryptoGames.SM.Construction.lookupMultiFC, _root_.CryptoGames.SM.Construction.fsMultiHsSetTable,
      _root_.CryptoGames.SM.Construction.fsMultiHsMk, _root_.CryptoGames.SM.Construction.fsMultiHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiHsTable, _root_.CryptoGames.SM.Construction.fsMultiHsSessions,
      _root_.CryptoGames.SM.Construction.fsMultiHsBook, _root_.CryptoGames.SM.Construction.fsMultiHsLfWin,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface, _root_.CryptoGames.PRFPRNG.prngSamplers,
      _root_.CryptoGames.CKA.ckaSamplers, Comp.cost, Expr.cost, v0_cost, v1_cost,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiHsTable, exprExcessUB_v0, exprExcessUB_fst,
      exprExcessUB_snd, Nat.reduceAdd] at htlE
    simp only [_root_.CryptoGames.SM.Construction.lookupMultiFC, _root_.CryptoGames.SM.Construction.fsMultiHsSetTable,
      _root_.CryptoGames.SM.Construction.fsMultiHsMk, _root_.CryptoGames.SM.Construction.fsMultiHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiHsTable, _root_.CryptoGames.SM.Construction.fsMultiHsSessions,
      _root_.CryptoGames.SM.Construction.fsMultiHsBook, _root_.CryptoGames.SM.Construction.fsMultiHsLfWin,
      ckaSampC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_unit, exprExcessUB_pair,
      exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_cons, compExcessUB_ret, compExcessUB_bind,
      compExcessUB_caseOpt, compExcessUB_sample, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiHsTable, exprSizeW_v0, exprSizeW_fst,
      exprSizeW_snd, Nat.reduceAdd] at htlS
    simp only [_root_.CryptoGames.SM.Construction.lookupMultiFC, _root_.CryptoGames.SM.Construction.fsMultiHsSetTable,
      _root_.CryptoGames.SM.Construction.fsMultiHsMk, _root_.CryptoGames.SM.Construction.fsMultiHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiHsTable, _root_.CryptoGames.SM.Construction.fsMultiHsSessions,
      _root_.CryptoGames.SM.Construction.fsMultiHsBook, _root_.CryptoGames.SM.Construction.fsMultiHsLfWin,
      ckaSampS, exprSizeW_v0, exprSizeW_v1, exprSizeW_unit, exprSizeW_pair, exprSizeW_fst,
      exprSizeW_snd, exprSizeW_cons, compSizeW_ret, compSizeW_bind, compSizeW_caseOpt,
      compSizeW_sample, Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in
private theorem regSessMultiE_bounds (B0 L : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ikE : Expr OO_cka Γ' (.base .i)) :
    (_root_.CryptoGames.SM.Construction.regSessMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) L hE ikE).cost ≤ hE.cost + ikE.cost + 90 * L + 120 ∧
    exprExcessUB (ckaOpC B0)
      (_root_.CryptoGames.SM.Construction.regSessMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L hE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ikE + 20 * L ∧
    exprSizeW (ckaOpS B0)
      (_root_.CryptoGames.SM.Construction.regSessMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L hE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ikE + 4 * bits L + 900 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.regSessMultiE, _root_.CryptoGames.SM.Construction.sessionsMemE,
      _root_.CryptoGames.SM.Construction.sessionsIdxOfE, _root_.CryptoGames.SM.Construction.sessionsLenE,
      _root_.CryptoGames.SM.Construction.sessionsAppendOneE, _root_.CryptoGames.SM.Construction.fsMultiHsSessions,
      _root_.CryptoGames.SM.Construction.fsMultiHsSetSessions, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiHsCache, _root_.CryptoGames.SM.Construction.fsMultiHsTable,
      _root_.CryptoGames.SM.Construction.fsMultiHsBook, _root_.CryptoGames.SM.Construction.fsMultiHsLfWin,
      _root_.CryptoGames.SM.orE, _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.CKA.ckaOps,
      Expr.cost, v0_cost, v1_cost, v2_cost, bits_zero, bits_one,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [_root_.CryptoGames.SM.Construction.regSessMultiE, _root_.CryptoGames.SM.Construction.sessionsMemE,
      _root_.CryptoGames.SM.Construction.sessionsIdxOfE, _root_.CryptoGames.SM.Construction.sessionsLenE,
      _root_.CryptoGames.SM.Construction.sessionsAppendOneE, _root_.CryptoGames.SM.Construction.fsMultiHsSessions,
      _root_.CryptoGames.SM.Construction.fsMultiHsSetSessions, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiHsCache, _root_.CryptoGames.SM.Construction.fsMultiHsTable,
      _root_.CryptoGames.SM.Construction.fsMultiHsBook, _root_.CryptoGames.SM.Construction.fsMultiHsLfWin,
      _root_.CryptoGames.SM.orE, ckaOpC,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_var, exprExcessUB_bool,
      exprExcessUB_nat, exprExcessUB_nil, exprExcessUB_add, exprExcessUB_ite, exprExcessUB_pair,
      exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_cons, exprExcessUB_letE, exprExcessUB_op,
      exprExcessUB_foldrB, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.regSessMultiE, _root_.CryptoGames.SM.Construction.sessionsMemE,
      _root_.CryptoGames.SM.Construction.sessionsIdxOfE, _root_.CryptoGames.SM.Construction.sessionsLenE,
      _root_.CryptoGames.SM.Construction.sessionsAppendOneE, _root_.CryptoGames.SM.Construction.fsMultiHsSessions,
      _root_.CryptoGames.SM.Construction.fsMultiHsSetSessions, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiHsCache, _root_.CryptoGames.SM.Construction.fsMultiHsTable,
      _root_.CryptoGames.SM.Construction.fsMultiHsBook, _root_.CryptoGames.SM.Construction.fsMultiHsLfWin,
      _root_.CryptoGames.SM.orE, ckaOpS,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_var, exprSizeW_bool, exprSizeW_nat,
      exprSizeW_nil, exprSizeW_add, exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd,
      exprSizeW_cons, exprSizeW_letE, exprSizeW_op, exprSizeW_foldrB, bits_zero, bits_one,
      Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in
private theorem regSessOptMultiE_bounds (B0 L : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (_root_.CryptoGames.SM.Construction.regSessOptMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) L hE sidE).cost ≤ hE.cost + sidE.cost + 180 * L + 280 ∧
    exprExcessUB (ckaOpC B0)
      (_root_.CryptoGames.SM.Construction.regSessOptMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L hE sidE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) sidE + 40 * L ∧
    exprSizeW (ckaOpS B0)
      (_root_.CryptoGames.SM.Construction.regSessOptMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L hE sidE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) sidE + 8 * bits L + 1900 := by
  let Γ0 : List (Ty S_cka) := .base .i :: .prod mHsTy (.opt (.base .i)) :: Γ'
  have hr := regSessMultiE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L (Γ' := Γ0) (.fst .v1) .v0
  rcases hr with ⟨hrC, hrE, hrS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Expr.cost, v0_cost, v1_cost, Nat.reduceAdd] at hrC
    simp only [_root_.CryptoGames.SM.Construction.regSessOptMultiE, Expr.cost, v0_cost, v1_cost,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_fst, Nat.reduceAdd] at hrE
    simp only [_root_.CryptoGames.SM.Construction.regSessOptMultiE, exprExcessUB_v0, exprExcessUB_v1,
      exprExcessUB_none, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some,
      exprExcessUB_caseOpt, exprExcessUB_letE, Nat.reduceAdd]
    omega
  · simp only [exprSizeW_v0, exprSizeW_v1, exprSizeW_fst, Nat.reduceAdd] at hrS
    simp only [_root_.CryptoGames.SM.Construction.regSessOptMultiE, exprSizeW_v0, exprSizeW_v1,
      exprSizeW_none, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_some,
      exprSizeW_caseOpt, exprSizeW_letE, Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in
private theorem rootFSMultiC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    {qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (tE : Expr OO_cka Γ' .nat)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (_root_.CryptoGames.SM.Construction.rootFSMultiC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L mo hE tE ikE σE).cost ≤
      hE.cost + tE.cost + ikE.cost + σE.cost + 30 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 260 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.rootFSMultiC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L mo hE tE ikE σE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE +
        exprExcessUB (ckaOpC B0) ikE + exprExcessUB (ckaOpC B0) σE + 10 * L + 1200 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (_root_.CryptoGames.SM.Construction.rootFSMultiC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L mo hE tE ikE σE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        exprSizeW (ckaOpS B0) σE + bits L + 4 * bits mo.tStar + 4 * bits mo.tH + 3800 := by
  let Γ0 : List (Ty S_cka) := .prod mHsTy (.prod .nat (.prod (.base .i) (.base .sig))) :: Γ'
  have hlk := lookupMultiFC_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) (qC := qC) (qS := qS)
    B0 L (Γ' := Γ0) (.fst .v0) (.fst (.snd (.snd .v0)))
  rcases hlk with ⟨hlkC, hlkE, hlkS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Expr.cost, v0_cost, Nat.reduceAdd] at hlkC
    simp only [_root_.CryptoGames.SM.Construction.rootFSMultiC, _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface,
      _root_.CryptoGames.PRFPRNG.prngSamplers, _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.CKA.ckaSamplers,
      _root_.CryptoGames.CKA.ckaOps, Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, Nat.reduceAdd]
    omega
  · simp only [exprExcessUB_v0, exprExcessUB_fst, exprExcessUB_snd, Nat.reduceAdd] at hlkE
    simp only [_root_.CryptoGames.SM.Construction.rootFSMultiC, ckaOpC,
      ckaSampC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_unit,
      exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_lt, exprExcessUB_eqN,
      exprExcessUB_and, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some,
      exprExcessUB_op, compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_sample,
      Nat.reduceAdd]
    omega
  · simp only [exprSizeW_v0, exprSizeW_fst, exprSizeW_snd, Nat.reduceAdd] at hlkS
    simp only [_root_.CryptoGames.SM.Construction.rootFSMultiC, ckaOpS,
      ckaSampS, exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_unit, exprSizeW_bool,
      exprSizeW_nat, exprSizeW_none, exprSizeW_lt, exprSizeW_eqN, exprSizeW_and, exprSizeW_pair,
      exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_op, compSizeW_ret, compSizeW_bind,
      compSizeW_ite, compSizeW_sample, Nat.reduceAdd]
    omega


set_option linter.unusedSimpArgs false in
theorem initFSMultiEStateC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    {qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (bE : Expr OO_cka Γ' .bool) :
    (_root_.CryptoGames.SM.Construction.initFSMultiEStateC (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L mo bE).cost ≤
      bE.cost + 1500 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 4000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.initFSMultiEStateC (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L mo bE) ≤
      exprExcessUB (ckaOpC B0) bE + 350 * L + 4000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (_root_.CryptoGames.SM.Construction.initFSMultiEStateC (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L mo bE) ≤
      exprSizeW (ckaOpS B0) bE + 65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + 25000 := by
  let Γ0 : List (Ty S_cka) := .base .kc :: .base .kr :: .bool :: Γ'
  let Γ1 : List (Ty S_cka) := .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mHsTy :: Γ0
  have hrt := rootFSMultiC_bounds (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) (qC := qC) (qS := qS) B0 L mo
    (Γ' := Γ0) _root_.CryptoGames.SM.Construction.fsMultiHsEmptyE (.nat 0)
    (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.lamI .unit)
    (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.prngInit .v1)
  have hreg := regSessOptMultiE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L (Γ' := Γ1) (.snd .v0) (.snd (.snd (.fst .v0)))
  rcases hrt with ⟨hrtC, hrtE, hrtS⟩
  rcases hreg with ⟨hregC, hregE, hregS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiHsEmptyE, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.CKA.ckaOps, Expr.cost, v0_cost, v1_cost, bits_zero,
      Nat.reduceAdd] at hrtC hregC
    simp only [_root_.CryptoGames.SM.Construction.initFSMultiEStateC,
      _root_.CryptoGames.SM.Construction.fsMultiHsEmptyE, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      _root_.CryptoGames.SM.Engine.mkPartiesE,
      _root_.CryptoGames.SM.Engine.cGsInitE, _root_.CryptoGames.SM.Engine.cGsMk, _root_.CryptoGames.SM.Engine.esMk,
      _root_.CryptoGames.SM.Engine.vpMk, _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface,
      _root_.CryptoGames.PRFPRNG.prngSamplers, _root_.CryptoGames.PRFPRNG.prngOps,
      _root_.CryptoGames.CKA.ckaSamplers, _root_.CryptoGames.CKA.ckaOps,
      Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, v3_cost, bits_zero,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiHsEmptyE, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      ckaOpC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat,
      exprExcessUB_none, exprExcessUB_nil, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_op, exprExcessUB_tconst, Nat.reduceAdd] at hrtE hregE
    simp only [_root_.CryptoGames.SM.Construction.initFSMultiEStateC,
      _root_.CryptoGames.SM.Construction.fsMultiHsEmptyE, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      _root_.CryptoGames.SM.Engine.mkPartiesE,
      _root_.CryptoGames.SM.Engine.cGsInitE, _root_.CryptoGames.SM.Engine.cGsMk, _root_.CryptoGames.SM.Engine.esMk,
      _root_.CryptoGames.SM.Engine.vpMk, ckaOpC, ckaSampC,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3,
      exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_nil,
      exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_inl,
      exprExcessUB_inr, exprExcessUB_some, exprExcessUB_caseOpt, exprExcessUB_letE, exprExcessUB_op,
      exprExcessUB_tconst, exprExcessUB_tset, compExcessUB_ret, compExcessUB_bind, compExcessUB_sample,
      Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiHsEmptyE, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      ckaOpS, exprSizeW_v0, exprSizeW_v1, exprSizeW_unit, exprSizeW_bool, exprSizeW_nat,
      exprSizeW_none, exprSizeW_nil, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd,
      exprSizeW_op, exprSizeW_tconst, bits_zero, Nat.reduceAdd] at hrtS hregS
    simp only [_root_.CryptoGames.SM.Construction.initFSMultiEStateC,
      _root_.CryptoGames.SM.Construction.fsMultiHsEmptyE, _root_.CryptoGames.SM.Construction.fsMultiHsMk,
      _root_.CryptoGames.SM.Engine.mkPartiesE,
      _root_.CryptoGames.SM.Engine.cGsInitE, _root_.CryptoGames.SM.Engine.cGsMk, _root_.CryptoGames.SM.Engine.esMk,
      _root_.CryptoGames.SM.Engine.vpMk, ckaOpS, ckaSampS,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_v3, exprSizeW_var,
      exprSizeW_unit, exprSizeW_bool, exprSizeW_nat, exprSizeW_none, exprSizeW_nil,
      exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_inl,
      exprSizeW_inr, exprSizeW_some, exprSizeW_caseOpt, exprSizeW_letE, exprSizeW_op,
      exprSizeW_tconst, exprSizeW_tset, compSizeW_ret, compSizeW_bind, compSizeW_sample,
      bits_zero, Nat.reduceAdd]
    omega

theorem finishFSMultiE_bounds (B0 L Δ : ℕ) (pol : _root_.CryptoGames.SM.Engine.Policy)
    (la : Bool) (hΔ : Δ = 2 ∨ Δ = 3) {Γ'}
    (es : Expr OO_cka Γ' (_root_.CryptoGames.SM.Construction.fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    (_root_.CryptoGames.SM.Construction.finishFSMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) L Δ pol la es).cost ≤
      es.cost + 100 * L + 2 * bits (pol.tL.getD 0) + 2 * bits pol.tStar + 500 ∧
    exprExcessUB (ckaOpC B0)
      (_root_.CryptoGames.SM.Construction.finishFSMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L Δ pol la es) ≤
      exprExcessUB (ckaOpC B0) es ∧
    exprSizeW (ckaOpS B0)
      (_root_.CryptoGames.SM.Construction.finishFSMultiE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L Δ pol la es) ≤
      6 * exprSizeW (ckaOpS B0) es + 12 * bits L + 6 * bits (pol.tL.getD 0) + 6 * bits pol.tStar + 500 := by
  cases la
  · have hc0 := authOutE_cost_le (O' := OO_cka) (vpT := mVpTy) (hsT := mHsTy) L pol es
    have he0 := (pureEngineExprs_excessUB (ckaOpC B0) L 3 0 pol es).1
    have hs0 := (pureEngineExprs_sizeW_le (ckaOpS B0) L pol es).1
    rcases hΔ with rfl | rfl
    · have hEqC : (_root_.CryptoGames.SM.Engine.authOutE L 2 pol es).cost =
          (_root_.CryptoGames.SM.Engine.authOutE L 3 pol es).cost := rfl
      have hEqE : exprExcessUB (ckaOpC B0) (_root_.CryptoGames.SM.Engine.authOutE L 2 pol es) =
          exprExcessUB (ckaOpC B0) (_root_.CryptoGames.SM.Engine.authOutE L 3 pol es) := rfl
      have hEqS : exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.authOutE L 2 pol es) =
          exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.authOutE L 3 pol es) := rfl
      simp only [_root_.CryptoGames.SM.Construction.finishFSMultiE, Bool.false_eq_true, ↓reduceIte,
        hEqC, hEqE, hEqS]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [_root_.CryptoGames.SM.Construction.finishFSMultiE, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, by omega⟩
  · simp only [_root_.CryptoGames.SM.Construction.finishFSMultiE, ↓reduceIte,
      _root_.CryptoGames.SM.Construction.fsMultiHsLfWin, _root_.CryptoGames.SM.Engine.esH,
      Expr.cost, exprExcessUB_fst, exprExcessUB_snd, exprSizeW_fst, exprSizeW_snd]
    exact ⟨by omega, by omega, by omega⟩


end MultiInitFinish

section BucketMultiInitFinish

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

local notation "S_cka" => _root_.CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  _root_.CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM_fs" =>
  _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK
local notation "mbHsTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiDFVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbEsTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiDFBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E



set_option linter.unusedSimpArgs false in
private theorem validGuessBucketParPaperE_bounds (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    (_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e).cost ≤
      3 * e.cost + (2 * bits (tL.getD 0) + 80) ∧
    exprExcessUB (ckaOpC B0) (_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * exprExcessUB (ckaOpC B0) e ∧
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * exprSizeW (ckaOpS B0) e + (4 * bits (tL.getD 0) + 150) := by
  have hb5 : bits 5 = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · cases tL <;> cases par <;> ·
      simp only [_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE, _root_.CryptoGames.SM.validGuessE,
        _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE,
        _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq,
        _root_.CryptoGames.SM.receiverOfE, _root_.CryptoGames.SM.senderOfE, _root_.CryptoGames.SM.Engine.optNatLit,
        Option.getD, Expr.cost, dsl_cost, v0_cost, v1_cost, bits_zero, bits_one, bits_two,
        bits_three, bits_four, hb5, Nat.reduceAdd]; omega
  · cases tL <;> cases par <;> ·
      simp only [_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE, _root_.CryptoGames.SM.validGuessE,
        _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE,
        _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq,
        _root_.CryptoGames.SM.receiverOfE, _root_.CryptoGames.SM.senderOfE, optNatLit_excessUB,
        exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_var, exprExcessUB_bool, exprExcessUB_nat,
        exprExcessUB_add, exprExcessUB_modK, exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not,
        exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
        exprExcessUB_caseOpt, exprExcessUB_letE, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega
  · cases tL <;> cases par <;> ·
      simp only [_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE, _root_.CryptoGames.SM.validGuessE,
        _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE,
        _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq,
        _root_.CryptoGames.SM.receiverOfE, _root_.CryptoGames.SM.senderOfE, _root_.CryptoGames.SM.Engine.optNatLit,
        Option.getD, exprSizeW_v0, exprSizeW_v1, exprSizeW_var, exprSizeW_bool, exprSizeW_nat,
        exprSizeW_none, exprSizeW_add, exprSizeW_modK, exprSizeW_lt, exprSizeW_eqN, exprSizeW_not,
        exprSizeW_and, exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_some,
        exprSizeW_caseOpt, exprSizeW_letE, bits_zero, bits_one, bits_two, bits_three, bits_four,
        hb5, Nat.reduceAdd]; omega

set_option linter.unusedSimpArgs false in
private theorem tableLookupB_bounds (B0 L : ℕ) {Γ'}
    (tblE : Expr OO_cka Γ' (.list (_root_.CryptoGames.SM.Construction.fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (ikE : Expr OO_cka Γ' (.base .i)) :
    (_root_.CryptoGames.SM.Construction.tableLookupE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) L tblE ikE).cost ≤ tblE.cost + ikE.cost + 30 * L + 20 ∧
    exprExcessUB (ckaOpC B0)
      (_root_.CryptoGames.SM.Construction.tableLookupE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L tblE ikE) ≤
      exprExcessUB (ckaOpC B0) tblE + exprExcessUB (ckaOpC B0) ikE + 10 * L ∧
    exprSizeW (ckaOpS B0)
      (_root_.CryptoGames.SM.Construction.tableLookupE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L tblE ikE) ≤
      exprSizeW (ckaOpS B0) tblE + exprSizeW (ckaOpS B0) ikE + bits L + 400 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.tableLookupE, _root_.CryptoGames.PRFPRNG.prngOps,
      _root_.CryptoGames.CKA.ckaOps, Expr.cost, v0_cost, v1_cost, v2_cost,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.tableLookupE, _root_.CryptoGames.PRFPRNG.prngOps, ckaOpC,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_var, exprExcessUB_none,
      exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some,
      exprExcessUB_letE, exprExcessUB_op, exprExcessUB_foldrB, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.tableLookupE, _root_.CryptoGames.PRFPRNG.prngOps, ckaOpS,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_var, exprSizeW_none, exprSizeW_ite,
      exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_letE, exprSizeW_op,
      exprSizeW_foldrB, Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in
private theorem lookupMultiDFBucketFC_bounds (B0 L : ℕ)
    {qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    (_root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L hE tE ikE).cost ≤
      hE.cost + tE.cost + ikE.cost + 30 * L + 400 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L hE tE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ikE + 10 * L + 210 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (_root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L hE tE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE +
        exprSizeW (ckaOpS B0) ikE + bits L + 800 := by
  let Γ0 : List (Ty S_cka) := .prod mbHsTy (.prod .nat (.base .i)) :: Γ'
  have htl := tableLookupB_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L (Γ' := Γ0)
    (.tget (_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl (.fst .v0)) (.fst (.snd .v0)))
    (.snd (.snd .v0))
  rcases htl with ⟨htlC, htlE, htlS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      Expr.cost, v0_cost, Nat.reduceAdd] at htlC
    simp only [_root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSetTableAt,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSessionsTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsBook,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdDFIface,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface,
      _root_.CryptoGames.PRFPRNG.prngSamplers, _root_.CryptoGames.PRFPRNG.prngOps,
      _root_.CryptoGames.CKA.ckaSamplers, _root_.CryptoGames.CKA.ckaOps,
      Comp.cost, Expr.cost, v0_cost, v1_cost,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      exprExcessUB_v0, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_tget, Nat.reduceAdd] at htlE
    simp only [_root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSetTableAt,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSessionsTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsBook,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
      ckaSampC, exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_unit, exprExcessUB_pair,
      exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_cons, exprExcessUB_tget, exprExcessUB_tset,
      compExcessUB_ret, compExcessUB_bind, compExcessUB_caseOpt, compExcessUB_sample, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      exprSizeW_v0, exprSizeW_fst, exprSizeW_snd, exprSizeW_tget, Nat.reduceAdd] at htlS
    simp only [_root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSetTableAt,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSessionsTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsBook,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
      ckaSampS, exprSizeW_v0, exprSizeW_v1, exprSizeW_unit, exprSizeW_pair,
      exprSizeW_fst, exprSizeW_snd, exprSizeW_cons, exprSizeW_tget, exprSizeW_tset,
      compSizeW_ret, compSizeW_bind, compSizeW_caseOpt, compSizeW_sample, Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in
private theorem regSessMultiDFBucketE_bounds (B0 L : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    (_root_.CryptoGames.SM.Construction.regSessMultiDFBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) L tL hE tE ikE).cost ≤
      hE.cost + tE.cost + ikE.cost + 120 * L + 2 * bits (healEpoch tL) + 600 ∧
    exprExcessUB (ckaOpC B0)
      (_root_.CryptoGames.SM.Construction.regSessMultiDFBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L tL hE tE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ikE + 20 * L ∧
    exprSizeW (ckaOpS B0)
      (_root_.CryptoGames.SM.Construction.regSessMultiDFBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L tL hE tE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        6 * bits L + 2 * bits (healEpoch tL) + 800 := by
  have hbLm1 : bits (L - 1) ≤ bits L := _root_.ReductionDsl.bits_mono (Nat.sub_le L 1)
  have hbLs : bits L ≤ L + 1 := bits_le_succ L
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.regSessMultiDFBucketE,
      _root_.CryptoGames.SM.Construction.sessionsMemE,
      _root_.CryptoGames.SM.Construction.sessionsIdxOfE, _root_.CryptoGames.SM.Construction.sessionsLenE,
      _root_.CryptoGames.SM.Construction.sessionsAppendOneE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSessionsTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSetSessionsAt,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsBook,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
      _root_.CryptoGames.SM.orE, _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.CKA.ckaOps,
      Expr.cost, v0_cost, v1_cost, v2_cost, bits_zero, bits_one,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [_root_.CryptoGames.SM.Construction.regSessMultiDFBucketE,
      _root_.CryptoGames.SM.Construction.sessionsMemE, _root_.CryptoGames.SM.Construction.sessionsIdxOfE,
      _root_.CryptoGames.SM.Construction.sessionsLenE, _root_.CryptoGames.SM.Construction.sessionsAppendOneE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSessionsTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSetSessionsAt,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsBook,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
      _root_.CryptoGames.SM.orE, _root_.CryptoGames.PRFPRNG.prngOps, ckaOpC,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_var, exprExcessUB_bool,
      exprExcessUB_nat, exprExcessUB_nil, exprExcessUB_add, exprExcessUB_sub, exprExcessUB_mulK,
      exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_cons,
      exprExcessUB_letE, exprExcessUB_op, exprExcessUB_foldrB, exprExcessUB_tget,
      exprExcessUB_tset, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.regSessMultiDFBucketE,
      _root_.CryptoGames.SM.Construction.sessionsMemE, _root_.CryptoGames.SM.Construction.sessionsIdxOfE,
      _root_.CryptoGames.SM.Construction.sessionsLenE, _root_.CryptoGames.SM.Construction.sessionsAppendOneE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSessionsTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsSetSessionsAt,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsCache,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTableTbl,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsBook,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
      _root_.CryptoGames.SM.orE, _root_.CryptoGames.PRFPRNG.prngOps, ckaOpS,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_var, exprSizeW_bool, exprSizeW_nat,
      exprSizeW_nil, exprSizeW_add, exprSizeW_sub, exprSizeW_mulK, exprSizeW_ite, exprSizeW_pair,
      exprSizeW_fst, exprSizeW_snd, exprSizeW_cons, exprSizeW_letE, exprSizeW_op,
      exprSizeW_foldrB, exprSizeW_tget, exprSizeW_tset, bits_zero, bits_one, Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in
private theorem regSessOptMultiDFBucketE_bounds (B0 L : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (_root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) L tL hE tE sidE).cost ≤
      hE.cost + tE.cost + sidE.cost + 240 * L + 4 * bits (healEpoch tL) + 1300 ∧
    exprExcessUB (ckaOpC B0)
      (_root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L tL hE tE sidE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) sidE + 40 * L ∧
    exprSizeW (ckaOpS B0)
      (_root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
        (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
        (lam := lam) (defaultE := defaultE) L tL hE tE sidE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) sidE +
        12 * bits L + 4 * bits (healEpoch tL) + 1700 := by
  let Γ0 : List (Ty S_cka) := .base .i :: .prod mbHsTy (.prod .nat (.opt (.base .i))) :: Γ'
  have hr := regSessMultiDFBucketE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L tL (Γ' := Γ0) (.fst .v1) (.fst (.snd .v1)) .v0
  rcases hr with ⟨hrC, hrE, hrS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Expr.cost, v0_cost, v1_cost, Nat.reduceAdd] at hrC
    simp only [_root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE,
      Expr.cost, v0_cost, v1_cost, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_fst, exprExcessUB_snd, Nat.reduceAdd] at hrE
    simp only [_root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_none, exprExcessUB_pair,
      exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some, exprExcessUB_caseOpt,
      exprExcessUB_letE, Nat.reduceAdd]
    omega
  · simp only [exprSizeW_v0, exprSizeW_v1, exprSizeW_fst, exprSizeW_snd, Nat.reduceAdd] at hrS
    simp only [_root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_none, exprSizeW_pair,
      exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_caseOpt,
      exprSizeW_letE, Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in

set_option linter.unusedSimpArgs false in
private theorem rootFSMultiDFBucketPaperC_bounds (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (plE : Expr OO_cka Γ' .bool)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (_root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC (ckaInitA := ckaInitA)
      (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK)
      L 4 qep tL par hE tE plE ikE σE).cost ≤
      hE.cost + tE.cost + plE.cost + ikE.cost + σE.cost + 30 * L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 700 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        L 4 qep tL par hE tE plE ikE σE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE +
        exprExcessUB (ckaOpC B0) plE + exprExcessUB (ckaOpC B0) ikE +
        exprExcessUB (ckaOpC B0) σE + 20 * L + 2500 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (_root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        L 4 qep tL par hE tE plE ikE σE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) plE +
        exprSizeW (ckaOpS B0) ikE + exprSizeW (ckaOpS B0) σE + 2 * bits L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 4600 := by
  let Γ0 : List (Ty S_cka) := .prod mbHsTy (.prod .nat (.prod (.base .i) (.prod (.base .sig) .bool))) :: Γ'
  have hvg := validGuessBucketParPaperE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 tL par (Γ' := Γ0) (.fst (.snd .v0))
  have hlk := lookupMultiDFBucketFC_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) (qC := qC) (qS := qS)
    B0 L (Γ' := Γ0) (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
  rcases hvg with ⟨hvgC, hvgE, hvgS⟩
  rcases hlk with ⟨hlkC, hlkE, hlkS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.PRFPRNG.prngSamplers, _root_.CryptoGames.PRFPRNG.prngOps,
      _root_.CryptoGames.CKA.ckaSamplers, _root_.CryptoGames.CKA.ckaOps,
      Expr.cost, v0_cost, Nat.reduceAdd] at hvgC hlkC
    simp only [_root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC, _root_.CryptoGames.SM.orE,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdDFIface,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface,
      _root_.CryptoGames.PRFPRNG.prngSamplers, _root_.CryptoGames.PRFPRNG.prngOps,
      _root_.CryptoGames.CKA.ckaSamplers, _root_.CryptoGames.CKA.ckaOps,
      Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    split_ifs <;> omega
  · simp only [_root_.CryptoGames.PRFPRNG.prngOps, ckaOpC,
      exprExcessUB_v0, exprExcessUB_fst, exprExcessUB_snd, Nat.reduceAdd] at hvgE hlkE
    simp only [_root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC, _root_.CryptoGames.SM.orE,
      _root_.CryptoGames.PRFPRNG.prngOps, ckaOpC, ckaSampC,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_unit,
      exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_lt, exprExcessUB_eqN,
      exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst,
      exprExcessUB_snd, exprExcessUB_some, exprExcessUB_op,
      compExcessUB_ret, compExcessUB_bind, compExcessUB_ite, compExcessUB_sample, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.PRFPRNG.prngOps, ckaOpS,
      exprSizeW_v0, exprSizeW_fst, exprSizeW_snd, Nat.reduceAdd] at hvgS hlkS
    simp only [_root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC, _root_.CryptoGames.SM.orE,
      _root_.CryptoGames.PRFPRNG.prngOps, ckaOpS, ckaSampS,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_unit, exprSizeW_bool, exprSizeW_nat,
      exprSizeW_none, exprSizeW_lt, exprSizeW_eqN, exprSizeW_not, exprSizeW_and, exprSizeW_ite,
      exprSizeW_pair, exprSizeW_fst, exprSizeW_snd, exprSizeW_some, exprSizeW_op,
      compSizeW_ret, compSizeW_bind, compSizeW_ite, compSizeW_sample, Nat.reduceAdd]
    omega


set_option linter.unusedSimpArgs false in
theorem initFSMultiDFBucketPaperEStateC_bounds (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} :
    (_root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC (ckaInitA := ckaInitA)
      (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L 4 qep tL par (Γ' := [.unit]) (.bool false)).cost ≤
      2000 * L + bits (qep + 1) + 25 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 12000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L 4 qep tL par (Γ' := [.unit]) (.bool false)) ≤
      300 * L + 6000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (_root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC (ckaInitA := ckaInitA)
        (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
        (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
        (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
        (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L 4 qep tL par (Γ' := [.unit]) (.bool false)) ≤
      70 * bits L + bits (qep + 1) + 25 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 20000 := by
  let Γ3 : List (Ty S_cka) := .base .kc :: .base .kr :: .bool :: [.unit]
  let Γ4 : List (Ty S_cka) := .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mbHsTy :: Γ3
  have hrt := rootFSMultiDFBucketPaperC_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
    (qC := qC) (qS := qS) B0 L qep tL par (Γ' := Γ3)
    _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsEmptyE (.nat 0) (.bool false)
    (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.lamI .unit)
    (Expr.op (O := OO_cka) _root_.CryptoGames.CKA.CKAOp.prngInit .v1)
  have hrg := regSessOptMultiDFBucketE_bounds (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 L tL (Γ' := Γ4)
    (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0)))
  rcases hrt with ⟨hrtC, hrtE, hrtS⟩
  rcases hrg with ⟨hrgC, hrgE, hrgS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsEmptyE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.PRFPRNG.prngSamplers, _root_.CryptoGames.PRFPRNG.prngOps,
      _root_.CryptoGames.CKA.ckaSamplers, _root_.CryptoGames.CKA.ckaOps,
      Expr.cost, v0_cost, v1_cost, bits_zero, Nat.reduceAdd] at hrtC hrgC
    simp only [_root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsEmptyE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Engine.mkPartiesE, _root_.CryptoGames.SM.Engine.vpMk,
      _root_.CryptoGames.SM.Engine.cGsInitE, _root_.CryptoGames.SM.Engine.cGsMk,
      _root_.CryptoGames.SM.Engine.esMk,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdDFIface,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface,
      _root_.CryptoGames.PRFPRNG.prngSamplers, _root_.CryptoGames.PRFPRNG.prngOps,
      _root_.CryptoGames.CKA.ckaSamplers, _root_.CryptoGames.CKA.ckaOps,
      Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, v3_cost, bits_zero,
      Nat.max_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsEmptyE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.PRFPRNG.prngOps, ckaOpC,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_unit, exprExcessUB_bool,
      exprExcessUB_nat, exprExcessUB_none, exprExcessUB_nil, exprExcessUB_pair, exprExcessUB_fst,
      exprExcessUB_snd, exprExcessUB_op, exprExcessUB_tconst, Nat.reduceAdd] at hrtE hrgE
    simp only [_root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsEmptyE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Engine.mkPartiesE, _root_.CryptoGames.SM.Engine.vpMk,
      _root_.CryptoGames.SM.Engine.cGsInitE, _root_.CryptoGames.SM.Engine.cGsMk,
      _root_.CryptoGames.SM.Engine.esMk,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdDFIface,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface,
      _root_.CryptoGames.PRFPRNG.prngOps, ckaOpC, ckaSampC,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_var,
      exprExcessUB_unit, exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none,
      exprExcessUB_nil, exprExcessUB_ite, exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_inl, exprExcessUB_inr, exprExcessUB_some, exprExcessUB_caseOpt,
      exprExcessUB_letE, exprExcessUB_op, exprExcessUB_tconst, exprExcessUB_tset,
      compExcessUB_ret, compExcessUB_bind, compExcessUB_sample,
      Nat.reduceAdd]
    omega
  · simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsEmptyE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.PRFPRNG.prngOps, ckaOpS,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_unit, exprSizeW_bool,
      exprSizeW_nat, exprSizeW_none, exprSizeW_nil, exprSizeW_pair, exprSizeW_fst,
      exprSizeW_snd, exprSizeW_op, exprSizeW_tconst, bits_zero, Nat.reduceAdd] at hrtS hrgS
    simp only [_root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsEmptyE,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsMk,
      _root_.CryptoGames.SM.Engine.mkPartiesE, _root_.CryptoGames.SM.Engine.vpMk,
      _root_.CryptoGames.SM.Engine.cGsInitE, _root_.CryptoGames.SM.Engine.cGsMk,
      _root_.CryptoGames.SM.Engine.esMk,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdDFIface,
      _root_.CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface,
      _root_.CryptoGames.PRFPRNG.prngOps, ckaOpS, ckaSampS,
      exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_v3, exprSizeW_var,
      exprSizeW_unit, exprSizeW_bool, exprSizeW_nat, exprSizeW_none,
      exprSizeW_nil, exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd,
      exprSizeW_inl, exprSizeW_inr, exprSizeW_some, exprSizeW_caseOpt,
      exprSizeW_letE, exprSizeW_op, exprSizeW_tconst, exprSizeW_tset,
      compSizeW_ret, compSizeW_bind, compSizeW_sample,
      bits_zero, Nat.reduceAdd]
    omega

set_option linter.unusedSimpArgs false in
theorem bucketMultiFinish_bounds (L B0 qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool)
    {qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} :
    let R := _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen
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
  have hAuth := cAuthOKE_any_cost_le (O' := OO_cka) (vpT := mVpTy) L 3 (by omega)
    (Γ' := Γf) (_root_.CryptoGames.SM.Engine.optNatLit tL) .v0
    (_root_.CryptoGames.SM.Engine.esG (hsT := mbHsTy) (.fst .v1))
  have hOpt : (_root_.CryptoGames.SM.Engine.optNatLit (O' := OO_cka) (Γ' := Γf) tL).cost ≤
      bits (tL.getD 0) + 2 := by
    cases tL <;> simp only [_root_.CryptoGames.SM.Engine.optNatLit, Option.getD, Expr.cost, bits_zero] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [_root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen]
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
      esG_cost, esH_cost, esAbort_cost, _root_.CryptoGames.SM.Engine.cGsWin,
      Comp.cost, Expr.cost, dsl_cost, v0_cost, v1_cost, Nat.reduceAdd] at hAuth ⊢
    omega
  · dsimp only [_root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen]
    simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
      _root_.CryptoGames.SM.Engine.cAuthOKE, _root_.CryptoGames.SM.Engine.cCanonE,
      _root_.CryptoGames.SM.validGuessE, _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.optNatEqE,
      _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq,
      _root_.CryptoGames.SM.receiverOfE, _root_.CryptoGames.SM.Engine.esAbort, _root_.CryptoGames.SM.Engine.cGsWin,
      _root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.cGsLeaks,
      _root_.CryptoGames.SM.Engine.cGsCorrs, optNatLit_excessUB,
      exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_v2, exprExcessUB_v3, exprExcessUB_var,
      exprExcessUB_bool, exprExcessUB_nat, exprExcessUB_none, exprExcessUB_add, exprExcessUB_modK,
      exprExcessUB_lt, exprExcessUB_eqN, exprExcessUB_not, exprExcessUB_and, exprExcessUB_ite,
      exprExcessUB_pair, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_some, exprExcessUB_caseOpt,
      exprExcessUB_letE, exprExcessUB_anyB, exprExcessUB_foldrB, compExcessUB_ret, compExcessUB_bind,
      compExcessUB_ite, compExcessUB_caseOpt, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
    omega
  · dsimp only [_root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen]
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    cases tL <;> ·
      simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketHsLfWin,
        _root_.CryptoGames.SM.Engine.cAuthOKE, _root_.CryptoGames.SM.Engine.cCanonE,
        _root_.CryptoGames.SM.validGuessE, _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.optNatEqE,
        _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq,
        _root_.CryptoGames.SM.receiverOfE, Option.getD, _root_.CryptoGames.SM.Engine.optNatLit,
        _root_.CryptoGames.SM.Engine.esAbort, _root_.CryptoGames.SM.Engine.cGsWin,
        _root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.cGsLeaks,
        _root_.CryptoGames.SM.Engine.cGsCorrs,
        exprSizeW_v0, exprSizeW_v1, exprSizeW_v2, exprSizeW_v3, exprSizeW_var, exprSizeW_bool,
        exprSizeW_nat, exprSizeW_none, exprSizeW_add, exprSizeW_modK, exprSizeW_lt, exprSizeW_eqN,
        exprSizeW_not, exprSizeW_and, exprSizeW_ite, exprSizeW_pair, exprSizeW_fst, exprSizeW_snd,
        exprSizeW_some, exprSizeW_caseOpt, exprSizeW_letE, exprSizeW_anyB, exprSizeW_foldrB,
        compSizeW_ret, compSizeW_bind, compSizeW_ite, compSizeW_caseOpt,
        bits_zero, bits_one, bits_two, bits_three, bits_four, Nat.reduceAdd]
      omega


end BucketMultiInitFinish

end Computational.Proofs.WordRAM.Session.OuterDFSimHCostFs
