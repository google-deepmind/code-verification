/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFs -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedFig8.BundlesAuxSize
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2DeliverCost
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.SessionCostedFig8.SizeWSimp
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
import Computational.Proofs.ReductionDsl.Fig8WeightedParts
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.CostWBounds
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.GameHop.ReductionDsl.CostUB
import Computational.Proofs.ReductionDsl.Notation
import Mathlib.Data.Nat.Log
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Stage-2 Multi-Session FS-AEAD Atomic Program Bounds (`[B7]` & `[B7] × [B8]`)

Compiles the multi-session `SM.specDF` FS-AEAD reductions (`redFSAuthDFMultiProg`,
`redFSAuthDFMultiBucketProg`, `redFSAuthDFPaperMultiProg`, `redFSAuthDFShiftedPaperMultiProg`,
`redFSAuthDFShiftedDir2PaperMultiProg`, and `redFSAuthDFPaperMultiBucketProg`) via
`BundlesMultiFs.compileFsMultiDFAtomic` and proves `GRedBounded` within `ratchetCostBudget q qep`.
-/

namespace Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds

open Computational.Proofs.SessionCostedFig8.DFProgFsStage2DeliverCost (
  implECDF_multi_compCostW_le implECDFShiftedPaperGen_multi_compCostW_le)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (
  coinBranchRed coinBranchRed_eval coinBranchRed_compCostW coinBranchRed_totalQueries_le
  coinBranchRed_compSizeW coinBranchRed_compListMNodes coinBranchRed_compQueryCount
  ckaCoinBranchDFRed ckaCoinBranchDFRed_eval ckaCoinBranchDFRed_eval_sampleT
  ckaCoinBranchDFRed_isQueryBoundP redFSAuthDFMultiAtomicProg redFSAuthDFMultiBucketAtomicProg
  redFSAuthDFPaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFPaperMultiBucketAtomicProg_eq_compile)

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM.Construction (Header healEpoch redFSAuthDFMultiProg
  redFSAuthDFMultiBucketProg redFSAuthDFPaperMultiProg redFSAuthDFPaperMultiBucketProg
  redFSAuthDFPaperMultiBucketModeProg fsaeadMultiHeaderAdIface)
open _root_.ReductionDsl (Sig Ops Ty Var Env Expr Comp Iface GameCodec CostedReduction
  fsaeadHeaderIface fig8SmCodecDF bits reductionSizeBudget bits_le_succ liftRen)
open Computational.Proofs.GameHop.ReductionDsl.CostUB (exprCostUB exprCost_le_costUB
  compCostUB compCost_le_costUB)
open scoped Computational.Proofs.ReductionDsl.Notation
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
local notation "Bytes" => List (BitVec 8)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun CKASamp)
open _root_.CryptoGames.PRFPRNG (prngSMCodecDF)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpS ckaSampS ckaQueryS exprSizeW compSizeW)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFs (compileFsMultiDFAtomic
  compileFsMultiDFAtomic_gRedBounded)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (fsMultiQueryC fsMultiQueryS
  compListMNodes compQueryCount)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyFsStage2AtomicProg_gRedBounded)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiGenProg redFSAuthDFShiftedPaperMultiProg
  redFSAuthDFShiftedDir2PaperMultiProg)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded authOutE_cost_le
  bits_succ_le cGsEpoch_cost cGsSt_cost esAbort_cost esG_cost esH_cost isSomeE_cost pGet_cost
  v0_cost v1_cost v2_cost v3_cost v4_cost v5_cost v6_cost)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (HooksExcessBounded ckaOpC ckaSampC
  compCostW_le_cost_add_excessUB compExcessUB exprExcessUB optNatLit_excessUB
  pureEngineExprs_excessUB rangeListC_excessUB vSendC_excessUB_le)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound compCostW_le_of_parts
  bits_le_add_one)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded
  bits_four bits_one bits_three bits_two bits_zero fsTransFindE_sizeW_le implEC_sizeW_le
  pureEngineExprs_sizeW_le rangeListC_sizeW)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)
open Computational.Proofs.SessionCostedFig8.CostWEngine (compCostW_caseSum_le)

private theorem compCostW_bind_ret_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec}
    {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {a r : Ty S'}
    (e : Expr O' Γ' a) (k : Comp O' I' (a :: Γ') r)
    {ce ck : ℕ} (he : exprCostW opC e ≤ ce) (hk : compCostW opC sC qC k ≤ ck) :
    compCostW opC sC qC (.bind (.ret e) k) ≤ ce + ck + 2 := by
  simp only [compCostW]; omega

private theorem cost_bind_ret_le_costUB {S : Sig} {O : Ops S} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S TSpec} {Γ' : List (Ty S)} {t u : Ty S}
    (e : Expr O Γ' t) (k : Comp O I' (t :: Γ') u) :
    (Comp.bind (.ret e) k).cost ≤ e.cost + compCostUB k + 2 := by
  have hk := compCost_le_costUB k; simp only [Comp.cost]; omega

private theorem bind_ret_bucketInit_bounds {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ}
    {qC : I'.Tag → ℕ} {opS : O'.Op → ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ} {σ : Ty S'}
    (c : Comp O' I' [.unit] σ) :
    (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))).cost ≤ c.cost + 8 ∧
    compExcessUB opC sC qC (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      compExcessUB opC sC qC c ∧
    compSizeW opS sS qS (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      compSizeW opS sS qS c + 10 :=
  ⟨by simp only [Comp.cost, Expr.cost, v0_cost]; omega, by rdsl_excess_le, by rdsl_sizeW_le⟩

private theorem bind_ret_bucketInit_compCostW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ}
    {qC : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) {A B : ℕ}
    (hC : c.cost ≤ A) (hE : compExcessUB opC sC qC c ≤ B) :
    compCostW opC sC qC (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤
      A + 8 + B :=
  (compCostW_le_cost_add_excessUB opC sC qC _).trans
    (Nat.add_le_add ((bind_ret_bucketInit_bounds (opC := opC) (sC := sC) (qC := qC)
        (opS := fun _ => 0) (sS := fun _ => 0) (qS := fun _ => 0) c).1.trans (Nat.add_le_add_right hC 8))
      ((bind_ret_bucketInit_bounds (opC := opC) (sC := sC) (qC := qC)
        (opS := fun _ => 0) (sS := fun _ => 0) (qS := fun _ => 0) c).2.1.trans hE))

private theorem bind_ret_bucketInit_compSizeW_le {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opS : O'.Op → ℕ} {sS : I'.smp.Samp → ℕ}
    {qS : I'.Tag → ℕ} {σ : Ty S'} (c : Comp O' I' [.unit] σ) {A : ℕ}
    (hS : compSizeW opS sS qS c ≤ A) :
    compSizeW opS sS qS (Comp.bind c (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) ≤ A + 10 :=
  (bind_ret_bucketInit_bounds (opC := fun _ => 0) (sC := fun _ => 0) (qC := fun _ => 0)
    (opS := opS) (sS := sS) (qS := qS) c).2.2.trans (Nat.add_le_add_right hS 10)

private theorem compCostW_le_of_cost_excess {S' : Sig} {O' : Ops S'} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S' TSpec} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ}
    {qC : I'.Tag → ℕ} {Γ t} (c : Comp O' I' Γ t) {A B : ℕ}
    (hC : c.cost ≤ A) (hE : compExcessUB opC sC qC c ≤ B) :
    compCostW opC sC qC c ≤ A + B :=
  (compCostW_le_cost_add_excessUB opC sC qC c).trans (Nat.add_le_add hC hE)

private theorem fsMultiQueryC_bounds_all (qep qR B0 : ℕ) :
    fsMultiQueryC qep qR B0 .cs ≤ 50000 + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 ∧
    fsMultiQueryC qep qR B0 .tr ≤ 2000000 + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 ∧
    fsMultiQueryC qep qR B0 .ch ≤ 2000000 + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 ∧
    fsMultiQueryC qep qR B0 .dl ≤ 3500000 + 6 * bits (qep + 1) + 2500 * qR + 10 * B0 ∧
    fsMultiQueryC qep qR B0 .ij ≤ 3500000 + 6 * bits (qep + 1) + 2500 * qR + 10 * B0 := by
  rw [BundlesMultiFsBase.fsMultiQueryC_cs, BundlesMultiFsBase.fsMultiQueryC_tr,
      BundlesMultiFsBase.fsMultiQueryC_ch, BundlesMultiFsBase.fsMultiQueryC_dl,
      BundlesMultiFsBase.fsMultiQueryC_ij]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem bits_le_bits_succ_add15 {x q : ℕ} (hx : x ≤ 32768 * (q + 1)) :
    bits x ≤ bits (q + 1) + 15 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [bits_zero]; omega
  · unfold _root_.ReductionDsl.bits; by_contra hlt
    have hp1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 (q + 1) + 16 ≤ Nat.log 2 x by omega)
    have hp2 := Nat.pow_log_le_self 2 hx0
    have hp3 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q + 1)
    have hp4 : 2 ^ (Nat.log 2 (q + 1) + 16) = 2 ^ (Nat.log 2 (q + 1) + 1) * 32768 := by
      rw [show Nat.log 2 (q + 1) + 16 = (Nat.log 2 (q + 1) + 1) + 15 by omega, Nat.pow_add]
    omega

private theorem bits_add_le_add (n : ℕ) : ∀ k, bits (n + k) ≤ bits n + k
  | 0 => le_rfl
  | k + 1 => (bits_succ_le (n + k)).trans (by have := bits_add_le_add n k; omega)

private theorem healEpoch_le_add3 {tL : Option ℕ} {m : ℕ} (h : tL.getD 0 ≤ m) :
    healEpoch tL ≤ m + 3 := by cases tL <;> simp [healEpoch] at h ⊢; omega

private theorem le_fig8AtomicStepBound_parts (q qepC B0 Lbq X : ℕ)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (hLbq : Lbq ≤ (q + 1) * (3 * bits qepC + 60))
    (h : X ≤ 100000 * (q + 1) + Lbq + 120 * B0 + 200 * bits qepC + 25000000) :
    X ≤ fig8AtomicStepBound q qepC := by
  unfold fig8AtomicStepBound; dsimp only; subst hB0; omega

private theorem le_fig8AtomicStepBound_linear_B0 (q qepC B0 X : ℕ)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (h : X ≤ 25000000 + 100000 * q + 200 * bits qepC + 120 * B0) :
    X ≤ fig8AtomicStepBound q qepC :=
  le_fig8AtomicStepBound_parts q qepC B0 0 X hB0 (Nat.zero_le _) (by omega)

private theorem two_mul_bits_succ_add25_le_ratchet (q qep : ℕ) :
    2 * bits (q + 1) + 25 ≤ bits (ratchetCostBudget q qep) := by
  have hpow : 2 ^ Nat.log 2 (q + 1) ≤ q + 1 := Nat.pow_log_le_self 2 (by omega)
  have hsq : 2 ^ (2 * Nat.log 2 (q + 1) + 26) ≤ ratchetCostBudget q qep := by
    unfold ratchetCostBudget maxForwardJumps
    have hexp : 2 ^ (2 * Nat.log 2 (q + 1) + 26) = 2 ^ 12 * ((2 ^ Nat.log 2 (q + 1)) ^ 2) * 16384 := by
      rw [show 2 * Nat.log 2 (q + 1) + 26 = 2 * Nat.log 2 (q + 1) + 12 + 14 by omega,
        Nat.pow_add, Nat.pow_add, Nat.mul_comm 2 (Nat.log 2 (q + 1)), Nat.pow_mul]; ring
    rw [hexp]
    have hpow2 : (2 ^ Nat.log 2 (q + 1)) ^ 2 ≤ (q + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hpow hpow
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 12) hpow2) (by omega)
  have hlog := Nat.le_log_of_pow_le (by omega) hsq
  unfold _root_.ReductionDsl.bits; omega

private theorem le_size_bound_of_bR {X q qepC : ℕ}
    (h : ∀ bR, 2 * bits (q + 1) + 25 ≤ bR → X ≤ 1400000 + 810 * bR) :
    X ≤ 1400000 + 810 * bits (ratchetCostBudget q qepC) :=
  h (bits (ratchetCostBudget q qepC)) (two_mul_bits_succ_add25_le_ratchet q qepC)

private theorem bucket_bit_facts {q qepC qR : ℕ} {tL : Option ℕ}
    (hqepC : qepC ≤ q + 11) (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    bits (tL.getD 0) ≤ bits qepC + 3 ∧ bits (healEpoch tL) ≤ bits qepC + 5 ∧
    bits B0 ≤ bits (q + 1) + 15 ∧ bits (qepC + qR + B0 + 1) ≤ bits (q + 1) + 15 ∧
    bits (qepC + 1) ≤ bits (q + 1) + 11 ∧ bits (tL.getD 0) ≤ bits (q + 1) + 13 ∧
    bits (healEpoch tL) ≤ bits (q + 1) + 16 ∧ bits qepC ≤ bits (q + 1) + 11 := by
  intro B0
  have hmfj : maxForwardJumps = 25000 := rfl
  have htL0 : tL.getD 0 ≤ qepC + 3 := by cases tL with | none => simp | some x => exact htL x rfl
  have hhe0 : healEpoch tL ≤ qepC + 5 := by
    cases tL with | none => simp [healEpoch] | some x => have := htL x rfl; simp only [healEpoch]; omega
  refine ⟨(bits_mono htL0).trans (bits_add_le_add qepC 3),
    (bits_mono hhe0).trans (bits_add_le_add qepC 5),
    bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega),
    bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega),
    (bits_mono (by omega : qepC + 1 ≤ (q + 1) + 11)).trans (bits_add_le_add (q + 1) 11),
    (bits_mono (by omega : tL.getD 0 ≤ (q + 1) + 13)).trans (bits_add_le_add (q + 1) 13),
    (bits_mono (by omega : healEpoch tL ≤ (q + 1) + 16)).trans (bits_add_le_add (q + 1) 16),
    (bits_mono (by omega : qepC ≤ (q + 1) + 11)).trans (bits_add_le_add (q + 1) 11)⟩

section MultiFsAllBounds

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => _root_.CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  _root_.CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "mHsTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mEsTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiDFBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbEsTy" =>
  _root_.CryptoGames.SM.Construction.fsMultiDFBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrT" => _root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtT" => _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqT" => _root_.CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqdfT" => _root_.CryptoGames.CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E

local syntax:max "cka!" ident : term
local syntax:max "ckas!" ident : term
local macro_rules
  | `(cka! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))
  | `(ckas! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK))

/-! ### 1. Shared Multi-Session Helper Bounds -/

private theorem tableLookupE_bounds (B0 L : ℕ) {Γ'}
    (tblE : Expr OO_cka Γ' (.list (_root_.CryptoGames.SM.Construction.fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (ikE : Expr OO_cka Γ' (.base .i)) :
    (cka! _root_.CryptoGames.SM.Construction.tableLookupE L tblE ikE).cost ≤ tblE.cost + ikE.cost + 30 * L + 20 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.tableLookupE L tblE ikE) ≤
      exprExcessUB (ckaOpC B0) tblE + exprExcessUB (ckaOpC B0) ikE + 10 * L ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.tableLookupE L tblE ikE) ≤
      exprSizeW (ckaOpS B0) tblE + exprSizeW (ckaOpS B0) ikE + bits L + 400 := by
  rdsl_ub!

private theorem lookupMultiFC_bounds (B0 L : ℕ) {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ikE : Expr OO_cka Γ' (.base .i)) :
    (ckas! _root_.CryptoGames.SM.Construction.lookupMultiFC L hE ikE).cost ≤ hE.cost + ikE.cost + 30 * L + 80 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC (ckas! _root_.CryptoGames.SM.Construction.lookupMultiFC L hE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ikE + 10 * L + 210 ∧
    compSizeW (ckaOpS B0) ckaSampS qS (ckas! _root_.CryptoGames.SM.Construction.lookupMultiFC L hE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ikE + bits L + 800 := by
  rdsl_ub! using [cka! tableLookupE_bounds B0]

private theorem regSessMultiE_bounds (B0 L : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ikE : Expr OO_cka Γ' (.base .i)) :
    (cka! _root_.CryptoGames.SM.Construction.regSessMultiE L hE ikE).cost ≤ hE.cost + ikE.cost + 90 * L + 120 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.regSessMultiE L hE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ikE + 20 * L ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.regSessMultiE L hE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ikE + 4 * bits L + 900 := by
  rdsl_ub!

private theorem regSessOptMultiE_bounds (B0 L : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (cka! _root_.CryptoGames.SM.Construction.regSessOptMultiE L hE sidE).cost ≤ hE.cost + sidE.cost + 180 * L + 280 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.regSessOptMultiE L hE sidE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) sidE + 40 * L ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.regSessOptMultiE L hE sidE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) sidE + 8 * bits L + 1900 := by
  rdsl_ub! using [cka! regSessMultiE_bounds B0]

private theorem rootFSMultiC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (tE : Expr OO_cka Γ' .nat)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiC L mo hE tE ikE σE).cost ≤
      hE.cost + tE.cost + ikE.cost + σE.cost + 30 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 260 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiC L mo hE tE ikE σE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE +
        exprExcessUB (ckaOpC B0) ikE + exprExcessUB (ckaOpC B0) σE + 10 * L + 1200 ∧
    compSizeW (ckaOpS B0) ckaSampS qS (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiC L mo hE tE ikE σE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        exprSizeW (ckaOpS B0) σE + bits L + 4 * bits mo.tStar + 4 * bits mo.tH + 3800 := by
  rdsl_ub! using [ckas! lookupMultiFC_bounds B0 (qC := qC) (qS := qS)]

private theorem fsTransFindE_bounds (B0 L : ℕ) {Γ'}
    (trE : Expr OO_cka Γ' (.list (_root_.CryptoGames.SM.Construction.fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (hcE : Expr OO_cka Γ' hdrCtT) :
    (cka! _root_.CryptoGames.SM.Construction.fsTransFindE L trE hcE).cost ≤ trE.cost + hcE.cost + 55 * L + 20 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.fsTransFindE L trE hcE) ≤
      exprExcessUB (ckaOpC B0) trE + exprExcessUB (ckaOpC B0) hcE + 150 * L ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.fsTransFindE L trE hcE) ≤
      exprSizeW (ckaOpS B0) trE + exprSizeW (ckaOpS B0) hcE + bits L + 700 := by
  rdsl_ub!

private theorem fsTransFilterE_bounds (B0 L : ℕ) {Γ'}
    (trE : Expr OO_cka Γ' (.list (_root_.CryptoGames.SM.Construction.fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (dropE : Expr OO_cka Γ' .nat) :
    (cka! _root_.CryptoGames.SM.Construction.fsTransFilterE L trE dropE).cost ≤ trE.cost + dropE.cost + 15 * L + 15 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.fsTransFilterE L trE dropE) ≤
      exprExcessUB (ckaOpC B0) trE + exprExcessUB (ckaOpC B0) dropE ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.fsTransFilterE L trE dropE) ≤
      exprSizeW (ckaOpS B0) trE + exprSizeW (ckaOpS B0) dropE + bits L + 100 := by
  rdsl_ub!

private theorem unliftMultiVRE_bounds (B0 L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO_cka Γ' (.list .nat)) :
    (cka! _root_.CryptoGames.SM.Construction.unliftMultiVRE L vRE rngE).cost ≤ vRE.cost + rngE.cost + 220 * L + 30 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.unliftMultiVRE L vRE rngE) ≤
      exprExcessUB (ckaOpC B0) vRE + exprExcessUB (ckaOpC B0) rngE ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.unliftMultiVRE L vRE rngE) ≤
      exprSizeW (ckaOpS B0) vRE + exprSizeW (ckaOpS B0) rngE + bits L + 100 := by
  rdsl_ub!

private theorem anyExtMultiDFVRE_bounds (B0 L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Expr OO_cka Γ' (.list .nat)) :
    (cka! _root_.CryptoGames.SM.Construction.anyExtMultiDFVRE L vRE rngE).cost ≤ vRE.cost + rngE.cost + 100 * L + 50 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.anyExtMultiDFVRE L vRE rngE) ≤
      exprExcessUB (ckaOpC B0) vRE + exprExcessUB (ckaOpC B0) rngE ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.anyExtMultiDFVRE L vRE rngE) ≤
      exprSizeW (ckaOpS B0) vRE + exprSizeW (ckaOpS B0) rngE + bits L + 100 := by
  rdsl_ub!

/-! ### 2. Multi-Session Hook, Init, and Finish Bounds (`hooksFSMultiC`, `hooksFSMultiDFC`) -/

private theorem fsMultiStartSendC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiStartSendC L mo hE ctxE pE tE γE σE rE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + γE.cost + σE.cost + rE.cost) +
        1400 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 3000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiStartSendC L mo hE ctxE pE tE γE σE rE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) γE + exprExcessUB (ckaOpC B0) σE +
        exprExcessUB (ckaOpC B0) rE) + 350 * L + 3000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiStartSendC L mo hE ctxE pE tE γE σE rE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) γE + exprSizeW (ckaOpS B0) σE +
        exprSizeW (ckaOpS B0) rE) + 65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + 24000 := by
  rdsl_ub! using [ckas! rootFSMultiC_bounds B0 (qC := qC) (qS := qS), cka! regSessOptMultiE_bounds B0]

private theorem fsMultiStartRecvC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode) (gMain : Bool)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (tnE : Expr OO_cka Γ' (.base .t)) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiStartRecvC L mo gMain hE ctxE pE tE γE σE tnE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + γE.cost + σE.cost + tnE.cost) + 250 * L + bits mo.tStar + 600 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiStartRecvC L mo gMain hE ctxE pE tE γE σE tnE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) γE + exprExcessUB (ckaOpC B0) σE +
        exprExcessUB (ckaOpC B0) tnE) + 60 * L + 2000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiStartRecvC L mo gMain hE ctxE pE tE γE σE tnE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) γE + exprSizeW (ckaOpS B0) σE +
        exprSizeW (ckaOpS B0) tnE) + 10 * bits L + bits mo.tStar + 8000 := by
  rdsl_ub! using [ckas! lookupMultiFC_bounds B0 (qC := qC) (qS := qS), cka! regSessMultiE_bounds B0]

private theorem fsMultiDFStartRecvC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (tnE : Expr OO_cka Γ' (.base .t)) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFStartRecvC L mo hE ctxE pE tE γE σE tnE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + γE.cost + σE.cost + tnE.cost) + 250 * L + bits mo.tStar + 600 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFStartRecvC L mo hE ctxE pE tE γE σE tnE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) γE + exprExcessUB (ckaOpC B0) σE +
        exprExcessUB (ckaOpC B0) tnE) + 60 * L + 2000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFStartRecvC L mo hE ctxE pE tE γE σE tnE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) γE + exprSizeW (ckaOpS B0) σE +
        exprSizeW (ckaOpS B0) tnE) + 10 * bits L + bits mo.tStar + 8000 := by
  rdsl_ub! using [ckas! lookupMultiFC_bounds B0 (qC := qC) (qS := qS), cka! regSessMultiE_bounds B0]

private theorem fsMultiFsSendC_bounds (B0 Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (ssvE : Expr OO_cka Γ' (.sum (.base .ss) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (mE : Expr OO_cka Γ' (.base .msg)) (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + ssvE.cost + hdrE.cost + mE.cost + pairE.cost) + 2000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ssvE + exprExcessUB (ckaOpC B0) hdrE +
        exprExcessUB (ckaOpC B0) mE + exprExcessUB (ckaOpC B0) pairE) + qC .cs + qC .tr + qC .ch + 762000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ssvE + exprSizeW (ckaOpS B0) hdrE +
        exprSizeW (ckaOpS B0) mE + exprSizeW (ckaOpS B0) pairE) + qS .cs + qS .tr + qS .ch + 6000 := by
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  cases la <;> rdsl_ub! using [hΔb]

private theorem fsMultiDFFsSendC_bounds (B0 Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (ssvE : Expr OO_cka Γ' (.sum (.base .ss) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (mE : Expr OO_cka Γ' (.base .msg)) (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + ssvE.cost + hdrE.cost + mE.cost + pairE.cost) + 2000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ssvE + exprExcessUB (ckaOpC B0) hdrE +
        exprExcessUB (ckaOpC B0) mE + exprExcessUB (ckaOpC B0) pairE) + qC .cs + qC .tr + qC .ch + 762000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ssvE + exprSizeW (ckaOpS B0) hdrE +
        exprSizeW (ckaOpS B0) mE + exprSizeW (ckaOpS B0) pairE) + qS .cs + qS .tr + qS .ch + 6000 := by
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  rdsl_ub! using [hΔb]

private theorem fsMultiFsRecvC_cost (L B Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1) {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (recE : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    (_root_.CryptoGames.SM.Construction.fsMultiFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + rsvE.cost + hdrE.cost + eE.cost + recE.cost) +
        300 * L + (B + 1) + 2900 := by
  have hB := bits_le_add_one B
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  cases la <;> rdsl_ub! using [hΔb, cka! fsTransFindE_bounds 0, cka! fsTransFilterE_bounds 0]

private theorem fsMultiFsRecvC_excess (B0 L B Δcka : ℕ) (la : Bool)
    {qC : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (recE : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    compExcessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.fsMultiFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) rsvE + exprExcessUB (ckaOpC B0) hdrE +
        exprExcessUB (ckaOpC B0) eE + exprExcessUB (ckaOpC B0) recE) +
        750 * L + 20 * B0 + 3 * bits B + qC .cs + qC .dl + qC .ij + 2725000 := by
  cases la <;> rdsl_ub! using [cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0]

private theorem fsMultiFsRecvC_size (B0 L B Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1)
    {qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (recE : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    compSizeW (ckaOpS B0) ckaSampS qS
      (_root_.CryptoGames.SM.Construction.fsMultiFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) rsvE + exprSizeW (ckaOpS B0) hdrE +
        exprSizeW (ckaOpS B0) eE + exprSizeW (ckaOpS B0) recE) +
        6 * bits B0 + 4 * bits B + 7 * bits L + qS .cs + qS .dl + qS .ij + 10500 := by
  have hΔb : bits (2 + Δcka) ≤ 3 := by rcases (by omega : Δcka = 0 ∨ Δcka = 1) with rfl | rfl <;> decide
  cases la <;> rdsl_ub! using [hΔb, cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0]

private theorem fsMultiFsRecvC_bounds (B0 L B Δcka : ℕ) (la : Bool) (hΔ : Δcka ≤ 1)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (recE : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    (_root_.CryptoGames.SM.Construction.fsMultiFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + rsvE.cost + hdrE.cost + eE.cost + recE.cost) +
        300 * L + (B + 1) + 2900 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (_root_.CryptoGames.SM.Construction.fsMultiFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) rsvE + exprExcessUB (ckaOpC B0) hdrE +
        exprExcessUB (ckaOpC B0) eE + exprExcessUB (ckaOpC B0) recE) +
        750 * L + 20 * B0 + 3 * bits B + qC .cs + qC .dl + qC .ij + 2725000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (_root_.CryptoGames.SM.Construction.fsMultiFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) rsvE + exprSizeW (ckaOpS B0) hdrE +
        exprSizeW (ckaOpS B0) eE + exprSizeW (ckaOpS B0) recE) +
        6 * bits B0 + 4 * bits B + 7 * bits L + qS .cs + qS .dl + qS .ij + 10500 :=
  ⟨fsMultiFsRecvC_cost L B Δcka la hΔ hE ctxE pE tE rsvE hdrE eE recE,
   fsMultiFsRecvC_excess B0 L B Δcka la hE ctxE pE tE rsvE hdrE eE recE,
   fsMultiFsRecvC_size B0 L B Δcka la hΔ hE ctxE pE tE rsvE hdrE eE recE⟩

private theorem fsMultiDFFsRecvC_bounds (B0 L B : ℕ) (la : Bool)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (recE : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + rsvE.cost + hdrE.cost + eE.cost + recE.cost) +
        250 * L + (B + 1) + 2500 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) rsvE + exprExcessUB (ckaOpC B0) hdrE +
        exprExcessUB (ckaOpC B0) eE + exprExcessUB (ckaOpC B0) recE) +
        500 * L + 20 * B0 + 3 * bits B + qC .dl + qC .ij + 2720000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) rsvE + exprSizeW (ckaOpS B0) hdrE +
        exprSizeW (ckaOpS B0) eE + exprSizeW (ckaOpS B0) recE) +
        6 * bits B0 + 4 * bits B + 6 * bits L + qS .dl + qS .ij + 10000 := by
  have hB := bits_le_add_one B
  rdsl_ub! using [cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0]

private theorem fsMultiRevealC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode) (la : Bool)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiRevealC L mo la hE ctxE pE vpE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + vpE.cost) + 360 * L + bits mo.tStar + 1000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiRevealC L mo la hE ctxE pE vpE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) vpE) + qC .cs + 1000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiRevealC L mo la hE ctxE pE vpE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) vpE) + 4 * bits L + bits mo.tStar + qS .cs + 4000 := by
  cases la <;> rdsl_ub! using [cka! unliftMultiVRE_bounds B0]

private theorem fsMultiDFRevealC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode) (la : Bool)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFRevealC L mo la hE ctxE pE vpE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + vpE.cost) + 360 * L + bits mo.tStar + 1000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFRevealC L mo la hE ctxE pE vpE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) vpE) + qC .cs + 1000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFRevealC L mo la hE ctxE pE vpE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) vpE) + 4 * bits L + bits mo.tStar + qS .cs + 4000 := by
  rdsl_ub! using [cka! unliftMultiVRE_bounds B0]

private theorem hooksFSMultiC_bounds (B0 L B Δcka : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    (gMain la : Bool) (hΔ : Δcka ≤ 1) (qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ) :
    HooksCostBounded (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo gMain la)
      (1400 * L + 2 * bits mo.tStar + 2 * bits mo.tH + (B + 1) + 3000) ∧
    HooksExcessBounded B0 ckaSampC qC (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo gMain la)
      (350 * L + qC .cs + 3000) (qC .cs + qC .tr + qC .ch + 762000)
      (750 * L + 20 * B0 + 3 * bits B + qC .cs + qC .dl + qC .ij + 2725000) ∧
    HooksSizeBounded B0 ckaSampS qS (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo gMain la)
      (65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + qS .cs + 24000)
      (qS .cs + qS .tr + qS .ch + 6000)
      (6 * bits B0 + 4 * bits B + 7 * bits L + qS .cs + qS .dl + qS .ij + 10500) := by
  dsimp only [_root_.CryptoGames.SM.Construction.hooksFSMultiC]
  refine ⟨⟨fun h ctx p t γv σ r => (fsMultiStartSendC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ r).1.trans (by omega),
    fun h ctx p t γv σ tn => (fsMultiStartRecvC_bounds B0 L mo gMain (qC := qC) (qS := qS) h ctx p t γv σ tn).1.trans (by omega),
    fun h ctx p t ss hdr m pair => (fsMultiFsSendC_bounds B0 Δcka la hΔ (qC := qC) (qS := qS) h ctx p t ss hdr m pair).1.trans (by omega),
    fun h ctx p t rs hdr e rec_ => (fsMultiFsRecvC_bounds B0 L B Δcka la hΔ (qC := qC) (qS := qS) h ctx p t rs hdr e rec_).1.trans (by omega),
    fun _ _ _ _ _ => by simp only [_root_.CryptoGames.SM.Construction.fsMultiCommitC, Comp.cost, Expr.cost, Nat.reduceAdd]; omega,
    fun h ctx p vp => (fsMultiRevealC_bounds B0 L mo la (qC := qC) (qS := qS) h ctx p vp).1.trans (by omega)⟩,
   ⟨fun h ctx p t γv σ r => (fsMultiStartSendC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ r).2.1.trans (by omega),
    fun h ctx p t γv σ tn => (fsMultiStartRecvC_bounds B0 L mo gMain (qC := qC) (qS := qS) h ctx p t γv σ tn).2.1.trans (by omega),
    fun h ctx p t ss hdr m pair => (fsMultiFsSendC_bounds B0 Δcka la hΔ (qC := qC) (qS := qS) h ctx p t ss hdr m pair).2.1.trans (by omega),
    fun h ctx p t rs hdr e rec_ => (fsMultiFsRecvC_bounds B0 L B Δcka la hΔ (qC := qC) (qS := qS) h ctx p t rs hdr e rec_).2.1.trans (by omega),
    fun _ _ _ _ _ => by rdsl_excess_le [_root_.CryptoGames.SM.Construction.fsMultiCommitC],
    fun h ctx p vp => (fsMultiRevealC_bounds B0 L mo la (qC := qC) (qS := qS) h ctx p vp).2.1.trans (by omega)⟩,
   ⟨fun h ctx p t γv σ r => (fsMultiStartSendC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ r).2.2.trans (by omega),
    fun h ctx p t γv σ tn => (fsMultiStartRecvC_bounds B0 L mo gMain (qC := qC) (qS := qS) h ctx p t γv σ tn).2.2.trans (by omega),
    fun h ctx p t ss hdr m pair => (fsMultiFsSendC_bounds B0 Δcka la hΔ (qC := qC) (qS := qS) h ctx p t ss hdr m pair).2.2.trans (by omega),
    fun h ctx p t rs hdr e rec_ => (fsMultiFsRecvC_bounds B0 L B Δcka la hΔ (qC := qC) (qS := qS) h ctx p t rs hdr e rec_).2.2.trans (by omega),
    fun _ _ _ _ _ => by rdsl_sizeW_le [_root_.CryptoGames.SM.Construction.fsMultiCommitC],
    fun h ctx p vp => (fsMultiRevealC_bounds B0 L mo la (qC := qC) (qS := qS) h ctx p vp).2.2.trans (by omega)⟩⟩

private theorem hooksFSMultiDFC_bounds (B0 L B Δcka : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    (la : Bool) (hΔ : Δcka ≤ 1) (qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ) :
    HooksCostBounded (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFC L B Δcka mo la)
      (1400 * L + 2 * bits mo.tStar + 2 * bits mo.tH + (B + 1) + 3000) ∧
    HooksExcessBounded B0 ckaSampC qC (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFC L B Δcka mo la)
      (350 * L + qC .cs + 3000) (qC .cs + qC .tr + qC .ch + 762000)
      (500 * L + 20 * B0 + 3 * bits B + qC .dl + qC .ij + 2720000) ∧
    HooksSizeBounded B0 ckaSampS qS (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFC L B Δcka mo la)
      (65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + qS .cs + 24000)
      (qS .cs + qS .tr + qS .ch + 6000)
      (6 * bits B0 + 4 * bits B + 6 * bits L + qS .dl + qS .ij + 10000) := by
  dsimp only [_root_.CryptoGames.SM.Construction.hooksFSMultiDFC]
  refine ⟨⟨fun h ctx p t γv σ r => (fsMultiStartSendC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ r).1.trans (by omega),
    fun h ctx p t γv σ tn => (fsMultiDFStartRecvC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ tn).1.trans (by omega),
    fun h ctx p t ss hdr m pair => (fsMultiDFFsSendC_bounds B0 Δcka la hΔ (qC := qC) (qS := qS) h ctx p t ss hdr m pair).1.trans (by omega),
    fun h ctx p t rs hdr e rec_ => (fsMultiDFFsRecvC_bounds B0 L B la (qC := qC) (qS := qS) h ctx p t rs hdr e rec_).1.trans (by omega),
    fun _ _ _ _ _ => by simp only [_root_.CryptoGames.SM.Construction.fsMultiDFCommitC, Comp.cost, Expr.cost, Nat.reduceAdd]; omega,
    fun h ctx p vp => (fsMultiDFRevealC_bounds B0 L mo la (qC := qC) (qS := qS) h ctx p vp).1.trans (by omega)⟩,
   ⟨fun h ctx p t γv σ r => (fsMultiStartSendC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ r).2.1.trans (by omega),
    fun h ctx p t γv σ tn => (fsMultiDFStartRecvC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ tn).2.1.trans (by omega),
    fun h ctx p t ss hdr m pair => (fsMultiDFFsSendC_bounds B0 Δcka la hΔ (qC := qC) (qS := qS) h ctx p t ss hdr m pair).2.1.trans (by omega),
    fun h ctx p t rs hdr e rec_ => (fsMultiDFFsRecvC_bounds B0 L B la (qC := qC) (qS := qS) h ctx p t rs hdr e rec_).2.1.trans (by omega),
    fun _ _ _ _ _ => by rdsl_excess_le [_root_.CryptoGames.SM.Construction.fsMultiDFCommitC],
    fun h ctx p vp => (fsMultiDFRevealC_bounds B0 L mo la (qC := qC) (qS := qS) h ctx p vp).2.1.trans (by omega)⟩,
   ⟨fun h ctx p t γv σ r => (fsMultiStartSendC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ r).2.2.trans (by omega),
    fun h ctx p t γv σ tn => (fsMultiDFStartRecvC_bounds B0 L mo (qC := qC) (qS := qS) h ctx p t γv σ tn).2.2.trans (by omega),
    fun h ctx p t ss hdr m pair => (fsMultiDFFsSendC_bounds B0 Δcka la hΔ (qC := qC) (qS := qS) h ctx p t ss hdr m pair).2.2.trans (by omega),
    fun h ctx p t rs hdr e rec_ => (fsMultiDFFsRecvC_bounds B0 L B la (qC := qC) (qS := qS) h ctx p t rs hdr e rec_).2.2.trans (by omega),
    fun _ _ _ _ _ => by rdsl_sizeW_le [_root_.CryptoGames.SM.Construction.fsMultiDFCommitC],
    fun h ctx p vp => (fsMultiDFRevealC_bounds B0 L mo la (qC := qC) (qS := qS) h ctx p vp).2.2.trans (by omega)⟩⟩

private theorem initFSMultiEStateC_bounds (B0 L : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'} (bE : Expr OO_cka Γ' .bool) :
    (ckas! _root_.CryptoGames.SM.Construction.initFSMultiEStateC L mo bE).cost ≤
      bE.cost + 1500 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 4000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC (ckas! _root_.CryptoGames.SM.Construction.initFSMultiEStateC L mo bE) ≤
      exprExcessUB (ckaOpC B0) bE + 350 * L + 4000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS (ckas! _root_.CryptoGames.SM.Construction.initFSMultiEStateC L mo bE) ≤
      exprSizeW (ckaOpS B0) bE + 65 * bits L + 6 * bits mo.tStar + 6 * bits mo.tH + 25000 := by
  rdsl_ub! using [ckas! rootFSMultiC_bounds B0 (qC := qC) (qS := qS), cka! regSessOptMultiE_bounds B0]

private theorem finishFSMultiE_bounds (B0 L Δ : ℕ) (pol : _root_.CryptoGames.SM.Engine.Policy)
    (la : Bool) (hΔ : Δ = 2 ∨ Δ = 3) {Γ'} (es : Expr OO_cka Γ' mEsTy) :
    (cka! _root_.CryptoGames.SM.Construction.finishFSMultiE L Δ pol la es).cost ≤
      es.cost + 100 * L + 2 * bits (pol.tL.getD 0) + 2 * bits pol.tStar + 500 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.finishFSMultiE L Δ pol la es) ≤
      exprExcessUB (ckaOpC B0) es ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.finishFSMultiE L Δ pol la es) ≤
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
      simp only [_root_.CryptoGames.SM.Construction.finishFSMultiE, Bool.false_eq_true, ↓reduceIte, hEqC, hEqE, hEqS]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [_root_.CryptoGames.SM.Construction.finishFSMultiE, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, by omega⟩
  · simp only [_root_.CryptoGames.SM.Construction.finishFSMultiE, ↓reduceIte,
      _root_.CryptoGames.SM.Construction.fsMultiHsLfWin, _root_.CryptoGames.SM.Engine.esH,
      Expr.cost, rdsl_excess, rdsl_sizeW]
    exact ⟨by omega, by omega, by omega⟩

/-! ### 3. Single-Epoch Multi-Session Program Bounds -/

private theorem implECDF_sizeW_le_local {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L qep maxSkip : ℕ) (mo : _root_.CryptoGames.SM.Construction.Mode)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.esTy
      (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' smqdfT) :
    compSizeW (ckaOpS B0) sS qS
      (_root_.CryptoGames.SM.Engine.implECDF hk L 3 qep maxSkip
        (_root_.CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy es q) ≤
      60 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) q) +
        9 * Ho + 2 * Hs + 3 * Hr + 100 * bits L + 25 * bits qep + 10 * bits maxSkip +
        20 * bits (mo.tL.getD 0) + 30 * bits mo.tStar + 42000 := by
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := _root_.CryptoGames.SM.Engine.esTy vpT hsT
  have him := implEC_sizeW_le hk Ho Hs Hr L qep maxSkip mo hhk (Γ' := smqT :: .prod esT smqdfT :: Γ') (.fst .v1) .v0
  have hdf := DFProgSizeBounds.deliverForgeEC_sizeW_le hk Ho Hs Hr L qep mo hhk
    (Γ' := .prod .bool (.prod hdrCtT hdrCtT) :: .prod esT smqdfT :: Γ') (.fst .v1) .v0
  simp only [rdsl_sizeW, Nat.reduceAdd] at him hdf
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.implECDF]

private theorem multiInitFinish_bounds (q qepC qR Δ : ℕ)
    (moInit moFin : _root_.CryptoGames.SM.Construction.Mode) (la : Bool)
    (hΔ : Δ = 2 ∨ Δ = 3) (htI : moInit.tStar ≤ qepC + 3) (htLI : moInit.tL.getD 0 ≤ qepC + 3)
    (htF : moFin.tStar ≤ qepC + 3) (htLF : moFin.tL.getD 0 ≤ qepC + 3) :
    let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
    let qC := fsMultiQueryC qepC qR B0; let qS := fsMultiQueryS qepC qR B0
    let cInit := Comp.bind (ckas! _root_.CryptoGames.SM.Construction.initFSMultiEStateC L moInit (Γ' := [.unit]) (.bool false))
      (Comp.ret (.pair .unit .v0))
    let cFin := Comp.ret (I := fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK) (Γ := [mEsTy, .bool])
      (cka! _root_.CryptoGames.SM.Construction.finishFSMultiE L Δ moFin.policy la .v0)
    (compCostW (ckaOpC B0) ckaSampC qC cInit + compCostW (ckaOpC B0) ckaSampC qC cFin + 100000 ≤
      fig8AtomicStepBound q qepC) ∧
    compSizeW (ckaOpS B0) ckaSampS qS cInit ≤ 65 * bits L + 6 * bits moInit.tStar + 6 * bits moInit.tH + 25020 ∧
    compSizeW (ckaOpS B0) ckaSampS qS cFin ≤ 12 * bits L + 6 * bits (moFin.tL.getD 0) + 6 * bits moFin.tStar + 520 := by
  intro L B0 qC qS cInit cFin
  have htHI : moInit.tH ≤ qepC + 6 := by have := healEpoch_le_add3 htLI; simp only [_root_.CryptoGames.SM.Construction.Mode.tH]; omega
  have htI_b : bits moInit.tStar ≤ bits qepC + 3 := (bits_mono htI).trans (bits_add_le_add qepC 3)
  have htHI_b : bits moInit.tH ≤ bits qepC + 6 := (bits_mono htHI).trans (bits_add_le_add qepC 6)
  have htF_b : bits moFin.tStar ≤ bits qepC + 3 := (bits_mono htF).trans (bits_add_le_add qepC 3)
  have htLF_b : bits (moFin.tL.getD 0) ≤ bits qepC + 3 := (bits_mono htLF).trans (bits_add_le_add qepC 3)
  rcases ckas! initFSMultiEStateC_bounds (qC := qC) (qS := qS) B0 L moInit (Γ' := [.unit]) (.bool false) with ⟨hiC, hiE, hiS⟩
  rcases cka! finishFSMultiE_bounds B0 L Δ moFin.policy la hΔ (Γ' := [mEsTy, .bool]) .v0 with ⟨hfC, hfE, hfS⟩
  have hpolL : moFin.policy.tL = moFin.tL := rfl; have hpolS : moFin.policy.tStar = moFin.tStar := rfl
  rw [hpolL, hpolS] at hfC hfS
  simp only [Expr.cost, v0_cost, rdsl_excess, rdsl_sizeW] at hiC hiE hiS hfC hfE hfS
  have hiW : compCostW (ckaOpC B0) ckaSampC qC cInit ≤ 1850 * L + 2 * bits moInit.tStar + 2 * bits moInit.tH + 8020 :=
    compCostW_le_of_parts (a := 1500 * L + 2 * bits moInit.tStar + 2 * bits moInit.tH + 4010) (b := 350 * L + 4010)
      (by dsimp only [cInit]; simp only [Comp.cost, Expr.cost, v0_cost]; omega)
      (by dsimp only [cInit]; rdsl_excess_le) (by omega)
  have hfW : compCostW (ckaOpC B0) ckaSampC qC cFin ≤ 100 * L + 2 * bits (moFin.tL.getD 0) + 2 * bits moFin.tStar + 520 :=
    compCostW_le_of_parts (a := 100 * L + 2 * bits (moFin.tL.getD 0) + 2 * bits moFin.tStar + 510) (b := 10)
      (by dsimp only [cFin]; simp only [Comp.cost]; omega)
      (by dsimp only [cFin]; rdsl_excess_le) (by omega)
  refine ⟨(Nat.add_le_add (Nat.add_le_add hiW hfW) le_rfl).trans
    (le_fig8AtomicStepBound_parts q qepC B0 0 _ rfl (Nat.zero_le _) (by dsimp only [L] at *; omega)),
    by dsimp only [cInit]; rdsl_sizeW_le, by dsimp only [cFin]; rdsl_sizeW_le⟩

private theorem redFSAuthDFMultiProg_bounds (q qepC qR : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ)
    (hqepC : qepC ≤ q + 11) (ht : t ≤ qepC + 3) (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
    let R := ckas! redFSAuthDFMultiProg L B0 1 qepC maxForwardJumps la tL t
    (compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.init +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.finish + 100000 ≤ fig8AtomicStepBound q qepC ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.handle + 200000 ≤ fig8AtomicStepBound q qepC) ∧
    (compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.finish + 400 ≤
        1400000 + 810 * bits (ratchetCostBudget q qepC)) ∧
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  intro L B0 R0; let mo : _root_.CryptoGames.SM.Construction.Mode := ⟨true, tL, t⟩
  let qC := fsMultiQueryC qepC qR B0; let qS := fsMultiQueryS qepC qR B0
  have hmfj : maxForwardJumps = 25000 := rfl
  have htL0 : mo.tL.getD 0 ≤ qepC + 3 := by cases tL with | none => simp [mo] | some x => exact htL x rfl
  have htH0 : mo.tH ≤ qepC + 6 := by have := healEpoch_le_add3 htL0; simp only [_root_.CryptoGames.SM.Construction.Mode.tH]; omega
  obtain ⟨hqCs, hqTr, hqCh, hqDl, hqIj⟩ := fsMultiQueryC_bounds_all qepC qR B0
  obtain ⟨hifW, hiS, hfS⟩ := ckas! multiInitFinish_bounds q qepC qR 3 mo mo la (Or.inr rfl) ht htL0 ht htL0
  rcases ckas! hooksFSMultiDFC_bounds B0 L B0 1 mo la le_rfl qC qS with ⟨hhkC, hhkE, hhkS⟩
  have hhkE' := hhkE.mono
    (Ho' := 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000)
    (Hs' := 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000)
    (Hr' := 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000)
    (by dsimp only [L, qC] at hqCs ⊢; omega) (by dsimp only [L, qC] at hqCs hqTr hqCh ⊢; omega)
    (by dsimp only [L, qC] at hqCs hqDl hqIj ⊢; omega)
  have hhdS := implECDF_sizeW_le_local (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFC L B0 1 mo la)
    _ _ _ L qepC maxForwardJumps mo hhkS (Γ' := [mEsTy, smqdfT]) .v0 .v1
  simp only [rdsl_sizeW, BundlesMultiFsBase.fsMultiQueryS_apply, qS] at hhdS
  have hbB0 := bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega : B0 ≤ 32768 * (q + 1))
  have hbqep := bits_le_bits_succ_add15 (by omega : qepC ≤ 32768 * (q + 1))
  have hbmfj := bits_le_bits_succ_add15 (by omega : maxForwardJumps ≤ 32768 * (q + 1))
  have hbtS := bits_le_bits_succ_add15 (by dsimp only [mo]; omega : mo.tStar ≤ 32768 * (q + 1))
  have hbtL := bits_le_bits_succ_add15 (by omega : mo.tL.getD 0 ≤ 32768 * (q + 1))
  have hbtH := bits_le_bits_succ_add15 (by omega : mo.tH ≤ 32768 * (q + 1))
  have hbqSum := bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega : qepC + qR + B0 + 1 ≤ 32768 * (q + 1))
  refine ⟨⟨hifW, implECDF_multi_compCostW_le _ q qepC mo ht htL0 hhkC hhkE'⟩,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hiS hhdS) hfS) le_rfl).trans
      (le_size_bound_of_bR fun bR h2bL => by dsimp only [L] at *; omega),
    (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFMultiProg_totalQueries L B0 1 qepC maxForwardJumps la tL t q).trans (by omega)⟩

private theorem redFSAuthDFPaperMultiProg_bounds (q qepC qR : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ)
    (hqepC : qepC ≤ q + 11) (ht : t ≤ qepC + 3) (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
    let R := ckas! redFSAuthDFPaperMultiProg L B0 1 qepC maxForwardJumps la tL t
    (compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.init +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.finish + 100000 ≤ fig8AtomicStepBound q qepC ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.handle + 200000 ≤ fig8AtomicStepBound q qepC) ∧
    (compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.finish + 400 ≤
        1400000 + 810 * bits (ratchetCostBudget q qepC)) ∧
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  intro L B0 R1; let mo : _root_.CryptoGames.SM.Construction.Mode := ⟨true, tL, t⟩
  let qC := fsMultiQueryC qepC qR B0; let qS := fsMultiQueryS qepC qR B0
  have hmfj : maxForwardJumps = 25000 := rfl
  have htL0 : mo.tL.getD 0 ≤ qepC + 3 := by cases tL with | none => simp [mo] | some x => exact htL x rfl
  have htH0 : mo.tH ≤ qepC + 6 := by have := healEpoch_le_add3 htL0; simp only [_root_.CryptoGames.SM.Construction.Mode.tH]; omega
  obtain ⟨hqCs, hqTr, hqCh, hqDl, hqIj⟩ := fsMultiQueryC_bounds_all qepC qR B0
  obtain ⟨hifW, hiS, hfS⟩ := ckas! multiInitFinish_bounds q qepC qR 3 mo mo la (Or.inr rfl) ht htL0 ht htL0
  rcases ckas! hooksFSMultiC_bounds B0 L B0 1 mo false la le_rfl qC qS with ⟨hhkC, hhkE, hhkS⟩
  have hhkE' := hhkE.mono
    (Ho' := 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000)
    (Hs' := 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000)
    (Hr' := 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000)
    (by dsimp only [L, qC] at hqCs ⊢; omega) (by dsimp only [L, qC] at hqCs hqTr hqCh ⊢; omega)
    (by dsimp only [L, qC] at hqCs hqDl hqIj ⊢; omega)
  have hhdS := DFProgSizeBounds.implECDFPaper_sizeW_le (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiC L B0 1 mo false la)
    _ _ _ L qepC maxForwardJumps mo hhkS (Γ' := [mEsTy, smqdfT]) .v0 .v1
  simp only [rdsl_sizeW, BundlesMultiFsBase.fsMultiQueryS_apply, qS] at hhdS
  have hbB0 := bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega : B0 ≤ 32768 * (q + 1))
  have hbqep := bits_le_bits_succ_add15 (by omega : qepC ≤ 32768 * (q + 1))
  have hbmfj := bits_le_bits_succ_add15 (by omega : maxForwardJumps ≤ 32768 * (q + 1))
  have hbtS := bits_le_bits_succ_add15 (by dsimp only [mo]; omega : mo.tStar ≤ 32768 * (q + 1))
  have hbtL := bits_le_bits_succ_add15 (by omega : mo.tL.getD 0 ≤ 32768 * (q + 1))
  have hbtH := bits_le_bits_succ_add15 (by omega : mo.tH ≤ 32768 * (q + 1))
  have hbqSum := bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega : qepC + qR + B0 + 1 ≤ 32768 * (q + 1))
  have hRi : R1.init = Comp.bind (ckas! _root_.CryptoGames.SM.Construction.initFSMultiEStateC L mo (Γ' := [.unit]) (.bool false))
      (Comp.ret (.pair .unit .v0)) := rfl
  have hRh : R1.handle = _root_.CryptoGames.SM.Engine.implECDFPaper
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiC L B0 1 mo false la) L 3 qepC maxForwardJumps
      (_root_.CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy (Γ' := [mEsTy, smqdfT]) .v0 .v1 := rfl
  have hRf : R1.finish = Comp.ret
      (I := fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK)
      (Γ := [mEsTy, .bool]) (cka! _root_.CryptoGames.SM.Construction.finishFSMultiE L 3 mo.policy la .v0) := rfl
  have hPap := DFProgBoundsPaper.implECDFPaper_costW_le (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiC L B0 1 mo false la) L 3 qepC maxForwardJumps
      (_root_.CryptoGames.SM.Engine.modeCfgEC OO_cka mo) mo.policy (Γ' := [mEsTy, smqdfT]) .v0 .v1
  have hDf := implECDF_multi_compCostW_le
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiC L B0 1 mo false la) q qepC mo ht htL0 hhkC hhkE'
  refine ⟨⟨by rw [hRi, hRf]; exact hifW, by rw [hRh]; exact (Nat.add_le_add_right hPap 200000).trans hDf⟩,
    by rw [hRi, hRh, hRf]
       exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hiS hhdS) hfS) le_rfl).trans
         (le_size_bound_of_bR fun bR h2bL => by
           clear R1 hhkC hhkE hhkE' hhkS hifW hiS hhdS hfS hRi hRh hRf hPap hDf
           dsimp only [L] at *; omega),
    (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg_totalQueries L B0 1 qepC maxForwardJumps la tL t q).trans (by omega)⟩

private theorem redFSAuthDFShiftedPaperMultiGenProg_bounds
    (q qepC qR Δcka l tStar : ℕ) (authH la : Bool)
    (haΔ : (authH = true ∧ Δcka = 1) ∨ (authH = false ∧ Δcka = 0))
    (hqepC : qepC ≤ q + 11) (hl : l ≤ qepC + 3) (htStar : tStar ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
    let R := ckas! redFSAuthDFShiftedPaperMultiGenProg L B0 Δcka qepC maxForwardJumps l tStar authH la
    (compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.init +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.finish + 100000 ≤ fig8AtomicStepBound q qepC ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.handle + 200000 ≤ fig8AtomicStepBound q qepC) ∧
    (compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.finish + 400 ≤
        1400000 + 810 * bits (ratchetCostBudget q qepC)) ∧
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  intro L B0 R2
  let moHk : _root_.CryptoGames.SM.Construction.Mode := ⟨authH, some (l - 1), tStar⟩
  let mo : _root_.CryptoGames.SM.Construction.Mode := ⟨true, some (l - 1), tStar⟩
  let qC := fsMultiQueryC qepC qR B0; let qS := fsMultiQueryS qepC qR B0
  have hΔle : Δcka ≤ 1 := by rcases haΔ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hbΔ : ((!authH) = false ∧ 2 + Δcka = 3) ∨ ((!authH) = true ∧ 2 + Δcka = 2) := by
    rcases haΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
  have hΔ23 : 2 + Δcka = 2 ∨ 2 + Δcka = 3 := by rcases haΔ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hmfj : maxForwardJumps = 25000 := rfl
  have htLHk0 : moHk.tL.getD 0 ≤ qepC + 3 := by simp [moHk]; omega
  have htL0 : mo.tL.getD 0 ≤ qepC + 3 := by simp [mo]; omega
  have htHHk0 : moHk.tH ≤ qepC + 6 := by have := healEpoch_le_add3 htLHk0; simp only [_root_.CryptoGames.SM.Construction.Mode.tH]; omega
  obtain ⟨hqCs, hqTr, hqCh, hqDl, hqIj⟩ := fsMultiQueryC_bounds_all qepC qR B0
  obtain ⟨hifW, hiS, hfS⟩ := ckas! multiInitFinish_bounds q qepC qR (2 + Δcka) moHk mo la hΔ23 htStar htLHk0 htStar htL0
  rcases ckas! hooksFSMultiC_bounds B0 L B0 Δcka moHk false la hΔle qC qS with ⟨hhkC, hhkE, hhkS⟩
  have hhkE' := hhkE.mono
    (Ho' := 3350 * L + 6 * bits (qepC + 1) + 10 * B0 + 53000)
    (Hs' := 9000 * L + 18 * bits (qepC + 1) + 30 * B0 + 4820000)
    (Hr' := 14000 * L + 18 * bits (qepC + 1) + 50 * B0 + 3 * bits B0 + 9800000)
    (by dsimp only [L, qC] at hqCs ⊢; omega) (by dsimp only [L, qC] at hqCs hqTr hqCh ⊢; omega)
    (by dsimp only [L, qC] at hqCs hqDl hqIj ⊢; omega)
  have hhdS := DFProgSizeBounds.implECDFShiftedPaperGen_sizeW_le (!authH)
    (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiC L B0 Δcka moHk false la)
    _ _ _ L l (2 + Δcka) qepC maxForwardJumps tStar mo hΔ23.symm hhkS (Γ' := [mEsTy, smqdfT]) .v0 .v1
  simp only [rdsl_sizeW, BundlesMultiFsBase.fsMultiQueryS_apply, qS] at hhdS
  have hbB0 := bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega : B0 ≤ 32768 * (q + 1))
  have hbqep := bits_le_bits_succ_add15 (by omega : qepC ≤ 32768 * (q + 1))
  have hbmfj := bits_le_bits_succ_add15 (by omega : maxForwardJumps ≤ 32768 * (q + 1))
  have hbl := bits_le_bits_succ_add15 (by omega : l ≤ 32768 * (q + 1))
  have hbt := bits_le_bits_succ_add15 (by omega : tStar ≤ 32768 * (q + 1))
  have hbtSHk := bits_le_bits_succ_add15 (by dsimp only [moHk]; omega : moHk.tStar ≤ 32768 * (q + 1))
  have hbtHHk := bits_le_bits_succ_add15 (by omega : moHk.tH ≤ 32768 * (q + 1))
  have hbtS := bits_le_bits_succ_add15 (by dsimp only [mo]; omega : mo.tStar ≤ 32768 * (q + 1))
  have hbtL := bits_le_bits_succ_add15 (by omega : mo.tL.getD 0 ≤ 32768 * (q + 1))
  have hbqSum := bits_le_bits_succ_add15 (by dsimp only [B0]; rw [hmfj]; omega : qepC + qR + B0 + 1 ≤ 32768 * (q + 1))
  refine ⟨⟨hifW, implECDFShiftedPaperGen_multi_compCostW_le (!authH) _ q qepC l (2 + Δcka) moHk mo hbΔ
      htStar htLHk0 htStar htL0 hl hhkC hhkE'⟩,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hiS hhdS) hfS) le_rfl).trans
      (le_size_bound_of_bR fun bR h2bL => by dsimp only [L] at *; omega),
    (ckas! Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg_totalQueries
      L B0 Δcka qepC maxForwardJumps l tStar authH la q).trans (by omega)⟩

/-! ### 4. Bucket Multi-Session Helper & Hook Bounds -/

private theorem optNatLit_bounds (B0 : ℕ) {Γ' : List (Ty S_cka)} (o : Option ℕ) :
    (_root_.CryptoGames.SM.Engine.optNatLit (O' := OO_cka) (Γ' := Γ') o).cost ≤ bits (o.getD 0) + 3 ∧
    exprExcessUB (ckaOpC B0) (_root_.CryptoGames.SM.Engine.optNatLit (O' := OO_cka) (Γ' := Γ') o) ≤ 0 ∧
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.optNatLit (O' := OO_cka) (Γ' := Γ') o) ≤ bits (o.getD 0) + 3 := by
  cases o <;> simp only [_root_.CryptoGames.SM.Engine.optNatLit, Option.getD, Expr.cost, exprExcessUB, exprSizeW, bits_zero] <;> omega

private theorem validGuessBucketParPaperE_bounds (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (e : Expr OO_cka Γ' .nat) :
    (_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e).cost ≤
      3 * e.cost + (2 * bits (tL.getD 0) + 80) ∧
    exprExcessUB (ckaOpC B0) (_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * exprExcessUB (ckaOpC B0) e ∧
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE 4 tL par e) ≤
      4 * exprSizeW (ckaOpS B0) e + (4 * bits (tL.getD 0) + 150) := by
  cases par <;> rdsl_ub! using [cka! optNatLit_bounds B0]

private theorem lookupMultiDFBucketFC_bounds (B0 L : ℕ)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    (ckas! _root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC L hE tE ikE).cost ≤
      hE.cost + tE.cost + ikE.cost + 30 * L + 400 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC (ckas! _root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC L hE tE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ikE + 10 * L + 210 ∧
    compSizeW (ckaOpS B0) ckaSampS qS (ckas! _root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC L hE tE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE + bits L + 800 := by
  rdsl_ub! using [cka! tableLookupE_bounds B0]

private theorem regSessMultiDFBucketE_bounds (B0 L : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (ikE : Expr OO_cka Γ' (.base .i)) :
    (cka! _root_.CryptoGames.SM.Construction.regSessMultiDFBucketE L tL hE tE ikE).cost ≤
      hE.cost + tE.cost + ikE.cost + 120 * L + 2 * bits (healEpoch tL) + 600 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.regSessMultiDFBucketE L tL hE tE ikE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ikE + 20 * L ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.regSessMultiDFBucketE L tL hE tE ikE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        6 * bits L + 2 * bits (healEpoch tL) + 800 := by
  have hbLm1 : bits (L - 1) ≤ bits L := _root_.ReductionDsl.bits_mono (Nat.sub_le L 1)
  have hbLs : bits L ≤ L + 1 := bits_le_succ L
  rdsl_ub!

private theorem regSessOptMultiDFBucketE_bounds (B0 L : ℕ) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (cka! _root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE L tL hE tE sidE).cost ≤
      hE.cost + tE.cost + sidE.cost + 240 * L + 4 * bits (healEpoch tL) + 1300 ∧
    exprExcessUB (ckaOpC B0) (cka! _root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE L tL hE tE sidE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) sidE + 40 * L ∧
    exprSizeW (ckaOpS B0) (cka! _root_.CryptoGames.SM.Construction.regSessOptMultiDFBucketE L tL hE tE sidE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) sidE +
        12 * bits L + 4 * bits (healEpoch tL) + 1700 := by
  rdsl_ub! using [cka! regSessMultiDFBucketE_bounds B0 L tL]

private theorem rootFSMultiDFBucketC_bounds (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiDFBucketC L 4 qep tL par hE tE ikE σE).cost ≤
      hE.cost + tE.cost + ikE.cost + σE.cost + 30 * L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 650 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiDFBucketC L 4 qep tL par hE tE ikE σE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE +
        exprExcessUB (ckaOpC B0) ikE + exprExcessUB (ckaOpC B0) σE + 20 * L + 2500 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiDFBucketC L 4 qep tL par hE tE ikE σE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ikE +
        exprSizeW (ckaOpS B0) σE + 2 * bits L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 4500 := by
  rdsl_ub! using [cka! optNatLit_bounds B0, cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! lookupMultiDFBucketFC_bounds B0 (qC := qC) (qS := qS)]

private theorem postLeakDFBucketE_bounds (B0 : ℕ) (tL : Option ℕ)
    {vpT : Ty S_cka} {Γ'} (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) :
    (_root_.CryptoGames.SM.Construction.postLeakDFBucketE (O' := OO_cka) tL ctxE).cost ≤ ctxE.cost + 2 * bits (tL.getD 0) + 50 ∧
    exprExcessUB (ckaOpC B0) (_root_.CryptoGames.SM.Construction.postLeakDFBucketE (O' := OO_cka) tL ctxE) ≤ exprExcessUB (ckaOpC B0) ctxE ∧
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Construction.postLeakDFBucketE (O' := OO_cka) tL ctxE) ≤
      exprSizeW (ckaOpS B0) ctxE + 2 * bits (tL.getD 0) + 50 := by
  rdsl_ub! using [cka! optNatLit_bounds B0]

private theorem rootFSMultiDFBucketPaperC_bounds (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (tE : Expr OO_cka Γ' .nat) (plE : Expr OO_cka Γ' .bool)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC L 4 qep tL par hE tE plE ikE σE).cost ≤
      hE.cost + tE.cost + plE.cost + ikE.cost + σE.cost + 30 * L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 700 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC
      (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC L 4 qep tL par hE tE plE ikE σE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) plE +
        exprExcessUB (ckaOpC B0) ikE + exprExcessUB (ckaOpC B0) σE + 20 * L + 2500 ∧
    compSizeW (ckaOpS B0) ckaSampS qS
      (ckas! _root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC L 4 qep tL par hE tE plE ikE σE) ≤
      exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) plE +
        exprSizeW (ckaOpS B0) ikE + exprSizeW (ckaOpS B0) σE + 2 * bits L + bits (qep + 1) +
        3 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 4600 := by
  rdsl_ub! using [cka! optNatLit_bounds B0, cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! lookupMultiDFBucketFC_bounds B0 (qC := qC) (qS := qS)]

private theorem corrAllowedChoiceE_bounds (vpT : Ty S_cka) (B0 : ℕ) (paper : Bool) (L : ℕ) {Γ'}
    (s0 : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) (p0 : Expr OO_cka Γ' .bool) :
    (cka! DFProgBucketBounds.corrAllowedChoiceE paper L s0 p0).cost ≤ s0.cost + p0.cost + 300 * L + 150 ∧
    exprExcessUB (ckaOpC B0) (cka! DFProgBucketBounds.corrAllowedChoiceE paper L s0 p0) ≤
      2 * (exprExcessUB (ckaOpC B0) s0 + exprExcessUB (ckaOpC B0) p0) ∧
    exprSizeW (ckaOpS B0) (cka! DFProgBucketBounds.corrAllowedChoiceE paper L s0 p0) ≤
      2 * (exprSizeW (ckaOpS B0) s0 + exprSizeW (ckaOpS B0) p0) + 4 * bits L + 200 :=
  ⟨by cases paper
      · exact DFProgBucketBounds.cCorrAllowedE_cost_le L s0 p0
      · exact DFProgBucketBounds.cCorrAllowedPaperE_cost_le L s0 p0,
   by cases paper <;> dsimp only [DFProgBucketBounds.corrAllowedChoiceE, cond,
        _root_.CryptoGames.SM.Engine.cCorrAllowedE, _root_.CryptoGames.SM.Engine.cCorrAllowedPaperE] <;> rdsl_ub!,
   by cases paper <;> dsimp only [DFProgBucketBounds.corrAllowedChoiceE, cond,
        _root_.CryptoGames.SM.Engine.cCorrAllowedE, _root_.CryptoGames.SM.Engine.cCorrAllowedPaperE] <;> rdsl_ub!⟩

private theorem fsMultiDFBucketStartSendC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketStartSendC L 4 qep tL par hE ctxE pE tE γE σE rE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + γE.cost + σE.cost + rE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketStartSendC L 4 qep tL par hE ctxE pE tE γE σE rE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) γE + exprExcessUB (ckaOpC B0) σE +
        exprExcessUB (ckaOpC B0) rE) + (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketStartSendC L 4 qep tL par hE ctxE pE tE γE σE rE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) γE + exprSizeW (ckaOpS B0) σE +
        exprSizeW (ckaOpS B0) rE) +
        (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qep + 1) + 16 * bits (qep + qR + B0 + 1) + 30000) := by
  rdsl_ub! using [ckas! rootFSMultiDFBucketC_bounds B0 L qep tL par (qC := fsMultiQueryC qep qR B0) (qS := fsMultiQueryS qep qR B0),
    cka! regSessOptMultiDFBucketE_bounds B0 L tL]

private theorem fsMultiDFBucketStartRecvC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (tnE : Expr OO_cka Γ' (.base .t)) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketStartRecvC L 4 qep tL par hE ctxE pE tE γE σE tnE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + γE.cost + σE.cost + tnE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketStartRecvC L 4 qep tL par hE ctxE pE tE γE σE tnE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) γE + exprExcessUB (ckaOpC B0) σE +
        exprExcessUB (ckaOpC B0) tnE) + (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketStartRecvC L 4 qep tL par hE ctxE pE tE γE σE tnE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) γE + exprSizeW (ckaOpS B0) σE +
        exprSizeW (ckaOpS B0) tnE) +
        (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qep + 1) + 16 * bits (qep + qR + B0 + 1) + 30000) := by
  rdsl_ub! using [cka! optNatLit_bounds B0, cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! lookupMultiDFBucketFC_bounds B0 (qC := fsMultiQueryC qep qR B0) (qS := fsMultiQueryS qep qR B0),
    cka! regSessMultiDFBucketE_bounds B0 L tL]

private theorem fsMultiDFBucketFsSendC_bounds (B0 qep qR : ℕ) (la : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (ssvE : Expr OO_cka Γ' (.sum (.base .ss) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (mE : Expr OO_cka Γ' (.base .msg)) (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketFsSendC 1 la hE ctxE pE tE ssvE hdrE mE pairE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + ssvE.cost + hdrE.cost + mE.cost + pairE.cost) + 15000 ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketFsSendC 1 la hE ctxE pE tE ssvE hdrE mE pairE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ssvE + exprExcessUB (ckaOpC B0) hdrE +
        exprExcessUB (ckaOpC B0) mE + exprExcessUB (ckaOpC B0) pairE) +
        (4900000 + 18 * bits (qep + 1) + 4500 * qR + 30 * B0) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketFsSendC 1 la hE ctxE pE tE ssvE hdrE mE pairE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) ssvE + exprSizeW (ckaOpS B0) hdrE +
        exprSizeW (ckaOpS B0) mE + exprSizeW (ckaOpS B0) pairE) + (48 * bits (qep + qR + B0 + 1) + 40000) := by
  rdsl_ub! using [BundlesMultiFsBase.fsMultiQueryC_cs, BundlesMultiFsBase.fsMultiQueryC_tr,
    BundlesMultiFsBase.fsMultiQueryC_ch, BundlesMultiFsBase.fsMultiQueryS_apply]

private theorem fsMultiDFBucketFsRecvC_bounds (L B0 qep qR : ℕ) (la : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (recE : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketFsRecvC L B0 la hE ctxE pE tE rsvE hdrE eE recE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + rsvE.cost + hdrE.cost + eE.cost + recE.cost) +
        (2500 * L + (B0 + 1) + 15000) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketFsRecvC L B0 la hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) rsvE + exprExcessUB (ckaOpC B0) hdrE +
        exprExcessUB (ckaOpC B0) eE + exprExcessUB (ckaOpC B0) recE) +
        (9800000 + 12 * bits (qep + 1) + 5000 * qR + 40 * B0 + 3 * bits B0 + 500 * L) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketFsRecvC L B0 la hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) rsvE + exprSizeW (ckaOpS B0) hdrE +
        exprSizeW (ckaOpS B0) eE + exprSizeW (ckaOpS B0) recE) +
        (4 * bits L + 5 * bits B0 + 32 * bits (qep + qR + B0 + 1) + 30000) := by
  have hbB := bits_le_succ B0
  rdsl_ub! using [cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0,
    BundlesMultiFsBase.fsMultiQueryC_dl, BundlesMultiFsBase.fsMultiQueryC_ij, BundlesMultiFsBase.fsMultiQueryS_apply]

private theorem fsMultiDFBucketRevealC_bounds (L B0 qep qR : ℕ) (la : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketRevealC L la hE ctxE pE vpE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + vpE.cost) + (2500 * L + 15000) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketRevealC L la hE ctxE pE vpE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) vpE) + (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketRevealC L la hE ctxE pE vpE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) vpE) + (10 * bits L + 16 * bits (qep + qR + B0 + 1) + 13000) := by
  rdsl_ub! using [cka! anyExtMultiDFVRE_bounds B0, cka! unliftMultiVRE_bounds B0,
    BundlesMultiFsBase.fsMultiQueryC_cs, BundlesMultiFsBase.fsMultiQueryS_apply]

private theorem hooksFSMultiDFBucketC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par la : Bool) :
    HooksCostBounded (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketC L B0 1 4 qep tL par la)
      (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    HooksExcessBounded B0 ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketC L B0 1 4 qep tL par la)
      (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000)
      (4900000 + 18 * bits (qep + 1) + 4500 * qR + 30 * B0)
      (9800000 + 12 * bits (qep + 1) + 5000 * qR + 40 * B0 + 3 * bits B0 + 500 * L) ∧
    HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketC L B0 1 4 qep tL par la)
      (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qep + 1) + 16 * bits (qep + qR + B0 + 1) + 30000)
      (48 * bits (qep + qR + B0 + 1) + 40000)
      (4 * bits L + 5 * bits B0 + 32 * bits (qep + qR + B0 + 1) + 30000) := by
  dsimp only [_root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketC]
  refine ⟨⟨fun h ctx p t γv σ r => (ckas! fsMultiDFBucketStartSendC_bounds L B0 qep qR tL par h ctx p t γv σ r).1,
    fun h ctx p t γv σ tn => (ckas! fsMultiDFBucketStartRecvC_bounds L B0 qep qR tL par h ctx p t γv σ tn).1,
    fun h ctx p t ss hdr m pair => (ckas! fsMultiDFBucketFsSendC_bounds B0 qep qR la h ctx p t ss hdr m pair).1.trans (by omega),
    fun h ctx p t rs hdr e rec_ => (ckas! fsMultiDFBucketFsRecvC_bounds L B0 qep qR la h ctx p t rs hdr e rec_).1.trans (by omega),
    fun _ _ _ _ _ => by simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketCommitC, Comp.cost, Expr.cost, Nat.reduceAdd]; omega,
    fun h ctx p vp => (ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la h ctx p vp).1.trans (by omega)⟩,
   ⟨fun h ctx p t γv σ r => (ckas! fsMultiDFBucketStartSendC_bounds L B0 qep qR tL par h ctx p t γv σ r).2.1,
    fun h ctx p t γv σ tn => (ckas! fsMultiDFBucketStartRecvC_bounds L B0 qep qR tL par h ctx p t γv σ tn).2.1,
    fun h ctx p t ss hdr m pair => (ckas! fsMultiDFBucketFsSendC_bounds B0 qep qR la h ctx p t ss hdr m pair).2.1,
    fun h ctx p t rs hdr e rec_ => (ckas! fsMultiDFBucketFsRecvC_bounds L B0 qep qR la h ctx p t rs hdr e rec_).2.1,
    fun _ _ _ _ _ => by rdsl_excess_le [_root_.CryptoGames.SM.Construction.fsMultiDFBucketCommitC],
    fun h ctx p vp => (ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la h ctx p vp).2.1⟩,
   ⟨fun h ctx p t γv σ r => (ckas! fsMultiDFBucketStartSendC_bounds L B0 qep qR tL par h ctx p t γv σ r).2.2,
    fun h ctx p t γv σ tn => (ckas! fsMultiDFBucketStartRecvC_bounds L B0 qep qR tL par h ctx p t γv σ tn).2.2,
    fun h ctx p t ss hdr m pair => (ckas! fsMultiDFBucketFsSendC_bounds B0 qep qR la h ctx p t ss hdr m pair).2.2,
    fun h ctx p t rs hdr e rec_ => (ckas! fsMultiDFBucketFsRecvC_bounds L B0 qep qR la h ctx p t rs hdr e rec_).2.2,
    fun _ _ _ _ _ => by rdsl_sizeW_le [_root_.CryptoGames.SM.Construction.fsMultiDFBucketCommitC],
    fun h ctx p vp => (ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la h ctx p vp).2.2.trans (by omega)⟩⟩

private theorem fsMultiDFBucketPaperStartSendC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperStartSendC L 4 qep tL par hE ctxE pE tE γE σE rE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + γE.cost + σE.cost + rE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperStartSendC L 4 qep tL par hE ctxE pE tE γE σE rE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) γE + exprExcessUB (ckaOpC B0) σE +
        exprExcessUB (ckaOpC B0) rE) + (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperStartSendC L 4 qep tL par hE ctxE pE tE γE σE rE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) γE + exprSizeW (ckaOpS B0) σE +
        exprSizeW (ckaOpS B0) rE) +
        (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qep + 1) + 16 * bits (qep + qR + B0 + 1) + 30000) := by
  rdsl_ub! using [cka! postLeakDFBucketE_bounds B0 tL,
    ckas! rootFSMultiDFBucketPaperC_bounds B0 L qep tL par (qC := fsMultiQueryC qep qR B0) (qS := fsMultiQueryS qep qR B0),
    cka! regSessOptMultiDFBucketE_bounds B0 L tL]

private theorem fsMultiDFBucketPaperStartRecvC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (tnE : Expr OO_cka Γ' (.base .t)) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperStartRecvC L 4 qep tL par hE ctxE pE tE γE σE tnE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + γE.cost + σE.cost + tnE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperStartRecvC L 4 qep tL par hE ctxE pE tE γE σE tnE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) γE + exprExcessUB (ckaOpC B0) σE +
        exprExcessUB (ckaOpC B0) tnE) + (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperStartRecvC L 4 qep tL par hE ctxE pE tE γE σE tnE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) γE + exprSizeW (ckaOpS B0) σE +
        exprSizeW (ckaOpS B0) tnE) +
        (13 * bits L + 5 * bits (healEpoch tL) + 6 * bits (tL.getD 0) + bits (qep + 1) + 12000) := by
  rdsl_ub! using [cka! postLeakDFBucketE_bounds B0 tL, cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! lookupMultiDFBucketFC_bounds B0 (qC := fsMultiQueryC qep qR B0) (qS := fsMultiQueryS qep qR B0),
    cka! regSessMultiDFBucketE_bounds B0 L tL]

private theorem fsMultiDFBucketPaperFsRecvC_bounds (L B0 qep qR : ℕ) (la : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (rsvE : Expr OO_cka Γ' (.sum (.base .rs) .nat)) (hdrE : Expr OO_cka Γ' hdrT)
    (eE : Expr OO_cka Γ' (.base .ct)) (recE : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperFsRecvC L B0 la hE ctxE pE tE rsvE hdrE eE recE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + rsvE.cost + hdrE.cost + eE.cost + recE.cost) +
        (2500 * L + (B0 + 1) + 15000) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperFsRecvC L B0 la hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) rsvE + exprExcessUB (ckaOpC B0) hdrE +
        exprExcessUB (ckaOpC B0) eE + exprExcessUB (ckaOpC B0) recE) +
        (9880000 + 18 * bits (qep + 1) + 6500 * qR + 50 * B0 + 3 * bits B0 + 700 * L) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperFsRecvC L B0 la hE ctxE pE tE rsvE hdrE eE recE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) rsvE + exprSizeW (ckaOpS B0) hdrE +
        exprSizeW (ckaOpS B0) eE + exprSizeW (ckaOpS B0) recE) +
        (8 * bits L + 5 * bits B0 + 48 * bits (qep + qR + B0 + 1) + 45000) := by
  have hbB := bits_le_succ B0
  rdsl_ub! using [cka! fsTransFindE_bounds B0, cka! fsTransFilterE_bounds B0,
    BundlesMultiFsBase.fsMultiQueryC_cs, BundlesMultiFsBase.fsMultiQueryC_dl,
    BundlesMultiFsBase.fsMultiQueryC_ij, BundlesMultiFsBase.fsMultiQueryS_apply]

private theorem hooksFSMultiDFBucketPaperC_bounds (L B0 qep qR : ℕ) (tL : Option ℕ) (par la : Bool) :
    HooksCostBounded (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la)
      (2500 * L + 4 * bits (qep + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) ∧
    HooksExcessBounded B0 ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la)
      (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55000)
      (4900000 + 18 * bits (qep + 1) + 4500 * qR + 30 * B0)
      (9880000 + 18 * bits (qep + 1) + 6500 * qR + 50 * B0 + 3 * bits B0 + 700 * L) ∧
    HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la)
      (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qep + 1) + 16 * bits (qep + qR + B0 + 1) + 30000)
      (48 * bits (qep + qR + B0 + 1) + 40000)
      (8 * bits L + 5 * bits B0 + 48 * bits (qep + qR + B0 + 1) + 45000) := by
  dsimp only [_root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperC]
  refine ⟨⟨fun h ctx p t γv σ r => (ckas! fsMultiDFBucketPaperStartSendC_bounds L B0 qep qR tL par h ctx p t γv σ r).1,
    fun h ctx p t γv σ tn => (ckas! fsMultiDFBucketPaperStartRecvC_bounds L B0 qep qR tL par h ctx p t γv σ tn).1,
    fun h ctx p t ss hdr m pair => (ckas! fsMultiDFBucketFsSendC_bounds B0 qep qR la h ctx p t ss hdr m pair).1.trans (by omega),
    fun h ctx p t rs hdr e rec_ => (ckas! fsMultiDFBucketPaperFsRecvC_bounds L B0 qep qR la h ctx p t rs hdr e rec_).1.trans (by omega),
    fun _ _ _ _ _ => by simp only [_root_.CryptoGames.SM.Construction.fsMultiDFBucketCommitC, Comp.cost, Expr.cost, Nat.reduceAdd]; omega,
    fun h ctx p vp => (ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la h ctx p vp).1.trans (by omega)⟩,
   ⟨fun h ctx p t γv σ r => (ckas! fsMultiDFBucketPaperStartSendC_bounds L B0 qep qR tL par h ctx p t γv σ r).2.1,
    fun h ctx p t γv σ tn => (ckas! fsMultiDFBucketPaperStartRecvC_bounds L B0 qep qR tL par h ctx p t γv σ tn).2.1,
    fun h ctx p t ss hdr m pair => (ckas! fsMultiDFBucketFsSendC_bounds B0 qep qR la h ctx p t ss hdr m pair).2.1,
    fun h ctx p t rs hdr e rec_ => (ckas! fsMultiDFBucketPaperFsRecvC_bounds L B0 qep qR la h ctx p t rs hdr e rec_).2.1,
    fun _ _ _ _ _ => by rdsl_excess_le [_root_.CryptoGames.SM.Construction.fsMultiDFBucketCommitC],
    fun h ctx p vp => (ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la h ctx p vp).2.1⟩,
   ⟨fun h ctx p t γv σ r => (ckas! fsMultiDFBucketPaperStartSendC_bounds L B0 qep qR tL par h ctx p t γv σ r).2.2,
    fun h ctx p t γv σ tn => (ckas! fsMultiDFBucketPaperStartRecvC_bounds L B0 qep qR tL par h ctx p t γv σ tn).2.2.trans (by omega),
    fun h ctx p t ss hdr m pair => (ckas! fsMultiDFBucketFsSendC_bounds B0 qep qR la h ctx p t ss hdr m pair).2.2,
    fun h ctx p t rs hdr e rec_ => (ckas! fsMultiDFBucketPaperFsRecvC_bounds L B0 qep qR la h ctx p t rs hdr e rec_).2.2,
    fun _ _ _ _ _ => by rdsl_sizeW_le [_root_.CryptoGames.SM.Construction.fsMultiDFBucketCommitC],
    fun h ctx p vp => (ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la h ctx p vp).2.2.trans (by omega)⟩⟩

private theorem initFSMultiDFBucketEStateC_bounds (paper : Bool) (B0 L qep : ℕ) (tL : Option ℕ) (par : Bool)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} :
    let c := cond paper
      (ckas! _root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC L 4 qep tL par (Γ' := [.unit]) (.bool false))
      (ckas! _root_.CryptoGames.SM.Construction.initFSMultiDFBucketEStateC L 4 qep tL par (Γ' := [.unit]) (.bool false))
    c.cost ≤ 2000 * L + bits (qep + 1) + 25 * bits (healEpoch tL) + 2 * bits (tL.getD 0) + 12000 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC c ≤ 300 * L + 6000 ∧
    compSizeW (ckaOpS B0) ckaSampS qS c ≤
      70 * bits L + bits (qep + 1) + 25 * bits (healEpoch tL) + 4 * bits (tL.getD 0) + 20000 := by
  cases paper <;> dsimp only [cond]
  · rdsl_ub! using [ckas! rootFSMultiDFBucketC_bounds B0 L qep tL par (qC := qC) (qS := qS),
      cka! regSessOptMultiDFBucketE_bounds B0 L tL]
  · rdsl_ub! using [ckas! rootFSMultiDFBucketPaperC_bounds B0 L qep tL par (qC := qC) (qS := qS),
      cka! regSessOptMultiDFBucketE_bounds B0 L tL]

private theorem bucketMultiFinish_bounds (L B0 qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool)
    {qC qS : _root_.CryptoGames.PRFPRNG.FSHdrTag → ℕ} :
    let R := ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen L B0 1 4 qep maxSkip la tL par
    R.finish.cost ≤ 240 * L + 2 * bits (tL.getD 0) + 400 ∧
    compExcessUB (ckaOpC B0) ckaSampC qC R.finish ≤ 30 ∧
    compSizeW (ckaOpS B0) ckaSampS qS R.finish ≤ 10 * bits L + 4 * bits (tL.getD 0) + 700 := by
  dsimp only [_root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen]
  rdsl_ub! using [cka! optNatLit_bounds B0]

/-! ### 5. Bucket Handle Cost/Size & Mode Bounds -/

private theorem bucketHandleC_fsMulti_compCostW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (H Ho Hs Hr L Δ qep maxSkip C_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : _root_.CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfgC : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hcfgE : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprExcessUB (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprExcessUB (ckaOpC B0) e)
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 sC qC hk Ho Hs Hr) :
    compCostW (ckaOpC B0) sC qC (cka! DFProgBucketBounds.bucketHandleC paper hk L Δ qep maxSkip cfg) ≤
      3 * H + 2 * Ho + Hs + Hr + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 45000 := by
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let M := 3 * H + 2 * Ho + Hs + Hr + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 44000
  dsimp only [DFProgBucketBounds.bucketHandleC]
  refine (compCostW_bind_ret_le _ _ (ce := 10) (ck := M + 50) (by rdsl_ub!)
    ((compCostW_caseSum_le _ _ _ 5 (M + 40) (by rdsl_ub!)
      ((compCostW_caseSum_le _ _ _ 2 (M + 35) (by rdsl_ub!)
        ((compCostW_caseSum_le _ _ _ 2 (M + 30) (by rdsl_ub!)
          ((compCostW_caseSum_le _ _ _ 2 (M + 25) (by rdsl_ub!)
            ((compCostW_caseSum_le _ _ _ 2 (M + 20) (by rdsl_ub!) ?_ ?_).trans (by omega))
            ?_).trans (by omega))
          ?_).trans (by omega))
        ?_).trans (by omega))
      ?_).trans (by omega))).trans (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 2 * H + 800 * L + 5 * bits qep + 3000) (b := Ho + Hs + 100)
      (by rdsl_ub! using [DFProgBucketBounds.cEpMgmtE_any_cost_le (O' := OO_cka) (vpT := vpT) Δ qep hΔ,
            DFProgBucketBounds.vSendC_any_cost_le hk H hhkC,
            DFProgBucketBounds.cRecordE_any_cost_le (O' := OO_cka) (vpT := vpT) L Δ hΔ])
      (by rdsl_ub! using [vSendC_excessUB_le hk Ho Hs Hr hhkE]) (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 50) (b := 0) (by rdsl_ub!) (by rdsl_ub!) (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 3 * H + 800 * L + 2 * maxSkip + 5600) (b := 2 * Ho + Hr + 150 * L + 32100)
      (by rdsl_ub! using [DFProgBucketBounds.deliverEC_any_cost_le hk H L maxSkip cfg hhkC])
      (by rdsl_ub! using [DFProgBucketBounds.deliverEC_any_excessUB_le hk Ho Hs Hr L maxSkip cfg hhkE])
      (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 3 * H + 800 * L + bits qep + C_inj + 4800) (b := 2 * Ho + Hr + 150 * L + 600)
      (by rdsl_ub! using [DFProgBucketBounds.injectEC_anyCfg_cost_le hk H L Δ qep C_inj hΔ cfg hcfgC hhkC])
      (by rdsl_ub! using [DFProgBucketBounds.injectEC_anyCfg_excessUB_le hk Ho Hs Hr L Δ qep cfg hcfgE hhkE])
      (by dsimp only [M]; omega)
  · have hrevC := @hhkC.reveal_le
    have hrevE := @hhkE.reveal_le
    exact compCostW_le_of_parts (a := H + 5900 * L + 5000) (b := Ho + Hr + 1000)
      (by rdsl_ub! using [cka! corrAllowedChoiceE_bounds vpT B0 paper L,
            DFProgBucketBounds.cAfterCorrE_cost_le (O' := OO_cka) (vpT := vpT) L, hrevC])
      (by rdsl_ub! using [cka! corrAllowedChoiceE_bounds vpT B0 paper L, hrevE])
      (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 3 * H + 800 * L + bits qep + C_inj + 5300) (b := 2 * Ho + Hr + 300 * L + 1200)
      (by rdsl_ub! using [DFProgBucketBounds.deliverForgeEC_anyCfg_cost_le hk H L Δ qep C_inj hΔ cfg hcfgC hhkC])
      (by rdsl_ub! using [DFProgBucketBounds.deliverForgeEC_anyCfg_excessUB_le hk Ho Hs Hr L Δ qep cfg hcfgE hhkE])
      (by dsimp only [M]; omega)

private theorem bucketHandleC_sizeW_le_tight {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (paper : Bool) (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L Δ qep maxSkip S_inj : ℕ) (hΔ : Δ ≤ 4) (cfg : _root_.CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprSizeW (ckaOpS B0) (cfg.injectFullE e) ≤ 4 * exprSizeW (ckaOpS B0) e + S_inj)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) :
    compSizeW (ckaOpS B0) sS qS (cka! DFProgBucketBounds.bucketHandleC paper hk L Δ qep maxSkip cfg) ≤
      8 * Ho + Hs + 3 * Hr + 60 * bits L + 20 * bits qep + 10 * bits maxSkip + 8 * S_inj + 40000 := by
  have hc : Δ = 0 ∨ Δ = 1 ∨ Δ = 2 ∨ Δ = 3 ∨ Δ = 4 := by omega
  have hbΔ : bits Δ ≤ 4 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb1Δ : bits (Δ + 1) ≤ 4 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hb2Δ : bits (2 + Δ) ≤ 4 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hqep1 := bits_succ_le qep
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  have hrevS := @hhk.reveal_le
  rdsl_ub! using [ProgSizeBounds.vSendC_sizeW_le hk Ho Hs Hr hhk,
    cka! DFProgBucketBounds.deliverEC_any_sizeW_le hk Ho Hs Hr L maxSkip cfg hhk,
    cka! DFProgBucketBounds.injectEC_anyCfg_sizeW_le hk Ho Hs Hr L Δ qep S_inj hΔ cfg hcfg hhk,
    cka! corrAllowedChoiceE_bounds vpT B0 paper L, hrevS,
    cka! DFProgBucketBounds.deliverForgeEC_anyCfg_sizeW_le hk Ho Hs Hr L Δ qep S_inj hΔ cfg hcfg hhk]

private theorem redFSAuthDFMultiBucketProg_handle_costW_le (L B0 qepC qR maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
      (ckas! redFSAuthDFMultiBucketProg L B0 1 4 qepC maxSkip la tL par).handle ≤
      3 * (2500 * L + 4 * bits (qepC + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000) +
      2 * (350 * L + 6 * bits (qepC + 1) + 1500 * qR + 10 * B0 + 55000) +
      (4900000 + 18 * bits (qepC + 1) + 4500 * qR + 30 * B0) +
      (9800000 + 12 * bits (qepC + 1) + 5000 * qR + 40 * B0 + 3 * bits B0 + 500 * L) +
      6000 * L + 5 * bits qepC + 2 * (maxSkip + 1) + (2 * bits (tL.getD 0) + 80) + 45000 := by
  rcases ckas! hooksFSMultiDFBucketC_bounds L B0 qepC qR tL par la with ⟨hhkC, hhkE, _⟩
  have hvg := fun {Γ'} (e : Expr OO_cka Γ' .nat) => cka! validGuessBucketParPaperE_bounds B0 tL par (Γ' := Γ') e
  exact bucketHandleC_fsMulti_compCostW_le (B0 := B0) (sC := ckaSampC) (qC := fsMultiQueryC qepC qR B0) false
    (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketC L B0 1 4 qepC tL par la)
    (2500 * L + 4 * bits (qepC + 1) + 35 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15000)
    (350 * L + 6 * bits (qepC + 1) + 1500 * qR + 10 * B0 + 55000)
    (4900000 + 18 * bits (qepC + 1) + 4500 * qR + 30 * B0)
    (9800000 + 12 * bits (qepC + 1) + 5000 * qR + 40 * B0 + 3 * bits B0 + 500 * L)
    L 3 qepC maxSkip (2 * bits (tL.getD 0) + 80) (by omega)
    (_root_.CryptoGames.SM.Construction.bucketParAuthCfgEC 4 tL par) (fun e => (hvg e).1) (fun e => (hvg e).2.1) hhkC hhkE

private theorem redFSAuthDFMultiBucketProg_handle_sizeW_le (L B0 qepC qR maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) :
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0)
      (ckas! redFSAuthDFMultiBucketProg L B0 1 4 qepC maxSkip la tL par).handle ≤
      8 * (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qepC + 1) + 16 * bits (qepC + qR + B0 + 1) + 30000) +
      (48 * bits (qepC + qR + B0 + 1) + 40000) +
      3 * (4 * bits L + 5 * bits B0 + 32 * bits (qepC + qR + B0 + 1) + 30000) +
      60 * bits L + 20 * bits qepC + 10 * bits maxSkip + 8 * (4 * bits (tL.getD 0) + 150) + 40000 := by
  rcases ckas! hooksFSMultiDFBucketC_bounds L B0 qepC qR tL par la with ⟨_, _, hhkS⟩
  have hvg := fun {Γ'} (e : Expr OO_cka Γ' .nat) => cka! validGuessBucketParPaperE_bounds B0 tL par (Γ' := Γ') e
  exact bucketHandleC_sizeW_le_tight (B0 := B0) (sS := ckaSampS) (qS := fsMultiQueryS qepC qR B0) false
    (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketC L B0 1 4 qepC tL par la)
    _ _ _ L 3 qepC maxSkip (4 * bits (tL.getD 0) + 150) (by omega)
    (_root_.CryptoGames.SM.Construction.bucketParAuthCfgEC 4 tL par) (fun e => (hvg e).2.2) hhkS

private theorem redFSAuthDFMultiBucketProg_bounds (q qepC qR : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool)
    (hqepC : qepC ≤ q + 11) (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
    let R := ckas! redFSAuthDFMultiBucketProg L B0 1 4 qepC maxForwardJumps la tL par
    (compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.init +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.finish + 100000 ≤ fig8AtomicStepBound q qepC ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.handle + 200000 ≤ fig8AtomicStepBound q qepC) ∧
    (compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.finish + 400 ≤
        1400000 + 810 * bits (ratchetCostBudget q qepC)) ∧
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  dsimp only
  let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
  obtain ⟨hbtL_qep, hbhe_qep, hbB0_bL, hbcomb_bL, hbqep1_bL, hbtL_bL, hbhe_bL, hbqep_bL⟩ := bucket_bit_facts hqepC htL hqR
  have hbq1 := bits_succ_le qepC; have hbB0_lin := bits_le_add_one B0; have hbL_lin := bits_le_add_one (q + 1)
  have hbm_const : bits maxForwardJumps = 15 := rfl; have hbL : bits L = bits (q + 1) := rfl
  have hmfj : maxForwardJumps = 25000 := rfl
  have hB0_val : (q + 1) * (maxForwardJumps + 1) = 25001 * (q + 1) := by rw [hmfj]; omega
  rcases ckas! initFSMultiDFBucketEStateC_bounds (qC := fsMultiQueryC qepC qR B0) (qS := fsMultiQueryS qepC qR B0)
    false B0 L qepC tL par with ⟨hi0C, hi0E, hi0S⟩
  dsimp only [cond] at hi0C hi0E hi0S
  rcases ckas! bucketMultiFinish_bounds (qC := fsMultiQueryC qepC qR B0) (qS := fsMultiQueryS qepC qR B0)
    L B0 qepC maxForwardJumps la tL par with ⟨hfC, hfE, hfS⟩
  have hhdW := ckas! redFSAuthDFMultiBucketProg_handle_costW_le L B0 qepC qR maxForwardJumps la tL par
  have hhdS := ckas! redFSAuthDFMultiBucketProg_handle_sizeW_le L B0 qepC qR maxForwardJumps la tL par
  have hiW := bind_ret_bucketInit_compCostW_le _ hi0C hi0E
  have hiS := bind_ret_bucketInit_compSizeW_le _ hi0S
  have hfW := compCostW_le_of_cost_excess _ hfC hfE
  have hifW : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
      (Comp.bind (ckas! _root_.CryptoGames.SM.Construction.initFSMultiDFBucketEStateC L 4 qepC tL par (Γ' := [.unit]) (.bool false))
        (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
        (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen L B0 1 4 qepC maxForwardJumps la tL par).finish +
      100000 ≤ fig8AtomicStepBound q qepC := by
    refine (Nat.add_le_add (Nat.add_le_add hiW hfW) (Nat.le_refl 100000)).trans ?_
    refine le_fig8AtomicStepBound_linear_B0 q qepC B0 _ rfl ?_
    clear hhdW hhdS hi0C hi0E hi0S hfC hfE hfS hiW hiS hfW; dsimp only [B0, L] at *; omega
  have hhdW' : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
      (ckas! redFSAuthDFMultiBucketProg L B0 1 4 qepC maxForwardJumps la tL par).handle + 200000 ≤ fig8AtomicStepBound q qepC := by
    refine (Nat.add_le_add hhdW (Nat.le_refl 200000)).trans ?_
    refine le_fig8AtomicStepBound_linear_B0 q qepC B0 _ rfl ?_
    clear hhdW hhdS hi0C hi0E hi0S hfC hfE hfS hiW hiS hfW hifW; dsimp only [B0, L] at *; omega
  have hS' : compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0)
      (Comp.bind (ckas! _root_.CryptoGames.SM.Construction.initFSMultiDFBucketEStateC L 4 qepC tL par (Γ' := [.unit]) (.bool false))
        (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0)
        (ckas! redFSAuthDFMultiBucketProg L B0 1 4 qepC maxForwardJumps la tL par).handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0)
        (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen L B0 1 4 qepC maxForwardJumps la tL par).finish +
      400 ≤ 1400000 + 810 * bits (ratchetCostBudget q qepC) := by
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hiS hhdS) hfS) (Nat.le_refl 400)).trans ?_
    refine le_size_bound_of_bR fun bR h2bL => ?_
    clear hhdW hhdS hi0C hi0E hi0S hfC hfE hfS hiW hiS hfW hifW hhdW'; dsimp only [B0, L] at *; omega
  exact ⟨⟨hifW, hhdW'⟩, hS',
    (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFMultiBucketProg_totalQueries L B0 1 4 qepC maxForwardJumps la tL par q).trans
      (Nat.mul_comm q 2).le⟩

private theorem fsMultiDFBucketModeRevealC_bounds (L B0 qep qR : ℕ) (gMain la : Bool) (tL : Option ℕ) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketModeRevealC L gMain la tL hE ctxE pE vpE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + vpE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 37 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15200) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketModeRevealC L gMain la tL hE ctxE pE vpE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) vpE) + (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55200) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketModeRevealC L gMain la tL hE ctxE pE vpE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) vpE) + (10 * bits L + 2 * bits (healEpoch tL) + 16 * bits (qep + qR + B0 + 1) + 13200) := by
  cases gMain <;> rdsl_ub! using [ckas! fsMultiDFBucketRevealC_bounds L B0 qep qR la]

private theorem fsMultiDFBucketPaperModeStartRecvC_bounds (L B0 qep qR : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' (.base .γ)) (σE : Expr OO_cka Γ' (.base .sig)) (tnE : Expr OO_cka Γ' (.base .t)) :
    (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperModeStartRecvC L 4 qep gMain tL par hE ctxE pE tE γE σE tnE).cost ≤
      2 * (hE.cost + ctxE.cost + pE.cost + tE.cost + γE.cost + σE.cost + tnE.cost) +
        (2500 * L + 4 * bits (qep + 1) + 37 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15200) ∧
    compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperModeStartRecvC L 4 qep gMain tL par hE ctxE pE tE γE σE tnE) ≤
      4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
        exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) γE + exprExcessUB (ckaOpC B0) σE +
        exprExcessUB (ckaOpC B0) tnE) + (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55200) ∧
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperModeStartRecvC L 4 qep gMain tL par hE ctxE pE tE γE σE tnE) ≤
      4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE +
        exprSizeW (ckaOpS B0) tE + exprSizeW (ckaOpS B0) γE + exprSizeW (ckaOpS B0) σE +
        exprSizeW (ckaOpS B0) tnE) +
        (13 * bits L + 5 * bits (healEpoch tL) + 6 * bits (tL.getD 0) + bits (qep + 1) + 12000) := by
  cases gMain <;> rdsl_ub! using [cka! validGuessBucketParPaperE_bounds B0 tL par,
    ckas! fsMultiDFBucketPaperStartRecvC_bounds L B0 qep qR tL par]

private def hooksFSMultiDFBucketPaperModeRecvOnlyC (L B0 qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) :=
  { ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la with
    startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h)
    reveal := fun h _ _ _ => .ret (.pair .none h) }

private theorem hooksFSMultiDFBucketPaperModeC_bounds (L B0 qep qR : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    HooksCostBounded (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la)
      (2500 * L + 4 * bits (qep + 1) + 37 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15200) ∧
    HooksExcessBounded B0 ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la)
      (350 * L + 6 * bits (qep + 1) + 1500 * qR + 10 * B0 + 55200)
      (4900000 + 18 * bits (qep + 1) + 4500 * qR + 30 * B0)
      (9880000 + 18 * bits (qep + 1) + 6500 * qR + 50 * B0 + 3 * bits B0 + 700 * L) ∧
    HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! hooksFSMultiDFBucketPaperModeRecvOnlyC L B0 qep gMain tL par la)
      (13 * bits L + 5 * bits (healEpoch tL) + 6 * bits (tL.getD 0) + bits (qep + 1) + 12000)
      (48 * bits (qep + qR + B0 + 1) + 40000)
      (8 * bits L + 5 * bits B0 + 48 * bits (qep + qR + B0 + 1) + 45000) := by
  rcases ckas! hooksFSMultiDFBucketPaperC_bounds L B0 qep qR tL par la with ⟨hpC, hpE, hpS⟩
  refine ⟨⟨fun h ctx p t γ σ r => (hpC.startSend_le h ctx p t γ σ r).trans (by omega),
    fun h ctx p t γ σ tn => (ckas! fsMultiDFBucketPaperModeStartRecvC_bounds L B0 qep qR gMain tL par h ctx p t γ σ tn).1,
    fun h ctx p t ss hdr m pair => (hpC.fsSend_le h ctx p t ss hdr m pair).trans (by omega),
    fun h ctx p t rs hdr e rec_ => (hpC.fsRecv_le h ctx p t rs hdr e rec_).trans (by omega),
    fun h ctx p o n => (hpC.commit_le h ctx p o n).trans (by omega),
    fun h ctx p vp => (ckas! fsMultiDFBucketModeRevealC_bounds L B0 qep qR gMain la tL h ctx p vp).1⟩,
   ⟨fun h ctx p t γ σ r => (hpE.startSend_le h ctx p t γ σ r).trans (by omega),
    fun h ctx p t γ σ tn => (ckas! fsMultiDFBucketPaperModeStartRecvC_bounds L B0 qep qR gMain tL par h ctx p t γ σ tn).2.1,
    fun h ctx p t ss hdr m pair => hpE.fsSend_le h ctx p t ss hdr m pair,
    fun h ctx p t rs hdr e rec_ => hpE.fsRecv_le h ctx p t rs hdr e rec_,
    fun h ctx p o n => (hpE.commit_le h ctx p o n).trans (by omega),
    fun h ctx p vp => (ckas! fsMultiDFBucketModeRevealC_bounds L B0 qep qR gMain la tL h ctx p vp).2.1⟩,
   ⟨fun _ _ _ _ _ _ _ => by rdsl_sizeW_le [hooksFSMultiDFBucketPaperModeRecvOnlyC],
    fun h ctx p t γ σ tn => (ckas! fsMultiDFBucketPaperModeStartRecvC_bounds L B0 qep qR gMain tL par h ctx p t γ σ tn).2.2,
    fun h ctx p t ss hdr m pair => hpS.fsSend_le h ctx p t ss hdr m pair,
    fun h ctx p t rs hdr e rec_ => hpS.fsRecv_le h ctx p t rs hdr e rec_,
    fun _ _ _ _ _ => by rdsl_sizeW_le [hooksFSMultiDFBucketPaperModeRecvOnlyC,
      _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC, _root_.CryptoGames.SM.Construction.fsMultiDFBucketCommitC],
    fun _ _ _ _ => by rdsl_sizeW_le [hooksFSMultiDFBucketPaperModeRecvOnlyC]⟩⟩

private theorem bucketModeHandleDFPaperC_compCostW_le_gen (L B0 qep qR maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) (H Ho Hs Hr C_inj : ℕ) {hk : _}
    (hhk_eq : hk = ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la)
    (cfg : _root_.CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg_eq : cfg = _root_.CryptoGames.SM.Construction.bucketParPaperAuthCfgEC 4 tL par)
    (hcfgC : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), (cfg.injectFullE e).cost ≤ 3 * e.cost + C_inj)
    (hcfgE : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprExcessUB (ckaOpC B0) (cfg.injectFullE e) ≤ 4 * exprExcessUB (ckaOpC B0) e)
    (hhkC : HooksCostBounded hk H) (hhkE : HooksExcessBounded B0 ckaSampC (fsMultiQueryC qep qR B0) hk Ho Hs Hr) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B0 1 4 qep maxSkip gMain la tL par).handle ≤
      3 * H + 2 * Ho + Hs + Hr + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 45000 := by
  have hΔ : (3 : ℕ) ≤ 4 := by omega
  let vpT := mVpTy
  let M := 3 * H + 2 * Ho + Hs + Hr + 6000 * L + 5 * bits qep + 2 * (maxSkip + 1) + C_inj + 44000
  have hrvC : ∀ {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
      (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy),
      (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketModeRevealC L gMain la tL hE ctxE pE vpE).cost ≤
        2 * (hE.cost + ctxE.cost + pE.cost + vpE.cost) + H := by
    intro Γ' hE ctxE pE vpE; have h := hhkC.reveal_le hE ctxE pE vpE
    rw [hhk_eq] at h; exact h
  have hrvE : ∀ {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
      (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy),
      compExcessUB (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0)
        (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketModeRevealC L gMain la tL hE ctxE pE vpE) ≤
        4 * (exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) ctxE + exprExcessUB (ckaOpC B0) pE +
          exprExcessUB (ckaOpC B0) vpE) + Ho := by
    intro Γ' hE ctxE pE vpE; have h := hhkE.reveal_le hE ctxE pE vpE
    rw [hhk_eq] at h; exact h
  dsimp only [_root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen, _root_.CryptoGames.SM.Construction.bucketModeHandleDFPaperC]
  rw [← hhk_eq, ← hcfg_eq]; clear hhk_eq hcfg_eq; change compCostW _ _ _ _ ≤ _
  refine (compCostW_bind_ret_le _ _ (ce := 10) (ck := M + 50) (by rdsl_ub!)
    ((compCostW_caseSum_le _ _ _ 5 (M + 40) (by rdsl_ub!)
      ((compCostW_caseSum_le _ _ _ 2 (M + 35) (by rdsl_ub!)
        ((compCostW_caseSum_le _ _ _ 2 (M + 30) (by rdsl_ub!)
          ((compCostW_caseSum_le _ _ _ 2 (M + 25) (by rdsl_ub!)
            ((compCostW_caseSum_le _ _ _ 2 (M + 20) (by rdsl_ub!) ?_ ?_).trans (by omega))
            ?_).trans (by omega))
          ?_).trans (by omega))
        ?_).trans (by omega))
      ?_).trans (by omega))).trans (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 2 * H + 800 * L + 5 * bits qep + 3000) (b := Ho + Hs + 100)
      (by rdsl_ub! using [DFProgBucketBounds.cEpMgmtE_any_cost_le (O' := OO_cka) (vpT := vpT) 3 qep hΔ,
            DFProgBucketBounds.vSendC_any_cost_le hk H hhkC,
            DFProgBucketBounds.cRecordE_any_cost_le (O' := OO_cka) (vpT := vpT) L 3 hΔ])
      (by rdsl_ub! using [vSendC_excessUB_le hk Ho Hs Hr hhkE]) (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 50) (b := 0) (by rdsl_ub!) (by rdsl_ub!) (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 3 * H + 800 * L + 2 * maxSkip + 5600) (b := 2 * Ho + Hr + 150 * L + 32100)
      (by rdsl_ub! using [DFProgBucketBounds.deliverEC_any_cost_le hk H L maxSkip cfg hhkC])
      (by rdsl_ub! using [DFProgBucketBounds.deliverEC_any_excessUB_le hk Ho Hs Hr L maxSkip cfg hhkE])
      (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 3 * H + 800 * L + bits qep + C_inj + 5200) (b := 2 * Ho + Hr + 150 * L + 700)
      (by rdsl_ub! using [DFProgBucketBounds.injectEC_anyCfg_cost_le hk H L 3 qep C_inj hΔ cfg hcfgC hhkC])
      (by rdsl_ub! using [DFProgBucketBounds.injectEC_anyCfg_excessUB_le hk Ho Hs Hr L 3 qep cfg hcfgE hhkE])
      (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := H + 5900 * L + 5000) (b := Ho + Hr + 1000)
      (by rdsl_ub! using [DFProgBucketBounds.cCorrAllowedPaperE_cost_le (O' := OO_cka) (vpT := vpT) L,
            DFProgBucketBounds.cAfterCorrE_cost_le (O' := OO_cka) (vpT := vpT) L, hrvC])
      (by rdsl_ub! using [hrvE]) (by dsimp only [M]; omega)
  · exact compCostW_le_of_parts (a := 3 * H + 800 * L + bits qep + C_inj + 5400) (b := 2 * Ho + Hr + 300 * L + 1200)
      (by rdsl_ub! using [DFProgBucketBounds.deliverForgeEC_anyCfg_cost_le hk H L 3 qep C_inj hΔ cfg hcfgC hhkC])
      (by rdsl_ub! using [DFProgBucketBounds.deliverForgeEC_anyCfg_excessUB_le hk Ho Hs Hr L 3 qep cfg hcfgE hhkE])
      (by dsimp only [M]; omega)

private theorem bucketModeHandleDFPaperC_sizeW_le_tight (L B0 qep qR maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) (Ho_send Ho_recv Hs Hr Hrev S_inj : ℕ) {hkMode : _}
    (hhk_eq : hkMode = ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la)
    (cfg : _root_.CryptoGames.SM.Engine.ConfigEC OO_cka)
    (hcfg_eq : cfg = _root_.CryptoGames.SM.Construction.bucketParPaperAuthCfgEC 4 tL par)
    (hcfg : ∀ {Γ'} (e : Expr OO_cka Γ' .nat), exprSizeW (ckaOpS B0) (cfg.injectFullE e) ≤ 4 * exprSizeW (ckaOpS B0) e + S_inj)
    (hhk_send : HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la) Ho_send Hs Hr)
    (hhk_recv : HooksSizeBounded B0 ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! hooksFSMultiDFBucketPaperModeRecvOnlyC L B0 qep gMain tL par la) Ho_recv Hs Hr)
    (hrev_fn : ∀ {Γ'} (hE : Expr OO_cka Γ' mbHsTy) (ctxE : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy mVpTy))
        (pE : Expr OO_cka Γ' .bool) (vpE : Expr OO_cka Γ' mVpTy),
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
        (ckas! _root_.CryptoGames.SM.Construction.fsMultiDFBucketModeRevealC L gMain la tL hE ctxE pE vpE) ≤
        4 * (exprSizeW (ckaOpS B0) hE + exprSizeW (ckaOpS B0) ctxE + exprSizeW (ckaOpS B0) pE + exprSizeW (ckaOpS B0) vpE) + Hrev) :
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B0 1 4 qep maxSkip gMain la tL par).handle ≤
      Ho_send + 6 * Ho_recv + Hrev + Hs + 3 * Hr + 60 * bits L + 20 * bits qep + 10 * bits maxSkip + 8 * S_inj + 41000 := by
  let hkSend := ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperC L B0 1 4 qep tL par la
  let hkRecv := ckas! hooksFSMultiDFBucketPaperModeRecvOnlyC L B0 qep gMain tL par la
  let hkMode0 := ckas! _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B0 1 4 qep gMain tL par la
  have hΔ : (3 : ℕ) ≤ 4 := by omega
  have hqep1 := bits_succ_le qep
  have hvs := fun {Γ'} hE ctxE pE vpE mE pairE rE =>
    ProgSizeBounds.vSendC_sizeW_le hkSend Ho_send Hs Hr hhk_send (Γ' := Γ') hE ctxE pE vpE mE pairE rE
  have hdl := fun {Γ'} es q =>
    cka! DFProgBucketBounds.deliverEC_any_sizeW_le hkRecv Ho_recv Hs Hr L maxSkip cfg hhk_recv (Γ' := Γ') es q
  have hij := fun {Γ'} es q =>
    cka! DFProgBucketBounds.injectEC_anyCfg_sizeW_le hkRecv Ho_recv Hs Hr L 3 qep S_inj hΔ cfg hcfg hhk_recv (Γ' := Γ') es q
  have hdf := fun {Γ'} es q =>
    cka! DFProgBucketBounds.deliverForgeEC_anyCfg_sizeW_le hkRecv Ho_recv Hs Hr L 3 qep S_inj hΔ cfg hcfg hhk_recv (Γ' := Γ') es q
  change ∀ {Γ'} hE ctxE pE vpE mE pairE rE,
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (_root_.CryptoGames.SM.Engine.vSendC hkMode0 hE ctxE pE vpE mE pairE rE) ≤ _ at hvs
  change ∀ {Γ'} es q,
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (_root_.CryptoGames.SM.Engine.deliverEC hkMode0 L maxSkip cfg es q) ≤ _ at hdl
  change ∀ {Γ'} es q,
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (_root_.CryptoGames.SM.Engine.injectEC hkMode0 L 3 qep cfg es q) ≤ _ at hij
  change ∀ {Γ'} es q,
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0)
      (_root_.CryptoGames.SM.Engine.deliverForgeEC hkMode0 L 3 qep cfg es q) ≤ _ at hdf
  have hhk_eq0 : hkMode = hkMode0 := hhk_eq
  rw [← hhk_eq0] at hvs hdl hij hdf
  dsimp only [_root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen, _root_.CryptoGames.SM.Construction.bucketModeHandleDFPaperC]
  rw [← hhk_eq, ← hcfg_eq]
  clear hhk_eq hhk_eq0 hcfg_eq hhk_send hhk_recv hkSend hkRecv hkMode0
  rdsl_ub! keeping [_root_.CryptoGames.SM.Engine.vSendC, _root_.CryptoGames.SM.Engine.deliverEC,
      _root_.CryptoGames.SM.Engine.injectEC, _root_.CryptoGames.SM.Engine.deliverForgeEC,
      _root_.CryptoGames.SM.Construction.fsMultiDFBucketModeRevealC]
    using [hvs, hdl, hij, hrev_fn, hdf]

private theorem bucketModeHandleDFPaperC_compCostW_le (L B0 qepC qR maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B0 1 4 qepC maxSkip gMain la tL par).handle ≤
      3 * (2500 * L + 4 * bits (qepC + 1) + 37 * bits (healEpoch tL) + 10 * bits (tL.getD 0) + (B0 + 1) + 15200) +
      2 * (350 * L + 6 * bits (qepC + 1) + 1500 * qR + 10 * B0 + 55200) +
      (4900000 + 18 * bits (qepC + 1) + 4500 * qR + 30 * B0) +
      (9880000 + 18 * bits (qepC + 1) + 6500 * qR + 50 * B0 + 3 * bits B0 + 700 * L) +
      6000 * L + 5 * bits qepC + 2 * (maxSkip + 1) + (2 * bits (tL.getD 0) + 80) + 45000 := by
  rcases ckas! hooksFSMultiDFBucketPaperModeC_bounds L B0 qepC qR gMain tL par la with ⟨hhkMC, hhkME, _⟩
  have hvg := fun {Γ'} (e : Expr OO_cka Γ' .nat) => cka! validGuessBucketParPaperE_bounds B0 tL par (Γ' := Γ') e
  exact ckas! bucketModeHandleDFPaperC_compCostW_le_gen L B0 qepC qR maxSkip gMain la tL par
    _ _ _ _ (2 * bits (tL.getD 0) + 80) rfl (_root_.CryptoGames.SM.Construction.bucketParPaperAuthCfgEC 4 tL par) rfl
    (fun e => (hvg e).1) (fun e => (hvg e).2.1) hhkMC hhkME

private theorem bucketModeHandleDFPaperC_sizeW_le (L B0 qepC qR maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B0 1 4 qepC maxSkip gMain la tL par).handle ≤
      (86 * bits L + 31 * bits (healEpoch tL) + 8 * bits (tL.getD 0) + bits (qepC + 1) + 16 * bits (qepC + qR + B0 + 1) + 30000) +
      6 * (13 * bits L + 5 * bits (healEpoch tL) + 6 * bits (tL.getD 0) + bits (qepC + 1) + 12000) +
      (10 * bits L + 2 * bits (healEpoch tL) + 16 * bits (qepC + qR + B0 + 1) + 13200) +
      (48 * bits (qepC + qR + B0 + 1) + 40000) +
      3 * (8 * bits L + 5 * bits B0 + 48 * bits (qepC + qR + B0 + 1) + 45000) +
      60 * bits L + 20 * bits qepC + 10 * bits maxSkip + 8 * (4 * bits (tL.getD 0) + 150) + 41000 := by
  rcases ckas! hooksFSMultiDFBucketPaperC_bounds L B0 qepC qR tL par la with ⟨_, _, hhkSendS⟩
  rcases ckas! hooksFSMultiDFBucketPaperModeC_bounds L B0 qepC qR gMain tL par la with ⟨_, _, hhkRecvS⟩
  have hvg := fun {Γ'} (e : Expr OO_cka Γ' .nat) => cka! validGuessBucketParPaperE_bounds B0 tL par (Γ' := Γ') e
  exact ckas! bucketModeHandleDFPaperC_sizeW_le_tight L B0 qepC qR maxSkip gMain la tL par
    _ _ _ _ _ (4 * bits (tL.getD 0) + 150) rfl (_root_.CryptoGames.SM.Construction.bucketParPaperAuthCfgEC 4 tL par) rfl
    (fun e => (hvg e).2.2) hhkSendS hhkRecvS
    (fun hE ctxE pE vpE => (ckas! fsMultiDFBucketModeRevealC_bounds L B0 qepC qR gMain la tL hE ctxE pE vpE).2.2)

private theorem redFSAuthDFPaperMultiBucketModeProg_bounds (q qepC qR : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) (hqepC : qepC ≤ q + 11) (htL : ∀ x, tL = some x → x ≤ qepC + 3) (hqR : qR ≤ 2 * q + 2) :
    let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
    let R := ckas! redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps gMain la tL par
    (compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.init +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.finish + 100500 ≤ fig8AtomicStepBound q qepC ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R.handle + 200100 ≤ fig8AtomicStepBound q qepC) ∧
    (compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0) R.finish ≤ 690000 + 400 * bits (ratchetCostBudget q qepC)) ∧
    R.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ R.finish.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  dsimp only
  let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
  obtain ⟨hbtL_qep, hbhe_qep, hbB0_bL, hbcomb_bL, hbqep1_bL, hbtL_bL, hbhe_bL, hbqep_bL⟩ := bucket_bit_facts hqepC htL hqR
  have hbq1 := bits_succ_le qepC; have hbB0_lin := bits_le_add_one B0; have hbL_lin := bits_le_add_one (q + 1)
  have h2bL := two_mul_bits_succ_add25_le_ratchet q qepC
  have hbm_const : bits maxForwardJumps = 15 := rfl; have hbL : bits L = bits (q + 1) := rfl
  have hmfj : maxForwardJumps = 25000 := rfl
  have hB0_val : (q + 1) * (maxForwardJumps + 1) = 25001 * (q + 1) := by rw [hmfj]; omega
  rcases ckas! initFSMultiDFBucketEStateC_bounds (qC := fsMultiQueryC qepC qR B0) (qS := fsMultiQueryS qepC qR B0)
    true B0 L qepC tL par with ⟨hi0C, hi0E, hi0S⟩
  dsimp only [cond] at hi0C hi0E hi0S
  rcases ckas! bucketMultiFinish_bounds (qC := fsMultiQueryC qepC qR B0) (qS := fsMultiQueryS qepC qR B0)
    L B0 qepC maxForwardJumps la tL par with ⟨hfC, hfE, hfS⟩
  have hhdW := ckas! bucketModeHandleDFPaperC_compCostW_le L B0 qepC qR maxForwardJumps gMain la tL par
  have hhdS := ckas! bucketModeHandleDFPaperC_sizeW_le L B0 qepC qR maxForwardJumps gMain la tL par
  have hiW := bind_ret_bucketInit_compCostW_le _ hi0C hi0E
  have hiS := bind_ret_bucketInit_compSizeW_le _ hi0S
  have hfW := compCostW_le_of_cost_excess _ hfC hfE
  have hifW : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
      (Comp.bind (ckas! _root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC L 4 qepC tL par (Γ' := [.unit]) (.bool false))
        (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) +
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
        (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen L B0 1 4 qepC maxForwardJumps la tL par).finish +
      100500 ≤ fig8AtomicStepBound q qepC := by
    refine (Nat.add_le_add (Nat.add_le_add hiW hfW) (Nat.le_refl 100500)).trans ?_
    refine le_fig8AtomicStepBound_linear_B0 q qepC B0 _ rfl ?_
    clear hhdW hhdS hi0C hi0E hi0S hfC hfE hfS hiW hiS hfW; dsimp only [B0, L] at *; omega
  have hhdW' : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0)
      (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B0 1 4 qepC maxForwardJumps gMain la tL par).handle +
      200100 ≤ fig8AtomicStepBound q qepC := by
    refine (Nat.add_le_add hhdW (Nat.le_refl 200100)).trans ?_
    refine le_fig8AtomicStepBound_linear_B0 q qepC B0 _ rfl ?_
    clear hhdW hhdS hi0C hi0E hi0S hfC hfE hfS hiW hiS hfW hifW; dsimp only [B0, L] at *; omega
  have hS' : compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0)
      (Comp.bind (ckas! _root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC L 4 qepC tL par (Γ' := [.unit]) (.bool false))
        (Comp.ret (.pair .unit (.pair .v0 (.none (t := .nat)))))) +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0)
        (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B0 1 4 qepC maxForwardJumps gMain la tL par).handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qepC qR B0)
        (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketProgGen L B0 1 4 qepC maxForwardJumps la tL par).finish ≤
      690000 + 400 * bits (ratchetCostBudget q qepC) := by
    refine (Nat.add_le_add (Nat.add_le_add hiS hhdS) hfS).trans ?_
    clear hhdW hhdS hi0C hi0E hi0S hfC hfE hfS hiW hiS hfW hifW hhdW'; dsimp only [B0, L] at *; omega
  exact ⟨⟨hifW, hhdW'⟩, hS',
    by simp only [redFSAuthDFPaperMultiBucketModeProg, _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen,
         _root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC_queries, Comp.queries, Nat.add_zero],
    by cases la <;> simp only [redFSAuthDFPaperMultiBucketModeProg, _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen,
         Comp.queries, Nat.add_zero, ↓reduceIte, Bool.false_eq_true, max_self],
    (ckas! _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg_totalQueries L B0 1 4 qepC maxForwardJumps gMain la tL par q).trans
      (Nat.mul_comm q 2).le⟩

local macro "solve_multi_mq" : tactic =>
  `(tactic| (simp only [_root_.CryptoGames.SM.Construction.initFSMultiEStateC,
    _root_.CryptoGames.SM.Construction.rootFSMultiC, _root_.CryptoGames.SM.Construction.finishFSMultiE,
    _root_.CryptoGames.SM.Construction.hooksFSMultiC, _root_.CryptoGames.SM.Construction.fsMultiStartSendC,
    _root_.CryptoGames.SM.Construction.fsMultiStartRecvC, _root_.CryptoGames.SM.Construction.lookupMultiFC,
    _root_.CryptoGames.SM.Construction.fsMultiFsSendC, _root_.CryptoGames.SM.Construction.fsMultiFsRecvC,
    _root_.CryptoGames.SM.Construction.fsMultiCommitC, _root_.CryptoGames.SM.Construction.fsMultiRevealC,
    _root_.CryptoGames.SM.Construction.initFSMultiDFEStateC, _root_.CryptoGames.SM.Construction.rootFSMultiDFC,
    _root_.CryptoGames.SM.Construction.lookupMultiDFFC, _root_.CryptoGames.SM.Construction.finishFSMultiDFE,
    _root_.CryptoGames.SM.Construction.hooksFSMultiDFC, _root_.CryptoGames.SM.Construction.fsMultiDFStartSendC,
    _root_.CryptoGames.SM.Construction.fsMultiDFStartRecvC, _root_.CryptoGames.SM.Construction.fsMultiDFFsSendC,
    _root_.CryptoGames.SM.Construction.fsMultiDFFsRecvC, _root_.CryptoGames.SM.Construction.fsMultiDFCommitC,
    _root_.CryptoGames.SM.Construction.fsMultiDFRevealC, _root_.CryptoGames.SM.Construction.initFSMultiDFBucketEStateC,
    _root_.CryptoGames.SM.Construction.rootFSMultiDFBucketC, _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketC,
    _root_.CryptoGames.SM.Construction.fsMultiDFBucketStartSendC, _root_.CryptoGames.SM.Construction.fsMultiDFBucketStartRecvC,
    _root_.CryptoGames.SM.Construction.lookupMultiDFBucketFC, _root_.CryptoGames.SM.Construction.fsMultiDFBucketFsSendC,
    _root_.CryptoGames.SM.Construction.fsMultiDFBucketFsRecvC, _root_.CryptoGames.SM.Construction.fsMultiDFBucketCommitC,
    _root_.CryptoGames.SM.Construction.fsMultiDFBucketRevealC, _root_.CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC,
    _root_.CryptoGames.SM.Construction.rootFSMultiDFBucketPaperC, _root_.CryptoGames.SM.Construction.bucketModeHandleDFPaperC,
    _root_.CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC, _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperStartSendC,
    _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperModeStartRecvC, _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperMainStartRecvC,
    _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperStartRecvC, _root_.CryptoGames.SM.Construction.fsMultiDFBucketPaperFsRecvC,
    _root_.CryptoGames.SM.Construction.fsMultiDFBucketModeRevealC, _root_.CryptoGames.SM.Construction.fsMultiDFBucketForgedHdrRevealC,
    _root_.CryptoGames.SM.Construction.rangeListC, _root_.CryptoGames.SM.Engine.implECDF, _root_.CryptoGames.SM.Engine.implEC,
    _root_.CryptoGames.SM.Engine.implECDFPaper, _root_.CryptoGames.SM.Engine.implECPaper,
    _root_.CryptoGames.SM.Engine.implECDFShiftedPaperGen, _root_.CryptoGames.SM.Engine.implECShiftedPaperGen,
    _root_.CryptoGames.SM.Engine.transmitEC, _root_.CryptoGames.SM.Engine.challEC, _root_.CryptoGames.SM.Engine.corrEC,
    _root_.CryptoGames.SM.Engine.corrECPaper, _root_.CryptoGames.SM.Engine.corrECShiftedPaper,
    _root_.CryptoGames.SM.Engine.injectECGen, _root_.CryptoGames.SM.Engine.injectECB1,
    _root_.CryptoGames.SM.Engine.deliverForgeECGen, _root_.CryptoGames.SM.Engine.deliverForgeECB1,
    _root_.CryptoGames.SM.Engine.vSendC, _root_.CryptoGames.SM.Engine.vSendStep1C,
    _root_.CryptoGames.SM.Engine.vRecvC, _root_.CryptoGames.SM.Engine.vRecvStep1C,
    _root_.CryptoGames.SM.Engine.commitEC, _root_.CryptoGames.SM.Engine.deliverEC,
    _root_.CryptoGames.SM.Engine.injectEC, _root_.CryptoGames.SM.Engine.deliverForgeEC,
    redFSAuthDFMultiProg, redFSAuthDFMultiBucketProg, redFSAuthDFPaperMultiProg,
    redFSAuthDFShiftedPaperMultiProg, redFSAuthDFShiftedDir2PaperMultiProg,
    redFSAuthDFShiftedPaperMultiGenProg, redFSAuthDFPaperMultiBucketModeProg,
    _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen,
    compListMNodes, compQueryCount, Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
    Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    Bool.cond_true, Bool.cond_false]; try omega))

private theorem redFSAuthDFMultiProg_mq_le (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    let R := ckas! redFSAuthDFMultiProg L B Δcka qep maxSkip la tL t
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 ∧
      compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 := by
  intro R; dsimp only [R]; constructor <;> (cases la <;> solve_multi_mq)

private theorem redFSAuthDFMultiBucketProg_mq_le (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := ckas! redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 ∧
      compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 := by
  intro R; dsimp only [R]; constructor <;> (cases la <;> solve_multi_mq)

private theorem redFSAuthDFPaperMultiProg_mq_le (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    let R := ckas! redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 ∧
      compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 := by
  intro R; dsimp only [R]; constructor <;> (cases la <;> solve_multi_mq)

private theorem redFSAuthDFShiftedPaperMultiProg_mq_le (L B Δcka qep maxSkip tL t : ℕ) (la : Bool) :
    let R := ckas! redFSAuthDFShiftedPaperMultiProg L B Δcka qep maxSkip tL t la
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 ∧
      compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 := by
  intro R; dsimp only [R]; constructor <;> (cases la <;> solve_multi_mq)

private theorem redFSAuthDFShiftedDir2PaperMultiProg_mq_le (L B qep maxSkip tL t : ℕ) (la : Bool) :
    let R := ckas! redFSAuthDFShiftedDir2PaperMultiProg L B qep maxSkip tL t la
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 ∧
      compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 := by
  intro R; dsimp only [R]; constructor <;> (cases la <;> solve_multi_mq)

private theorem redFSAuthDFPaperMultiBucketModeProg_listM_le (L B Δcka Δbucket qep maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    let R := ckas! redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep maxSkip gMain la tL par
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 20 := by
  intro R; dsimp only [R]; cases gMain <;> cases la <;> solve_multi_mq

private theorem redFSAuthDFPaperMultiBucketModeProg_qCount_le (L B Δcka Δbucket qep maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    let R := ckas! redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep maxSkip gMain la tL par
    compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 25 := by
  intro R; dsimp only [R]; cases gMain <;> cases la <;> solve_multi_mq

end MultiFsAllBounds

/-! ### 6. List/Query Node Count Automation & Stage-2 Concrete `GRedBounded` Theorems -/

section CoinBranchCombinator

private theorem gRedBounded_mono_budget {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ}
    {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G C rIn aIn aOut out}
    {wTag : I.Tag → ℕ} {wSamp : I.smp.Samp → ℕ}
    {q qOut B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (hIo : ReductionDsl.IoHonest O I C)
    (h : GRedBounded R wTag wSamp q qOut B₁) :
    GRedBounded R wTag wSamp q qOut B₂ := by
  rcases h with ⟨hCost, hSize, hQ, hOps, hSmp, hSig, hNoTbl, -, hFits⟩
  refine ⟨hCost.trans hB, hSize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (bits_mono hB)) _),
    hQ, hOps, hSmp, hSig, hNoTbl, fun W => R.time_le_timeBudget_of_ioHonest hIo (hCost.trans hB) _,
    fun B hv A hAq hAf x hx => (hFits B hv A hAq hAf x hx).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega)))⟩

private theorem ratchetCostBudget_mono_qep {q qep₁ qep₂ : ℕ} (h : qep₁ ≤ qep₂) :
    ratchetCostBudget q qep₁ ≤ ratchetCostBudget q qep₂ :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left (bits_mono h) _)

end CoinBranchCombinator

section Stage2FsMultiAtomicProgs

set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt)

local instance : Nonempty Pt := ⟨0⟩

private theorem aux_ckaOpS_eq (B0 : ℕ) :
    Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0 = ckaOpS B0 := by
  funext o; cases o <;> rfl

private theorem aux_exprSizeW_eq {S' : Sig} {O' : Ops S'} (opS : O'.Op → ℕ)
    {Γ' : List (Ty S')} {t' : Ty S'} (e : Expr O' Γ' t') :
    Computational.Proofs.SessionCostedFig8.BundlesAuxSize.exprSizeW opS e = exprSizeW opS e := by
  induction e <;> simp [Computational.Proofs.SessionCostedFig8.BundlesAuxSize.exprSizeW, exprSizeW, *]

private theorem aux_compSizeW_eq {S' : Sig} {O' : Ops S'} {ι : Type} {TSp : OracleSpec ι}
    {I' : Iface S' TSp} (opS : O'.Op → ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)
    {Γ' : List (Ty S')} {t' : Ty S'} (c : Comp O' I' Γ' t') :
    Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW opS sS qS c = compSizeW opS sS qS c := by
  induction c <;> simp [Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW, compSizeW, aux_exprSizeW_eq, *]

private theorem aux_size_of_bundles_size {S' : Sig} {O' : Ops S'} {ι : Type} {TSp : OracleSpec ι}
    {I' : Iface S' TSp} {opS₁ opS₂ : O'.Op → ℕ} {sS₁ sS₂ : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {Γ₁ Γ₂ Γ₃ : List (Ty S')} {t₁ t₂ t₃ : Ty S'}
    {c₁ : Comp O' I' Γ₁ t₁} {c₂ : Comp O' I' Γ₂ t₂} {c₃ : Comp O' I' Γ₃ t₃} {bound : ℕ}
    (hop : opS₁ = opS₂) (hsS : sS₁ = sS₂)
    (hs : compSizeW opS₂ sS₂ qS c₁ + compSizeW opS₂ sS₂ qS c₂ + compSizeW opS₂ sS₂ qS c₃ + 400 ≤ bound) :
    Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW opS₁ sS₁ qS c₁ +
      Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW opS₁ sS₁ qS c₂ +
      Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW opS₁ sS₁ qS c₃ + 400 ≤ bound := by
  subst hop; subst hsS; simpa only [aux_compSizeW_eq] using hs

theorem redFSAuthDFMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFMultiAtomicProg; dsimp only; split_ifs with h
  · obtain ⟨hp, hs, hq⟩ := redFSAuthDFMultiProg_bounds q qep qR la tL t hqep h.1 h.2.1 h.2.2
    obtain ⟨hLM, hQC⟩ := redFSAuthDFMultiProg_mq_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps la tL t
    exact compileFsMultiDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j
      qep qR ((q + 1) * (maxForwardJumps + 1))
      (redFSAuthDFMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps la tL t)
      q (2 * q) (hB0 := Nat.mul_le_mul_right _ (by omega)) (hparts := hp)
      (hSize := aux_size_of_bundles_size (aux_ckaOpS_eq _) rfl hs) (hQ := hq) (hqOut := le_rfl)
      (hListM := hLM) (hqCount := hQC)
  · exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 * q)

theorem redFSAuthDFMultiBucketAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFMultiBucketAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL par)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFMultiBucketAtomicProg; dsimp only; split_ifs with h
  · obtain ⟨hp, hs, hq⟩ := redFSAuthDFMultiBucketProg_bounds q qep qR la tL par hqep h.1 h.2
    obtain ⟨hLM, hQC⟩ := redFSAuthDFMultiBucketProg_mq_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 qep maxForwardJumps la tL par
    exact compileFsMultiDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j
      qep qR ((q + 1) * (maxForwardJumps + 1))
      (redFSAuthDFMultiBucketProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 qep maxForwardJumps la tL par)
      q (2 * q) (hB0 := Nat.mul_le_mul_right _ (by omega)) (hparts := hp)
      (hSize := aux_size_of_bundles_size (aux_ckaOpS_eq _) rfl hs) (hQ := hq) (hqOut := le_rfl)
      (hListM := hLM) (hqCount := hQC)
  · exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 * q)

theorem redFSAuthDFPaperMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFPaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFPaperMultiAtomicProg; dsimp only; split_ifs with h
  · obtain ⟨hp, hs, hq⟩ := redFSAuthDFPaperMultiProg_bounds q qep qR la tL t hqep h.1 h.2.1 h.2.2
    obtain ⟨hLM, hQC⟩ := redFSAuthDFPaperMultiProg_mq_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps la tL t
    exact compileFsMultiDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j
      qep qR ((q + 1) * (maxForwardJumps + 1))
      (redFSAuthDFPaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps la tL t)
      q (2 * q) (hB0 := Nat.mul_le_mul_right _ (by omega)) (hparts := hp)
      (hSize := aux_size_of_bundles_size (aux_ckaOpS_eq _) rfl hs) (hQ := hq) (hqOut := le_rfl)
      (hListM := hLM) (hqCount := hQC)
  · exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 * q)

theorem redFSAuthDFShiftedPaperMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFShiftedPaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFShiftedPaperMultiAtomicProg; dsimp only; split_ifs with h
  · obtain ⟨hp, hs, hq⟩ := redFSAuthDFShiftedPaperMultiGenProg_bounds
      q qep qR 1 (t - 2) t true la (Or.inl ⟨rfl, rfl⟩) hqep (by omega) h.1 h.2
    obtain ⟨hLM, hQC⟩ := redFSAuthDFShiftedPaperMultiProg_mq_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps (t - 2) t la
    exact compileFsMultiDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j
      qep qR ((q + 1) * (maxForwardJumps + 1))
      (redFSAuthDFShiftedPaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps (t - 2) t la)
      q (2 * q) (hB0 := Nat.mul_le_mul_right _ (by omega)) (hparts := hp)
      (hSize := aux_size_of_bundles_size (aux_ckaOpS_eq _) rfl hs) (hQ := hq) (hqOut := le_rfl)
      (hListM := hLM) (hqCount := hQC)
  · exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 * q)

theorem redFSAuthDFShiftedDir2PaperMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFShiftedDir2PaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFShiftedDir2PaperMultiAtomicProg; dsimp only; split_ifs with h
  · obtain ⟨hp, hs, hq⟩ := redFSAuthDFShiftedPaperMultiGenProg_bounds
      q qep qR 0 (t - 1) t false la (Or.inr ⟨rfl, rfl⟩) hqep (by omega) h.1 h.2
    obtain ⟨hLM, hQC⟩ := redFSAuthDFShiftedDir2PaperMultiProg_mq_le (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps (t - 1) t la
    exact compileFsMultiDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j
      qep qR ((q + 1) * (maxForwardJumps + 1))
      (redFSAuthDFShiftedDir2PaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) qep maxForwardJumps (t - 1) t la)
      q (2 * q) (hB0 := Nat.mul_le_mul_right _ (by omega)) (hparts := hp)
      (hSize := aux_size_of_bundles_size (aux_ckaOpS_eq _) rfl hs) (hQ := hq) (hqOut := le_rfl)
      (hListM := hLM) (hqCount := hQC)
  · exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 * q)

theorem redFSAuthDFCasePaperMultiAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep : qep ≤ q + 11 := by omega) :
    GRedBounded
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFCasePaperMultiAtomicProg; split_ifs
  · exact redFSAuthDFShiftedDir2PaperMultiAtomicProg_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep t hqep
  · exact redFSAuthDFShiftedPaperMultiAtomicProg_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep t hqep
  · exact redFSAuthDFPaperMultiAtomicProg_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL t hqep

theorem redFSAuthDFPaperMultiBucketAtomicProg_gRedBounded
    (stage la : Bool) (j qR q qep : ℕ) (tL : Option ℕ) (par : Bool) :
    GRedBounded
      (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT idOf lam stage la j qR q qep tL par)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  unfold redFSAuthDFPaperMultiBucketAtomicProg; dsimp only; split_ifs with h
  · refine gRedBounded_mono_budget (ratchetCostBudget_mono_qep (Nat.min_le_left qep (q + 11)))
      (ReductionDsl.fsaeadHeaderIface_ioHonest ℓ Pt C Dh encPt encT lam) ?_
    let qepC := min qep (q + 11); let L := q + 1; let B0 := (q + 1) * (maxForwardJumps + 1)
    have hqepC : qepC ≤ q + 11 := Nat.min_le_right qep (q + 11)
    let I0 := fsaeadMultiHeaderAdIface (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let C0 := prngSMCodecDF (BitVec 256) (_root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    let R₁ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I0
        (_root_.CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
        C0 .unit .unit .bool .bool := redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps true la tL par
    let R₂ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I0
        (_root_.CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
        C0 .unit .unit .bool .bool := redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps false la tL par
    let Rbranch := ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 R₁ R₂
    let cCoin := Comp.sample (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (I := I0) (Γ := [.unit]) CKASamp.bit .unit
    obtain ⟨⟨hif₁, hhd₁⟩, hs₁, hiQ₁, hfQ₁, htQ₁⟩ :=
      redFSAuthDFPaperMultiBucketModeProg_bounds q qepC qR true la tL par hqepC h.1 h.2
    obtain ⟨⟨hif₂, hhd₂⟩, hs₂, hiQ₂, hfQ₂, htQ₂⟩ :=
      redFSAuthDFPaperMultiBucketModeProg_bounds q qepC qR false la tL par hqepC h.1 h.2
    have hLM₁ : compListMNodes R₁.init + compListMNodes R₁.handle + compListMNodes R₁.finish ≤ 20 :=
      redFSAuthDFPaperMultiBucketModeProg_listM_le L B0 1 4 qepC maxForwardJumps true la tL par
    have hQC₁ : compQueryCount R₁.init + compQueryCount R₁.handle + compQueryCount R₁.finish ≤ 25 :=
      redFSAuthDFPaperMultiBucketModeProg_qCount_le L B0 1 4 qepC maxForwardJumps true la tL par
    have hLM₂ : compListMNodes R₂.init + compListMNodes R₂.handle + compListMNodes R₂.finish ≤ 20 :=
      redFSAuthDFPaperMultiBucketModeProg_listM_le L B0 1 4 qepC maxForwardJumps false la tL par
    have hQC₂ : compQueryCount R₂.init + compQueryCount R₂.handle + compQueryCount R₂.finish ≤ 25 :=
      redFSAuthDFPaperMultiBucketModeProg_qCount_le L B0 1 4 qepC maxForwardJumps false la tL par
    have hQ := coinBranchRed_totalQueries_le (fun _ => 1) (fun _ => 0) cCoin R₁ R₂ q (2 * q) rfl hiQ₁ hiQ₂ hfQ₁ hfQ₂ htQ₁ htQ₂
    have hinit_cost : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R₂.init =
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R₁.init := rfl
    have hfin_cost : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R₂.finish =
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) R₁.finish := rfl
    have hcCoinW : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) cCoin ≤ 210 := by
      simp [cCoin, compCostW, exprCostW, ckaSampC]
    have hparts : compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) Rbranch.init +
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) Rbranch.finish + 100000 ≤ fig8AtomicStepBound q qepC ∧
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) Rbranch.handle + 200000 ≤ fig8AtomicStepBound q qepC := by
      dsimp only [Rbranch, ckaCoinBranchDFRed]
      rcases coinBranchRed_compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qepC qR B0) cCoin R₁ R₂ with ⟨hciW, hchW, hcfW⟩
      simp only [Nat.max_def] at hciW hchW hcfW; rw [hinit_cost] at hciW; rw [hfin_cost] at hcfW
      dsimp only [R₁, R₂, L, B0, cCoin] at hcCoinW hciW hchW hcfW ⊢; split_ifs at hciW hchW hcfW <;> omega
    have hcCoinS : Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW
        (Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0)
        Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaSampS (fsMultiQueryS qepC qR B0) cCoin ≤ 20 := by
      simp [cCoin, Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW,
        Computational.Proofs.SessionCostedFig8.BundlesAuxSize.exprSizeW,
        Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaSampS]
    have hsS_eq : Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaSampS = ckaSampS := rfl
    have hSize : Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW
          (Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0)
          Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaSampS (fsMultiQueryS qepC qR B0) Rbranch.init +
        Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW
          (Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0)
          Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaSampS (fsMultiQueryS qepC qR B0) Rbranch.handle +
        Computational.Proofs.SessionCostedFig8.BundlesAuxSize.compSizeW
          (Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0)
          Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaSampS (fsMultiQueryS qepC qR B0) Rbranch.finish + 400 ≤
          1400000 + 810 * bits (ratchetCostBudget q qepC) := by
      dsimp only [Rbranch, ckaCoinBranchDFRed]
      rcases coinBranchRed_compSizeW (Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaOpS B0)
        Computational.Proofs.SessionCostedFig8.BundlesAuxSize.ckaSampS (fsMultiQueryS qepC qR B0) cCoin R₁ R₂ with ⟨hciS, hchS, hcfS⟩
      rw [hciS, hchS, hcfS]; simp only [aux_compSizeW_eq, aux_ckaOpS_eq, hsS_eq] at hcCoinS ⊢
      dsimp only [R₁, R₂, L, B0] at hcCoinS ⊢; omega
    have hLM : compListMNodes Rbranch.init + compListMNodes Rbranch.handle + compListMNodes Rbranch.finish ≤ 50 := by
      dsimp only [Rbranch, ckaCoinBranchDFRed]
      rcases coinBranchRed_compListMNodes cCoin R₁ R₂ with ⟨h1, h2, h3⟩
      have h0 : compListMNodes cCoin = 0 := rfl; rw [h1, h2, h3, h0]; dsimp only [R₁, R₂] at hLM₁ hLM₂ ⊢; omega
    have hQC : compQueryCount Rbranch.init + compQueryCount Rbranch.handle + compQueryCount Rbranch.finish ≤ 60 := by
      dsimp only [Rbranch, ckaCoinBranchDFRed]
      rcases coinBranchRed_compQueryCount cCoin R₁ R₂ with ⟨h1, h2, h3⟩
      have h0 : compQueryCount cCoin = 0 := rfl; rw [h1, h2, h3, h0]; dsimp only [R₁, R₂] at hQC₁ hQC₂ ⊢; omega
    exact compileFsMultiDFAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la j qepC qR B0 Rbranch q (2 * q)
      (hB0 := Nat.mul_le_mul_right _ (by omega)) (hparts := hparts) (hSize := hSize) (hQ := hQ) (hqOut := le_rfl)
      (hListM := hLM) (hqCount := hQC)
  · exact dummyFsStage2AtomicProg_gRedBounded Dh encPt C ℓ encT idOf lam qep q (2 * q)

end Stage2FsMultiAtomicProgs

end

end Computational.Proofs.SessionCostedFig8.DFProgFsStage2Bounds

-- AUTO-BRIDGE BEGIN
export Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (
  coinBranchRed
  coinBranchRed_eval
  ckaCoinBranchDFRed
  ckaCoinBranchDFRed_eval
  ckaCoinBranchDFRed_eval_sampleT
  ckaCoinBranchDFRed_isQueryBoundP
  redFSAuthDFMultiAtomicProg
  redFSAuthDFMultiBucketAtomicProg
  redFSAuthDFPaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg_eq_compile
)
-- AUTO-BRIDGE END
