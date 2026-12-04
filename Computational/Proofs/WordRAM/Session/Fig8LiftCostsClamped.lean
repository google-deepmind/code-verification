/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftCosts  -- proof-setup: allow-public-import Fig8Compile, ClassesInst, and QOutBounds types appear in exported clamped theorems
import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound
import Computational.Proofs.LegacySpec.Session.StatementComposed
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Unconditional `hcost` and `qOut` discharges for all 19 Figure 8 / outer / `DeliverForge` reductions (SC3)

**Not trusted.** Discharges **all 19 out of 19** `hcost` obligations and **all 22** `qOut`
target-query obligations across SC3's Figure 8 (`Fig8RAMReds`), outer Session simulator
(`simFig8`, `simDeliverForge`), and top-level `DeliverForge` (`challSimDF`, `B_cka`, `B_prng`,
`B_fs`, `B_cka_u`, `B_prng_u`, `B_fs_u`) reductions on `v1SessionRedsHaltedClamped` (and any
`sessionCostedReductionsBounded` bundle):

* **§1 `atomicSessionOps` step-cost positivity (`≥ 1`), `PostLe`, and `20×` `liftRed` cost bound**:
  * `atomicPureOp_cost_pos`, `atomicSessionOps_cost_pos`: every operator in `atomicSessionOps`
    (pure, `ptEnc`, `sym`, `grp`, `ptDec`, `curve`, `spqr`) has step cost `≥ 1`.
  * `postLe_sessTblL`: `PostLe (sessTblL ℓ Pt W C K Dh encPt encT decT lam)` holds unconditionally
    since `postC_sessTblL_le_one ≤ 1` (`1 + 4 = 5 ≤ 9 * O.cost o`).
  * `liftRed_sessTblL_totalCost_le20`: `(liftRed … R).totalCost qF ≤ 20 * R.totalCost qF` for
    **every** `R : CostedReduction` (including `.foldrB` and `.consumeFirstM`), via
    `OpQuery.liftRed_totalCost_le`.
* **§2 `1×` primitive-query bound (`wOpSamp`) for `liftE`, `liftC`, `liftRed`, and `reSampR`**:
  * `liftE_queries_wOpSamp_le_cost`, `liftC_queries_wOpSamp_le_cost`,
    `liftRed_totalQueries_wOpSamp_le_totalCost`: neither `guardQ` nor monadic/loop lifting overhead
    emits `.inl` (tabled op) or `.inr (.inl _)` (tabled `.base .pt` sampler) queries, so the total
    `sessPrimSpec` query count of `liftRed … R` is bounded **1×** by the **unlifted**
    `R.totalCost qF` (`≤ c`).
  * `reSamp_liftSessBase_prim_queryBound_unlift`: discharges the `capQ` primitive-query cap
    `advCls ℓ Pt ιW 1 ≤ c` directly from **unlifted** `R.totalCost qF ≤ c`.
* **§3 Unlifted-cost `AdvRedOK`, `DEqS`, and `CoinPathSub` compilation (`700 + cX ≤ 65536`)**:
  * `advRedOK_sessBaseCompileB_unlift`: combines `liftRed_sessTblL_totalCost_le20` (`20 * c`) with
    `CompileSim.compileRedB_time_phase_le` (`B ≤ 35`, `35 * 20 = 700`) directly against the trusted
    `MainSecurity.RAMBound.ramTime c qF n = 65536 * c + 1024 * ((qF + 1) * (n + 1)) + 1024` whenever
    `700 + cX ≤ 65536` (in particular whenever `35 + cX ≤ 1024`).
  * `runAdv_sessBaseCompileB_eq_reSamp_unlift`, `runAdv_sessBaseCompileB_deqS_unlift`,
    `runAdv_sessBaseCompileB_coinPathSub_unlift`: simulation agreement from unlifted
    `R.totalCost qF ≤ c`.
* **§4 `hcost`-free and `qOut`-free hole structures & unconditional clamped bundle theorems**:
  * `SessAdvUnliftBoundHoles`, `SessAdvUnliftSimHoles`, `Fig8UnliftBoundHoles`,
    `Fig8UnliftSimHoles`, `OuterDFUnliftBoundHoles`, `OuterDFUnliftSimHoles`: per-reduction compiler
    obligations with **zero** `hcost` fields and **zero** `qOut` fields.
  * `fig8RAMRedsOK_clamped`, `outerDF_advRedOK_clamped`, `fig8CompileAgree_clamped`,
    `fig8CompilePathSub_clamped`, `outerDFCompileAgree_clamped`, `outerDFCompilePathSub_clamped`:
    discharge all 19 `hcost` bounds and all 22 `qOut` bounds unconditionally from
    `v1SessionRedsHaltedClamped_bounded` + `Fig8LiftCosts`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec CanonBitCodec OracleRAMTransducer RAMMacros RAMSnapshot
  RAMHandleChainHaltsWithin GameWireCodec ramLiftCoins)
open MainSecurity.RAMBound (ramBudget ramTime ramTimeK ramQueryIOK ramTime0 adviceBudget unifBridge)
open ReductionDsl (Sig Ty Ops Iface GameCodec Expr Comp CostedReduction bits one_le_bits isGameQuery
  AtomicPureOp atomicPureOps AtomicSymOp atomicSymOps AtomicGroupOp atomicGroupOps AtomicSpqrKemOp
  atomicSpqrKemOps atomicPtEncOps atomicPtDecOps atomicCurveCheckOps atomicFsOps atomicFig8Ops
  atomicSessionOps AtomicBaseUnif atomicBaseSamplers atomicSamplers unifSamplers atomicSig
  ckaTargetIface prngTargetIface fsaeadHeaderIface fig8SmIface fig8SmIfaceDF)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ qFree guardQ liftE
  liftC liftRed PostLe WireBij liftRed_totalCost_le simulateQ_liftRed_eval postC postC_get)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  compQFit phaseOverhead compileRedB_eval_eqR_stateful compileRedB_time_phase_le
  dsl_phase_cost_le_totalCost)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (cntSim run_simulateQ_cntSim_query_bind
  SimBound simBound_of_isQueryBoundP isQueryBoundP_of_bind_mem_support
  simulateQ_capQ_eq_of_simBound wQ)
open Computational.Proofs.WordRAM.Session.WireTransport (ramTransducerBounded_transport)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij ckaTarget_fwdU prngWireBij
  prngTarget_fwdU fsaeadHeaderWireBij fsaeadHeader_fwdU fig8SmWireBij fig8Sm_fwdU fig8SmDFWireBij
  fig8SmDF_fwdU)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps fig8ToSessOps_eval
  fig8ToSessOps_totalCost withAtomicSmp withBaseSmp ptStbl sessBaseIface sessBaseWireBij
  sessReSampWireBij sessReSamp_bridgeCompat liftSessBaseRed liftSessBaseRed_eval
  liftSessBaseRed_totalCost liftSessBaseRed_totalQueries reSampEC compileRedB_reSampR sessReSampFn
  CoinPathSub coinPathSub_simAdv_reSampR deqS_simAdv_of_deqS ansOK_sessPt_simAdv
  runAdv_sessBaseCompileB_advEqW
  atomicSessionOps_tabled_cost_pos cka_primAdd_domain cka_primAdd_canon prng_primAdd_domain
  prng_primAdd_canon fs_primAdd_domain fs_primAdd_canon fig8_primAdd_domain fig8_primAdd_canon
  fig8DF_primAdd_domain fig8DF_primAdd_canon SessRedParams compileSessAdv compileFig8Adv
  Fig8RedParams compileFig8Reds Fig8CompileAgree OuterDFRedParams
  OuterDFCompiled compileOuterDF OuterDFCompileAgree)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW WFits advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (ratchetCostBudget_eq_native
  postC_sessTblL_le_one Fig8QOutBounds fig8QOutBounds_of_bounded OuterDFQOutBounds
  outerDFQOutBounds_of_bounded)
open SessionPrim (sessPrimSpec)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (Fig8CostedReds fig8CostedBounds)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes SessAdv Fig8AdvDF SessionCostedReductions
  sessionCostedReductionsBounded v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded
  ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (SessPrimArgs runAdv advWire advCls advDflt AdvRedOK Fig8RAMRedsOK
  SessG Fig8G Fig8DFG FsG CkaG PrngG gameOf)

namespace Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped

/-! ## 1. `atomicSessionOps` step-cost positivity (`≥ 1`), `PostLe`, and `20×` `liftRed` bound -/

section Cost20

theorem atomicPureOp_cost_pos (ℓ : ℕ) (p : AtomicPureOp) : 1 ≤ AtomicPureOp.cost ℓ p := by
  cases p with
  | pbytesLit w _ | bytesLit w _ | pbytesCons _ w | bytesCons _ w | pbytesTake w | pbytesDrop w
  | bytesTake w | bytesDrop w | pbytesLen w | bytesLen w | pbytesToBytes w | bytesToPbytes w =>
    have hw := w.pos
    simp only [AtomicPureOp.cost]
    omega
  | pbytesCat m n | pbytesEq m n | bytesCat m n | bytesEq m n | bytesLtOp m n
  | pbytesWiden m n | bytesWiden m n | pbytesTakeK m n | bytesTakeK m n =>
    have hm := m.pos
    have hn := n.pos
    simp only [AtomicPureOp.cost]
    omega
  | _ =>
    simp only [AtomicPureOp.cost]
    omega

theorem atomicSessionOps_cost_pos {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    1 ≤ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o := by
  rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact atomicPureOp_cost_pos ℓ p
  · simp [atomicSessionOps, atomicFig8Ops, atomicFsOps, atomicPtEncOps, Ops.sum]
  · cases o <;>
      simp [atomicSessionOps, atomicFig8Ops, atomicFsOps, atomicSymOps, AtomicSymOp.cost, Ops.sum]
    all_goals omega
  · cases o <;>
      simp [atomicSessionOps, atomicFig8Ops, atomicGroupOps, AtomicGroupOp.cost, Ops.sum]
  · simp [atomicSessionOps, atomicPtDecOps, Ops.sum]
  · simp [atomicSessionOps, atomicCurveCheckOps, Ops.sum]
  · simp [atomicSessionOps, atomicCurveCheckOps, Ops.sum]
  · cases o <;>
      simp [atomicSessionOps, atomicSpqrKemOps, AtomicSpqrKemOp.cost, Ops.sum]

theorem postLe_sessTblL (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    PostLe (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := by
  intro o h
  have hp : (((sessTblL ℓ Pt W C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
    rw [← postC_get h]
    exact postC_sessTblL_le_one ℓ Pt W C K Dh encPt encT decT lam o
  have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) o
  omega

/-- **Unconditional `20×` `liftRed` total-cost bound** on `sessTblL` + `ptStbl` for **every**
`CostedReduction` over `atomicSessionOps` (including `.foldrB` and `.consumeFirstM`). -/
theorem liftRed_sessTblL_totalCost_le20 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) (qF : ℕ) :
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalCost qF ≤
      20 * R.totalCost qF :=
  liftRed_totalCost_le atomicSessionOps_cost_pos
    (postLe_sessTblL ℓ Pt W C K Dh encPt encT decT lam) R qF

end Cost20

/-! ## 2. `1×` primitive-query bound (`wOpSamp`) for `liftE`, `liftC`, `liftRed`, and `reSampR` -/

section PrimQueries1x

section Generic

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')

/-- Tag weight counting `1` on tabled op-queries (`.inl _`) and tabled sampler-queries
(`.inr (.inl _)`), and `0` on original target tags (`.inr (.inr _)`). -/
@[expose] def wOpSamp : (withOpQ I Emb tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0))

variable {I Emb tbl stbl}

@[simp] theorem wOpSamp_inl (g : {o : O.Op // (tbl o).isSome = true}) :
    wOpSamp I Emb tbl stbl (.inl g) = 1 := rfl

@[simp] theorem wOpSamp_inr_inl (g : {s : I.smp.Samp // (stbl s).isSome = true}) :
    wOpSamp I Emb tbl stbl (.inr (.inl g)) = 1 := rfl

@[simp] theorem wOpSamp_inr_inr (g : I.Tag) :
    wOpSamp I Emb tbl stbl (.inr (.inr g)) = 0 := rfl

private theorem mul_le_mul_left_add1 (K a b : ℕ) (h : a ≤ b) : K * a ≤ K * (b + 1) :=
  Nat.mul_le_mul_left K (by omega)

/-- When every tabled op has `1 ≤ O.cost o`, `liftE` emits at most `e.cost` `wOpSamp` queries. -/
theorem liftE_queries_wOpSamp_le_cost (hcost : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) ≤ e.cost := by
  induction e with
  | op o a iha =>
    by_cases h : (tbl o).isSome = true
    · have hc := hcost o h
      simp only [liftE, h, ↓reduceDIte, Comp.queries, wOpSamp_inl, Expr.cost]
      omega
    · simp only [liftE, guardQ, h, ↓reduceDIte, Bool.false_eq_true]
      split_ifs <;> simp only [Comp.queries, Expr.cost] <;> omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    have hm := mul_le_mul_left_add1 K _ _ ihp
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.renameM_queries] <;> omega
  | foldrB K l z f ihl ihz ihf =>
    have hm := mul_le_mul_left_add1 K _ _ ihf
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.wk2, Comp.renameM_queries] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    have hmx : max ((liftE I Emb tbl stbl a).queries (wOpSamp I Emb tbl stbl) (fun _ => 0))
        ((liftE I Emb tbl stbl b).queries (wOpSamp I Emb tbl stbl) (fun _ => 0)) ≤
        max a.cost b.cost := max_le_max iha ihb
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.renameM_queries] <;> omega
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_queries, bits] at *
    all_goals omega

/-- When every tabled op has `1 ≤ O.cost o` and every tabled sampler has `1 ≤ I.smp.sCost s`,
`liftC` emits at most `c.cost` `wOpSamp` queries (`1×`, with zero syntactic-overhead blowup). -/
theorem liftC_queries_wOpSamp_le_cost (hcost : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hsmp : ∀ s, (stbl s).isSome = true → 1 ≤ I.smp.sCost s)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) ≤ c.cost := by
  induction c with
  | ret e =>
    have he := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]
    omega
  | bind c k ihc ihk =>
    simp only [liftC, Comp.queries, Comp.cost]
    omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost b
    have hmx := max_le_max ihc ihd
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries] <;> omega
  | sample s e =>
    have he := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]
    by_cases hs : (stbl s).isSome = true
    · have hsc := hsmp s hs
      rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, wOpSamp_inr_inl]
      · have he1 := Expr.one_le_cost e
        omega
      · omega
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
  | query g e =>
    have he := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, wOpSamp_inr_inr] <;> omega
  | iter n e body ih =>
    have he := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    have hm := mul_le_mul_left_add1 n _ _ ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    have hl := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost l
    have hm := mul_le_mul_left_add1 K _ _ ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | consumeFirstM K l p mk ih =>
    have hl := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost l
    have hmk := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost mk
    have hm : K * (liftE I Emb tbl stbl mk).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) +
        K * (liftC I Emb tbl stbl p).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) ≤
        K * (p.cost + mk.cost + 1) := by
      have hsum : (liftE I Emb tbl stbl mk).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) +
          (liftC I Emb tbl stbl p).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) ≤
          p.cost + mk.cost + 1 := by omega
      have hmul := Nat.mul_le_mul_left K hsum
      rw [Nat.mul_add] at hmul
      omega
    have hm0 := Nat.mul_le_mul_left K (show (liftC I Emb tbl stbl p).queries
        (wOpSamp I Emb tbl stbl) (fun _ => 0) ≤ p.cost + mk.cost + 1 by omega)
    simp only [liftC]
    split_ifs <;>
      simp only [Comp.queries, Comp.cost, Comp.renameM_queries, Nat.add_zero, Nat.zero_add] <;>
      omega
  | foldM K l z f ih =>
    have hl := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost l
    have hz := liftE_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost z
    have hm := mul_le_mul_left_add1 K _ _ ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries] <;> omega

/-- **`1×` `wOpSamp` query bound on `liftRed`**: tabled op and sampler queries of `liftRed … R` are
at most the **unlifted** `R.totalCost q`. -/
theorem liftRed_totalQueries_wOpSamp_le_totalCost {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (hcost : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hsmp : ∀ s, (stbl s).isSome = true → 1 ≤ I.smp.sCost s)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I Emb tbl stbl R).totalQueries (wOpSamp I Emb tbl stbl) (fun _ => 0) q ≤
      R.totalCost q := by
  have hi := liftC_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost hsmp R.init
  have hh := liftC_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost hsmp R.handle
  have hf := liftC_queries_wOpSamp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost hsmp R.finish
  have hm : (liftC I Emb tbl stbl R.handle).queries (wOpSamp I Emb tbl stbl) (fun _ => 0) ≤
      max I.uCost (R.handle.cost + Cd.codecCost) :=
    le_trans (by omega) (le_max_right _ _)
  have hqm := Nat.mul_le_mul_left q hm
  simp only [CostedReduction.totalQueries, CostedReduction.totalCost, liftRed]
  omega

end Generic

/-- **Automatic primitive-query cap (`advCls … 1 ≤ c`) on `reSampR f (liftSessBaseRed … R)`**
directly from the **unlifted** cost bound `R.totalCost qF ≤ c`. -/
theorem reSamp_liftSessBase_prim_queryBound_unlift {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    {qF c : ℕ} (hcost : R.totalCost qF ≤ c)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qF)
    (x : rIn.denote) :
    IsQueryBoundP
      ((reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).eval Adv x)
      (fun i => advCls ℓ Pt ιW 1 i = true) c := by
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let wTag := wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
  have hw_pred : ∀ g x', advCls ℓ Pt ιW 1 ((reSampI J f).enc g x') = true → 1 ≤ wTag g := by
    rintro (g | (s | g₀)) x' hcls
    · exact le_rfl
    · exact le_rfl
    · change advCls ℓ Pt ιW 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x')) = true at hcls
      cases henc : I.enc g₀ x' with
      | inl _ => simp [TEmbed.mid, henc, advCls] at hcls
      | inr _ => simp [TEmbed.mid, henc, advCls] at hcls
  have hU : ∀ u, ((reSampI J f).fwdU u).IsQueryBoundP (fun i => advCls ℓ Pt ιW 1 i = true) 0 := by
    intro u
    change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)).IsQueryBoundP _ 0
    rw [hIU u]
    simp [TEmbed.impl, TEmbed.mid, advCls]
  have hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := G)) qF := fun a =>
    (hQ a).of_imp fun q hq => by rcases q with _ | _ <;> simp [isGameQuery] at hq ⊢
  have hqb := CostedReduction.queryBound_eval
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R))
    (fun i => advCls ℓ Pt ιW 1 i = true) wTag (fun _ => 0) hw_pred hU Adv qF hA_game x
  have hq_eq : (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).totalQueries
        (I := reSampI J f) wTag (fun _ => 0) qF =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalQueries
          wTag (fun _ => 0) qF :=
    (totalQueries_reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
      wTag (fun _ => 0) qF).trans (liftSessBaseRed_totalQueries wTag R qF)
  have hle : (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).totalQueries
      (I := reSampI J f) wTag (fun _ => 0) qF ≤ c := by
    refine (le_of_eq hq_eq).trans ?_
    refine (liftRed_totalQueries_wOpSamp_le_totalCost
      (fun o ho => atomicSessionOps_tabled_cost_pos o ho) ?_ R qF).trans hcost
    intro s hs
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · simp [ReductionDsl.AtomicUnifBase.cost]
  exact hqb.mono hle

end PrimQueries1x

/-! ## 3. Unlifted-cost `AdvRedOK`, `DEqS`, and `CoinPathSub` compilation (`700 + cX ≤ 65536`) -/

section UnliftCompile

private theorem fst_run_simulateQ_cntSim {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec')) {α : Type}
    (Y : OracleComp spec α) (s : ℕ) :
    Prod.fst <$> (simulateQ (cntSim ps sim) Y).run s = simulateQ sim Y := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t k ih =>
    rw [run_simulateQ_cntSim_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u _

private theorem answersInSInv_cntSim {S : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} {J : Iface S T} (ps : ι → Bool)
    (impl : QueryImpl T (OracleComp spec')) (A : AnsPred J)
    (himpl : ∀ g x u, u ∈ support (impl (J.enc g x)) → A g x (J.dec g x u)) :
    AnswersInSInv (cntSim ps impl ∘ₛ wireBridge J) A (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun g x s _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (cntSim ps impl)
    (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) at hp
  have hp1 : p.1 ∈ support (Prod.fst <$> (simulateQ (cntSim ps impl)
      (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) := by
    rw [support_map]
    exact ⟨p, hp, rfl⟩
  rw [fst_run_simulateQ_cntSim, simulateQ_map, simulateQ_spec_query, support_map] at hp1
  obtain ⟨u, hu, hup⟩ := hp1
  exact hup ▸ himpl g x u hu

private theorem sessReSampFn_support_sub {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} (hw0 : 0 < w)
    (s : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.Samp)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.sDom s).denote) :
    ∀ v ∈ support (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0 s x),
      v ∈ support ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s x) := by
  rcases s with _ | _ | (_ | _ | _)
  · exact fun _ hv => hv
  · exact fun _ hv => hv
  · intro v _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _
  · intro v _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _
  · intro v _; simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers,
      AtomicBaseUnif.sort]; exact Set.mem_univ _

private theorem simBound_advCls0_of_sim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) {n : ℕ}
    (h : IsQueryBoundP (simulateQ (P.simAdv W) X) (wQ ιW) n) :
    SimBound X (P.simAdv W) (advCls ℓ Pt ιW 0) n := by
  suffices H : ∀ s,
      ∀ z ∈ support ((simulateQ (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W)) X).run s),
        z.2 ≤ s + n by
    intro z hz; simpa using H 0 z hz
  induction X using OracleComp.inductionOn generalizing n with
  | pure x => intro s z hz; simp at hz; subst hz; simp
  | query_bind t k ih =>
    intro s z hz
    rw [run_simulateQ_cntSim_query_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, hu, hz⟩ := hz
    simp only [simulateQ_bind, simulateQ_spec_query] at h
    rcases t with v | (pq | t')
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inl v)) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      exact ih u (by simpa using h'.2 u) s z (by simpa [advCls] using hz)
    · exact ih u (isQueryBoundP_of_bind_mem_support h hu) s z (by simpa [advCls] using hz)
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inr t')) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      have hn : 0 < n := by simpa using h'.1
      have := ih u (by simpa using h'.2 u) (s + 1) z (by simpa [advCls] using hz)
      omega

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]

omit [Inhabited Pt] in
/-- **`AdvRedOK` of a `liftSessBaseRed` compiled reduction from UNLIFTED `R.totalCost qF ≤ c`.**
Uses `liftRed_sessTblL_totalCost_le20` (`≤ 20 * c`) together with `B ≤ 35` (`35 * 20 = 700`) directly
against the trusted `MainSecurity.RAMBound.ramTime c qF n` (`65536 * c + …`), requiring only
`700 + cX ≤ 65536`. -/
theorem advRedOK_sessBaseCompileB_unlift {B : ℕ} (hB35 : B ≤ 35) (w : ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    [iD : BitCodec (Σ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote)]
    [iP : BitCodec (Σ q : (Σ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote),
      (wireSpec (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)).Range q)]
    (hI : WireBij W I)
    (hiD : iD = (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec)
    (hiP : iP = (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (g : GameWireCodec G) (dIn : rIn.denote) (dA : aIn.denote)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool)
    (rc : RedCode) {n qF c cX cW c0 : ℕ}
    (hL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hC : CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q))
    (hD : (compileRedB B w E EC
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc).descBits < 2 ^ 64)
    (hover : phaseOverhead rc.init + qF * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0)
    (hcost : R.totalCost qF ≤ c)
    (hcX : 700 + cX ≤ 65536) (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024)
    (hS : (compileRedB B w E EC
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc).tStep ≤
      ramTime c qF n)
    (hCh : RAMHandleChainHaltsWithin
      ((advWire ℓ Pt W g dIn dA).withBridge
        (wireBridgeT (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)))
      (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc)
      w RAMMacros.none qF n (ramBudget w n (ramTime c qF n)).space) :
    AdvRedOK (ℓ := ℓ) (Pt := Pt) W g dIn dA w n qF c
      (compileRedB B w E EC (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) rc) := by
  subst hiD hiP
  let _ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec
  let _ := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec
  let R' := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
  have hp := compileRedB_time_phase_le hB35 w E EC R' rc qF
  have hdsl : R'.init.cost + qF * R'.handle.cost + R'.finish.cost ≤ 20 * c := by
    refine (dsl_phase_cost_le_totalCost R' qF).trans ?_
    rw [liftSessBaseRed_totalCost]
    exact (liftRed_sessTblL_totalCost_le20 R qF).trans (Nat.mul_le_mul_left 20 hcost)
  have h700 : 35 * (R'.init.cost + qF * R'.handle.cost + R'.finish.cost) ≤ 700 * c := by
    have := Nat.mul_le_mul_left 35 hdsl
    omega
  have hcX_mul : (700 + cX) * c ≤ 65536 * c := Nat.mul_le_mul_right c hcX
  have hadd : (700 + cX) * c = 700 * c + cX * c := Nat.add_mul 700 cX c
  have hcW_mul : cW * ((qF + 1) * (n + 1)) ≤ 1024 * ((qF + 1) * (n + 1)) :=
    Nat.mul_le_mul_right _ hcW
  have hTime : (compileRedB B w E EC R' rc).tInit + qF * (compileRedB B w E EC R' rc).tStep +
      (compileRedB B w E EC R' rc).tFin ≤ ramTime c qF n := by
    simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
    nlinarith
  exact ramTransducerBounded_transport
    (Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI))
    (advWire ℓ Pt W g dIn dA) _ _ RAMMacros.none qF _ hL hC
    (by simp only [ramBudget, adviceBudget]; omega) hS hTime hCh


end UnliftCompile

/-! ## 4. `hcost`-free & `qOut`-free hole structures and unconditional clamped discharges -/

section UnliftHoles

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] [BitCodec aIn.denote]

/-- **`hcost`-free resource-bound compiler holes** for `compileSessAdv` at `(w, n, qF, c)`:
`R.totalCost qF ≤ c` is supplied externally from `sessionCostedReductionsBounded` (via
`v1SessionRedsHaltedClamped_bounded`), and `hover` allows `700 + cX ≤ 65536`. -/
structure SessAdvUnliftBoundHoles (hI : WireBij W I) (g : GameWireCodec G) (dIn : rIn.denote)
    (dA : aIn.denote) (w n qF c : ℕ)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool) : Prop where
  hB35 : p.B ≤ 35
  hDesc : (compileSessAdv w p R).descBits < 2 ^ 64
  hover : ∃ cX cW c0 : ℕ, 700 + cX ≤ 65536 ∧ cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead p.rc.init + qF * phaseOverhead p.rc.step + phaseOverhead p.rc.fin ≤
      cX * c + cW * (qF + 1) * (n + 1) + c0
  htStep : (compileSessAdv w p R).tStep ≤ ramTime c qF n
  hHalts : @RAMHandleChainHaltsWithin _ _ _ _ _ _ _ _ _ _
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec
    ((advWire ℓ Pt W g dIn dA).withBridge
      (wireBridgeT (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)))
    (compileSessAdv w p R) w RAMMacros.none qF n (ramBudget w n (ramTime c qF n)).space

omit [Inhabited Pt] [(t : ιW) → Inhabited (W t)] in
theorem compileSessAdv_ok_unlift {hI : WireBij W I}
    (hL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hC : CanonBitCodec (Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q))
    {g : GameWireCodec G} {dIn : rIn.denote} {dA : aIn.denote} {w n qF c : ℕ}
    {p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool}
    (hcost : R.totalCost qF ≤ c)
    (hb : SessAdvUnliftBoundHoles hI g dIn dA w n qF c p R) :
    AdvRedOK (ℓ := ℓ) (Pt := Pt) W g dIn dA w n qF c (compileSessAdv w p R) := by
  obtain ⟨cX, cW, c0, hcX, hcW, hc0, hover⟩ := hb.hover
  exact advRedOK_sessBaseCompileB_unlift
    (iD := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec)
    (iP := (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec)
    hb.hB35 w hI rfl rfl p.E p.EC g dIn dA R p.rc hL hC hb.hDesc hover
    hcost hcX hcW hc0 hb.htStep hb.hHalts

/-- **`hcost`-free and `qOut`-free simulation holes** for `compileSessAdv` on unit-input reductions
over an adversary class `AdvOK` and `W`-answer invariant `WFit`: both `R.totalCost qF ≤ c` and the
semantic target-query bound `IsQueryBoundP (R.eval (fun _ => X) ()) (·.isRight = true) qOut` are
supplied externally from `sessionCostedReductionsBounded` + `Fig8LiftCosts`.

### Satisfiability at `w = 64` (`RAMWordWindow w`, `RAMMacros.none`)
Uses `compileRedB_eval_eqR_stateful_q` restricted to reachable queries `Q` along `Reach` (dropping
unreachable SPQR ops on Figure 8 reductions and bounding `SpqrChainV` lengths on `simFig8` /
`simDeliverForge`) and `ImplWFit WFit` on target answers (`WFit := True` on `CkaG`/`PrngG`;
`< 2 ^ w` `.nat` counter bounds on `FsG`/`Fig8G`/`Fig8DFG`). -/
structure SessAdvUnliftSimHoles (WFit : ∀ t : W.Domain, W.Range t → Prop)
    (hI : WireBij W I) (g : GameWireCodec G) (w qF : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool) : Prop where
  hw0 : 0 < w
  hB28 : 28 ≤ p.B
  hw : 23 * w + 30 ≤ 128 * p.B
  holes :
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (Ans : AnsPred J)
      (Q_in : G.Domain → Prop)
      (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
      (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
      (Reach : ℕ → R.σ.denote → Prop),
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
        p.B w RAMMacros.none enc Ans Q_in p.E (reSampEC f p.EC) R_re p.rc
        ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (reSampI J f)))
        InvN Reach () qF ∧
      compQFit (I := reSampI J f) Ans Q R_re.init (.cons () .nil) ∧
      (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
        compQFit (I := reSampI J f) Ans Q R_re.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ n s b, n ≤ qF → Reach n s →
        compQFit (I := reSampI J f) Ans Q R_re.finish (.cons s (.cons b .nil))) ∧
      (∀ g' x', Q g' x' → Ans g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
      (∀ g₁ x', Q (.inl g₁) x' →
        ∀ u ∈ support (P.simAdv W (J.enc (.inl g₁) x')),
          Ans (.inl g₁) x' (J.dec (.inl g₁) x' u)) ∧
      (∀ g₂ x', Q (.inr (.inl g₂)) x' →
        ∀ u ∈ support (P.simAdv W (J.enc (.inr (.inl g₂)) x')),
          Ans (.inr (.inl g₂)) x' (J.dec (.inr (.inl g₂)) x' u)) ∧
      (∀ g₀ x', Q (.inr (.inr g₀)) x' →
        ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
          Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y)) ∧
      (∀ X, AdvOK X →
        IsQueryBoundP X (fun q => q.isRight = true) qF ∧
        AllGameQueries Q_in X)

theorem compileSessAdv_runAdv_unlift {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (hcost : R.totalCost qF ≤ c)
    (hs : SessAdvUnliftSimHoles WFit hI g w qF AdvOK p R)
    (X : OracleComp (unifSpec + G) Bool) (hX : AdvOK X)
    (hW : IsQueryBoundP (R.eval (fun _ => X) ()) (fun q => q.isRight = true) qOut) :
    AdvEqW WFit
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () () w qF qOut c
        (compileSessAdv w p R) (fun _ => X) ())
      (R.eval (fun _ => X) ()) := by
  obtain ⟨enc, Ans, Q_in, Q, InvN, Reach, hR, hQi, hQs, hQf, hdflt, hPi, hPs, hCh, hAdv⟩ :=
    hs.holes
  obtain ⟨hQ, hG⟩ := hAdv X hX
  exact runAdv_sessBaseCompileB_advEqW
    (iD := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec)
    (iP := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec)
    (A := Ans) (Q := Q) hs.hw0 hI rfl rfl hIU g () () qOut c R p.rc InvN Reach () qF
    hR hs.hB28 hs.hw hQi hQs hQf hdflt hPi hPs hCh (fun _ => X) (fun _ => hQ) (fun _ => hG) hW
    (reSamp_liftSessBase_prim_queryBound_unlift hIU _ R hcost (fun _ => X) (fun _ => hQ) ())

theorem compileFig8Adv_runAdv_unlift {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (hcost : R₀.totalCost qF ≤ c)
    (hs : SessAdvUnliftSimHoles WFit hI g w qF AdvOK p (fig8ToSessOps K decT R₀))
    (X : OracleComp (unifSpec + G) Bool) (hX : AdvOK X)
    (hW : IsQueryBoundP ((fig8ToSessOps K decT R₀).eval (fun _ => X) ())
      (fun q => q.isRight = true) qOut) :
    AdvEqW WFit
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () () w qF qOut c
        (compileFig8Adv w p R₀) (fun _ => X) ())
      (R₀.eval (fun _ => X) ()) :=
  fig8ToSessOps_eval K decT R₀ (fun _ => X) () ▸
    compileSessAdv_runAdv_unlift hI hIU g w qF qOut c AdvOK p (fig8ToSessOps K decT R₀)
      (by rw [fig8ToSessOps_totalCost]; exact hcost) hs X hX hW

end UnliftHoles

section Bundles

/-- **`hcost`-free resource-bound compiler holes for `Fig8RAMRedsOK Pt ℓ w n q qep`.** -/
structure Fig8UnliftBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
    (w n q qep : ℕ) (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  challSim : SessAdvUnliftBoundHoles (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
    (ratchetCostBudgetN q qep) P.challSim (fig8ToSessOps K decT R.challSim)
  privRedB : ∀ i < qep + 1,
    SessAdvUnliftBoundHoles (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.privRedB i) (fig8ToSessOps K decT (R.privRedB i))
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    SessAdvUnliftBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redCKAAuth tL) (fig8ToSessOps K decT (R.redCKAAuth tL))
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2),
      SessAdvUnliftBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
        (ratchetCostBudgetN q qep) (P.redPRNGAuth tL t)
        (fig8ToSessOps K decT (R.redPRNGAuth tL t))
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ j < q + 1, ∀ stage la : Bool,
      SessAdvUnliftBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
        (ratchetCostBudgetN q qep) (P.redFSAuth stage la j tL t)
        (fig8ToSessOps K decT (R.redFSAuth stage la j tL t))
  redCKAPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvUnliftBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redCKAPriv tL i) (fig8ToSessOps K decT (R.redCKAPriv tL i))
  redCKAPrivU : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvUnliftBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redCKAPrivU tL i) (fig8ToSessOps K decT (R.redCKAPrivU tL i))
  redPRNGPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvUnliftBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redPRNGPriv tL i) (fig8ToSessOps K decT (R.redPRNGPriv tL i))
  redFSPriv : ∀ i < qep + 1,
    SessAdvUnliftBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redFSPriv i) (fig8ToSessOps K decT (R.redFSPriv i))
  redFSPrivCoin : ∀ i < qep + 1,
    SessAdvUnliftBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) () () w n q
      (ratchetCostBudgetN q qep) (P.redFSPrivCoin i) (fig8ToSessOps K decT (R.redFSPrivCoin i))

/-- **`Fig8RAMRedsOK` from `fig8CostedBounds` + `Fig8UnliftBoundHoles` (zero `hcost` holes).** -/
theorem fig8RAMRedsOK_of_bounded {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
    (w n q qep : ℕ) (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam)
    (hB : fig8CostedBounds q qep R)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam)
    (hb : Fig8UnliftBoundHoles w n q qep R P) :
    Fig8RAMRedsOK Pt ℓ w n q qep (compileFig8Reds w R P) := by
  rcases hB with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, _, _, _, _, _, _⟩
  have hF8D := fig8_primAdd_domain ℓ Pt hPt
  have hF8C := fig8_primAdd_canon ℓ Pt hPt
  have hCD := cka_primAdd_domain ℓ Pt hPt
  have hCC := cka_primAdd_canon ℓ Pt hPt
  have hPD := prng_primAdd_domain ℓ Pt hPt
  have hPC := prng_primAdd_canon ℓ Pt hPt
  have hFD := fs_primAdd_domain ℓ Pt hPt
  have hFC := fs_primAdd_canon ℓ Pt hPt
  refine ⟨compileSessAdv_ok_unlift hF8D hF8C (by rw [fig8ToSessOps_totalCost]; exact h1.1)
      hb.challSim,
    fun i hi => compileSessAdv_ok_unlift hF8D hF8C
      (by rw [fig8ToSessOps_totalCost]; exact (h2 i hi).1) (hb.privRedB i hi),
    fun tL htL => compileSessAdv_ok_unlift hCD hCC
      (by rw [fig8ToSessOps_totalCost]; exact (h3 tL htL).1) (hb.redCKAAuth tL htL),
    fun tL htL t ht => compileSessAdv_ok_unlift hPD hPC
      (by rw [fig8ToSessOps_totalCost]; exact (h4 tL htL t ht).1) (hb.redPRNGAuth tL htL t ht),
    fun tL htL t ht j hj stage la => compileSessAdv_ok_unlift hFD hFC
      (by rw [fig8ToSessOps_totalCost]; exact (h5 tL htL t ht j hj stage la).1)
      (hb.redFSAuth tL htL t ht j hj stage la),
    fun i hi tL htL => compileSessAdv_ok_unlift hCD hCC
      (by rw [fig8ToSessOps_totalCost]; exact (h6 i hi tL htL).1) (hb.redCKAPriv i hi tL htL),
    fun i hi tL htL => compileSessAdv_ok_unlift hCD hCC
      (by rw [fig8ToSessOps_totalCost]; exact (h7 i hi tL htL).1) (hb.redCKAPrivU i hi tL htL),
    fun i hi tL htL => compileSessAdv_ok_unlift hPD hPC
      (by rw [fig8ToSessOps_totalCost]; exact (h8 i hi tL htL).1) (hb.redPRNGPriv i hi tL htL),
    fun i hi => compileSessAdv_ok_unlift hFD hFC
      (by rw [fig8ToSessOps_totalCost]; exact (h9 i hi).1) (hb.redFSPriv i hi),
    fun i hi => compileSessAdv_ok_unlift hFD hFC
      (by rw [fig8ToSessOps_totalCost]; exact (h10 i hi).1) (hb.redFSPrivCoin i hi)⟩

/-- **`Fig8RAMRedsOK` on `v1SessionRedsHaltedClamped` with ZERO `hcost` obligations.** -/
theorem fig8RAMRedsOK_clamped {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w n qep q : ℕ) (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam)
    (hb : Fig8UnliftBoundHoles w n q (qep + 1)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 P) :
    Fig8RAMRedsOK Pt ℓ w n q (qep + 1)
      (compileFig8Reds w
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8
        P) :=
  fig8RAMRedsOK_of_bounded hPt w n q (qep + 1) _
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).2.1
    P hb

/-- **`hcost`-free and `qOut`-free simulation holes for `compileFig8Reds`** (`WFit := True` on
`CkaG`/`PrngG`, and `WF.f8` / `WF.fs` on `Fig8G`/`FsG` so `.nat` leaves fit in `w` bits at
`w = 64`). -/
structure Fig8UnliftSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
    (WF : WFits Pt ℓ) (w q qep : ℕ) (AdvF8 : Fig8Adv Pt ℓ → Prop)
    (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  challSim : SessAdvUnliftSimHoles WF.f8 (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
    P.challSim (fig8ToSessOps K decT R.challSim)
  privRedB : ∀ i < qep + 1,
    SessAdvUnliftSimHoles WF.f8 (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8 (P.privRedB i)
      (fig8ToSessOps K decT (R.privRedB i))
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
      (P.redCKAAuth tL) (fig8ToSessOps K decT (R.redCKAAuth tL))
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2),
      SessAdvUnliftSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
        (P.redPRNGAuth tL t) (fig8ToSessOps K decT (R.redPRNGAuth tL t))
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ j < q + 1, ∀ stage la : Bool,
      SessAdvUnliftSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
        (P.redFSAuth stage la j tL t) (fig8ToSessOps K decT (R.redFSAuth stage la j tL t))
  redCKAPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
      (P.redCKAPriv tL i) (fig8ToSessOps K decT (R.redCKAPriv tL i))
  redCKAPrivU : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
      (P.redCKAPrivU tL i) (fig8ToSessOps K decT (R.redCKAPrivU tL i))
  redPRNGPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    SessAdvUnliftSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
      (P.redPRNGPriv tL i) (fig8ToSessOps K decT (R.redPRNGPriv tL i))
  redFSPriv : ∀ i < qep + 1,
    SessAdvUnliftSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
      (P.redFSPriv i) (fig8ToSessOps K decT (R.redFSPriv i))
  redFSPrivCoin : ∀ i < qep + 1,
    SessAdvUnliftSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ)) w q AdvF8
      (P.redFSPrivCoin i) (fig8ToSessOps K decT (R.redFSPrivCoin i))

/-- **`Fig8CompileAgree` from `fig8CostedBounds` + `Fig8UnliftSimHoles` (zero `hcost`, zero `qOut`).** -/
theorem fig8CompileAgree_of_bounded {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
    (WF : WFits Pt ℓ) (w n q qep : ℕ) (AdvF8 : Fig8Adv Pt ℓ → Prop)
    (hAdv : ∀ X, AdvF8 X → (qbClasses Pt ℓ n q).f8 X)
    (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam)
    (hB : fig8CostedBounds q qep R)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam)
    (hs : Fig8UnliftSimHoles WF w q qep AdvF8 R P) :
    Fig8CompileAgree WF AdvF8 qep q
      ((compileFig8Reds w R P).toMaps ⟨C, K, Dh, encPt, encT, decT, lam⟩ w q qep) R := by
  have hQOut := fig8QOutBounds_of_bounded K decT n q qep hB
  rcases hB with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, _, _, _, _, _, _⟩
  exact
    { challSim := fun X hX =>
        compileFig8Adv_runAdv_unlift (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt) _ w q q _ AdvF8
          P.challSim R.challSim h1.1 hs.challSim X hX (hQOut.challSim X (hAdv X hX))
      privRedB := fun i hi X hX =>
        compileFig8Adv_runAdv_unlift (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt) _ w q q _ AdvF8
          (P.privRedB i) (R.privRedB i) (h2 i hi).1 (hs.privRedB i hi) X hX
          (hQOut.privRedB i hi X (hAdv X hX))
      redCKAAuth := fun tL htL X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _ AdvF8
            (P.redCKAAuth tL) (R.redCKAAuth tL) (h3 tL htL).1 (hs.redCKAAuth tL htL) X hX
            (hQOut.redCKAAuth tL htL X (hAdv X hX))
      redPRNGAuth := fun tL htL t ht X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ w q _ _ AdvF8
            (P.redPRNGAuth tL t) (R.redPRNGAuth tL t) (h4 tL htL t ht).1
            (hs.redPRNGAuth tL htL t ht) X hX (hQOut.redPRNGAuth tL htL t ht X (hAdv X hX))
      redFSAuth := fun tL htL t ht j hj stage la X hX =>
        compileFig8Adv_runAdv_unlift (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          AdvF8 (P.redFSAuth stage la j tL t) (R.redFSAuth stage la j tL t)
          (h5 tL htL t ht j hj stage la).1 (hs.redFSAuth tL htL t ht j hj stage la) X hX
          (hQOut.redFSAuth tL htL t ht j hj stage la X (hAdv X hX))
      redCKAPriv := fun i hi tL htL X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _ AdvF8
            (P.redCKAPriv tL i) (R.redCKAPriv tL i) (h6 i hi tL htL).1
            (hs.redCKAPriv i hi tL htL) X hX (hQOut.redCKAPriv i hi tL htL X (hAdv X hX))
      redCKAPrivU := fun i hi tL htL X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _ AdvF8
            (P.redCKAPrivU tL i) (R.redCKAPrivU tL i) (h7 i hi tL htL).1
            (hs.redCKAPrivU i hi tL htL) X hX (hQOut.redCKAPrivU i hi tL htL X (hAdv X hX))
      redPRNGPriv := fun i hi tL htL X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ w q _ _ AdvF8
            (P.redPRNGPriv tL i) (R.redPRNGPriv tL i) (h8 i hi tL htL).1
            (hs.redPRNGPriv i hi tL htL) X hX (hQOut.redPRNGPriv i hi tL htL X (hAdv X hX))
      redFSPriv := fun i hi X hX =>
        compileFig8Adv_runAdv_unlift (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          AdvF8 (P.redFSPriv i) (R.redFSPriv i) (h9 i hi).1 (hs.redFSPriv i hi) X hX
          (hQOut.redFSPriv i hi X (hAdv X hX))
      redFSPrivCoin := fun i hi X hX =>
        compileFig8Adv_runAdv_unlift (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          AdvF8 (P.redFSPrivCoin i) (R.redFSPrivCoin i) (h10 i hi).1 (hs.redFSPrivCoin i hi) X hX
          (hQOut.redFSPrivCoin i hi X (hAdv X hX)) }

/-- **`Fig8CompileAgree` on `v1SessionRedsHaltedClamped` with ZERO `hcost` and ZERO `qOut` holes.** -/
theorem fig8CompileAgree_clamped {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (WF : WFits Pt ℓ) (w n qep q : ℕ) (AdvF8 : Fig8Adv Pt ℓ → Prop)
    (hAdv : ∀ X, AdvF8 X → (qbClasses Pt ℓ n q).f8 X)
    (P : Fig8RedParams ℓ Pt C K Dh encPt encT decT lam)
    (hs : Fig8UnliftSimHoles WF w q (qep + 1) AdvF8
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 P) :
    Fig8CompileAgree WF AdvF8 (qep + 1) q
      ((compileFig8Reds w
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8
          P).toMaps ⟨C, K, Dh, encPt, encT, decT, lam⟩ w q (qep + 1))
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 :=
  fig8CompileAgree_of_bounded WF w n q (qep + 1) AdvF8 hAdv _
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).2.1
    P hs

/-- **`hcost`-free resource-bound compiler holes for the 9 outer-simulator / `DeliverForge` fields.** -/
structure OuterDFUnliftBoundHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w n qep q : ℕ) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  simFig8 : SessAdvUnliftBoundHoles (fig8SmWireBij ℓ Pt) (gameOf (SessG ℓ)) () () w n q
    (ratchetCostBudgetN q (qep + 1)) P.simFig8 R.simFig8
  simDeliverForge : SessAdvUnliftBoundHoles (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ)) () () w n q
    (ratchetCostBudgetN q (qep + 1)) P.simDeliverForge R.simDeliverForge
  challSimDF : SessAdvUnliftBoundHoles (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
    (ratchetCostBudgetN q (qep + 1)) P.challSimDF (fig8ToSessOps K decT R.challSimDF)
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    SessAdvUnliftBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_cka (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_cka (some (t - 2)) t))
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    SessAdvUnliftBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_prng (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_prng (some (t - 2)) t))
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    SessAdvUnliftBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_fs stage la j (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_fs stage la j (some (t - 2)) t))
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    SessAdvUnliftBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_cka (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_cka (some (t - 3)) t))
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    SessAdvUnliftBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_prng (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_prng (some (t - 3)) t))
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    SessAdvUnliftBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_fs stage la j (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_fs stage la j (some (t - 3)) t))
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    SessAdvUnliftBoundHoles (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
      (ratchetCostBudgetN q (qep + 1)) (P.B_cka_u tL par)
      (fig8ToSessOps K decT (R.B_cka_u tL par))
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      SessAdvUnliftBoundHoles (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
        (ratchetCostBudgetN q (qep + 1)) (P.B_prng_u tL par t)
        (fig8ToSessOps K decT (R.B_prng_u tL par t))
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
      SessAdvUnliftBoundHoles (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) () () w n q
        (ratchetCostBudgetN q (qep + 1)) (P.B_fs_u stage la j tL par t)
        (fig8ToSessOps K decT (R.B_fs_u stage la j tL par t))

/-- **Exact `SessionRAMRedsOK` `AdvRedOK` conjuncts for `compileOuterDF` from
`sessionCostedReductionsBounded` + `OuterDFUnliftBoundHoles` (zero `hcost` holes).** -/
theorem outerDF_advRedOK_of_bounded {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w n qep q : ℕ) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hb : OuterDFUnliftBoundHoles w n qep q R P) :
    let c := ratchetCostBudgetN q (qep + 1)
    let gS := gameOf (SessG ℓ)
    let gD := gameOf (Fig8DFG Pt ℓ)
    let D := compileOuterDF w R P
    AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8G Pt ℓ) gS () () w n q c D.simFig8 ∧
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8DFG Pt ℓ) gS () () w n q c D.simDeliverForge ∧
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8DFG Pt ℓ) gD () () w n q c D.challSimDF ∧
      (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (D.B_cka (some (t - 2)) t) ∧
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (D.B_prng (some (t - 2)) t) ∧
        (∀ j < q, ∀ stage la : Bool,
          AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
            (D.B_fs stage la j (some (t - 2)) t))) ∧
      (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (D.B_cka (some (t - 3)) t) ∧
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (D.B_prng (some (t - 3)) t) ∧
        (∀ j < q, ∀ stage la : Bool,
          AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
            (D.B_fs stage la j (some (t - 3)) t))) ∧
      (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (D.B_cka_u tL par) ∧
        (∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (D.B_prng_u tL par t) ∧
          (∀ j < q, ∀ stage la : Bool,
            AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
              (D.B_fs_u stage la j tL par t)))) := by
  rcases hB with ⟨_, _, _, hSimF8, hSimDF, _, _, hChallDF, hC2, hC3, hCU, _, _, _⟩
  have hF8D := fig8_primAdd_domain ℓ Pt hPt
  have hF8C := fig8_primAdd_canon ℓ Pt hPt
  have hDFD := fig8DF_primAdd_domain ℓ Pt hPt
  have hDFC := fig8DF_primAdd_canon ℓ Pt hPt
  have hCD := cka_primAdd_domain ℓ Pt hPt
  have hCC := cka_primAdd_canon ℓ Pt hPt
  have hPD := prng_primAdd_domain ℓ Pt hPt
  have hPC := prng_primAdd_canon ℓ Pt hPt
  have hFD := fs_primAdd_domain ℓ Pt hPt
  have hFC := fs_primAdd_canon ℓ Pt hPt
  refine ⟨compileSessAdv_ok_unlift hF8D hF8C hSimF8.1 hb.simFig8,
    compileSessAdv_ok_unlift hDFD hDFC hSimDF.1 hb.simDeliverForge,
    compileSessAdv_ok_unlift hDFD hDFC
      (by rw [fig8ToSessOps_totalCost]; exact hChallDF.1) hb.challSimDF,
    fun t ht => ⟨compileSessAdv_ok_unlift hCD hCC
        (by rw [fig8ToSessOps_totalCost]; exact (hC2 t ht).1.1) (hb.B_cka2 t ht),
      compileSessAdv_ok_unlift hPD hPC
        (by rw [fig8ToSessOps_totalCost]; exact (hC2 t ht).2.1.1) (hb.B_prng2 t ht),
      fun j hj stage la => compileSessAdv_ok_unlift hFD hFC
        (by rw [fig8ToSessOps_totalCost]; exact ((hC2 t ht).2.2 j hj stage la).1)
        (hb.B_fs2 t ht j hj stage la)⟩,
    fun t ht => ⟨compileSessAdv_ok_unlift hCD hCC
        (by rw [fig8ToSessOps_totalCost]; exact (hC3 t ht).1.1) (hb.B_cka3 t ht),
      compileSessAdv_ok_unlift hPD hPC
        (by rw [fig8ToSessOps_totalCost]; exact (hC3 t ht).2.1.1) (hb.B_prng3 t ht),
      fun j hj stage la => compileSessAdv_ok_unlift hFD hFC
        (by rw [fig8ToSessOps_totalCost]; exact ((hC3 t ht).2.2 j hj stage la).1)
        (hb.B_fs3 t ht j hj stage la)⟩,
    fun tL htL par => ⟨compileSessAdv_ok_unlift hCD hCC
        (by rw [fig8ToSessOps_totalCost]; exact (hCU tL htL par).1.1) (hb.B_cka_u tL htL par),
      fun t ht => ⟨compileSessAdv_ok_unlift hPD hPC
          (by rw [fig8ToSessOps_totalCost]; exact ((hCU tL htL par).2 t ht).1.1)
          (hb.B_prng_u tL htL par t ht),
        fun j hj stage la => compileSessAdv_ok_unlift hFD hFC
          (by rw [fig8ToSessOps_totalCost]; exact (((hCU tL htL par).2 t ht).2 j hj stage la).1)
          (hb.B_fs_u tL htL par t ht j hj stage la)⟩⟩⟩

/-- **`outerDF_advRedOK` on `v1SessionRedsHaltedClamped` with ZERO `hcost` obligations.** -/
theorem outerDF_advRedOK_clamped {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w n qep q : ℕ) (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hb : OuterDFUnliftBoundHoles w n qep q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) P) :
    let c := ratchetCostBudgetN q (qep + 1)
    let gS := gameOf (SessG ℓ)
    let gD := gameOf (Fig8DFG Pt ℓ)
    let D := compileOuterDF w
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) P
    AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8G Pt ℓ) gS () () w n q c D.simFig8 ∧
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8DFG Pt ℓ) gS () () w n q c D.simDeliverForge ∧
      AdvRedOK (Pt := Pt) (ℓ := ℓ) (Fig8DFG Pt ℓ) gD () () w n q c D.challSimDF ∧
      (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (D.B_cka (some (t - 2)) t) ∧
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (D.B_prng (some (t - 2)) t) ∧
        (∀ j < q, ∀ stage la : Bool,
          AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
            (D.B_fs stage la j (some (t - 2)) t))) ∧
      (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (D.B_cka (some (t - 3)) t) ∧
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (D.B_prng (some (t - 3)) t) ∧
        (∀ j < q, ∀ stage la : Bool,
          AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
            (D.B_fs stage la j (some (t - 3)) t))) ∧
      (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
        AdvRedOK (Pt := Pt) (ℓ := ℓ) (CkaG Pt) gD () () w n q c (D.B_cka_u tL par) ∧
        (∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          AdvRedOK (Pt := Pt) (ℓ := ℓ) (PrngG Pt) gD () () w n q c (D.B_prng_u tL par t) ∧
          (∀ j < q, ∀ stage la : Bool,
            AdvRedOK (Pt := Pt) (ℓ := ℓ) (FsG Pt ℓ) gD () () w n q c
              (D.B_fs_u stage la j tL par t)))) :=
  outerDF_advRedOK_of_bounded hPt w n qep q _
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) P hb

/-- **`hcost`-free and `qOut`-free simulation holes for `compileOuterDF`** (`WFit := True` on
`CkaG`/`PrngG`, and `WF.f8` / `WF.df` / `WF.fs` on `Fig8G`/`Fig8DFG`/`FsG` so `.nat` leaves and
`SpqrChainV` reachable query lengths fit in `w` bits at `w = 64`). -/
structure OuterDFUnliftSimHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (WF : WFits Pt ℓ) (w qep q : ℕ) (AdvSess : SessAdv ℓ → Prop) (AdvDF : Fig8AdvDF Pt ℓ → Prop)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam) : Prop where
  simFig8 : SessAdvUnliftSimHoles WF.f8 (fig8SmWireBij ℓ Pt) (gameOf (SessG ℓ)) w q AdvSess
    P.simFig8 R.simFig8
  simDeliverForge : SessAdvUnliftSimHoles WF.df (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ)) w q
    AdvSess P.simDeliverForge R.simDeliverForge
  challSimDF : SessAdvUnliftSimHoles WF.df (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
    P.challSimDF (fig8ToSessOps K decT R.challSimDF)
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
      (P.B_cka (some (t - 2)) t) (fig8ToSessOps K decT (R.B_cka (some (t - 2)) t))
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
    SessAdvUnliftSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
      (P.B_prng (some (t - 2)) t) (fig8ToSessOps K decT (R.B_prng (some (t - 2)) t))
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    SessAdvUnliftSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
      (P.B_fs stage la j (some (t - 2)) t)
      (fig8ToSessOps K decT (R.B_fs stage la j (some (t - 2)) t))
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
      (P.B_cka (some (t - 3)) t) (fig8ToSessOps K decT (R.B_cka (some (t - 3)) t))
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
    SessAdvUnliftSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
      (P.B_prng (some (t - 3)) t) (fig8ToSessOps K decT (R.B_prng (some (t - 3)) t))
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    SessAdvUnliftSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
      (P.B_fs stage la j (some (t - 3)) t)
      (fig8ToSessOps K decT (R.B_fs stage la j (some (t - 3)) t))
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
      (P.B_cka_u tL par) (fig8ToSessOps K decT (R.B_cka_u tL par))
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      SessAdvUnliftSimHoles (fun _ _ => True) (prngWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
        (P.B_prng_u tL par t) (fig8ToSessOps K decT (R.B_prng_u tL par t))
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
      SessAdvUnliftSimHoles WF.fs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q AdvDF
        (P.B_fs_u stage la j tL par t) (fig8ToSessOps K decT (R.B_fs_u stage la j tL par t))

/-- **`OuterDFCompileAgree` from `sessionCostedReductionsBounded` + `OuterDFUnliftSimHoles`
(zero `hcost`, zero `qOut`).** -/
theorem outerDFCompileAgree_of_bounded {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (WF : WFits Pt ℓ) (w n qep q : ℕ) (AdvSess : SessAdv ℓ → Prop) (AdvDF : Fig8AdvDF Pt ℓ → Prop)
    (hSess : ∀ X, AdvSess X → (qbClasses Pt ℓ n q).sess X)
    (hDF : ∀ X, AdvDF X → (qbClasses Pt ℓ n q).df X)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hs : OuterDFUnliftSimHoles WF w qep q AdvSess AdvDF R P) :
    OuterDFCompileAgree WF w qep q AdvSess AdvDF (compileOuterDF w R P) R := by
  have hQOut := outerDFQOutBounds_of_bounded n qep q hB
  rcases hB with ⟨_, _, _, hSimF8, hSimDF, _, _, hChallDF, hC2, hC3, hCU, _, _, _⟩
  exact
    { simFig8 := fun X hX =>
        compileSessAdv_runAdv_unlift (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt) _ w q q _ AdvSess
          P.simFig8 R.simFig8 hSimF8.1 hs.simFig8 X hX (hQOut.simFig8 X (hSess X hX))
      simDeliverForge := fun X hX =>
        compileSessAdv_runAdv_unlift (fig8SmDFWireBij ℓ Pt) (fig8SmDF_fwdU ℓ Pt) _ w q q _ AdvSess
          P.simDeliverForge R.simDeliverForge hSimDF.1 hs.simDeliverForge X hX
          (hQOut.simDeliverForge X (hSess X hX))
      challSimDF := fun X hX =>
        compileFig8Adv_runAdv_unlift (fig8SmDFWireBij ℓ Pt) (fig8SmDF_fwdU ℓ Pt) _ w q q _ AdvDF
          P.challSimDF R.challSimDF hChallDF.1 hs.challSimDF X hX (hQOut.challSimDF X (hDF X hX))
      B_cka2 := fun t ht X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _ AdvDF
            (P.B_cka (some (t - 2)) t) (R.B_cka (some (t - 2)) t) (hC2 t ht).1.1 (hs.B_cka2 t ht) X
            hX (hQOut.B_cka2 t ht X (hDF X hX))
      B_prng2 := fun t ht X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ w q _ _ AdvDF
            (P.B_prng (some (t - 2)) t) (R.B_prng (some (t - 2)) t) (hC2 t ht).2.1.1
            (hs.B_prng2 t ht) X hX (hQOut.B_prng2 t ht X (hDF X hX))
      B_fs2 := fun t ht j hj stage la X hX =>
        compileFig8Adv_runAdv_unlift (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          AdvDF (P.B_fs stage la j (some (t - 2)) t) (R.B_fs stage la j (some (t - 2)) t)
          ((hC2 t ht).2.2 j hj stage la).1 (hs.B_fs2 t ht j hj stage la) X hX
          (hQOut.B_fs2 t ht j hj stage la X (hDF X hX))
      B_cka3 := fun t ht X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _ AdvDF
            (P.B_cka (some (t - 3)) t) (R.B_cka (some (t - 3)) t) (hC3 t ht).1.1 (hs.B_cka3 t ht) X
            hX (hQOut.B_cka3 t ht X (hDF X hX))
      B_prng3 := fun t ht X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ w q _ _ AdvDF
            (P.B_prng (some (t - 3)) t) (R.B_prng (some (t - 3)) t) (hC3 t ht).2.1.1
            (hs.B_prng3 t ht) X hX (hQOut.B_prng3 t ht X (hDF X hX))
      B_fs3 := fun t ht j hj stage la X hX =>
        compileFig8Adv_runAdv_unlift (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          AdvDF (P.B_fs stage la j (some (t - 3)) t) (R.B_fs stage la j (some (t - 3)) t)
          ((hC3 t ht).2.2 j hj stage la).1 (hs.B_fs3 t ht j hj stage la) X hX
          (hQOut.B_fs3 t ht j hj stage la X (hDF X hX))
      B_cka_u := fun tL htL par X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ w q _ _ AdvDF
            (P.B_cka_u tL par) (R.B_cka_u tL par) (hCU tL htL par).1.1 (hs.B_cka_u tL htL par) X
            hX (hQOut.B_cka_u tL htL par X (hDF X hX))
      B_prng_u := fun tL htL par t ht X hX =>
        advEqW_true_iff.mp <|
          compileFig8Adv_runAdv_unlift (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ w q _ _ AdvDF
            (P.B_prng_u tL par t) (R.B_prng_u tL par t) ((hCU tL htL par).2 t ht).1.1
            (hs.B_prng_u tL htL par t ht) X hX (hQOut.B_prng_u tL htL par t ht X (hDF X hX))
      B_fs_u := fun tL htL par t ht j hj stage la X hX =>
        compileFig8Adv_runAdv_unlift (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) _ w q _ _
          AdvDF (P.B_fs_u stage la j tL par t) (R.B_fs_u stage la j tL par t)
          (((hCU tL htL par).2 t ht).2 j hj stage la).1 (hs.B_fs_u tL htL par t ht j hj stage la) X
          hX (hQOut.B_fs_u tL htL par t ht j hj stage la X (hDF X hX)) }

/-- **`OuterDFCompileAgree` on `v1SessionRedsHaltedClamped` with ZERO `hcost` and ZERO `qOut` holes.** -/
theorem outerDFCompileAgree_clamped {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (WF : WFits Pt ℓ) (w n qep q : ℕ) (AdvSess : SessAdv ℓ → Prop) (AdvDF : Fig8AdvDF Pt ℓ → Prop)
    (hSess : ∀ X, AdvSess X → (qbClasses Pt ℓ n q).sess X)
    (hDF : ∀ X, AdvDF X → (qbClasses Pt ℓ n q).df X)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hs : OuterDFUnliftSimHoles WF w qep q AdvSess AdvDF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) P) :
    OuterDFCompileAgree WF w qep q AdvSess AdvDF
      (compileOuterDF w
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) P)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) :=
  outerDFCompileAgree_of_bounded WF w n qep q AdvSess AdvDF hSess hDF _
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) P hs

end Bundles

end Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
