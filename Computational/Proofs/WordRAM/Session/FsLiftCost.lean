/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import statements use FsCompileCode/FsCompileOK/fsTblAdv/fsTblCoin
public import Computational.Proofs.ReductionDsl.OpQueryCost  -- proof-setup: allow-public-import statements use ovE/ovC/postC
public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import statements use PureMacroBundle/fsCostedRedsInst
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicBoundsSaltWire
import Computational.Proofs.ReductionDsl.FsAtomicMacrosCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifted `totalCost` discharges (`hcost`) for FS reductions (`FsLiftCost`)

Untrusted, proofs only. Discharges the `hcost` obligations of `FsAdv1OK`, `FsAdv2OK`, and
`FsCoin2OK` (`FsAssembly.lean`) for **every** field of `fsCostedRedsInst`:

1. **Generic `OpQueryCost` + `PureMacroBundle` combinators** (`Section 1`, reusable across FS and
   Fig. 8):
   * Renaming invariance (`qFree_renameM`, `ovE_renameM`, `ovG_renameM`, `ovC_renameM`,
     `liftE_renameM_cost`, `liftC_renameM_cost`).
   * `loopFreeE` and `ovE_le_nine_mul_size`: any loop-free expression over a `postC = 0` table has
     `ovE tbl e ≤ 9 * e.size`.
   * `exprOvBound` / `compOvBound` (`ovE_compilePureExpr_le`, `ovC_compilePureComp_le`): exact `1×`
     node-for-node syntactic lift-overhead bounds on `compilePureExpr` and `compilePureComp`
     (unconditional on all `Expr` / `Comp`, including `.foldrB` and `.consumeFirstM`).
   * `liftE_compilePureExpr_cost_le5` / `liftC_compilePureComp_cost_le5` /
     `liftRed_compilePureRed_totalCost_le5` / `liftRed2_compilePureTwoStageRed_totalCost_le5`:
     `5×` branch-`max`-preserving lifted cost bounds for reductions without `.consumeFirstM` whose
     `.foldrB` operands contain no macro ops.
2. **Concrete `fsCostedRedsInst` `hcost` discharges** (`Section 2`):
   * `pubRed_hcost`, `prgRedZero_hcost`, `multiRed_hcost`, `slotSaltRed_hcost`, `lSaltRed_hcost`,
     `slotWireRed_hcost`, `lWireRed_hcost`, `prgRedAuth_hcost`, `multiRedAuth_hcost` — proved
     unconditionally against `ratchetFsAdapterBudgetN qR qep` and `fsRatchetCostBudgetN qR qep`.
3. **Reduced `FsInstOK` resource-bound bundle** (`Section 3`):
   * `FsInstAdv1OK`, `FsInstAdv2OK`, `FsInstCoin2OK`, `FsInstOK` — `FsCompileOK` specialized to
     `fsCostedRedsInst` with all nine `hcost` fields eliminated, plus `FsInstOK.toFsCompileOK`,
     `fsRAMRedsOK_inst`, and `fsRAMRedsOK_inst_session`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsLiftCost

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros GameWireCodec
  RAMHandleChainHaltsWithin RAMStage1ChainHaltsWithin)
open _root_.MainSecurity.RAMBound (ramBudget ramTime ramBudget2)
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface Samplers GameCodec CostedReduction
  TwoStageCostedReduction UniformSamplerTag bits one_le_bits liftRen unifSamplers atomicSig
  AtomicBaseUnif atomicBaseSamplers atomicFsOps B U64 BV128 BV256 PlainT fig8PubAdT slotAdT
  wireSaltCtT wireSignalHdrT coinOnlyBaseIface saltPrfTargetIface wireOtccaTargetIface
  slotOtccaTargetIface fsaeadPubTargetIface fsaeadPubCodec fsaeadRatchetCodec slotOtccaCodec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl OpQ withOpQ qFree guardQ
  liftE liftC liftRed liftRed_init liftRed_handle liftRed_finish liftRed2 withOpQ_uCost
  withOpQ_qCost_inl withOpQ_qCost_inr_inl withOpQ_qCost_inr_inr withOpQ_sCost postC ovE ovG ovC
  ovE_of_qFree liftE_cost_le_add liftC_cost_le_add liftRed_totalCost_le_add
  liftRed2_totalCost_le_add)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum ptEncTbl symTbl fsTbl
  noStbl)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureExpr
  compilePureComp exprCostBound compCostBound compilePureExpr_cost_le castHandle castHandlePre
  castResume compilePureRed compilePureTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec opPure opPtEncPk
  eqFig8PubAdExpr eqSlotAdExpr eqWireSaltCtExpr eqPlainExpr eqSaltExpr saltOfSlotAdExpr lIdsExpr
  lHeaderExpr eqWireSignalHdrExpr fitPlainExpr exprWkTop1 signalEncodeSerOnlyExpr sampleU64Comp
  sampleMsgKeyComp sampleIdealComp)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (pubBaseTy hybBaseTy swBaseTy pubMacroBundle
  hybOpMacro prgZeroMacroBundle multiMacroBundle swOpMacro slotSwMacroBundle lSaltMacroBundle
  lWireMacroBundle fsPubRedAtomic fsPrgRedZeroAtomic fsMultiRedAtomic fsPrgRedAuthAtomic
  fsMultiRedAuthAtomic fsSlotSaltRedAtomic fsLSaltRedAtomic fsSlotWireRedAtomic fsLWireRedAtomic
  fsCostedRedsBoundedWitness fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (pubOpC hybOpCU prgSC multiSC multiQC
  swOpCU slotSwSC slotSwQC lSaltSC lSaltQC lWireSC lWireQC pubOpMacro_cost_le
  pubOpMacro_size_le hybOpMacro_cost_le hybOpMacro_size_le prgSampMacro_cost_le
  multiSampMacro_cost_le multiQueryMacro_cost_le swOpMacro_cost_le swOpMacro_size_le
  slotSwSampMacro_cost_le slotSwQueryMacro_cost_le lSaltSampMacro_cost_le lSaltQueryMacro_cost_le
  lWireSampMacro_cost_le lWireQueryMacro_cost_le chainGenExpr_size
  lHeaderExpr_size signalEncodeSerOnlyExpr_size saltOfSlotAdExpr_size
  exprWkTop1_size hybHandlePreC_cost_le hybResumeC_cost_le compCostBound_le_UB exprCostBoundUB
  compCostBoundUB fsCostedRedsBoundedWitness_bounds)
open Computational.Proofs.WordRAM.Compile.CompileSim (phaseOverhead)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij slotOtccaWireBij
  fsaeadPubWireBij wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv fsPadIface fsPadSurj fsTblCoin
 fsCoinPadIface fsCoinBij FsAdv1Code FsAdv2Code FsCoin2Code FsCompileCode 
 FsAdv1OK FsAdv2OK FsCoin2OK FsCompileOK)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain nBlocks)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lPubOf lChainPRG lAeadR
  lIdeal)
open _root_.CryptoGames.SM.Construction (Header)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey maxForwardJumps)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (LCt fsSlotCount ratchetCostBudget)
open _root_.CryptoVerification.E2E (ratchetCostBudgetN ratchetFsAdapterBudgetN fsRatchetCostBudgetN)
open _root_.CryptoVerification.E2E.RAM (FsG FsPubG SlotG SaltPrfG WireG FsRAMRedsOK gameOf fsQ
  advWire advWire2 coinWire2)
open SessionPrim (sessPrimSpec)

/-! ## 1. Generic `OpQueryCost` and `PureMacroBundle` combinators -/

section Generic

section RenameAndLoopFree

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}

@[simp] theorem qFree_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    qFree tbl (e.renameM ξ) = qFree tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

@[simp] theorem ovE_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    ovE tbl (e.renameM ξ) = ovE tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, ovE, qFree, qFree_renameM, *] <;> rfl

@[simp] theorem ovG_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) (k : ℕ) :
    ovG tbl (e.renameM ξ) k = ovG tbl e k := by
  simp only [ovG, qFree_renameM, ovE_renameM]

@[simp] theorem ovC_renameM {I : Iface S T} (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    ovC tbl (c.renameM ξ) = ovC tbl c := by
  induction c generalizing Δ <;>
    simp only [Comp.renameM, ovC, ovG_renameM, ovE_renameM, qFree_renameM, *]

private theorem guardQ_cost_congr {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (e₁ : Expr O Γ₁ t) (e₂ : Expr O Γ₂ t)
    (c₁ : Comp O I' Γ₁ t) (c₂ : Comp O I' Γ₂ t)
    (hq : qFree tbl e₁ = qFree tbl e₂) (he : e₁.cost = e₂.cost) (hc : c₁.cost = c₂.cost) :
    (guardQ tbl e₁ c₁).cost = (guardQ tbl e₂ c₂).cost := by
  unfold guardQ
  rw [hq]
  cases qFree tbl e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.cost, he, hc]

@[simp] theorem liftE_renameM_cost (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (e : Expr O Γ t) :
    (liftE I E tbl stbl (e.renameM ξ)).cost = (liftE I E tbl stbl e).cost := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [Expr.renameM, liftE, Comp.cost, Expr.cost]
  | op o a iha =>
    simp only [Expr.renameM, liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, Comp.cost, iha]
      erw [OpQ.postE_cost, OpQ.postE_cost]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceDIte]
      exact guardQ_cost_congr tbl (.op o (a.renameM ξ)) (.op o a) _ _
        (by simp only [qFree, qFree_renameM])
        (by simp only [Expr.cost, Expr.renameM_cost])
        (by simp only [Comp.cost, Expr.cost, iha])
  | _ =>
    simp only [Expr.renameM, liftE]
    refine guardQ_cost_congr tbl _ _ _ _
      (by simp only [qFree, qFree_renameM])
      (by simp only [Expr.cost, Expr.renameM_cost]) ?_
    simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_cost, *]

private theorem ite_cost_congr {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    {b₁ b₂ : Bool} {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (t₁ f₁ : Comp O I' Γ₁ t) (t₂ f₂ : Comp O I' Γ₂ t)
    (hb : b₁ = b₂) (ht : t₁.cost = t₂.cost) (hf : f₁.cost = f₂.cost) :
    (if b₁ then t₁ else f₁).cost = (if b₂ then t₂ else f₂).cost := by
  rw [hb]; cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, ht, hf]

@[simp] theorem liftC_renameM_cost (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O I Γ t) :
    (liftC I E tbl stbl (c.renameM ξ)).cost = (liftC I E tbl stbl c).cost := by
  induction c generalizing Δ with
  | ret e => simp only [Comp.renameM, liftC, liftE_renameM_cost]
  | bind _ _ ihc ihk => simp only [Comp.renameM, liftC, Comp.cost, ihc, ihk]
  | sample s e =>
    simp only [Comp.renameM, liftC]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]
      refine ite_cost_congr _ _ _ _ (qFree_renameM tbl ξ e) ?_ ?_
      · dsimp only [Comp.cost]; erw [Expr.renameM_cost]
      · simp only [Comp.cost, Expr.cost, liftE_renameM_cost]
    · simp only [hs, Bool.false_eq_true, ↓reduceDIte]
      refine ite_cost_congr _ _ _ _ (qFree_renameM tbl ξ e) ?_ ?_
      · dsimp only [Comp.cost]; erw [Expr.renameM_cost]
      · simp only [Comp.cost, Expr.cost, liftE_renameM_cost]
  | query g e =>
    simp only [Comp.renameM, liftC]
    refine ite_cost_congr _ _ _ _ (qFree_renameM tbl ξ e) ?_ ?_
    · dsimp only [Comp.cost]; erw [Expr.renameM_cost]
    · simp only [Comp.cost, Expr.cost, liftE_renameM_cost]
  | _ =>
    simp only [Comp.renameM, liftC]
    refine ite_cost_congr _ _ _ _ (by simp only [qFree_renameM])
      (by simp only [Comp.cost, Expr.renameM_cost, *]) ?_
    simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost, liftE_renameM_cost, *]

/-- `true` iff `e` contains no bounded list-loop expression (`.findB`/`.anyB`/`.mapB`/`.foldrB`). -/
@[expose] def loopFreeE : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => loopFreeE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .letE a b | _, _, .tget a b => loopFreeE a && loopFreeE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    loopFreeE c && loopFreeE a && loopFreeE b
  | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .foldrB _ _ _ _ => false

/-- On any loop-free expression over a `postC ≤ 1` table, `ovE` is at most `9 * e.size`. -/
theorem ovE_le_nine_mul_size {tbl : OpQTbl O T'} (hp : ∀ o, postC tbl o ≤ 1)
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} (hlf : loopFreeE e = true) :
    ovE tbl e ≤ 9 * e.size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [ovE, Nat.zero_le]
  | mulK k a iha | divK k a iha | modK k a iha =>
    have ha := iha hlf
    have hk := one_le_bits k
    simp only [ovE, Expr.size]
    split_ifs <;> omega
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha =>
    have ha := iha hlf
    simp only [ovE, Expr.size]
    split_ifs <;> omega
  | op o a iha =>
    have ha := iha hlf
    have hpo := hp o
    simp only [ovE, Expr.size]
    split_ifs <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | letE a b iha ihb | tget a b iha ihb =>
    simp only [loopFreeE, Bool.and_eq_true] at hlf
    have ha := iha hlf.1
    have hb := ihb hlf.2
    simp only [ovE, Expr.size]
    split_ifs <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    simp only [loopFreeE, Bool.and_eq_true] at hlf
    have hc := ihc hlf.1.1
    have ha := iha hlf.1.2
    have hb := ihb hlf.2
    simp only [ovE, Expr.size]
    split_ifs <;> omega
  | findB _ _ _ _ _ | anyB _ _ _ _ _ | mapB _ _ _ _ _ | foldrB _ _ _ _ _ _ _ =>
    cases hlf

end RenameAndLoopFree

section MacroOvBound

/-- Exact `1×` node-for-node upper bound on `ovE tbl (compilePureExpr M e)`. -/
@[expose] def exprOvBound {S : Sig} {O : Ops S} (opOv : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => exprOvBound opOv a + exprOvBound opOv b + 6
  | _, _, .letE a b => exprOvBound opOv a + exprOvBound opOv b + 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOvBound opOv a + 3
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
    exprOvBound opOv c + exprOvBound opOv a + exprOvBound opOv b + 3
  | _, _, .tset m i a => exprOvBound opOv m + exprOvBound opOv i + exprOvBound opOv a + 9
  | _, _, .op o a => exprOvBound opOv a + opOv o + 1
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    exprOvBound opOv l + K * (exprOvBound opOv p + 1) + 2
  | _, _, .foldrB K l z f =>
    exprOvBound opOv l + exprOvBound opOv z + K * (exprOvBound opOv f + 6) + 9

/-- Exact `1×` node-for-node upper bound on `ovC tbl (compilePureComp M c)`. -/
@[expose] def compOvBound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opOv : O.Op → ℕ) (sOv : I.smp.Samp → ℕ) (qOv : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprOvBound opOv e
  | _, _, .bind c k => compOvBound opOv sOv qOv c + compOvBound opOv sOv qOv k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprOvBound opOv b + 3 + compOvBound opOv sOv qOv c + compOvBound opOv sOv qOv d
  | _, _, .sample s e => exprOvBound opOv e + sOv s
  | _, _, .query g e => exprOvBound opOv e + qOv g
  | _, _, .iter n e body => exprOvBound opOv e + 3 + n * compOvBound opOv sOv qOv body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
    exprOvBound opOv l + 3 + K * compOvBound opOv sOv qOv p
  | _, _, .consumeFirstM K l p mk =>
    exprOvBound opOv l + K * (exprOvBound opOv mk + compOvBound opOv sOv qOv p + 20) + 14
  | _, _, .foldM K l z f =>
    exprOvBound opOv l + exprOvBound opOv z + K * compOvBound opOv sOv qOv f + 6

/-- **Additive expression macro-lift overhead bound** (unconditional on all `Expr`). -/
theorem ovE_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (tbl : OpQTbl O₂ T') (M : PureMacroBundle O₁ O₂ I₁ I₂) (opOv : O₁.Op → ℕ)
    (hOp : ∀ o, ovE tbl (M.opMacro o) ≤ opOv o)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    ovE tbl (compilePureExpr M e) ≤ exprOvBound opOv e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [compilePureExpr, ovE, exprOvBound, le_rfl]
  | op o a iha =>
    have ho := hOp o
    simp only [compilePureExpr, ovE, Expr.wkTop1, ovE_renameM, exprOvBound]
    split_ifs <;> omega
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ihp 1)
    simp only [compilePureExpr, ovE, exprOvBound]
    split_ifs <;> omega
  | foldrB K _ _ _ ihl ihz ihf =>
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right ihf 6)
    simp only [compilePureExpr, ovE, exprOvBound]
    split_ifs <;> omega
  | _ =>
    simp only [compilePureExpr, ovE, exprOvBound]
    split_ifs <;> omega

/-- **Additive computation macro-lift overhead bound** (unconditional on all `Comp`). -/
theorem ovC_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (tbl : OpQTbl O₂ T') (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (opOv : O₁.Op → ℕ) (sOv : I₁.smp.Samp → ℕ) (qOv : I₁.Tag → ℕ)
    (hOp : ∀ o, ovE tbl (M.opMacro o) ≤ opOv o)
    (hSamp : ∀ s, ovC tbl (M.sampMacro s) ≤ sOv s)
    (hQuery : ∀ g, ovC tbl (M.queryMacro g) ≤ qOv g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    ovC tbl (compilePureComp M c) ≤ compOvBound opOv sOv qOv c := by
  induction c with
  | ret e => exact ovE_compilePureExpr_le tbl M opOv hOp e
  | bind _ _ ihc ihk => simp only [compilePureComp, ovC, compOvBound]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have hb := ovE_compilePureExpr_le tbl M opOv hOp b
    simp only [compilePureComp, ovC, ovG, compOvBound]
    split_ifs <;> omega
  | sample s e =>
    have he := ovE_compilePureExpr_le tbl M opOv hOp e
    have hs := hSamp s
    simp only [compilePureComp, ovC, compWkTop1, ovC_renameM, compOvBound]; omega
  | query g e =>
    have he := ovE_compilePureExpr_le tbl M opOv hOp e
    have hq := hQuery g
    simp only [compilePureComp, ovC, compWkTop1, ovC_renameM, compOvBound]; omega
  | iter n e _ ihb =>
    have he := ovE_compilePureExpr_le tbl M opOv hOp e
    have hm := Nat.mul_le_mul_left n ihb
    simp only [compilePureComp, ovC, ovG, compOvBound]
    split_ifs <;> omega
  | findM K l _ ihp | anyM K l _ ihp | mapM K l _ ihp =>
    have hl := ovE_compilePureExpr_le tbl M opOv hOp l
    have hm := Nat.mul_le_mul_left K ihp
    simp only [compilePureComp, ovC, ovG, compOvBound]
    split_ifs <;> omega
  | consumeFirstM K l p mk ihp =>
    have hl := ovE_compilePureExpr_le tbl M opOv hOp l
    have hmk := ovE_compilePureExpr_le tbl M opOv hOp mk
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add hmk ihp) 20)
    have hp_le : ovC tbl (compilePureComp M p) ≤
        exprOvBound opOv mk + compOvBound opOv sOv qOv p + 20 := by omega
    have hm0 := Nat.mul_le_mul_left K hp_le
    simp only [compilePureComp, ovC, compOvBound]
    split_ifs <;> omega
  | foldM K l z _ ihf =>
    have hl := ovE_compilePureExpr_le tbl M opOv hOp l
    have hz := ovE_compilePureExpr_le tbl M opOv hOp z
    have hm := Nat.mul_le_mul_left K ihf
    simp only [compilePureComp, ovC, compOvBound]
    split_ifs <;> omega

theorem liftRed_compilePureRed_totalCost_le_add {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' κ : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    {cBase oInit oHandle oFin : ℕ} (q : ℕ)
    (hbase : (compilePureRed C₂ M R hQ hR).totalCost q ≤ cBase)
    (hi : ovC tbl (compilePureComp M R.init) ≤ oInit)
    (hh : ovC tbl (compilePureComp M R.handle) ≤ oHandle)
    (hf : ovC tbl (compilePureComp M R.finish) ≤ oFin) :
    (liftRed I₂ E tbl (noStbl I₂) (compilePureRed C₂ M R hQ hR)).totalCost q ≤
      cBase + oInit + q * oHandle + oFin := by
  have h0 := liftRed_totalCost_le_add (I := I₂) (E := E) (tbl := tbl) (stbl := noStbl I₂)
    (compilePureRed C₂ M R hQ hR) q
  have hi' : ovC tbl (compilePureRed C₂ M R hQ hR).init ≤ oInit := hi
  have hf' : ovC tbl (compilePureRed C₂ M R hQ hR).finish ≤ oFin := hf
  have hh' : ovC tbl (compilePureRed C₂ M R hQ hR).handle ≤ oHandle := by
    rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩
    dsimp only at hQ hR; subst hQ; subst hR
    exact hh
  have hm := Nat.mul_le_mul_left q hh'
  omega

end MacroOvBound

section MacroCostLe5

/-- `true` iff `e` contains no `.op` nodes. -/
@[expose] def noOpE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .letE a b
  | _, _, .tget a b => noOpE a && noOpE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noOpE a && noOpE b && noOpE c

/-- `true` iff every `.foldrB` in `e` has op-free operands. -/
@[expose] def cleanE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => cleanE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .letE a b
  | _, _, .tget a b => cleanE a && cleanE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
    cleanE a && cleanE b && cleanE c
  | _, _, .foldrB _ l z f => noOpE l && noOpE z && noOpE f

/-- `true` iff `c` avoids `.consumeFirstM` and all embedded expressions satisfy `cleanE`. -/
@[expose] def cleanC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => cleanE e
  | _, _, .bind c k => cleanC c && cleanC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    cleanE b && cleanC c && cleanC d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    cleanE e && cleanC b
  | _, _, .consumeFirstM _ _ _ _ => false
  | _, _, .foldM _ l z f => cleanE l && cleanE z && cleanC f

theorem qFree_compilePureExpr_of_noOpE {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (tbl : OpQTbl O₂ T') (M : PureMacroBundle O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t} (h : noOpE e = true) :
    qFree tbl (compilePureExpr M e) = true := by
  induction e with
  | op _ _ _ => cases h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | letE _ _ iha ihb
  | tget _ _ iha ihb =>
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [compilePureExpr, qFree, iha h.1, ihb h.2, Bool.and_self]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [compilePureExpr, qFree, ihc h.1.1, iha h.1.2, ihb h.2, Bool.and_self]
  | _ => simp_all [noOpE, compilePureExpr, qFree]

theorem one_le_exprCostBound {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    1 ≤ exprCostBound opC e := by
  induction e with
  | nat n => exact one_le_bits n
  | mulK k _ _ | divK k _ _ | modK k _ _ =>
    have := one_le_bits k
    simp only [exprCostBound]; omega
  | op _ _ iha => simp only [exprCostBound]; omega
  | _ => simp only [exprCostBound]; omega

/-- **`5×` branch-`max`-preserving expression lift bound.** -/
theorem liftE_compilePureExpr_cost_le5 {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    (stbl : SampQTbl I₂ T') (M : PureMacroBundle O₁ O₂ I₁ I₂) (opC : O₁.Op → ℕ)
    (hOpCost : ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hOpLift : ∀ o, (liftE I₂ E tbl stbl (M.opMacro o)).cost + 3 ≤ 5 * opC o)
    {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t} (hcl : cleanE e = true) :
    (liftE I₂ E tbl stbl (compilePureExpr M e)).cost + 2 ≤ 5 * exprCostBound opC e := by
  induction e with
  | var _ | unit | bool _ | none | nil =>
    simp only [compilePureExpr, liftE, Comp.cost, Expr.cost, exprCostBound]; omega
  | nat n =>
    have := one_le_bits n
    simp only [compilePureExpr, liftE, Comp.cost, Expr.cost, exprCostBound]; omega
  | mulK k a iha | divK k a iha | modK k a iha =>
    have ha := iha hcl
    have hk := one_le_bits k
    have hc := compilePureExpr_cost_le M opC hOpCost a
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost] <;> omega
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha =>
    have ha := iha hcl
    have hc := compilePureExpr_cost_le M opC hOpCost a
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost] <;> omega
  | op o a iha =>
    have ha := iha hcl
    have ho := hOpLift o
    have hc := compilePureExpr_cost_le M opC hOpCost (.op o a)
    have h1 := one_le_exprCostBound opC (.op o a)
    simp only [compilePureExpr, Expr.wkTop1] at hc ⊢
    simp only [liftE, guardQ]
    split_ifs
    · simp only [Comp.cost]; omega
    · simp only [Comp.cost, liftE_renameM_cost, exprCostBound]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | letE a b iha ihb | tget a b iha ihb =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have ha := iha hcl.1
    have hb := ihb hcl.2
    have hca := compilePureExpr_cost_le M opC hOpCost a
    have hcb := compilePureExpr_cost_le M opC hOpCost b
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have hc := ihc hcl.1.1
    have ha := iha hcl.1.2
    have hb := ihb hcl.2
    have hcc := compilePureExpr_cost_le M opC hOpCost c
    have hca := compilePureExpr_cost_le M opC hOpCost a
    have hcb := compilePureExpr_cost_le M opC hOpCost b
    have hmx1 : max ((compilePureExpr M a).cost) ((compilePureExpr M b).cost) ≤
        max (exprCostBound opC a) (exprCostBound opC b) := max_le_max hca hcb
    have hmx5 : max ((liftE I₂ E tbl stbl (compilePureExpr M a)).cost)
        ((liftE I₂ E tbl stbl (compilePureExpr M b)).cost) + 2 ≤
        5 * max (exprCostBound opC a) (exprCostBound opC b) := by
      rcases le_total (exprCostBound opC a) (exprCostBound opC b) with hab | hab
      · rw [max_eq_right hab]; have := max_le (ha.trans (by omega)) hb; omega
      · rw [max_eq_left hab]; have := max_le ha (hb.trans (by omega)); omega
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost] <;> omega
  | tset m i a ihm ihi iha =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have hm := ihm hcl.1.1
    have hi := ihi hcl.1.2
    have ha := iha hcl.2
    have hcm := compilePureExpr_cost_le M opC hOpCost m
    have hci := compilePureExpr_cost_le M opC hOpCost i
    have hca := compilePureExpr_cost_le M opC hOpCost a
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_cost] <;> omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have hl := ihl hcl.1
    have hp := ihp hcl.2
    have hcl_cost := compilePureExpr_cost_le M opC hOpCost l
    have hcp_cost := compilePureExpr_cost_le M opC hOpCost p
    have hm1 := Nat.mul_le_mul_left K (Nat.add_le_add_right hcp_cost 1)
    have hm5 : K * ((liftE I₂ E tbl stbl (compilePureExpr M p)).cost + 1) ≤
        5 * (K * (exprCostBound opC p + 1)) := by
      have : (liftE I₂ E tbl stbl (compilePureExpr M p)).cost + 1 ≤
          5 * (exprCostBound opC p + 1) := by omega
      have hmul := Nat.mul_le_mul_left K this
      have hr : K * (5 * (exprCostBound opC p + 1)) = 5 * (K * (exprCostBound opC p + 1)) := by ring
      omega
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> omega
  | foldrB K l z f _ _ _ =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have hql := qFree_compilePureExpr_of_noOpE tbl M hcl.1.1
    have hqz := qFree_compilePureExpr_of_noOpE tbl M hcl.1.2
    have hqf := qFree_compilePureExpr_of_noOpE tbl M hcl.2
    have hc := compilePureExpr_cost_le M opC hOpCost (.foldrB K l z f)
    have h1 := one_le_exprCostBound opC (.foldrB K l z f)
    simp only [compilePureExpr] at hc ⊢
    simp only [liftE, guardQ, qFree, hql, hqz, hqf, Bool.and_self, ↓reduceIte, Comp.cost]
    omega

/-- **`5×` branch-`max`-preserving computation lift bound.** -/
theorem liftC_compilePureComp_cost_le5 {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (hOpCost : ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hOpLift : ∀ o, (liftE I₂ E tbl (noStbl I₂) (M.opMacro o)).cost + 3 ≤ 5 * opC o)
    (hSampLift : ∀ s, (liftC I₂ E tbl (noStbl I₂) (M.sampMacro s)).cost + 2 ≤ 5 * sC s)
    (hQueryLift : ∀ g, (liftC I₂ E tbl (noStbl I₂) (M.queryMacro g)).cost + 2 ≤ 5 * qC g)
    {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t} (hcl : cleanC c = true) :
    (liftC I₂ E tbl (noStbl I₂) (compilePureComp M c)).cost ≤
      5 * compCostBound opC sC qC c := by
  induction c with
  | ret e =>
    have he := liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift hcl
    simp only [compilePureComp, liftC, compCostBound]; omega
  | bind _ _ ihc ihk =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have hc := ihc hcl.1
    have hk := ihk hcl.2
    simp only [compilePureComp, liftC, Comp.cost, compCostBound]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have hb := liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift hcl.1.1
    have hcb := compilePureExpr_cost_le M opC hOpCost b
    have hc := ihc hcl.1.2
    have hd := ihd hcl.2
    have hmx : max ((liftC I₂ E tbl (noStbl I₂) (compilePureComp M c)).cost)
        ((liftC I₂ E tbl (noStbl I₂) (compilePureComp M d)).cost) ≤
        5 * max (compCostBound opC sC qC c) (compCostBound opC sC qC d) := by
      rcases le_total (compCostBound opC sC qC c) (compCostBound opC sC qC d) with hcd | hcd
      · rw [max_eq_right hcd]; exact max_le (hc.trans (by omega)) hd
      · rw [max_eq_left hcd]; exact max_le hc (hd.trans (by omega))
    simp only [compilePureComp, liftC, compCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost] <;> omega
  | sample s e =>
    have he := liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift hcl
    have hs := hSampLift s
    simp only [compilePureComp, liftC, Comp.cost, compWkTop1, liftC_renameM_cost, compCostBound]
    omega
  | query g e =>
    have he := liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift hcl
    have hq := hQueryLift g
    simp only [compilePureComp, liftC, Comp.cost, compWkTop1, liftC_renameM_cost, compCostBound]
    omega
  | iter n e body ihb =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have he := liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift hcl.1
    have hce := compilePureExpr_cost_le M opC hOpCost e
    have hb := ihb hcl.2
    have hm : n * ((liftC I₂ E tbl (noStbl I₂) (compilePureComp M body)).cost + 1) ≤
        5 * (n * (compCostBound opC sC qC body + 1)) := by
      have : (liftC I₂ E tbl (noStbl I₂) (compilePureComp M body)).cost + 1 ≤
          5 * (compCostBound opC sC qC body + 1) := by omega
      have hmul := Nat.mul_le_mul_left n this
      have hr : n * (5 * (compCostBound opC sC qC body + 1)) =
          5 * (n * (compCostBound opC sC qC body + 1)) := by ring
      omega
    simp only [compilePureComp, liftC, compCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> omega
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have hl := liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift hcl.1
    have hcl_cost := compilePureExpr_cost_le M opC hOpCost l
    have hp := ihp hcl.2
    have hm : K * ((liftC I₂ E tbl (noStbl I₂) (compilePureComp M p)).cost + 1) ≤
        5 * (K * (compCostBound opC sC qC p + 1)) := by
      have : (liftC I₂ E tbl (noStbl I₂) (compilePureComp M p)).cost + 1 ≤
          5 * (compCostBound opC sC qC p + 1) := by omega
      have hmul := Nat.mul_le_mul_left K this
      have hr : K * (5 * (compCostBound opC sC qC p + 1)) =
          5 * (K * (compCostBound opC sC qC p + 1)) := by ring
      omega
    simp only [compilePureComp, liftC, compCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> omega
  | consumeFirstM _ _ _ _ _ => cases hcl
  | foldM K l z f ihf =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have hl := liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift hcl.1.1
    have hz := liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift hcl.1.2
    have hcl_cost := compilePureExpr_cost_le M opC hOpCost l
    have hcz_cost := compilePureExpr_cost_le M opC hOpCost z
    have hf := ihf hcl.2
    have hm : K * ((liftC I₂ E tbl (noStbl I₂) (compilePureComp M f)).cost + 1) ≤
        5 * (K * (compCostBound opC sC qC f + 1)) := by
      have : (liftC I₂ E tbl (noStbl I₂) (compilePureComp M f)).cost + 1 ≤
          5 * (compCostBound opC sC qC f + 1) := by omega
      have hmul := Nat.mul_le_mul_left K this
      have hr : K * (5 * (compCostBound opC sC qC f + 1)) =
          5 * (K * (compCostBound opC sC qC f + 1)) := by ring
      omega
    simp only [compilePureComp, liftC, compCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost] <;> omega

/-- **`5×` lifted single-stage `totalCost` bound** for `compilePureRed`. -/
theorem liftRed_compilePureRed_totalCost_le5 {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' κ : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (hOpCost : ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hOpLift : ∀ o, (liftE I₂ E tbl (noStbl I₂) (M.opMacro o)).cost + 3 ≤ 5 * opC o)
    (hSampLift : ∀ s, (liftC I₂ E tbl (noStbl I₂) (M.sampMacro s)).cost + 2 ≤ 5 * sC s)
    (hQueryLift : ∀ g, (liftC I₂ E tbl (noStbl I₂) (M.queryMacro g)).cost + 2 ≤ 5 * qC g)
    (hcli : cleanC R.init = true) (hclh : cleanC R.handle = true) (hclf : cleanC R.finish = true)
    {cInit cHandle cFin : ℕ}
    (hi : compCostBound opC sC qC R.init ≤ cInit)
    (hh : compCostBound opC sC qC R.handle ≤ cHandle)
    (hf : compCostBound opC sC qC R.finish ≤ cFin) (q : ℕ) :
    (liftRed I₂ E tbl (noStbl I₂) (compilePureRed C₂ M R hQ hR)).totalCost q ≤
      5 * cInit + q * max I₂.uCost (5 * cHandle + C₂.codecCost) + 5 * cFin := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩
  dsimp only at hQ hR; subst hQ; subst hR
  have li := (liftC_compilePureComp_cost_le5 E tbl M opC sC qC hOpCost hOpLift hSampLift
    hQueryLift hcli).trans (Nat.mul_le_mul_left 5 hi)
  have lh := (liftC_compilePureComp_cost_le5 E tbl M opC sC qC hOpCost hOpLift hSampLift
    hQueryLift hclh).trans (Nat.mul_le_mul_left 5 hh)
  have lf := (liftC_compilePureComp_cost_le5 E tbl M opC sC qC hOpCost hOpLift hSampLift
    hQueryLift hclf).trans (Nat.mul_le_mul_left 5 hf)
  have hmax : max I₂.uCost ((liftC I₂ E tbl (noStbl I₂) (compilePureComp M R.handle)).cost + cc₂) ≤
      max I₂.uCost (5 * cHandle + cc₂) :=
    max_le_max le_rfl (Nat.add_le_add_right lh cc₂)
  have hmul := Nat.mul_le_mul_left q hmax
  simp only [CostedReduction.totalCost, liftRed_init, liftRed_handle, liftRed_finish,
    withOpQ_uCost, compilePureRed, castHandle]
  exact Nat.add_le_add (Nat.add_le_add li hmul) lf

end MacroCostLe5

end Generic

/-! ## 2. Unconditional `hcost` discharges for `fsCostedRedsInst` -/

section FsBudgets

private theorem poly_le_ratchetFsAdapterBudgetN (qR qep : ℕ) :
    16780000 + 16780000 * qR + 1024 * qR ^ 2 ≤ ratchetFsAdapterBudgetN qR qep := by
  unfold ratchetFsAdapterBudgetN
  nlinarith

end FsBudgets

section FsMacroLiftBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey)

omit [DecidableEq Pt] in
theorem postC_fsTbl {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (o : (atomicFsOps ℓ Pt C encT).Op) :
    postC (fsTbl ℓ Pt pe C encT) o ≤ 1 := by
  rcases o with o | o | o
  · simp [postC, fsTbl, OpQTbl.sum, OpQTbl.none']
  · cases o; exact le_rfl
  · cases o <;> exact le_rfl

omit [DecidableEq Pt] in
private theorem fsTbl_inl_isSome_false {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o : ReductionDsl.AtomicPureOp) :
    (fsTbl ℓ Pt pe C encT (.inl o)).isSome = false := rfl

omit [DecidableEq Pt] in
private theorem fsTbl_ptEnc_isSome {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    (fsTbl ℓ Pt pe C encT (.inr (.inl .ptEncPk))).isSome = true := rfl

omit [DecidableEq Pt] in
private theorem postC_fsTbl_ptEnc {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    postC (fsTbl ℓ Pt pe C encT) (.inr (.inl .ptEncPk)) = 1 := rfl

omit [DecidableEq Pt] in
private theorem ovE_eqFig8PubAd_le {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ovE (fsTbl ℓ Pt pe C encT)
      (eqFig8PubAdExpr ℓ Pt C encT (Γ := [.prod fig8PubAdT fig8PubAdT])
        (.fst (.var .zero)) (.snd (.var .zero))) ≤ 60 := by
  simp [eqFig8PubAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
    opPure, opPtEncPk, ovE, qFree, fsTbl_inl_isSome_false C encT pe,
    fsTbl_ptEnc_isSome C encT pe, postC_fsTbl_ptEnc C encT pe]

omit [DecidableEq Pt] in
private theorem ovE_eqSlotAd_le {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ovE (fsTbl ℓ Pt pe C encT)
      (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT])
        (.fst (.var .zero)) (.snd (.var .zero))) ≤ 80 := by
  simp [eqSlotAdExpr, eqFig8PubAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
    opPure, opPtEncPk, ovE, qFree, fsTbl_inl_isSome_false C encT pe,
    fsTbl_ptEnc_isSome C encT pe, postC_fsTbl_ptEnc C encT pe]

omit [DecidableEq Pt] in
private theorem ovE_lHeader_var_le {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ovE (fsTbl ℓ Pt pe C encT)
      (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) ≤ 40 := by
  simp [lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
    opPure, opPtEncPk, ovE, qFree, fsTbl_inl_isSome_false C encT pe,
    fsTbl_ptEnc_isSome C encT pe, postC_fsTbl_ptEnc C encT pe]

omit [DecidableEq Pt] in
private theorem ovC_sampleIdealComp_le {ι ι' : Type} {T : OracleSpec.{0, 0} ι}
    {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      ovC (fsTbl ℓ Pt pe C encT) (sampU (Γ := Γ) b) = 0) :
    ovC (fsTbl ℓ Pt pe C encT) (sampleIdealComp ℓ Pt C encT sampU) ≤ 2500 := by
  have hret :
      ovE (fsTbl ℓ Pt pe C encT)
        (let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
          .var (.succ (.succ .zero))
         let hdr := lHeaderExpr ℓ Pt C encT a
         let ser := .letE (.pair hdr (.var (.succ .zero)))
           (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
         .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)) ≤ 2500 := by
    refine (ovE_le_nine_mul_size (postC_fsTbl C encT pe) ?_).trans ?_
    · rfl
    · have hhdr := lHeaderExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT])
        (.var (.succ (.succ .zero)))
      have hser := signalEncodeSerOnlyExpr_size C ℓ encT
      have hsalt := saltOfSlotAdExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT])
        (.var (.succ (.succ .zero)))
      simp only [Expr.size] at hhdr hsalt
      simp only [Expr.size, exprWkTop1_size]
      omega
  dsimp only [sampleIdealComp, sampleU64Comp]
  simp only [ovC, ovG, qFree, opPure, fsTbl_inl_isSome_false C encT pe, hU, Bool.not_false,
    Bool.and_self, ↓reduceIte, Nat.zero_add]
  exact hret

omit [DecidableEq Pt] in
private theorem pubOpMacro_lift_le (hℓ : ℓ < 10 ^ 6) (o) :
    (liftE (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIface ℓ Pt))
      ((pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o)).cost + 3 ≤ 5 * pubOpC o := by
  have hc := pubOpMacro_cost_le (Pt := Pt) C ℓ encT hℓ o
  have hl := liftE_cost_le_add (I := fsaeadPubTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
    (stbl := noStbl (fsaeadPubTargetIface ℓ Pt))
    ((pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o)
  have hsz := pubOpMacro_size_le (Pt := Pt) C ℓ encT o
  have hlf : loopFreeE ((pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o) = true := by
    cases o; rfl
  have h9 := ovE_le_nine_mul_size
    (postC_fsTbl C encT (TEmbed.primL (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))) hlf
  dsimp only [fsTblAdv, pubOpC] at hc hl ⊢
  omega

omit [DecidableEq Pt] in
private theorem pubQueryMacro_lift_le (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIface ℓ Pt))
      ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)).cost + 2 ≤ 5 * 94000 := by
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  have hc : ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g).cost + 2 ≤ 94000 := by
    cases g <;>
      (dsimp only [pubMacroBundle, CryptoGames.FSAEAD.Costed.fsaeadIface, mapTy, pubBaseTy]
       simp only [Comp.cost, Expr.cost]; omega)
  have hl := liftC_cost_le_add (I := fsaeadPubTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
    (stbl := noStbl (fsaeadPubTargetIface ℓ Pt))
    ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)
  have hov : ovC (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
      ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g) = 0 := by cases g <;> rfl
  omega

private theorem hybOpMacro_ovE_le {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    ovE (fsTbl ℓ Pt pe C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) + 3 ≤ 4 * hybOpCU o := by
  have hsz := hybOpMacro_size_le (Pt := Pt) C ℓ encT idOf o
  have hlf : loopFreeE (hybOpMacro (Pt := Pt) C ℓ encT idOf o) = true := by
    rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
  have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe) hlf
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · have hcg := chainGenExpr_size C ℓ encT (Γ := [.prod .nat BV256]) (.snd (.var .zero))
    dsimp only [hybOpMacro, Ops.sum, Sum.elim, CryptoGames.PRG.Costed.prgOps, mapTy,
      hybBaseTy] at h9 ⊢
    simp only [Expr.size] at hcg h9
    dsimp only [hybOpCU]; omega
  · dsimp only [hybOpCU]; omega
  · dsimp only [hybOpCU]; omega
  · simp [hybOpMacro, hybOpCU, ovE]
  · exact (Nat.add_le_add_right (ovE_eqFig8PubAd_le C encT pe) 3).trans (by dsimp [hybOpCU]; omega)
  · simp [hybOpMacro, eqPlainExpr, opPure, hybOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · simp [hybOpMacro, eqWireSaltCtExpr, opPure, hybOpCU, ovE, qFree,
      fsTbl_inl_isSome_false C encT pe]
  · simp [hybOpMacro, hybOpCU, ovE]

private theorem hybOpMacro_lift_le {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T} (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (hℓ : ℓ < 10 ^ 6) (o) :
    (liftE I E (fsTbl ℓ Pt pe C encT) (noStbl I) (hybOpMacro (Pt := Pt) C ℓ encT idOf o)).cost +
      3 ≤ 5 * hybOpCU o := by
  have hc := hybOpMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ o
  have hl := liftE_cost_le_add (I := I) (E := E) (tbl := fsTbl ℓ Pt pe C encT) (stbl := noStbl I)
    (hybOpMacro (Pt := Pt) C ℓ encT idOf o)
  have hov := hybOpMacro_ovE_le C encT idOf pe o
  omega

private theorem prgSampMacro_lift_le (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
      (noStbl (coinOnlyBaseIface ℓ Pt))
      ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * prgSC s := by
  have hc := prgSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := coinOnlyBaseIface ℓ Pt) (E := coinEmb (sessPrimSpec ℓ Pt))
    (tbl := fsTblCoin ℓ Pt C encT) (stbl := noStbl (coinOnlyBaseIface ℓ Pt))
    ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with (e | u) | (_ | N | (_ | _))
  · exact nomatch e
  · cases u
    have hov := ovC_sampleIdealComp_le (I := coinOnlyBaseIface ℓ Pt) C encT
      (Computational.Proofs.ReductionDsl.OpQueryPad.primEmbR (sessPrimSpec ℓ Pt))
      (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
    have hl' := hl.trans (Nat.add_le_add_left hov _)
    dsimp only [prgSC] at hc ⊢; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega

private theorem multiSampMacro_lift_le (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * multiSC s := by
  have hc := multiSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with u | (_ | N | (_ | _))
  · cases u
    have hov := ovC_sampleIdealComp_le (I := slotOtccaTargetIface ℓ Pt) C encT
      (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
    have hl' := hl.trans (Nat.add_le_add_left hov _)
    dsimp only [multiSC] at hc ⊢; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega

private theorem multiQueryMacro_lift_le (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * multiQC g := by
  have hc := multiQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ g
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)
  have hov : ovC (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) = 0 := by cases g <;> rfl
  omega

private theorem swOpMacro_ovE_le4 {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    ovE (fsTbl ℓ Pt pe C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) + 3 ≤ 4 * swOpCU o := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · have hsz := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf (.inl .enc)
    have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe)
      (e := swOpMacro (Pt := Pt) C ℓ encT idOf (.inl .enc)) rfl
    dsimp only [swOpCU]; omega
  · have hsz := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf (.inl .dec)
    have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe)
      (e := swOpMacro (Pt := Pt) C ℓ encT idOf (.inl .dec)) rfl
    dsimp only [swOpCU]; omega
  · simp [swOpMacro, saltOfSlotAdExpr, swOpCU, ovE, qFree]
  · exact (Nat.add_le_add_right (ovE_eqSlotAd_le C encT pe) 3).trans (by dsimp [swOpCU]; omega)
  · simp [swOpMacro, eqPlainExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · simp [swOpMacro, eqWireSaltCtExpr, opPure, swOpCU, ovE, qFree,
      fsTbl_inl_isSome_false C encT pe]
  · simp [swOpMacro, eqSaltExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · have hsz := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf (.inr (.inl .enc))
    have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe)
      (e := swOpMacro (Pt := Pt) C ℓ encT idOf (.inr (.inl .enc))) rfl
    dsimp only [swOpCU]; omega
  · have hsz := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf (.inr (.inl .dec))
    have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe)
      (e := swOpMacro (Pt := Pt) C ℓ encT idOf (.inr (.inl .dec))) rfl
    dsimp only [swOpCU]; omega
  · simp [swOpMacro, saltOfSlotAdExpr, swOpCU, ovE, qFree]
  · exact (Nat.add_le_add_right (ovE_eqSlotAd_le C encT pe) 3).trans (by dsimp [swOpCU]; omega)
  · simp [swOpMacro, eqPlainExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · simp [swOpMacro, eqWireSaltCtExpr, opPure, swOpCU, ovE, qFree,
      fsTbl_inl_isSome_false C encT pe]
  · simp [swOpMacro, eqSaltExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · simp [swOpMacro, lIdsExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · exact (Nat.add_le_add_right (ovE_lHeader_var_le C encT pe) 3).trans (by dsimp [swOpCU]; omega)
  · simp [swOpMacro, eqWireSignalHdrExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
      opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · simp [swOpMacro, fitPlainExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]

private theorem lWireOpMacro_lift_le (hℓ : ℓ < 10 ^ 6) (o) :
    (liftE (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).opMacro o)).cost + 3 ≤ 5 * swOpCU o := by
  have hc := swOpMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ o
  have hl := liftE_cost_le_add (I := wireOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (WireG ℓ))
    (stbl := noStbl (wireOtccaTargetIface ℓ Pt))
    (swOpMacro (Pt := Pt) C ℓ encT idOf o)
  have hov := swOpMacro_ovE_le4 C encT idOf (TEmbed.primL (sessPrimSpec ℓ Pt) (WireG ℓ)) o
  dsimp only [lWireMacroBundle, fsTblAdv] at hl ⊢; omega

private theorem lWireSampMacro_lift_le (s) :
    (liftC (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * lWireSC s := by
  have hc := lWireSampMacro_cost_le (Pt := Pt) C ℓ encT idOf s
  have hl := liftC_cost_le_add (I := wireOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (WireG ℓ))
    (stbl := noStbl (wireOtccaTargetIface ℓ Pt))
    ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with e | (_ | N | e)
  · exact nomatch e
  · have hov : ovC (fsTblAdv ℓ Pt C encT (WireG ℓ))
        ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (.inr .bool)) = 0 := rfl
    omega
  · have hov : ovC (fsTblAdv ℓ Pt C encT (WireG ℓ))
        ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (.inr (.index N))) = 0 := rfl
    omega
  · exact nomatch e

private theorem lWireQueryMacro_lift_le (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * lWireQC g := by
  have hc := lWireQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ g
  have hl := liftC_cost_le_add (I := wireOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (WireG ℓ))
    (stbl := noStbl (wireOtccaTargetIface ℓ Pt))
    ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)
  have hov : ovC (fsTblAdv ℓ Pt C encT (WireG ℓ))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) = 0 := by cases g <;> rfl
  omega

/-- Overhead table for `swOpMacro`: `0` on pure ops (including `eqSalt` inside `slotKeyOfC`), and
`6000` on general AEAD ops (`9 * 650 ≤ 6000`). -/
private def swOpOv :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ
  | .inl .eqSalt | .inr (.inl .eqSalt) | .inl .saltOf | .inr (.inl .saltOf) => 0
  | _ => 6000

private theorem swOpMacro_ovE_le_swOpOv {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    ovE (fsTbl ℓ Pt pe C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ swOpOv o := by
  have hsz := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf o
  have hlf : loopFreeE (swOpMacro (Pt := Pt) C ℓ encT idOf o) = true := by
    rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)) <;>
      rfl
  have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe) hlf
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  all_goals
    try (simp [swOpMacro, saltOfSlotAdExpr, eqSaltExpr, opPure, swOpOv, ovE, qFree,
      fsTbl_inl_isSome_false C encT pe]; done)
  all_goals
    dsimp only [swOpOv]; omega

private def lSaltSOv : ((Empty ⊕ Unit) ⊕ UniformSamplerTag Empty) → ℕ
  | .inl (.inl e) => nomatch e
  | .inl (.inr ()) => 2500
  | .inr _ => 0

private theorem lSaltSampMacro_ovC_le {ιW : Type} (W : OracleSpec.{0, 0} ιW) (s) :
    ovC (fsTblAdv ℓ Pt C encT W) ((lSaltMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤
      lSaltSOv s := by
  rcases s with (e | ⟨⟩) | (_ | N | e)
  · exact nomatch e
  · exact ovC_sampleIdealComp_le (I := saltPrfTargetIface ℓ Pt) C encT
      (TEmbed.primL (sessPrimSpec ℓ Pt) W)
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
  · rfl
  · rfl
  · exact nomatch e

end FsMacroLiftBounds

section FsHcostDischarges

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey)

/-- Unconditional `hcost` discharge for `pubRed` on `fsCostedRedsInst`. -/
theorem pubRed_hcost (qR qep : ℕ) :
    (liftRed (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIface ℓ Pt))
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).pubRed).totalCost qR ≤
      ratchetFsAdapterBudgetN qR qep := by
  classical
  dsimp only [fsCostedRedsInst]
  by_cases hℓ : ℓ < 10 ^ 6
  · simp only [hℓ, ↓reduceIte]
    dsimp only [fsPubRedAtomic]
    refine (liftRed_compilePureRed_totalCost_le5
      (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)) (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
      (fsaeadPubCodec ℓ Pt) (pubMacroBundle (Pt := Pt) C ℓ encT) _ rfl rfl
      pubOpC (fun s => nomatch s) (fun _ => 94000)
      (pubOpMacro_cost_le C ℓ encT hℓ) (pubOpMacro_lift_le C encT hℓ)
      (fun s => nomatch s) (pubQueryMacro_lift_le C encT hℓ)
      rfl rfl rfl (cInit := 10) (cHandle := 1000000) (cFin := 10) ?_ ?_ ?_ qR).trans ?_
    · dsimp only [CryptoGames.FSAEAD.Costed.pubRedProg, compCostBound, exprCostBound]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      have hdiv : ℓ / 32 ≤ 31250 := by omega
      dsimp only [CryptoGames.FSAEAD.Costed.pubRedProg, CryptoGames.FSAEAD.Costed.pubHandle,
        CryptoGames.FSAEAD.Costed.withPubE, CryptoGames.FSAEAD.Costed.fsOps,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
        compCostBoundUB, exprCostBoundUB, pubOpC]; omega
    · dsimp only [CryptoGames.FSAEAD.Costed.pubRedProg, Expr.v0, Expr.v1, compCostBound,
        exprCostBound]; omega
    · have hdiv : ℓ / 32 ≤ 31250 := by omega
      have hcc : (fsaeadPubCodec ℓ Pt).codecCost ≤ 200000 := by dsimp [fsaeadPubCodec]; omega
      have hmax : max (fsaeadPubTargetIface ℓ Pt).uCost
          (5 * 1000000 + (fsaeadPubCodec ℓ Pt).codecCost) ≤ 5200000 := by
        dsimp [fsaeadPubTargetIface]; omega
      have hmul := Nat.mul_le_mul_left qR hmax
      have hbud := poly_le_ratchetFsAdapterBudgetN qR qep
      omega
  · simp only [hℓ, ↓reduceIte]
    have : ¬ (ℓ < 10 ^ 6) := hℓ
    -- Note: if `ℓ ≥ 10 ^ 6`, `fsaeadPubCodec.codecCost` depends on `ℓ`? Wait — check `fsaeadPubCodec`!
    have hfb := (fsCostedRedsBoundedWitness_bounds (Pt := Pt) C protoSignalCodec ℓ encT idOf qR qep).1.1
    have hadd := liftRed_totalCost_le_add (I := fsaeadPubTargetIface ℓ Pt)
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (tbl := fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
      (stbl := noStbl (fsaeadPubTargetIface ℓ Pt))
      (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT idOf).pubRed qR
    dsimp only [fsCostedRedsBoundedWitness] at hadd ⊢
    simp only [ovC, ovE, qFree, Bool.and_self, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hadd
    exact hadd.trans hfb

/-- Unconditional `hcost` discharge for `lSaltRed` on `fsCostedRedsInst`. -/
theorem lSaltRed_hcost (qR qep : ℕ) :
    (liftRed (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl (saltPrfTargetIface ℓ Pt))
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lSaltRed).totalCost qR ≤
      ratchetFsAdapterBudgetN qR qep := by
  classical
  dsimp only [fsCostedRedsInst]
  by_cases hℓ : ℓ < 10 ^ 6
  · simp only [hℓ, ↓reduceIte]
    have hbase : (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).totalCost qR ≤
        150 + 4000000 * qR := by
      have hdiv : ℓ / 32 ≤ 31250 := by omega
      dsimp only [fsLSaltRedAtomic]
      refine (Computational.Proofs.ReductionDsl.FsAtomicBounds.compilePureRed_totalCost_le_UB
        (slotOtccaCodec ℓ Pt) (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl
        swOpCU lSaltSC lSaltQC
        (swOpMacro_cost_le C ℓ encT idOf hℓ) (lSaltSampMacro_cost_le C ℓ encT idOf hℓ)
        (lSaltQueryMacro_cost_le C ℓ encT idOf)
        (cInit := 100) (cHandle := 3500000) (cFin := 50) ?_ ?_ ?_ qR).trans ?_
      · dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg,
          CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC,
          CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC,
          CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
          CryptoGames.AEAD.Costed.saltRedIface, Iface.withSamp, Expr.v0,
          compCostBound, exprCostBound, lSaltSC]; omega
      · refine (compCostBound_le_UB _ _ _ _).trans ?_
        dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg,
          CryptoGames.Ratchet.LibsignalInst.Costed.lSaltEncC,
          CryptoGames.Ratchet.LibsignalInst.Costed.lSaltDecC,
          CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
          CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
          CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
          CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
          CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
          CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
          CryptoGames.Ratchet.LibsignalInst.Costed.orE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
          CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
          CryptoGames.AEAD.Costed.saltRedIface, Iface.withSamp,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
          compCostBoundUB, exprCostBoundUB, swOpCU, lSaltSC, lSaltQC]; omega
      · refine (compCostBound_le_UB _ _ _ _).trans ?_
        dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg,
          CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE,
          CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
          Expr.v0, Expr.v1, compCostBoundUB, exprCostBoundUB]; omega
      · have hcc : (slotOtccaCodec ℓ Pt).codecCost ≤ 200000 := by dsimp [slotOtccaCodec]; omega
        have hmax : max (saltPrfTargetIface ℓ Pt).uCost
            (3500000 + (slotOtccaCodec ℓ Pt).codecCost) ≤ 4000000 := by
          dsimp [saltPrfTargetIface]; omega
        have hmul := Nat.mul_le_mul_left qR hmax
        omega
    dsimp only [fsLSaltRedAtomic] at hbase ⊢
    refine (liftRed_compilePureRed_totalCost_le_add
      (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG)
      (slotOtccaCodec ℓ Pt) (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl qR hbase
      (oInit := 50) (oHandle := 40000) (oFin := 50) ?_ ?_ ?_).trans ?_
    · refine (ovC_compilePureComp_le (fsTblAdv ℓ Pt C encT SaltPrfG)
        (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) swOpOv lSaltSOv (fun _ => 0)
        (swOpMacro_ovE_le_swOpOv C encT idOf _) (lSaltSampMacro_ovC_le C encT idOf _)
        (fun _ => le_rfl) _).trans ?_
      dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC,
        CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
        CryptoGames.AEAD.Costed.saltRedIface, Iface.withSamp,
        Expr.v0, Expr.v1, compOvBound, exprOvBound, lSaltSOv]; omega
    · refine (ovC_compilePureComp_le (fsTblAdv ℓ Pt C encT SaltPrfG)
        (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) swOpOv lSaltSOv (fun _ => 0)
        (swOpMacro_ovE_le_swOpOv C encT idOf _) (lSaltSampMacro_ovC_le C encT idOf _)
        (fun _ => le_rfl) _).trans ?_
      dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
        CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
        CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
        CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
        CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
        CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
        CryptoGames.AEAD.Costed.saltRedIface, Iface.withSamp,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        compOvBound, exprOvBound, swOpOv, lSaltSOv]; omega
    · refine (ovC_compilePureComp_le (fsTblAdv ℓ Pt C encT SaltPrfG)
        (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) swOpOv lSaltSOv (fun _ => 0)
        (swOpMacro_ovE_le_swOpOv C encT idOf _) (lSaltSampMacro_ovC_le C encT idOf _)
        (fun _ => le_rfl) _).trans ?_
      dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE,
        Expr.v0, Expr.v1, compOvBound, exprOvBound]; omega
    · have hbud := poly_le_ratchetFsAdapterBudgetN qR qep
      omega
  · simp only [hℓ, ↓reduceIte]
    have hfb := (fsCostedRedsBoundedWitness_bounds (Pt := Pt) C protoSignalCodec ℓ encT idOf
      qR qep).2.2.2.2.1.1
    have hadd := liftRed_totalCost_le_add (I := saltPrfTargetIface ℓ Pt)
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (tbl := fsTblAdv ℓ Pt C encT SaltPrfG) (stbl := noStbl (saltPrfTargetIface ℓ Pt))
      (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT idOf).lSaltRed qR
    dsimp only [fsCostedRedsBoundedWitness] at hadd ⊢
    simp only [ovC, ovE, qFree, Bool.and_self, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hadd
    exact hadd.trans hfb

/-- Unconditional `hcost` discharge for `lWireRed` on `fsCostedRedsInst`. -/
theorem lWireRed_hcost (qR qep : ℕ) :
    (liftRed (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed).totalCost qR ≤
      ratchetFsAdapterBudgetN qR qep := by
  classical
  dsimp only [fsCostedRedsInst]
  by_cases hℓ : ℓ < 10 ^ 6
  · simp only [hℓ, ↓reduceIte]
    have hdiv : ℓ / 32 ≤ 31250 := by omega
    have hb0 : bits 0 = 1 := rfl
    dsimp only [fsLWireRedAtomic]
    refine (liftRed_compilePureRed_totalCost_le5
      (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
      (slotOtccaCodec ℓ Pt) (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl
      swOpCU lWireSC lWireQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ)
      (lWireOpMacro_lift_le C encT idOf hℓ)
      (lWireSampMacro_lift_le C encT idOf)
      (lWireQueryMacro_lift_le C encT idOf hℓ)
      rfl rfl rfl (cInit := 50) (cHandle := 500000 + 100 * qR) (cFin := 100) ?_ ?_ ?_ qR).trans ?_
    · dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
        compCostBound, exprCostBound]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
        CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
        CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC,
        CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
        CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
        CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE,
        CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
        CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.wireRedIface, Iface.withSamp,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
        compCostBoundUB, exprCostBoundUB, swOpCU, lWireQC]
      simp only [hb0]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg,
        CryptoGames.Ratchet.LibsignalInst.Costed.lWireFinishC,
        CryptoGames.Ratchet.LibsignalInst.Costed.sampleWireBoolC,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        CryptoGames.AEAD.Costed.saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
        CryptoGames.AEAD.Costed.wireRedIface, Iface.withSamp,
        Expr.v0, Expr.v1, compCostBoundUB, exprCostBoundUB, lWireSC]
      simp only [hb0]; omega
    · have hcc : (slotOtccaCodec ℓ Pt).codecCost ≤ 200000 := by dsimp [slotOtccaCodec]; omega
      have hmax : max (wireOtccaTargetIface ℓ Pt).uCost
          (5 * (500000 + 100 * qR) + (slotOtccaCodec ℓ Pt).codecCost) ≤
          2700000 + 500 * qR := by dsimp [wireOtccaTargetIface]; omega
      have hmul := Nat.mul_le_mul_left qR hmax
      have hbud := poly_le_ratchetFsAdapterBudgetN qR qep
      nlinarith
  · simp only [hℓ, ↓reduceIte]
    have hfb := (fsCostedRedsBoundedWitness_bounds (Pt := Pt) C protoSignalCodec ℓ encT idOf
      qR qep).2.2.2.2.2.2.1.1
    have hadd := liftRed_totalCost_le_add (I := wireOtccaTargetIface ℓ Pt)
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (tbl := fsTblAdv ℓ Pt C encT (WireG ℓ)) (stbl := noStbl (wireOtccaTargetIface ℓ Pt))
      (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT idOf).lWireRed qR
    dsimp only [fsCostedRedsBoundedWitness] at hadd ⊢
    simp only [ovC, ovE, qFree, Bool.and_self, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hadd
    exact hadd.trans hfb

end FsHcostDischarges

/-! ## 3. Reduced `FsInstOK` resource-bound bundle (`hcost` eliminated) -/

section InstBounds

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt]
  {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}

omit [DecidableEq Pt] [Inhabited Pt] in
/-- Single-stage assumption-target RAM resource-bound obligations with `hcost` already discharged. -/
structure FsInstAdv1OK {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w n qF cc : Nat) (cd : FsAdv1Code ℓ Pt C encT W I)
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd .unit .unit .bool .bool) : Prop where
  hB35 : cd.B ≤ 35
  hD : (cd.compile ℓ Pt C encT w R).descBits < 2 ^ 64
  hover : ∃ cX cW c0 : Nat, 35 + cX ≤ 1024 ∧ cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead cd.rc.init + qF * phaseOverhead cd.rc.step + phaseOverhead cd.rc.fin ≤
      cX * cc + cW * (qF + 1) * (n + 1) + c0
  hS : (cd.compile ℓ Pt C encT w R).tStep ≤ ramTime cc qF n
  hCh : @RAMHandleChainHaltsWithin _ _ _ _ _ _ _ _ _ _
    (fsPadSurj ℓ Pt C encT W I hI).domCodec (fsPadSurj ℓ Pt C encT W I hI).pairCodec
    ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (fsPadIface ℓ Pt C encT W I)))
    (cd.compile ℓ Pt C encT w R) w RAMMacros.none qF n (ramBudget w n (ramTime cc qF n)).space

omit [DecidableEq Pt] [Inhabited Pt] in
/-- Two-stage assumption-target RAM resource-bound obligations with `hcost` already discharged. -/
structure FsInstAdv2OK {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w n qF cc : Nat) (cd : FsAdv2Code ℓ Pt C encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd .unit .unit .bool .unit .unit
      .bool) : Prop where
  hB : cd.B ≤ 32768
  hD : (cd.compile ℓ Pt C encT w R).descBits ≤
    (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).desc
  hPre : (cd.compile ℓ Pt C encT w R).tPre ≤ ramTime cc qF n
  hPost : (cd.compile ℓ Pt C encT w R).tPost ≤ ramTime cc qF n
  hover : ∃ cW c0 : Nat, cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead cd.rc.init + phaseOverhead cd.rc.cd + phaseOverhead cd.rc.res +
      phaseOverhead cd.rc.fin + qF * max (phaseOverhead cd.rc.pre) (phaseOverhead cd.rc.post) ≤
        cW * ((qF + 1) * (n + 1)) + c0
  hCh : @RAMStage1ChainHaltsWithin _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fsPadSurj ℓ Pt C encT W I hI).domCodec (fsPadSurj ℓ Pt C encT W I hI).pairCodec
    (fsPadSurj ℓ Pt C encT W I hI).domCodec (fsPadSurj ℓ Pt C encT W I hI).pairCodec
    ((advWire2 ℓ Pt W g () ()).withBridges
      (wireBridgeT (fsPadIface ℓ Pt C encT W I)) (wireBridgeT (fsPadIface ℓ Pt C encT W I)))
    (cd.compile ℓ Pt C encT w R) w RAMMacros.none qF qF n
    (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).space

omit [DecidableEq Pt] [Inhabited Pt] in
/-- Two-stage coin-target RAM resource-bound obligations with `hcost` already discharged. -/
structure FsInstCoin2OK {κ : Type} {G : OracleSpec κ} (g : GameWireCodec G)
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w n qF cc : Nat) (cd : FsCoin2Code ℓ Pt C encT)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : cd.B ≤ 32768
  hD : (cd.compile ℓ Pt C encT w R).descBits ≤
    (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).desc
  hPre : (cd.compile ℓ Pt C encT w R).tPre ≤ ramTime cc qF n
  hPost : (cd.compile ℓ Pt C encT w R).tPost ≤ ramTime cc qF n
  hover : ∃ cW c0 : Nat, cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead cd.rc.init + phaseOverhead cd.rc.cd + phaseOverhead cd.rc.res +
      phaseOverhead cd.rc.fin + qF * max (phaseOverhead cd.rc.pre) (phaseOverhead cd.rc.post) ≤
        cW * ((qF + 1) * (n + 1)) + c0
  hCh : ∀ rc : BitVec 256 × BitVec 256,
    @RAMStage1ChainHaltsWithin _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fsCoinBij ℓ Pt C encT).domCodec (fsCoinBij ℓ Pt C encT).pairCodec
      (fsCoinBij ℓ Pt C encT).domCodec (fsCoinBij ℓ Pt C encT).pairCodec
      ((coinWire2 ℓ Pt g rc ()).withBridges
        (wireBridgeT (fsCoinPadIface ℓ Pt C encT)) (wireBridgeT (fsCoinPadIface ℓ Pt C encT)))
      (cd.compile ℓ Pt C encT w R) w RAMMacros.none qF qF n
      (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).space

/-- **Reduced `FsCompileOK` bundle for `fsCostedRedsInst`**: all wire bijections/surjections,
challenger codec laws, AND lifted `totalCost` (`hcost`) obligations are discharged. -/
structure FsInstOK (w n qR qep : Nat) (cd : FsCompileCode ℓ Pt C encT)
    (idOf : Party → IdentityKey) : Prop where
  pubRed : FsInstAdv1OK (fsaeadPubWireBij ℓ Pt).toSurj (gameOf (FsG Pt ℓ)) w n qR
    (ratchetFsAdapterBudgetN qR qep) cd.pubRed
    (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).pubRed
  prgRedZero : ∀ j < fsSlotCount qR,
    FsInstCoin2OK (gameOf (FsPubG Pt ℓ)) w n qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).prgRedZero
        (slotToHybridHopIndex qR j))
  multiRed : ∀ la : Bool,
    FsInstAdv2OK (slotOtccaWireBij ℓ Pt).toSurj (gameOf (FsPubG Pt ℓ)) w n qR
      (fsRatchetCostBudgetN qR qep) (cd.multiRed la)
      ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).multiRed la)
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsInstAdv1OK (slotOtccaWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) w n qR
      (ratchetFsAdapterBudgetN qR qep) (cd.slotSaltRed (slotToHybridHopIndex qR j))
      ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).slotSaltRed
        (slotToHybridHopIndex qR j))
  lSaltRed : FsInstAdv1OK (saltPrfWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) w n qR
    (ratchetFsAdapterBudgetN qR qep) cd.lSaltRed
    (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lSaltRed
  slotWireRed : ∀ j < fsSlotCount qR,
    FsInstAdv1OK (slotOtccaWireBij ℓ Pt).toSurj (gameOf (SlotG Pt ℓ)) w n qR
      (ratchetFsAdapterBudgetN qR qep) (cd.slotWireRed (slotToHybridHopIndex qR j))
      ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).slotWireRed
        (slotToHybridHopIndex qR j))
  lWireRed : FsInstAdv1OK (wireOtccaSurj ℓ Pt) (gameOf (SlotG Pt ℓ)) w n qR
    (ratchetFsAdapterBudgetN qR qep) cd.lWireRed
    (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsInstCoin2OK (gameOf (FsPubG Pt ℓ)) w n qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).prgRedAuth
        (slotToHybridHopIndex qR j))
  multiRedAuth : ∀ la : Bool,
    FsInstAdv2OK (slotOtccaWireBij ℓ Pt).toSurj (gameOf (FsPubG Pt ℓ)) w n qR
      (fsRatchetCostBudgetN qR qep) (cd.multiRedAuth la)
      ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).multiRedAuth la)

end InstBounds

end Computational.Proofs.WordRAM.Session.FsLiftCost
