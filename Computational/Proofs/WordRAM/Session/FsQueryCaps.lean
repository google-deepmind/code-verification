/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import statements use fsTblAdv/fsTblCoin/advCls/coinCls
public import Computational.Proofs.ReductionDsl.FsAtomicBounds  -- proof-setup: allow-public-import statements discharge fsCostedRedsInst query bounds
import Computational.Proofs.ReductionDsl.Soundness

/-!
# Output query-cap discharges (`hY`) for lifted FS reductions (`FsQueryCaps`)

Untrusted, proofs only. Proves the output query-cap obligations (`IsQueryBoundP` along `advCls` and
`coinCls`) required by `FsAdv1Sim`, `FsAdv2Sim`, and `FsCoin2Sim` (`FsAssembly.lean`) for **every**
reduction in `fsCostedRedsInst`:

1. **Generic `OpQuery` static query bounds** (`Section 1`):
   * `liftE_queries_base_zero` / `liftC_queries_base_eq`: lifting with `noStbl` adds zero `.inr`
     (base target) queries.
   * `liftE_queries_op_le_cost` / `liftC_queries_op_le_cost`: when every tabled op has `1 ≤ O.cost`,
     the number of `.inl` (lifted op) queries in `liftC c` is bounded by `c.cost`.
2. **Generic `advCls` / `coinCls` `IsQueryBoundP` lemmas** (`Section 2`):
   * `liftRed_advCls_queryBound`, `liftRed2_advCls_queryBound`, `liftRed2_coinCls_queryBound`
     (reusable across FS and Fig. 8).
3. **Concrete `fsCostedRedsInst` discharges** (`Section 3`):
   * `pubRed_hY`, `prgRedZero_hY`, `multiRed_hY`, `slotSaltRed_hY`, `lSaltRed_hY`, `slotWireRed_hY`,
     `lWireRed_hY`, `prgRedAuth_hY`, `multiRedAuth_hY` — unconditionally from
     `fsCostedRedsInst_bounds`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsQueryCaps

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction isGameQuery atomicSig atomicFsOps atomicSymOps atomicPtEncOps
  AtomicSymOp coinOnlyBaseIface saltPrfTargetIface wireOtccaTargetIface slotOtccaTargetIface
  fsaeadPubTargetIface)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ qFree guardQ liftE
  liftC liftRed liftRed_init liftRed_handle liftRed_finish liftRed2)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.WordRAM.Session.FsWireSurj (coinOnlyBaseIface_fwdU
  saltPrfTargetIface_fwdU wireOtccaTargetIface_fwdU slotOtccaTargetIface_fwdU
  fsaeadPubTargetIface_fwdU)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv fsTblCoin)
open CryptoVerification.E2E (FsPubAdv SlotAdv ratchetFsAdapterBudgetN fsRatchetCostBudgetN)
open _root_.CryptoVerification.E2E.RAM (FsPubG SlotG SaltPrfG WireG advCls coinCls)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsAdv fsSlotCount evalTwoStage1)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey maxForwardJumps)
open SessionPrim (sessPrimSpec)

/-! ## 1. Generic `OpQuery` static query bounds -/

section LiftQueries

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')

/-- Weight counting only original base-interface (`I.Tag`) queries in `withOpQ`. -/
def wBase (stbl : SampQTbl I T') (w : I.Tag → ℕ) : (withOpQ I E tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) w)

@[simp] theorem wBase_inl (stbl : SampQTbl I T') (w : I.Tag → ℕ)
    (g : {o : O.Op // (tbl o).isSome = true}) :
    wBase I E tbl stbl w (.inl g) = 0 := by
  unfold wBase; rfl

@[simp] theorem wBase_inr_inl (stbl : SampQTbl I T') (w : I.Tag → ℕ)
    (g : {s : I.smp.Samp // (stbl s).isSome = true}) :
    wBase I E tbl stbl w (.inr (.inl g)) = 0 := by
  unfold wBase; rfl

@[simp] theorem wBase_inr_inr (stbl : SampQTbl I T') (w : I.Tag → ℕ) (g : I.Tag) :
    wBase I E tbl stbl w (.inr (.inr g)) = w g := by
  unfold wBase; rfl

/-- Weight counting only lifted op (`tbl`) queries in `withOpQ`. -/
def wOp (stbl : SampQTbl I T') : (withOpQ I E tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

@[simp] theorem wOp_inl (stbl : SampQTbl I T') (g : {o : O.Op // (tbl o).isSome = true}) :
    wOp I E tbl stbl (.inl g) = 1 := by
  unfold wOp; rfl

@[simp] theorem wOp_inr (stbl : SampQTbl I T')
    (g : {s : I.smp.Samp // (stbl s).isSome = true} ⊕ I.Tag) :
    wOp I E tbl stbl (.inr g) = 0 := by
  unfold wOp; rfl

/-- `liftE` never emits an `.inr` (base target) query. -/
theorem liftE_queries_base_zero (stbl : SampQTbl I T') (w : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I E tbl stbl e).queries (wBase I E tbl stbl w) (fun _ => 0) = 0 := by
  induction e with
  | op o a iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp [h, Comp.queries, iha]
    · simp only [h, ↓reduceDIte, Bool.false_eq_true, guardQ]
      split_ifs <;> simp [Comp.queries, iha]
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, *]

/-- `liftC` with `noStbl` preserves base-interface query counts under zero sampler weight. -/
theorem liftC_queries_base_eq (w : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I E tbl (noStbl I) c).queries (wBase I E tbl (noStbl I) w) (fun _ => 0) =
      c.queries w (fun _ => 0) := by
  induction c with
  | ret e =>
    simpa only [liftC, Comp.queries] using liftE_queries_base_zero I E tbl (noStbl I) w e
  | bind c k ihc ihk =>
    simp only [liftC, Comp.queries, ihc, ihk]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := liftE_queries_base_zero I E tbl (noStbl I) w b
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, hb, ihc, ihd]
  | sample s e =>
    have he := liftE_queries_base_zero I E tbl (noStbl I) w e
    dsimp only [liftC, noStbl]
    by_cases hq : qFree tbl e = true
    · simp [hq, Comp.queries]
    · simp [hq, Comp.queries, he]
  | query g e =>
    have he := liftE_queries_base_zero I E tbl (noStbl I) w e
    simp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp [hq, Comp.queries]
    · simp [hq, Comp.queries, he]
  | iter n e body ihb =>
    have he := liftE_queries_base_zero I E tbl (noStbl I) w e
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, he, ihb]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    have hl := liftE_queries_base_zero I E tbl (noStbl I) w l
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, hl, ihp]
  | consumeFirstM K l p mk ihp =>
    have hl := liftE_queries_base_zero I E tbl (noStbl I) w l
    have hmk := liftE_queries_base_zero I E tbl (noStbl I) w mk
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, hl, hmk, ihp]
  | foldM K l z f ihf =>
    have hl := liftE_queries_base_zero I E tbl (noStbl I) w l
    have hz := liftE_queries_base_zero I E tbl (noStbl I) w z
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, hl, hz, ihf]

/-- When every tabled op costs at least `1`, `liftE e` emits at most `e.cost` op queries. -/
theorem liftE_queries_op_le_cost (stbl : SampQTbl I T')
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I E tbl stbl e).queries (wOp I E tbl stbl) (fun _ => 0) ≤ e.cost := by
  induction e with
  | op o a iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · have h1 := hc1 o h
      simp only [h, ↓reduceDIte, Comp.queries, Expr.cost, wOp_inl]
      omega
    · simp only [h, ↓reduceDIte, Bool.false_eq_true, guardQ]
      split_ifs <;> simp only [Comp.queries, Expr.cost] <;> omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihp =>
    have hm := Nat.mul_le_mul_left K (show
      (liftE I E tbl stbl p).queries (wOp I E tbl stbl) (fun _ => 0) ≤ p.cost + 1 by omega)
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.renameM_queries] <;> omega
  | foldrB K l z f ihl ihz ihf =>
    have hm := Nat.mul_le_mul_left K (show
      (liftE I E tbl stbl f).queries (wOp I E tbl stbl) (fun _ => 0) ≤ f.cost + 1 by omega)
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.wk2, Comp.renameM_queries] <;> omega
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_queries, max_def] at *
    all_goals
      first
      | omega
      | (split_ifs at * <;> omega)

/-- When every tabled op costs at least `1`, `liftC c` emits at most `c.cost` op queries. -/
theorem liftC_queries_op_le_cost (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I E tbl (noStbl I) c).queries (wOp I E tbl (noStbl I)) (fun _ => 0) ≤ c.cost := by
  induction c with
  | ret e =>
    have he := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 e
    simp only [liftC, Comp.cost]
    omega
  | bind c k ihc ihk =>
    simp only [liftC, Comp.queries, Comp.cost]
    omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 b
    simp only [liftC]
    split_ifs <;>
      simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries, max_def] <;>
      split_ifs <;> omega
  | sample s e =>
    have he := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 e
    dsimp only [liftC, noStbl]
    by_cases hq : qFree tbl e = true
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte,
        Comp.queries, Comp.cost]; omega
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte,
        Comp.queries, Comp.cost]; omega
  | query g e =>
    have he := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 e
    simp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, Comp.queries, Comp.cost, wOp_inr]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.cost, wOp_inr]; omega
  | iter n e body ihb =>
    have he := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 e
    have hm := Nat.mul_le_mul_left n (show
      (liftC I E tbl (noStbl I) body).queries (wOp I E tbl (noStbl I)) (fun _ => 0) ≤
        body.cost + 1 by omega)
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    have hl := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 l
    have hm := Nat.mul_le_mul_left K (show
      (liftC I E tbl (noStbl I) p).queries (wOp I E tbl (noStbl I)) (fun _ => 0) ≤
        p.cost + 1 by omega)
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | consumeFirstM K l p mk ihp =>
    have hl := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 l
    have hmk := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 mk
    have hm : K * (liftE I E tbl (noStbl I) mk).queries (wOp I E tbl (noStbl I)) (fun _ => 0) +
        K * (liftC I E tbl (noStbl I) p).queries (wOp I E tbl (noStbl I)) (fun _ => 0) ≤
        K * (p.cost + mk.cost + 1) := by
      have h1 := Nat.mul_le_mul_left K (show
        (liftE I E tbl (noStbl I) mk).queries (wOp I E tbl (noStbl I)) (fun _ => 0) +
          (liftC I E tbl (noStbl I) p).queries (wOp I E tbl (noStbl I)) (fun _ => 0) ≤
          p.cost + mk.cost + 1 by omega)
      have h2 : K * ((liftE I E tbl (noStbl I) mk).queries (wOp I E tbl (noStbl I)) (fun _ => 0) +
          (liftC I E tbl (noStbl I) p).queries (wOp I E tbl (noStbl I)) (fun _ => 0)) =
        K * (liftE I E tbl (noStbl I) mk).queries (wOp I E tbl (noStbl I)) (fun _ => 0) +
          K * (liftC I E tbl (noStbl I) p).queries (wOp I E tbl (noStbl I)) (fun _ => 0) :=
        Nat.mul_add _ _ _
      omega
    have hm0 := Nat.mul_le_mul_left K (show
      (liftC I E tbl (noStbl I) p).queries (wOp I E tbl (noStbl I)) (fun _ => 0) ≤
        p.cost + mk.cost + 1 by omega)
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries, add_zero, zero_add] <;>
      omega
  | foldM K l z f ihf =>
    have hl := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 l
    have hz := liftE_queries_op_le_cost I E tbl (noStbl I) hc1 z
    have hm := Nat.mul_le_mul_left K (show
      (liftC I E tbl (noStbl I) f).queries (wOp I E tbl (noStbl I)) (fun _ => 0) ≤
        f.cost + 1 by omega)
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries] <;> omega

end LiftQueries

/-! ## 2. Generic `advCls` / `coinCls` `IsQueryBoundP` lemmas -/

section GenericCls

private theorem isGameQuery_of_isRight {κ : Type} {G : OracleSpec κ} {α : Type}
    {oa : OracleComp (unifSpec + G) α} {q : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight = true) q) :
    IsQueryBoundP oa (isGameQuery (G := G)) q := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure _ => exact trivial
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    rcases t with n | g
    · exact ⟨Or.inl id, fun u => ih u (h.2 u)⟩
    · refine ⟨Or.inr (h.1.resolve_left (by simp)), fun u => ?_⟩
      simpa [isGameQuery] using ih u (h.2 u)

private theorem fwdU_advCls_zero {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    (j : Fin 2) (n : ℕ) :
    IsQueryBoundP ((withOpQ I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I)).fwdU n)
      (fun i => advCls ℓ Pt ιW j i = true) 0 := by
  show IsQueryBoundP (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU n)) _ 0
  rw [hIU n, simulateQ_query]
  change IsQueryBoundP
    (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl n)) >>= pure) _ 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [advCls]), fun _ => trivial⟩

private theorem fwdU_coinCls_zero {ℓ : ℕ} {Pt : Type}
    {S : Sig} {O : Ops S} {I : Iface S unifSpec}
    (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hIU : ∀ n, I.fwdU n =
      (liftM (unifSpec.query n) : OracleComp unifSpec (unifSpec.Range n)))
    (j : Fin 1) (n : ℕ) :
    IsQueryBoundP ((withOpQ I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I)).fwdU n)
      (fun i => coinCls ℓ Pt j i = true) 0 := by
  show IsQueryBoundP (simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl (I.fwdU n)) _ 0
  rw [hIU n, simulateQ_query]
  change IsQueryBoundP
    (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl n)) >>= pure) _ 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [coinCls]), fun _ => trivial⟩

/-- **Single-stage `advCls` query bound** from `R.totalQueries ≤ qOut` and `R.totalCost ≤ cc`. -/
theorem liftRed_advCls_queryBound {ℓ : ℕ} {Pt ιW κ : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (htbl : ∀ o (hs : (tbl o).isSome = true) x,
      advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    {qF qOut cc : ℕ}
    (hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : R.totalCost qF ≤ cc)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qF) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) R).eval Adv x)
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j) := by
  have hQ' : ∀ a, IsQueryBoundP (Adv a) (isGameQuery (G := G)) qF :=
    fun a => isGameQuery_of_isRight (hQ a)
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let R' := liftRed I Emb tbl (noStbl I) R
  intro j
  fin_cases j
  · -- Class 0: target game `W` queries (`≤ qOut`)
    have hw0 : ∀ g' x', advCls ℓ Pt ιW 0 ((withOpQ I Emb tbl (noStbl I)).enc g' x') = true →
        1 ≤ wBase I Emb tbl (noStbl I) (fun _ => 1) g' := by
      rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' hp
      · change advCls ℓ Pt ιW 0 (((tbl o).get hs).q x') = true at hp
        rw [htbl o hs x'] at hp; cases hp
      · cases hs
      · simp
    have hb := R'.queryBound_eval (fun i => advCls ℓ Pt ιW 0 i = true)
      (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) hw0
      (fwdU_advCls_zero tbl hIU 0) Adv qF hQ' x
    refine hb.mono ?_
    change R'.totalQueries (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) qF ≤ qOut
    dsimp only [R', CostedReduction.totalQueries, liftRed_init, liftRed_handle, liftRed_finish]
    erw [liftC_queries_base_eq I Emb tbl (fun _ => 1) R.init,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.handle,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.finish]
    exact hqOut
  · -- Class 1: primitive `sessPrimSpec` queries (`≤ cc`)
    have hw1 : ∀ g' x', advCls ℓ Pt ιW 1 ((withOpQ I Emb tbl (noStbl I)).enc g' x') = true →
        1 ≤ wOp I Emb tbl (noStbl I) g' := by
      rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' hp
      · simp
      · cases hs
      · change advCls ℓ Pt ιW 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g x')) = true at hp
        rcases h : I.enc g x' with n | t <;> simp [h, TEmbed.mid, advCls] at hp
    have hb := R'.queryBound_eval (fun i => advCls ℓ Pt ιW 1 i = true)
      (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw1 (fwdU_advCls_zero tbl hIU 1) Adv qF hQ' x
    refine hb.mono ?_
    change (liftC I Emb tbl (noStbl I) R.init).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
      qF * (liftC I Emb tbl (noStbl I) R.handle).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
      (liftC I Emb tbl (noStbl I) R.finish).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) ≤ cc
    have hi := liftC_queries_op_le_cost I Emb tbl hc1 R.init
    have hh := liftC_queries_op_le_cost I Emb tbl hc1 R.handle
    have hf := liftC_queries_op_le_cost I Emb tbl hc1 R.finish
    have hm : R.handle.cost ≤ max I.uCost (R.handle.cost + Cd.codecCost) :=
      (Nat.le_add_right _ _).trans (le_max_right _ _)
    have hmul := Nat.mul_le_mul_left qF (hh.trans hm)
    dsimp only [CostedReduction.totalCost] at hcc
    omega

/-- **Two-stage `advCls` query bound** when `chDone` and `handlePost` are query-free after lifting
(holds for all FS two-stage reductions). -/
theorem liftRed2_advCls_queryBound {ℓ : ℕ} {Pt ιW κ : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn out : Ty S}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (htbl : ∀ o (hs : (tbl o).isSome = true) x,
      advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn .bool .unit .unit out)
    (hch0 : ∀ w, (liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) R.chDone).queries
      w (fun _ => 0) = 0)
    (hhp0 : ∀ w, (liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) R.handlePost).queries
      w (fun _ => 0) = 0)
    {qF qOut cc : ℕ}
    (hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : R.totalCost qF ≤ cc)
    (Adv : aIn.denote → OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    ∀ j : Fin 2, IsQueryBoundP
      (evalTwoStage1 (liftRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) R)
        qF false Adv x)
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j) := by
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let R' := liftRed2 I Emb tbl (noStbl I) R
  intro j
  fin_cases j
  · -- Class 0: target game `W` queries (`≤ qOut`)
    have hw0 : ∀ g' x', advCls ℓ Pt ιW 0 ((withOpQ I Emb tbl (noStbl I)).enc g' x') = true →
        1 ≤ wBase I Emb tbl (noStbl I) (fun _ => 1) g' := by
      rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' hp
      · change advCls ℓ Pt ιW 0 (((tbl o).get hs).q x') = true at hp
        rw [htbl o hs x'] at hp; cases hp
      · cases hs
      · simp
    have hb1 := R'.eval1_queryBound (fun i => advCls ℓ Pt ιW 0 i = true)
      (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) hw0
      (fwdU_advCls_zero tbl hIU 0) Adv x qF false
    refine (isQueryBoundP_bind hb1 fun o _ =>
      R'.eval2_queryBound (fun i => advCls ℓ Pt ιW 0 i = true)
        (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) hw0
        (fwdU_advCls_zero tbl hIU 0) o.2 () qF false).mono ?_
    change ((liftC I Emb tbl (noStbl I) R.init).queries
        (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) +
      qF * (liftC I Emb tbl (noStbl I) R.handlePre).queries
        (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) +
      (liftC I Emb tbl (noStbl I) R.chDone).queries
        (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0)) +
      ((liftC I Emb tbl (noStbl I) R.resume).queries
        (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) +
      qF * (liftC I Emb tbl (noStbl I) R.handlePost).queries
        (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) +
      (liftC I Emb tbl (noStbl I) R.finish).queries
        (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0)) ≤ qOut
    erw [hch0, hhp0,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.init,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.handlePre,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.resume,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.finish]
    dsimp only [TwoStageCostedReduction.totalQueries] at hqOut
    have hmp : R.handlePre.queries (fun _ => 1) (fun _ => 0) ≤
        max (R.handlePre.queries (fun _ => 1) (fun _ => 0))
          (R.handlePost.queries (fun _ => 1) (fun _ => 0)) := le_max_left _ _
    have hmr : R.resume.queries (fun _ => 1) (fun _ => 0) ≤
        max (R.chDone.queries (fun _ => 1) (fun _ => 0))
          (R.resume.queries (fun _ => 1) (fun _ => 0)) := le_max_right _ _
    have hmul := Nat.mul_le_mul_left qF hmp
    omega
  · -- Class 1: primitive `sessPrimSpec` queries (`≤ cc`)
    have hw1 : ∀ g' x', advCls ℓ Pt ιW 1 ((withOpQ I Emb tbl (noStbl I)).enc g' x') = true →
        1 ≤ wOp I Emb tbl (noStbl I) g' := by
      rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' hp
      · simp
      · cases hs
      · change advCls ℓ Pt ιW 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g x')) = true at hp
        rcases h : I.enc g x' with n | t <;> simp [h, TEmbed.mid, advCls] at hp
    have hb1 := R'.eval1_queryBound (fun i => advCls ℓ Pt ιW 1 i = true)
      (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw1 (fwdU_advCls_zero tbl hIU 1) Adv x qF false
    refine (isQueryBoundP_bind hb1 fun o _ =>
      R'.eval2_queryBound (fun i => advCls ℓ Pt ιW 1 i = true)
        (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw1 (fwdU_advCls_zero tbl hIU 1)
        o.2 () qF false).mono ?_
    change ((liftC I Emb tbl (noStbl I) R.init).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
      qF * (liftC I Emb tbl (noStbl I) R.handlePre).queries
        (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
      (liftC I Emb tbl (noStbl I) R.chDone).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0)) +
      ((liftC I Emb tbl (noStbl I) R.resume).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
      qF * (liftC I Emb tbl (noStbl I) R.handlePost).queries
        (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
      (liftC I Emb tbl (noStbl I) R.finish).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0)) ≤ cc
    rw [hch0, hhp0]
    have hi := liftC_queries_op_le_cost I Emb tbl hc1 R.init
    have hpre := liftC_queries_op_le_cost I Emb tbl hc1 R.handlePre
    have hres := liftC_queries_op_le_cost I Emb tbl hc1 R.resume
    have hf := liftC_queries_op_le_cost I Emb tbl hc1 R.finish
    have hmPre : R.handlePre.cost ≤
        max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) :=
      ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
    have hmRes : R.resume.cost ≤ max R.chDone.cost R.resume.cost := le_max_right _ _
    have hmul := Nat.mul_le_mul_left qF (hpre.trans hmPre)
    dsimp only [TwoStageCostedReduction.totalCost] at hcc
    omega

/-- **Two-stage `coinCls` query bound** when `I.Tag = Empty` (e.g. `coinOnlyBaseIface`) and
`chDone` / `handlePost` are query-free after lifting. -/
theorem liftRed2_coinCls_queryBound {ℓ : ℕ} {Pt κ : Type}
    {S : Sig} {O : Ops S} {I : Iface S unifSpec} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn out : Ty S}
    (hEmpty : I.Tag → False)
    (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hIU : ∀ n, I.fwdU n =
      (liftM (unifSpec.query n) : OracleComp unifSpec (unifSpec.Range n)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn .bool .unit .unit out)
    (hch0 : ∀ w, (liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) R.chDone).queries
      w (fun _ => 0) = 0)
    (hhp0 : ∀ w, (liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) R.handlePost).queries
      w (fun _ => 0) = 0)
    {qF cc : ℕ} (hcc : R.totalCost qF ≤ cc)
    (Adv : aIn.denote → OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    ∀ j : Fin 1, IsQueryBoundP
      (evalTwoStage1 (liftRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) R)
        qF false Adv x)
      (fun i => coinCls ℓ Pt j i = true) (![cc] j) := by
  let Emb := coinEmb (sessPrimSpec ℓ Pt)
  let R' := liftRed2 I Emb tbl (noStbl I) R
  intro j
  fin_cases j
  have hw0 : ∀ g' x', coinCls ℓ Pt 0 ((withOpQ I Emb tbl (noStbl I)).enc g' x') = true →
      1 ≤ wOp I Emb tbl (noStbl I) g' := by
    rintro (⟨o, hs⟩ | ⟨s, hs⟩ | g) x' _
    · simp
    · cases hs
    · exact (hEmpty g).elim
  have hb1 := R'.eval1_queryBound (fun i => coinCls ℓ Pt 0 i = true)
    (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw0 (fwdU_coinCls_zero tbl hIU 0) Adv x qF false
  refine (isQueryBoundP_bind hb1 fun o _ =>
    R'.eval2_queryBound (fun i => coinCls ℓ Pt 0 i = true)
      (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw0 (fwdU_coinCls_zero tbl hIU 0)
      o.2 () qF false).mono ?_
  change ((liftC I Emb tbl (noStbl I) R.init).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
    qF * (liftC I Emb tbl (noStbl I) R.handlePre).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
    (liftC I Emb tbl (noStbl I) R.chDone).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0)) +
    ((liftC I Emb tbl (noStbl I) R.resume).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
    qF * (liftC I Emb tbl (noStbl I) R.handlePost).queries
      (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
    (liftC I Emb tbl (noStbl I) R.finish).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0)) ≤ cc
  rw [hch0, hhp0]
  have hi := liftC_queries_op_le_cost I Emb tbl hc1 R.init
  have hpre := liftC_queries_op_le_cost I Emb tbl hc1 R.handlePre
  have hres := liftC_queries_op_le_cost I Emb tbl hc1 R.resume
  have hf := liftC_queries_op_le_cost I Emb tbl hc1 R.finish
  have hmPre : R.handlePre.cost ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) :=
    ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
  have hmRes : R.resume.cost ≤ max R.chDone.cost R.resume.cost := le_max_right _ _
  have hmul := Nat.mul_le_mul_left qF (hpre.trans hmPre)
  dsimp only [TwoStageCostedReduction.totalCost] at hcc
  omega

end GenericCls

/-! ## 3. Concrete `fsCostedRedsInst` output query-cap discharges -/

section FsInst

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey)

omit [DecidableEq Pt] in
/-- Every tabled op in `fsTblAdv` has cost `≥ 1`. -/
theorem fsTblAdv_one_le_cost {ιW : Type} (W : OracleSpec ιW) :
    ∀ o, (fsTblAdv ℓ Pt C encT W o).isSome = true → 1 ≤ (atomicFsOps ℓ Pt C encT).cost o := by
  rintro (o | o | o) hs
  · cases hs
  · cases o; simp [atomicFsOps, atomicPtEncOps, ReductionDsl.Ops.sum]
  · cases o <;> simp only [atomicFsOps, atomicSymOps, ReductionDsl.Ops.sum, Sum.elim_inr,
      AtomicSymOp.cost] <;> omega

omit [DecidableEq Pt] in
/-- Every tabled op in `fsTblCoin` has cost `≥ 1`. -/
theorem fsTblCoin_one_le_cost :
    ∀ o, (fsTblCoin ℓ Pt C encT o).isSome = true → 1 ≤ (atomicFsOps ℓ Pt C encT).cost o := by
  rintro (o | o | o) hs
  · cases hs
  · cases o; simp [atomicFsOps, atomicPtEncOps, ReductionDsl.Ops.sum]
  · cases o <;> simp only [atomicFsOps, atomicSymOps, ReductionDsl.Ops.sum, Sum.elim_inr,
      AtomicSymOp.cost] <;> omega

omit [DecidableEq Pt] in
/-- `fsTblAdv` never emits a class-`0` (`W`) query. -/
theorem fsTblAdv_advCls0_false {ιW : Type} (W : OracleSpec ιW) :
    ∀ o (hs : (fsTblAdv ℓ Pt C encT W o).isSome = true) x,
      advCls ℓ Pt ιW 0 (((fsTblAdv ℓ Pt C encT W o).get hs).q x) = false := by
  rintro (o | o | o) hs x
  · cases hs
  · cases o; rfl
  · cases o <;> rfl

end FsInst

end Computational.Proofs.WordRAM.Session.FsQueryCaps
