/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.ISA -- proof-setup: allow-public-import
public import Computational.Specifications.MainSecurity.RAMAdversaryNative

/-!
# Compositional WordRAMVM Transducer Semantics & Bank-0 Coroutines

**Checked by Lean (0-TCB).** Shared semantic core for `WordRAMVM.Soundness1` and `WordRAMVM.FunVM`:
1. Shallow 1-stage and 2-stage transducer semantics (`transducer1Impl`, `runTransducer1`,
   `splitBurst`, `QueryCostWithin`, `PausedAdv`, `runStage1Loop`, `runTransducer2Stage1`,
   `runTransducer2Stage2`) and `CoupledOnAns` lifting.
2. Operational VM + Bank-0 coroutine semantics (`Bank0YieldOp`, `AdvCursor`, `VMCoroResult`,
   `setYieldRegs`, `vmRunWithAdv`, `ValUnpacked`, `Bank0CoroRefines`).
3. Burst-splitting and `CoupledOnAns` combinators (`simulateQ_transducer1Impl_eq_splitBurst`,
   `runStage1Loop_eq_splitBurst`, `queryCostWithin_splitBurst`, `CoupledOnAns.*`).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits ShortAnsAt eqOnAnsAt packBits supportAnsAt unpackWords
  writeWords)
open Computational.Proofs.WordRAMVM.ISA (VMProg VMState vmRun)

namespace Computational.Proofs.WordRAMVM.Stdlib.Transducer

public section

/-! ## 1. Coupling, shallow transducer semantics, and split-aware query cost -/

/-- Lift uniform coin queries into `unifSpec + W`. -/
@[expose] def liftCoins {ιW : Type} (W : OracleSpec ιW) :
    QueryImpl unifSpec (OracleComp (unifSpec + W)) :=
  QueryImpl.mk fun u => query (spec := unifSpec + W) (.inl u)

/-- Joint `eqOnAnsAt`-coupling establishing `R` on every `supportAnsAt`-reachable pair. -/
@[expose] def CoupledOnAns {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) {α β : Type}
    (m₁ : OracleComp (unifSpec + W) α) (m₂ : OracleComp (unifSpec + W) β)
    (R : α → β → Prop) : Prop :=
  ∃ c : OracleComp (unifSpec + W) (α × β),
    eqOnAnsAt (spec := W) ansB m₁ (Prod.fst <$> c) ∧
    eqOnAnsAt (spec := W) ansB m₂ (Prod.snd <$> c) ∧
    ∀ p ∈ supportAnsAt (spec := W) ansB c, R p.1 p.2

/-- Single-stage stateful `QueryImpl` forwarding coins and answering `G` via `handle`. -/
@[expose] def transducer1Impl {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {St : Type}
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St)) :
    QueryImpl (unifSpec + G) (StateT St (OracleComp (unifSpec + W))) :=
  QueryImpl.mk fun
  | .inl u => StateT.lift (query (spec := unifSpec + W) (.inl u))
  | .inr q => fun s => handle s q

/-- Shallow 1-stage transducer computation (`init`, `simulateQ` with `handle`, `finish`). -/
@[expose] def runTransducer1 {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In Out OutA St : Type}
    (init : In → OracleComp (unifSpec + W) St)
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (finish : St → OutA → OracleComp (unifSpec + W) Out)
    (oa : OracleComp (unifSpec + G) OutA) (x : In) : OracleComp (unifSpec + W) Out := do
  let st₀ ← init x
  let (aOut, st₁) ← (simulateQ (transducer1Impl handle) oa).run st₀
  finish st₁ aOut

/-- Outcome of splitting an `OracleComp (unifSpec + G) OutA` at its first game query or halt. -/
inductive CompYield {ιG : Type} (G : OracleSpec ιG) (OutA : Type) where
  | halt (aOut : OutA)
  | query (q : G.Domain) (k : G.Range q → OracleComp (unifSpec + G) OutA)

/-- Pure-coin prefix of `oa` up to its first `G` query or `pure` halt. -/
@[expose] def splitBurst {ιG : Type} {G : OracleSpec ιG} {OutA : Type} :
    OracleComp (unifSpec + G) OutA → OracleComp unifSpec (CompYield G OutA)
  | .pure aOut => pure (.halt aOut)
  | .queryBind (.inl u) k => (query (spec := unifSpec) u) >>= fun v => splitBurst (k v)
  | .queryBind (.inr q) k => pure (.query q k)

/-- Split-aware per-query cost bound along every `ShortAnsAt`-valid execution path of `oa`. -/
@[expose] def QueryCostWithin {ιG : Type} {G : OracleSpec ιG} {OutA : Type}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansBG : G.Domain → Nat) (cost : G.Domain → Nat) :
    OracleComp (unifSpec + G) OutA → Nat → Nat → Prop
  | .pure _, _, _ => True
  | .queryBind (.inl _) k, qMax, budget => ∀ v, QueryCostWithin ansBG cost (k v) qMax budget
  | .queryBind (.inr q) k, qMax, budget =>
      1 ≤ qMax ∧ cost q ≤ budget ∧
      ∀ a, ShortAnsAt G ansBG q a → QueryCostWithin ansBG cost (k a) (qMax - 1) (budget - cost q)

/-- Adversary state captured when a 2-stage reduction pauses. -/
inductive PausedAdv {ιG : Type} (G : OracleSpec ιG) (OutA : Type) where
  | halted
  | paused (q : G.Domain) (k : G.Range q → OracleComp (unifSpec + G) OutA)

/-- Shallow Stage-1 loop running `oa` under `handle1` until pause or halt (`earlyPause`). -/
@[expose] def runStage1Loop {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {OutA Ch St : Type}
    (handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St)))
    (earlyPause : St → OutA → OracleComp (unifSpec + W) (Ch × St)) :
    OracleComp (unifSpec + G) OutA → St → OracleComp (unifSpec + W) (Ch × (St × PausedAdv G OutA))
  | .pure aOut, s => do let (ch, s') ← earlyPause s aOut; pure (ch, (s', .halted))
  | .queryBind (.inl u) k, s => (query (spec := unifSpec + W) (.inl u)) >>= fun v =>
      runStage1Loop handle1 earlyPause (k v) s
  | .queryBind (.inr q) k, s => do
      match ← handle1 s q with
      | .inl (ans, s') => runStage1Loop handle1 earlyPause (k ans) s'
      | .inr (ch, s') => pure (ch, (s', .paused q k))

/-- Shallow Stage-1 transducer (`choose` for `TargetRAMWithin2`). -/
@[expose] def runTransducer2Stage1 {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ OutA Ch St : Type}
    (init : In₁ → OracleComp (unifSpec + W) St)
    (handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St)))
    (earlyPause : St → OutA → OracleComp (unifSpec + W) (Ch × St))
    (oa : OracleComp (unifSpec + G) OutA) (x₁ : In₁) :
    OracleComp (unifSpec + W) (Ch × (St × PausedAdv G OutA)) := do
  let s₀ ← init x₁; runStage1Loop handle1 earlyPause oa s₀

/-- Shallow Stage-2 transducer (`find` for `TargetRAMWithin2`). -/
@[expose] def runTransducer2Stage2 {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {OutA In₂ Out St : Type}
    (resume : (q : G.Domain) → St → In₂ → OracleComp (unifSpec + W) (G.Range q × St))
    (handle2 : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (finish : St → OutA → OracleComp (unifSpec + W) Out)
    (earlyFinish : St → In₂ → OracleComp (unifSpec + W) Out)
    (pst : St × PausedAdv G OutA) (x₂ : In₂) : OracleComp (unifSpec + W) Out :=
  match pst.2 with
  | .halted => earlyFinish pst.1 x₂
  | .paused q k => do
      let (ans, s₁) ← resume q pst.1 x₂
      let (aOut, s₂) ← (simulateQ (transducer1Impl handle2) (k ans)).run s₁
      finish s₂ aOut

/-! ## 2. Operational VM + Bank-0 adversary coroutine semantics -/

/-- One yield returned by a Bank-0 adversary burst between `yieldAdv` boundaries. -/
inductive Bank0YieldOp (AdvSt : Type) where
  | query (siteId qPtr qLen outPtr : Nat) (bank0 : Nat → Nat)
      (resume : (Nat → Nat) → Nat → Option AdvSt)
  | halt (aOutPtr aOutLen : Nat) (bank0 : Nat → Nat)

/-- Live cursor of the Bank-0 adversary across `yieldAdv` / `stop .pause` boundaries. -/
inductive AdvCursor (AdvSt : Type) where
  | ready (aSt : AdvSt)
  | awaitingAns (resume : (Nat → Nat) → Nat → Option AdvSt)
  | halted

/-- Outcome of running a VM coroutine coupled with a Bank-0 adversary. -/
inductive VMCoroResult (AdvSt : Type) where
  | halted (st : VMState) (ptr len : Nat) (cur : AdvCursor AdvSt)
  | paused (st : VMState) (ptr len : Nat) (cur : AdvCursor AdvSt)

/-- Install Bank-0 yield slots `(site, qPtr, qLen, outPtr, outLen)` and updated `bank0`. -/
@[expose] def setYieldRegs (st : VMState) (site qPtr qLen outPtr outLen : Nat)
    (bank0' : Nat → Nat) : VMState :=
  let s4 := ((((st.setReg 0 site).setReg 1 qPtr).setReg 2 qLen).setReg 3 outPtr).setReg 4 outLen
  { s4 with bank0 := bank0', advSite := site, qPtr := qPtr, qLen := qLen,
            outPtr := outPtr, outLen := outLen }

/-- Operational execution of `VMProg` coupled with a Bank-0 adversary `burst` stepper. -/
@[expose] def vmRunWithAdv {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {AdvSt : Type} (w : Nat) (prog : VMProg)
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))) :
    Nat → Nat → VMState → AdvCursor AdvSt →
    OracleComp (unifSpec + W) (Option (VMCoroResult AdvSt))
  | 0, _, _, _ => pure none
  | yieldFuel + 1, stepFuel, st, cur => do
      match ← vmRun (W := W) w prog stepFuel st with
      | none | some (.running _) => pure none
      | some (.halted st' ptr len) => pure (some (.halted st' ptr len cur))
      | some (.paused st' ptr len) => pure (some (.paused st' ptr len cur))
      | some (.yielded stY) =>
          let nextASt? := match cur with
            | .ready aSt => some aSt
            | .awaitingAns res => res stY.bank0 stY.outLen
            | .halted => none
          match nextASt? with
          | none => pure none
          | some aSt =>
              match ← simulateQ (liftCoins W) (burst aSt) with
              | none => pure none
              | some (.query site qPtr qLen outPtr b0 res) =>
                  vmRunWithAdv w prog burst yieldFuel (stepFuel - (stY.steps - st.steps))
                    (setYieldRegs stY site qPtr qLen outPtr 0 b0) (.awaitingAns res)
              | some (.halt aPtr aLen b0) =>
                  vmRunWithAdv w prog burst yieldFuel (stepFuel - (stY.steps - st.steps))
                    (setYieldRegs stY 0 aPtr aLen 0 0 b0) .halted

/-- Memory slice `[ptr, ptr + wordsFor w len)` unpacks to `BitCodec.encode x` with `len = length`. -/
@[expose] def ValUnpacked {α : Type} [BitCodec α] (w : Nat) (mem : Nat → Nat)
    (ptr len : Nat) (x : α) : Prop :=
  len = (BitCodec.encode x).length ∧ unpackWords w mem ptr len = BitCodec.encode x

/-- Witnessed coupling between a Bank-0 `burst` stepper and `oa` over at most `qMax` queries. -/
@[expose] def Bank0CoroRefines {ιG : Type} {G : OracleSpec ιG} {OutA AdvSt : Type}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] [BitCodec OutA]
    (w : Nat) (ansBG : G.Domain → Nat)
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))) :
    Nat → AdvSt → OracleComp (unifSpec + G) OutA → Prop
  | qMax, aSt, oa =>
      ∃ cw : OracleComp unifSpec (Option (Bank0YieldOp AdvSt) × CompYield G OutA),
        burst aSt = Prod.fst <$> cw ∧ splitBurst oa = Prod.snd <$> cw ∧
        ∀ p ∈ support cw, match p.2 with
          | .halt aOut => ∃ aPtr aLen b0, p.1 = some (.halt aPtr aLen b0) ∧
              ValUnpacked w b0 aPtr aLen aOut ∧ Fits w (aLen + (w - 1))
          | .query q kq => match qMax with
              | 0 => False
              | q' + 1 => ∃ site qPtr qLen outPtr b0 res,
                  p.1 = some (.query site qPtr qLen outPtr b0 res) ∧ site ≠ 0 ∧
                  ValUnpacked w b0 qPtr qLen q ∧ Fits w (qLen + (w - 1)) ∧
                  ∀ a : G.Range q, ShortAnsAt G ansBG q a →
                    let ansBits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
                    ∃ aSt', res (writeWords b0 outPtr (packBits w ansBits)) ansBits.length = some aSt' ∧
                      Bank0CoroRefines w ansBG burst q' aSt' (kq a)

end

/-! ## 3. Core burst-splitting & `CoupledOnAns` combinators -/

section Core

public theorem simulateQ_transducer1Impl_eq_splitBurst {ιG ιW : Type}
    {G : OracleSpec ιG} {W : OracleSpec ιW} {OutA St : Type}
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (oa : OracleComp (unifSpec + G) OutA) (s : St) :
    (simulateQ (transducer1Impl handle) oa).run s =
      ((simulateQ (liftCoins W) (splitBurst oa)) >>= fun y => match y with
        | .halt aOut => pure (aOut, s)
        | .query q kq => do
            let (ans, s') ← handle s q
            (simulateQ (transducer1Impl handle) (kq ans)).run s') := by
  induction oa with
  | pure aOut => simp [splitBurst]
  | queryBind t k ih =>
      have hq : OracleComp.queryBind t k = (liftM (OracleSpec.query t) : OracleComp (unifSpec + G) _) >>= k := rfl
      rcases t with u | q
      · conv_lhs => rw [hq, simulateQ_bind, simulateQ_query]
        simp [transducer1Impl, StateT.run_bind, StateT.run_lift, splitBurst, simulateQ_bind,
          simulateQ_query, liftCoins, bind_assoc]
        exact OracleComp.bind_congr' rfl fun v => ih v
      · conv_lhs => rw [hq, simulateQ_bind, simulateQ_query]
        simp [transducer1Impl, StateT.run_bind, splitBurst, simulateQ_pure, pure_bind]
        exact OracleComp.bind_congr' rfl fun _ => rfl

public theorem runStage1Loop_eq_splitBurst {ιG ιW : Type}
    {G : OracleSpec ιG} {W : OracleSpec ιW} {OutA Ch St : Type}
    (handle1 : St → (q : G.Domain) → OracleComp (unifSpec + W) (Sum (G.Range q × St) (Ch × St)))
    (earlyPause : St → OutA → OracleComp (unifSpec + W) (Ch × St))
    (oa : OracleComp (unifSpec + G) OutA) (s : St) :
    runStage1Loop handle1 earlyPause oa s =
      ((simulateQ (liftCoins W) (splitBurst oa)) >>= fun y => match y with
        | .halt aOut => do let (ch, s') ← earlyPause s aOut; pure (ch, (s', .halted))
        | .query q kq => do
            match ← handle1 s q with
            | .inl (ans, s') => runStage1Loop handle1 earlyPause (kq ans) s'
            | .inr (ch, s') => pure (ch, (s', .paused q kq))) := by
  induction oa with
  | pure aOut => simp [runStage1Loop, splitBurst]
  | queryBind t k ih =>
      rcases t with u | q
      · simp [runStage1Loop, splitBurst, simulateQ_bind, simulateQ_query, liftCoins, bind_assoc]
        exact OracleComp.bind_congr' rfl fun v => by simpa [map_eq_bind_pure_comp, liftCoins] using ih v
      · simp only [runStage1Loop, splitBurst, simulateQ_pure, pure_bind]; rfl

public theorem queryCostWithin_splitBurst {ιG : Type} {G : OracleSpec ιG} {OutA : Type}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBG : G.Domain → Nat} {cost : G.Domain → Nat}
    {oa : OracleComp (unifSpec + G) OutA} {qMax budget : Nat}
    (h : QueryCostWithin ansBG cost oa qMax budget) :
    ∀ y ∈ support (splitBurst oa), match y with
      | .halt _ => True
      | .query q kq => 1 ≤ qMax ∧ cost q ≤ budget ∧
          ∀ a, ShortAnsAt G ansBG q a → QueryCostWithin ansBG cost (kq a) (qMax - 1) (budget - cost q) := by
  induction oa with
  | pure aOut => intro y hy; simp [splitBurst] at hy; subst hy; trivial
  | queryBind t k ih =>
      rcases t with u | q
      · intro y hy; simp only [splitBurst, mem_support_bind_iff] at hy
        rcases hy with ⟨v, _, hy⟩; exact ih v (h v) y hy
      · intro y hy; simp [splitBurst] at hy; subst hy; exact h

variable {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

private theorem eqOnAnsAt_bind {ansB : W.Domain → Nat} {α β : Type}
    {m₁ m₂ : OracleComp (unifSpec + W) α} {f₁ f₂ : α → OracleComp (unifSpec + W) β}
    (hm : eqOnAnsAt (spec := W) ansB m₁ m₂)
    (hf : ∀ a ∈ supportAnsAt (spec := W) ansB m₁, eqOnAnsAt (spec := W) ansB (f₁ a) (f₂ a)) :
    eqOnAnsAt (spec := W) ansB (m₁ >>= f₁) (m₂ >>= f₂) := by
  simp only [eqOnAnsAt, simulateQ_bind] at hm ⊢
  rw [hm]; refine OracleComp.bind_congr_of_forall_mem_support _ fun a ha => ?_
  exact hf a (by simp only [supportAnsAt]; rw [hm]; exact ha)

private theorem eqOnAnsAt_fmap {ansB : W.Domain → Nat} {α β : Type} (f : α → β)
    {m₁ m₂ : OracleComp (unifSpec + W) α} (h : eqOnAnsAt (spec := W) ansB m₁ m₂) :
    eqOnAnsAt (spec := W) ansB (f <$> m₁) (f <$> m₂) := by
  simpa [map_eq_bind_pure_comp] using eqOnAnsAt_bind h fun _ _ => rfl

private theorem mem_support_of_mem_supportAnsAt {ansB : W.Domain → Nat} {α : Type}
    {m : OracleComp (unifSpec + W) α} {a : α} (h : a ∈ supportAnsAt (spec := W) ansB m) :
    a ∈ support m := by
  induction m with
  | pure x => simp [supportAnsAt] at h; simp [h]
  | queryBind t k ih =>
      have hq : OracleComp.queryBind t k = (liftM (OracleSpec.query t) : OracleComp (unifSpec + W) _) >>= k := rfl
      simp only [supportAnsAt] at h
      rw [hq, simulateQ_bind, mem_support_bind_iff] at h
      rcases h with ⟨v, _, hk⟩
      rw [hq, mem_support_bind_iff]; exact ⟨v, by simp, ih v hk⟩

private theorem mem_supportAnsAt_bind {ansB : W.Domain → Nat} {α β : Type}
    {m : OracleComp (unifSpec + W) α} {f : α → OracleComp (unifSpec + W) β} {b : β}
    (h : b ∈ supportAnsAt (spec := W) ansB (m >>= f)) :
    ∃ a ∈ supportAnsAt (spec := W) ansB m, b ∈ supportAnsAt (spec := W) ansB (f a) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at h; exact h

public theorem CoupledOnAns.pure {ansB : W.Domain → Nat} {α β : Type} {a : α} {b : β} {R : α → β → Prop}
    (h : R a b) : CoupledOnAns (W := W) ansB (Pure.pure a) (Pure.pure b) R :=
  ⟨Pure.pure (a, b), by simp [eqOnAnsAt], by simp [eqOnAnsAt], fun p hp => by
    have := mem_support_of_mem_supportAnsAt hp; simp at this; subst this; exact h⟩

public theorem CoupledOnAns.congr_left {ansB : W.Domain → Nat} {α β : Type}
    {m₁ m₁' : OracleComp (unifSpec + W) α} {m₂ : OracleComp (unifSpec + W) β} {R : α → β → Prop}
    (heq : eqOnAnsAt (spec := W) ansB m₁ m₁') (h : CoupledOnAns (W := W) ansB m₁' m₂ R) :
    CoupledOnAns (W := W) ansB m₁ m₂ R := by
  rcases h with ⟨c, h1, h2, hR⟩; exact ⟨c, heq.trans h1, h2, hR⟩

public theorem CoupledOnAns.congr_right {ansB : W.Domain → Nat} {α β : Type}
    {m₁ : OracleComp (unifSpec + W) α} {m₂ m₂' : OracleComp (unifSpec + W) β} {R : α → β → Prop}
    (heq : eqOnAnsAt (spec := W) ansB m₂ m₂') (h : CoupledOnAns (W := W) ansB m₁ m₂' R) :
    CoupledOnAns (W := W) ansB m₁ m₂ R := by
  rcases h with ⟨c, h1, h2, hR⟩; exact ⟨c, h1, heq.trans h2, hR⟩

public theorem CoupledOnAns.weaken {ansB : W.Domain → Nat} {α β : Type}
    {m₁ : OracleComp (unifSpec + W) α} {m₂ : OracleComp (unifSpec + W) β} {R S : α → β → Prop}
    (h : CoupledOnAns (W := W) ansB m₁ m₂ R) (hRS : ∀ a b, R a b → S a b) :
    CoupledOnAns (W := W) ansB m₁ m₂ S := by
  rcases h with ⟨c, h1, h2, hR⟩; exact ⟨c, h1, h2, fun p hp => hRS p.1 p.2 (hR p hp)⟩

public theorem CoupledOnAns.bind {ansB : W.Domain → Nat} {α₁ β₁ α₂ β₂ : Type}
    {m₁ : OracleComp (unifSpec + W) α₁} {m₂ : OracleComp (unifSpec + W) β₁}
    {f₁ : α₁ → OracleComp (unifSpec + W) α₂} {f₂ : β₁ → OracleComp (unifSpec + W) β₂}
    {R : α₁ → β₁ → Prop} {S : α₂ → β₂ → Prop}
    (hm : CoupledOnAns (W := W) ansB m₁ m₂ R)
    (hf : ∀ a b, R a b → CoupledOnAns (W := W) ansB (f₁ a) (f₂ b) S) :
    CoupledOnAns (W := W) ansB (m₁ >>= f₁) (m₂ >>= f₂) S := by
  classical
  rcases hm with ⟨c, h1, h2, hR⟩
  let g : α₁ × β₁ → OracleComp (unifSpec + W) (α₂ × β₂) := fun p =>
    if h : R p.1 p.2 then (hf p.1 p.2 h).choose else (Prod.mk <$> f₁ p.1 <*> f₂ p.2)
  refine ⟨c >>= g, ?_, ?_, ?_⟩
  · have hm1 : eqOnAnsAt (spec := W) ansB (m₁ >>= f₁) (c >>= fun p => f₁ p.1) := by
      simpa [map_eq_bind_pure_comp, bind_assoc] using eqOnAnsAt_bind h1 (fun _ _ => rfl)
    refine hm1.trans ?_
    rw [map_eq_bind_pure_comp, bind_assoc]
    refine eqOnAnsAt_bind (m₁ := c) (m₂ := c) rfl fun p hp => ?_
    have hpR : R p.1 p.2 := hR p hp
    simpa [g, hpR, map_eq_bind_pure_comp] using (hf p.1 p.2 hpR).choose_spec.1
  · have hm2 : eqOnAnsAt (spec := W) ansB (m₂ >>= f₂) (c >>= fun p => f₂ p.2) := by
      simpa [map_eq_bind_pure_comp, bind_assoc] using eqOnAnsAt_bind h2 (fun _ _ => rfl)
    refine hm2.trans ?_
    rw [map_eq_bind_pure_comp, bind_assoc]
    refine eqOnAnsAt_bind (m₁ := c) (m₂ := c) rfl fun p hp => ?_
    have hpR : R p.1 p.2 := hR p hp
    simpa [g, hpR, map_eq_bind_pure_comp] using (hf p.1 p.2 hpR).choose_spec.2.1
  · intro q hq; rcases mem_supportAnsAt_bind hq with ⟨p, hp, hq'⟩
    have hpR : R p.1 p.2 := hR p hp
    simp only [g, hpR, ↓reduceDIte] at hq'; exact (hf p.1 p.2 hpR).choose_spec.2.2 q hq'

public theorem CoupledOnAns.eqOnAnsAt_map {ansB : W.Domain → Nat} {α β γ : Type}
    {m₁ : OracleComp (unifSpec + W) α} {m₂ : OracleComp (unifSpec + W) β} {R : α → β → Prop}
    {f : α → γ} {g : β → γ} (h : CoupledOnAns (W := W) ansB m₁ m₂ R)
    (hfg : ∀ a b, R a b → f a = g b) :
    eqOnAnsAt (spec := W) ansB (f <$> m₁) (g <$> m₂) := by
  rcases h with ⟨c, h1, h2, hR⟩
  have h1' := eqOnAnsAt_fmap f h1; have h2' := eqOnAnsAt_fmap g h2
  rw [Functor.map_map] at h1' h2'
  refine h1'.trans (Eq.trans ?_ h2'.symm)
  simp only [map_eq_bind_pure_comp, simulateQ_bind]
  exact OracleComp.bind_congr_of_forall_mem_support _ fun p hp => by simp [hfg p.1 p.2 (hR p hp)]

end Core

end Computational.Proofs.WordRAMVM.Stdlib.Transducer
