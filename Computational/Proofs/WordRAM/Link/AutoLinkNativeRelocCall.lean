/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics

/-!
# Shared Relocated-Call CPS Fold & Instruction-Bit Engine (`AutoLinkNativeRelocCall`)

Untrusted proof-compression engine unifying the duplicated relocated-call phase execution and
instruction-bit proofs across `BankedChainStep`, `RelocCallUnit2`, and `BankedChainStages`:

1. **`RelocCallStepGen` & `relocCall_exec_fold_gen`**: single strong-induction CPS + query-bounded
   phase coupling engine parameterized over step offset (`callOff`/`callOff2`), step cost (`3`/`2`),
   step classifier, dispatch-return executor, and query-budget state `QSt` (`ℕ` for `foldQB` in
   `BankedChainStep` and `RelocCallUnit2`; `ℕ × ℕ × ℕ` with `SplitQWithin` for `foldSplitQB` in
   `BankedChainStages`).
2. **`relocCallUnit_instrSum_gen`**: single `< immCapC` instruction-bit bound unifying
   `BankedChainStages.relocCallUnit_instrSum_le_len_immCapC` and
   `RelocCallUnit2.relocCallUnit2_instrSum_le_len_immCapC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep
  ShortAnsAt ansBudgetSum natFieldBits packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost
  ramProgramBits ramRunHaltsAt ramStep ramStepWithin restrictAnsAt specAnsAt supportAnsAt
  unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (binTreeAux binTreeAux_length_le liftPred
  natFieldBits_le_of_lt_pow ramExec ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits fR fR_injective linkRegs
  packBits_mem_lt ramDataFits_ramStep regALen regAOut regAPtr regOutLen regRetIdx regTmp1 regZero
  sysReg sysReg_ne sysReg_ne_fR unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispFuel
  advDispFuel_le_of_lt_pow advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Link.TransducerCompose (RelocCallStepOutcome callOff
  compileCallHStubsAux compileCallHStubsAux_length compileCallQStubsAux
  compileCallQStubsAux_length shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (InstrSmallC ProgSmallC foldSub immCapC
  rChain ramInstrBits_le_of_instrSmallC ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain)

/-! ## §1. Unified Step Outcome & CPS + Query-Bounded Phase Engine -/

section FoldGen

/-- Parameterized single-step outcome for `relocCallUnit` (`stepOff := callOff p₀`, `stepCost := 3`)
and `relocCallUnit2` (`stepOff := callOff2 p₀`, `stepCost := 2`). -/
inductive RelocCallStepGen {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (w T₀ Q₀ Sp₀ : ℕ) (ansBudget₀ : G.Domain → ℕ)
    (bankBase bankSize maxTime_L basePC qCallPC exitPC : ℕ)
    (stepOff : ℕ → ℕ) (stepCost : ℕ)
    (p₀ : RAMProgram r₀) (p : RAMProgram (linkRegs r_R r_A))
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (fuel : ℕ) (c₀ : RAMCfg r₀) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop where
  | detStep (c₀' : RAMCfg r₀) :
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
      ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' →
      c₀'.time = c₀.time + 1 →
      c₀'.queries = c₀.queries →
      (c_L.time + stepCost ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = basePC + stepOff c₀'.pc ∧
          (∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = c₀'.data.regs i) ∧
          (∀ rg : Fin (linkRegs r_R r_A), rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (emb i)) →
            c_L'.data.regs rg = c_L.data.regs rg) ∧
          (∀ u < bankSize, c_L'.data.mem (bankBase + u) = c₀'.data.mem u) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_L'.data.mem addr = c_L.data.mem addr) ∧
          c_L'.time ≤ c_L.time + stepCost ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize)) →
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L
  | randStep (d s : Fin r₀) (c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀) :
      p₀[c₀.pc]? = some (.rand d s) →
      c₀.time + 1 ≤ T₀ →
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
        ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c₀.data.regs s + 1))) >>= fun v =>
          pure (.next (c₀_next v))) →
      (∀ v, ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀
        (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel (c₀_next v)) →
      (∀ v, (c₀_next v).time = c₀.time + 1 ∧ (c₀_next v).queries = c₀.queries ∧
        (c₀_next v).data.mem = c₀.data.mem) →
      (c_L.time + 1 ≤ maxTime_L →
        ∃ c_L_next : Fin (c₀.data.regs s + 1) → RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L =
            ((OracleSpec.query (spec := unifSpec + W) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + W) (Fin (c₀.data.regs s + 1))) >>= fun v =>
              ramExec (spec := W) w p maxTime_L (c_L_next v)) ∧
          ∀ v, (c_L_next v).pc = basePC + stepOff (c₀_next v).pc ∧
            (∀ i : Fin r₀, (c_L_next v).data.regs (fR (emb i)) = (c₀_next v).data.regs i) ∧
            (∀ rg : Fin (linkRegs r_R r_A), (∀ i : Fin r₀, rg ≠ fR (emb i)) →
              (c_L_next v).data.regs rg = c_L.data.regs rg) ∧
            (c_L_next v).data.mem = c_L.data.mem ∧
            (c_L_next v).time = c_L.time + 1 ∧
            (c_L_next v).queries = c_L.queries ∧
            (c_L_next v).touched = c_L.touched) →
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L
  | querySite (ptr len outR outLen : Fin r₀) (k : ℕ) (q_src : G.Domain) (rem : List Bool) :
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      (∃ hk : k < (advQuerySitesAux 0 p₀).length,
        (advQuerySitesAux 0 p₀)[k]'hk = (c₀.pc, ptr, len, outR, outLen)) →
      c₀.queries + 1 ≤ Q₀ →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)),
        x < bankSize) →
      BitCodec.decode (α := G.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q_src, rem) →
      (∀ (ans : G.Range q_src), ShortAnsAt G ansBudget₀ q_src ans →
        let bits := BitCodec.encode (⟨q_src, ans⟩ : Σ q', G.Range q')
        let ws := packBits w bits
        Fits w bits.length ∧
        Fits w (c₀.data.regs outR + ws.length) ∧
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
        ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }) →
      (Fits w k → c_L.time + 11 ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = qCallPC ∧
          c_L'.data.mem = c_L.data.mem ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched = c_L.touched ∧
          c_L'.time ≤ c_L.time + 11 ∧
          c_L'.data.regs regALen = c₀.data.regs len ∧
          bankBase ≤ c_L'.data.regs regAPtr ∧
          c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤ bankBase + bankSize ∧
          unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr) (c_L'.data.regs regALen) =
            unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) ∧
          c_L'.data.regs regAOut =
            (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) ∧
          c_L'.data.regs regRetIdx = k ∧
          ∀ rg : Fin (linkRegs r_R r_A),
            rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List (Fin (linkRegs r_R r_A))) →
            c_L'.data.regs rg = c_L.data.regs rg) →
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L
  | haltSite (ptr len : Fin r₀) (outBits : List Bool) (c₀' : RAMCfg r₀) :
      p₀[c₀.pc]? = some (.halt ptr len) →
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀') →
      outBits = unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)),
        x < bankSize) →
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
      (c_L.time + 6 ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = exitPC ∧
          c_L'.data.mem = c_L.data.mem ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched = c_L.touched ∧
          c_L'.time ≤ c_L.time + 6 ∧
          c_L'.data.regs regALen = c₀.data.regs len ∧
          bankBase ≤ c_L'.data.regs regAPtr ∧
          c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤ bankBase + bankSize ∧
          unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr) (c_L'.data.regs regALen) = outBits ∧
          ∀ rg : Fin (linkRegs r_R r_A),
            rg ∉ ([regAPtr, regALen] : List (Fin (linkRegs r_R r_A))) →
            c_L'.data.regs rg = c_L.data.regs rg) →
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L

/-- Lift `TransducerCompose.RelocCallStepOutcome` into `RelocCallStepGen` (`stepCost := 3`). -/
theorem RelocCallStepGen.of_unit {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} {emb : Fin r₀ → Fin r_R}
    {w T₀ Q₀ Sp₀ : ℕ} {ansBudget₀ : G.Domain → ℕ}
    {bankBase bankSize maxTime_L basePC qCallPC exitPC : ℕ}
    {p₀ : RAMProgram r₀} {p : RAMProgram (linkRegs r_R r_A)}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs r_R r_A)}
    (h : RelocCallStepOutcome G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
      basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L) :
    RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
      basePC qCallPC exitPC (callOff p₀) 3 p₀ p post₀ fuel c₀ c_L := by
  cases h with
  | detStep a b c d e f => exact .detStep a b c d e f
  | randStep a b c d e f g h i => exact .randStep a b c d e f g h i
  | querySite a b c d e f g h i j k l m n o q =>
      exact .querySite a b c d e f g h ⟨i.1, i.2⟩ j k l m n o q
  | haltSite a b c d e f g h i j k l => exact .haltSite a b c d e f g h i j k l

theorem ramDataFits_of_stepWithin_gen {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := G) w RAMMacros.none T p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hMem
  · simp only [hp] at hMem
    split_ifs at hMem with hpre
    · rw [mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hs⟩ := hMem
      cases st with
      | next c₁ =>
          dsimp only at hs; split_ifs at hs with hT
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs
            subst hs; exact (ramDataFits_ramStep hFits hst).1 c' rfl
          · simp at hs
      | halt _ _ => dsimp only at hs; split_ifs at hs <;> simp at hs
      | fault => simp at hs
    · simp at hMem

private theorem coupQB_query_inl_gen {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P0 P1 : (unifSpec + spec).Domain → Bool} {Rel : α → β → Prop} {cap0 cap1 : ℕ}
    (n : ℕ) (hP0 : P0 (.inl n) = false) (hP1 : P1 (.inl n) = false)
    (k₁ : Fin (n + 1) → OracleComp (unifSpec + spec) α)
    (k₂ : Fin (n + 1) → OracleComp (unifSpec + spec) β)
    (h : ∀ v : Fin (n + 1),
      IsQueryBoundP (k₂ v) (fun q => P0 q = true) cap0 →
      IsQueryBoundP (k₂ v) (fun q => P1 q = true) cap1 →
      CoupPure Rel (k₁ v) (k₂ v)) :
    IsQueryBoundP ((OracleSpec.query (spec := unifSpec + spec) (.inl n) :
        OracleComp (unifSpec + spec) (Fin (n + 1))) >>= k₂) (fun q => P0 q = true) cap0 →
    IsQueryBoundP ((OracleSpec.query (spec := unifSpec + spec) (.inl n) :
        OracleComp (unifSpec + spec) (Fin (n + 1))) >>= k₂) (fun q => P1 q = true) cap1 →
    CoupPure Rel
      ((OracleSpec.query (spec := unifSpec + spec) (.inl n) :
        OracleComp (unifSpec + spec) (Fin (n + 1))) >>= k₁)
      ((OracleSpec.query (spec := unifSpec + spec) (.inl n) :
        OracleComp (unifSpec + spec) (Fin (n + 1))) >>= k₂) := by
  intro hB0 hB1
  rw [isQueryBoundP_query_bind_iff] at hB0 hB1
  simp only [hP0, hP1, Bool.false_eq_true, ↓reduceIte] at hB0 hB1
  exact CoupPure.query_inl n k₁ k₂ fun v => h v (hB0.2 v) (hB1.2 v)

/-- **Universal CPS + query-bounded phase execution engine (`relocCall_exec_fold_gen`)**:
unifies `BankedChainStep.relocCallUnit_exec_foldQB`, `RelocCallUnit2.relocCallUnit2_exec_foldQB`,
and `BankedChainStages.relocCallUnit_exec_foldSplitQB` over an abstract query-budget state `QSt`. -/
theorem relocCall_exec_fold_gen {ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {clsP : Fin 4 → spec_out.Domain → Bool}
    {r₀ r_A : ℕ} {QSt σ_ext β : Type}
    (emb : Fin r₀ → Fin rChain) (hInj : Function.Injective emb)
    (bankBase bankSize basePC qCallPC exitPC : ℕ)
    (stepOff : ℕ → ℕ) (dispPC stepCost : ℕ) (p₀ : RAMProgram r₀)
    {w T₀ Q₀ Sp₀ maxTime : ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ_ext →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (Inv_ext : ℕ → QSt → ℕ → ℕ → σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (Budget : QSt → RAMCfg r₀ →
      OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
        (Option (List Bool × RAMCfg r₀)) → Prop)
    (PrimOK : QSt → RAMCfg r₀ → Prim.Domain → Prop)
    (GameOK : QSt → RAMCfg r₀ → G.Domain → Prop)
    (decPrim : QSt → RAMCfg r₀ → Prim.Domain → QSt)
    (decGame : QSt → RAMCfg r₀ → G.Domain → QSt)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (K_cont : List Bool → RAMCfg r₀ → σ_ext →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_none : σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hw : 1 ≤ w)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hClassify : ∀ {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs rChain r_A)}
        {qs : QSt} {cap0 cap1 : ℕ} {st : σ_ext},
      ramRunHaltsAt (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
        (fun s => ∀ x ∈ s, x < bankSize) post₀ (fuel + 1) c₀ →
      c_L.pc = basePC + stepOff c₀.pc →
      c_L.data.regs regZero = 0 →
      (∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext (T₀ - c₀.time) qs cap0 cap1 st c_L →
      RelocCallStepGen (Prim + G) spec_out emb w T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
        bankBase bankSize maxTime basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L)
    (hDispExec : ∀ {k pc_k : ℕ} {ptr len outR outLen : Fin r₀}
        (hk : k < (advQuerySitesAux 0 p₀).length)
        (_hSite : (advQuerySitesAux 0 p₀)[k] = (pc_k, ptr, len, outR, outLen))
        (c_d : RAMCfg (linkRegs rChain r_A)),
      c_d.pc = dispPC → c_d.data.regs regRetIdx = k →
      c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 4) ≤ maxTime →
      ∃ c_L' : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec_out) w p maxTime c_d = ramExec (spec := spec_out) w p maxTime c_L' ∧
        c_L'.pc = basePC + stepOff (pc_k + 1) ∧
        c_L'.data.mem = c_d.data.mem ∧
        c_L'.queries = c_d.queries ∧
        c_L'.touched = c_d.touched ∧
        c_L'.time ≤ c_d.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 4) ∧
        c_L'.data.regs (fR (emb outLen)) = c_d.data.regs regOutLen ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg)
    (hB_det : ∀ {qs : QSt} {c₀ c₀' : RAMCfg r₀} {comp},
      c₀'.queries = c₀.queries → Budget qs c₀ comp → Budget qs c₀' comp)
    (hB_rand : ∀ {qs : QSt} {c₀ : RAMCfg r₀} {u : ℕ}
        {c_next : Fin (u + 1) → RAMCfg r₀}
        {k : Fin (u + 1) → OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
          (Option (List Bool × RAMCfg r₀))},
      (∀ v, (c_next v).queries = c₀.queries) →
      Budget qs c₀ ((OracleSpec.query
        (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) (.inl u) :
        OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) (Fin (u + 1))) >>= k) →
      ∀ v, Budget qs (c_next v) (k v))
    (hB_prim : ∀ {qs : QSt} {c₀ : RAMCfg r₀} {pq : Prim.Domain}
        {c_next : { a : (Prim + G).Range (.inl pq) //
          ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) (.inl pq) a } → RAMCfg r₀}
        {k : { a : (Prim + G).Range (.inl pq) //
          ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) (.inl pq) a } →
          OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
            (Option (List Bool × RAMCfg r₀))},
      c₀.queries + 1 ≤ Q₀ →
      (∀ ans, (c_next ans).queries = c₀.queries + 1) →
      Budget qs c₀ ((OracleSpec.query
        (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) (.inr (.inl pq)) :
        OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) _) >>= k) →
      PrimOK qs c₀ pq ∧ ∀ ans, Budget (decPrim qs c₀ pq) (c_next ans) (k ans))
    (hB_game : ∀ {qs : QSt} {c₀ : RAMCfg r₀} {gq : G.Domain}
        {c_next : { a : (Prim + G).Range (.inr gq) //
          ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) (.inr gq) a } → RAMCfg r₀}
        {k : { a : (Prim + G).Range (.inr gq) //
          ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) (.inr gq) a } →
          OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
            (Option (List Bool × RAMCfg r₀))},
      c₀.queries + 1 ≤ Q₀ →
      (∀ ans, (c_next ans).queries = c₀.queries + 1) →
      Budget qs c₀ ((OracleSpec.query
        (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) (.inr (.inr gq)) :
        OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) _) >>= k) →
      GameOK qs c₀ gq ∧ ∀ ans, Budget (decGame qs c₀ gq) (c_next ans) (k ans))
    (hInvStep : ∀ {tRem₁ tRem₂ : ℕ} {qs : QSt} {cap0 cap1 : ℕ} {st : σ_ext}
        {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem₁ qs cap0 cap1 st c₁ →
      tRem₂ + 1 ≤ tRem₁ →
      c₂.time ≤ c₁.time + stepCost →
      c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (emb i)) →
        c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c₂.data.mem addr = c₁.data.mem addr) →
      Inv_ext tRem₂ qs cap0 cap1 st c₂)
    (hTimeBudget : ∀ {tRem : ℕ} {qs : QSt} {cap0 cap1 : ℕ} {st : σ_ext}
        {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem qs cap0 cap1 st c_L →
      c_L.time + 16 ≤ maxTime)
    (hQueryPrim : ∀ (qs : QSt) (cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (pq : Prim.Domain) (rem : List Bool)
        (K_after : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      RAMDataFits w c₀.data →
      PrimOK qs c₀ pq →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + 1 ≤ Q₀ →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      BitCodec.decode (α := (Prim + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
          some (.inl pq, rem) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a },
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR)
          (c₀.data.regs outR + (packBits w bits).length), x < bankSize)) →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext (T₀ - c₀.time) qs cap0 cap1 st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
          (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
        c_d.pc = dispPC →
        c_d.data.regs regZero = 0 →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
        (∀ u < bankSize,
          c_d.data.mem (bankBase + u) = (writeWords c₀.data.mem (c₀.data.regs outR) ws) u) →
        c_d.time + (2 * w + 4) ≤ maxTime →
        (∀ c_L' : RAMCfg (linkRegs rChain r_A),
          c_L'.time ≤ c_d.time + (2 * w + 4) →
          c_L'.queries = c_d.queries →
          c_L'.touched = c_d.touched →
          c_L'.data.mem = c_d.data.mem →
          (∀ rg : Fin (linkRegs rChain r_A),
            rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
          Inv_ext (T₀ - tNext) (decPrim qs c₀ pq) (cap0 - 1) cap1 st c_L') →
        IsQueryBoundP (K_after ans) (fun q => liftPred (clsP 0) q = true) (cap0 - 1) →
        IsQueryBoundP (K_after ans) (fun q => liftPred (clsP 1) q = true) cap1 →
        CoupPure Rel_final
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans)) →
      IsQueryBoundP (simPrim pq >>= K_after) (fun q => liftPred (clsP 0) q = true) cap0 →
      IsQueryBoundP (simPrim pq >>= K_after) (fun q => liftPred (clsP 1) q = true) cap1 →
      CoupPure Rel_final
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (simPrim pq >>= K_after))
    (hQueryGame : ∀ (qs : QSt) (cap0 cap1 : ℕ) (st : σ_ext) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (gq : G.Domain) (rem : List Bool)
        (K_after : { a : G.Range gq // ShortAnsAt G ansG gq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      RAMDataFits w c₀.data →
      GameOK qs c₀ gq →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + 1 ≤ Q₀ →
      qBufOK (c₀.data.regs len)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) →
      BitCodec.decode (α := (Prim + G).Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
          some (.inr gq, rem) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : G.Range gq // ShortAnsAt G ansG gq a },
        let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR)
          (c₀.data.regs outR + (packBits w bits).length), x < bankSize)) →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext (T₀ - c₀.time) qs cap0 cap1 st c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : G.Range gq // ShortAnsAt G ansG gq a })
          (st' : σ_ext) (cap0' cap1' : ℕ) (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨.inr gq, ans.1⟩ : Σ q', (Prim + G).Range q')
        let ws := packBits w bits
        let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
        c_d.pc = dispPC →
        c_d.data.regs regZero = 0 →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
        (∀ u < bankSize,
          c_d.data.mem (bankBase + u) = (writeWords c₀.data.mem (c₀.data.regs outR) ws) u) →
        c_d.time + (2 * w + 4) ≤ maxTime →
        (∀ c_L' : RAMCfg (linkRegs rChain r_A),
          c_L'.time ≤ c_d.time + (2 * w + 4) →
          c_L'.queries = c_d.queries →
          c_L'.touched = c_d.touched →
          c_L'.data.mem = c_d.data.mem →
          (∀ rg : Fin (linkRegs rChain r_A),
            rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
          Inv_ext (T₀ - tNext) (decGame qs c₀ gq) cap0' cap1' st' c_L') →
        IsQueryBoundP (K_after ans st') (fun q => liftPred (clsP 0) q = true) cap0' →
        IsQueryBoundP (K_after ans st') (fun q => liftPred (clsP 1) q = true) cap1' →
        CoupPure Rel_final
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans st')) →
      IsQueryBoundP (stepGame gq st K_after) (fun q => liftPred (clsP 0) q = true) cap0 →
      IsQueryBoundP (stepGame gq st K_after) (fun q => liftPred (clsP 1) q = true) cap1 →
      CoupPure Rel_final
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (stepGame gq st K_after))
    (hExit : ∀ (qs : QSt) (cap0 cap1 : ℕ) (st : σ_ext) (out₀ : List Bool)
        (c₀_end : RAMCfg r₀) (c_pre c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w c₀_end.data →
      c₀_end.time ≤ T₀ →
      c₀_end.queries ≤ Q₀ →
      Budget qs c₀_end (pure (some (out₀, c₀_end))) →
      post₀ out₀ ⟨c₀_end.data, c₀_end.touched⟩ →
      (∃ tRem, Inv_ext tRem qs cap0 cap1 st c_pre ∧ 1 ≤ tRem) →
      c_ex.pc = exitPC →
      c_ex.data.regs regZero = 0 →
      c_ex.data.regs regALen = out₀.length →
      bankBase ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out₀ →
      (∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀_end.data.regs i) →
      (∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀_end.data.mem u) →
      c_ex.time ≤ c_pre.time + 6 →
      c_ex.queries = c_pre.queries →
      c_ex.touched = c_pre.touched →
      c_ex.data.mem = c_pre.data.mem →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen] : List _) → c_ex.data.regs rg = c_pre.data.regs rg) →
      IsQueryBoundP (K_cont out₀ c₀_end st) (fun q => liftPred (clsP 0) q = true) cap0 →
      IsQueryBoundP (K_cont out₀ c₀_end st) (fun q => liftPred (clsP 1) q = true) cap1 →
      CoupPure Rel_final
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_ex))
        (K_cont out₀ c₀_end st))
    (hStepCost : 1 ≤ stepCost ∧ stepCost ≤ 16) :
    ∀ {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs rChain r_A)}
      {qs : QSt} {cap0 cap1 : ℕ} {st₀ : σ_ext},
      RAMDataFits w c₀.data →
      ramRunHaltsAt (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
        (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      ramCanonQueriesWhere (Prim + G) w qBufOK p₀ T₀ (ansBudgetSum bPrim ansG) fuel c₀ →
      Budget qs c₀ (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
        (ramExec (spec := Prim + G) w p₀ T₀ c₀)) →
      c_L.pc = basePC + stepOff c₀.pc →
      c_L.data.regs regZero = 0 →
      (∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext (T₀ - c₀.time) qs cap0 cap1 st₀ c_L →
      IsQueryBoundP
        (foldSub simPrim stepGame
          (fun o₀ st' => match o₀ with
            | some (out₀, c₀_end) => K_cont out₀ c₀_end st'
            | none => K_none st')
          (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramExec (spec := Prim + G) w p₀ T₀ c₀)) st₀)
        (fun q => liftPred (clsP 0) q = true) cap0 →
      IsQueryBoundP
        (foldSub simPrim stepGame
          (fun o₀ st' => match o₀ with
            | some (out₀, c₀_end) => K_cont out₀ c₀_end st'
            | none => K_none st')
          (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramExec (spec := Prim + G) w p₀ T₀ c₀)) st₀)
        (fun q => liftPred (clsP 1) q = true) cap1 →
      CoupPure Rel_final
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_L))
        (foldSub simPrim stepGame
          (fun o₀ st' => match o₀ with
            | some (out₀, c₀_end) => K_cont out₀ c₀_end st'
            | none => K_none st')
          (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramExec (spec := Prim + G) w p₀ T₀ c₀)) st₀) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c₀ c_L qs cap0 cap1 st₀ hFits₀ hH hCanon hBud hpcL hZero hRegs hMem hInv
      have hc₀T : c₀.time ≤ T₀ := hH.1
      have hc₀Q : c₀.queries ≤ Q₀ := hH.2.1
      have hTB := hTimeBudget hInv
      obtain ⟨hCanonHere, hCanonNext⟩ := hCanon
      rcases hClassify hH hpcL hZero hRegs hMem hInv with
        ⟨c₀', hSW, hH', hts, hqs', hStepL⟩ |
        ⟨d, s, c₀_next, hp₀, hPre0, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_src, rem, hp₀, ⟨hk, hSite⟩, hPreQ, hPreT, hFitIn₀,
          hIcoIn, hDec, hAns₀, hStubL⟩ |
        ⟨ptr, len, outBits, c₀', hp₀, hSW, hts, hPreT, hFitH, _, hPost, hStubL⟩
      · -- `detStep`:
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ :=
          hStepL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by
          cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega
        have hEx₀ : ramExec (spec := Prim + G) w p₀ T₀ c₀ =
            ramExec (spec := Prim + G) w p₀ T₀ c₀' := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, pure_bind]
        have hCN := hCanonNext (.next c₀') (by rw [hSW]; simp [supportAnsAt])
        have hFits' := ramDataFits_of_stepWithin_gen (G := Prim + G) (c' := c₀') hFits₀ (by rw [hSW]; simp)
        have hZ' : c_L'.data.regs regZero = 0 :=
          (hFrR regZero (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 0 (by decide) _).trans hZero
        have hInv' := hInvStep (tRem₂ := T₀ - c₀'.time) hInv (by omega) htL' hqL' hTcL' hFrR hMemO
        rw [hEx₀] at hBud ⊢; rw [hExL]
        exact ih hFits' hH' hCN (hB_det hqs' hBud) hpcL' hZ' hRegs' hMem' hInv'
      · -- `randStep`:
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by omega
        have hSimL : simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_L) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c₀.data.regs s + 1))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime (c_L_next v))) := by
          rw [hExL, simulateQ_bind]
          change (restrictAnsAt (spec := spec_out) ansOut (.inl (c₀.data.regs s)) >>= _) = _
          simp [restrictAnsAt]
        have hSimR : simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramExec (spec := Prim + G) w p₀ T₀ c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) (Fin (c₀.data.regs s + 1))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
              (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next v))) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, bind_assoc]
          simp only [pure_bind, simulateQ_bind]; rfl
        rw [hSimR] at hBud
        have hBudNext := hB_rand (fun v => (hTQv v).2.1) hBud
        rw [hSimL, hSimR]
        change IsQueryBoundP ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c₀.data.regs s + 1))) >>= fun v =>
            foldSub simPrim stepGame _
              (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
                (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next v))) st₀) _ _ →
          IsQueryBoundP ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c₀.data.regs s + 1))) >>= fun v =>
            foldSub simPrim stepGame _
              (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
                (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next v))) st₀) _ _ →
          CoupPure Rel_final _
            ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
                (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (c₀.data.regs s + 1))) >>= fun v =>
              foldSub simPrim stepGame _
                (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
                  (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next v))) st₀)
        refine coupQB_query_inl_gen (c₀.data.regs s) rfl rfl _ _ fun v => ?_
        obtain ⟨htv, _, hMem₀v⟩ := hTQv v
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htLv, hqLv, hTcLv⟩ := hBrL v
        have hMemSv : RAMStep.next (c₀_next v) ∈
            supportAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)
              (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀) := by
          rw [hSW, supportAnsAt, simulateQ_bind]
          change _ ∈ support (liftM (OracleSpec.query
            (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) (.inl _)) >>= _)
          rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
        have hFitsV := ramDataFits_of_stepWithin_gen (G := Prim + G) (c' := c₀_next v) hFits₀ (by
          rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩)
        have hZv : (c_L_next v).data.regs regZero = 0 :=
          (hFrv regZero (fun _ => sysReg_ne_fR 0 (by decide) _)).trans hZero
        have hInvy := hInvStep (tRem₂ := T₀ - (c₀_next v).time) hInv (by omega) (by omega) hqLv
          (by rw [hTcLv]; exact Finset.subset_union_left)
          (fun rg _ hEmb => hFrv rg hEmb) (fun addr _ => by rw [hMemv])
        exact ih hFitsV (hHv v) (hCanonNext _ hMemSv) (hBudNext v) hpcLv hZv hRegsv
          (fun u hu => by rw [hMemv, hMem₀v, hMem u hu]) hInvy
      · -- `querySite`:
        have hQB : qBufOK (c₀.data.regs len)
            (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) := by
          rw [hp₀] at hCanonHere; exact hCanonHere hPreT
        have hFitK : Fits w k := by unfold Fits at *; omega
        obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hALQ, hAP_lo, hAP_hi, hUnpQ,
          hAOQ, hRIQ, hFrQ⟩ := hStubL hFitK (by omega)
        have hZQ : c_q.data.regs regZero = 0 :=
          (hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
        have hRegsQ : ∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i := fun i =>
          (hFrQ (fR (emb i)) (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with h | h | h | h | h <;> exact (sysReg_ne_fR _ (by decide) _).symm h)).trans (hRegs i)
        let c₀_next : { a : (Prim + G).Range q_src //
            ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) q_src a } → RAMCfg r₀ := fun ans =>
          let bits := BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', (Prim + G).Range q')
          let ws := packBits w bits
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
        have hc₀T_lt : c₀.time < T₀ := by omega
        have hStepQ₀ : simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
              (.inr q_src) :
            OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) _) >>= fun ans => pure (.next (c₀_next ans))) := by
          have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
          unfold ramStepWithin ramStep
          simp only [hp₀, ramInstrPreCost, hPre', ↓reduceIte, hFitIn₀, hDec, bind_assoc,
            simulateQ_bind]
          change (Subtype.val <$> (OracleSpec.query
            (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) (.inr q_src) :
            OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) _)) >>= _ = _
          rw [map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp_apply, pure_bind]
          refine bind_congr fun ans => ?_
          obtain ⟨hFBAns, hFOAns, hTAns, _, _⟩ := hAns₀ ans.1 ans.2
          simp [hFBAns, hFOAns, hTAns, c₀_next]
        have hSimR : simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramExec (spec := Prim + G) w p₀ T₀ c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
              (.inr q_src) :
            OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) _) >>= fun ans =>
            simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
              (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next ans))) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, simulateQ_bind, hStepQ₀, bind_assoc]
          simp only [pure_bind]
        rw [hSimR] at hBud; rw [hExQ, hSimR]
        have hFuelLe : advDispFuel (advQuerySitesAux 0 p₀).length ≤ w :=
          advDispFuel_le_of_lt_pow hw hSitesLt
        have hContDisp : ∀ (qs' : QSt)
            (ans : { a : (Prim + G).Range q_src //
              ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) q_src a })
            (hBudA : Budget qs' (c₀_next ans)
              (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
                (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next ans))))
            (st₁ : σ_ext) (cap0' cap1' : ℕ) (c_d : RAMCfg (linkRegs rChain r_A)),
          let bits := BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', (Prim + G).Range q')
          let ws := packBits w bits
          let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
          c_d.pc = dispPC → c_d.data.regs regZero = 0 →
          c_d.data.regs regOutLen = bits.length → c_d.data.regs regRetIdx = k →
          (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
          (∀ u < bankSize,
            c_d.data.mem (bankBase + u) = (writeWords c₀.data.mem (c₀.data.regs outR) ws) u) →
          c_d.time + (2 * w + 4) ≤ maxTime →
          (∀ c_L' : RAMCfg (linkRegs rChain r_A),
            c_L'.time ≤ c_d.time + (2 * w + 4) → c_L'.queries = c_d.queries →
            c_L'.touched = c_d.touched → c_L'.data.mem = c_d.data.mem →
            (∀ rg : Fin (linkRegs rChain r_A),
              rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
            Inv_ext (T₀ - tNext) qs' cap0' cap1' st₁ c_L') →
          IsQueryBoundP (foldSub simPrim stepGame
            (fun o₀ st' => match o₀ with | some (out₀, c₀_end) => K_cont out₀ c₀_end st' | none => K_none st')
            (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
              (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next ans))) st₁)
            (fun q => liftPred (clsP 0) q = true) cap0' →
          IsQueryBoundP (foldSub simPrim stepGame
            (fun o₀ st' => match o₀ with | some (out₀, c₀_end) => K_cont out₀ c₀_end st' | none => K_none st')
            (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
              (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next ans))) st₁)
            (fun q => liftPred (clsP 1) q = true) cap1' →
          CoupPure Rel_final
            (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime c_d))
            (foldSub simPrim stepGame
              (fun o₀ st' => match o₀ with | some (out₀, c₀_end) => K_cont out₀ c₀_end st' | none => K_none st')
              (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
                (ramExec (spec := Prim + G) w p₀ T₀ (c₀_next ans))) st₁) := by
          intro qs' ans hBudA st₁ cap0' cap1' c_d _ _ _ hpcD hZD hOLD hRID hRegsD hMemD hTD hMkInv
          have hMemAns : RAMStep.next (c₀_next ans) ∈
              supportAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)
                (ramStepWithin (spec := Prim + G) w RAMMacros.none T₀ p₀ c₀) := by
            rw [supportAnsAt, hStepQ₀, mem_support_bind_iff]; exact ⟨ans, by simp, by simp⟩
          have hFitsAns : RAMDataFits w (c₀_next ans).data := by
            obtain ⟨hFBAns, _, _, _, _⟩ := hAns₀ ans.1 ans.2
            refine ⟨fun i => ?_, fun a => ?_⟩
            · dsimp [c₀_next]
              by_cases hi : i = outLen
              · subst hi; simpa [Fits] using hFBAns
              · simp [Function.update_of_ne hi, hFits₀.1 i]
            · dsimp [c₀_next]; unfold writeWords
              split_ifs with hRange
              · have hlt : a - c₀.data.regs outR <
                    (packBits w (BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', (Prim + G).Range q'))).length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                exact packBits_mem_lt _ (List.getElem_mem hlt)
              · exact hFits₀.2 a
          obtain ⟨c_L', hExD, hpcD', hmemD', hqD', htcD', htD', hOLSet, hFrD⟩ :=
            hDispExec hk hSite c_d hpcD hRID (by omega)
          have hZ' : c_L'.data.regs regZero = 0 :=
            (hFrD regZero (sysReg_ne (by decide)) (sysReg_ne_fR 0 (by decide) _)).trans hZD
          have hRegs' : ∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = (c₀_next ans).data.regs i := by
            intro i; by_cases hi : i = outLen
            · subst hi; rw [hOLSet, hOLD]; simp [c₀_next]; rfl
            · rw [hFrD (fR (emb i)) (sysReg_ne_fR 16 (by decide) _).symm
                ((fR_injective.comp hInj).ne hi), hRegsD i]
              simp [c₀_next, Function.update_of_ne hi]
          rw [hExD]
          exact ih hFitsAns (hAns₀ ans.1 ans.2).2.2.2.2 (hCanonNext _ hMemAns) hBudA hpcD' hZ'
            hRegs' (fun u hu => by rw [hmemD']; exact hMemD u hu)
            (hMkInv c_L' (by omega) hqD' htcD' hmemD' hFrD)
        rcases q_src with pq | gq
        · obtain ⟨hPOK, hBNext⟩ := hB_prim (c_next := c₀_next) hPreQ (fun _ => rfl) hBud
          exact hQueryPrim qs cap0 cap1 st₀ c₀ c_q ptr len outR outLen k hk pq rem _ hFits₀ hPOK
            hSite hp₀ hPreT hPreQ hQB hDec hIcoIn
            (fun ans => by
              obtain ⟨hFB, _, hTA, hIco, _⟩ := hAns₀ ans.1 ((shortAnsAt_sum_inl_iff bPrim ansG pq ans.1).2 ans.2)
              exact ⟨hTA, hFB, hIco⟩)
            hpcQ hZQ hALQ hAP_lo hAP_hi hUnpQ hAOQ hRIQ hRegsQ
            (fun u hu => by rw [hmemQ]; exact hMem u hu)
            ⟨c_L, hInv, htQ, hqQ, htcQ, hmemQ, hFrQ⟩
            (fun ans c_d => hContDisp (decPrim qs c₀ pq)
              ⟨ans.1, (shortAnsAt_sum_inl_iff bPrim ansG pq ans.1).2 ans.2⟩
              (hBNext _) st₀ (cap0 - 1) cap1 c_d)
        · obtain ⟨hGOK, hBNext⟩ := hB_game (c_next := c₀_next) hPreQ (fun _ => rfl) hBud
          exact hQueryGame qs cap0 cap1 st₀ c₀ c_q ptr len outR outLen k hk gq rem _ hFits₀ hGOK
            hSite hp₀ hPreT hPreQ hQB hDec hIcoIn
            (fun ans => by
              obtain ⟨hFB, _, hTA, hIco, _⟩ := hAns₀ ans.1 ((shortAnsAt_sum_inr_iff bPrim ansG gq ans.1).2 ans.2)
              exact ⟨hTA, hFB, hIco⟩)
            hpcQ hZQ hALQ hAP_lo hAP_hi hUnpQ hAOQ hRIQ hRegsQ
            (fun u hu => by rw [hmemQ]; exact hMem u hu)
            ⟨c_L, hInv, htQ, hqQ, htcQ, hmemQ, hFrQ⟩
            (fun ans st₁ cap0' cap1' c_d => hContDisp (decGame qs c₀ gq)
              ⟨ans.1, (shortAnsAt_sum_inr_iff bPrim ansG gq ans.1).2 ans.2⟩
              (hBNext _) st₁ cap0' cap1' c_d)
      · -- `haltSite`:
        obtain ⟨c_ex, hExH, hpcEx, hmemEx, hqEx, htcEx, htEx, hALEx, hAPEx_lo, hAPEx_hi,
          hUnpEx, hFrEx⟩ := hStubL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by omega
        have hSimH : simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
            (ramExec (spec := Prim + G) w p₀ T₀ c₀) = pure (some (outBits, c₀')) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW]; simp
        rw [hExH, hSimH]
        change IsQueryBoundP (K_cont outBits c₀' st₀) _ _ →
          IsQueryBoundP (K_cont outBits c₀' st₀) _ _ → _
        have hZEx : c_ex.data.regs regZero = 0 :=
          (hFrEx regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
        have hOutLen : c_ex.data.regs regALen = outBits.length := by
          rw [hALEx, hts, unpackWords_length (by omega)]
        have hc₀'_eq : c₀' = RAMCfg.mk c₀.pc c₀.data
            (c₀.time + 1 + wordsFor w (c₀.data.regs len)) c₀.queries
            (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr)
              (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))) := by
          unfold ramStepWithin ramStep at hSW
          have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
          simp only [hp₀, ramInstrPreCost, hPre', ↓reduceIte, hFitH, pure_bind, hPreT] at hSW
          injection hSW with hStepEq; cases hStepEq; rfl
        have hc₀_data : c₀'.data = c₀.data := by rw [hc₀'_eq]
        have hc₀_regs : c₀'.data.regs = c₀.data.regs := by rw [hc₀'_eq]
        have hRegsEx : ∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀'.data.regs i := fun i => by
          rw [hc₀_regs]
          exact (hFrEx (fR (emb i)) (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with h | h <;> exact (sysReg_ne_fR _ (by decide) _).symm h)).trans (hRegs i)
        exact hExit qs cap0 cap1 st₀ outBits c₀' c_L c_ex (hc₀_data ▸ hFits₀)
          (by rw [hc₀'_eq]; exact hPreT) (by rw [hc₀'_eq]; exact hc₀Q)
          (hB_det (by rw [hc₀'_eq]) (hSimH ▸ hBud)) hPost
          ⟨T₀ - c₀.time, hInv, by omega⟩ hpcEx hZEx hOutLen hAPEx_lo hAPEx_hi hUnpEx hRegsEx
          (fun u hu => by rw [hmemEx, hc₀_data]; exact hMem u hu) htEx hqEx htcEx hmemEx hFrEx

end FoldGen

/-! ## §2. Unified `< immCapC` Instruction-Bit Bound (`relocCallUnit_instrSum_gen`) -/

section InstrSumGen

private theorem advQuerySitesAux_len_shift {r₀ : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r₀)),
      (advQuerySitesAux pc₁ ys).length = (advQuerySitesAux pc₂ ys).length
  | _, _, [] => rfl
  | pc₁, pc₂, y :: rest => by
      have h := advQuerySitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases y <;> simp [advQuerySitesAux, h]

private theorem advHaltSitesAux_len_shift {r₀ : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (ys : List (RAMInstr r₀)),
      (advHaltSitesAux pc₁ ys).length = (advHaltSitesAux pc₂ ys).length
  | _, _, [] => rfl
  | pc₁, pc₂, y :: rest => by
      have h := advHaltSitesAux_len_shift (pc₁ + 1) (pc₂ + 1) rest
      cases y <;> simp [advHaltSitesAux, h]

private theorem advQH_len_le_gen {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)),
      (advQuerySitesAux pc xs).length + (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advQuerySitesAux, advHaltSitesAux]
  | pc, y :: rest => by
      have h := advQH_len_le_gen (pc + 1) rest
      cases y <;> simp [advQuerySitesAux, advHaltSitesAux] <;> omega

/-- `ProgSmallC` for `binTreeAux` when indices and PCs stay below `immCapC`. -/
theorem binTreeAux_progSmallC_gen {r : ℕ} (regRet regTmp regVal : Fin r)
    (hRet : RegSmall regRet = true) (hTmp : RegSmall regTmp = true) (hVal : RegSmall regVal = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      idxBase + leaves.length < immCapC →
      basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length < immCapC →
      (∀ l ∈ leaves, RegSmall l.1 = true ∧ l.2 < immCapC) →
      ProgSmallC (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | _, _, _, [], _, _, _ => by
      have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
      simp [ProgSmallC, binTreeAux, InstrSmallC, hTmp, c0]
  | _, _, _, [(outR, retPC)], _, _, hL => by
      obtain ⟨hO, hR⟩ := hL (outR, retPC) (by simp)
      simp [ProgSmallC, binTreeAux, InstrSmallC, hO, hVal, hR]
  | 0, _, _, _ :: _ :: _, _, _, _ => by
      have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
      simp [ProgSmallC, binTreeAux, InstrSmallC, hTmp, c0]
  | fuel + 1, idxBase, basePC, l1 :: l2 :: rest, hIdx, hEnd, hL => by
      let leaves := l1 :: l2 :: rest
      let m := leaves.length / 2
      have hm_lt : m < leaves.length := Nat.div_lt_self (by simp [leaves]) (by decide)
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hTot : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC
          (l1 :: l2 :: rest)).length = 2 + codeR.length + codeL.length := by
        simp [leaves, m, codeR, leftPC, codeL, binTreeAux]; omega
      rw [hTot] at hEnd
      have hLenL : leaves.length = (l1 :: l2 :: rest).length := rfl
      have sR := binTreeAux_progSmallC_gen regRet regTmp regVal hRet hTmp hVal fuel
        (idxBase + m) (basePC + 2) (leaves.drop m)
        (by rw [List.length_drop]; omega) (by dsimp [codeR] at hEnd; omega)
        (fun x hx => hL x (List.mem_of_mem_drop hx))
      have sL := binTreeAux_progSmallC_gen regRet regTmp regVal hRet hTmp hVal fuel
        idxBase leftPC (leaves.take m)
        (by rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; omega)
        (by dsimp [codeL, leftPC] at hEnd ⊢; omega)
        (fun x hx => hL x (List.mem_of_mem_take hx))
      have hMid : idxBase + m < immCapC := by omega
      have hLPC : leftPC < immCapC := by dsimp [leftPC]; omega
      dsimp only [leaves, m, leftPC, codeR, List.length_cons] at hMid hLPC
      dsimp only [binTreeAux, List.length_cons]
      exact BankedChainExec.progSmallC_append (BankedChainExec.progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, hRet, hTmp, hMid, hLPC]) sR) sL

/-- `ProgSmallC` for `compileCallQStubsAux`. -/
theorem compileCallQStubsAux_progSmallC_gen {r₀ r_A : ℕ} (emb : Fin r₀ → Fin rChain)
    (bankBase bankSize qCallPC : ℕ)
    (hB : bankBase < immCapC) (hSz : bankSize < immCapC) (hQC : qCallPC < immCapC) :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      off + 11 * sites.length < immCapC → k₀ + sites.length < immCapC →
      ProgSmallC (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC off k₀ sites)
  | _, _, [], _, _ => by simp [ProgSmallC, compileCallQStubsAux]
  | off, k₀, (_, ptr, len, outR, _) :: rest, hOff, hK => by
      simp only [List.length_cons] at hOff hK
      have o4 : off + 4 < immCapC := by omega
      have o8 : off + 8 < immCapC := by omega
      have o9 : off + 9 < immCapC := by omega
      have hk0 : k₀ < immCapC := by omega
      have rp := regSmall_fR_chain (r_A := r_A) (emb ptr)
      have rl := regSmall_fR_chain (r_A := r_A) (emb len)
      have ro := regSmall_fR_chain (r_A := r_A) (emb outR)
      dsimp only [compileCallQStubsAux]
      exact BankedChainExec.progSmallC_append
        (by simp [ProgSmallC, TransducerCompose.compileCallQStub, InstrSmallC, regSmall_sys,
            rp, rl, ro, hB, hSz, hQC, o4, o8, o9, hk0])
        (compileCallQStubsAux_progSmallC_gen emb bankBase bankSize qCallPC hB hSz hQC
          (off + 11) (k₀ + 1) rest (by omega) (by omega))

/-- `ProgSmallC` for `compileCallHStubsAux`. -/
theorem compileCallHStubsAux_progSmallC_gen {r₀ r_A : ℕ} (emb : Fin r₀ → Fin rChain)
    (bankBase exitPC : ℕ) (hB : bankBase < immCapC) (hEx : exitPC < immCapC) :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      off + 5 * sites.length < immCapC →
      ProgSmallC (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC off sites)
  | _, [], _ => by simp [ProgSmallC, compileCallHStubsAux]
  | off, (_, ptr, len) :: rest, hOff => by
      simp only [List.length_cons] at hOff
      have o4 : off + 4 < immCapC := by omega
      have rp := regSmall_fR_chain (r_A := r_A) (emb ptr)
      have rl := regSmall_fR_chain (r_A := r_A) (emb len)
      dsimp only [compileCallHStubsAux]
      exact BankedChainExec.progSmallC_append
        (by simp [ProgSmallC, TransducerCompose.compileCallHStub, InstrSmallC, regSmall_sys,
            rp, rl, hB, hEx, o4])
        (compileCallHStubsAux_progSmallC_gen emb bankBase exitPC hB hEx (off + 5) rest (by omega))

/-- Unified `< immCapC` instruction-bit bound for both `relocCallUnit` and `relocCallUnit2`. -/
theorem relocCallUnit_instrSum_gen {r₀ r_A : ℕ} (emb : Fin r₀ → Fin rChain)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (instrLen : RAMInstr r₀ → ℕ)
    (compileInstr : ℕ → ℕ → RAMInstr r₀ → RAMProgram (linkRegs rChain r_A))
    (compileBody : ℕ → ℕ → List (RAMInstr r₀) → RAMProgram (linkRegs rChain r_A))
    (leaves : List (Fin (linkRegs rChain r_A) × ℕ))
    (unit : RAMProgram (linkRegs rChain r_A))
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + unit.length < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC)
    (hUnit : unit =
      compileBody 0 0 p ++
      compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC
        (basePC + (p.map instrLen).sum + 1) 0 (advQuerySitesAux 0 p) ++
      compileCallHStubsAux (r_A := r_A) emb bankBase exitPC
        (basePC + (p.map instrLen).sum + 1 + 11 * (advQuerySitesAux 0 p).length)
        (advHaltSitesAux 0 p) ++
      binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p).length) 0
        (basePC + (p.map instrLen).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
          5 * (advHaltSitesAux 0 p).length) leaves)
    (hBodyLen : (compileBody 0 0 p).length = (p.map instrLen).sum + 1)
    (hBodyNil : ∀ qOrd hOrd, compileBody qOrd hOrd [] = [.jump faultPC])
    (hBodyCons : ∀ qOrd hOrd instr rest,
      compileBody qOrd hOrd (instr :: rest) =
        compileInstr qOrd hOrd instr ++
          compileBody (match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd)
            (match instr with | .halt _ _ => hOrd + 1 | _ => hOrd) rest)
    (hInstrBits : ∀ qOrd hOrd instr,
      basePC + (p.map instrLen).sum + 1 + 11 * qOrd < immCapC →
      basePC + (p.map instrLen).sum + 1 + 11 * (advQuerySitesAux 0 p).length + 5 * hOrd < immCapC →
      ((compileInstr qOrd hOrd instr).map ramInstrBits).sum ≤ ramInstrBits instr + 1500)
    (hLeavesLen : leaves.length = (advQuerySitesAux 0 p).length)
    (hLeavesOK : ∀ l ∈ leaves, RegSmall l.1 = true ∧ l.2 < immCapC) :
    (unit.map ramInstrBits).sum ≤ ramProgramBits p + 10000 * p.length + 1000 := by
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map instrLen).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  have hLenEq : unit.length =
      ((p.map instrLen).sum + 1) + 11 * qSites.length + 5 * hSites.length +
        (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves).length := by
    rw [hUnit]
    simp only [List.length_append, hBodyLen, compileCallQStubsAux_length,
      compileCallHStubsAux_length, qSites, hSites, qStubsBase, hStubsBase, dispBase]
  rw [hLenEq] at hEnd
  have hQHLenLe : qSites.length + hSites.length ≤ p.length := advQH_len_le_gen 0 p
  have hBodySum : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      qStubsBase + 11 * (qOrd + (advQuerySitesAux 0 xs).length) ≤ hStubsBase →
      hStubsBase + 5 * (hOrd + (advHaltSitesAux 0 xs).length) ≤ dispBase →
      ((compileBody qOrd hOrd xs).map ramInstrBits).sum ≤
        (xs.map ramInstrBits).sum + 1500 * xs.length + 500 := by
    intro qOrd hOrd xs
    induction xs generalizing qOrd hOrd with
    | nil =>
        intro _ _
        have hJump : InstrSmallC (.jump faultPC : RAMInstr (linkRegs rChain r_A)) := hFl
        have hJ := ramInstrBits_le_of_instrSmallC hJump
        rw [hBodyNil]; simp only [List.map, List.sum_cons, List.sum_nil, List.length_nil]; omega
    | cons instr rest ih =>
        intro hQB hHB
        have hQ1 : qStubsBase + 11 * qOrd < immCapC := by omega
        have hH1 : hStubsBase + 5 * hOrd < immCapC := by omega
        have h1 := hInstrBits qOrd hOrd instr hQ1 hH1
        have hQS := advQuerySitesAux_len_shift 1 0 rest
        have hHS := advHaltSitesAux_len_shift 1 0 rest
        rw [hBodyCons, List.map_append, List.sum_append]
        cases instr with
        | query _ _ _ _ =>
            have hRest := ih (qOrd + 1) hOrd
              (by simp [advQuerySitesAux, hQS] at hQB; omega)
              (by simpa [advHaltSitesAux, hHS] using hHB)
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hRest ⊢; omega
        | halt _ _ =>
            have hRest := ih qOrd (hOrd + 1)
              (by simpa [advQuerySitesAux, hQS] using hQB)
              (by simp [advHaltSitesAux, hHS] at hHB; omega)
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hRest ⊢; omega
        | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | rand _ _ | «macro» _ _ _ _ _ =>
            have hRest := ih qOrd hOrd
              (by simpa [advQuerySitesAux, hQS] using hQB)
              (by simpa [advHaltSitesAux, hHS] using hHB)
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hRest ⊢; omega
  have hB0 := hBodySum 0 0 p (by simp [qStubsBase, hStubsBase, qSites])
    (by simp [hStubsBase, dispBase, hSites])
  have hQS := ramInstrBits_sum_le_of_progSmallC
    (compileCallQStubsAux_progSmallC_gen (r_A := r_A) emb bankBase bankSize qCallPC hBank hBankSz
      hQC qStubsBase 0 qSites (by omega) (by omega))
  rw [compileCallQStubsAux_length] at hQS
  have hHS := ramInstrBits_sum_le_of_progSmallC
    (compileCallHStubsAux_progSmallC_gen (r_A := r_A) emb bankBase exitPC hBank hEx
      hStubsBase hSites (by omega))
  rw [compileCallHStubsAux_length] at hHS
  have hLeavesLen' : leaves.length = qSites.length := hLeavesLen
  have hBT_sc := ramInstrBits_sum_le_of_progSmallC
    (binTreeAux_progSmallC_gen (r := linkRegs rChain r_A) regRetIdx regTmp1 regOutLen
      (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (advDispFuel qSites.length) 0 dispBase leaves (by rw [hLeavesLen']; omega) (by omega) hLeavesOK)
  have hBTLen := binTreeAux_length_le (r := linkRegs rChain r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel qSites.length) 0 dispBase leaves
  rw [hLeavesLen'] at hBTLen
  have hBTBits := le_trans hBT_sc (Nat.mul_le_mul_left 500 hBTLen)
  have hMapEq : (unit.map ramInstrBits).sum =
      ((compileBody 0 0 p).map ramInstrBits).sum +
      ((compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC qStubsBase 0 qSites).map
        ramInstrBits).sum +
      ((compileCallHStubsAux (r_A := r_A) emb bankBase exitPC hStubsBase hSites).map
        ramInstrBits).sum +
      ((binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves).map
        ramInstrBits).sum := by
    rw [hUnit]; dsimp only [qSites, hSites, qStubsBase, hStubsBase, dispBase]
    simp only [List.map_append, List.sum_append, Nat.add_assoc]
  rw [hMapEq]; unfold ramProgramBits; omega

end InstrSumGen

end Computational.Proofs.WordRAM.Link.AutoLinkNativeRelocCall
