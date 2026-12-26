/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.WordRAMVM.ISA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.InterpreterBulk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Interpreter  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Soundness1  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.Bank0Trampoline
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec

/-! # Lean Single-Pass `VMProg` Soundness Bridge (`FunVM.CoreLink`)
1-stage (`CoreLinked1` / `core_linked1_targetRAMWithin`) and 2-stage pausing (`CoreLinked2` /
`core_linked2_targetRAMWithin2`) native `OracleWordRAM` soundness bridge on `Soundness1` +
`Interpreter` + `Bank0Trampoline` (bypassing `Soundness` / `SoundnessV2` / `Stdlib.Transducer` driver). -/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.CoreLink

open OracleComp OracleSpec
open scoped Computational.Proofs.WordRAMVM.Soundness1
open MainSecurity (BitCodec LawfulBitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram RAMData RAMCfg
  RAMStep RAMMacros RAMSnapshot natFieldBits ramInstrBits ramProgramBits wordsFor packBits unpackWords
  writeWords ramStep ramStepWithin ramRunWithin ramLoad ramRunPhase evalOracleRAM evalRAMPhase
  ramLiftCoins ramInstrPreCost ShortAnsAt specAnsAt restrictAnsAt supportAnsAt eqOnAnsAt ramRunHaltsAt
  RAMPhaseHaltsStepAt RAMComputesWithinAt GameAdvRAMWithinAt TargetRAMWithin decodeOrDefault
  TargetRAMWithin2 ramLinkFactor)
open Computational.Proofs.WordRAMVM.ISA (VMBulkOp VMStopKind VMInstr VMProg VMState VMResult
  fetchInstr vmBulkState vmCallEnter vmQueryStep vmStep vmRun)
open Computational.Proofs.WordRAMVM.InterpreterBulk (vmReg VMLayout totalInstrs progFitsW VMStateRel
  initVMState programLoaded_congr callStackLoaded_congr natFieldBits_le_of_lt_pow
  natFieldBits_le_10_of_lt_16 sum_ramInstrBits_le emitWordList emitRegion vmBootLoader
  vmBootLoader_length vmBootLoader_bits_le_w192 vmBootLoader_spec)
open Computational.Proofs.WordRAMVM.Interpreter (vmStepBodyLen vmDonePC vmStepBody vmStepProg
  vmHaltBlock vmStepBody_length vmStepProg_length vmStepProg_bits_le VMResultRel vmStepCost VMStepSafe
  vmStepLoop_sim vmHalt_step dispatchNode op2Dispatch op2Prog op14Dispatch op14Prog opcodeDispatch)
open Computational.Proofs.WordRAMVM.Bank0Trampoline (shiftReg slotAdvSite slotQPtr slotQLen slotOutPtr
  controlSlots numQueries queriesBefore advBody binTreeDispatch advResumePC compileAdvTrampoline pcOff
  pcMap pcOff_total_le advBody_length compileAdvTrampoline_length_le numQueries_le_length
  ramProgramBits_compileAdvTrampoline_tight dispatchPost binTreeDispatch_spec_init
  binTreeDispatch_spec_resume AdvYield advDetStep advRunUntilYield AdvBurstSafe AdvStateRel
  embedYieldCfg advRunUntilYield_post ramRunHaltsAt_advBurstSafe advTrampoline_sim_until_yield
  embedYieldCfg_frame fits_of_le)
open Computational.Proofs.WordRAMVM.Soundness1 (liftCoins_eq_ramLiftCoins
  simulateQ_restrictAnsAt_ramRunWithin simulateQ_restrictAnsAt_vmRunWithAdv support_specAnsAt_nonempty
  bind_congr_support ramStepWithin_mono_touched ramRunWithin_runIn_le ramRunHaltsAt_of_ramRunWithin
  stage1InitVMState initInputCopy1 initInputCopy1_length initInputCopy1_instrBits initInputCopy1_spec
  vmYieldReturnBlock vmYieldReturnBlock_length vmYieldReturnBlock_instrBits vmYieldReturnBlock_spec
  vmPauseHaltBlock vmPauseHaltBlock_length vmPauseHaltBlock_instrBits vmPauseHaltBlock_spec
  mkStage2VMState stage2Prelude stage2Prelude_length stage2Prelude_instrBits stage2Prelude_spec
  AdvRunSt ramRunHaltsAt_pc_lt advResumeCfg advResumeFn advYieldToOp advBurst advBurst_safe
  bank0CoroRefines_of_gameAdv)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (liftCoins CoupledOnAns Bank0YieldOp AdvCursor
  VMCoroResult setYieldRegs vmRunWithAdv ValUnpacked Bank0CoroRefines)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some mem_support_obind ramRunWithin_succ
  runIn InR runIn_out runIn_step runIn_sub)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)

public section

/-! ## 1. Core Cost, Safety, and Halt-Mode Definitions -/

/-- Exact instruction count of `vmBootLoader` for `prog`. -/
@[expose] def bootLen (prog : VMProg) : Nat := 46 + 3 * prog.size + 12 * totalInstrs prog
/-- Per-yield native dispatcher + return-block step overhead bound from adversary size `D_A`. -/
@[expose] def dispatchOverhead (D_A : Nat) : Nat := 3 * (Nat.log 2 (D_A + 1) + 2) + 48
/-- Linear telescoping native-step potential for VM execution. -/
@[expose] def vmBudget (maxAnsWords : Nat) (st : VMState) : Nat := 161 * st.steps + 16 * st.bulkWords + maxAnsWords * st.queries
/-- Extract the resulting `VMState` from any `VMResult`. -/
@[expose] def vmResultState : VMResult → VMState | .running st | .yielded st | .halted st _ _ | .paused st _ _ => st
/-- Extract the final `VMState` from any `VMCoroResult`. -/
@[expose] def vmCoroState {AdvSt : Type} : VMCoroResult AdvSt → VMState | .halted st _ _ _ | .paused st _ _ _ => st
/-- Halt-block mode for `vmRunWithAdv_host_sim`: standard native halt or Stage-1 pause with backup. -/
inductive HaltMode | halt | pause (backupLen : Nat)
/-- Step overhead of `HaltMode` beyond the `1 + wordsFor w len` absorbed in `vmBudget`. -/
@[expose] def HaltMode.extraSteps : HaltMode → Nat | .halt => 0 | .pause backupLen => 7 * backupLen + 6
/-- Check whether a `VMCoroResult` matches `HaltMode`. -/
@[expose] def HaltMode.matchesRes {AdvSt : Type} : HaltMode → VMCoroResult AdvSt → Prop
  | .halt, .halted _ _ _ _ | .pause _, .paused _ _ _ _ => True | _, _ => False

/-- Per-burst Bank-0 safety predicate for an adversary coroutine stepper `burst`. -/
@[expose] def Bank0BurstSafe {ιG : Type} (G : OracleSpec ιG) [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {AdvSt : Type} (w addrBound maxQBits : Nat) (ansBG : G.Domain → Nat)
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))) : Prop :=
  ∀ aSt : AdvSt, ∀ op? ∈ support (burst aSt), match op? with
    | none => True
    | some (.query site qPtr qLen outPtr b0 _res) =>
        site ≠ 0 ∧ qLen ≤ maxQBits ∧ Fits w (qLen + (w - 1)) ∧ (0 < qLen → qPtr + wordsFor w qLen ≤ addrBound) ∧
        (∃ q : G.Domain, ValUnpacked w b0 qPtr qLen q ∧ ∀ a : G.Range q, ShortAnsAt G ansBG q a →
          let ansLen := (BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')).length
          0 < ansLen → outPtr + wordsFor w ansLen ≤ addrBound) ∧ (∀ a, Fits w (b0 a))
    | some (.halt aPtr aLen b0) => aLen = 1 ∧ Fits w (aLen + (w - 1)) ∧ aPtr + wordsFor w aLen ≤ addrBound ∧ ∀ a, Fits w (b0 a)

/-- The concrete Bank-0 adversary burst stepper `advBurst` satisfies `Bank0BurstSafe`. -/
theorem bank0BurstSafe_advBurst {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA addrBound w n T_A Q_A SpA : Nat} {pA : RAMProgram rA} {ansBG : G.Domain → Nat}
    (hLawG : LawfulBitCodec G.Domain) (hw64 : 64 ≤ w) (hFitN : Fits w (n + (w - 1))) :
    Bank0BurstSafe G w addrBound n ansBG (advBurst G addrBound w n T_A Q_A SpA pA ansBG) := fun st op? h => by
  have hS := advBurst_safe hLawG hw64 hFitN st op? h; cases op? with | none => trivial | some op => cases op <;> exact hS

/-- Step-by-step host safety predicate along every `supportAnsAt`-reachable path of `vmRun`. -/
@[expose] def VMRunSafe {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w vmBase : Nat) (layout : VMLayout) (prog : VMProg) (ansBW : W.Domain → Nat) (maxAnsWords : Nat) : Nat → VMState → Prop
  | 0, _ => True
  | fuel + 1, st =>
      ∃ ins, VMStepSafe (W := specAnsAt W ansBW) w vmBase layout prog st maxAnsWords ins ∧
        ∀ r? ∈ support (vmStep (W := specAnsAt W ansBW) w prog st), match r? with
          | none => True
          | some (.running st') => VMRunSafe w vmBase layout prog ansBW maxAnsWords fuel st'
          | some (.yielded stY) => Fits w (vmBase + layout.frameBase + stY.fp + 4) ∧ 3 * stY.callStack.length ≤ layout.frameBase - layout.callStackBase
          | some (.halted _ ptr len) | some (.paused _ ptr len) => Fits w (vmBase + layout.frameBase + ptr + wordsFor w len)

/-- Polymorphic coroutine safety predicate along every `supportAnsAt`-reachable path of `vmRunWithAdv`. -/
@[expose] def VMCoroSafe {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {AdvSt : Type} (w vmBase : Nat) (layout : VMLayout) (prog : VMProg) (ansBW : W.Domain → Nat) (maxAnsWords : Nat)
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))) : Nat → Nat → VMState → Nat → AdvCursor AdvSt → Prop
  | 0, _, _, _, _ => True
  | yieldFuel + 1, stepFuel, st, curSite, cur =>
      VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords stepFuel st ∧
      ∀ r? ∈ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st), match r? with
        | some (.yielded stY) =>
            stY.advSite = curSite ∧ (match cur with | .ready _ => ∀ a < vmBase, stY.bank0 a = st.bank0 a | _ => True) ∧
            match (match cur with | .ready aSt => some aSt | .awaitingAns res => res stY.bank0 stY.outLen | .halted => none) with
            | none => True
            | some aSt => ∀ op? ∈ support (burst aSt), match op? with
                | none => True
                | some (.query site qPtr qLen outPtr b0 res) =>
                    VMCoroSafe w vmBase layout prog ansBW maxAnsWords burst yieldFuel (stepFuel - (stY.steps - st.steps)) (setYieldRegs stY site qPtr qLen outPtr 0 b0) site (.awaitingAns res)
                | some (.halt aPtr aLen b0) =>
                    VMCoroSafe w vmBase layout prog ansBW maxAnsWords burst yieldFuel (stepFuel - (stY.steps - st.steps)) (setYieldRegs stY 0 aPtr aLen 0 0 b0) 0 .halted
        | some (.paused stP _ _) => match cur with | .ready _ => ∀ a < vmBase, stP.bank0 a = st.bank0 a | _ => True
        | _ => True

/-! ## 2. Private Coupling, Monotonicity, and `vmStep` Cost Helpers -/

section CoreHelpers
variable {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

private theorem couple_trans {spec : OracleSpec ι} {α β γ : Type} {c₁ : OracleComp spec (α × β)} {c₂ : OracleComp spec (β × γ)}
    (hMid : Prod.snd <$> c₁ = Prod.fst <$> c₂) :
    ∃ c₃ : OracleComp spec (α × γ), Prod.fst <$> c₃ = Prod.fst <$> c₁ ∧ Prod.snd <$> c₃ = Prod.snd <$> c₂ ∧
      ∀ p ∈ support c₃, ∃ b : β, (p.1, b) ∈ support c₁ ∧ (b, p.2) ∈ support c₂ := by
  have hMLB : ∀ {X Y : Type} (f : X → Y) q (k : spec.Range q → OracleComp spec X), f <$> OracleComp.queryBind q k = OracleComp.queryBind q (fun u => f <$> k u) :=
    fun f q k => PFunctor.FreeM.map_liftBind (P := spec.toPFunctor) f q k
  induction c₁ generalizing c₂ with
  | pure p₁ => cases c₂ with
      | pure p₂ =>
          have hEq : p₁.2 = p₂.1 := by
            have h' : PFunctor.FreeM.pure p₁.2 = (PFunctor.FreeM.pure p₂.1 : OracleComp spec β) := by simpa [PFunctor.FreeM.map_pure] using hMid
            injection h'
          exact ⟨pure (p₁.1, p₂.2), by simp, by simp, fun p hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨p₁.2, by simp, by simp [hEq]⟩⟩
      | queryBind _ _ => rw [hMLB] at hMid; exact nomatch hMid
  | queryBind q₁ k₁ ih => cases c₂ with
      | pure _ => rw [hMLB] at hMid; exact nomatch hMid
      | queryBind q₂ k₂ =>
          rw [hMLB, hMLB] at hMid; injection hMid with hq hk; subst hq
          choose k₃ hk1 hk2 hkSup using fun u => ih u (congrFun (eq_of_heq hk) u)
          refine ⟨OracleComp.queryBind q₁ k₃, by rw [hMLB, hMLB]; congr 1; funext u; exact hk1 u, by rw [hMLB, hMLB]; congr 1; funext u; exact hk2 u, fun p hp => ?_⟩
          obtain ⟨u, hu⟩ := (PFunctor.FreeM.mem_support_liftBind (P := spec.toPFunctor)).mp hp; obtain ⟨b, hb1, hb2⟩ := hkSup u p hu
          exact ⟨b, (PFunctor.FreeM.mem_support_liftBind (P := spec.toPFunctor)).mpr ⟨u, hb1⟩, (PFunctor.FreeM.mem_support_liftBind (P := spec.toPFunctor)).mpr ⟨u, hb2⟩⟩

private noncomputable def unrestrictAnsAt {ansBW : W.Domain → Nat} (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) :
    QueryImpl (unifSpec + specAnsAt W ansBW) (OracleComp (unifSpec + W)) where
  toFun
  | .inl u => query (spec := unifSpec + W) (.inl u)
  | .inr q => do let a ← query (spec := unifSpec + W) (.inr q); letI := Classical.propDecidable
      if h : ShortAnsAt W ansBW q a then pure ⟨a, h⟩ else pure ⟨(hNE q).choose, (hNE q).choose_spec⟩

private theorem simulateQ_restrictAnsAt_unrestrict {ansBW : W.Domain → Nat} (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    {α : Type} (c : OracleComp (unifSpec + specAnsAt W ansBW) α) :
    simulateQ (restrictAnsAt (spec := W) ansBW) (simulateQ (unrestrictAnsAt hNE) c) = c := by
  induction c with
  | pure _ => rfl
  | queryBind q k ih =>
      have hqb : OracleComp.queryBind (spec := unifSpec + specAnsAt W ansBW) q k = (OracleSpec.query (spec := unifSpec + specAnsAt W ansBW) q : OracleComp (unifSpec + specAnsAt W ansBW) _) >>= k := rfl
      rw [hqb, simulateQ_bind, simulateQ_bind, show simulateQ (unrestrictAnsAt hNE) (OracleSpec.query (spec := unifSpec + specAnsAt W ansBW) q : OracleComp (unifSpec + specAnsAt W ansBW) _) = unrestrictAnsAt hNE q by rw [simulateQ_query]; exact id_map _]
      suffices hStep : simulateQ (restrictAnsAt (spec := W) ansBW) (unrestrictAnsAt hNE q) = (OracleSpec.query (spec := unifSpec + specAnsAt W ansBW) q : OracleComp (unifSpec + specAnsAt W ansBW) _) by rw [hStep]; congr 1; funext v; exact ih v
      cases q with
      | inl u => change simulateQ (restrictAnsAt (spec := W) ansBW) (OracleSpec.query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _) = _; rw [simulateQ_query]; exact id_map _
      | inr qW =>
          dsimp only [unrestrictAnsAt]; rw [simulateQ_bind]
          have hR : simulateQ (restrictAnsAt (spec := W) ansBW) (OracleSpec.query (spec := unifSpec + W) (.inr qW) : OracleComp (unifSpec + W) _) =
              Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt W ansBW) (.inr qW) : OracleComp (unifSpec + specAnsAt W ansBW) _) := by rw [simulateQ_query]; exact id_map _
          change (simulateQ (restrictAnsAt (spec := W) ansBW) (OracleSpec.query (spec := unifSpec + W) (.inr qW) : OracleComp (unifSpec + W) _)) >>= _ = _
          rw [hR, map_eq_bind_pure_comp, bind_assoc]
          have hId : ∀ v : (unifSpec + specAnsAt W ansBW).Range (.inr qW), ((pure ∘ Subtype.val) v >>= fun a => simulateQ (restrictAnsAt (spec := W) ansBW)
            (letI := Classical.propDecidable; if h : ShortAnsAt W ansBW qW a then pure (⟨a, h⟩ : {a // ShortAnsAt W ansBW qW a}) else pure ⟨(hNE qW).choose, (hNE qW).choose_spec⟩)) = pure v :=
            fun v => by simp only [Function.comp_apply, pure_bind, v.property, ↓reduceDIte, simulateQ_pure]; rfl
          exact (congrArg _ (funext hId)).trans (bind_pure _)

private theorem obind_map_proj {spec : OracleSpec ι} {α₁ β₁ α₂ β₂ γ δ : Type} (proj : α₂ × β₂ → γ) (p₁ : α₁ × β₁ → δ)
    (m₁ : OracleComp spec (Option (α₁ × β₁))) (k : α₁ × β₁ → OracleComp spec (Option (α₂ × β₂))) (k' : δ → OracleComp spec (Option γ))
    (hProj : ∀ p, some p ∈ support m₁ → (Option.map proj) <$> k p = k' (p₁ p)) :
    (Option.map proj) <$> obind m₁ k = obind ((Option.map p₁) <$> m₁) k' := by
  simp only [obind, map_eq_bind_pure_comp, bind_assoc]
  exact bind_congr_support fun p hp => by cases p with | none => simp | some ab => simp only [Option.map_some, Function.comp_apply, pure_bind]; simpa [map_eq_bind_pure_comp] using hProj ab hp

private theorem obind_map_fst {spec : OracleSpec ι} {α₁ β₁ α₂ β₂ : Type} (m₁ : OracleComp spec (Option (α₁ × β₁))) (k : α₁ × β₁ → OracleComp spec (Option (α₂ × β₂)))
    (k₁ : α₁ → OracleComp spec (Option α₂)) (h : ∀ p, some p ∈ support m₁ → Option.map Prod.fst <$> k p = k₁ p.1) :
    Option.map Prod.fst <$> obind m₁ k = obind (Option.map Prod.fst <$> m₁) k₁ := obind_map_proj Prod.fst Prod.fst m₁ k k₁ h

private theorem obind_map_snd {spec : OracleSpec ι} {α₁ β₁ α₂ β₂ : Type} (m₁ : OracleComp spec (Option (α₁ × β₁))) (k : α₁ × β₁ → OracleComp spec (Option (α₂ × β₂)))
    (k₂ : β₁ → OracleComp spec (Option β₂)) (h : ∀ p, some p ∈ support m₁ → Option.map Prod.snd <$> k p = k₂ p.2) :
    Option.map Prod.snd <$> obind m₁ k = obind (Option.map Prod.snd <$> m₁) k₂ := obind_map_proj Prod.snd Prod.snd m₁ k k₂ h

private abbrev VMStepPost (w maxAnsWords : Nat) (st : VMState) (ins : VMInstr) (res : VMResult) : Prop :=
  let st' := vmResultState res
  st.steps + 1 = st'.steps ∧ st.bulkWords ≤ st'.bulkWords ∧ st.queries ≤ st'.queries ∧
  (∀ st1, res = .running st1 → st1.advSite = st.advSite) ∧ (∀ st1 ptr len, res = .paused st1 ptr len → st1.advSite = st.advSite) ∧
  vmBudget maxAnsWords st + vmStepCost w st maxAnsWords ins + 1 ≤ vmBudget maxAnsWords st' ∧
  (∀ ptr len, (res = .halted st' ptr len ∨ res = .paused st' ptr len) → vmBudget maxAnsWords st + vmStepCost w st maxAnsWords ins + (1 + wordsFor w len) ≤ vmBudget maxAnsWords st')

private theorem vmStep_budget_step {w : Nat} {prog : VMProg} {st : VMState} {maxAnsWords : Nat} {ins : VMInstr}
    (hFetch : fetchInstr prog st.curFn st.pc = some ins) {res : VMResult} (hMem : some res ∈ support (vmStep (W := W) w prog st)) :
    VMStepPost w maxAnsWords st ins res := by
  have hPure : ∀ st1, res = .running st1 → st1.steps = st.steps + 1 → st1.bulkWords = st.bulkWords → st1.queries = st.queries → st1.advSite = st.advSite → vmStepCost w st maxAnsWords ins ≤ 160 →
      VMStepPost w maxAnsWords st ins res := fun st1 hEq hS hB hQ hA hC => by
    subst hEq; exact ⟨hS.symm, by dsimp [vmResultState]; omega, by dsimp [vmResultState]; omega, (fun _ h => by cases h; exact hA), (fun _ _ _ h => by cases h),
      (by simp only [vmBudget, vmResultState, hS, hB, hQ]; omega), (fun _ _ h => by rcases h with h | h <;> cases h)⟩
  cases ins with
  | const _ _ | bin _ _ _ _ =>
      simp only [vmStep, hFetch] at hMem; split_ifs at hMem
      · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem; exact hPure _ hMem rfl rfl rfl rfl (by simp [vmStepCost])
      · simp at hMem
  | mov _ _ | load _ _ _ | store _ _ _ | alloc _ _ | jmp _ | brEq _ _ _ | brLt _ _ _ | call _ _ =>
      simp only [vmStep, hFetch, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem; exact hPure _ hMem rfl rfl rfl rfl (by simp [vmStepCost])
  | ret =>
      simp only [vmStep, hFetch] at hMem; cases hCS : st.callStack with
      | nil => simp [hCS] at hMem
      | cons _ _ => simp only [hCS, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem; exact hPure _ hMem rfl rfl rfl rfl (by simp [vmStepCost])
  | rand _ _ =>
      simp only [vmStep, hFetch, mem_support_bind_iff] at hMem; obtain ⟨_, _, hP⟩ := hMem
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hP; exact hPure _ hP rfl rfl rfl rfl (by simp [vmStepCost])
  | query p l o ol =>
      simp only [vmStep, hFetch, mem_support_bind_iff] at hMem; obtain ⟨r?, hr?, hP⟩ := hMem
      cases r? with | none => simp at hP | some st' =>
        simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hP
        subst hP; unfold vmQueryStep at hr?; dsimp only at hr?; split_ifs at hr?
        · cases hDec : BitCodec.decode (α := W.Domain) (unpackWords w st.mem (st.reg p) (st.reg l)) with
          | none => simp [hDec] at hr?
          | some _ =>
              simp only [hDec, mem_support_bind_iff] at hr?; obtain ⟨_, _, hr2⟩ := hr?; split_ifs at hr2
              · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr2; subst hr2
                exact ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, (fun _ h => by cases h; rfl), (fun _ _ _ h => by cases h),
                  by simp only [vmBudget, vmStepCost, vmResultState, Nat.mul_succ]; omega, (fun _ _ h => by rcases h with h | h <;> cases h)⟩
              · simp at hr2
        · simp at hr?
  | yieldAdv =>
      simp only [vmStep, hFetch, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem; subst hMem
      exact ⟨rfl, le_rfl, le_rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h), (by simp [vmBudget, vmStepCost, vmResultState]; omega), (fun _ _ h => by rcases h with h | h <;> cases h)⟩
  | bulk op d s l =>
      simp only [vmStep, hFetch, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem; subst hMem
      have hSt : (vmBulkState op d s l st).steps = st.steps + 1 := by cases op <;> rfl
      have hBk : (vmBulkState op d s l st).bulkWords = st.bulkWords + st.reg l := by cases op <;> rfl
      have hQ : (vmBulkState op d s l st).queries = st.queries := by cases op <;> rfl
      have hAS : (vmBulkState op d s l st).advSite = st.advSite := by cases op <;> rfl
      exact ⟨hSt.symm, by dsimp [vmResultState]; omega, by dsimp [vmResultState]; omega, (fun _ h => by cases h; exact hAS), (fun _ _ _ h => by cases h),
        (by simp only [vmBudget, vmStepCost, vmResultState, hSt, hBk, hQ]; omega), (fun _ _ h => by rcases h with h | h <;> cases h)⟩
  | stop kind p l =>
      simp only [vmStep, hFetch] at hMem
      cases kind with
      | halt =>
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem; subst hMem
          exact ⟨rfl, Nat.le_add_right _ _, le_rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h), (by simp [vmBudget, vmStepCost, vmResultState]; omega), (fun _ _ h => by rcases h with h | h <;> cases h; simp [vmBudget, vmStepCost, vmResultState]; omega)⟩
      | pause =>
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hMem; subst hMem
          exact ⟨rfl, Nat.le_add_right _ _, le_rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h; rfl), (by simp [vmBudget, vmStepCost, vmResultState]; omega), (fun _ _ h => by rcases h with h | h <;> cases h; simp [vmBudget, vmStepCost, vmResultState]; omega)⟩

/-! ## 3. Multi-Step VM Simulation (`vmRun_host_sim`) -/

private abbrev VMRunPost {r : Nat} (hr : 16 ≤ r) (w vmBase advResumePC loopPC haltPC maxAnsWords : Nat)
    (layout : VMLayout) (prog : VMProg) (st : VMState) (c0 : RAMCfg r) (res : VMResult) (cEnd : RAMCfg r) : Prop :=
  VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res cEnd ∧ (∀ st', res ≠ .running st') ∧
  vmBudget maxAnsWords st ≤ vmBudget maxAnsWords (vmResultState res) ∧
  cEnd.time ≤ c0.time + (vmBudget maxAnsWords (vmResultState res) - vmBudget maxAnsWords st) ∧
  (∀ st' ptr len, (res = .halted st' ptr len ∨ res = .paused st' ptr len) →
    cEnd.time + (1 + wordsFor w len) ≤ c0.time + (vmBudget maxAnsWords st' - vmBudget maxAnsWords st) ∧ Fits w (vmBase + layout.frameBase + ptr + wordsFor w len)) ∧
  (∀ stP ptr len, res = .paused stP ptr len → stP.advSite = st.advSite) ∧
  (∀ stY, res = .yielded stY → Fits w (vmBase + layout.frameBase + stY.fp + 4) ∧ 3 * stY.callStack.length ≤ layout.frameBase - layout.callStackBase) ∧
  (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = c0.data.regs i)

private theorem vmRun_host_sim {r : Nat} (hr : 16 ≤ r) {w vmBase advResumePC loopPC haltPC : Nat}
    {p : RAMProgram r} {layout : VMLayout} {prog : VMProg} {ansBW : W.Domain → Nat} {maxAnsWords : Nat}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hBlk : BlockAt p loopPC (vmStepProg r hr vmBase advResumePC loopPC haltPC))
    (hAdvOut : ¬ InR loopPC (vmDonePC loopPC + 1) advResumePC) (hHaltOut : ¬ InR loopPC (vmDonePC loopPC + 1) haltPC) :
    ∀ (stepFuel : Nat) (st : VMState) (c0 : RAMCfg r) (budgetEnd : Nat),
      c0.pc = loopPC → VMStateRel vmBase layout prog st c0 → VMRunSafe (W := W) w vmBase layout prog ansBW maxAnsWords stepFuel st →
      none ∉ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st) →
      (∀ st', some (.running st') ∉ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st)) →
      (∀ res, some res ∈ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st) → vmBudget maxAnsWords (vmResultState res) ≤ budgetEnd) →
      ∃ m : OracleComp (unifSpec + specAnsAt W ansBW) (Option (VMResult × RAMCfg r)),
        (Option.map Prod.fst) <$> m = vmRun (W := specAnsAt W ansBW) w prog stepFuel st ∧
        (∀ T, c0.time + (budgetEnd - vmBudget maxAnsWords st) ≤ T →
          (Option.map Prod.snd) <$> m = runIn (spec := specAnsAt W ansBW) w RAMMacros.none p loopPC (vmDonePC loopPC + 1) T c0) ∧
        ∀ res cEnd, some (res, cEnd) ∈ support m → VMRunPost hr w vmBase advResumePC loopPC haltPC maxAnsWords layout prog st c0 res cEnd := by
  have hDoneIn : InR loopPC (vmDonePC loopPC + 1) (vmDonePC loopPC) := ⟨by unfold vmDonePC; omega, Nat.lt_succ_self _⟩
  have hJmpAt : p[vmDonePC loopPC]? = some (.jump loopPC) := by simpa [vmStepBody_length, vmDonePC] using hBlk.right.singleton
  intro stepFuel; induction stepFuel with
  | zero => intro st _ _ _ _ _ _ hNoRun _; exact absurd (by simp [vmRun]) (hNoRun st)
  | succ fuel ih =>
      intro st c0 budgetEnd hpc0 hRel0 hSafe hNN hNoRun hBud; rcases hSafe with ⟨ins, hStepSafe, hContSafe⟩
      have hStepNN : none ∉ support (vmStep (W := specAnsAt W ansBW) w prog st) := fun h => hNN (by rw [vmRun, mem_support_bind_iff]; exact ⟨none, h, by simp⟩)
      obtain ⟨m1, hm1Fst, hm1Snd, hm1Post⟩ := vmStepLoop_sim (W := specAnsAt W ansBW) (M := RAMMacros.none) hr hStepSafe hBlk
        (fun h => hAdvOut ⟨h.1, Nat.lt_succ_of_lt h.2⟩) (fun h => hHaltOut ⟨h.1, Nat.lt_succ_of_lt h.2⟩) c0 hpc0 hRel0
      have hm1NN : none ∉ support m1 := fun h => hStepNN (by rw [← hm1Fst, support_map]; exact ⟨none, h, rfl⟩)
      have hInStep : ∀ res c1, some (res, c1) ∈ support m1 → some res ∈ support (vmStep (W := specAnsAt W ansBW) w prog st) :=
        fun res c1 h => by rw [← hm1Fst, support_map]; exact ⟨some (res, c1), h, rfl⟩
      have hContEx : ∀ (p1 : VMResult × RAMCfg r),
          ∃ k : OracleComp (unifSpec + specAnsAt W ansBW) (Option (VMResult × RAMCfg r)), some p1 ∈ support m1 →
            ((Option.map Prod.fst) <$> k = match p1.1 with | .running st1 => vmRun (W := specAnsAt W ansBW) w prog fuel st1 | other => pure (some other)) ∧
            (∀ T, c0.time + (budgetEnd - vmBudget maxAnsWords st) ≤ T → (Option.map Prod.snd) <$> k = runIn (spec := specAnsAt W ansBW) w RAMMacros.none p loopPC (vmDonePC loopPC + 1) T p1.2) ∧
            ∀ res cEnd, some (res, cEnd) ∈ support k → vmBudget maxAnsWords (vmResultState p1.1) ≤ vmBudget maxAnsWords (vmResultState res) ∧
              VMRunPost hr w vmBase advResumePC loopPC haltPC maxAnsWords layout prog st c0 res cEnd := by
        intro ⟨res1, c1⟩; by_cases hMem : some (res1, c1) ∈ support m1
        · have hS1 := hInStep res1 c1 hMem; obtain ⟨hRes1, hTime1, hAdv1, hRun1⟩ := hm1Post res1 c1 hMem
          have hB1 := vmStep_budget_step (maxAnsWords := maxAnsWords) hStepSafe.hFetch hS1; have hCS1 := hContSafe (some res1) hS1
          cases res1 with
          | running st1 =>
              have hStepRun : ∀ x ∈ support (vmRun (W := specAnsAt W ansBW) w prog fuel st1), x ∈ support (vmRun (W := specAnsAt W ansBW) w prog (fuel + 1) st) :=
                fun x hx => by rw [vmRun, mem_support_bind_iff]; exact ⟨some (.running st1), hS1, hx⟩
              obtain ⟨hJmpStep, hLoopPC, _, hLoopRel, hLoopAdv⟩ := hRun1 st1 rfl; let cLoop : RAMCfg r := { c1 with pc := loopPC, time := c1.time + 1 }
              obtain ⟨m2, hm2Fst, hm2Snd, hm2Post⟩ := ih st1 cLoop budgetEnd hLoopPC hLoopRel hCS1 (fun h => hNN (hStepRun none h))
                (fun st' h => hNoRun st' (hStepRun (some (.running st')) h)) (fun res h => hBud res (hStepRun (some res) h))
              have hB1le := hB1.2.2.2.2.2.1; dsimp [vmResultState] at hB1le
              refine ⟨m2, fun _ => ⟨hm2Fst, fun T hT => ?_, fun res cEnd hm2 => ?_⟩⟩
              · have hSt1Bud : vmBudget maxAnsWords st1 ≤ budgetEnd := by
                  obtain ⟨x, hx⟩ := support_specAnsAt_nonempty hNE m2
                  cases x with
                  | none => exact absurd (hStepRun none (by rw [← hm2Fst, support_map]; exact ⟨none, hx, rfl⟩)) hNN
                  | some rc => have hB := (hm2Post rc.1 rc.2 hx).2.2.1; have hEnd := hBud rc.1 (hStepRun (some rc.1) (by rw [← hm2Fst, support_map]; exact ⟨some rc, hx, rfl⟩)); omega
                have hRun1Jmp : ramStepWithin (spec := specAnsAt W ansBW) w RAMMacros.none T p c1 = pure (.next cLoop) := by
                  simp only [ramStepWithin, hRes1.1, hJmpAt, ramInstrPreCost, show c1.time + 1 ≤ T by omega, ↓reduceIte, hJmpStep, pure_bind]; simp [cLoop]
                rw [runIn_step w RAMMacros.none p _ _ T c1 (hRes1.1 ▸ hDoneIn) (by omega), hRun1Jmp, pure_bind]
                simp only [Computational.Proofs.WordRAM.RamLib.Run.runInK, show c1.time < cLoop.time by simp [cLoop], ↓reduceIte]; exact hm2Snd T (by simp [cLoop]; omega)
              · obtain ⟨hR2, hNR2, hBM2, hT2, hH2, hP2, hY2, hA2⟩ := hm2Post res cEnd hm2
                exact ⟨hBM2, hR2, hNR2, by omega, by simp [cLoop] at hT2; omega,
                  fun st' ptr len hh => by obtain ⟨ht, hf⟩ := hH2 st' ptr len hh; have hRS : vmResultState res = st' := (by rcases hh with rfl | rfl <;> rfl); rw [hRS] at hBM2; dsimp only [cLoop] at ht; exact ⟨by omega, hf⟩,
                  fun stP ptr len hp => (hP2 stP ptr len hp).trans (hB1.2.2.2.1 st1 rfl), hY2, fun i hi => (hA2 i hi).trans (hLoopAdv i hi)⟩
          | yielded stY =>
              refine ⟨pure (some (.yielded stY, c1)), fun _ => ⟨by simp, fun _ _ => by rw [runIn_out _ _ _ _ _ _ _ (hRes1.1 ▸ hAdvOut)]; simp, fun _ _ hm2 => by
                simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hm2; rcases hm2 with ⟨rfl, rfl⟩; have hB1le := hB1.2.2.2.2.2.1; dsimp [vmResultState] at hB1le ⊢
                exact ⟨le_rfl, hRes1, (fun _ h => by cases h), by omega, by omega, (fun _ _ _ h => by rcases h with h | h <;> cases h), (fun _ _ _ h => by cases h), (fun _ h => by cases h; exact hCS1), hAdv1⟩⟩⟩
          | halted stH ptr len =>
              refine ⟨pure (some (.halted stH ptr len, c1)), fun _ => ⟨by simp, fun _ _ => by rw [runIn_out _ _ _ _ _ _ _ (hRes1.1 ▸ hHaltOut)]; simp, fun _ _ hm2 => by
                simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hm2; rcases hm2 with ⟨rfl, rfl⟩
                have hB1le := hB1.2.2.2.2.2.1; have hBH := hB1.2.2.2.2.2.2 ptr len (Or.inl rfl); dsimp only [vmResultState] at hB1le hBH ⊢
                exact ⟨le_rfl, hRes1, (fun _ h => by cases h), by omega, by omega, (fun _ _ _ h => by rcases h with h | h <;> cases h; exact ⟨by omega, hCS1⟩), (fun _ _ _ h => by cases h), (fun _ h => by cases h), hAdv1⟩⟩⟩
          | paused stP ptr len =>
              refine ⟨pure (some (.paused stP ptr len, c1)), fun _ => ⟨by simp, fun _ _ => by rw [runIn_out _ _ _ _ _ _ _ (hRes1.1 ▸ hHaltOut)]; simp, fun _ _ hm2 => by
                simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hm2; rcases hm2 with ⟨rfl, rfl⟩
                have hB1le := hB1.2.2.2.2.2.1; have hBH := hB1.2.2.2.2.2.2 ptr len (Or.inr rfl); have hASP := hB1.2.2.2.2.1 stP ptr len rfl; dsimp only [vmResultState] at hB1le hBH ⊢
                exact ⟨le_rfl, hRes1, (fun _ h => by cases h), by omega, by omega, (fun _ _ _ h => by rcases h with h | h <;> cases h; exact ⟨by omega, hCS1⟩), (fun _ _ _ h => by cases h; exact hASP), (fun _ h => by cases h), hAdv1⟩⟩⟩
        · exact ⟨pure none, fun h => absurd h hMem⟩
      choose k hkSpec using hContEx
      have hStepCostLe : vmBudget maxAnsWords st + vmStepCost w st maxAnsWords ins ≤ budgetEnd := by
        obtain ⟨x, hx⟩ := support_specAnsAt_nonempty hNE m1
        cases x with | none => exact absurd hx hm1NN | some rc =>
          have hS1 := hInStep rc.1 rc.2 hx; have hB1 := (vmStep_budget_step (maxAnsWords := maxAnsWords) hStepSafe.hFetch hS1).2.2.2.2.2.1
          obtain ⟨y, hy⟩ := support_specAnsAt_nonempty hNE (k rc)
          have hLiftK : ∀ z, z ∈ support (match rc.1 with | .running st1 => vmRun (W := specAnsAt W ansBW) w prog fuel st1 | other => pure (some other)) → z ∈ support (vmRun (W := specAnsAt W ansBW) w prog (fuel + 1) st) :=
            fun z hz => by rw [vmRun, mem_support_bind_iff]; exact ⟨some rc.1, hS1, by cases hrc : rc.1 <;> simpa [hrc] using hz⟩
          cases y with
          | none => exact absurd (hLiftK none (by rw [← (hkSpec rc hx).1, support_map]; exact ⟨none, hy, rfl⟩)) hNN
          | some rc2 => have hB12 := ((hkSpec rc hx).2.2 rc2.1 rc2.2 hy).1; have hEnd := hBud rc2.1 (hLiftK (some rc2.1) (by rw [← (hkSpec rc hx).1, support_map]; exact ⟨some rc2, hy, rfl⟩)); omega
      refine ⟨obind m1 k, ?_, fun T hT => ?_, fun res cEnd hm => ?_⟩
      · rw [obind_map_fst m1 k (fun res => match res with | .running st1 => vmRun (W := specAnsAt W ansBW) w prog fuel st1 | other => pure (some other)) (fun p h => (hkSpec p h).1), hm1Fst]
        simp only [vmRun, obind]; congr 1; funext r?; cases r? with | none => rfl | some res => cases res <;> rfl
      · rw [obind_map_snd m1 k (fun c1 => runIn (spec := specAnsAt W ansBW) w RAMMacros.none p loopPC (vmDonePC loopPC + 1) T c1) (fun p h => (hkSpec p h).2.1 T hT), hm1Snd T (by omega), ← runIn_sub w RAMMacros.none p T ⟨le_rfl, Nat.le_succ _⟩ c0]
      · obtain ⟨⟨res1, c1⟩, hm1, hk⟩ := mem_support_obind hm; exact ((hkSpec (res1, c1) hm1).2.2 res cEnd hk).2

end CoreHelpers

/-! ## 4. Coroutine Host Simulation (`vmRunWithAdv_host_sim`) -/

section CoroHelpers
variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
variable [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
variable [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

private theorem vmRun_budget_mono {w maxAnsWords : Nat} {prog : VMProg} :
    ∀ (fuel : Nat) (st : VMState) (res : VMResult), some res ∈ support (vmRun (W := W) w prog fuel st) → vmBudget maxAnsWords st ≤ vmBudget maxAnsWords (vmResultState res)
  | 0, _, _, h => by simp only [vmRun, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h; subst h; exact le_rfl
  | fuel + 1, st, res, h => by
      rw [vmRun, mem_support_bind_iff] at h; obtain ⟨r?, hr?, hCont⟩ := h
      cases r? with | none => simp at hCont | some res1 =>
        obtain ⟨ins, hIns⟩ : ∃ ins, fetchInstr prog st.curFn st.pc = some ins := by cases hf : fetchInstr prog st.curFn st.pc with | none => simp [vmStep, hf] at hr? | some ins => exact ⟨ins, rfl⟩
        have hB1 := (vmStep_budget_step (maxAnsWords := maxAnsWords) hIns hr?).2.2.2.2.2.1
        cases res1 with
        | running st1 => have := vmRun_budget_mono (maxAnsWords := maxAnsWords) fuel st1 res hCont; dsimp [vmResultState] at hB1; omega
        | yielded _ | halted _ _ _ | paused _ _ _ => simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hCont; subst hCont; dsimp [vmResultState] at hB1 ⊢; omega

private theorem vmBudget_setYieldRegs (maxAnsWords : Nat) (st : VMState) (site qPtr qLen outPtr outLen : Nat) (b0 : Nat → Nat) :
    vmBudget maxAnsWords (setYieldRegs st site qPtr qLen outPtr outLen b0) = vmBudget maxAnsWords st := by simp [vmBudget, setYieldRegs, VMState.setReg]

private def cursorNextASt {AdvSt : Type} (stY : VMState) : AdvCursor AdvSt → Option AdvSt
  | .ready aSt => some aSt | .awaitingAns res => res stY.bank0 stY.outLen | .halted => none

private def coroOpCont {AdvSt : Type} (w : Nat) (prog : VMProg) (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))) (yf remFuel : Nat) (stY : VMState) :
    Option (Bank0YieldOp AdvSt) → OracleComp (unifSpec + W) (Option (VMCoroResult AdvSt))
  | none => pure none
  | some (.query site qPtr qLen outPtr b0 resFn) => vmRunWithAdv (W := W) w prog burst yf remFuel (setYieldRegs stY site qPtr qLen outPtr 0 b0) (.awaitingAns resFn)
  | some (.halt aPtr aLen b0) => vmRunWithAdv (W := W) w prog burst yf remFuel (setYieldRegs stY 0 aPtr aLen 0 0 b0) .halted

private def coroStepCont {AdvSt : Type} (w : Nat) (prog : VMProg) (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))) (yf sf : Nat) (st : VMState) (cur : AdvCursor AdvSt) :
    VMResult → OracleComp (unifSpec + W) (Option (VMCoroResult AdvSt))
  | .running _ => pure none | .halted stH ptr len => pure (some (.halted stH ptr len cur)) | .paused stP ptr len => pure (some (.paused stP ptr len cur))
  | .yielded stY => match cursorNextASt stY cur with
      | none => pure none | some aSt => simulateQ (liftCoins W) (burst aSt) >>= coroOpCont (W := W) w prog burst yf (sf - (stY.steps - st.steps)) stY

private theorem vmRunWithAdv_succ_eq {AdvSt : Type} (w : Nat) (prog : VMProg) (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))) (yf sf : Nat) (st : VMState) (cur : AdvCursor AdvSt) :
    vmRunWithAdv (W := W) w prog burst (yf + 1) sf st cur = obind (vmRun (W := W) w prog sf st) (coroStepCont (W := W) w prog burst yf sf st cur) := by
  rw [vmRunWithAdv.eq_2]; unfold obind; congr 1; funext r?
  cases r? with | none => rfl | some res => cases res with
    | running _ | halted _ _ _ | paused _ _ _ => rfl
    | yielded stY => dsimp only [coroStepCont, cursorNextASt]; cases cur with | halted | ready _ => rfl | awaitingAns res => cases res stY.bank0 stY.outLen <;> rfl

private theorem vmRunWithAdv_budget_mono {AdvSt : Type} {w maxAnsWords : Nat} {prog : VMProg} {burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))} :
    ∀ (yf sf : Nat) (st : VMState) (cur : AdvCursor AdvSt) (res : VMCoroResult AdvSt),
      some res ∈ support (vmRunWithAdv (W := W) w prog burst yf sf st cur) → vmBudget maxAnsWords st ≤ vmBudget maxAnsWords (vmCoroState res)
  | 0, _, _, _, _, h => by simp [vmRunWithAdv] at h
  | yf + 1, sf, st, cur, res, h => by
      rw [vmRunWithAdv_succ_eq] at h; obtain ⟨res1, hr?, hCont⟩ := mem_support_obind h
      have hB1 := vmRun_budget_mono (maxAnsWords := maxAnsWords) sf st res1 hr?
      cases res1 with
      | running _ => simp [coroStepCont] at hCont
      | halted _ _ _ | paused _ _ _ => simp only [coroStepCont, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hCont; subst hCont; exact hB1
      | yielded stY =>
          dsimp only [coroStepCont] at hCont; dsimp only [vmResultState] at hB1
          cases hCur : cursorNextASt stY cur with | none => simp [hCur] at hCont | some _ =>
            simp only [hCur] at hCont; rw [mem_support_bind_iff] at hCont; obtain ⟨op?, _, hOp⟩ := hCont
            cases op? with | none => simp [coroOpCont] at hOp | some op =>
              cases op <;> (have h2 := vmRunWithAdv_budget_mono (maxAnsWords := maxAnsWords) yf _ _ _ res hOp; rw [vmBudget_setYieldRegs] at h2; omega)

omit [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] in
private theorem support_simulateQ_ramLiftCoins_iff {α : Type} (m : OracleComp unifSpec α) (x : α) :
    x ∈ support (simulateQ (ramLiftCoins W) m) ↔ x ∈ support m := by
  induction m with | pure _ => simp | queryBind q k ih =>
    have hqb : OracleComp.queryBind (spec := unifSpec) q k = (OracleSpec.query (spec := unifSpec) q : OracleComp unifSpec _) >>= k := rfl
    rw [hqb, simulateQ_bind, mem_support_bind_iff, mem_support_bind_iff, show simulateQ (ramLiftCoins W) (OracleSpec.query (spec := unifSpec) q : OracleComp unifSpec _) =
      (OracleSpec.query (spec := unifSpec + W) (.inl q) : OracleComp (unifSpec + W) _) by rw [simulateQ_query]; exact id_map _]
    exact ⟨fun ⟨u, _, hu⟩ => ⟨u, by simp, (ih u).mp hu⟩, fun ⟨u, _, hu⟩ => ⟨u, by simp, (ih u).mpr hu⟩⟩

private theorem ramRunWithin_eq_of_ge_rem {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w maxTime : Nat} {p : RAMProgram r} :
    ∀ (d : Nat) {F₁ F₂ : Nat} {c : RAMCfg r}, maxTime - c.time ≤ d → maxTime ≤ c.time + F₁ → maxTime ≤ c.time + F₂ →
      ramRunWithin (spec := spec) w RAMMacros.none p maxTime F₁ c = ramRunWithin (spec := spec) w RAMMacros.none p maxTime F₂ c
  | 0, F₁, F₂, c, hd, _, _ => by
      have hF : ∀ F, ramRunWithin (spec := spec) w RAMMacros.none p maxTime F c = pure none := fun F => by
        cases F with | zero => rfl | succ _ =>
          rw [ramRunWithin_succ]
          have hSW : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure .fault := by
            unfold ramStepWithin; cases hI : p[c.pc]? with | none => rfl | some ins =>
              have : 1 ≤ ramInstrPreCost w RAMMacros.none ins c.data.regs := by cases ins <;> (simp only [ramInstrPreCost]; omega)
              simp [show ¬ c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime by omega]
          rw [hSW, pure_bind]
      rw [hF F₁, hF F₂]
  | d + 1, F₁, F₂, c, hd, hF₁, hF₂ => by
      by_cases hGe : maxTime ≤ c.time
      · exact ramRunWithin_eq_of_ge_rem 0 (by omega) hF₁ hF₂
      · cases F₁ with | zero => omega | succ F₁ => cases F₂ with | zero => omega | succ F₂ =>
          rw [ramRunWithin_succ, ramRunWithin_succ]
          exact bind_congr_support fun s hs => by cases s with | fault | halt _ _ => rfl | next _ => have := ramStepWithin_mono_touched hs; exact ramRunWithin_eq_of_ge_rem d (by omega) (by omega) (by omega)

private theorem ramRunWithin_touched_le {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w maxTime : Nat} {p : RAMProgram r} :
    ∀ {F : Nat} {c cEnd : RAMCfg r} {out : List Bool}, some (out, cEnd) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime F c) → cEnd.touched.card ≤ c.touched.card + (maxTime - c.time)
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | F + 1, c, cEnd, out, h => by
      rw [ramRunWithin_succ, mem_support_bind_iff] at h; obtain ⟨s, hs, hCont⟩ := h; have := ramStepWithin_mono_touched hs
      cases s with | fault => simp at hCont | halt _ _ => simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hCont; rcases hCont with ⟨rfl, rfl⟩; omega | next _ => have := ramRunWithin_touched_le hCont; omega

private theorem advDetStep_mem_eq_of_ge {rA addrBound w : Nat} {ins : RAMInstr rA} {c c' : RAMCfg rA} {sT : Finset Nat}
    (hD : advDetStep w ins c = some (c', sT)) (hBnd : ∀ a ∈ sT, a < addrBound) : ∀ a, addrBound ≤ a → c'.data.mem a = c.data.mem a := by
  intro a ha; cases ins with
  | const _ v => by_cases hf : Fits w v <;> simp [advDetStep, hf] at hD; rcases hD with ⟨rfl, _⟩; rfl
  | bin op _ i j => by_cases hf : Fits w (op.eval (c.data.regs i) (c.data.regs j)) <;> simp [advDetStep, hf] at hD; rcases hD with ⟨rfl, _⟩; rfl
  | copy _ _ | load _ _ | jump _ | branch _ _ => simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at hD; rcases hD with ⟨rfl, _⟩; rfl
  | store addr _ => simp only [advDetStep, Option.some.injEq, Prod.mk.injEq] at hD; rcases hD with ⟨rfl, rfl⟩; have hLt : c.data.regs addr < addrBound := hBnd _ (by simp); exact Function.update_of_ne (by omega) _ _
  | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => simp [advDetStep] at hD

private theorem advRunUntilYield_mem_eq_of_ge {rA addrBound w maxTime : Nat} {pA : RAMProgram rA} :
    ∀ {fuel : Nat} {cA : RAMCfg rA} {bt : Finset Nat}, AdvBurstSafe addrBound w pA maxTime fuel cA →
      ∀ y ∈ support (advRunUntilYield w pA maxTime fuel cA bt), match y with
        | .fault => True | .query _ _ _ _ _ cA' _ | .halt _ _ cA' _ => ∀ a, addrBound ≤ a → cA'.data.mem a = cA.data.mem a
  | 0, _, _, hSafe => False.elim hSafe
  | fuel + 1, cA, bt, hSafe => fun y hy => by
      rcases hSafe with ⟨_, hBody⟩; simp only [advRunUntilYield] at hy
      cases hIns : (pA[cA.pc]? : Option (RAMInstr rA)) with | none => simp [hIns] at hBody | some ins =>
        simp only [hIns] at hBody hy
        cases ins with
        | query _ _ _ _ | halt _ _ => simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; intro _ _; rfl
        | «macro» _ _ _ _ _ => exact False.elim hBody
        | rand _ _ => rcases hBody with ⟨hT, hNext⟩; simp only [hT, ↓reduceIte, mem_support_bind_iff] at hy; obtain ⟨v, _, hy'⟩ := hy; simp only [(hNext v).1, ↓reduceIte] at hy'; exact advRunUntilYield_mem_eq_of_ge (hNext v).2 y hy'
        | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
            rcases hBody with ⟨hT, hDet⟩; simp only [hT, ↓reduceIte] at hy; split at hDet
            · rename_i c' sT hD; simp only [hD] at hy
              have hStepMem := advDetStep_mem_eq_of_ge hD hDet.1; have hIH := advRunUntilYield_mem_eq_of_ge hDet.2 y hy
              cases y with | fault => trivial | query _ _ _ _ _ _ _ | halt _ _ _ _ => exact fun a ha => (hIH a ha).trans (hStepMem a ha)
            · exact False.elim hDet

private theorem vmStateRel_of_mem_eq {r vmBase : Nat} {layout : VMLayout} {prog : VMProg} {st : VMState} {c₁ c₂ : RAMCfg r}
    (hRel : VMStateRel vmBase layout prog st c₁) (hMem : c₂.data.mem = c₁.data.mem) (hQ : c₂.queries = c₁.queries) : VMStateRel vmBase layout prog st c₂ :=
  ⟨hMem ▸ hRel.curFn, hMem ▸ hRel.pc, hMem ▸ hRel.fp, hMem ▸ hRel.hp, hMem ▸ hRel.advSite, hMem ▸ hRel.qPtr, hMem ▸ hRel.qLen,
   hMem ▸ hRel.outPtr, hMem ▸ hRel.outLen, hMem ▸ hRel.csp, hMem ▸ hRel.fnTableSlot, hMem ▸ hRel.codeSlot, hMem ▸ hRel.callStackSlot,
   hMem ▸ hRel.frameSlot, hMem ▸ hRel.progLoaded, hMem ▸ hRel.stackLoaded, fun a => hMem ▸ hRel.dataMem a, fun a ha => hMem ▸ hRel.bank0Mem a ha, hQ.trans hRel.queriesEq⟩

private theorem vmStateRel_after_embed {rA addrBound vmBase : Nat} {layout : VMLayout} {prog : VMProg} {stY : VMState} {cA0 cA' : RAMCfg rA} {cD cY' : RAMCfg (16 + rA)} {site qPtr qLen outPtr : Nat}
    (hDisj : addrBound ≤ vmBase) (hWF : layout.WellFormed prog) (hDRel : VMStateRel vmBase layout prog stY cD)
    (hDMemAll : ∀ a < vmBase, cD.data.mem a = cA0.data.mem a) (hMemGe : ∀ a, addrBound ≤ a → cA'.data.mem a = cA0.data.mem a) (hYAR : AdvStateRel addrBound cA' cY')
    (hYmemOut : ∀ a, addrBound ≤ a → a ∉ controlSlots vmBase → cY'.data.mem a = cD.data.mem a) (hYqueries : cY'.queries = cD.queries)
    (hS4 : cY'.data.mem (slotAdvSite vmBase) = site) (hS5 : cY'.data.mem (slotQPtr vmBase) = qPtr) (hS6 : cY'.data.mem (slotQLen vmBase) = qLen) (hS7 : cY'.data.mem (slotOutPtr vmBase) = outPtr) :
    VMStateRel vmBase layout prog ({ stY with advSite := site, qPtr := qPtr, qLen := qLen, outPtr := outPtr, outLen := cY'.data.mem (vmBase + 8), bank0 := cA'.data.mem } : VMState) cY' := by
  have hNC : ∀ a, vmBase ≤ a → a ∉ controlSlots vmBase → cY'.data.mem a = cD.data.mem a := fun a ha => hYmemOut a (by omega)
  have hS : ∀ k, k < 4 ∨ 9 ≤ k → cY'.data.mem (vmBase + k) = cD.data.mem (vmBase + k) := fun k hk => hNC _ (by omega) (by simp [controlSlots]; omega)
  have := hWF.fnTable_ge; have := hWF.code_ge; have := hWF.callStack_ge; have := hWF.frame_ge
  exact ⟨(hS 0 (by omega)).trans hDRel.curFn, (hS 1 (by omega)).trans hDRel.pc, (hS 2 (by omega)).trans hDRel.fp, (hS 3 (by omega)).trans hDRel.hp,
    hS4, hS5, hS6, hS7, rfl, (hS 9 (by omega)).trans hDRel.csp, (hS 10 (by omega)).trans hDRel.fnTableSlot, (hS 11 (by omega)).trans hDRel.codeSlot,
    (hS 12 (by omega)).trans hDRel.callStackSlot, (hS 13 (by omega)).trans hDRel.frameSlot,
    programLoaded_congr hWF hDRel.progLoaded (fun a hlo _ => hNC a (by omega) (by simp [controlSlots]; omega)),
    callStackLoaded_congr hDRel.stackLoaded (fun a hlo _ => hNC a (by omega) (by simp [controlSlots]; omega)),
    fun a => (hNC _ (by omega) (by simp [controlSlots]; omega)).trans (hDRel.dataMem a),
    fun a ha => by
      by_cases hlt : a < addrBound
      · exact hYAR.mem_eq a hlt
      · rw [hYmemOut a (by omega) (by simp [controlSlots]; omega), hDMemAll a ha, ← hMemGe a (by omega)],
    hYqueries.trans hDRel.queriesEq⟩

private theorem ramRunWithin_runIn_split {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w lo hi T maxTime F : Nat} {p : RAMProgram r} {c : RAMCfg r} (hTLe : T ≤ maxTime) (hF : maxTime ≤ c.time + F)
    (hNN : none ∉ support (runIn (spec := spec) w RAMMacros.none p lo hi T c)) :
    ramRunWithin (spec := spec) w RAMMacros.none p maxTime F c = obind (runIn (spec := spec) w RAMMacros.none p lo hi T c) (fun c₁ => ramRunWithin (spec := spec) w RAMMacros.none p maxTime maxTime c₁) := by
  have hSp := ramRunWithin_runIn_le (spec := spec) w p lo hi T maxTime hTLe id (fun c₁ => ramRunWithin (spec := spec) w RAMMacros.none p maxTime maxTime c₁) (T - c.time) c F le_rfl hF hNN
    (fun _ _ _ hF' => by simp only [id_map]; exact ramRunWithin_eq_of_ge_rem maxTime (by omega) hF' (by omega))
  rwa [id_map] at hSp

private theorem ramRunWithin_det_block {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w lo hi T maxTime F : Nat} {p : RAMProgram r} {c c' : RAMCfg r} (hTLe : T ≤ maxTime) (hF : maxTime ≤ c.time + F)
    (hRun : runIn (spec := spec) w RAMMacros.none p lo hi T c = pure (some c')) :
    ramRunWithin (spec := spec) w RAMMacros.none p maxTime F c = ramRunWithin (spec := spec) w RAMMacros.none p maxTime maxTime c' := by
  rw [ramRunWithin_runIn_split hTLe hF (by rw [hRun]; simp), hRun, obind_pure_some]

private def CursorHostRel {rA addrBound w n vmBase T_A Q_A SpA : Nat} {pA : RAMProgram rA} {ansBG : G.Domain → Nat}
    (curSite : Nat) (cur : AdvCursor (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG)) (cH : RAMCfg (16 + rA)) (advTime : Nat) : Prop :=
  match cur with
  | .ready aSt => curSite = 0 ∧ aSt.cA.pc = 0 ∧ advTime ≤ aSt.cA.time ∧ AdvStateRel addrBound aSt.cA cH ∧ ∀ a < vmBase, cH.data.mem a = aSt.cA.data.mem a
  | .awaitingAns res => ∃ (origPc : Nat) (ptr len out outLen : Fin rA) (cA' : RAMCfg rA) (fuelA' : Nat),
      pA[origPc]? = some (.query ptr len out outLen) ∧ cA'.pc = origPc ∧ curSite = queriesBefore pA origPc + 1 ∧ advTime ≤ cA'.time ∧
      res = advResumeFn G addrBound w n T_A Q_A SpA pA ansBG ptr len out outLen cA' fuelA' ∧ ∀ i : Fin rA, cH.data.regs (shiftReg i) = cA'.data.regs i
  | .halted => True

private theorem cursorHostRel_preserve {rA addrBound w n vmBase T_A Q_A SpA curSite advTime : Nat} {pA : RAMProgram rA} {ansBG : G.Domain → Nat}
    {cur : AdvCursor (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG)} {c₁ c₂ : RAMCfg (16 + rA)} (hDisj : addrBound ≤ vmBase)
    (hCur : CursorHostRel (vmBase := vmBase) curSite cur c₁ advTime) (hRegs : ∀ i : Fin rA, c₂.data.regs (shiftReg i) = c₁.data.regs (shiftReg i))
    (hMem : ∀ aSt, cur = .ready aSt → ∀ a < vmBase, c₂.data.mem a = c₁.data.mem a) : CursorHostRel (vmBase := vmBase) curSite cur c₂ 0 := by
  cases cur with
  | halted => trivial
  | ready aSt => rcases hCur with ⟨hS, hPc, _, hAR, hM⟩; exact ⟨hS, hPc, Nat.zero_le _, ⟨fun i => (hRegs i).trans (hAR.regs_eq i), fun a ha => (hMem aSt rfl a (by omega)).trans (hAR.mem_eq a ha)⟩, fun a ha => (hMem aSt rfl a ha).trans (hM a ha)⟩
  | awaitingAns _ => rcases hCur with ⟨o, p, l, q, ol, cA', f, hPq, hPc, hS, _, hRes, hR⟩; exact ⟨o, p, l, q, ol, cA', f, hPq, hPc, hS, Nat.zero_le _, hRes, fun i => (hRegs i).trans (hR i)⟩

private def CoroHostPost {rA addrBound w n vmBase T_A Q_A SpA : Nat} {layout : VMLayout} {prog : VMProg} {pA : RAMProgram rA} {ansBG : G.Domain → Nat}
    (mode : HaltMode) (res : VMCoroResult (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG)) (outBits : List Bool) (cEnd : RAMCfg (16 + rA)) : Prop :=
  match mode, res with
  | .halt, .halted stH ptr len _ => outBits = unpackWords w stH.mem ptr len ∧ cEnd.queries = stH.queries
  | .pause backupLen, .paused stP ptr len curP => outBits = unpackWords w stP.mem ptr len ∧ cEnd.queries = stP.queries ∧
      VMStateRel vmBase layout prog stP cEnd ∧ (∀ i < backupLen, cEnd.data.mem (vmBase + 16 + i) = stP.bank0 i) ∧ CursorHostRel (vmBase := vmBase) stP.advSite curP cEnd 0
  | _, _ => False

private theorem coro_dispatch_step {rA addrBound w n vmBase T_A Q_A SpA advBase curSite advTime : Nat} {pA : RAMProgram rA} {pH : RAMProgram (16 + rA)} {layout : VMLayout} {prog : VMProg}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat} {st stY : VMState} {cur : AdvCursor (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG)}
    {aSt : AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG} {c0 c1 : RAMCfg (16 + rA)} (hDisj : addrBound ≤ vmBase) (hVm8 : Fits w (vmBase + 8)) (hQFit : Fits w (numQueries pA))
    (hDispBlk : BlockAt pH (advResumePC advBase pA) (binTreeDispatch vmBase advBase (advResumePC advBase pA) pA))
    (hRel0 : VMStateRel vmBase layout prog st c0) (hCur0 : CursorHostRel (vmBase := vmBase) curSite cur c0 advTime) (hPc1 : c1.pc = advResumePC advBase pA)
    (hRel1 : VMStateRel vmBase layout prog stY c1) (hAdvRegs1 : ∀ i : Fin (16 + rA), 16 ≤ i.val → c1.data.regs i = c0.data.regs i) (hYSite : stY.advSite = curSite)
    (hYB0 : ∀ aSt, cur = .ready aSt → ∀ a < vmBase, stY.bank0 a = st.bank0 a) (hNextEq : cursorNextASt stY cur = some aSt) :
    ∃ cD : RAMCfg (16 + rA),
      (∀ T, c1.time + 3 * (Nat.log 2 (numQueries pA + 1) + 2) ≤ T → runIn (spec := specAnsAt W ansBW) w RAMMacros.none pH (advResumePC advBase pA) (advResumePC advBase pA + (binTreeDispatch vmBase advBase (advResumePC advBase pA) pA).length) T c1 = pure (some cD)) ∧
      cD.pc = pcMap pA advBase aSt.cA.pc ∧ cD.time ≤ c1.time + 3 * (Nat.log 2 (numQueries pA + 1) + 2) ∧ cD.queries = c1.queries ∧ cD.data.mem = c1.data.mem ∧ advTime ≤ aSt.cA.time ∧
      AdvStateRel addrBound aSt.cA cD ∧ ∀ a < vmBase, cD.data.mem a = aSt.cA.data.mem a := by
  cases cur with
  | halted => simp [cursorNextASt] at hNextEq
  | ready aSt0 =>
      simp only [cursorNextASt, Option.some.injEq] at hNextEq; subst aSt0; rcases hCur0 with ⟨hS0, hPc0, hAt0, hAR0, hMem0⟩
      have hSpec := binTreeDispatch_spec_init (W := specAnsAt W ansBW) hDispBlk hVm8 hQFit (by have := ramRunHaltsAt_pc_lt aSt.hHalts; omega)
      have hPreD : c1.pc = advResumePC advBase pA ∧ c1.data.mem (slotAdvSite vmBase) = 0 := ⟨hPc1, by change c1.data.mem (vmBase + 4) = 0; rw [hRel1.advSite, hYSite, hS0]⟩
      obtain ⟨hP, hDTime⟩ := hSpec.post c1 hPreD (dispatchPost vmBase advBase pA 0 c1) (by simp)
      exact ⟨dispatchPost vmBase advBase pA 0 c1, fun T hT => hSpec.run c1 hPreD T hT, by rw [hP.1, hPc0], hDTime, hP.2.2.1, hP.2.1, hAt0,
        ⟨fun i => by rw [hP.2.2.2.2.1 i, hAdvRegs1 (shiftReg i) (by simp [shiftReg]), hAR0.regs_eq i], fun a ha => by rw [hP.2.1, hRel1.bank0Mem a (by omega), hYB0 aSt rfl a (by omega), ← hRel0.bank0Mem a (by omega), hAR0.mem_eq a ha]⟩,
        fun a ha => by rw [hP.2.1, hRel1.bank0Mem a ha, hYB0 aSt rfl a ha, ← hRel0.bank0Mem a ha, hMem0 a ha]⟩
  | awaitingAns resFn =>
      rcases hCur0 with ⟨origPc, ptrA, lenA, outA, outLenA, cA', fuelA', hPq, hPcA, hSiteA, hAtA, hResFn, hRegsA⟩
      dsimp only [cursorNextASt] at hNextEq; rw [hResFn] at hNextEq; dsimp only [advResumeFn] at hNextEq
      split_ifs at hNextEq with hCond; simp only [Option.some.injEq] at hNextEq; subst aSt
      have hSpec := binTreeDispatch_spec_resume (W := specAnsAt W ansBW) hDispBlk hVm8 hQFit hPq (by have := ramRunHaltsAt_pc_lt hCond.2.2.1; simp [advResumeCfg, hPcA] at this; exact this)
      have hPreD : c1.pc = advResumePC advBase pA ∧ c1.data.mem (slotAdvSite vmBase) = queriesBefore pA origPc + 1 := ⟨hPc1, by change c1.data.mem (vmBase + 4) = _; rw [hRel1.advSite, hYSite, hSiteA]⟩
      let cD := dispatchPost vmBase advBase pA (queriesBefore pA origPc + 1) c1; obtain ⟨hP, hDTime⟩ := hSpec.post c1 hPreD cD (by simp [cD])
      exact ⟨cD, fun T hT => hSpec.run c1 hPreD T hT, by rw [hP.1]; simp [advResumeCfg, hPcA], hDTime, hP.2.2.1, hP.2.1, by dsimp [advResumeCfg]; omega,
        ⟨fun i => by
          by_cases hi : i = outLenA
          · subst hi; rw [hP.2.2.2.2.1]; change c1.data.mem (vmBase + 8) = _; rw [hRel1.outLen]; simp [advResumeCfg]
          · rw [hP.2.2.2.2.2.1 i hi, hAdvRegs1 (shiftReg i) (by simp [shiftReg]), hRegsA i]; simp [advResumeCfg, Function.update_of_ne hi],
         fun a ha => by rw [hP.2.1, hRel1.bank0Mem a (by omega)]; rfl⟩, fun a ha => by rw [hP.2.1, hRel1.bank0Mem a ha]; rfl⟩

private def HaltBlkOk {rA : Nat} (w vmBase haltPC : Nat) (layout : VMLayout) (pH : RAMProgram (16 + rA)) : HaltMode → Prop
  | .halt => BlockAt pH haltPC (vmHaltBlock (Nat.le_add_right 16 rA))
  | .pause backupLen => BlockAt pH haltPC (vmPauseHaltBlock (Nat.le_add_right 16 rA) vmBase backupLen haltPC) ∧ 16 + backupLen ≤ layout.fnTableBase ∧ backupLen ≤ vmBase ∧ Fits w (vmBase + 16 + backupLen)

private abbrev TailLayout {rA : Nat} (vmBase loopPC vmHandlerPC haltPC advBase : Nat) (pA : RAMProgram rA) (pH : RAMProgram (16 + rA)) : Prop :=
  BlockAt pH loopPC (vmStepProg (16 + rA) (Nat.le_add_right 16 rA) vmBase (advResumePC advBase pA) loopPC haltPC) ∧
  BlockAt pH vmHandlerPC (vmYieldReturnBlock (Nat.le_add_right 16 rA) vmBase loopPC (some 1) vmHandlerPC) ∧
  BlockAt pH advBase (advBody vmBase vmHandlerPC advBase pA) ∧ BlockAt pH (advResumePC advBase pA) (binTreeDispatch vmBase advBase (advResumePC advBase pA) pA) ∧
  ¬ InR loopPC (vmDonePC loopPC + 1) (advResumePC advBase pA) ∧ ¬ InR loopPC (vmDonePC loopPC + 1) haltPC ∧
  ¬ InR vmHandlerPC (vmHandlerPC + 37) loopPC ∧ ¬ InR advBase (advBase + (advBody vmBase vmHandlerPC advBase pA).length) vmHandlerPC

private theorem coro_yield_arith {t0 t1 tD tY tL a0 aA a' T_A b0 bY bEnd disp overhead extra yf maxTime : Nat}
    (hDLe : disp + 48 ≤ overhead)
    (hTimeB : t0 + (T_A - a0) + (bEnd - b0) + overhead * yf + extra ≤ maxTime)
    (hDispStep : overhead * yf = overhead + overhead * (yf - 1))
    (hBMono : b0 ≤ bY) (hBudY : bY ≤ bEnd) (hTime1 : t1 ≤ t0 + (bY - b0))
    (hDtime : tD ≤ t1 + disp) (hAdvTimeD : a0 ≤ aA) (hTimeLeA : aA ≤ a') (hTimeMaxA : a' ≤ T_A)
    (hYtime : tY ≤ tD + (a' - aA) + 12) (hLtime : tL ≤ tY + 36) :
    (tL + (T_A - a') + (bEnd - bY) + overhead * (yf - 1) + extra ≤ maxTime) ∧ (tY + 36 ≤ maxTime) := by
  omega

private theorem vmRunWithAdv_host_sim {rA addrBound w n vmBase T_A Q_A SpA D_A loopPC vmHandlerPC haltPC advBase maxAnsWords : Nat}
    {pA : RAMProgram rA} {pH : RAMProgram (16 + rA)} {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat} (mode : HaltMode)
    (hw64 : 64 ≤ w) (hDisj : addrBound ≤ vmBase) (hWF : layout.WellFormed prog) (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hVm8 : Fits w (vmBase + 8)) (hQFit : Fits w (numQueries pA)) (hNumQLe : numQueries pA ≤ D_A)
    (hTail : TailLayout vmBase loopPC vmHandlerPC haltPC advBase pA pH) (hHaltBlk : HaltBlkOk w vmBase haltPC layout pH mode) :
    ∀ (yieldFuel stepFuel : Nat) (st : VMState) (curSite : Nat) (cur : AdvCursor (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG)) (c0 : RAMCfg (16 + rA)) (advTime budgetEnd maxTime F : Nat),
      c0.pc = loopPC → st.advSite = curSite → VMStateRel vmBase layout prog st c0 → CursorHostRel (vmBase := vmBase) curSite cur c0 advTime → advTime ≤ T_A →
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords (advBurst G addrBound w n T_A Q_A SpA pA ansBG) yieldFuel stepFuel st curSite cur →
      none ∉ support (vmRunWithAdv (W := specAnsAt W ansBW) w prog (advBurst G addrBound w n T_A Q_A SpA pA ansBG) yieldFuel stepFuel st cur) →
      (∀ res, some res ∈ support (vmRunWithAdv (W := specAnsAt W ansBW) w prog (advBurst G addrBound w n T_A Q_A SpA pA ansBG) yieldFuel stepFuel st cur) → mode.matchesRes res ∧ vmBudget maxAnsWords (vmCoroState res) ≤ budgetEnd) →
      c0.time + (T_A - advTime) + (budgetEnd - vmBudget maxAnsWords st) + dispatchOverhead D_A * (yieldFuel - 1) + mode.extraSteps ≤ maxTime → maxTime ≤ c0.time + F →
      ∃ m : OracleComp (unifSpec + specAnsAt W ansBW) (Option (VMCoroResult (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG) × (List Bool × RAMCfg (16 + rA)))),
        (Option.map Prod.fst) <$> m = vmRunWithAdv (W := specAnsAt W ansBW) w prog (advBurst G addrBound w n T_A Q_A SpA pA ansBG) yieldFuel stepFuel st cur ∧
        (Option.map Prod.snd) <$> m = ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none pH maxTime F c0 ∧
        ∀ res outBits cEnd, some (res, (outBits, cEnd)) ∈ support m → CoroHostPost (vmBase := vmBase) (layout := layout) (prog := prog) mode res outBits cEnd := by
  obtain ⟨hStepBlk, hRetBlk, hBodyBlk, hDispBlk, hAdvOut, hHaltOut, hLoopOutRet, hHandlerOutAdv⟩ := hTail
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA; let burst := advBurst G addrBound w n T_A Q_A SpA pA ansBG
  have hFit1 : Fits w 1 := by unfold Fits; have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw64; omega
  have hRetLen : (vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC).length = 37 := vmYieldReturnBlock_length ..
  have hLogLe : Nat.log 2 (numQueries pA + 1) ≤ Nat.log 2 (D_A + 1) := Nat.log_mono_right (Nat.add_le_add_right hNumQLe 1)
  have hDLe : 3 * (Nat.log 2 (numQueries pA + 1) + 2) + 48 ≤ dispatchOverhead D_A := by unfold dispatchOverhead; omega
  intro yieldFuel; induction yieldFuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hNN _ _ _; exact absurd (by simp [vmRunWithAdv]) hNN
  | succ yf ih =>
      intro stepFuel st curSite cur c0 advTime budgetEnd maxTime F hpc0 hSiteEq hRel0 hCur0 hAdvLe hSafe hNN hPost hTimeB hFuelB
      simp only [Nat.add_sub_cancel] at hTimeB; rcases hSafe with ⟨hRunSafe, hYieldSafe⟩
      have hLiftStep : ∀ res1 x, some res1 ∈ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st) → x ∈ support (coroStepCont (W := specAnsAt W ansBW) w prog burst yf stepFuel st cur res1) →
          x ∈ support (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) stepFuel st cur) := fun res1 x h1 h2 => by rw [vmRunWithAdv_succ_eq]; unfold obind; rw [mem_support_bind_iff]; exact ⟨some res1, h1, h2⟩
      have hRunNN : none ∉ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st) := fun h => hNN (by rw [vmRunWithAdv_succ_eq]; unfold obind; rw [mem_support_bind_iff]; exact ⟨none, h, by simp⟩)
      have hRunNoRun : ∀ st', some (.running st') ∉ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st) := fun st' h => hNN (hLiftStep (.running st') none h (by simp [coroStepCont]))
      have hRunBud : ∀ res, some res ∈ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st) → vmBudget maxAnsWords (vmResultState res) ≤ budgetEnd := fun res hRes => by
        cases res with
        | running st' => exact absurd hRes (hRunNoRun st')
        | halted stH ptr len => exact (hPost (.halted stH ptr len cur) (hLiftStep _ (some (.halted stH ptr len cur)) hRes (by simp [coroStepCont]))).2
        | paused stP ptr len => exact (hPost (.paused stP ptr len cur) (hLiftStep _ (some (.paused stP ptr len cur)) hRes (by simp [coroStepCont]))).2
        | yielded stY =>
            dsimp only [vmResultState]; cases hN : cursorNextASt stY cur with | none => exact absurd (hLiftStep _ none hRes (by simp [coroStepCont, hN])) hNN | some aSt =>
              obtain ⟨op?, hOp⟩ := support_specAnsAt_nonempty (W := W) (ansB := ansBW) hNE (simulateQ (liftCoins (specAnsAt W ansBW)) (burst aSt))
              have hLiftOp : ∀ x ∈ support (coroOpCont (W := specAnsAt W ansBW) w prog burst yf (stepFuel - (stY.steps - st.steps)) stY op?), x ∈ support (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) stepFuel st cur) :=
                fun x hx => hLiftStep _ x hRes (by simp only [coroStepCont, hN, mem_support_bind_iff]; exact ⟨op?, hOp, hx⟩)
              cases op? with | none => exact absurd (hLiftOp none (by simp [coroOpCont])) hNN | some op =>
                obtain ⟨x, hx⟩ := support_specAnsAt_nonempty hNE (coroOpCont (W := specAnsAt W ansBW) w prog burst yf (stepFuel - (stY.steps - st.steps)) stY (some op))
                cases x with | none => exact absurd (hLiftOp none hx) hNN | some rFin =>
                  have h2 := (hPost rFin (hLiftOp (some rFin) hx)).2
                  cases op <;> (have h1 := vmRunWithAdv_budget_mono (maxAnsWords := maxAnsWords) yf _ _ _ rFin hx; rw [vmBudget_setYieldRegs] at h1; omega)
      obtain ⟨m1, hm1Fst, hm1Snd, hm1Post⟩ := vmRun_host_sim (W := W) hr hNE hStepBlk hAdvOut hHaltOut stepFuel st c0 budgetEnd hpc0 hRel0 hRunSafe hRunNN hRunNoRun hRunBud
      let T1 := c0.time + (budgetEnd - vmBudget maxAnsWords st); have hT1Le : T1 ≤ maxTime := by dsimp [T1]; omega
      have hm1SndEq := hm1Snd T1 le_rfl
      have hRunInNN : none ∉ support (runIn (spec := specAnsAt W ansBW) w RAMMacros.none pH loopPC (vmDonePC loopPC + 1) T1 c0) := by
        rw [← hm1SndEq, support_map]; rintro ⟨x, hx, hNone⟩; cases x with | none => exact hRunNN (by rw [← hm1Fst, support_map]; exact ⟨none, hx, rfl⟩) | some _ => simp at hNone
      have hInRun : ∀ res c1, some (res, c1) ∈ support m1 → some res ∈ support (vmRun (W := specAnsAt W ansBW) w prog stepFuel st) := fun res c1 h => by rw [← hm1Fst, support_map]; exact ⟨some (res, c1), h, rfl⟩
      have hContEx : ∀ (p1 : VMResult × RAMCfg (16 + rA)),
          ∃ k : OracleComp (unifSpec + specAnsAt W ansBW) (Option (VMCoroResult (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG) × (List Bool × RAMCfg (16 + rA)))),
            some p1 ∈ support m1 → (Option.map Prod.fst) <$> k = coroStepCont (W := specAnsAt W ansBW) w prog burst yf stepFuel st cur p1.1 ∧
            (∀ F', maxTime ≤ p1.2.time + F' → (Option.map Prod.snd) <$> k = ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none pH maxTime F' p1.2) ∧
            ∀ res outBits cEnd, some (res, (outBits, cEnd)) ∈ support k → CoroHostPost (vmBase := vmBase) (layout := layout) (prog := prog) mode res outBits cEnd := by
        intro ⟨res1, c1⟩; by_cases hMem : some (res1, c1) ∈ support m1
        · have hR1 := hInRun res1 c1 hMem; obtain ⟨hRes1, hNR1, hBMono1, hTime1, hHalt1, hPauseSite1, hYieldFit1, hAdvRegs1⟩ := hm1Post res1 c1 hMem
          cases res1 with
          | running st1 => exact absurd rfl (hNR1 st1)
          | halted stH ptr len =>
              have hModeH := (hPost (.halted stH ptr len cur) (hLiftStep _ (some (.halted stH ptr len cur)) hR1 (by simp [coroStepCont]))).1
              cases mode with | pause _ => exact False.elim hModeH | halt =>
                obtain ⟨hHTime, hHFit⟩ := hHalt1 stH ptr len (Or.inl rfl); have hBudH := hRunBud _ hR1; dsimp [vmResultState] at hBMono1 hBudH
                have hHStep := vmHalt_step (W := specAnsAt W ansBW) (M := RAMMacros.none) hr hHaltBlk (Or.inl hRes1) hHFit
                let cEnd : RAMCfg (16 + rA) := { c1 with time := c1.time + 1 + wordsFor w len, touched := c1.touched ∪ Finset.Ico (vmBase + layout.frameBase + ptr) (vmBase + layout.frameBase + ptr + wordsFor w len) }
                refine ⟨pure (some (.halted stH ptr len cur, (unpackWords w stH.mem ptr len, cEnd))), fun _ => ⟨by simp [coroStepCont], fun F' hF' => ?_, fun _ _ _ hE => by
                  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hE; rcases hE with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, hRes1.2.1.queriesEq⟩⟩⟩
                cases F' with | zero => dsimp at hF'; omega | succ _ =>
                  rw [ramRunWithin_succ]
                  have hHaltAt : pH[c1.pc]? = some (.halt (vmReg hr 1 (by omega)) (vmReg hr 2 (by omega))) := hRes1.1 ▸ hHaltBlk.singleton
                  have hPre : c1.time + ramInstrPreCost w RAMMacros.none (.halt (vmReg hr 1 (by omega)) (vmReg hr 2 (by omega))) c1.data.regs ≤ maxTime := by simp only [ramInstrPreCost, hRes1.2.2.2.2]; omega
                  have hSW : ramStepWithin (spec := specAnsAt W ansBW) w RAMMacros.none maxTime pH c1 = pure (.halt (unpackWords w stH.mem ptr len) cEnd) := by
                    simp only [ramStepWithin, hHaltAt, hPre, ↓reduceIte, hHStep, pure_bind]; simp [cEnd, show c1.time + 1 + wordsFor w len ≤ maxTime by omega]
                  rw [hSW, pure_bind]; simp
          | paused stP ptr len =>
              have hModeP := (hPost (.paused stP ptr len cur) (hLiftStep _ (some (.paused stP ptr len cur)) hR1 (by simp [coroStepCont]))).1
              cases mode with | halt => exact False.elim hModeP | pause backupLen =>
                rcases hHaltBlk with ⟨hPBlk, hBkFits, hBkVm, hFitBk⟩; obtain ⟨hPTime, hPFit⟩ := hHalt1 stP ptr len (Or.inr rfl)
                have hBudP := hRunBud _ hR1; dsimp [vmResultState] at hBudP; have hPSite : stP.advSite = curSite := (hPauseSite1 stP ptr len rfl).trans hSiteEq
                have hPB0 := hYieldSafe (some (.paused stP ptr len)) hR1; have hPBud : c1.time + 7 * backupLen + 7 + wordsFor w len ≤ maxTime := by simp [HaltMode.extraSteps] at hTimeB; omega
                obtain ⟨cEnd, hPEq, _, _, hPRel, hPBk, hPAdvRegs⟩ := vmPauseHaltBlock_spec (spec := specAnsAt W ansBW) hr hw64 hWF hPBlk hBkFits hBkVm hRes1.1 hRes1.2.1 hRes1.2.2.2.1 hRes1.2.2.2.2 hPFit hFitBk hPBud (F := maxTime) (by omega)
                exact ⟨pure (some (.paused stP ptr len cur, (unpackWords w stP.mem ptr len, cEnd))), fun _ => ⟨by simp [coroStepCont],
                  fun F' hF' => by simp [(ramRunWithin_eq_of_ge_rem maxTime (by omega) hF' (by omega)).trans hPEq], fun _ _ _ hE => by
                    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hE; rcases hE with ⟨rfl, rfl, rfl⟩
                    exact ⟨rfl, hPRel.queriesEq, hPRel, hPBk, hPSite.symm ▸ cursorHostRel_preserve hDisj hCur0 (fun i => (hPAdvRegs (shiftReg i) (by simp [shiftReg])).trans (hAdvRegs1 (shiftReg i) (by simp [shiftReg]))) (fun _ hEq a ha => by subst hEq; rw [hPRel.bank0Mem a ha, hPB0 a ha, hRel0.bank0Mem a ha])⟩⟩⟩
          | yielded stY =>
              obtain ⟨hYSite, hYB0, hYContSafe⟩ := hYieldSafe (some (.yielded stY)) hR1; obtain ⟨hYFitFP, hYStackCap⟩ := hYieldFit1 stY rfl
              have hBudY := hRunBud _ hR1; dsimp only [vmResultState] at hBudY hTime1 hBMono1
              obtain ⟨aSt, hNextEq⟩ : ∃ aSt, cursorNextASt stY cur = some aSt := by cases hN : cursorNextASt stY cur with | none => exact absurd (hLiftStep _ none hR1 (by simp [coroStepCont, hN])) hNN | some aSt => exact ⟨aSt, rfl⟩
              have hYContSafeA : ∀ op? ∈ support (burst aSt), match op? with
                  | none => True
                  | some (.query site qPtr qLen outPtr b0 res) => VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf (stepFuel - (stY.steps - st.steps)) (setYieldRegs stY site qPtr qLen outPtr 0 b0) site (.awaitingAns res)
                  | some (.halt aPtr aLen b0) => VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst yf (stepFuel - (stY.steps - st.steps)) (setYieldRegs stY 0 aPtr aLen 0 0 b0) 0 .halted := fun op? hop => by
                cases cur with
                | halted => simp [cursorNextASt] at hNextEq
                | ready a0 => simp only [cursorNextASt, Option.some.injEq] at hNextEq; subst a0; have h := hYContSafe op? hop; cases op? with | none => trivial | some op => cases op <;> exact h
                | awaitingAns _ => dsimp only [cursorNextASt] at hNextEq; dsimp only at hYContSafe; rw [hNextEq] at hYContSafe; have h := hYContSafe op? hop; cases op? with | none => trivial | some op => cases op <;> exact h
              have hYfPos : 1 ≤ yf := by
                cases yf with
                | succ _ => omega
                | zero =>
                  obtain ⟨op?, hOp⟩ := support_specAnsAt_nonempty (W := W) (ansB := ansBW) hNE (simulateQ (liftCoins (specAnsAt W ansBW)) (burst aSt))
                  exfalso; apply hNN; refine hLiftStep _ none hR1 ?_; simp only [coroStepCont, hNextEq, mem_support_bind_iff]
                  exact ⟨op?, hOp, by cases op? with | none => simp [coroOpCont] | some op => cases op <;> simp [coroOpCont, vmRunWithAdv]⟩
              obtain ⟨cD, hDispRun, hDpc, hDtime, hDqueries, hDmem, hAdvTimeD, hDAR, hDMemAll⟩ := coro_dispatch_step (W := W) (ansBW := ansBW) hDisj hVm8 hQFit hDispBlk hRel0 hCur0 hRes1.1 hRes1.2 hAdvRegs1 hYSite (fun _ hEq => by subst hEq; exact hYB0) hNextEq
              have hDRelY := vmStateRel_of_mem_eq hRes1.2 hDmem hDqueries
              have hDispMul : dispatchOverhead D_A ≤ dispatchOverhead D_A * yf := Nat.le_mul_of_pos_right _ (by omega)
              have hTDisp : c1.time + 3 * (Nat.log 2 (numQueries pA + 1) + 2) ≤ maxTime := by omega
              have hBurstSafe := (ramRunHaltsAt_advBurstSafe (bt := ∅) aSt.hHalts).1
              let T_adv := cD.time + (T_A - aSt.cA.time) + 12; have hTAdv : T_adv ≤ maxTime := by dsimp [T_adv]; omega
              have hAdvSim := advTrampoline_sim_until_yield (W := specAnsAt W ansBW) (maxTime := T_A) (T_H := T_adv) hBodyBlk hHandlerOutAdv hVm8 hQFit hBurstSafe hDAR hDpc le_rfl
              have hAdvPost := advRunUntilYield_post hBurstSafe (bt := ∅) (by simp) (by simp)
              have hAdvMemGe := advRunUntilYield_mem_eq_of_ge hBurstSafe (bt := ∅)
              have hDispStep : dispatchOverhead D_A * yf = dispatchOverhead D_A + dispatchOverhead D_A * (yf - 1) := by conv_lhs => rw [show yf = 1 + (yf - 1) by omega, Nat.mul_add, Nat.mul_one]
              have hYieldCont : ∀ (y : AdvYield rA),
                  ∃ ky : OracleComp (unifSpec + specAnsAt W ansBW) (Option (VMCoroResult (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG) × (List Bool × RAMCfg (16 + rA)))),
                    y ∈ support (advRunUntilYield w pA T_A aSt.fuelA aSt.cA ∅) →
                    (Option.map Prod.fst) <$> ky = coroOpCont (W := specAnsAt W ansBW) w prog burst yf (stepFuel - (stY.steps - st.steps)) stY (advYieldToOp G addrBound w n T_A Q_A SpA pA ansBG aSt.fuelA aSt.cA y) ∧
                    (∃ cY', embedYieldCfg vmBase vmHandlerPC addrBound aSt.cA cD y = some cY' ∧ ∀ F', maxTime ≤ cY'.time + F' → (Option.map Prod.snd) <$> ky = ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none pH maxTime F' cY') ∧
                    ∀ res outBits cEnd, some (res, (outBits, cEnd)) ∈ support ky → CoroHostPost (vmBase := vmBase) (layout := layout) (prog := prog) mode res outBits cEnd := by
                intro y; by_cases hy : y ∈ support (advRunUntilYield w pA T_A aSt.fuelA aSt.cA ∅)
                · have hyP := hAdvPost y hy; have hyM := hAdvMemGe y hy
                  have hOpMem : advYieldToOp G addrBound w n T_A Q_A SpA pA ansBG aSt.fuelA aSt.cA y ∈ support (burst aSt) := by simp only [burst, advBurst, support_map]; exact ⟨y, hy, rfl⟩
                  have hLiftY : ∀ x ∈ support (coroOpCont (W := specAnsAt W ansBW) w prog burst yf (stepFuel - (stY.steps - st.steps)) stY (advYieldToOp G addrBound w n T_A Q_A SpA pA ansBG aSt.fuelA aSt.cA y)),
                      x ∈ support (vmRunWithAdv (W := specAnsAt W ansBW) w prog burst (yf + 1) stepFuel st cur) := fun x hx =>
                    hLiftStep _ x hR1 (by simp only [coroStepCont, hNextEq, mem_support_bind_iff]; exact ⟨_, (by rw [liftCoins_eq_ramLiftCoins, support_simulateQ_ramLiftCoins_iff]; exact hOpMem), hx⟩)
                  cases y with
                  | fault => exact False.elim hyP
                  | query siteIdx ptrA lenA outA outLenA cA' bt' =>
                      rcases hyP with ⟨hPq, hSiteY, hTimeLeA, hTimeMaxA, _, _, _⟩
                      obtain ⟨cY', hEmb⟩ : ∃ cY', embedYieldCfg vmBase vmHandlerPC addrBound aSt.cA cD (.query siteIdx ptrA lenA outA outLenA cA' bt') = some cY' := ⟨_, rfl⟩
                      obtain ⟨hYpc, hYqueries, _, hYmemOut, hYtime, hYAR, hS4, hS5, hS6, hS7, _, _⟩ := embedYieldCfg_frame hDisj hEmb
                      obtain ⟨cLoop', hRetRun, hLpc, hLtime, _, hLRel, hLAdvRegs⟩ := vmYieldReturnBlock_spec (spec := specAnsAt W ansBW) (M := RAMMacros.none) hr hw64 (some 1) hWF hRetBlk (hRetLen ▸ hLoopOutRet) stY (siteIdx + 1) (cA'.data.regs ptrA) (cA'.data.regs lenA) (cA'.data.regs outA) cA'.data.mem hYFitFP hYStackCap hFit1 cY' hYpc (vmStateRel_after_embed hDisj hWF hDRelY hDMemAll hyM hYAR hYmemOut hYqueries hS4 hS5 hS6 hS7)
                      have ⟨hNextT, hY36⟩ := coro_yield_arith hDLe hTimeB hDispStep hBMono1 hBudY hTime1 hDtime hAdvTimeD hTimeLeA hTimeMaxA (Nat.le_of_eq hYtime) hLtime
                      obtain ⟨mNext, hmNextFst, hmNextSnd, hmNextPost⟩ := ih (stepFuel - (stY.steps - st.steps)) _ (siteIdx + 1) (.awaitingAns (advResumeFn G addrBound w n T_A Q_A SpA pA ansBG ptrA lenA outA outLenA cA' (aSt.fuelA - (cA'.time - aSt.cA.time)))) cLoop' cA'.time budgetEnd maxTime maxTime hLpc rfl (by simpa [Nat.succ_ne_zero] using hLRel)
                        ⟨cA'.pc, ptrA, lenA, outA, outLenA, cA', aSt.fuelA - (cA'.time - aSt.cA.time), hPq, rfl, congrArg (· + 1) hSiteY, le_rfl, rfl, fun i => (hLAdvRegs (shiftReg i) (by simp [shiftReg])).trans (hYAR.regs_eq i)⟩ hTimeMaxA (hYContSafeA _ hOpMem) (fun h => hNN (hLiftY none h)) (fun r hr => hPost r (hLiftY (some r) hr)) ((vmBudget_setYieldRegs ..).symm ▸ hNextT) (Nat.le_add_left maxTime cLoop'.time)
                      exact ⟨mNext, fun _ => ⟨hmNextFst, ⟨cY', hEmb, fun F' hF' => by rw [hmNextSnd]; exact (ramRunWithin_det_block hY36 hF' (hRetRun (cY'.time + 36) le_rfl)).symm⟩, hmNextPost⟩⟩
                  | halt ptrA lenA cA' bt' =>
                      rcases hyP with ⟨_, hTimeLeA, hTimeMaxA, _, _, _⟩
                      obtain ⟨cY', hEmb⟩ : ∃ cY', embedYieldCfg vmBase vmHandlerPC addrBound aSt.cA cD (.halt ptrA lenA cA' bt') = some cY' := ⟨_, rfl⟩
                      obtain ⟨hYpc, hYqueries, _, hYmemOut, hYtime, hYAR, hS4, hS5, hS6, _⟩ := embedYieldCfg_frame hDisj hEmb
                      obtain ⟨cLoop', hRetRun, hLpc, hLtime, _, hLRel, _⟩ := vmYieldReturnBlock_spec (spec := specAnsAt W ansBW) (M := RAMMacros.none) hr hw64 (some 1) hWF hRetBlk (hRetLen ▸ hLoopOutRet) stY 0 (cA'.data.regs ptrA) (cA'.data.regs lenA) (cY'.data.mem (vmBase + 7)) cA'.data.mem hYFitFP hYStackCap hFit1 cY' hYpc (vmStateRel_after_embed hDisj hWF hDRelY hDMemAll hyM hYAR hYmemOut hYqueries hS4 hS5 hS6 rfl)
                      have ⟨hNextT, hY36⟩ := coro_yield_arith hDLe hTimeB hDispStep hBMono1 hBudY hTime1 hDtime hAdvTimeD hTimeLeA hTimeMaxA (Nat.le_trans (Nat.le_of_eq hYtime) (Nat.add_le_add_left (by decide) _)) hLtime
                      obtain ⟨mNext, hmNextFst, hmNextSnd, hmNextPost⟩ := ih (stepFuel - (stY.steps - st.steps)) _ 0 .halted cLoop' cA'.time budgetEnd maxTime maxTime hLpc rfl (by simpa using hLRel) trivial hTimeMaxA (hYContSafeA _ hOpMem) (fun h => hNN (hLiftY none h)) (fun r hr => hPost r (hLiftY (some r) hr)) ((vmBudget_setYieldRegs ..).symm ▸ hNextT) (Nat.le_add_left maxTime cLoop'.time)
                      exact ⟨mNext, fun _ => ⟨hmNextFst, ⟨cY', hEmb, fun F' hF' => by rw [hmNextSnd]; exact (ramRunWithin_det_block hY36 hF' (hRetRun (cY'.time + 36) le_rfl)).symm⟩, hmNextPost⟩⟩
                · exact ⟨pure none, fun h => absurd h hy⟩
              choose ky hkySpec using hYieldCont; let mBurst := simulateQ (ramLiftCoins (specAnsAt W ansBW)) (advRunUntilYield w pA T_A aSt.fuelA aSt.cA ∅) >>= ky
              refine ⟨mBurst, fun _ => ⟨?_, fun F' hF' => ?_, fun res outBits cEnd hE => ?_⟩⟩
              · simp only [coroStepCont, hNextEq, mBurst, burst, advBurst, liftCoins_eq_ramLiftCoins, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_pure, bind_assoc, Function.comp_apply, pure_bind]
                exact bind_congr_support fun y hy => by simpa [map_eq_bind_pure_comp] using (hkySpec y ((support_simulateQ_ramLiftCoins_iff _ _).mp hy)).1
              · rw [ramRunWithin_det_block hTDisp hF' (hDispRun (c1.time + 3 * (Nat.log 2 (numQueries pA + 1) + 2)) le_rfl)]
                have hAdvNN : none ∉ support (runIn (spec := specAnsAt W ansBW) w RAMMacros.none pH advBase (advBase + (advBody vmBase vmHandlerPC advBase pA).length) T_adv cD) := by
                  rw [hAdvSim, mem_support_bind_iff]; rintro ⟨y, hy, hN⟩; obtain ⟨_, hEmb, _⟩ := (hkySpec y ((support_simulateQ_ramLiftCoins_iff _ _).mp hy)).2.1; simp [hEmb] at hN
                rw [ramRunWithin_runIn_split hTAdv (by omega) hAdvNN, hAdvSim]; simp only [mBurst, obind, map_eq_bind_pure_comp, bind_assoc, pure_bind]
                exact bind_congr_support fun y hy => by obtain ⟨_, hEmb, hRunY⟩ := (hkySpec y ((support_simulateQ_ramLiftCoins_iff _ _).mp hy)).2.1; rw [hEmb]; simpa [map_eq_bind_pure_comp] using hRunY maxTime (by omega)
              · rw [mem_support_bind_iff] at hE; obtain ⟨y, hy, hky⟩ := hE; exact (hkySpec y ((support_simulateQ_ramLiftCoins_iff _ _).mp hy)).2.2 res outBits cEnd hky
        · exact ⟨pure none, fun h => absurd h hMem⟩
      choose k hkSpec using hContEx
      refine ⟨obind m1 k, by rw [obind_map_fst m1 k _ (fun p h => (hkSpec p h).1), hm1Fst, ← vmRunWithAdv_succ_eq],
        by rw [ramRunWithin_runIn_split hT1Le hFuelB hRunInNN, ← hm1SndEq]; exact obind_map_snd m1 k _ (fun p h => (hkSpec p h).2.1 maxTime (by omega)),
        fun res outBits cEnd hm => by obtain ⟨p1, hm1, hk⟩ := mem_support_obind hm; exact (hkSpec p1 hm1).2.2 res outBits cEnd hk⟩

end CoroHelpers

/-! ## 5. Linked Host Programs & Description-Bit Bounds -/

/-- Linked 1-stage native host program (`vmBootLoader ++ initInputCopy1 ++ vmStepProg ++ `vmYieldReturnBlock` ++ `vmHaltBlock` ++ `compileAdvTrampoline`). -/
@[expose] def linkedProgram1 {rA : Nat} (w vmBase : Nat) (layout : VMLayout) (prog : VMProg) (entryFnId fp₀ hp₀ : Nat) (pA : RAMProgram rA) : RAMProgram (16 + rA) :=
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA; let bLen := bootLen prog; let loopPC := bLen + 44
  let vmHandlerPC := loopPC + vmStepBodyLen + 1; let haltPC := vmHandlerPC + 37; let advBase := haltPC + 1
  vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀ ++ initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ bLen ++
  vmStepProg (16 + rA) hr vmBase (advResumePC advBase pA) loopPC haltPC ++ vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC ++ vmHaltBlock hr ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA

/-- Linked Stage-1 pausing native host program (replaces `vmHaltBlock` with `vmPauseHaltBlock`). -/
@[expose] def linkedProgram2Stage1 {rA : Nat} (w vmBase : Nat) (layout : VMLayout) (prog : VMProg) (fn1Id fp₀ hp₀ backupLen : Nat) (pA : RAMProgram rA) : RAMProgram (16 + rA) :=
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA; let bLen := bootLen prog; let loopPC := bLen + 44
  let vmHandlerPC := loopPC + vmStepBodyLen + 1; let haltPC := vmHandlerPC + 37; let advBase := haltPC + 13
  vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀ ++ initInputCopy1 hr w vmBase layout fn1Id fp₀ hp₀ bLen ++
  vmStepProg (16 + rA) hr vmBase (advResumePC advBase pA) loopPC haltPC ++ vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC ++ vmPauseHaltBlock hr vmBase backupLen haltPC ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA

/-- Linked Stage-2 resuming native host program (`stage2Prelude` without re-booting `prog`). -/
@[expose] def linkedProgram2Stage2 {rA : Nat} (w vmBase : Nat) (layout : VMLayout) (fn2Id fp₀ backupLen : Nat) (pA : RAMProgram rA) : RAMProgram (16 + rA) :=
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA; let loopPC := 52; let vmHandlerPC := loopPC + vmStepBodyLen + 1; let haltPC := vmHandlerPC + 37; let advBase := haltPC + 1
  stage2Prelude hr w vmBase layout fn2Id fp₀ backupLen 0 ++ vmStepProg (16 + rA) hr vmBase (advResumePC advBase pA) loopPC haltPC ++
  vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC ++ vmHaltBlock hr ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA

private theorem lt_two_pow_natToBits_length : ∀ n : Nat, n < 2 ^ (MainSecurity.natToBits n).length
  | 0 => by simp [MainSecurity.natToBits]
  | n + 1 => by have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (by omega) (by omega); have := lt_two_pow_natToBits_length ((n + 1) / 2); rw [MainSecurity.natToBits]; simp only [List.length_cons, Nat.pow_succ]; omega

private theorem natFieldBits_add16_le (rA : Nat) : natFieldBits (16 + rA) ≤ natFieldBits rA + 10 := by
  have := lt_two_pow_natToBits_length rA; have : 1 ≤ 2 ^ (MainSecurity.natToBits rA).length := Nat.one_le_two_pow
  have hB := natFieldBits_le_of_lt_pow (n := 16 + rA) (k := (MainSecurity.natToBits rA).length + 5) (by rw [Nat.pow_add]; omega); unfold natFieldBits at hB ⊢; omega

private theorem length_le_ramProgramBits {r : Nat} (p : RAMProgram r) : p.length ≤ ramProgramBits p := by
  have hSum : ∀ l : RAMProgram r, l.length ≤ (l.map ramInstrBits).sum := fun l => by
    induction l with | nil => simp | cons ins _ ih =>
      have : 4 ≤ ramInstrBits ins := by cases ins with | branch cnd _ => cases cnd <;> simp [ramInstrBits] <;> omega | _ => simp only [ramInstrBits]; omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  unfold ramProgramBits; have := hSum p; omega

private theorem wordsFor_mono {w a b : Nat} (h : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  by_cases hw : w = 0
  · simp [wordsFor, hw]
  · simp only [wordsFor, hw, ↓reduceIte]; exact Nat.div_le_div_right (by omega)

private theorem packBitsAux_length_le (w : Nat) : ∀ (k : Nat) (bs : List Bool), (MainSecurity.packBitsAux w k bs).length ≤ k
  | 0, _ | _ + 1, [] => by simp [MainSecurity.packBitsAux]
  | k + 1, b :: bs => by simp only [MainSecurity.packBitsAux, List.length_cons]; have := packBitsAux_length_le w k ((b :: bs).drop w); omega

private theorem packBits_length_le (w : Nat) (bs : List Bool) : (packBits w bs).length ≤ wordsFor w bs.length := packBitsAux_length_le w _ bs

private theorem map_ramInstrBits_emitWordList {r : Nat} (hr : 16 ≤ r) (ws : List Nat) : (emitWordList hr ws).map ramInstrBits = (emitWordList (r := 16) le_rfl ws).map ramInstrBits := by
  induction ws with | nil => rfl | cons _ _ ih => simp only [emitWordList, List.map_append, ih]; rfl

private theorem map_ramInstrBits_vmBootLoader {r : Nat} (hr : 16 ≤ r) (prog : VMProg) (vmBase fnTableBase codeBase callStackBase frameBase initHP : Nat) :
    (vmBootLoader hr prog vmBase fnTableBase codeBase callStackBase frameBase initHP).map ramInstrBits = (vmBootLoader (r := 16) le_rfl prog vmBase fnTableBase codeBase callStackBase frameBase initHP).map ramInstrBits := by
  simp only [vmBootLoader, emitRegion, List.map_append, map_ramInstrBits_emitWordList]; rfl

private theorem map_ramInstrBits_dispatchNode {r : Nat} (hr : 16 ≤ r) {k t : Nat} {hk : k < 16} {ht : t < 16} {mid o : Nat}
    {ge₁ lt₁ : Nat → RAMProgram r} {ge₂ lt₂ : Nat → RAMProgram 16} (hge : ∀ o', (ge₁ o').map ramInstrBits = (ge₂ o').map ramInstrBits) (hlt : ∀ o', (lt₁ o').map ramInstrBits = (lt₂ o').map ramInstrBits) :
    (dispatchNode (vmReg hr k hk) (vmReg hr t ht) mid o ge₁ lt₁).map ramInstrBits = (dispatchNode (vmReg le_rfl k hk) (vmReg le_rfl t ht) mid o ge₂ lt₂).map ramInstrBits := by
  have hlen : (ge₁ (o + 2)).length = (ge₂ (o + 2)).length := by simpa using congrArg List.length (hge (o + 2))
  simp only [dispatchNode, List.map_append, List.map_cons, List.map_nil, ramInstrBits, vmReg, hlen, hge, hlt]

private theorem map_ramInstrBits_vmStepProg {r : Nat} (hr : 16 ≤ r) (vmBase advResumePC loopPC haltPC : Nat) :
    (vmStepProg r hr vmBase advResumePC loopPC haltPC).map ramInstrBits = (vmStepProg 16 le_rfl vmBase advResumePC loopPC haltPC).map ramInstrBits := by
  have hOp2 : ∀ o, (op2Prog hr vmBase (vmDonePC loopPC) o).map ramInstrBits = (op2Prog le_rfl vmBase (vmDonePC loopPC) o).map ramInstrBits := fun o => by
    simp only [op2Prog, op2Dispatch, List.map_append]; refine congrArg₂ (· ++ ·) rfl ?_; repeat' (first | apply map_ramInstrBits_dispatchNode hr <;> intro _ | rfl)
  have hOp14 : ∀ o, (op14Prog hr vmBase (vmDonePC loopPC) o).map ramInstrBits = (op14Prog le_rfl vmBase (vmDonePC loopPC) o).map ramInstrBits := fun o => by
    simp only [op14Prog, op14Dispatch, List.map_append]; refine congrArg₂ (· ++ ·) rfl ?_; repeat' (first | apply map_ramInstrBits_dispatchNode hr <;> intro _ | rfl)
  simp only [vmStepProg, vmStepBody, opcodeDispatch, List.map_append]; refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) rfl
  repeat' (first | apply map_ramInstrBits_dispatchNode hr <;> intro _ | exact hOp2 _ | exact hOp14 _ | rfl)

private theorem ramProgramBits_withTail_le {rA vmBase loopPC D_A preBits haltBits : Nat} {pre haltBlk : RAMProgram (16 + rA)} {pA : RAMProgram rA}
    (hVm192 : vmBase + 16 < 2 ^ 192) (hPreLen : pre.length = loopPC) (hLoopB : loopPC < 2 ^ 32 + 64) (hHaltLen : haltBlk.length ≤ 13)
    (hDA192 : D_A < 2 ^ 192) (hBitsA : ramProgramBits pA ≤ D_A) (hPreB : (pre.map ramInstrBits).sum ≤ preBits) (hHaltB : (haltBlk.map ramInstrBits).sum ≤ haltBits) :
    let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA; let vmHandlerPC := loopPC + vmStepBodyLen + 1; let haltPC := vmHandlerPC + 37; let advBase := haltPC + haltBlk.length
    ramProgramBits (pre ++ vmStepProg (16 + rA) hr vmBase (advResumePC advBase pA) loopPC haltPC ++ vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC ++ haltBlk ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA) ≤ 401 * D_A + preBits + haltBits + 2 ^ 19 + 16810 := by
  intro hr vmHandlerPC haltPC advBase; let advResPC := advResumePC advBase pA
  have hLenA : pA.length ≤ D_A := (length_le_ramProgramBits pA).trans hBitsA
  have hEndB : advBase + (compileAdvTrampoline vmBase vmHandlerPC advBase pA).length < 2 ^ 198 := by have := compileAdvTrampoline_length_le vmBase vmHandlerPC advBase pA; dsimp only [advBase, haltPC, vmHandlerPC, vmStepBodyLen] at this ⊢; omega
  have hAdvResB : advResPC < 2 ^ 198 := by have := pcOff_total_le pA; dsimp only [advResPC, advResumePC, advBase, haltPC, vmHandlerPC, vmStepBodyLen]; omega
  have hStepB : ((vmStepProg (16 + rA) hr vmBase advResPC loopPC haltPC).map ramInstrBits).sum ≤ 2 ^ 19 := by
    rw [map_ramInstrBits_vmStepProg]; have h16 := vmStepProg_bits_le 16 le_rfl vmBase advResPC loopPC haltPC (by omega) (by omega) (by omega) hAdvResB (by dsimp only [haltPC, vmHandlerPC, vmStepBodyLen]; omega); unfold ramProgramBits at h16; omega
  have hRetB : ((vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC).map ramInstrBits).sum ≤ 37 * 420 := by
    have h := sum_ramInstrBits_le (vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC) 420 (vmYieldReturnBlock_instrBits hr (by omega) (by omega) (by dsimp only [vmHandlerPC, vmStepBodyLen]; omega) (by omega)); rwa [vmYieldReturnBlock_length] at h
  have hAdvB : ((compileAdvTrampoline vmBase vmHandlerPC advBase pA).map ramInstrBits).sum ≤ 400 * D_A + 812 := by
    have h : ramProgramBits (compileAdvTrampoline vmBase vmHandlerPC advBase pA) ≤ 400 * D_A + 812 := (ramProgramBits_compileAdvTrampoline_tight pA (by unfold Fits; omega) (by unfold Fits; dsimp only [vmHandlerPC, vmStepBodyLen]; omega) hEndB).trans (by omega); unfold ramProgramBits at h; omega
  have hRBits : natFieldBits (16 + rA) ≤ D_A + 10 := by have := natFieldBits_add16_le rA; unfold ramProgramBits at hBitsA; omega
  have hTotLen : (pre ++ vmStepProg (16 + rA) hr vmBase advResPC loopPC haltPC ++ vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC ++ haltBlk ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA).length < 2 ^ 198 := by
    simp only [List.length_append, hPreLen, vmStepProg_length, vmYieldReturnBlock_length]; dsimp only [advBase, haltPC, vmHandlerPC] at hEndB; omega
  have hLenBits := natFieldBits_le_of_lt_pow hTotLen; dsimp only [advResPC] at hStepB hLenBits; unfold ramProgramBits; simp only [List.map_append, List.sum_append]; omega

private theorem ramBootInitBits_le {rA w vmBase entryFnId fp₀ hp₀ : Nat} {layout : VMLayout} {prog : VMProg} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hWF : layout.WellFormed prog) (hProgFit : progFitsW w prog) (hFitEntry : Fits w entryFnId) (hFitFrameHP : Fits w (vmBase + layout.frameBase + hp₀)) (hFpLt : fp₀ + 2 < hp₀) (hBootLenB : bootLen prog < 2 ^ 32) :
    let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA
    ((vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀ ++ initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ (bootLen prog)).map ramInstrBits).sum ≤ 1312 * totalInstrs prog + 1000 * prog.size + 22600 := by
  intro hr; have hPow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw192; have hFr192 : vmBase + layout.frameBase + hp₀ < 2 ^ 192 := Nat.lt_of_lt_of_le hFitFrameHP hPow
  have hEnt192 : entryFnId < 2 ^ 192 := Nat.lt_of_lt_of_le hFitEntry hPow; have hL16 : 16 ≤ layout.frameBase := by have := hWF.fnTable_ge; have := hWF.code_ge; have := hWF.callStack_ge; have := hWF.frame_ge; omega
  have hBootBits : ((vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀).map ramInstrBits).sum ≤ 1312 * totalInstrs prog + 1000 * prog.size + 4096 := by
    rw [map_ramInstrBits_vmBootLoader]
    have h16 := vmBootLoader_bits_le_w192 (r := 16) le_rfl hw64 hw192 prog hProgFit vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀
      (by omega) hBootLenB (by omega) (by have := hWF.code_ge; have := hWF.callStack_ge; have := hWF.frame_ge; omega) (by have := hWF.callStack_ge; have := hWF.frame_ge; omega) (by have := hWF.frame_ge; omega) (by omega)
    unfold ramProgramBits at h16; omega
  have hInitBits : ((initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ (bootLen prog)).map ramInstrBits).sum ≤ 44 * 420 := by
    have h := sum_ramInstrBits_le (initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ (bootLen prog)) 420 (initInputCopy1_instrBits hr (by omega) hEnt192 hFr192 hL16 (by omega) (by omega)); rwa [initInputCopy1_length] at h
  simp only [List.map_append, List.sum_append]; omega

private theorem ramHaltBlock_bits_le {r : Nat} (hr : 16 ≤ r) : ((vmHaltBlock hr).map ramInstrBits).sum ≤ 24 := by
  simp only [vmHaltBlock, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]
  have := natFieldBits_le_10_of_lt_16 (n := 1) (by omega); have := natFieldBits_le_10_of_lt_16 (n := 2) (by omega); dsimp only [vmReg]; omega

private theorem ramProgramBits_linkedProgram1_le {rA w vmBase entryFnId fp₀ hp₀ D_A : Nat} {layout : VMLayout} {prog : VMProg} {pA : RAMProgram rA}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hWF : layout.WellFormed prog) (hProgFit : progFitsW w prog) (hBitsA : ramProgramBits pA ≤ D_A) (hFitEntry : Fits w entryFnId) (hFitFrameHP : Fits w (vmBase + layout.frameBase + hp₀)) (hFpLt : fp₀ + 2 < hp₀) (hBootLenB : bootLen prog < 2 ^ 32) (hFitDA : Fits w D_A) :
    ramProgramBits (linkedProgram1 w vmBase layout prog entryFnId fp₀ hp₀ pA) ≤ ramLinkFactor * D_A + 1312 * totalInstrs prog + 1000 * prog.size + 2 ^ 20 := by
  have hPow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw192; have hFr192 : vmBase + layout.frameBase + hp₀ < 2 ^ 192 := Nat.lt_of_lt_of_le hFitFrameHP hPow
  have hL16 : 16 ≤ layout.frameBase := by have := hWF.fnTable_ge; have := hWF.code_ge; have := hWF.callStack_ge; have := hWF.frame_ge; omega
  have hW := ramProgramBits_withTail_le (rA := rA) (vmBase := vmBase) (loopPC := bootLen prog + 44) (D_A := D_A) (haltBlk := vmHaltBlock (Nat.le_add_right 16 rA)) (pA := pA) (by omega)
    (by simp only [List.length_append, vmBootLoader_length, initInputCopy1_length, bootLen]) (by omega) (by simp [vmHaltBlock]) (Nat.lt_of_lt_of_le hFitDA hPow) hBitsA (ramBootInitBits_le hw64 hw192 hWF hProgFit hFitEntry hFitFrameHP hFpLt hBootLenB) (ramHaltBlock_bits_le _)
  simp only [ramLinkFactor]; exact hW.trans (by omega)

private theorem ramProgramBits_linkedProgram2_le {rA w vmBase fn1Id fn2Id fp₀ hp₀ backupLen D_A : Nat} {layout : VMLayout} {prog : VMProg} {pA : RAMProgram rA}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hWF : layout.WellFormed prog) (hProgFit : progFitsW w prog) (hBitsA : ramProgramBits pA ≤ D_A) (hFitFn1 : Fits w fn1Id) (hFitFn2 : Fits w fn2Id)
    (hFitFrameHP : Fits w (vmBase + layout.frameBase + hp₀)) (hFpLt : fp₀ + 2 < hp₀) (hBkVm : backupLen ≤ vmBase) (hBootLenB : bootLen prog < 2 ^ 32) (hFitDA : Fits w D_A) :
    ramProgramBits (linkedProgram2Stage1 w vmBase layout prog fn1Id fp₀ hp₀ backupLen pA) + ramProgramBits (linkedProgram2Stage2 w vmBase layout fn2Id fp₀ backupLen pA) ≤ ramLinkFactor * D_A + 1312 * totalInstrs prog + 1000 * prog.size + 2 ^ 21 := by
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA; have hPow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw192
  have hFr192 : vmBase + layout.frameBase + hp₀ < 2 ^ 192 := Nat.lt_of_lt_of_le hFitFrameHP hPow; have hDA192 : D_A < 2 ^ 192 := Nat.lt_of_lt_of_le hFitDA hPow
  have hL16 : 16 ≤ layout.frameBase := by have := hWF.fnTable_ge; have := hWF.code_ge; have := hWF.callStack_ge; have := hWF.frame_ge; omega
  have hPauseB : ((vmPauseHaltBlock hr vmBase backupLen (bootLen prog + 44 + vmStepBodyLen + 1 + 37)).map ramInstrBits).sum ≤ 13 * 420 := by
    have h := sum_ramInstrBits_le (vmPauseHaltBlock hr vmBase backupLen (bootLen prog + 44 + vmStepBodyLen + 1 + 37)) 420 (vmPauseHaltBlock_instrBits hr (by omega) (by omega) (by dsimp [vmStepBodyLen]; omega)); rwa [vmPauseHaltBlock_length] at h
  have hS1 := ramProgramBits_withTail_le (rA := rA) (vmBase := vmBase) (loopPC := bootLen prog + 44) (D_A := D_A) (haltBlk := vmPauseHaltBlock hr vmBase backupLen (bootLen prog + 44 + vmStepBodyLen + 1 + 37)) (pA := pA) (by omega)
    (by simp only [List.length_append, vmBootLoader_length, initInputCopy1_length, bootLen]) (by omega) (by simp [vmPauseHaltBlock_length]) hDA192 hBitsA (ramBootInitBits_le hw64 hw192 hWF hProgFit hFitFn1 hFitFrameHP hFpLt hBootLenB) hPauseB
  rw [vmPauseHaltBlock_length] at hS1
  have hPreB : ((stage2Prelude hr w vmBase layout fn2Id fp₀ backupLen 0).map ramInstrBits).sum ≤ 52 * 420 := by
    have h := sum_ramInstrBits_le (stage2Prelude hr w vmBase layout fn2Id fp₀ backupLen 0) 420 (stage2Prelude_instrBits hr (by omega) (Nat.lt_of_lt_of_le hFitFn2 hPow) (by omega) (by omega) hL16 (by omega)); rwa [stage2Prelude_length] at h
  have hS2 := ramProgramBits_withTail_le (rA := rA) (vmBase := vmBase) (loopPC := 52) (D_A := D_A) (haltBlk := vmHaltBlock hr) (pA := pA) (by omega) (stage2Prelude_length ..) (by omega) (by simp [vmHaltBlock]) hDA192 hBitsA hPreB (ramHaltBlock_bits_le hr)
  have hHL : (vmHaltBlock hr).length = 1 := rfl; rw [hHL] at hS2; dsimp only [linkedProgram2Stage1, linkedProgram2Stage2, ramLinkFactor] at hS1 hS2 ⊢; omega

/-! ## 6. Shared Coupling, Block, and Phase Helpers -/

section PhaseHelpers
variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
variable [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
variable [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

private theorem map_congr_support {ι : Type} {spec : OracleSpec ι} {α β : Type} {m : OracleComp spec α} {f g : α → β} (h : ∀ a ∈ support m, f a = g a) : f <$> m = g <$> m := by
  simp only [map_eq_bind_pure_comp]; exact bind_congr_support fun a ha => by simp [h a ha]

private theorem ramLoad_ok {r w : Nat} (hw64 : 64 ≤ w) (snap : RAMSnapshot r) (bs : List Bool) (hFitLen : Fits w (bs.length + (w - 1))) :
    ramLoad w snap bs = some ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩, 0, 0, snap.touched ∪ Finset.range ((packBits w bs).length + 1)⟩ := by
  have h1 : Fits w bs.length := fits_of_le (by omega) hFitLen; have hWs := packBits_length_le w bs
  have hDiv : (bs.length + (w - 1)) / w < bs.length + (w - 1) := Nat.div_lt_self (by omega) (by omega)
  have h2 : Fits w ((packBits w bs).length + 1) := fits_of_le (by
    unfold wordsFor at hWs; split_ifs at hWs
    · omega
    · rw [show bs.length + w - 1 = bs.length + (w - 1) by omega] at hWs; omega) hFitLen
  simp [ramLoad, h1, h2]

private def optDecOut {r : Nat} {Out : Type} [BitCodec Out] (dOut : Out) : Option (List Bool × RAMCfg r) → Out | some (out, _) => decodeOrDefault dOut out | none => dOut
private def optPhaseOut {r : Nat} {Ch : Type} [BitCodec Ch] (dCh : Ch) : Option (List Bool × RAMCfg r) → Ch × RAMSnapshot r | some (out, c) => (decodeOrDefault dCh out, ⟨c.data, c.touched⟩) | none => (decodeOrDefault dCh [], RAMSnapshot.empty r)
private def optPhaseDec {r : Nat} {Out : Type} [BitCodec Out] (dOut : Out) : Option (List Bool × RAMCfg r) → Out | some (out, _) => decodeOrDefault dOut out | none => decodeOrDefault dOut []

private theorem evalOracleRAM_eq_map {In Out : Type} [BitCodec In] [BitCodec Out] {r w T : Nat} {p : RAMProgram r} {dOut : Out} {x : In} {c0 : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c0) : evalOracleRAM (spec := W) w RAMMacros.none p dOut T x = optDecOut dOut <$> ramRunWithin (spec := W) w RAMMacros.none p T T c0 := by
  simp only [evalOracleRAM, ramRunPhase, hLoad, map_eq_bind_pure_comp, Function.comp_def]; congr 1; funext o; cases o with | none => rfl | some oc => simp [optDecOut, decodeOrDefault]; cases BitCodec.decode (α := Out) oc.1 <;> rfl

private theorem phaseMapOut_eq_map {Ch : Type} [BitCodec Ch] {r w T : Nat} {p : RAMProgram r} {dCh : Ch} {snap : RAMSnapshot r} {bs : List Bool} {c0 : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c0) : ((fun o => (decodeOrDefault dCh o.1, o.2)) <$> evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) = optPhaseOut dCh <$> ramRunWithin (spec := W) w RAMMacros.none p T T c0 := by
  simp only [evalRAMPhase, ramRunPhase, hLoad, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]; congr 1; funext o; cases o <;> simp [optPhaseOut]

private theorem phaseDecOut_eq_map {Out : Type} [BitCodec Out] {r w T : Nat} {p : RAMProgram r} {dOut : Out} {snap : RAMSnapshot r} {bs : List Bool} {c0 : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c0) : ((fun o => decodeOrDefault dOut o.1) <$> evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) = optPhaseDec dOut <$> ramRunWithin (spec := W) w RAMMacros.none p T T c0 := by
  simp only [evalRAMPhase, ramRunPhase, hLoad, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]; congr 1; funext o; cases o <;> simp [optPhaseDec]

private theorem blockAt_tail {rA vmBase loopPC haltLen : Nat} {pre haltBlk pH : RAMProgram (16 + rA)} {pA : RAMProgram rA}
    (hPreLen : pre.length = loopPC) (hHaltLen : haltBlk.length = haltLen) (hHaltPos : 1 ≤ haltLen)
    (hEqP : pre ++ vmStepProg (16 + rA) (Nat.le_add_right 16 rA) vmBase (advResumePC (loopPC + vmStepBodyLen + 1 + 37 + haltLen) pA) loopPC (loopPC + vmStepBodyLen + 1 + 37) ++
      vmYieldReturnBlock (Nat.le_add_right 16 rA) vmBase loopPC (some 1) (loopPC + vmStepBodyLen + 1) ++ haltBlk ++ compileAdvTrampoline vmBase (loopPC + vmStepBodyLen + 1) (loopPC + vmStepBodyLen + 1 + 37 + haltLen) pA = pH) :
    let vmHandlerPC := loopPC + vmStepBodyLen + 1; let haltPC := vmHandlerPC + 37; let advBase := haltPC + haltLen
    TailLayout vmBase loopPC vmHandlerPC haltPC advBase pA pH ∧ BlockAt pH haltPC haltBlk := by
  subst hEqP; intro vmHandlerPC haltPC advBase
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA; let bS := vmStepProg (16 + rA) hr vmBase (advResumePC advBase pA) loopPC haltPC
  let bR := vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC; let bB := advBody vmBase vmHandlerPC advBase pA; let bD := binTreeDispatch vmBase advBase (advResumePC advBase pA) pA
  let pH := pre ++ bS ++ bR ++ haltBlk ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA
  have hSL : bS.length = vmStepBodyLen + 1 := vmStepProg_length ..; have hRL : bR.length = 37 := vmYieldReturnBlock_length ..; have hBL : bB.length = pcOff pA pA.length := advBody_length ..
  refine ⟨⟨?_, ?_, ?_, ?_, by simp only [InR, vmDonePC, advResumePC, advBase, haltPC, vmHandlerPC, vmStepBodyLen]; omega, by simp only [InR, vmDonePC, haltPC, vmHandlerPC, vmStepBodyLen]; omega, by simp only [InR, vmHandlerPC, vmStepBodyLen]; omega, by simp only [InR, advBase, haltPC, vmHandlerPC]; omega⟩, ?_⟩
  · have h := blockAt_append pre bS (bR ++ haltBlk ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA); rw [show pre ++ bS ++ (bR ++ haltBlk ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA) = pH by simp only [pH, List.append_assoc], hPreLen] at h; exact h
  · have h := blockAt_append (pre ++ bS) bR (haltBlk ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA); rw [show pre ++ bS ++ bR ++ (haltBlk ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA) = pH by simp only [pH, List.append_assoc], show (pre ++ bS).length = vmHandlerPC by simp only [List.length_append, hPreLen, hSL, vmHandlerPC]; omega] at h; exact h
  · have h := blockAt_append (pre ++ bS ++ bR ++ haltBlk) bB bD; rw [show pre ++ bS ++ bR ++ haltBlk ++ bB ++ bD = pH by simp only [pH, compileAdvTrampoline, bB, bD, List.append_assoc], show (pre ++ bS ++ bR ++ haltBlk).length = advBase by simp only [List.length_append, hPreLen, hSL, hRL, hHaltLen, advBase, haltPC, vmHandlerPC]; omega] at h; exact h
  · have h := blockAt_append (pre ++ bS ++ bR ++ haltBlk ++ bB) bD []; rw [show pre ++ bS ++ bR ++ haltBlk ++ bB ++ bD ++ [] = pH by simp only [pH, compileAdvTrampoline, bB, bD, List.append_assoc, List.append_nil], show (pre ++ bS ++ bR ++ haltBlk ++ bB).length = advResumePC advBase pA by simp only [List.length_append, hPreLen, hSL, hRL, hHaltLen, hBL, advResumePC, advBase, haltPC, vmHandlerPC]; omega] at h; exact h
  · have h := blockAt_append (pre ++ bS ++ bR) haltBlk (compileAdvTrampoline vmBase vmHandlerPC advBase pA); rw [show (pre ++ bS ++ bR).length = haltPC by simp only [List.length_append, hPreLen, hSL, hRL, haltPC, vmHandlerPC]; omega] at h; exact h

private theorem coro_host_coupled_run {rA addrBound w n vmBase T_A Q_A SpA D_A loopPC vmHandlerPC haltPC advBase maxAnsWords yf sf budgetEnd maxTime : Nat}
    {pA : RAMProgram rA} {pH : RAMProgram (16 + rA)} {layout : VMLayout} {prog : VMProg} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat} {β : Type}
    {st : VMState} {curSite : Nat} {cur : AdvCursor (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG)} {c0 cLoop : RAMCfg (16 + rA)} {specComp : OracleComp (unifSpec + W) β}
    {SpecP : Option (VMCoroResult (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG)) → β → Prop}
    (mode : HaltMode) (hw64 : 64 ≤ w) (hDisj : addrBound ≤ vmBase) (hWF : layout.WellFormed prog) (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hVm8 : Fits w (vmBase + 8)) (hQFit : Fits w (numQueries pA)) (hNumQLe : numQueries pA ≤ D_A) (hTail : TailLayout vmBase loopPC vmHandlerPC haltPC advBase pA pH) (hHaltBlk : HaltBlkOk w vmBase haltPC layout pH mode)
    (hLoopPc : cLoop.pc = loopPC) (hSite : st.advSite = curSite) (hLoopRel : VMStateRel vmBase layout prog st cLoop) (hCur0 : CursorHostRel (vmBase := vmBase) curSite cur cLoop 0)
    (hSafe : VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords (advBurst G addrBound w n T_A Q_A SpA pA ansBG) yf sf st curSite cur)
    (hRunPre : ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none pH maxTime maxTime c0 = ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none pH maxTime maxTime cLoop)
    (hCoup : CoupledOnAns (W := W) ansBW (vmRunWithAdv (W := W) w prog (advBurst G addrBound w n T_A Q_A SpA pA ansBG) yf sf st cur) specComp SpecP)
    (hSpec : ∀ r? y, SpecP r? y → ∃ res, r? = some res ∧ mode.matchesRes res ∧ vmBudget maxAnsWords (vmCoroState res) ≤ budgetEnd)
    (hTimeB : cLoop.time + T_A + (budgetEnd - vmBudget maxAnsWords st) + dispatchOverhead D_A * (yf - 1) + mode.extraSteps ≤ maxTime) :
    ∃ mAll : OracleComp (unifSpec + specAnsAt W ansBW) (Option (List Bool × RAMCfg (16 + rA)) × β),
      Prod.fst <$> mAll = ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none pH maxTime maxTime c0 ∧ Prod.snd <$> mAll = simulateQ (restrictAnsAt (spec := W) ansBW) specComp ∧
      ∀ p ∈ support mAll, ∃ res out cEnd, p.1 = some (out, cEnd) ∧ CoroHostPost (vmBase := vmBase) (layout := layout) (prog := prog) mode res out cEnd ∧ SpecP (some res) p.2 := by
  rcases hCoup with ⟨cSpec, hFstS, hSndS, hSupS⟩
  have hAll : ∀ r? ∈ support (vmRunWithAdv (W := specAnsAt W ansBW) w prog (advBurst G addrBound w n T_A Q_A SpA pA ansBG) yf sf st cur), ∃ res, r? = some res ∧ mode.matchesRes res ∧ vmBudget maxAnsWords (vmCoroState res) ≤ budgetEnd :=
    fun r? hr? => by rw [← simulateQ_restrictAnsAt_vmRunWithAdv, hFstS, simulateQ_map, support_map] at hr?; obtain ⟨p, hp, rfl⟩ := hr?; exact hSpec p.1 p.2 (hSupS p hp)
  obtain ⟨mHost, hmFst, hmSnd, hmPost⟩ := vmRunWithAdv_host_sim (W := W) (ansBW := ansBW) (maxAnsWords := maxAnsWords) (loopPC := loopPC) (vmHandlerPC := vmHandlerPC) (haltPC := haltPC) (advBase := advBase)
    mode hw64 hDisj hWF hNE hVm8 hQFit hNumQLe hTail hHaltBlk yf sf st curSite cur cLoop 0 budgetEnd maxTime maxTime hLoopPc hSite hLoopRel hCur0 (Nat.zero_le _) hSafe
    (fun hN => by obtain ⟨_, hEq, _⟩ := hAll none hN; cases hEq) (fun res hR => by obtain ⟨_, hEq, hM, hB⟩ := hAll (some res) hR; cases hEq; exact ⟨hM, hB⟩) (by omega) (by omega)
  let cSpecR := simulateQ (restrictAnsAt (spec := W) ansBW) cSpec; let mPair := (fun o => (Option.map Prod.snd o, Option.map Prod.fst o)) <$> mHost
  have hCS_fst : Prod.fst <$> cSpecR = vmRunWithAdv (W := specAnsAt W ansBW) w prog (advBurst G addrBound w n T_A Q_A SpA pA ansBG) yf sf st cur := by rw [← simulateQ_map, ← hFstS, simulateQ_restrictAnsAt_vmRunWithAdv]
  obtain ⟨mAll, hmAllFst, hmAllSnd, hmAllSup⟩ := couple_trans (c₁ := mPair) (c₂ := cSpecR) (by rw [hCS_fst, ← hmFst]; simp [mPair, Functor.map_map])
  refine ⟨mAll, by rw [hmAllFst, ← hmSnd.trans hRunPre.symm]; simp [mPair, Functor.map_map], by rw [hmAllSnd, ← simulateQ_map, ← hSndS], fun p hp => ?_⟩
  obtain ⟨b, hPairMem, hSpecMem⟩ := hmAllSup p hp; have hSpecP := hSupS (b, p.2) hSpecMem; obtain ⟨res, rfl, _, _⟩ := hSpec b p.2 hSpecP
  simp only [mPair, support_map, Set.mem_image] at hPairMem; obtain ⟨o, hoMem, hoEq⟩ := hPairMem
  cases o with | none => simp at hoEq | some pair => simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at hoEq; rcases hoEq with ⟨hP1, rfl⟩; exact ⟨pair.1, pair.2.1, pair.2.2, hP1.symm, hmPost _ _ _ hoMem, hSpecP⟩

private theorem stage1_boot_init_run {rA addrBound w n_adv vmBase T_A Q_A SpA entryFnId fp₀ hp₀ maxTime : Nat} {layout : VMLayout} {prog : VMProg} {pA : RAMProgram rA} {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {aSt₀ : AdvRunSt G addrBound w n_adv T_A Q_A SpA pA ansBG} {pH rest : RAMProgram (16 + rA)} (bs : List Bool)
    (hEqP : vmBootLoader (Nat.le_add_right 16 rA) prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀ ++ initInputCopy1 (Nat.le_add_right 16 rA) w vmBase layout entryFnId fp₀ hp₀ (bootLen prog) ++ rest = pH)
    (hw64 : 64 ≤ w) (hDisj : addrBound ≤ vmBase) (hWF : layout.WellFormed prog) (hProgFit : progFitsW w prog) (hFitEntry : Fits w entryFnId) (hFitFrameHP : Fits w (vmBase + layout.frameBase + hp₀ + wordsFor w bs.length))
    (hFpLt : fp₀ + 2 < hp₀) (hInSmall : wordsFor w bs.length + 1 ≤ vmBase) (hFitLen : Fits w (bs.length + (w - 1))) (hPc0A : aSt₀.cA.pc = 0) (hRegs0A : aSt₀.cA.data.regs = fun _ => 0) (hMem0A : aSt₀.cA.data.mem = fun _ => 0)
    (hTPre : bootLen prog + (12 * wordsFor w bs.length + 39) ≤ maxTime) :
    ∃ c0 cLoop : RAMCfg (16 + rA), ramLoad w (RAMSnapshot.empty (16 + rA)) bs = some c0 ∧ c0.time = 0 ∧ c0.touched.card ≤ wordsFor w bs.length + 1 ∧ cLoop.pc = bootLen prog + 44 ∧ cLoop.time ≤ bootLen prog + (12 * wordsFor w bs.length + 39) ∧
      VMStateRel vmBase layout prog (stage1InitVMState w entryFnId fp₀ hp₀ bs) cLoop ∧ CursorHostRel (vmBase := vmBase) 0 (.ready aSt₀) cLoop 0 ∧
      ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none pH maxTime maxTime c0 = ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none pH maxTime maxTime cLoop := by
  subst hEqP; let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA; let bLen := bootLen prog
  let pH' := vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀ ++ initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ bLen ++ rest
  have hBootLenEq : (vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀).length = bLen := vmBootLoader_length ..
  have hBootBlk : BlockAt pH' 0 (vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀) := by simpa only [pH', List.nil_append, List.length_nil, List.append_assoc] using blockAt_append [] (vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀) (initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ bLen ++ rest)
  have hInitBlk : BlockAt pH' bLen (initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ bLen) := by simpa only [pH', hBootLenEq] using blockAt_append (vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase hp₀) (initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ bLen) rest
  have hLoad := ramLoad_ok hw64 (RAMSnapshot.empty (16 + rA)) bs hFitLen
  let c0 : RAMCfg (16 + rA) := ⟨0, ⟨(RAMSnapshot.empty (16 + rA)).data.regs, writeWords (RAMSnapshot.empty (16 + rA)).data.mem 0 (bs.length :: packBits w bs)⟩, 0, 0, (RAMSnapshot.empty (16 + rA)).touched ∪ Finset.range ((packBits w bs).length + 1)⟩
  have hCard0 : c0.touched.card ≤ wordsFor w bs.length + 1 := by have := packBits_length_le w bs; simp only [c0, RAMSnapshot.empty, Finset.empty_union, Finset.card_range]; omega
  obtain ⟨gBoot, hBootSpec⟩ := vmBootLoader_spec (spec := specAnsAt W ansBW) hr hw64 (M := RAMMacros.none) prog vmBase layout hp₀ hWF hProgFit (fits_of_le (by omega) hFitFrameHP) (fits_of_le (by omega) hFitFrameHP) hBootBlk
  let cBoot := gBoot c0
  have hBootRun : runIn (spec := specAnsAt W ansBW) w RAMMacros.none pH' 0 bLen (c0.time + bLen) c0 = pure (some cBoot) := by simpa only [Nat.zero_add, bLen, bootLen] using hBootSpec.run c0 ⟨rfl, trivial⟩ (c0.time + bLen) le_rfl
  obtain ⟨⟨hBootPc, _, hBootRel, hBootQ, hBootRegs⟩, hBootTime⟩ := hBootSpec.post c0 ⟨rfl, trivial⟩ cBoot (by simp [cBoot])
  have hBootRel' : VMStateRel vmBase layout prog (initVMState hp₀ (writeWords (fun _ => 0) 0 (bs.length :: packBits w bs)) cBoot.queries vmBase layout.frameBase) cBoot := by simpa [c0, RAMSnapshot.empty, MainSecurity.RAMData.zero, hBootQ] using hBootRel
  obtain ⟨cLoop, hInitSpec⟩ := initInputCopy1_spec (spec := specAnsAt W ansBW) hr hw64 (M := RAMMacros.none) entryFnId fp₀ hp₀ bs hWF hInitBlk hFitEntry hFitFrameHP hFpLt hInSmall hFitLen cBoot (by simpa [bLen, bootLen] using hBootPc) (by simpa [c0] using hBootQ) hBootRel'
  let tInit := 12 * wordsFor w bs.length + 39
  have hInitRun : runIn (spec := specAnsAt W ansBW) w RAMMacros.none pH' bLen (bLen + 44) (cBoot.time + tInit) cBoot = pure (some cLoop) := hInitSpec.run cBoot ⟨by simpa [bLen, bootLen] using hBootPc, rfl⟩ (cBoot.time + tInit) le_rfl
  obtain ⟨⟨hLoopPc, _, hLoopRel, _, hLoopRegs⟩, hLoopTime⟩ := hInitSpec.post cBoot ⟨by simpa [bLen, bootLen] using hBootPc, rfl⟩ cLoop (by simp)
  have h1 := ramRunWithin_det_block (spec := specAnsAt W ansBW) (maxTime := maxTime) (F := maxTime) (by dsimp only [c0, bLen, bootLen] at hTPre ⊢; omega) (by dsimp [c0]; omega) hBootRun
  have h2 := ramRunWithin_det_block (spec := specAnsAt W ansBW) (maxTime := maxTime) (F := maxTime) (by dsimp only [c0, tInit, bLen, bootLen] at hBootTime hTPre ⊢; omega) (by omega) hInitRun
  exact ⟨c0, cLoop, hLoad, rfl, hCard0, hLoopPc, by dsimp only [c0, tInit, bLen, bootLen] at hBootTime hLoopTime ⊢; omega, hLoopRel,
    ⟨rfl, hPc0A, Nat.zero_le _, ⟨fun i => by rw [hLoopRegs (shiftReg i) (by simp [shiftReg]), hBootRegs (shiftReg i) (by simp [shiftReg]), hRegs0A]; rfl, fun a ha => by rw [hLoopRel.bank0Mem a (by omega), hMem0A]; rfl⟩, fun a ha => by rw [hLoopRel.bank0Mem a ha, hMem0A]; rfl⟩, h1.trans h2⟩

private theorem halt_phase_of_mAll {Out : Type} [BitCodec Out] {r w T : Nat} (Q Sp : Nat) {p : RAMProgram r} (dOut : Out) {snap : RAMSnapshot r} {bs : List Bool} {c0 : RAMCfg r} {ansBW : W.Domain → Nat} {specComp : OracleComp (unifSpec + W) Out}
    (decFn : Option (List Bool × RAMCfg r) → Out) (hLawOut : LawfulBitCodec Out) (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) (hLoad : ramLoad w snap bs = some c0)
    (hTouch : c0.touched.card + (T - c0.time) ≤ Sp) (hDecSome : ∀ out c, decFn (some (out, c)) = decodeOrDefault dOut out) (mAll : OracleComp (unifSpec + specAnsAt W ansBW) (Option (List Bool × RAMCfg r) × Out))
    (hmFst : Prod.fst <$> mAll = ramRunWithin (spec := specAnsAt W ansBW) w RAMMacros.none p T T c0) (hmSnd : Prod.snd <$> mAll = simulateQ (restrictAnsAt (spec := W) ansBW) specComp)
    (hmSup : ∀ q ∈ support mAll, ∃ out cEnd, q.1 = some (out, cEnd) ∧ cEnd.queries ≤ Q ∧ out = BitCodec.encode q.2) :
    RAMPhaseHaltsStepAt W w p T Q Sp ansBW (fun _ => True) (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem)) snap bs ∧ eqOnAnsAt (spec := W) ansBW (decFn <$> ramRunWithin (spec := W) w RAMMacros.none p T T c0) specComp := by
  refine ⟨⟨c0, hLoad, ramRunHaltsAt_of_ramRunWithin hNE hTouch fun o ho => ?_⟩, ?_⟩
  · simp only [supportAnsAt, simulateQ_restrictAnsAt_ramRunWithin, ← hmFst, support_map] at ho; obtain ⟨q, hq, rfl⟩ := ho; obtain ⟨out, cEnd, hQ1, hQE, hEnc⟩ := hmSup q hq; exact ⟨out, cEnd, hQ1, hQE, q.2, [], by rw [hEnc]; simpa using hLawOut q.2 []⟩
  · unfold eqOnAnsAt; rw [simulateQ_map, simulateQ_restrictAnsAt_ramRunWithin, ← hmFst, ← hmSnd, Functor.map_map]
    exact map_congr_support fun q hq => by obtain ⟨out, cEnd, hQ1, _, hEnc⟩ := hmSup q hq; have hDec : BitCodec.decode (α := Out) (BitCodec.encode q.2) = some (q.2, []) := (by simpa using hLawOut q.2 []); simp only [hQ1, hDecSome, decodeOrDefault, hEnc, hDec]

end PhaseHelpers

/-! ## 7. Headline 1-Stage Soundness (`CoreLinked1`, `core_linked1_targetRAMWithin`) -/

/-- Single-pass 1-stage `VMProg` soundness package feeding directly into
`core_linked1_targetRAMWithin`. The caller supplies one polymorphic `VMCoroSafe ∧ CoupledOnAns`
witness on `vmRunWithAdv` directly against `targetComp`. -/
structure CoreLinked1 {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (addrBound w vmBase n_adv n_in Q_A : Nat)
    (ansBG : G.Domain → Nat) (ansBW : W.Domain → Nat)
    (oa : OracleComp (unifSpec + G) Bool)
    (targetComp : In → OracleComp (unifSpec + W) Out) : Type where
  prog : VMProg
  layout : VMLayout
  entryFnId : Nat
  fp₀ : Nat
  hp₀ : Nat
  yieldFuel : Nat
  stepFuel : Nat
  budgetB : Nat
  qB : Nat
  maxAnsWords : Nat
  hWF : layout.WellFormed prog
  hProgFit : progFitsW w prog
  hFpLt : fp₀ + 2 < hp₀
  hFitEntry : Fits w entryFnId
  hFitFrameHP : Fits w (vmBase + layout.frameBase + hp₀ + wordsFor w n_in)
  hBootLenB : bootLen prog < 2 ^ 32
  hCoro : ∀ {AdvSt : Type} (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt)))
      (aSt₀ : AdvSt),
    Bank0CoroRefines w ansBG burst Q_A aSt₀ oa →
    Bank0BurstSafe G w addrBound n_adv ansBG burst →
    ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      let st₀ := stage1InitVMState w entryFnId fp₀ hp₀ (BitCodec.encode x)
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst
        (yieldFuel + 1) stepFuel st₀ 0 (.ready aSt₀) ∧
      CoupledOnAns (W := W) ansBW
        (vmRunWithAdv (W := W) w prog burst (yieldFuel + 1) stepFuel st₀ (.ready aSt₀))
        (targetComp x)
        (fun r? y => ∃ stH ptr len curH,
          r? = some (.halted stH ptr len curH) ∧
          ValUnpacked w stH.mem ptr len y ∧
          vmBudget maxAnsWords stH ≤ budgetB ∧
          stH.queries ≤ qB)

/-- **Headline 1-Stage Soundness (`core_linked1_targetRAMWithin`)**:
compiles any `CoreLinked1` VM program + native `GameAdvRAMWithinAt` adversary `oa` into a single
macro-free native `TargetRAMWithin` witness with `hFitDA : Fits w D_A` and no `< 2 ^ 64` program
endpoint restriction. -/
theorem core_linked1_targetRAMWithin {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in T_A Q_A D_A T_out Q_out D_out : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {oa : OracleComp (unifSpec + G) Bool}
    {targetComp : In → OracleComp (unifSpec + W) Out}
    (hLawG : LawfulBitCodec G.Domain) (hLawOut : LawfulBitCodec Out) (dOut : Out)
    (C : CoreLinked1 G W addrBound w vmBase n_adv n_in Q_A ansBG ansBW oa targetComp)
    (hAdv : GameAdvRAMWithinAt G addrBound w n_adv ansBG T_A Q_A D_A oa)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitN : Fits w (n_adv + (w - 1)))
    (hFitIn : Fits w (n_in + (w - 1)))
    (hInSmall : wordsFor w n_in + 1 ≤ vmBase)
    (hFitDA : Fits w D_A)
    (hTime : bootLen C.prog + (12 * wordsFor w n_in + 39) + T_A + C.budgetB +
      dispatchOverhead D_A * C.yieldFuel ≤ T_out)
    (hQ : C.qB ≤ Q_out)
    (hD : ramLinkFactor * D_A + 1312 * totalInstrs C.prog + 1000 * C.prog.size + 2 ^ 20 +
      (BitCodec.encode dOut).length ≤ D_out) :
    TargetRAMWithin W w n_in ansBW T_out Q_out D_out targetComp := by
  obtain ⟨rA, SpA, pA, aSt₀, hBitsA, hPc0A, _, _, _, hRegs0A, hMem0A, hRefA⟩ := bank0CoroRefines_of_gameAdv hLawG hAdv hw64 hFitN
  have hBurstSafe := bank0BurstSafe_advBurst (rA := rA) (addrBound := addrBound) (w := w) (n := n_adv) (T_A := T_A) (Q_A := Q_A) (SpA := SpA) (pA := pA) (ansBG := ansBG) hLawG hw64 hFitN
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA
  let loopPC := bootLen C.prog + 44; let vmHandlerPC := loopPC + vmStepBodyLen + 1; let haltPC := vmHandlerPC + 37; let advBase := haltPC + 1
  let pH := linkedProgram1 w vmBase C.layout C.prog C.entryFnId C.fp₀ C.hp₀ pA; let Sp := (wordsFor w n_in + 1) + T_out
  have hL16 : 16 ≤ C.layout.frameBase := by have := C.hWF.fnTable_ge; have := C.hWF.code_ge; have := C.hWF.callStack_ge; have := C.hWF.frame_ge; omega
  have hVm8 : Fits w (vmBase + 8) := fits_of_le (by omega) C.hFitFrameHP
  have hNumQLe : numQueries pA ≤ D_A := (numQueries_le_length pA).trans ((length_le_ramProgramBits pA).trans hBitsA)
  have hBitsH : ramProgramBits pH + (BitCodec.encode dOut).length ≤ D_out := by
    have := ramProgramBits_linkedProgram1_le (vmBase := vmBase) hw64 hw192 C.hWF C.hProgFit hBitsA C.hFitEntry (fits_of_le (by omega) C.hFitFrameHP) C.hFpLt C.hBootLenB hFitDA
    dsimp only [pH]; omega
  have ⟨hTail, hHaltBlk⟩ := blockAt_tail (vmBase := vmBase) (loopPC := loopPC) (haltLen := 1) (pH := pH)
    (pre := vmBootLoader hr C.prog vmBase C.layout.fnTableBase C.layout.codeBase C.layout.callStackBase C.layout.frameBase C.hp₀ ++ initInputCopy1 hr w vmBase C.layout C.entryFnId C.fp₀ C.hp₀ (bootLen C.prog))
    (haltBlk := vmHaltBlock hr) (pA := pA) (by simp only [List.length_append, vmBootLoader_length, initInputCopy1_length, loopPC, bootLen]) rfl le_rfl rfl
  refine ⟨Sp, 16 + rA, pH, dOut, hBitsH, fun x hx => ?_⟩
  let bs := BitCodec.encode x; have hBs : bs.length ≤ n_in := hx; have hWm : wordsFor w bs.length ≤ wordsFor w n_in := wordsFor_mono hBs
  obtain ⟨c0, cLoop, hLoad, hTime0, hCard0, hLoopPc, hLoopTime, hLoopRel, hCur0, hRunPre⟩ :=
    stage1_boot_init_run (W := W) (ansBW := ansBW) (aSt₀ := aSt₀) (maxTime := T_out) (pH := pH)
      (rest := vmStepProg (16 + rA) hr vmBase (advResumePC advBase pA) loopPC haltPC ++ vmYieldReturnBlock hr vmBase loopPC (some 1) vmHandlerPC ++ vmHaltBlock hr ++ compileAdvTrampoline vmBase vmHandlerPC advBase pA)
      bs (by simp only [pH, linkedProgram1, advBase, haltPC, vmHandlerPC, loopPC, List.append_assoc])
      hw64 hDisj C.hWF C.hProgFit C.hFitEntry (fits_of_le (by omega) C.hFitFrameHP) C.hFpLt (by omega) (fits_of_le (by omega) hFitIn) hPc0A hRegs0A hMem0A (by omega)
  obtain ⟨hSafe, hCoup⟩ := C.hCoro (advBurst G addrBound w n_adv T_A Q_A SpA pA ansBG) aSt₀ hRefA hBurstSafe x hx
  have hBud0 : vmBudget C.maxAnsWords (stage1InitVMState w C.entryFnId C.fp₀ C.hp₀ bs) = 0 := by simp [vmBudget, stage1InitVMState]
  obtain ⟨mAll, hmAllFst, hmAllSnd, hmAllSup⟩ := coro_host_coupled_run (W := W) (ansBW := ansBW) (maxAnsWords := C.maxAnsWords)
    (budgetEnd := C.budgetB) (loopPC := loopPC) (vmHandlerPC := vmHandlerPC) (haltPC := haltPC) (advBase := advBase)
    .halt hw64 hDisj C.hWF hNE hVm8 (fits_of_le hNumQLe hFitDA) hNumQLe hTail hHaltBlk hLoopPc rfl hLoopRel hCur0 hSafe hRunPre hCoup
    (fun _ _ ⟨stH, ptr, len, curH, hEq, _, hBud, _⟩ => ⟨.halted stH ptr len curH, hEq, trivial, hBud⟩)
    (by simp only [hBud0, HaltMode.extraSteps, Nat.add_sub_cancel]; omega)
  have ⟨hHalt, hEq⟩ := halt_phase_of_mAll Q_out Sp dOut (optDecOut dOut) hLawOut hNE hLoad (by dsimp [Sp]; omega) (fun _ _ => rfl) mAll hmAllFst hmAllSnd (fun q hq => by
    obtain ⟨res, _, cEnd, hQ1, hHP, stH, ptr, len, _, hRE, hVal, _, hQS⟩ := hmAllSup q hq
    have hRE' := Option.some.inj hRE; subst hRE'; rcases hHP with ⟨rfl, hQE⟩; exact ⟨_, cEnd, hQ1, hQE ▸ hQS.trans hQ, hVal.2⟩)
  exact ⟨hHalt, by rw [evalOracleRAM_eq_map hLoad]; exact hEq⟩

/-! ## 8. Headline 2-Stage Soundness (`CoreLinked2`, `core_linked2_targetRAMWithin2`) -/

/-- Single-pass 2-stage pausing `VMProg` soundness package feeding directly into
`core_linked2_targetRAMWithin2` with additive Stage-1/Stage-2 budgets. -/
structure CoreLinked2 {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    {In₁ Ch In₂ Out St : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (addrBound w vmBase n_adv n_in₁ n_in₂ Q_A : Nat)
    (ansBG : G.Domain → Nat) (ansBW : W.Domain → Nat)
    (oa : OracleComp (unifSpec + G) Bool)
    (chooseComp : In₁ → OracleComp (unifSpec + W) (Ch × St))
    (findComp : St → In₂ → OracleComp (unifSpec + W) Out) : Type where
  prog : VMProg
  layout : VMLayout
  fn1Id : Nat
  fn2Id : Nat
  fp₀ : Nat
  hp₀ : Nat
  backupLen : Nat
  yieldFuel₁ : Nat
  stepFuel₁ : Nat
  budgetB₁ : Nat
  qB₁ : Nat
  yieldFuel₂ : Nat
  stepFuel₂ : Nat
  budgetB₂ : Nat
  qB₂ : Nat
  maxAnsWords : Nat
  hWF : layout.WellFormed prog
  hProgFit : progFitsW w prog
  hFpLt : fp₀ + 2 < hp₀
  hBkFits : 16 + backupLen ≤ layout.fnTableBase
  hBkIn : wordsFor w n_in₂ + 1 ≤ backupLen
  hBkVm : backupLen ≤ vmBase
  hFitFn1 : Fits w fn1Id
  hFitFn2 : Fits w fn2Id
  hFitFrameHP1 : Fits w (vmBase + layout.frameBase + hp₀ + wordsFor w n_in₁)
  hBootLenB : bootLen prog < 2 ^ 32
  hCoro : ∀ {AdvSt : Type} (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt)))
      (aSt₀ : AdvSt),
    Bank0CoroRefines w ansBG burst Q_A aSt₀ oa →
    Bank0BurstSafe G w addrBound n_adv ansBG burst →
    ∀ x₁ : In₁, (BitCodec.encode x₁).length ≤ n_in₁ →
      let st1₀ := stage1InitVMState w fn1Id fp₀ hp₀ (BitCodec.encode x₁)
      VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst
        (yieldFuel₁ + 1) stepFuel₁ st1₀ 0 (.ready aSt₀) ∧
      CoupledOnAns (W := W) ansBW
        (vmRunWithAdv (W := W) w prog burst (yieldFuel₁ + 1) stepFuel₁ st1₀ (.ready aSt₀))
        (chooseComp x₁)
        (fun r₁? chSt => ∃ stP ptr₁ len₁ curP,
          r₁? = some (.paused stP ptr₁ len₁ curP) ∧
          ValUnpacked w stP.mem ptr₁ len₁ chSt.1 ∧
          vmBudget maxAnsWords stP ≤ budgetB₁ ∧
          stP.queries ≤ qB₁ ∧
          fp₀ + 2 < stP.hp ∧
          Fits w (vmBase + layout.frameBase + stP.hp + wordsFor w n_in₂) ∧
          ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
            let st2₀ := mkStage2VMState w fn2Id fp₀ stP (BitCodec.encode x₂)
            VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords burst
              (yieldFuel₂ + 1) stepFuel₂ st2₀ stP.advSite curP ∧
            CoupledOnAns (W := W) ansBW
              (vmRunWithAdv (W := W) w prog burst (yieldFuel₂ + 1) stepFuel₂ st2₀ curP)
              (findComp chSt.2 x₂)
              (fun r₂? y => ∃ stH ptr₂ len₂ curH,
                r₂? = some (.halted stH ptr₂ len₂ curH) ∧
                ValUnpacked w stH.mem ptr₂ len₂ y ∧
                vmBudget maxAnsWords stH - vmBudget maxAnsWords st2₀ ≤ budgetB₂ ∧
                stH.queries ≤ qB₂))

private theorem stage2_phase_of_paused {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₂ Out : Type} [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {rA addrBound w n_adv n_in₂ vmBase T_A Q_A SpA D_A T₂ Q_out Sp fn2Id fp₀ backupLen maxAnsWords yf₂ sf₂ budgetB₂ qB₂ : Nat}
    {layout : VMLayout} {prog : VMProg} {pA : RAMProgram rA} {p₂ : RAMProgram (16 + rA)}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {stP : VMState} {curP : AdvCursor (AdvRunSt G addrBound w n_adv T_A Q_A SpA pA ansBG)}
    {cEnd₁ : RAMCfg (16 + rA)} {specComp : OracleComp (unifSpec + W) Out}
    (hLawOut : LawfulBitCodec Out) (dOut : Out)
    (hw64 : 64 ≤ w) (hDisj : addrBound ≤ vmBase) (hWF : layout.WellFormed prog)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hVm8 : Fits w (vmBase + 8)) (hQFit : Fits w (numQueries pA)) (hNumQLe : numQueries pA ≤ D_A)
    (hTail₂ : TailLayout vmBase 52 (52 + vmStepBodyLen + 1) (52 + vmStepBodyLen + 1 + 37) (52 + vmStepBodyLen + 1 + 37 + 1) pA p₂)
    (hHaltBlk₂ : HaltBlkOk w vmBase (52 + vmStepBodyLen + 1 + 37) layout p₂ .halt)
    (hPreBlk₂ : BlockAt p₂ 0 (stage2Prelude (Nat.le_add_right 16 rA) w vmBase layout fn2Id fp₀ backupLen 0))
    (hBkFits : 16 + backupLen ≤ layout.fnTableBase) (hBkIn : wordsFor w n_in₂ + 1 ≤ backupLen)
    (hBkVm : backupLen ≤ vmBase) (hFitFn2 : Fits w fn2Id) (hFitIn2 : Fits w (n_in₂ + (w - 1)))
    (hFpP : fp₀ + 2 < stP.hp) (hFitP2 : Fits w (vmBase + layout.frameBase + stP.hp + wordsFor w n_in₂))
    (hRelEnd₁ : VMStateRel vmBase layout prog stP cEnd₁)
    (hBkEnd₁ : ∀ a < backupLen, cEnd₁.data.mem (vmBase + 16 + a) = stP.bank0 a)
    (hCurEnd₁ : CursorHostRel (vmBase := vmBase) stP.advSite curP cEnd₁ 0)
    (hTouchEnd₁ : cEnd₁.touched.card + (wordsFor w n_in₂ + 1) + T₂ ≤ Sp)
    (hT2 : (7 * wordsFor w n_in₂ + 7 * backupLen + 40) + T_A + budgetB₂ + dispatchOverhead D_A * yf₂ ≤ T₂)
    (hQ2 : qB₂ ≤ Q_out) (x₂ : In₂) (hx₂ : (BitCodec.encode x₂).length ≤ n_in₂)
    (hSafe₂ : VMCoroSafe (W := W) w vmBase layout prog ansBW maxAnsWords (advBurst G addrBound w n_adv T_A Q_A SpA pA ansBG) (yf₂ + 1) sf₂ (mkStage2VMState w fn2Id fp₀ stP (BitCodec.encode x₂)) stP.advSite curP)
    (hCoup₂ : CoupledOnAns (W := W) ansBW
      (vmRunWithAdv (W := W) w prog (advBurst G addrBound w n_adv T_A Q_A SpA pA ansBG) (yf₂ + 1) sf₂ (mkStage2VMState w fn2Id fp₀ stP (BitCodec.encode x₂)) curP)
      specComp
      (fun r₂? y => ∃ stH ptr₂ len₂ curH, r₂? = some (.halted stH ptr₂ len₂ curH) ∧ ValUnpacked w stH.mem ptr₂ len₂ y ∧
        vmBudget maxAnsWords stH - vmBudget maxAnsWords (mkStage2VMState w fn2Id fp₀ stP (BitCodec.encode x₂)) ≤ budgetB₂ ∧ stH.queries ≤ qB₂)) :
    RAMPhaseHaltsStepAt W w p₂ T₂ Q_out Sp ansBW (fun _ => True) (fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem)) ⟨cEnd₁.data, cEnd₁.touched⟩ (BitCodec.encode x₂) ∧
    eqOnAnsAt (spec := W) ansBW ((fun o => decodeOrDefault dOut o.1) <$> evalRAMPhase (spec := W) w RAMMacros.none p₂ T₂ ⟨cEnd₁.data, cEnd₁.touched⟩ (BitCodec.encode x₂)) specComp := by
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA
  let bs₂ := BitCodec.encode x₂; have hBs₂ : bs₂.length ≤ n_in₂ := hx₂; have hWm₂ : wordsFor w bs₂.length ≤ wordsFor w n_in₂ := wordsFor_mono hBs₂
  have hFitLen2 : Fits w (bs₂.length + (w - 1)) := fits_of_le (by omega) hFitIn2
  have hLoad2 := ramLoad_ok hw64 ⟨cEnd₁.data, cEnd₁.touched⟩ bs₂ hFitLen2
  let c0₂ : RAMCfg (16 + rA) := ⟨0, ⟨cEnd₁.data.regs, writeWords cEnd₁.data.mem 0 (bs₂.length :: packBits w bs₂)⟩, 0, 0, cEnd₁.touched ∪ Finset.range ((packBits w bs₂).length + 1)⟩
  have hTouch0₂ : c0₂.touched.card + (T₂ - c0₂.time) ≤ Sp := by
    have := packBits_length_le w bs₂; have hU := Finset.card_union_le cEnd₁.touched (Finset.range ((packBits w bs₂).length + 1))
    simp only [Finset.card_range] at hU; simp only [c0₂]; omega
  obtain ⟨cLoop₂, hPreSpec⟩ := stage2Prelude_spec (spec := specAnsAt W ansBW) hr hw64 (M := RAMMacros.none) fn2Id fp₀ backupLen stP bs₂ hWF hPreBlk₂ hBkFits (by omega) hBkVm hFitFn2 (fits_of_le (by omega) hFitP2) hFpP hFitLen2 cEnd₁ c0₂ rfl rfl rfl hRelEnd₁ hBkEnd₁
  let tPre := 7 * wordsFor w bs₂.length + 7 * backupLen + 40
  have hPreRun : runIn (spec := specAnsAt W ansBW) w RAMMacros.none p₂ 0 52 (c0₂.time + tPre) c0₂ = pure (some cLoop₂) := by
    simpa only [Nat.zero_add] using hPreSpec.run c0₂ ⟨rfl, rfl⟩ (c0₂.time + tPre) le_rfl
  obtain ⟨⟨hLoopPc₂, _, hLoopRel₂, _, hLoopRegs₂⟩, hLoopTime₂⟩ := hPreSpec.post c0₂ ⟨rfl, rfl⟩ cLoop₂ (by simp)
  have hRunPre₂ := ramRunWithin_det_block (spec := specAnsAt W ansBW) (maxTime := T₂) (F := T₂) (by dsimp [c0₂, tPre]; omega) (by dsimp [c0₂]; omega) hPreRun
  have hCur0₂ := cursorHostRel_preserve hDisj hCurEnd₁ (fun i => hLoopRegs₂ (shiftReg i) (by simp [shiftReg]))
    (fun _ _ a ha => by rw [hLoopRel₂.bank0Mem a ha]; change stP.bank0 a = _; rw [← hRelEnd₁.bank0Mem a ha])
  let st2₀ := mkStage2VMState w fn2Id fp₀ stP bs₂
  obtain ⟨mAll₂, hmAllFst₂, hmAllSnd₂, hmAllSup₂⟩ := coro_host_coupled_run (W := W) (ansBW := ansBW) (maxAnsWords := maxAnsWords)
    (budgetEnd := vmBudget maxAnsWords st2₀ + budgetB₂) (loopPC := 52) (vmHandlerPC := 52 + vmStepBodyLen + 1) (haltPC := 52 + vmStepBodyLen + 1 + 37) (advBase := 52 + vmStepBodyLen + 1 + 37 + 1)
    .halt hw64 hDisj hWF hNE hVm8 hQFit hNumQLe hTail₂ hHaltBlk₂ hLoopPc₂ rfl hLoopRel₂ hCur0₂ hSafe₂ hRunPre₂ hCoup₂
    (fun _ _ ⟨stH, ptr₂, len₂, curH, hEq, _, hBud, _⟩ => ⟨.halted stH ptr₂ len₂ curH, hEq, trivial, by dsimp [st2₀, bs₂, vmCoroState]; omega⟩)
    (by simp only [HaltMode.extraSteps, Nat.add_sub_cancel]; dsimp [st2₀, bs₂, c0₂, tPre] at hLoopTime₂ hWm₂ ⊢; rw [Nat.add_sub_cancel_left]; omega)
  have ⟨hHalt₂, hEq₂⟩ := halt_phase_of_mAll Q_out Sp dOut (optPhaseDec dOut) hLawOut hNE hLoad2 hTouch0₂ (fun _ _ => rfl) mAll₂ hmAllFst₂ hmAllSnd₂ (fun q hq => by
    obtain ⟨res, _, cEnd₂, hQ1, hHP, stH, ptr₂, len₂, _, hRE, hVal₂, _, hQS⟩ := hmAllSup₂ q hq
    have hRE' := Option.some.inj hRE; subst hRE'; rcases hHP with ⟨rfl, hQE⟩; exact ⟨_, cEnd₂, hQ1, hQE ▸ hQS.trans hQ2, hVal₂.2⟩)
  exact ⟨hHalt₂, by rw [phaseDecOut_eq_map hLoad2]; exact hEq₂⟩

/-- **Headline 2-Stage Soundness (`core_linked2_targetRAMWithin2`)**:
compiles any `CoreLinked2` VM program + native `GameAdvRAMWithinAt` adversary `oa` into a native
macro-free `TargetRAMWithin2` adversary `(choose, find)` over live `RAMSnapshot (16 + rA)`
(`enc := id`, no Stage-2 re-booting, additive `T₁ + T₂ ≤ T_out` budgets) together with an exact
two-stage `CoupledOnAns` equivalence to `(chooseComp, findComp)`. -/
theorem core_linked2_targetRAMWithin2 {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
    {In₁ Ch In₂ Out St : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {addrBound w vmBase n_adv n_in₁ n_in₂ T_A Q_A D_A T₁ T₂ T_out Q_out D_out : Nat}
    {ansBG : G.Domain → Nat} {ansBW : W.Domain → Nat}
    {oa : OracleComp (unifSpec + G) Bool}
    {chooseComp : In₁ → OracleComp (unifSpec + W) (Ch × St)}
    {findComp : St → In₂ → OracleComp (unifSpec + W) Out}
    (hLawG : LawfulBitCodec G.Domain) (hLawCh : LawfulBitCodec Ch) (hLawOut : LawfulBitCodec Out)
    (dCh : Ch) (dOut : Out)
    (C : CoreLinked2 G W addrBound w vmBase n_adv n_in₁ n_in₂ Q_A ansBG ansBW oa chooseComp findComp)
    (hAdv : GameAdvRAMWithinAt G addrBound w n_adv ansBG T_A Q_A D_A oa)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hDisj : addrBound ≤ vmBase)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a)
    (hFitN : Fits w (n_adv + (w - 1)))
    (hFitIn1 : Fits w (n_in₁ + (w - 1))) (hFitIn2 : Fits w (n_in₂ + (w - 1)))
    (hInSmall1 : wordsFor w n_in₁ + 1 ≤ vmBase)
    (hFitDA : Fits w D_A)
    (hT1 : bootLen C.prog + (12 * wordsFor w n_in₁ + 39) + T_A + C.budgetB₁ +
      dispatchOverhead D_A * C.yieldFuel₁ + (7 * C.backupLen + 6) ≤ T₁)
    (hT2 : (7 * wordsFor w n_in₂ + 7 * C.backupLen + 40) + T_A + C.budgetB₂ +
      dispatchOverhead D_A * C.yieldFuel₂ ≤ T₂)
    (hTime : T₁ + T₂ ≤ T_out)
    (hQ : max C.qB₁ C.qB₂ ≤ Q_out)
    (hD : ramLinkFactor * D_A + 1312 * totalInstrs C.prog + 1000 * C.prog.size + 2 ^ 21 +
      (BitCodec.encode dCh).length + (BitCodec.encode dOut).length ≤ D_out) :
    ∃ (MidSt : Type)
      (choose : In₁ → OracleComp (unifSpec + W) (Ch × MidSt))
      (find : MidSt → In₂ → OracleComp (unifSpec + W) Out),
      TargetRAMWithin2 W w n_in₁ n_in₂ ansBW T_out Q_out D_out choose find ∧
      ∀ x₁ : In₁, (BitCodec.encode x₁).length ≤ n_in₁ →
        CoupledOnAns (W := W) ansBW
          (choose x₁)
          (chooseComp x₁)
          (fun a b => a.1 = b.1 ∧
            ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
              eqOnAnsAt (spec := W) ansBW (find a.2 x₂) (findComp b.2 x₂)) := by
  obtain ⟨rA, SpA, pA, aSt₀, hBitsA, hPc0A, _, _, _, hRegs0A, hMem0A, hRefA⟩ := bank0CoroRefines_of_gameAdv hLawG hAdv hw64 hFitN
  have hBurstSafe := bank0BurstSafe_advBurst (rA := rA) (addrBound := addrBound) (w := w) (n := n_adv) (T_A := T_A) (Q_A := Q_A) (SpA := SpA) (pA := pA) (ansBG := ansBG) hLawG hw64 hFitN
  let hr : 16 ≤ 16 + rA := Nat.le_add_right 16 rA
  let loopPC₁ := bootLen C.prog + 44; let vmHandlerPC₁ := loopPC₁ + vmStepBodyLen + 1; let haltPC₁ := vmHandlerPC₁ + 37; let advBase₁ := haltPC₁ + 13
  let loopPC₂ := 52; let vmHandlerPC₂ := loopPC₂ + vmStepBodyLen + 1; let haltPC₂ := vmHandlerPC₂ + 37; let advBase₂ := haltPC₂ + 1
  let p₁ := linkedProgram2Stage1 w vmBase C.layout C.prog C.fn1Id C.fp₀ C.hp₀ C.backupLen pA
  let p₂ := linkedProgram2Stage2 w vmBase C.layout C.fn2Id C.fp₀ C.backupLen pA
  let Sp := (wordsFor w n_in₁ + 1) + T₁ + (wordsFor w n_in₂ + 1) + T₂
  let choose : In₁ → OracleComp (unifSpec + W) (Ch × RAMSnapshot (16 + rA)) := fun x₁ =>
    (fun o => (decodeOrDefault dCh o.1, o.2)) <$> evalRAMPhase (spec := W) w RAMMacros.none p₁ T₁ (RAMSnapshot.empty (16 + rA)) (BitCodec.encode x₁)
  let find : RAMSnapshot (16 + rA) → In₂ → OracleComp (unifSpec + W) Out := fun σ x₂ =>
    (fun o => decodeOrDefault dOut o.1) <$> evalRAMPhase (spec := W) w RAMMacros.none p₂ T₂ σ (BitCodec.encode x₂)
  have hL16 : 16 ≤ C.layout.frameBase := by have := C.hWF.fnTable_ge; have := C.hWF.code_ge; have := C.hWF.callStack_ge; have := C.hWF.frame_ge; omega
  have hVm8 : Fits w (vmBase + 8) := fits_of_le (by omega) C.hFitFrameHP1
  have hFitBk : Fits w (vmBase + 16 + C.backupLen) := by have := C.hWF.code_ge; have := C.hWF.callStack_ge; have := C.hWF.frame_ge; have := C.hBkFits; exact fits_of_le (by omega) C.hFitFrameHP1
  have hNumQLe : numQueries pA ≤ D_A := (numQueries_le_length pA).trans ((length_le_ramProgramBits pA).trans hBitsA)
  have hQFit : Fits w (numQueries pA) := fits_of_le hNumQLe hFitDA
  have hBitsH : ramProgramBits p₁ + ramProgramBits p₂ + (BitCodec.encode dCh).length + (BitCodec.encode dOut).length ≤ D_out := by
    have := ramProgramBits_linkedProgram2_le (vmBase := vmBase) hw64 hw192 C.hWF C.hProgFit hBitsA C.hFitFn1 C.hFitFn2 (fits_of_le (by omega) C.hFitFrameHP1) C.hFpLt C.hBkVm C.hBootLenB hFitDA
    dsimp only [p₁, p₂]; omega
  have ⟨hTail₁, hPauseBlk₁⟩ := blockAt_tail (vmBase := vmBase) (loopPC := loopPC₁) (haltLen := 13) (pH := p₁)
    (pre := vmBootLoader hr C.prog vmBase C.layout.fnTableBase C.layout.codeBase C.layout.callStackBase C.layout.frameBase C.hp₀ ++ initInputCopy1 hr w vmBase C.layout C.fn1Id C.fp₀ C.hp₀ (bootLen C.prog))
    (haltBlk := vmPauseHaltBlock hr vmBase C.backupLen haltPC₁) (pA := pA)
    (by simp only [List.length_append, vmBootLoader_length, initInputCopy1_length, loopPC₁, bootLen]) (vmPauseHaltBlock_length ..) (by omega) rfl
  have ⟨hTail₂, hHaltBlk₂⟩ := blockAt_tail (vmBase := vmBase) (loopPC := loopPC₂) (haltLen := 1) (pH := p₂)
    (pre := stage2Prelude hr w vmBase C.layout C.fn2Id C.fp₀ C.backupLen 0) (haltBlk := vmHaltBlock hr) (pA := pA) (stage2Prelude_length ..) rfl le_rfl rfl
  have hPreBlk₂ : BlockAt p₂ 0 (stage2Prelude hr w vmBase C.layout C.fn2Id C.fp₀ C.backupLen 0) := by
    simpa only [p₂, linkedProgram2Stage2, List.nil_append, List.length_nil, List.append_assoc] using
      blockAt_append [] (stage2Prelude hr w vmBase C.layout C.fn2Id C.fp₀ C.backupLen 0)
        (vmStepProg (16 + rA) hr vmBase (advResumePC advBase₂ pA) loopPC₂ haltPC₂ ++ vmYieldReturnBlock hr vmBase loopPC₂ (some 1) vmHandlerPC₂ ++ vmHaltBlock hr ++ compileAdvTrampoline vmBase vmHandlerPC₂ advBase₂ pA)
  have hStage1Master : ∀ x₁ : In₁, (BitCodec.encode x₁).length ≤ n_in₁ →
      RAMPhaseHaltsStepAt W w p₁ T₁ Q_out Sp ansBW (fun _ => True)
        (fun out σ => (∃ c rem, BitCodec.decode (α := Ch) out = some (c, rem)) ∧
          ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
            RAMPhaseHaltsStepAt W w p₂ T₂ Q_out Sp ansBW (fun _ => True) (fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem)) σ (BitCodec.encode x₂))
        (RAMSnapshot.empty (16 + rA)) (BitCodec.encode x₁) ∧
      CoupledOnAns (W := W) ansBW (choose x₁) (chooseComp x₁)
        (fun a b => a.1 = b.1 ∧ ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ → eqOnAnsAt (spec := W) ansBW (find a.2 x₂) (findComp b.2 x₂)) := by
    intro x₁ hx₁; let bs₁ := BitCodec.encode x₁; have hBs₁ : bs₁.length ≤ n_in₁ := hx₁; have hWm₁ : wordsFor w bs₁.length ≤ wordsFor w n_in₁ := wordsFor_mono hBs₁
    obtain ⟨c0₁, cLoop₁, hLoad1, hTime0₁, hCard0₁, hLoopPc₁, hLoopTime₁, hLoopRel₁, hCur0₁, hRunPre₁⟩ :=
      stage1_boot_init_run (W := W) (ansBW := ansBW) (aSt₀ := aSt₀) (maxTime := T₁) (pH := p₁)
        (rest := vmStepProg (16 + rA) hr vmBase (advResumePC advBase₁ pA) loopPC₁ haltPC₁ ++ vmYieldReturnBlock hr vmBase loopPC₁ (some 1) vmHandlerPC₁ ++ vmPauseHaltBlock hr vmBase C.backupLen haltPC₁ ++ compileAdvTrampoline vmBase vmHandlerPC₁ advBase₁ pA)
        bs₁ (by simp only [p₁, linkedProgram2Stage1, advBase₁, haltPC₁, vmHandlerPC₁, loopPC₁, List.append_assoc])
        hw64 hDisj C.hWF C.hProgFit C.hFitFn1 (fits_of_le (by omega) C.hFitFrameHP1) C.hFpLt (by omega) (fits_of_le (by omega) hFitIn1) hPc0A hRegs0A hMem0A (by omega)
    obtain ⟨hSafe₁, hCoup₁⟩ := C.hCoro (advBurst G addrBound w n_adv T_A Q_A SpA pA ansBG) aSt₀ hRefA hBurstSafe x₁ hx₁
    have hBud0₁ : vmBudget C.maxAnsWords (stage1InitVMState w C.fn1Id C.fp₀ C.hp₀ bs₁) = 0 := by simp [vmBudget, stage1InitVMState]
    obtain ⟨mAll₁, hmAllFst₁, hmAllSnd₁, hmAllSup₁⟩ := coro_host_coupled_run (W := W) (ansBW := ansBW) (maxAnsWords := C.maxAnsWords)
      (budgetEnd := C.budgetB₁) (loopPC := loopPC₁) (vmHandlerPC := vmHandlerPC₁) (haltPC := haltPC₁) (advBase := advBase₁)
      (.pause C.backupLen) hw64 hDisj C.hWF hNE hVm8 hQFit hNumQLe hTail₁ ⟨hPauseBlk₁, C.hBkFits, C.hBkVm, hFitBk⟩ hLoopPc₁ rfl hLoopRel₁ hCur0₁ hSafe₁ hRunPre₁ hCoup₁
      (fun _ _ ⟨stP, ptr₁, len₁, curP, hEq, _, hBud, _⟩ => ⟨.paused stP ptr₁ len₁ curP, hEq, trivial, hBud⟩)
      (by simp only [hBud0₁, HaltMode.extraSteps, Nat.add_sub_cancel]; omega)
    have hStage2Of : ∀ p ∈ support mAll₁, ∃ outBits₁ cEnd₁, p.1 = some (outBits₁, cEnd₁) ∧ cEnd₁.queries ≤ Q_out ∧
        (∃ rem, BitCodec.decode (α := Ch) outBits₁ = some (p.2.1, rem)) ∧ decodeOrDefault dCh outBits₁ = p.2.1 ∧
        ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ n_in₂ →
          RAMPhaseHaltsStepAt W w p₂ T₂ Q_out Sp ansBW (fun _ => True) (fun out' _ => ∃ y rem, BitCodec.decode (α := Out) out' = some (y, rem)) ⟨cEnd₁.data, cEnd₁.touched⟩ (BitCodec.encode x₂) ∧
          eqOnAnsAt (spec := W) ansBW (find ⟨cEnd₁.data, cEnd₁.touched⟩ x₂) (findComp p.2.2 x₂) := by
      intro p hp
      obtain ⟨res₁, _, cEnd₁, hP1, hHostP₁, stP, ptr₁, len₁, curP, hResEq₁, hVal₁, _, hQSt₁, hFpP, hFitP2, hSt2Spec⟩ := hmAllSup₁ p hp
      have hResEq₁' := Option.some.inj hResEq₁; subst hResEq₁'; rcases hHostP₁ with ⟨rfl, hQEnd₁, hRelEnd₁, hBkEnd₁, hCurEnd₁⟩
      have hTouchEnd₁ : cEnd₁.touched.card ≤ (wordsFor w n_in₁ + 1) + T₁ := by
        have hT := ramRunWithin_touched_le (by rw [← hmAllFst₁, support_map]; exact ⟨p, hp, hP1⟩); omega
      have hDecCh : BitCodec.decode (α := Ch) (unpackWords w stP.mem ptr₁ len₁) = some (p.2.1, []) := by rw [hVal₁.2]; simpa using hLawCh p.2.1 []
      refine ⟨_, cEnd₁, hP1, hQEnd₁ ▸ hQSt₁.trans ((le_max_left _ _).trans hQ), ⟨[], hDecCh⟩, by simp [decodeOrDefault, hDecCh], fun x₂ hx₂ => ?_⟩
      obtain ⟨hSafe₂, hCoup₂⟩ := hSt2Spec x₂ hx₂
      exact stage2_phase_of_paused hLawOut dOut hw64 hDisj C.hWF hNE hVm8 hQFit hNumQLe hTail₂ hHaltBlk₂ hPreBlk₂ C.hBkFits C.hBkIn C.hBkVm C.hFitFn2 hFitIn2 hFpP hFitP2 hRelEnd₁ hBkEnd₁ hCurEnd₁ (Nat.add_le_add_right (Nat.add_le_add_right hTouchEnd₁ _) _) hT2 ((le_max_right _ _).trans hQ) x₂ hx₂ hSafe₂ hCoup₂
    refine ⟨⟨c0₁, hLoad1, ramRunHaltsAt_of_ramRunWithin hNE (Nat.le_trans (Nat.add_le_add (hCard0₁.trans (Nat.add_le_add_right hWm₁ 1)) (Nat.sub_le _ _)) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) fun o ho => ?_⟩, ?_⟩
    · simp only [supportAnsAt, simulateQ_restrictAnsAt_ramRunWithin, ← hmAllFst₁, support_map] at ho
      obtain ⟨p, hp, rfl⟩ := ho; obtain ⟨out₁, cEnd₁, hP1, hQE, ⟨rem, hDec⟩, _, hSt2⟩ := hStage2Of p hp
      exact ⟨out₁, cEnd₁, hP1, hQE, ⟨p.2.1, rem, hDec⟩, fun x₂ hx₂ => (hSt2 x₂ hx₂).1⟩
    · let cLift := simulateQ (unrestrictAnsAt hNE) ((fun p => (optPhaseOut dCh p.1, p.2)) <$> mAll₁)
      refine ⟨cLift, ?_, ?_, fun q hq => ?_⟩
      · unfold eqOnAnsAt; dsimp only [choose, cLift]
        rw [phaseMapOut_eq_map hLoad1, simulateQ_map, simulateQ_restrictAnsAt_ramRunWithin, simulateQ_map, simulateQ_restrictAnsAt_unrestrict, Functor.map_map, ← hmAllFst₁]; simp [Functor.map_map]
      · unfold eqOnAnsAt; dsimp only [cLift]; rw [simulateQ_map, simulateQ_restrictAnsAt_unrestrict, Functor.map_map, ← hmAllSnd₁]
      · simp only [supportAnsAt, cLift, simulateQ_restrictAnsAt_unrestrict, support_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq; obtain ⟨_, _, hP1, _, _, hDecEq, hSt2⟩ := hStage2Of p hp
        simp only [hP1, optPhaseOut]; exact ⟨hDecEq, fun x₂ hx₂ => (hSt2 x₂ hx₂).2⟩
  refine ⟨RAMSnapshot (16 + rA), choose, find, ?_, fun x₁ hx₁ => (hStage1Master x₁ hx₁).2⟩
  refine ⟨16 + rA, p₁, p₂, dCh, dOut, id, T₁, T₂, Sp, hTime, hBitsH, fun x₁ hx₁ => ?_, fun _ _ _ => rfl⟩
  exact ⟨(hStage1Master x₁ hx₁).1, by unfold eqOnAnsAt; dsimp [choose]; rw [show (fun cs : Ch × RAMSnapshot (16 + rA) => (cs.1, cs.2)) = id from funext fun ⟨_, _⟩ => rfl, id_map]⟩

end
end Computational.Proofs.WordRAMVM.FunVM.CoreLink
