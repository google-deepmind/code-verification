/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.MacroWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.GuardInputLen  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink2Exec  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: phase splitter, codec phases, `RAMPhaseHaltsAt`, and CLI guard (`Phase`)

Untrusted, strictly additive sidecar (`Compile/Touched/Phase.lean`).

Bridges block-level `BlockTouched` / `CompHaltTouchedWhere P` to closed phase-level touched-address
bounds `∀ a ∈ snap'.touched, a < B` across `ramRunPhase`:

1. **`supportAnsAt` / `supportHonest` ↔ `supportWhere` bridges** (`supportAnsAt_eq_supportWhere`,
   `supportHonest_eq_supportWhere`) and `ramLoad` touched bound (`ramLoad_touched_lt`,
   `emptySnap_touched_lt`).
2. **Phase glue touched lemmas**: `stStoreCode_instrsTouchedBelow`,
   `pairLoadCode_instrsTouchedBelow`, `finLoadCode_instrsTouchedBelow`, `desStore_blockTouched`,
   `initDesStore_blockTouched`, `pairSerHalt_blockTouched`, `finSerHalt_blockTouched`, and
   `pairSerShift1Halt_blockTouched`.
3. **Fuel-independent 3-block + `.halt` phase splitter (`phase3_touched_where`,
   `phase_compOKGHT_touched_where`, `compilePhase_touched_where`)**: splits any
   `some (out, c_end) ∈ supportWhere P (ramRunPhase w M p fuel snap bs)` across prefix `[0, lP)`,
   halt-aware body `[lP, lP + lB)`, suffix `[lP + lB, lP + lB + lS)`, and `.halt ptr len` — holding
   at **arbitrary** `fuel` (so `withKindFuels` / `withKindFuels2` and `stepFuel` inherit the exact
   same touched bound automatically!).
4. **`RAMPhaseHaltsAt` & `NativePhaseReloc.ramRunHaltsAt` lift** (`ramPhaseHaltsAt_with_touched`,
   `ramPhaseHaltsAt_to_ramRunHaltsAt_of_touched`): strengthens any `RAMPhaseHaltsAt` postcondition
   with `∀ a ∈ snap'.touched, a < B` and discharges `TransducerLink2Exec.ramPhaseHaltsAt_to_ramRunHaltsAt`
   for `B ≤ bankSize`.
5. **CLI `GuardInputLen` wrapper** (`guardInitP_touched_lt`, `guardHandleP_touched_lt`,
   `guardFinishP_touched_lt`): proves `guardInputLen n R` preserves `∀ a ∈ c.touched, a < B` whenever
   `0 < B`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Phase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMSnapshot RAMInstr
  RAMBinOp RAMCond Fits wordsFor packBits wordBits ramStep ramInstrPreCost ramStepWithin
  ramRunWithin ramLoad ramRunPhase ShortAnsAt specAnsAt restrictAnsAt supportAnsAt
  OracleRAMTransducer)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Run (runIn ramRunWithin_zero ramRunWithin_succ)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameDiscipline
  wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.PhaseSim (ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regLen regSt DesPre DesPost
  SerHaltPre serPreCode serPostCode stStoreCode pairLoadCode finLoadCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (shift1Code)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere implWhere
  supportWhere_eq_support_simulateQ supportWhere_subset_support mem_supportWhere_bind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt restrictHonest
  supportHonest)
open Computational.Proofs.WordRAM.Form1.Cli.GuardInputLen (rOk rZ rLen shiftInstr shiftProg
  guardInitP guardHandleP guardFinishP guardInputLen SnapRel CfgRel set_castAdd3_rel
  ramInstrPreCost_shift ramRunWithin_const_ok ramRunWithin_const_fault ramRunWithin_load_ok
  ramRunWithin_branch_eq_ok ramRunWithin_branch_lt_ok ramRunPhase_guardHandleP_poison_or_long
  ramRunPhase_guardFinishP_poison)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow BlockTouched BlockExitsTouched
  blockExitsTouched_of_det simple_blockExitsTouched blockExitsTouched_seq_of_left)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (HaltOrExit outCfg runInOrHalt
  mem_supportWhere_runInOrHalt_inl_iff runIn_some_supportWhere_mono_T
  mem_ramRunWithin_split_runInOrHalt BlockExitsHaltTouchedWhere BlockHaltTouchedWhere
  blockExitsHaltTouchedWhere_of_det CompOKGHT GenOKCFHT GenOKCHT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT SerOKPT SerOKT
  serHalt_blockTouched serShift1Halt_blockTouched)

/-! ## 1. `supportAnsAt` / `supportHonest` ↔ `supportWhere` and `ramLoad` / `.halt` helpers -/

section Bridges

theorem restrictAnsAt_eq_implWhere {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansW : spec.Domain → Nat) :
    restrictAnsAt (spec := spec) ansW = implWhere (ShortAnsAt spec ansW) := by
  funext t; cases t <;> rfl

theorem supportAnsAt_eq_supportWhere {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansW : spec.Domain → Nat) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansW oa = supportWhere (ShortAnsAt spec ansW) oa := by
  rw [supportAnsAt, restrictAnsAt_eq_implWhere, ← supportWhere_eq_support_simulateQ]

theorem restrictHonest_eq_implWhere {ι : Type} {spec : OracleSpec ι}
    (honestW : (q : spec.Domain) → spec.Range q → Prop) :
    restrictHonest (spec := spec) honestW = implWhere honestW := by
  funext t; cases t <;> rfl

theorem supportHonest_eq_supportWhere {ι : Type} {spec : OracleSpec ι}
    (honestW : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    supportHonest (spec := spec) honestW oa = supportWhere honestW oa := by
  rw [supportHonest, restrictHonest_eq_implWhere, ← supportWhere_eq_support_simulateQ]

theorem emptySnap_touched_lt (r B : Nat) :
    ∀ a ∈ (RAMSnapshot.empty r).touched, a < B := by
  intro a ha; simp [RAMSnapshot.empty] at ha

theorem ramLoad_time_zero {r w : Nat} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (h : ramLoad w snap bs = some c₀) : c₀.time = 0 := by
  unfold ramLoad at h; dsimp only at h; split_ifs at h; cases h; rfl

theorem ramLoad_touched_lt {r w B : Nat} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hload : ramLoad w snap bs = some c₀)
    (hsnap : ∀ a ∈ snap.touched, a < B)
    (hin : (packBits w bs).length + 1 ≤ B) :
    ∀ a ∈ c₀.touched, a < B := by
  unfold ramLoad at hload
  dsimp only at hload
  split_ifs at hload
  cases hload
  intro a ha
  rcases Finset.mem_union.mp ha with hs | hr
  · exact hsnap a hs
  · have := Finset.mem_range.mp hr; omega

/-- Any halting outcome from a `.halt ptr len` instruction at `c.pc` touches only addresses in
`[c.data.regs ptr, c.data.regs ptr + wordsFor w (c.data.regs len))`. -/
theorem ramRunWithin_halt_step_touchedBelow {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (maxTime F B : Nat)
    (c : RAMCfg r) (ptr len : Fin r) {out : List Bool} {c_end : RAMCfg r}
    (hp : p[c.pc]? = some (.halt ptr len))
    (hbnd : c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B)
    (hm : some (out, c_end) ∈ supportWhere P (ramRunWithin (spec := spec) w M p maxTime F c)) :
    TouchedBelow B c c_end := by
  have hm_raw := supportWhere_subset_support P _ hm
  cases F with
  | zero => rw [ramRunWithin_zero] at hm_raw; simp at hm_raw
  | succ F' =>
    rw [ramRunWithin_succ, mem_support_bind_iff] at hm_raw
    obtain ⟨s, hs, hk⟩ := hm_raw
    unfold ramStepWithin at hs
    rw [hp] at hs
    dsimp only at hs
    split_ifs at hs with hpre
    · rw [mem_support_bind_iff] at hs
      obtain ⟨s0, hs0, hs1⟩ := hs
      unfold ramStep at hs0
      rw [hp] at hs0
      dsimp only at hs0
      split_ifs at hs0 with hfit
      · simp only [support_pure, Set.mem_singleton_iff] at hs0
        subst hs0
        dsimp only at hs1
        split_ifs at hs1 with hpost
        · simp only [support_pure, Set.mem_singleton_iff] at hs1
          subst hs1
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact Basic.TouchedBelow.of_ico_le rfl hbnd
        · simp only [support_pure, Set.mem_singleton_iff] at hs1
          subst hs1; simp at hk
      · simp only [support_pure, Set.mem_singleton_iff] at hs0
        subst hs0; simp at hs1; subst hs1; simp at hk
    · simp only [support_pure, Set.mem_singleton_iff] at hs
      subst hs; simp at hk

end Bridges

/-! ## 2. Phase prefix & suffix glue touched lemmas (`Phase`, `CompileCodec`, `CompileCodec2`) -/

section Glue

@[simp] theorem initHp_isSimpleAll (HB : Nat) :
    isSimpleAll ([.const regHp HB] : List (RAMInstr numRegs)) = true := rfl

@[simp] theorem stStoreCode_isSimpleAll (FB : Nat) : isSimpleAll (stStoreCode FB) = true := rfl

@[simp] theorem pairLoadCode_isSimpleAll (dst : Nat) : isSimpleAll (pairLoadCode dst) = true := rfl

@[simp] theorem finLoadCode_isSimpleAll (dst : Nat) : isSimpleAll (finLoadCode dst) = true := rfl

theorem stStoreCode_instrsTouchedBelow (FB B : Nat) (c : RAMCfg numRegs) (hFB : FB + 1 < B) :
    InstrsTouchedBelow B (stStoreCode FB) c := by
  simp +decide only [stStoreCode, regFp, regSt, regT, regX, InstrsTouchedBelow, InstrTouchedBelow,
    exec, RAMBinOp.eval, MacroWord.Nav.set_regs, MacroWord.Nav.set_mem, Function.update_apply,
    ite_true, ite_false, true_and, and_true] at hFB ⊢
  exact ⟨by omega, hFB⟩

theorem pairLoadCode_instrsTouchedBelow (dst B : Nat) (c : RAMCfg numRegs)
    (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B) :
    InstrsTouchedBelow B (pairLoadCode dst) c := by
  simp +decide only [pairLoadCode, regFp, regC, regX, regT, regSt, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMBinOp.eval, MacroWord.Nav.set_regs, MacroWord.Nav.set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at hd hp ⊢
  exact ⟨hd, by omega, hp⟩

theorem finLoadCode_instrsTouchedBelow (dst B : Nat) (c : RAMCfg numRegs)
    (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (finLoadCode dst) c := by
  simp +decide only [finLoadCode, regFp, regC, regX, InstrsTouchedBelow, InstrTouchedBelow,
    exec, RAMBinOp.eval, MacroWord.Nav.set_regs, Function.update_apply, ite_true, ite_false,
    true_and, and_true] at hd ⊢
  exact hd

/-- `des ++ stStoreCode FB` touched bound (`FB + 2 ≤ HB`). -/
theorem desStore_blockTouched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lD FB HB tD : Nat} {t : Ty S} {In : List Bool → t.denote → Prop}
    {bs : List Bool} {v : t.denote}
    (hDes : DesOKT (spec := spec) w M enc p o lD HB tD t In)
    (hst : BlockAt p (o + lD) (stStoreCode FB))
    (hFB : FB + 2 ≤ HB) (hv : In bs v) :
    BlockTouched (spec := spec) w M p o (lD + 5) (DesPre w HB tD bs)
      (fun c => c.data.regs regHp + tD) := by
  obtain ⟨gD, hSD⟩ := hDes.1 bs v hv
  have hTD := hDes.2 bs v hv
  have hS2 : BlockExitsTouched (spec := spec) w M p (o + lD) 5
      (fun cD => HB ≤ cD.data.regs regHp) (fun cD => cD.data.regs regHp) := by
    simpa [stStoreCode] using
      simple_blockExitsTouched (stStoreCode FB) hst (stStoreCode_isSimpleAll FB)
        (fun cD _ hHB => stStoreCode_instrsTouchedBelow FB _ cD (by omega))
  refine (blockExitsTouched_seq_of_left hSD hTD hS2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  intro c _ _ hc _ ⟨_, hpost⟩
  exact ⟨by have := hc.2.2.2.1; have := hpost.2.1; omega, by have := hpost.2.2.1; omega⟩

/-- `[.const regHp HB] ++ des ++ stStoreCode FB` touched bound for `initPC` (`FB + 2 ≤ HB`). -/
theorem initDesStore_blockTouched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lD FB HB tD : Nat} {t : Ty S} {In : List Bool → t.denote → Prop}
    {bs : List Bool} {v : t.denote}
    (hhp : BlockAt p o [.const regHp HB])
    (hHB_fit : Fits w HB)
    (hDes : DesOKT (spec := spec) w M enc p (o + 1) lD HB tD t In)
    (hst : BlockAt p (o + 1 + lD) (stStoreCode FB))
    (hFB : FB + 2 ≤ HB) (hv : In bs v) :
    BlockTouched (spec := spec) w M p o (1 + (lD + 5))
      (fun c => DesPre w HB tD bs (exec (.const regHp HB) c))
      (fun _ => HB + tD) := by
  have h1 := block_mono (straight_spec (spec := spec) w M p [.const regHp HB] o hhp)
    (Pre' := fun c => DesPre w HB tD bs (exec (.const regHp HB) c))
    (fun _ _ _ => ⟨hHB_fit, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 1
      (fun c => DesPre w HB tD bs (exec (.const regHp HB) c)) (fun _ => HB + tD) :=
    (simple_blockExitsTouched [.const regHp HB] hhp (initHp_isSimpleAll HB)
      (fun _ _ _ => ⟨trivial, trivial⟩)).toBlockTouched
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 1) (lD + 5) (DesPre w HB tD bs)
      (fun c => c.data.regs regHp + tD) :=
    blockExitsTouched_of_det
      (Compile.Phase.desStore_spec w M enc p (o + 1) lD FB HB tD t bs v
        (hDes.1 bs v hv).choose_spec hst (Compile.Phase.fits_mono (by omega) hHB_fit))
      (fun c hpc hc => by
        have h := desStore_blockTouched hDes hst hFB hv (c.time + (tD + 5)) c
          (execs (stStoreCode FB) ((hDes.1 bs v hv).choose c)) ⟨hpc, hc⟩
        exact h (by
          rw [(Compile.Phase.desStore_spec w M enc p (o + 1) lD FB HB tD t bs v
            (hDes.1 bs v hv).choose_spec hst (Compile.Phase.fits_mono (by omega) hHB_fit)).run c
            ⟨hpc, hc⟩ _ le_rfl]
          simp))
  refine (blockExitsTouched_seq_of_left h1 hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ hc _ rfl
  refine ⟨hc, ?_⟩
  simp [exec, MacroWord.Nav.set_regs]

end Glue

/-! ## 3. Fuel-independent 3-block + `.halt` phase touched splitter -/

section PhaseSplitter

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Generic 3-block + `.halt` phase touched bound** (valid at **every** `fuel : Nat`!):
If `ramLoad w snap bs = some c₀` touches `< B`, prefix `[0, lP)` deterministically enters `[lP, lP + lB)`
touching `< B`, body `[lP, lP + lB)` satisfies `BlockSpec` + `BlockHaltTouchedWhere P` `< B`, suffix
`[lP + lB, lP + lB + lS)` deterministically reaches `p[lP + lB + lS]? = some (.halt ptr len)` touching
`< B`, and `ptr + wordsFor w len ≤ B`, then EVERY halting outcome in
`supportWhere P (ramRunPhase w M p fuel snap bs)` has `∀ a ∈ c_end.touched, a < B`. -/
theorem phase3_touched_where {r : Nat}
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel B : Nat)
    (snap : RAMSnapshot r) (bs : List Bool)
    {c₀ : RAMCfg r} (hload : ramLoad w snap bs = some c₀)
    (hc₀_tch : ∀ a ∈ c₀.touched, a < B)
    {lP lB lS tP tB tS : Nat}
    {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r}
    {fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {PreB PreS : RAMCfg r → Prop}
    (hP : BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) PostP tP
      (fun c => pure (some (gP c))))
    (hPT : BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B))
    (hPreB : PreB (gP c₀))
    (hB : BlockSpec (spec := spec) w M p lP lB PreB PostB tB fB)
    (hBT : BlockHaltTouchedWhere (spec := spec) P w M p lP lB PreB (fun _ => B))
    (hPreS : ∀ c₂, c₂.pc = lP + lB → some c₂ ∈ supportWhere P (fB (gP c₀)) →
      PostB (gP c₀) c₂ → PreS c₂)
    (hS : BlockSpec (spec := spec) w M p (lP + lB) lS PreS PostS tS
      (fun c => pure (some (gS c))))
    (hST : BlockTouched (spec := spec) w M p (lP + lB) lS PreS (fun _ => B))
    {ptr len : Fin r} (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hhalt_bnd : ∀ c₂, c₂.pc = lP + lB → some c₂ ∈ supportWhere P (fB (gP c₀)) →
      PostB (gP c₀) c₂ →
      (gS c₂).data.regs ptr + wordsFor w ((gS c₂).data.regs len) ≤ B) :
    ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := spec) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end hm
  unfold ramRunPhase at hm
  rw [hload] at hm
  have hc₀_pc : c₀.pc = 0 := ramLoad_pc hload
  have hc₀_t : c₀.time = 0 := ramLoad_time_zero hload
  suffices hTB : TouchedBelow B c₀ c_end by
    intro a ha
    by_cases h0 : a ∈ c₀.touched
    · exact hc₀_tch a h0
    · exact hTB a (Finset.mem_sdiff.mpr ⟨ha, h0⟩)
  have hPEx := blockExitsHaltTouchedWhere_of_det (P := P) hP hPT (fun _ _ h => h)
  -- Split 1: prefix `[0, lP)`
  rcases mem_ramRunWithin_split_runInOrHalt P w M p 0 lP fuel c₀ fuel (by omega) hm with
    hinr₁ | ⟨c₁, F₁, hF₁, hinl₁, hm₁⟩
  · exact (hPEx fuel c₀ (.inr (out, c_end)) hc₀_pc rfl (by simpa [Nat.zero_add] using hinr₁)).2
  · have ht₁ := (hPEx fuel c₀ (.inl c₁) hc₀_pc rfl (by simpa [Nat.zero_add] using hinl₁)).2
    dsimp only at ht₁
    have hc₁_r := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p 0 lP fuel c₀ c₁).1 hinl₁)
    have hc₁_f : some c₁ ∈ support (runIn (spec := spec) w M p 0 (0 + lP)
        (max fuel (c₀.time + tP)) c₀) := by
      simpa [Nat.zero_add] using
        Basic.runIn_some_mono_T w M p 0 lP (le_max_left fuel (c₀.time + tP)) c₀ c₁ hc₁_r
    rw [hP.run c₀ ⟨hc₀_pc, rfl⟩ _ (le_max_right _ _)] at hc₁_f
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₁_f
    subst hc₁_f
    have hpc₁ : (gP c₀).pc = lP := by
      have := (hP.post c₀ ⟨hc₀_pc, rfl⟩ (gP c₀) (by simp)).1.1; omega
    -- Split 2: body `[lP, lP + lB)`
    rcases mem_ramRunWithin_split_runInOrHalt P w M p lP (lP + lB) fuel (gP c₀) F₁ hF₁ hm₁ with
      hinr₂ | ⟨c₂, F₂, hF₂, hinl₂, hm₂⟩
    · exact ht₁.trans (hBT fuel (gP c₀) (.inr (out, c_end)) ⟨hpc₁, hPreB⟩ hinr₂)
    · have ht₂ := hBT fuel (gP c₀) (.inl c₂) ⟨hpc₁, hPreB⟩ hinl₂
      dsimp only at ht₂
      have hc₂_w := (mem_supportWhere_runInOrHalt_inl_iff P w M p lP (lP + lB) fuel
        (gP c₀) c₂).1 hinl₂
      have hc₂_f := runIn_some_supportWhere_mono_T P w M p lP (lP + lB)
        (le_max_left fuel ((gP c₀).time + tB)) (gP c₀) c₂ hc₂_w
      rw [hB.run (gP c₀) ⟨hpc₁, hPreB⟩ _ (le_max_right _ _)] at hc₂_f
      obtain ⟨⟨hpc₂, hpB⟩, -⟩ :=
        hB.post (gP c₀) ⟨hpc₁, hPreB⟩ c₂ (supportWhere_subset_support P _ hc₂_f)
      have hpreS₂ := hPreS c₂ hpc₂ hc₂_f hpB
      have hSEx := blockExitsHaltTouchedWhere_of_det (P := P) hS hST (fun _ _ h => h)
      -- Split 3: suffix `[lP + lB, lP + lB + lS)`
      rcases mem_ramRunWithin_split_runInOrHalt P w M p (lP + lB) (lP + lB + lS) fuel c₂ F₂
          hF₂ hm₂ with hinr₃ | ⟨c₃, F₃, _, hinl₃, hm₃⟩
      · exact (ht₁.trans ht₂).trans (hSEx fuel c₂ (.inr (out, c_end)) hpc₂ hpreS₂ hinr₃).2
      · have ht₃ := (hSEx fuel c₂ (.inl c₃) hpc₂ hpreS₂ hinl₃).2
        dsimp only at ht₃
        have hc₃_r := supportWhere_subset_support P _
          ((mem_supportWhere_runInOrHalt_inl_iff P w M p (lP + lB) (lP + lB + lS) fuel c₂ c₃).1
            hinl₃)
        have hc₃_f := Basic.runIn_some_mono_T w M p (lP + lB) (lP + lB + lS)
          (le_max_left fuel (c₂.time + tS)) c₂ c₃ hc₃_r
        rw [hS.run c₂ ⟨hpc₂, hpreS₂⟩ _ (le_max_right _ _)] at hc₃_f
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₃_f
        subst hc₃_f
        have hpc₃ : (gS c₂).pc = lP + lB + lS := by
          have := (hS.post c₂ ⟨hpc₂, hpreS₂⟩ (gS c₂) (by simp)).1.1; omega
        have ht₄ := ramRunWithin_halt_step_touchedBelow P w M p fuel F₃ B (gS c₂) ptr len
          (by rw [hpc₃]; exact hhalt) (hhalt_bnd c₂ hpc₂ hc₂_f hpB) hm₃
        exact ((ht₁.trans ht₂).trans ht₃).trans ht₄

end PhaseSplitter

/-! ## 4. Specialization to `CompOKGHT P` bodies & `CompileRed.phaseProg` -/

section CompPhase

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Phase touched bound for a `CompOKGHT P` body** (`P ⇒ Ans` gives `z.1 ∈ gsupp I Ans`). -/
theorem phase_compOKGHT_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel B : Nat)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ)
    {c₀ : RAMCfg numRegs} (hload : ramLoad w snap bs = some c₀)
    (hc₀_tch : ∀ a ∈ c₀.touched, a < B)
    {lP lB lS tP tS hb dst room : Nat} {offs : Slots} {time : Env Γ → Nat}
    {gP gS : RAMCfg numRegs → RAMCfg numRegs} {PreS : RAMCfg numRegs → Prop}
    {ptr len : Fin numRegs}
    (hP : BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP
      (fun c => pure (some (gP c))))
    (hPT : BlockTouched (spec := wireSpec I) w M p 0 lP (fun c => c = c₀) (fun _ => B))
    (hpre : FramePre w enc ρ offs hb dst room (time ρ) (gP c₀))
    (hfits : compFitsW w enc Ans cm ρ)
    (hhpB : (gP c₀).data.regs regHp + time ρ ≤ B)
    (hok : CompOKGHT P w M enc Ans p lP lB cm offs dst room time)
    (hS : BlockSpec (spec := wireSpec I) w M p (lP + lB) lS PreS (fun _ _ => True) tS
      (fun c => pure (some (gS c))))
    (hST : BlockTouched (spec := wireSpec I) w M p (lP + lB) lS PreS (fun _ => B))
    (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hsuf : ∀ v c₂, c₂.pc = lP + lB →
      FrameDiscipline w enc t hb dst room (time ρ) (gP c₀) v c₂ →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      PreS c₂ ∧ (gS c₂).data.regs ptr + wordsFor w ((gS c₂).data.regs len) ≤ B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈
        supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨F, _, hJ⟩ := hok.1 ρ hb
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c₀)
      (fun _ c₂ => ∃ v, FrameDiscipline w enc t hb dst room (time ρ) (gP c₀) v c₂ ∧
        v ∈ gsupp I Ans (wireEval cm ρ))
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c₀)) := by
    refine ((hJ.toBlockSpec.mono
      (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun c c₂ ⟨_, hc⟩ ⟨hpc₂, v, _, hd, hgs⟩ => by
        subst hc
        exact ⟨hpc₂, v, hd, hgs⟩)
      le_rfl).congr_f (fun c hc => by rw [hc.2]))
  have hBT1 : BlockHaltTouchedWhere (spec := wireSpec I) P w M p lP lB (fun c => c = gP c₀)
      (fun _ => B) :=
    (hok.2 ρ hb).mono (fun _ _ h => by subst h; exact ⟨hpre, hfits⟩)
      (fun _ _ h => by subst h; exact hhpB)
  intro out c_end hm
  exact phase3_touched_where P w M p fuel B snap bs hload hc₀_tch
    (PreB := fun c => c = gP c₀)
    (PreS := PreS)
    hP hPT rfl hB1 hBT1
    (fun c₂ hpc₂ _ ⟨v, hd, hv⟩ => (hsuf v c₂ hpc₂ hd hv).1)
    hS hST hhalt
    (fun c₂ hpc₂ _ ⟨v, hd, hv⟩ => (hsuf v c₂ hpc₂ hd hv).2) hm

/-- **`CompileRed.phaseProg` wrapper** from a `GenOKCFHT P` generator (covers both static
`GenOKCHT P` via `.toF` and input-specialized `GenOKCFHT P`). -/
theorem phaseProg_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : ExprCompile.Gen}
    {lB req : Nat} {F : Env Γ → Nat}
    (hg : GenOKCFHT P w M enc Ans g lB req F cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel B : Nat)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    {c₀ : RAMCfg numRegs} (hload : ramLoad w snap bs = some c₀)
    (hc₀_tch : ∀ a ∈ c₀.touched, a < B)
    {tP tS hb : Nat} {gP gS : RAMCfg numRegs → RAMCfg numRegs} {PreS : RAMCfg numRegs → Prop}
    (hP : BlockSpec (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      0 pc.pre.length (fun c => c = c₀) (fun _ _ => True) tP (fun c => pure (some (gP c))))
    (hPT : BlockTouched (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      0 pc.pre.length (fun c => c = c₀) (fun _ => B))
    (hpre : FramePre w enc ρ pc.offs hb pc.dst pc.room (F ρ) (gP c₀))
    (hfits : compFitsW w enc Ans cm ρ)
    (hhpB : (gP c₀).data.regs regHp + F ρ ≤ B)
    (hS : BlockSpec (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      (pc.pre.length + lB) pc.suf.length PreS (fun _ _ => True) tS (fun c => pure (some (gS c))))
    (hST : BlockTouched (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      (pc.pre.length + lB) pc.suf.length PreS (fun _ => B))
    (hsuf : ∀ v c₂, c₂.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room (F ρ) (gP c₀) v c₂ →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      PreS c₂ ∧ (gS c₂).data.regs pc.ptr + wordsFor w ((gS c₂).data.regs pc.len) ≤ B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hblk : BlockAt Pprog pc.pre.length (g pc.offs pc.dst pc.pre.length) :=
    blockAt_append _ _ _
  have hok := ok Pprog pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have hhalt : Pprog[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [Pprog, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
      by omega]
  intro out c_end hm
  exact phase_compOKGHT_touched_where P w M enc Ans Pprog fuel B snap bs cm ρ hload hc₀_tch
    hP hPT (Compose.FramePre.mono_head hpre (htb ρ)) hfits
    (by have := htb ρ; omega) hok hS hST hhalt
    (fun v c₂ hpc₂ hd hv => hsuf v c₂ hpc₂ (CompileCodec.frameDiscipline_mono hd (htb ρ)) hv) hm

end CompPhase

/-! ## 5. `RAMPhaseHaltsAt` & `NativePhaseReloc.ramRunHaltsAt` combinators -/

section LinkBridge

/-- Combine an existing `RAMPhaseHaltsAt` proof with a `supportWhere (ShortAnsAt spec ansW)`
touched bound `< B` to enrich the postcondition with `∀ a ∈ snap'.touched, a < B`. -/
theorem ramPhaseHaltsAt_with_touched {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S B : Nat} {M : RAMMacros} {p : RAMProgram r} {ansW : spec.Domain → Nat}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hHalts : RAMPhaseHaltsAt spec w M p T Q S ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w M p T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsAt spec w M p T Q S ansW
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs := by
  intro o ho
  obtain ⟨out, c, rfl, ht, hq, hs, hp⟩ := hHalts o ho
  rw [supportAnsAt_eq_supportWhere] at ho
  exact ⟨out, c, rfl, ht, hq, hs, hp, hTch ho⟩

/-- Direct bridge to `TransducerLink2Exec.ramPhaseHaltsAt_to_ramRunHaltsAt` when `B ≤ bankSize`. -/
theorem ramPhaseHaltsAt_to_ramRunHaltsAt_of_touched {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S B bankSize : Nat} {ansW : spec.Domain → Nat}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hB : B ≤ bankSize)
    (hHalts : RAMPhaseHaltsAt spec w RAMMacros.none p T Q S ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    ∃ c₀ : RAMCfg r,
      ramLoad w snap bs = some c₀ ∧
      c₀.time = 0 ∧
      c₀.queries = 0 ∧
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt spec w p T Q S ansW
        (fun s => ∀ a ∈ s, a < bankSize)
        (fun out snap' => (post out snap' ∧ ∀ a ∈ snap'.touched, a < B) ∧
          1 + wordsFor w out.length ≤ T) T c₀ :=
  Computational.Proofs.WordRAM.Link.TransducerLink2Exec.ramPhaseHaltsAt_to_ramRunHaltsAt
    spec hw hNE (ramPhaseHaltsAt_with_touched spec hHalts hTch)
    (fun _ _ h a ha => lt_of_lt_of_le (h.2 a ha) hB)

end LinkBridge


end Computational.Proofs.WordRAM.Compile.Touched.Phase
