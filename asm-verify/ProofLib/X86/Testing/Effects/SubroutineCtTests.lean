/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import SpecsX86.Ct
import ProofLib.X86.Effects.SubroutineCt
import ProofLib.X86.Testing.V4StressCtUpper
import ProofLib.X86.Lowering.CertDefs
import ProofLib.X86.V4.L1Rules
import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Sep.Tactics

/-!
# End-to-End x86-64 Constant-Time Adequacy & Witness Suite (`ProofLib.X86.Testing.Effects.SubroutineCtTests`)

Verifies the 0-TCB x86-64 constant-time adequacy bridge (`ProofLib.X86.Effects.SubroutineCt`) and
`.classicCt` / `.traced` gating end-to-end with **zero** `hTrace` hypotheses and **zero** `sorry`:
1. **Disjoint negative-witness refutation**: `HasTraceDivergence` and `HitsVarTime` unconditionally
   refute `SpecsX86.subroutine_ct_with` and `SpecsX86.ComputesCT` under `EnvModel.noSyscalls`.
2. **Inhabited end-to-end `SpecsX86.ComputesCT .classicCt .noSyscalls` on concrete
   `x86_ct_upper_loop`** (`x86CtUpperLoopBytes`, 39 bytes / 15 instructions from
   `ProofLib.X86.Testing.V4StressCtUpper`), proved strictly through `X86.ReachesEff` +
   `computesCt_noSyscalls_of_reachesEff_classicCt` + `totalOnSecrets_of_patchRw`.
3. **Concrete positive operand-precise `.nonDit` witness**: `mov rax, rdi; shl rax, cl; ret`
   shifting a **secret** 64-bit limb (`rdi`) by a **public** shift count (`rcx`/`cl`) proves
   inhabited `SpecsX86.ComputesCT .classicCt .noSyscalls`.
4. **Concrete negative witnesses** (each genuinely inhabited and refuting `ComputesCT`):
   - `shl rdi, cl; ret` with secret `cl` (`1` vs `2`) → `HasTraceDivergence`;
   - `test rdi, rdi; jz +1; nop; ret` with secret `rdi` (`0` vs `1`) → `HasTraceDivergence`;
   - `mov al, [rsi + rdi]; ret` with secret offset `rdi` (`0` vs `1`) → `HasTraceDivergence`;
   - `bsf rax, rdi; ret` with secret `rdi` (`1` vs `2`) → `HasTraceDivergence`;
   - `rcl rdi, 1; ret` AND `rcl rdi, 0; ret` → `HitsVarTime` (fail-closed even at `count = 0`);
   - `addsd xmm0, xmm1; ret` → `HitsVarTime`.
5. **Lowering checker `.erased`-gating & CPS `x86V4Arch .traced` checks**: verifies
   `stepNormalInsn?`, `stepRelocDisp32Insn?`, and `stepRelocDisp32ExtInsn?` reject all `.varTime`,
   `div`, non-`isaRaw` `.nonDit`, and `.casAtm` ops under `.traced`, accept them under `.erased`,
   keep CT-safe ops accepted under `.traced`, and verifies real CPS `x86V4Arch .traced` emits
   operand-precise `.nonDit [vSrc]` on `Op.isaRaw rawBsf64` (agreeing with `x86L0Machine`) while
   failing closed to `X86.pure False` on `Op.isaRaw rawAddsd` and `wpSyscall`.
6. **Conditional-branch consistency, declassification soundness, & oracle completeness**: proves
   `condBranchInfo?_spec`, `forcedBranchEffects_eq_stepEffects`, `modelStepReaches_of_declassReaches_false`,
   `subroutine_ct_iff_declass_nil`, `computesCT_implies_subroutine_ok_with`, and oracle completeness
   projecting `ComputesCT` under `EnvModel.linuxAlloc` and `EnvModel.linuxAllocRand` to
   `subroutine_ok_with` over `Program.alloc` and `Program.allocRand`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Testing.Effects.SubroutineCtTests

open AsmCore hiding EnvModel
open _root_.X86 _root_.X86.Effects SpecsX86
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.Lowering
open scoped SpecsX86

/-! ## 1. Disjoint Negative-Witness Soundness (`HasTraceDivergence`, `HitsVarTime`) -/

private theorem stepsUntilTrace_implies_done_noSyscalls {model : LeakageModel}
    {retAddr : BitVec 64} {st0 : X86.State}
    {done : X86.State → List X86.Effect → Prop}
    (hdone_stop : ∀ s' tr', done s' tr' → SubroutineStop retAddr st0 s')
    (hdone_noHalt : ∀ s' tr', s'.status = .Halted → ¬ done s' tr')
    {hist : List X86.Effect} {s sf : X86.State} {tr : List X86.Effect}
    (hU : StepsUntilTrace model .noSyscalls () (SubroutineStop retAddr st0) hist s sf tr)
    (hR : ModelStepReaches model .noSyscalls () done s hist)
    (hret_nofetch : Returned retAddr st0 sf → Program.noSyscalls.fetchMem sf.mem sf.rip = none) :
    done sf (hist ++ tr) := by
  induction hU with
  | @done _ s hstop =>
    cases hR with
    | here hd => simpa using hd
    | step hrun _ hnext =>
      have hret : Returned retAddr st0 s := by
        rcases hstop with h | h | ⟨_, h⟩ | h
        · exact h
        · rw [hrun] at h; cases h
        · rw [hrun] at h; cases h
        · rw [hrun] at h; cases h
      have hnf := hret_nofetch hret
      have hhalt : ModelStepReaches model .noSyscalls () done _ _ :=
        hnext _ (Step.halt_unmapped hrun hnf rfl)
      cases hhalt with
      | here hd => exact (hdone_noHalt _ _ rfl hd).elim
      | step hrun' _ _ => cases hrun'
  | step hnot h1 _ ih =>
    cases hR with
    | here hd => exact absurd (hdone_stop _ _ hd) hnot
    | step _ _ hnext =>
      simpa [List.append_assoc] using ih (hnext _ h1) hret_nofetch

private theorem outcome_implies_stop {abi : AbiPolicy} {α : Type}
    {spec : SpecsX86.Spec α} {retAddr : BitVec 64} {x : α} {R : SpecsX86.SepProp}
    {s0 sf : X86.State} (h : SubroutineOutcomeWith abi spec retAddr x R s0 sf) :
    SubroutineStop retAddr s0 sf := by
  rcases h with ⟨hret, _, _⟩ | ⟨hp, _⟩ | ⟨code, hex, _⟩ | ⟨hoom, _⟩
  · exact Or.inl hret
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hex⟩))
  · exact Or.inr (Or.inr (Or.inr hoom))

private theorem outcome_not_halted {abi : AbiPolicy} {α : Type}
    {spec : SpecsX86.Spec α} {retAddr : BitVec 64} {x : α} {R : SpecsX86.SepProp}
    {s0 sf : X86.State} (hhalt : sf.status = .Halted)
    (h : SubroutineOutcomeWith abi spec retAddr x R s0 sf) : False := by
  rcases outcome_implies_stop h with ⟨_, _, hr⟩ | hr | ⟨_, hr⟩ | hr <;>
    (rw [hhalt] at hr; cases hr)

/-- Any `HasTraceDivergence` witness under `EnvModel.noSyscalls` unconditionally refutes
    `SpecsX86.subroutine_ct_with`. -/
theorem not_subroutine_ct_of_hasTraceDivergence {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {entryInv : X86.State → Prop}
    (hdiv : HasTraceDivergence model .noSyscalls codeLoaded entry_rip validLayout
      (fun loc p s st => spec.pre (loc, ⟨p, s⟩) st) entryInv) :
    ¬ subroutine_ct_with model .noSyscalls abi codeLoaded entry_rip validLayout spec entryInv := by
  intro hct
  rcases hdiv with ⟨oracle, cenv, envPub, loc, p, s₁, s₂, R₁, R₂, st₁, st₂, sf₁, sf₂,
    tr₁, tr₂, t₁, t₂, hval, hvl, hok₁, hpub₁, hpre₁, hok₂, hpub₂, hpre₂,
    hU₁, hU₂, hnf₁, hnf₂, ht₁, ht₂, hne⟩
  obtain ⟨trace, _ex, _st, hruns⟩ := hct oracle hval cenv envPub loc p hvl
  have hd₁ := stepsUntilTrace_implies_done_noSyscalls
    (fun _ _ hd => outcome_implies_stop hd.1)
    (fun _ _ hh hd => outcome_not_halted hh hd.1)
    hU₁ (hruns s₁ R₁ st₁ hok₁ hpub₁ hpre₁) hnf₁
  have hd₂ := stepsUntilTrace_implies_done_noSyscalls
    (fun _ _ hd => outcome_implies_stop hd.1)
    (fun _ _ hh hd => outcome_not_halted hh hd.1)
    hU₂ (hruns s₂ R₂ st₂ hok₂ hpub₂ hpre₂) hnf₂
  have h1 : some t₁ = some trace := ht₁.symm.trans (by simpa using hd₁.2.2.2)
  have h2 : some t₂ = some trace := ht₂.symm.trans (by simpa using hd₂.2.2.2)
  exact hne (Option.some.inj (h1.trans h2.symm))

/-- Any `HasTraceDivergence` witness under `EnvModel.noSyscalls` unconditionally refutes
    `SpecsX86.ComputesCT`. -/
theorem not_computesCt_of_hasTraceDivergence {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {entryInv : X86.State → Prop}
    (hdiv : HasTraceDivergence model .noSyscalls codeLoaded entry_rip enc.validLayout enc.pre entryInv) :
    ¬ ComputesCT model .noSyscalls codeLoaded entry_rip f enc abi entryInv :=
  fun h => not_subroutine_ct_of_hasTraceDivergence hdiv h.2

/-- Any `HitsVarTime` witness under `EnvModel.noSyscalls` unconditionally refutes
    `SpecsX86.subroutine_ct_with`. -/
theorem not_subroutine_ct_of_hitsVarTime {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {entryInv : X86.State → Prop}
    (hvt : HitsVarTime model .noSyscalls codeLoaded entry_rip validLayout
      (fun loc p s st => spec.pre (loc, ⟨p, s⟩) st) entryInv) :
    ¬ subroutine_ct_with model .noSyscalls abi codeLoaded entry_rip validLayout spec entryInv := by
  intro hct
  rcases hvt with ⟨oracle, cenv, loc, p, s, R, st, sf, tr, hval, hvl, hok, hpre, hU, hnf, hnone⟩
  obtain ⟨trace, _ex, _st, hruns⟩ := hct oracle hval cenv () loc p hvl
  have hd := stepsUntilTrace_implies_done_noSyscalls
    (fun _ _ hd => outcome_implies_stop hd.1)
    (fun _ _ hh hd => outcome_not_halted hh hd.1)
    hU (hruns s R st hok rfl hpre) hnf
  have hEq : none = some trace := hnone.symm.trans (by simpa using hd.2.2.2)
  cases hEq

/-- Any `HitsVarTime` witness under `EnvModel.noSyscalls` unconditionally refutes
    `SpecsX86.ComputesCT`. -/
theorem not_computesCt_of_hitsVarTime {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {entryInv : X86.State → Prop}
    (hvt : HitsVarTime model .noSyscalls codeLoaded entry_rip enc.validLayout enc.pre entryInv) :
    ¬ ComputesCT model .noSyscalls codeLoaded entry_rip f enc abi entryInv :=
  fun h => not_subroutine_ct_of_hitsVarTime hvt h.2

/-! ## 2. Shared Code-Slicing, `ret` Stepping, & Concrete Memory Helpers -/

def testCodeBase : BitVec 64 := 0x100000#64
private def testRetAddr  : BitVec 64 := 0x00000000DEADBEEF#64
private def testRsp      : BitVec 64 := 0x200008#64
private def testBufAddr  : BitVec 64 := 0x300000#64

private theorem codeAt_slice {base : BitVec 64} {code : List (BitVec 8)} (off len : Nat)
    (hbound : code.length ≤ 2 ^ 64) (hle : off + len ≤ code.length) :
    X86.Entails (X86.codeAt base code)
      (X86.codeAt (base + BitVec.ofNat 64 off) ((code.drop off).take len)) := by
  have hsplit : code = code.take off ++ ((code.drop off).take len ++ code.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have htake_len : (code.take off).length = off := List.length_take_of_le (by omega)
  have h1len : (code.take off).length + ((code.drop off).take len ++ code.drop (off + len)).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsplit
    rw [List.length_append] at this; omega
  have h2len : ((code.drop off).take len).length + (code.drop (off + len)).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsplit
    rw [List.length_append, List.length_append] at this; omega
  have hca : X86.codeAt base code =
      X86.codeAt base (code.take off ++ ((code.drop off).take len ++ code.drop (off + len))) :=
    congrArg (X86.codeAt base) hsplit
  rw [hca, X86.codeAt_append h1len, htake_len, X86.codeAt_append h2len]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem codeAt_extract_slice {base : BitVec 64} {code : List (BitVec 8)} (off len : Nat)
    (hbound : code.length ≤ 2 ^ 64) (hle : off + len ≤ code.length) :
    X86.Entails (X86.codeAt base code)
      (X86.sepConj (X86.codeAt base code)
        (X86.codeAt (base + BitVec.ofNat 64 off) ((code.drop off).take len))) :=
  X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
    (X86.sepConj_mono (X86.Entails.refl _) (codeAt_slice off len hbound hle))

private theorem agreeExcept_readReg64 {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (r : Reg64) :
    rb2.readReg64 r = rb1.readReg64 r :=
  (h.1 r (by cases r <;> rfl)).symm

private theorem agreeExcept_readReg8 {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (r : Reg8) :
    rb2.readReg8 r = rb1.readReg8 r := by
  simp only [X86Regs.readReg8, show rb2.regs.get r.toReg64 = rb1.regs.get r.toReg64 from
    agreeExcept_readReg64 h r.toReg64]

private theorem agreeExcept_df {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) :
    rb2.rflags.df = rb1.rflags.df :=
  h.2.2.1.2.2.2.2.2.2.symm

private theorem agreeExcept_mxcsr {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) :
    rb2.mxcsr = rb1.mxcsr :=
  h.2.2.2.1

private theorem agreeExcept_cf {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb1 rb2) (hcf : uf.cf = false) :
    rb2.rflags.cf = rb1.rflags.cf :=
  (h.2.2.1.1 hcf).symm

section X86SepHelpers
open scoped _root_.X86.SepNotation

/-- Traced `ret` (`0xC3`) step reading the exclusive return-address slot `X86.retSlot rsp retAddr`. -/
private theorem step_ret_ct {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc rsp retAddr : BitVec 64} {rb : X86Regs} {ct : List X86.Effect}
    (hrsp : rb.readReg64 .rsp = rsp) :
    X86.ReachesEff Program.noSyscalls onExit pc
      (X86.codeAt pc [0xC3#8] ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb.writeReg64 .rsp (rsp + 8#64)) ∗
        X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
        X86.ctTraceOwn (ct ++ [.pc pc, .memRead rsp 8])) := by
  have hdec : X86.decode [0xC3#8] = some (.ret 0#16, 1) := by decide +kernel
  have hraw := X86.ReachesEff.step_mem_read_ct
    (prog := Program.noSyscalls) (onExit := onExit)
    (pc := pc) (nextPc := retAddr) (addr := rsp) (bs := [0xC3#8]) (inst := .ret 0#16)
    (rb := rb) (rb' := rb.writeReg64 .rsp (rsp + 8#64)) (q := .full)
    (memBs := AsmCore.leBytes64 retAddr) (ug := 0#16) (uf := RFlagsMask.none)
    (ct := ct) (ctDelta := [.pc pc, .memRead rsp 8])
    rfl (by decide) (by decide) hdec (fun s hRun hRip hRb hCan hBytes => by
      have hsRsp : s.readReg64 .rsp = rsp := by
        have := congrArg (fun r => r.readReg64 .rsp) hRb
        simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using this.trans hrsp
      have hcan8 : s.mem.canRead rsp 8 = true := by simpa [AsmCore.leBytes64] using hCan
      have hread64 : s.mem.read64 rsp = retAddr := by
        have hb : ∀ i (hi : i < 8), s.mem.read8 (rsp + BitVec.ofNat 64 i) =
            (AsmCore.leBytes64 retAddr)[i]'(by simpa [AsmCore.leBytes64] using hi) :=
          fun i hi => hBytes i (by simpa [AsmCore.leBytes64] using hi)
        have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
        have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
        have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
        have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
        simp only [AsmCore.Mem.read64]
        change s.mem.read8 (rsp + BitVec.ofNat 64 7) ++ s.mem.read8 (rsp + BitVec.ofNat 64 6) ++
          s.mem.read8 (rsp + BitVec.ofNat 64 5) ++ s.mem.read8 (rsp + BitVec.ofNat 64 4) ++
          s.mem.read8 (rsp + BitVec.ofNat 64 3) ++ s.mem.read8 (rsp + BitVec.ofNat 64 2) ++
          s.mem.read8 (rsp + BitVec.ofNat 64 1) ++ s.mem.read8 (rsp + BitVec.ofNat 64 0) = retAddr
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
        simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ]
        ext i hi
        simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
        rw [← BitVec.getLsbD_eq_getElem]
        repeat (first | (congr 1; omega) | split)
      have hrop : X86.readOpSize s.mem .Q64 rsp = some retAddr := by
        simp [X86.readOpSize, hcan8, hread64]
      have hzero : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
      have hadd0 : rsp + 8#64 + 0#64 = rsp + 8#64 := BitVec.add_zero _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      all_goals dsimp only [X86.execInstPure, X86.execInstWithSvc,
        X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
      · simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64, hRun]
      · simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64]
      · subst hRb
        simp [hsRsp, hrop, hzero, hadd0, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64, X86Regs.ofState, X86Regs.writeReg64]
      · simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64]
      · simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64]
      · simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64]
      · simp [hsRsp, hrop, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64]
      · simp [hsRsp, hrop, EvalResult.pure]
      · simp [hsRsp, hrop, EvalResult.pure, RFlagsMask.none]
      · simp [X86.memReadEff,
          hsRsp, hcan8, AsmCore.ctTrace?, AsmCore.ctEffect?])
  refine X86.ReachesEff.conseq X86.Entails.rfl hraw fun pc' => ?_
  refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono ?_ X86.Entails.rfl)
  refine X86.sepExists_elim fun rbFinal => X86.pure_sepConj_elim_left fun hag => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hag]
  exact X86.Entails.rfl

end X86SepHelpers

/-- Concrete memory mapping `[codeBase, codeBase + code.length)` as `Perm.rx`, `[rsp, rsp + 8)` as
    `Perm.rw`, and an optional extra `Perm.rw` range `[bufAddr, bufAddr + bufLen)`. -/
private def mkRxRwMem (codeBase : BitVec 64) (code : List (BitVec 8))
    (rsp bufAddr : BitVec 64) (bufLen : Nat) : X86.Memory :=
  ⟨fun a =>
    if h : (a - codeBase).toNat < code.length then
      some (some (Perm.rx, {}), code[(a - codeBase).toNat]'h)
    else if (a - rsp).toNat < 8 ∨ (a - bufAddr).toNat < bufLen then
      some (some (Perm.rw, {}), 0#8)
    else none⟩

private theorem mkRxRwMem_codeLoaded (codeBase : BitVec 64) (code : List (BitVec 8))
    (rsp bufAddr : BitVec 64) (bufLen : Nat) (hbound : codeBase.toNat + code.length ≤ 2 ^ 64) :
    CodeBytesLoaded codeBase code (mkRxRwMem codeBase code rsp bufAddr bufLen) := by
  intro i hi
  have hsub : ((codeBase + BitVec.ofNat 64 i) - codeBase).toNat = i := by
    have h : (codeBase + BitVec.ofNat 64 i) - codeBase = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [h, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlt : ((codeBase + BitVec.ofNat 64 i) - codeBase).toNat < code.length := by omega
  have hc : (mkRxRwMem codeBase code rsp bufAddr bufLen).cells (codeBase + BitVec.ofNat 64 i) =
      some (some (Perm.rx, {}), code[i]'hi) := by
    simp only [mkRxRwMem, hlt, ↓reduceDIte]
    congr 2; simp [hsub]
  exact ⟨by simp [AsmCore.Mem.perm, hc], by simp [AsmCore.Mem.isLazyFree, hc],
    by simp [AsmCore.Mem.read8, hc]⟩

private theorem mkRxRwMem_userVa (codeBase : BitVec 64) (code : List (BitVec 8))
    (rsp bufAddr : BitVec 64) (bufLen : Nat)
    (hcodeVa : codeBase.toNat + code.length ≤ X86_USER_VA_LIMIT.toNat)
    (hrspVa : rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat)
    (hbufVa : bufAddr.toNat + bufLen ≤ X86_USER_VA_LIMIT.toNat) :
    UserVaMapped (mkRxRwMem codeBase code rsp bufAddr bufLen) := by
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  intro a hmap
  by_cases hc : (a - codeBase).toNat < code.length
  · have ha := a.isLt; have hb := codeBase.isLt; rw [BitVec.toNat_sub] at hc; omega
  · by_cases hr : (a - rsp).toNat < 8 ∨ (a - bufAddr).toNat < bufLen
    · rcases hr with hr | hbu
      · have ha := a.isLt; have hb := rsp.isLt; rw [BitVec.toNat_sub] at hr; omega
      · have ha := a.isLt; have hb := bufAddr.isLt; rw [BitVec.toNat_sub] at hbu; omega
    · simp only [AsmCore.Mem.perm, mkRxRwMem, hc, hr, ↓reduceDIte, ↓reduceIte] at hmap
      cases hmap

private theorem mkRxRwMem_rw_at (codeBase : BitVec 64) (code : List (BitVec 8))
    (rsp bufAddr a : BitVec 64) (bufLen : Nat)
    (hnotCode : ¬ (a - codeBase).toNat < code.length)
    (hrw : (a - rsp).toNat < 8 ∨ (a - bufAddr).toNat < bufLen) :
    (mkRxRwMem codeBase code rsp bufAddr bufLen).perm a = some Perm.rw ∧
    (mkRxRwMem codeBase code rsp bufAddr bufLen).isLazyFree a = false := by
  have hc : (mkRxRwMem codeBase code rsp bufAddr bufLen).cells a = some (some (Perm.rw, {}), 0#8) := by
    simp only [mkRxRwMem, hnotCode, hrw, ↓reduceDIte, ↓reduceIte]
  exact ⟨by simp [AsmCore.Mem.perm, hc], by simp [AsmCore.Mem.isLazyFree, hc]⟩

private theorem mkRxRwMem_unmapped_at (codeBase : BitVec 64) (code : List (BitVec 8))
    (rsp bufAddr a : BitVec 64) (bufLen : Nat)
    (hnotCode : ¬ (a - codeBase).toNat < code.length)
    (hnotRsp : ¬ (a - rsp).toNat < 8)
    (hnotBuf : ¬ (a - bufAddr).toNat < bufLen) :
    (mkRxRwMem codeBase code rsp bufAddr bufLen).perm a = none := by
  have hc : (mkRxRwMem codeBase code rsp bufAddr bufLen).cells a = none := by
    simp only [mkRxRwMem, hnotCode, hnotRsp, hnotBuf, or_self, ↓reduceDIte, ↓reduceIte]
  simp [AsmCore.Mem.perm, hc]

private theorem fetchMem_none_of_perm_none {m : X86.Memory} {rip : BitVec 64}
    (hp : m.perm rip = none) :
    Program.noSyscalls.fetchMem m rip = none := by
  simp only [CpuProgram.fetchMem, Program.noSyscalls, Program.pureWithSvc, CpuProgram.ofSvc,
    CpuProgram.externAt?, CpuProgram.hookAtOff?, List.findSome?_nil, Option.or_self,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, X86.fetchInst, X86.readExecBytes, hp,
    Option.x, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem specsHeap_matches_union {h1 h2 : SpecsX86.Heap} {m : X86.Memory}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches m) (hm2 : h2.Matches m) :
    (h1.union h2).Matches m := by
  refine ⟨fun a c hc => ?_, ?_, ?_, ?_⟩
  · simp only [SpecsX86.Heap.union] at hc
    cases h1a : h1.phys a with
    | some c1 =>
      rw [h1a] at hc; cases hc; exact hm1.1 a c h1a
    | none =>
      rw [h1a] at hc; exact hm2.1 a c hc
  · obtain ⟨b1, hb1⟩ := hm1.2.1
    obtain ⟨b2, hb2⟩ := hm2.2.1
    refine ⟨max b1 b2, fun γ hγ => ?_⟩
    have h1g := hb1 γ (Nat.le_trans (Nat.le_max_left _ _) hγ)
    have h2g := hb2 γ (Nat.le_trans (Nat.le_max_right _ _) hγ)
    exact ⟨by simp [SpecsX86.Heap.union, h1g.1, h2g.1],
      fun k => by simp [SpecsX86.Heap.union, h1g.2 k, h2g.2 k]⟩
  · intro γ
    obtain ⟨k1, hk1⟩ := hm1.2.2.1 γ
    obtain ⟨k2, hk2⟩ := hm2.2.2.1 γ
    refine ⟨max k1 k2, fun k hk => ?_⟩
    simp [SpecsX86.Heap.union, hk1 k (Nat.le_trans (Nat.le_max_left _ _) hk),
      hk2 k (Nat.le_trans (Nat.le_max_right _ _) hk)]
  · intro γ m0 k v ha hf
    simp only [SpecsX86.Heap.union] at ha hf
    cases h1a : h1.auth γ with
    | some m1 =>
      rw [h1a] at ha; cases ha
      cases h1f : h1.frag γ k with
      | some v1 => rw [h1f] at hf; cases hf; exact hm1.2.2.2 γ m0 k v h1a h1f
      | none => rw [h1f] at hf; exact hd.2.2.2 γ m0 k v (Or.inl ⟨h1a, hf⟩)
    | none =>
      rw [h1a] at ha
      cases h1f : h1.frag γ k with
      | some v1 => rw [h1f] at hf; cases hf; exact hd.2.2.2 γ m0 k v (Or.inr ⟨ha, h1f⟩)
      | none => rw [h1f] at hf; exact hm2.2.2.2 γ m0 k v ha hf

private theorem specsHeap_disjoint_empty_right (h : SpecsX86.Heap) :
    h.Disjoint SpecsX86.Heap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
   fun _ _ _ _ hh => by rcases hh with ⟨_, h0⟩ | ⟨h0, _⟩ <;> cases h0⟩

private theorem specsHeap_union_empty_right (h : SpecsX86.Heap) :
    h.union SpecsX86.Heap.empty = h := by
  cases h with
  | mk p a f =>
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
    congr 1
    · funext x; cases p x <;> rfl
    · funext γ; cases a γ <;> rfl
    · funext γ k; cases f γ k <;> rfl

private theorem specsHeap_union_empty_left (h : SpecsX86.Heap) :
    SpecsX86.Heap.empty.union h = h := by
  cases h; rfl

private theorem rwMap_heap_matches {m : X86.Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrw : ∀ a, (a - addr).toNat < bs.length →
      m.perm a = some Perm.rw ∧ m.isLazyFree a = false)
    (hread : ∀ a (hlt : (a - addr).toNat < bs.length), m.read8 a = bs[(a - addr).toNat]'hlt) :
    (ofGroundHeap
      { phys := fun a =>
          if hlt : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'hlt)) else none }).Matches m := by
  refine ⟨fun a c hc => ?_,
    ⟨⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ => ⟨0, fun _ _ => rfl⟩,
     fun _ _ _ _ h _ => nomatch h⟩⟩
  simp only [ofGroundHeap] at hc
  split at hc
  · rename_i hlt
    simp only [Option.map_some, ofGroundCell, Option.some.injEq] at hc
    subst hc
    obtain ⟨hp, hlf⟩ := hrw a hlt
    have hmr : m.metaReadable a = true := by
      simp only [AsmCore.Mem.metaReadable]
      cases hcell : m.cells a with
      | none => simp [AsmCore.Mem.perm, hcell] at hp
      | some p =>
        cases p with
        | mk om b =>
          cases om with
          | none => simp [AsmCore.Mem.perm, hcell] at hp
          | some pv =>
            cases pv with
            | mk pm v =>
              simp only [AsmCore.Mem.isLazyFree, hcell] at hlf
              change !v.lazyFree = true
              simp [hlf]
    exact ⟨hread a hlt, hp, hmr⟩
  · simp at hc

private theorem pointsTo64_holds_of_rw_map (addr v : BitVec 64) :
    (addr ↦₆₄ v).holds
      (ofGroundHeap
        { phys := fun a =>
            if hlt : (a - addr).toNat < (AsmCore.leBytes64 v).length then
              some (.rw ((AsmCore.leBytes64 v)[(a - addr).toNat]'hlt))
            else none }) := by
  have h0 := pointsToBytes_holds_of_rw_map addr (AsmCore.leBytes64 v) (by simp [AsmCore.leBytes64])
  have heq : (addr ↦₆₄ v) = (addr ↦ₛ AsmCore.leBytes64 v) := by
    have ha0 : addr + 0#64 = addr := BitVec.add_zero addr
    have ha2 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : addr + 3#64 + 1#64 = addr + 4#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : addr + 4#64 + 1#64 = addr + 5#64 := by rw [BitVec.add_assoc]; rfl
    have ha6 : addr + 5#64 + 1#64 = addr + 6#64 := by rw [BitVec.add_assoc]; rfl
    have ha7 : addr + 6#64 + 1#64 = addr + 7#64 := by rw [BitVec.add_assoc]; rfl
    have hemp : ∀ P : SpecsX86.SepProp, (P ∗ SpecsX86.emp) = P := by
      intro P; apply SpecsX86.SepProp.ext; funext hx; apply propext
      constructor
      · rintro ⟨h1, h2, _, rfl, hp, rfl⟩; rwa [specsHeap_union_empty_right]
      · intro hp; exact ⟨hx, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right hx,
          (specsHeap_union_empty_right hx).symm, hp, rfl⟩
    simp only [SpecsX86.pointsTo64, SpecsX86.pointsToBytes, AsmCore.leBytes64,
      ha0, ha2, ha3, ha4, ha5, ha6, ha7, hemp]
  rwa [heq]

private theorem pointsToBytes_holds_iff_rw_map {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64) {h : SpecsX86.Heap} (hh : (addr ↦ₛ bs).holds h) :
    h = ofGroundHeap
      { phys := fun a =>
          if hlt : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'hlt)) else none } := by
  induction bs generalizing addr h with
  | nil =>
    subst hh
    simp only [ofGroundHeap, SpecsX86.Heap.empty, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
      Option.map_none]
  | cons b rest ih =>
    rcases hh with ⟨h1, h2, _, rfl, h1s, h2s⟩
    subst h1s
    have hlen' : rest.length ≤ 2 ^ 64 := by simp at hlen; omega
    have h2eq := ih hlen' h2s
    subst h2eq
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.singleton, ofGroundHeap]
    congr 1
    funext a
    by_cases ha : a = addr
    · subst ha
      have hlt0 : (a - a).toNat < (b :: rest).length := by simp
      have hz : (a - a).toNat = 0 := by simp
      simp only [beq_self_eq_true, ↓reduceIte, hlt0, ↓reduceDIte, Option.map_some, ofGroundCell]
      simp only [hz, List.getElem_cons_zero]
    · have hbeq : (a == addr) = false := beq_false_of_ne ha
      have hnz : (a - addr).toNat ≠ 0 := fun hz => by
        have h0 : a - addr = 0#64 := BitVec.eq_of_toNat_eq hz
        apply ha; calc a = (a - addr) + addr := (BitVec.sub_add_cancel a addr).symm
          _ = 0#64 + addr := by rw [h0]
          _ = addr := BitVec.zero_add addr
      have hstep : (a - (addr + 1#64)).toNat = (a - addr).toNat - 1 := by
        have hsub : a - (addr + 1#64) = (a - addr) - 1#64 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
        rw [hsub, BitVec.toNat_sub]
        have hpos : 0 < (a - addr).toNat := Nat.pos_of_ne_zero hnz
        have hlt2 := (a - addr).isLt
        have : (1#64 : BitVec 64).toNat = 1 := rfl
        omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      by_cases hlt : (a - (addr + 1#64)).toNat < rest.length
      · have hlt' : (a - addr).toNat < rest.length + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte, Option.map_some, ofGroundCell]
        have hget : (b :: rest)[(a - addr).toNat]'hlt' =
            rest[(a - (addr + 1#64)).toNat]'hlt := by
          have hidx : (a - addr).toNat = (a - (addr + 1#64)).toNat + 1 := by omega
          simp only [hidx, List.getElem_cons_succ]
        rw [hget]
      · have hlt' : ¬ (a - addr).toNat < rest.length + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte, Option.map_none]

/-! ## 3. Inhabited End-to-End `ComputesCT .classicCt .noSyscalls` on `x86_ct_upper_loop` -/

section CtUpperReaches
open scoped _root_.X86.SepNotation

/-- Exact public-only `.classicCt` machine effect trace of `x86_ct_upper_loop` from the loop header
    (`base + 0x02`) through `ret` (`base + 0x26`), depending solely on public
    `(base, curAddr, rsp, remLen)`. -/
def x86CtUpperLoopEffTrace (base curAddr rsp : BitVec 64) : Nat → List X86.Effect
  | 0 =>
      [ .pc (base + 0x02#64),
        .pc (base + 0x05#64), .branch true,
        .pc (base + 0x26#64), .memRead rsp 8 ]
  | n + 1 =>
      [ .pc (base + 0x02#64),
        .pc (base + 0x05#64), .branch false,
        .pc (base + 0x07#64), .memRead curAddr 1,
        .pc (base + 0x09#64),
        .pc (base + 0x0C#64),
        .pc (base + 0x0E#64),
        .pc (base + 0x11#64),
        .pc (base + 0x14#64),
        .pc (base + 0x18#64),
        .pc (base + 0x1C#64), .memWrite curAddr 1,
        .pc (base + 0x1E#64),
        .pc (base + 0x21#64),
        .pc (base + 0x24#64) ] ++
      x86CtUpperLoopEffTrace base (curAddr + 1#64) rsp n

/-- Exact public-only `.classicCt` machine effect trace of `x86_ct_upper_loop` from entry (`base`)
    through `ret`, with zero secret dependence. -/
def x86CtUpperEffTrace (base bufAddr rsp : BitVec 64) (len : Nat) : List X86.Effect :=
  .pc base :: x86CtUpperLoopEffTrace base bufAddr rsp len

private def ctUpperRegsInv (rb0 : X86Regs) (curAddr len64 idx64 : BitVec 64) (rb : X86Regs) : Prop :=
  rb.readReg64 .rdi = curAddr ∧
  rb.readReg64 .rsi = len64 ∧
  rb.readReg64 .rcx = idx64 ∧
  rb.readReg64 .rsp = rb0.readReg64 .rsp ∧
  rb.readReg64 .rbx = rb0.readReg64 .rbx ∧
  rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
  rb.readReg64 .r12 = rb0.readReg64 .r12 ∧
  rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
  rb.readReg64 .r14 = rb0.readReg64 .r14 ∧
  rb.readReg64 .r15 = rb0.readReg64 .r15 ∧
  rb.rflags.df = rb0.rflags.df ∧
  rb.mxcsr = rb0.mxcsr

private theorem ctUpperRegsInv_of_agree {rb0 : X86Regs} {curAddr len64 idx64 : BitVec 64}
    {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (hinv : ctUpperRegsInv rb0 curAddr len64 idx64 rb1)
    (hag : X86Regs.agreeExcept 0#16 uf rb1 rb2) :
    ctUpperRegsInv rb0 curAddr len64 idx64 rb2 := by
  refine ⟨(agreeExcept_readReg64 hag .rdi).trans hinv.1,
    (agreeExcept_readReg64 hag .rsi).trans hinv.2.1,
    (agreeExcept_readReg64 hag .rcx).trans hinv.2.2.1,
    (agreeExcept_readReg64 hag .rsp).trans hinv.2.2.2.1,
    (agreeExcept_readReg64 hag .rbx).trans hinv.2.2.2.2.1,
    (agreeExcept_readReg64 hag .rbp).trans hinv.2.2.2.2.2.1,
    (agreeExcept_readReg64 hag .r12).trans hinv.2.2.2.2.2.2.1,
    (agreeExcept_readReg64 hag .r13).trans hinv.2.2.2.2.2.2.2.1,
    (agreeExcept_readReg64 hag .r14).trans hinv.2.2.2.2.2.2.2.2.1,
    (agreeExcept_readReg64 hag .r15).trans hinv.2.2.2.2.2.2.2.2.2.1,
    (agreeExcept_df hag).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
    (agreeExcept_mxcsr hag).trans hinv.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem regFile_get_set_eq (rf : RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by cases r <;> rfl

private theorem regFile_get_set_ne (rf : RegFile) {r1 r2 : Reg64} (v : BitVec 64) (hne : r1 ≠ r2) :
    (rf.set r1 v).get r2 = rf.get r2 := by cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem dec_slice (off len : Nat) (inst : X86.Instr)
    (hmem : (off, inst, len) ∈ x86CtUpperLoopSpec) :
    X86.decode ((x86CtUpperLoopBytes.drop off).take len) = some (inst, len) :=
  (decode_x86CtUpperLoop_all (off, inst, len) hmem).2

private theorem len_slice {off len : Nat} (hle : off + len ≤ x86CtUpperLoopBytes.length) :
    ((x86CtUpperLoopBytes.drop off).take len).length = len := by
  simp only [List.length_take, List.length_drop]; omega

/-- Single-step helper over a persistent `codeAt base x86CtUpperLoopBytes` slice for pure
    instructions (with arbitrary undefined flags `uf` and `ug = 0#16`). -/
private theorem ctUpper_step_pure {base : BitVec 64} {off len : Nat} {inst : X86.Instr}
    {nextPc : BitVec 64} {rb rb' : X86Regs} {uf : RFlagsMask} {ct ctDelta : List X86.Effect}
    {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hmem : (off, inst, len) ∈ x86CtUpperLoopSpec)
    (hpos : 1 ≤ len) (hle15 : len ≤ 15) (hbound : off + len ≤ 39)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = base + BitVec.ofNat 64 off → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst len s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' →
        AsmCore.ctTrace? (.pc (base + BitVec.ofNat 64 off) :: X86.instEffects s s' inst len) =
          some ctDelta)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept 0#16 uf rb' rbFinal →
      X86.ReachesEff Program.noSyscalls (fun _ _ => False) nextPc
        (X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn rbFinal ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta) ∗ F)
        post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) (base + BitVec.ofNat 64 off)
      (X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn rb ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗ F)
      post := by
  have hlen : ((x86CtUpperLoopBytes.drop off).take len).length = len :=
    len_slice (by simpa [x86CtUpperLoopBytes_length] using hbound)
  have hdec : X86.decode ((x86CtUpperLoopBytes.drop off).take len) =
      some (inst, ((x86CtUpperLoopBytes.drop off).take len).length) := by
    rw [hlen]; exact dec_slice off len inst hmem
  have hstep := X86.ReachesEff.step_pure_ct
    (prog := Program.noSyscalls) (onExit := fun _ _ => False)
    (pc := base + BitVec.ofNat 64 off) (nextPc := nextPc)
    (bs := (x86CtUpperLoopBytes.drop off).take len) (inst := inst)
    (rb := rb) (rb' := rb') (ug := 0#16) (uf := uf) (ct := ct) (ctDelta := ctDelta)
    rfl (by omega) (by omega) hdec (by rw [hlen]; exact heval) hdet hnoHi32
  have hframed := X86.ReachesEff.frame (X86.codeAt base x86CtUpperLoopBytes ∗ F) hstep
  refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre ?_ hframed) fun pc' => ?_
  · refine X86.Entails.trans
      (X86.sepConj_mono (codeAt_extract_slice off len (by decide) (by simpa [x86CtUpperLoopBytes_length] using hbound))
        X86.Entails.rfl) ?_
    sep_perm
  · refine X86.ReachesEff.mono_pre (by sep_perm :
      ((⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
        (X86.codeAt base x86CtUpperLoopBytes ∗ F)) ⊢
      (⌜pc' = nextPc⌝ ∗
        (((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
          (X86.codeAt base x86CtUpperLoopBytes ∗ F)))) ?_
    refine X86.ReachesEff.pure_left fun hpc => ?_
    subst hpc
    refine X86.ReachesEff.mono_pre (by sep_perm :
      ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta)) ∗
        (X86.codeAt base x86CtUpperLoopBytes ∗ F) ⊢
      ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        (X86.codeAt base x86CtUpperLoopBytes ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct ++ ctDelta) ∗ F))) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.ReachesEff.exists_left fun rbFinal => ?_
    refine X86.ReachesEff.mono_pre (by sep_perm) ?_
    refine X86.ReachesEff.pure_left fun hag => ?_
    exact X86.ReachesEff.mono_pre (by sep_perm) (hcont rbFinal hag)

private theorem and_opSizeMask_Q64 (x : BitVec 64) : x &&& X86.opSizeMask .Q64 = x := by
  dsimp [X86.opSizeMask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 64 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.isLt

private theorem bv64_add_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

private theorem bv64_add_add (x a b : BitVec 64) : x + a + b = x + (a + b) := BitVec.add_assoc x a b

private theorem bv64_add_add_add (x a b c : BitVec 64) : x + a + b + c = x + (a + b + c) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]

private theorem bv_readReg8_writeReg8_al (x : BitVec 64) (b : BitVec 8) :
    ((x &&& 0xFFFFFFFFFFFFFF00#64) ||| b.zeroExtend 64).extractLsb' 0 8 = b := by
  ext i hi
  have hmask : (0xFFFFFFFFFFFFFF00#64 : BitVec 64).getLsbD i = false := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [hi, show i < 64 by omega, ← BitVec.getLsbD_eq_getElem, hmask]

private theorem bv_ze8_tr32_ze64 (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := b.isLt
  omega

private theorem bv_ze32_tr32_ze64 (x : BitVec 32) :
    ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

private theorem bv_ze32_and_mask32 (x : BitVec 32) :
    (x.zeroExtend 64 &&& 0xFFFFFFFF#64) = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth]
  change (x.toNat % 2 ^ 64) &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := x.isLt
  omega

private theorem bv_sub32_toNat (x : BitVec 32) :
    (x.zeroExtend 64 &&& 0xFFFFFFFF#64).toNat = x.toNat := by
  rw [bv_ze32_and_mask32, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem bv_ze8_tr8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := b.isLt
  omega

private theorem bv_computeSub_D32_0x61 (b : BitVec 8) (df : Bool) :
    ((X86.computeSub .D32 (b.zeroExtend 64) 0x61#64 false df).1.truncate 32).zeroExtend 64 =
      (b.zeroExtend 32 - 0x61#32).zeroExtend 64 := by
  simp only [X86.computeSub, X86.opSizeMask, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  have hbM : (b.zeroExtend 64 &&& 0xFFFFFFFF#64) = b.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth]
    change (b.toNat % 2 ^ 64) &&& (2 ^ 32 - 1) = b.toNat % 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have := b.isLt; omega
  have h61M : (0x61#64 &&& 0xFFFFFFFF#64) = 0x61#64 := rfl
  rw [hbM, h61M]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change (((2 ^ 64 - 97 + b.toNat % 2 ^ 64) % 2 ^ 64) &&& (2 ^ 32 - 1)) % 2 ^ 32 % 2 ^ 64 =
    (2 ^ 32 - 97 + b.toNat % 2 ^ 32) % 2 ^ 32 % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := b.isLt
  omega

private theorem bv_lea_sub_0x20 (b : BitVec 8) :
    ((b.zeroExtend 64 + 0xffffffffffffffe0#64).truncate 32).zeroExtend 64 =
      (b.zeroExtend 32 - 0x20#32).zeroExtend 64 := by
  have htr : (b.zeroExtend 64 + 0xffffffffffffffe0#64).truncate 32 = b.zeroExtend 32 - 0x20#32 := by
    have h1 : b.zeroExtend 64 + 0xffffffffffffffe0#64 = b.zeroExtend 64 - 0x20#64 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    have hb := b.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hm8 : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
    have hm32 : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm8, hm32]
    change (2 ^ 64 - 32 + b.toNat) % 2 ^ 64 % 2 ^ 32 = (2 ^ 32 - 32 + b.toNat) % 2 ^ 32
    by_cases hlt : b.toNat < 32
    · have h64 : (2 ^ 64 - 32 + b.toNat) % 2 ^ 64 = 2 ^ 64 - 32 + b.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [h64]
      have hdiv : 2 ^ 64 - 32 + b.toNat = (2 ^ 32 - 32 + b.toNat) + (2 ^ 32 - 1) * 2 ^ 32 := by omega
      rw [hdiv, Nat.add_mul_mod_self_right]
    · have h64 : 2 ^ 64 - 32 + b.toNat = (b.toNat - 32) + 2 ^ 64 := by omega
      have h32 : 2 ^ 32 - 32 + b.toNat = (b.toNat - 32) + 2 ^ 32 := by omega
      rw [h64, h32, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [htr]

private theorem bv_ze32_extract_lo8 (x : BitVec 32) :
    (x.zeroExtend 64).extractLsb' 0 8 = x.truncate 8 := by
  ext i hi
  simp [BitVec.getElem_extractLsb', BitVec.getElem_setWidth, show i < 32 by omega, show i < 64 by omega]

private theorem bv_select_upper32 (b : BitVec 8) :
    (if (b.zeroExtend 32 - 0x61#32).ult 0x1A#32 = true then (b.zeroExtend 32 - 0x20#32).zeroExtend 64
      else b.zeroExtend 64) = (x86BranchlessUpper32 b).zeroExtend 64 := by
  dsimp only [x86BranchlessUpper32]
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := b.isLt
    omega

private theorem bv_computeAdd_inc64 (x : BitVec 64) (df : Bool) :
    (X86.computeAdd .Q64 x 1#64 false df).1 = x + 1#64 := by
  simp only [X86.computeAdd, and_opSizeMask_Q64, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

/-- Loop-body traced reachability proof for `x86_ct_upper_loop` starting at `base + 0x02#64`,
    by structural induction on the remaining buffer bytes `rem`. -/
private theorem x86CtUpperLoop_loop_reachesEff (base rsp retAddr : BitVec 64)
    (rb0 : X86Regs) (len64 : BitVec 64) (hrsp0 : rb0.readReg64 .rsp = rsp) :
    ∀ (rem : List (BitVec 8)) (curAddr idx64 : BitVec 64) (rb : X86Regs) (ct : List X86.Effect),
      idx64.toNat + rem.length = len64.toNat →
      ctUpperRegsInv rb0 curAddr len64 idx64 rb →
      X86.ReachesEff Program.noSyscalls (fun _ _ => False) (base + 0x02#64)
        (X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn rb ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn ct ∗
          (X86.retSlot rsp retAddr ∗ X86.ptsTo curAddr .full rem))
        (fun pc' =>
          ∃ₛ rb' : X86Regs,
            ⌜pc' = retAddr ∧
              rb'.readReg64 .rsp = rsp + 8#64 ∧
              rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
              rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
              rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
              rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
              rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
              rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
              rb'.rflags.df = rb0.rflags.df ∧
              rb'.mxcsr = rb0.mxcsr⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
            X86.ptsTo curAddr .full (asciiUpperBytes rem) ∗
            X86.ctTraceOwn (ct ++ x86CtUpperLoopEffTrace base curAddr rsp rem.length)) := by
  intro rem
  induction rem with
  | nil =>
    intro curAddr idx64 rb ct hIdx hInv
    have hGe : idx64.ult len64 = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; simp at hIdx; omega
    -- Step 1: 0x02 `cmp rcx, rsi` (3B)
    let cmpFlags := (X86.computeSub .Q64 idx64 len64 false rb.rflags.df).2
    have hCmpCf : cmpFlags.cf = false := by
      have hnotlt : ¬ idx64.toNat < len64.toNat := by simp [BitVec.ult] at hGe; omega
      simp [cmpFlags, X86.computeSub, and_opSizeMask_Q64, hnotlt]
    refine ctUpper_step_pure (base := base) (off := 0x02) (len := 3)
      (inst := .alu .cmp .Q64 (.reg .rcx) (.reg .rsi))
      (nextPc := base + 0x05#64) (rb := rb) (rb' := rb.setRFlags cmpFlags)
      (uf := RFlagsMask.none) (ct := ct) (ctDelta := [.pc (base + 0x02#64)])
      (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
      (fun s hRun hRip hRb => by
        subst hRb
        have hrcx : s.regs.get .rcx = idx64 := hInv.2.2.1
        have hrsi : s.regs.get .rsi = len64 := hInv.2.1
        have hpc5 : base + 0x02#64 + 3#64 = base + 0x05#64 := bv64_add_add base 0x02#64 3#64
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
        all_goals
          dsimp only [X86.execInstPure, X86.execInstWithSvc,
            X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
          simp [X86.evalAlu, X86.readRmOperand,
            X86.readOperand, X86.CpuState.readRegSize, CpuState.readReg64, hrcx, hrsi, hRun, hRip,
            hpc5, CpuState.setRip, CpuState.setRFlags, X86Regs.ofState, X86Regs.setRFlags,
            cmpFlags, RFlagsMask.none,
            X86.opReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
      fun rb1 hag1 => ?_
    have hInv1 : ctUpperRegsInv rb0 curAddr len64 idx64 rb1 :=
      ctUpperRegsInv_of_agree (rb1 := rb.setRFlags cmpFlags)
        ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
         hInv.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2.1,
         hInv.2.2.2.2.2.2.2.2.2.1,
         by simpa [X86Regs.setRFlags, cmpFlags, X86.computeSub] using hInv.2.2.2.2.2.2.2.2.2.2.1,
         hInv.2.2.2.2.2.2.2.2.2.2.2⟩ hag1
    have hCf1 : rb1.rflags.cf = false := (agreeExcept_cf hag1 rfl).trans hCmpCf
    -- Step 2: 0x05 `jae +0x1F` (2B, taken -> base + 0x26)
    refine ctUpper_step_pure (base := base) (off := 0x05) (len := 2)
      (inst := .jccRel .ae 0x1F#64)
      (nextPc := base + 0x26#64) (rb := rb1) (rb' := rb1)
      (uf := RFlagsMask.none) (ct := ct ++ [.pc (base + 0x02#64)])
      (ctDelta := [.pc (base + 0x05#64), .branch true])
      (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
      (fun s hRun hRip hRb => by
        subst hRb
        have hpc26 : base + 0x05#64 + 2#64 + 0x1F#64 = base + 0x26#64 := bv64_add_add_add base 0x05#64 2#64 0x1F#64
        have hcfS : s.rflags.cf = false := hCf1
        have hev : X86.evalCond .ae s.rflags = true := by simp [X86.evalCond, hcfS]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
        all_goals
          dsimp only [X86.execInstPure, X86.execInstWithSvc,
            X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
          simp [hev, hRun, hRip, hpc26,
            EvalResult.pure, CpuState.setRip, X86Regs.ofState, RFlagsMask.none,
            AsmCore.ctTrace?, AsmCore.ctEffect?])
      fun rb2 hag2 => ?_
    have hInv2 : ctUpperRegsInv rb0 curAddr len64 idx64 rb2 := ctUpperRegsInv_of_agree hInv1 hag2
    -- Step 3: 0x26 `ret` (1B)
    have hret := step_ret_ct (onExit := fun _ _ => False)
      (pc := base + 0x26#64) (rsp := rsp) (retAddr := retAddr) (rb := rb2)
      (ct := (ct ++ [.pc (base + 0x02#64)]) ++ [.pc (base + 0x05#64), .branch true])
      (hInv2.2.2.2.1.trans hrsp0)
    have hretF := X86.ReachesEff.frame (X86.ptsTo curAddr .full []) hret
    refine X86.ReachesEff.conseq ?_ hretF fun pc' => ?_
    · refine X86.Entails.trans
        (X86.sepConj_mono (codeAt_slice 0x26 1 (by decide) (by decide)) X86.Entails.rfl) ?_
      change _ ⊢ ((X86.codeAt (base + 0x26#64) [0xC3#8] ∗ X86.regsOwn rb2 ∗
        X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
        X86.ctTraceOwn ((ct ++ [.pc (base + 0x02#64)]) ++ [.pc (base + 0x05#64), .branch true])) ∗
        X86.ptsTo curAddr .full [])
      sep_perm
    · refine X86.Entails.trans (by sep_perm :
        (⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗
          X86.retSlot rsp retAddr ∗ X86.ctUnboundedCtx ∗
          X86.ctTraceOwn (((ct ++ [.pc (base + 0x02#64)]) ++ [.pc (base + 0x05#64), .branch true]) ++
            [.pc (base + 0x26#64), .memRead rsp 8])) ∗ X86.ptsTo curAddr .full [] ⊢
        (⌜pc' = retAddr⌝ ∗
          (X86.regsOwn (rb2.writeReg64 .rsp (rsp + 8#64)) ∗ X86.retSlot rsp retAddr ∗
            X86.ptsTo curAddr .full [] ∗
            X86.ctTraceOwn (((ct ++ [.pc (base + 0x02#64)]) ++ [.pc (base + 0x05#64), .branch true]) ++
              [.pc (base + 0x26#64), .memRead rsp 8])) ∗ X86.ctUnboundedCtx)) ?_
      refine X86.pure_sepConj_elim_left fun hpc' => ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb2.writeReg64 .rsp (rsp + 8#64)))
      refine X86.pure_sepConj_intro_left ?_ ?_
      · exact ⟨hpc',
          regFile_get_set_eq _ .rsp _,
          (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.1,
          (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.1,
          (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.2.1,
          (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.2.2.1,
          (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.2.2.2.1,
          (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.2.2.2.2.1,
          hInv2.2.2.2.2.2.2.2.2.2.2.1,
          hInv2.2.2.2.2.2.2.2.2.2.2.2⟩
      · simp only [asciiUpperBytes, List.map_nil, List.length_nil, x86CtUpperLoopEffTrace,
          List.append_assoc, List.cons_append, List.nil_append]
        exact X86.Entails.rfl
  | cons b rest ih =>
    intro curAddr idx64 rb ct hIdx hInv
    have hLtLen : idx64.toNat < len64.toNat := by simp at hIdx; omega
    have hLenBound : 1 + rest.length ≤ 2 ^ 64 := by
      have := len64.isLt; simp at hIdx; omega
    have hSplitPts : X86.ptsTo curAddr .full (b :: rest) =
        (X86.ptsTo curAddr .full [b] ∗ X86.ptsTo (curAddr + 1#64) .full rest) :=
      X86.ptsTo_append (addr := curAddr) (q := .full) (bs1 := [b]) (bs2 := rest) hLenBound
    have hSplitOut : X86.ptsTo curAddr .full (asciiUpperBytes (b :: rest)) =
        (X86.ptsTo curAddr .full [asciiUpperByte b] ∗
          X86.ptsTo (curAddr + 1#64) .full (asciiUpperBytes rest)) := by
      simpa [asciiUpperBytes] using
        X86.ptsTo_append (addr := curAddr) (q := .full)
          (bs1 := [asciiUpperByte b]) (bs2 := asciiUpperBytes rest)
          (by simpa [asciiUpperBytes_length] using hLenBound)
    rw [hSplitPts]
    -- Step 1: 0x02 `cmp rcx, rsi` (3B)
    let cmpFlags := (X86.computeSub .Q64 idx64 len64 false rb.rflags.df).2
    have hCmpCf : cmpFlags.cf = true := by
      simp [cmpFlags, X86.computeSub, and_opSizeMask_Q64, hLtLen]
    refine ctUpper_step_pure (base := base) (off := 0x02) (len := 3)
      (inst := .alu .cmp .Q64 (.reg .rcx) (.reg .rsi))
      (nextPc := base + 0x05#64) (rb := rb) (rb' := rb.setRFlags cmpFlags)
      (uf := RFlagsMask.none) (ct := ct) (ctDelta := [.pc (base + 0x02#64)])
      (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
      (fun s hRun hRip hRb => by
        subst hRb
        have hrcx : s.regs.get .rcx = idx64 := hInv.2.2.1
        have hrsi : s.regs.get .rsi = len64 := hInv.2.1
        have hpc5 : base + 0x02#64 + 3#64 = base + 0x05#64 := bv64_add_add base 0x02#64 3#64
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
        all_goals
          dsimp only [X86.execInstPure, X86.execInstWithSvc,
            X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
          simp [X86.evalAlu, X86.readRmOperand,
            X86.readOperand, X86.CpuState.readRegSize, CpuState.readReg64, hrcx, hrsi, hRun, hRip,
            hpc5, CpuState.setRip, CpuState.setRFlags, X86Regs.ofState, X86Regs.setRFlags,
            cmpFlags, RFlagsMask.none,
            X86.opReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
      fun rb1 hag1 => ?_
    have hInv1 : ctUpperRegsInv rb0 curAddr len64 idx64 rb1 :=
      ctUpperRegsInv_of_agree (rb1 := rb.setRFlags cmpFlags)
        ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
         hInv.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2.1,
         hInv.2.2.2.2.2.2.2.2.2.1,
         by simpa [X86Regs.setRFlags, cmpFlags, X86.computeSub] using hInv.2.2.2.2.2.2.2.2.2.2.1,
         hInv.2.2.2.2.2.2.2.2.2.2.2⟩ hag1
    have hCf1 : rb1.rflags.cf = true := (agreeExcept_cf hag1 rfl).trans hCmpCf
    -- Step 2: 0x05 `jae +0x1F` (2B, not taken -> base + 0x07)
    refine ctUpper_step_pure (base := base) (off := 0x05) (len := 2)
      (inst := .jccRel .ae 0x1F#64)
      (nextPc := base + 0x07#64) (rb := rb1) (rb' := rb1)
      (uf := RFlagsMask.none) (ct := ct ++ [.pc (base + 0x02#64)])
      (ctDelta := [.pc (base + 0x05#64), .branch false])
      (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
      (fun s hRun hRip hRb => by
        subst hRb
        have hpc7 : base + 0x05#64 + 2#64 = base + 0x07#64 := bv64_add_add base 0x05#64 2#64
        have hcfS : s.rflags.cf = true := hCf1
        have hev : X86.evalCond .ae s.rflags = false := by simp [X86.evalCond, hcfS]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
        all_goals
          dsimp only [X86.execInstPure, X86.execInstWithSvc,
            X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
          simp [hev, hRun, hRip, hpc7,
            EvalResult.pure, CpuState.setRip, X86Regs.ofState, RFlagsMask.none,
            AsmCore.ctTrace?, AsmCore.ctEffect?])
      fun rb2 hag2 => ?_
    have hInv2 : ctUpperRegsInv rb0 curAddr len64 idx64 rb2 := ctUpperRegsInv_of_agree hInv1 hag2
    -- Step 3: 0x07 `mov al, [rdi]` (2B, memory read of 1 byte `b` at `curAddr`)
    let ct2 := (ct ++ [.pc (base + 0x02#64)]) ++ [.pc (base + 0x05#64), .branch false]
    have hdec07 : X86.decode ((x86CtUpperLoopBytes.drop 0x07).take 2) =
        some (.mov .B8 (.reg8 .al) (.mem { base := some .rdi }), 2) :=
      dec_slice 0x07 2 _ (by simp [x86CtUpperLoopSpec])
    have hstep07 := X86.ReachesEff.step_mem_read_ct
      (prog := Program.noSyscalls) (onExit := fun _ _ => False)
      (pc := base + 0x07#64) (nextPc := base + 0x09#64) (addr := curAddr)
      (bs := (x86CtUpperLoopBytes.drop 0x07).take 2)
      (inst := .mov .B8 (.reg8 .al) (.mem { base := some .rdi }))
      (rb := rb2) (rb' := rb2.writeReg8 .al b) (q := .full) (memBs := [b])
      (ug := 0#16) (uf := RFlagsMask.none) (ct := ct2)
      (ctDelta := [.pc (base + 0x07#64), .memRead curAddr 1])
      rfl (by decide) (by decide) hdec07 (fun s hRun hRip hRb hCan hBytes => by
        subst hRb
        have hlen2 : ((x86CtUpperLoopBytes.drop 0x07).take 2).length = 2 := rfl
        have hrdi : s.readReg64 .rdi = curAddr := hInv2.1
        have hcan1 : s.mem.canRead curAddr 1 = true := hCan
        have hb0 : s.mem.read8 curAddr = b := by
          have := hBytes 0 (Nat.zero_lt_succ 0)
          simpa [bv64_add_zero] using this
        have hea : X86.evalAddr s { base := some .rdi } 2 = curAddr := by
          simp [X86.evalAddr, X86.evalEffectiveOffset, hrdi]
        have hpc9 : base + 0x07#64 + 2#64 = base + 0x09#64 := bv64_add_add base 0x07#64 2#64
        rw [hlen2]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
        all_goals dsimp only [X86.execInstPure, X86.execInstWithSvc,
          X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure,
            CpuState.setRip, hRun]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure,
            CpuState.setRip, hRip, hpc9]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure,
            CpuState.setRip, X86Regs.ofState, X86Regs.writeReg8, Reg8.toReg64, Reg8.isHigh]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure, CpuState.setRip]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure, CpuState.setRip]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure, CpuState.setRip]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure, CpuState.setRip]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure]
        · simp [X86.readOperand, X86.readOpSize,
            hea, hcan1, hb0, X86.writeRmOperand, X86.CpuState.writeReg8, EvalResult.pure, RFlagsMask.none]
        · simp [X86.rmWriteEff,
            X86.OpSize.bytes, hea, hcan1, AsmCore.ctTrace?, AsmCore.ctEffect?])
    have hstep07F := X86.ReachesEff.frame
      (X86.codeAt base x86CtUpperLoopBytes ∗ X86.retSlot rsp retAddr ∗
        X86.ptsTo (curAddr + 1#64) .full rest) hstep07
    refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre ?_ hstep07F) fun pc09 => ?_
    · refine X86.Entails.trans
        (X86.sepConj_mono (codeAt_extract_slice 0x07 2 (by decide) (by decide)) X86.Entails.rfl) ?_
      sep_perm
    · refine X86.ReachesEff.mono_pre (by sep_perm) ?_
      refine X86.ReachesEff.pure_left fun hpc09 => ?_
      subst hpc09
      refine X86.ReachesEff.mono_pre (by sep_perm :
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none (rb2.writeReg8 .al b) rbFinal⌝ ∗
          X86.regsOwn rbFinal) ∗ X86.ptsTo curAddr .full [b] ∗ X86.ctUnboundedCtx ∗
          X86.ctTraceOwn (ct2 ++ [.pc (base + 0x07#64), .memRead curAddr 1]) ∗
          (X86.codeAt base x86CtUpperLoopBytes ∗ X86.retSlot rsp retAddr ∗
            X86.ptsTo (curAddr + 1#64) .full rest) ⊢
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none (rb2.writeReg8 .al b) rbFinal⌝ ∗
          X86.regsOwn rbFinal) ∗
          (X86.codeAt base x86CtUpperLoopBytes ∗
            X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct2 ++ [.pc (base + 0x07#64), .memRead curAddr 1]) ∗
            (X86.ptsTo curAddr .full [b] ∗ X86.retSlot rsp retAddr ∗
              X86.ptsTo (curAddr + 1#64) .full rest))) ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.ReachesEff.exists_left fun rb3 => ?_
      refine X86.ReachesEff.mono_pre (by sep_perm) ?_
      refine X86.ReachesEff.pure_left fun hag3 => ?_
      have hrb3 : rb3 = rb2.writeReg8 .al b := X86Regs.agreeExcept_zero_iff.mp hag3
      subst hrb3
      refine X86.ReachesEff.mono_pre (by sep_perm :
        X86.regsOwn (rb2.writeReg8 .al b) ∗ X86.codeAt base x86CtUpperLoopBytes ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct2 ++ [.pc (base + 0x07#64), .memRead curAddr 1]) ∗
          (X86.ptsTo curAddr .full [b] ∗ X86.retSlot rsp retAddr ∗
            X86.ptsTo (curAddr + 1#64) .full rest) ⊢
        X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn (rb2.writeReg8 .al b) ∗
          X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct2 ++ [.pc (base + 0x07#64), .memRead curAddr 1]) ∗
          (X86.ptsTo curAddr .full [b] ∗ X86.retSlot rsp retAddr ∗
            X86.ptsTo (curAddr + 1#64) .full rest)) ?_
      have hInv3 : ctUpperRegsInv rb0 curAddr len64 idx64 (rb2.writeReg8 .al b) :=
        ⟨(regFile_get_set_ne _ _ (by decide)).trans hInv2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv2.2.2.2.2.2.2.2.2.2.1,
         hInv2.2.2.2.2.2.2.2.2.2.2.1, hInv2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hAl3 : (rb2.writeReg8 .al b).readReg8 .al = b := by
        simp only [X86Regs.readReg8, X86Regs.writeReg8, Reg8.toReg64, Reg8.isHigh,
          Bool.false_eq_true, ↓reduceIte, regFile_get_set_eq]
        exact bv_readReg8_writeReg8_al _ b
      -- Step 4: 0x09 `movzx eax, al` (3B)
      let ct3 := ct2 ++ [.pc (base + 0x07#64), .memRead curAddr 1]
      refine ctUpper_step_pure (base := base) (off := 0x09) (len := 3)
        (inst := .movzx .D32 .B8 .rax (.reg8 .al))
        (nextPc := base + 0x0C#64) (rb := rb2.writeReg8 .al b)
        (rb' := (rb2.writeReg8 .al b).writeReg64 .rax (b.zeroExtend 64))
        (uf := RFlagsMask.none) (ct := ct3) (ctDelta := [.pc (base + 0x09#64)])
        (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
        (fun s hRun hRip hRb => by
          have hregs : s.regs = _ := congrArg X86Regs.regs hRb
          have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
          have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
          have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
          have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
          have hpcC : base + 0x09#64 + 3#64 = base + 0x0C#64 := bv64_add_add base 0x09#64 3#64
          have hal : s.readReg8 .al = b := by
            simpa [CpuState.readReg8, X86Regs.readReg8, hregs] using hAl3
          have hze : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := bv_ze8_tr32_ze64 b
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          all_goals
            dsimp only [X86.execInstPure, X86.execInstWithSvc,
              X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
            simp [X86.readRmOperand, hal,
              X86.CpuState.writeRegSize, X86.CpuState.writeReg32, hRun, hRip, hpcC,
              hregs, hxmms, hfl, hmx, hvh, EvalResult.pure, CpuState.setRip,
              X86Regs.ofState, X86Regs.writeReg64, RFlagsMask.none, X86.rmReadEff,
              AsmCore.ctTrace?, AsmCore.ctEffect?])
        fun rb4 hag4 => ?_
      let rb4v := (rb2.writeReg8 .al b).writeReg64 .rax (b.zeroExtend 64)
      have hrb4 : rb4 = rb4v := X86Regs.agreeExcept_zero_iff.mp hag4
      subst hrb4
      have hInv4 : ctUpperRegsInv rb0 curAddr len64 idx64 rb4v :=
        ⟨(regFile_get_set_ne _ _ (by decide)).trans hInv3.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv3.2.2.2.2.2.2.2.2.2.1,
         hInv3.2.2.2.2.2.2.2.2.2.2.1, hInv3.2.2.2.2.2.2.2.2.2.2.2⟩
      -- Step 5: 0x0C `mov edx, eax` (2B)
      let ct4 := ct3 ++ [.pc (base + 0x09#64)]
      refine ctUpper_step_pure (base := base) (off := 0x0C) (len := 2)
        (inst := .mov .D32 (.reg .rdx) (.reg .rax))
        (nextPc := base + 0x0E#64) (rb := rb4v)
        (rb' := rb4v.writeReg64 .rdx (b.zeroExtend 64))
        (uf := RFlagsMask.none) (ct := ct4) (ctDelta := [.pc (base + 0x0C#64)])
        (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
        (fun s hRun hRip hRb => by
          have hregs : s.regs = _ := congrArg X86Regs.regs hRb
          have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
          have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
          have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
          have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
          have hpcE : base + 0x0C#64 + 2#64 = base + 0x0E#64 := bv64_add_add base 0x0C#64 2#64
          have hrax : rb4v.regs.get .rax = b.zeroExtend 64 := regFile_get_set_eq _ .rax _
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          all_goals
            dsimp only [X86.execInstPure, X86.execInstWithSvc,
              X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
            simp [X86.readOperand,
              X86.CpuState.readRegSize, X86.CpuState.readReg32, X86.writeRmOperand,
              X86.CpuState.writeRegSize, X86.CpuState.writeReg32, hrax,
              hRun, hRip, hpcE, hregs, hxmms, hfl, hmx, hvh, EvalResult.pure, CpuState.setRip,
              X86Regs.ofState, X86Regs.writeReg64, RFlagsMask.none, X86.rmWriteEff,
              AsmCore.ctTrace?, AsmCore.ctEffect?])
        fun rb5 hag5 => ?_
      have hrb5 : rb5 = rb4v.writeReg64 .rdx (b.zeroExtend 64) :=
        X86Regs.agreeExcept_zero_iff.mp hag5
      subst hrb5
      let rb5v := rb4v.writeReg64 .rdx (b.zeroExtend 64)
      have hInv5 : ctUpperRegsInv rb0 curAddr len64 idx64 rb5v :=
        ⟨(regFile_get_set_ne _ _ (by decide)).trans hInv4.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv4.2.2.2.2.2.2.2.2.2.1,
         hInv4.2.2.2.2.2.2.2.2.2.2.1, hInv4.2.2.2.2.2.2.2.2.2.2.2⟩
      -- Step 6: 0x0E `sub edx, 0x61` (3B)
      let sub32 : BitVec 32 := b.zeroExtend 32 - 0x61#32
      let subAlu := X86.computeSub .D32 (b.zeroExtend 64) 0x61#64 false rb5v.rflags.df
      have hSubRes : (subAlu.1.truncate 32).zeroExtend 64 = sub32.zeroExtend 64 :=
        bv_computeSub_D32_0x61 b rb5v.rflags.df
      let ct5 := ct4 ++ [.pc (base + 0x0C#64)]
      refine ctUpper_step_pure (base := base) (off := 0x0E) (len := 3)
        (inst := .alu .sub .D32 (.reg .rdx) (.imm 0x61#64))
        (nextPc := base + 0x11#64) (rb := rb5v)
        (rb' := (rb5v.writeReg64 .rdx (sub32.zeroExtend 64)).setRFlags subAlu.2)
        (uf := RFlagsMask.none) (ct := ct5) (ctDelta := [.pc (base + 0x0E#64)])
        (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
        (fun s hRun hRip hRb => by
          have hregs : s.regs = _ := congrArg X86Regs.regs hRb
          have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
          have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
          have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
          have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
          have hpc11 : base + 0x0E#64 + 3#64 = base + 0x11#64 := bv64_add_add base 0x0E#64 3#64
          have hrdx : s.readReg32 .rdx = (b.zeroExtend 64).truncate 32 := by
            simp [X86.CpuState.readReg32, hregs, rb5v, X86Regs.writeReg64, regFile_get_set_eq]
          have h61 : (0x61#64 : BitVec 64) &&& X86.opSizeMask .D32 = 0x61#64 := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          all_goals
            dsimp only [X86.execInstPure, X86.execInstWithSvc,
              X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
            simp [X86.evalAlu, X86.readRmOperand,
              X86.readOperand, X86.CpuState.readRegSize, hrdx, h61, X86.writeRmOperand,
              X86.CpuState.writeRegSize, X86.CpuState.writeReg32, subAlu, hSubRes, hRun, hRip, hpc11,
              hregs, hxmms, hfl, hmx, hvh, CpuState.setRip, CpuState.setRFlags,
              X86Regs.ofState, X86Regs.writeReg64, X86Regs.setRFlags, RFlagsMask.none,
              X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
        fun rb6 hag6 => ?_
      have hrb6 : rb6 = (rb5v.writeReg64 .rdx (sub32.zeroExtend 64)).setRFlags subAlu.2 :=
        X86Regs.agreeExcept_zero_iff.mp hag6
      subst hrb6
      let rb6v := (rb5v.writeReg64 .rdx (sub32.zeroExtend 64)).setRFlags subAlu.2
      have hInv6 : ctUpperRegsInv rb0 curAddr len64 idx64 rb6v :=
        ⟨(regFile_get_set_ne _ _ (by decide)).trans hInv5.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv5.2.2.2.2.2.2.2.2.2.1,
         by simp [rb6v, X86Regs.setRFlags, subAlu, X86.computeSub, hInv5.2.2.2.2.2.2.2.2.2.2.1],
         hInv5.2.2.2.2.2.2.2.2.2.2.2⟩
      -- Step 7: 0x11 `cmp edx, 0x1A` (3B)
      let cmp2Flags := (X86.computeSub .D32 (sub32.zeroExtend 64) 0x1A#64 false rb6v.rflags.df).2
      have hCmp2Cf : cmp2Flags.cf = sub32.ult 0x1A#32 := by
        simp only [cmp2Flags, X86.computeSub, X86.opSizeMask, BitVec.ult, Bool.false_eq_true, ↓reduceIte]
        have h1 : (sub32.zeroExtend 64 &&& 0xFFFFFFFF#64).toNat = sub32.toNat := bv_sub32_toNat sub32
        have h2 : ((0x1A#64 : BitVec 64) &&& 0xFFFFFFFF#64).toNat + 0 = (0x1A#32 : BitVec 32).toNat := by decide
        rw [h1, h2]
      let ct6 := ct5 ++ [.pc (base + 0x0E#64)]
      refine ctUpper_step_pure (base := base) (off := 0x11) (len := 3)
        (inst := .alu .cmp .D32 (.reg .rdx) (.imm 0x1A#64))
        (nextPc := base + 0x14#64) (rb := rb6v) (rb' := rb6v.setRFlags cmp2Flags)
        (uf := RFlagsMask.none) (ct := ct6) (ctDelta := [.pc (base + 0x11#64)])
        (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
        (fun s hRun hRip hRb => by
          have hregs : s.regs = _ := congrArg X86Regs.regs hRb
          have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
          have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
          have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
          have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
          have hpc14 : base + 0x11#64 + 3#64 = base + 0x14#64 := bv64_add_add base 0x11#64 3#64
          have hrdx : (s.readReg32 .rdx).zeroExtend 64 = sub32.zeroExtend 64 := by
            simp only [X86.CpuState.readReg32, hregs, rb6v, X86Regs.setRFlags, X86Regs.writeReg64,
              regFile_get_set_eq]
            exact bv_ze32_tr32_ze64 sub32
          have h1A : (0x1A#64 : BitVec 64) &&& X86.opSizeMask .D32 = 0x1A#64 := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          all_goals
            dsimp only [X86.execInstPure, X86.execInstWithSvc,
              X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
            simp [X86.evalAlu, X86.readRmOperand,
              X86.readOperand, X86.CpuState.readRegSize, hrdx, h1A, hRun, hRip, hpc14,
              hregs, hxmms, hfl, hmx, hvh, CpuState.setRip, CpuState.setRFlags, X86Regs.ofState,
              X86Regs.setRFlags, cmp2Flags, RFlagsMask.none,
              X86.opReadEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
        fun rb7 hag7 => ?_
      have hrb7 : rb7 = rb6v.setRFlags cmp2Flags := X86Regs.agreeExcept_zero_iff.mp hag7
      subst hrb7
      let rb7v := rb6v.setRFlags cmp2Flags
      have hInv7 : ctUpperRegsInv rb0 curAddr len64 idx64 rb7v :=
        ⟨hInv6.1, hInv6.2.1, hInv6.2.2.1, hInv6.2.2.2.1, hInv6.2.2.2.2.1, hInv6.2.2.2.2.2.1,
         hInv6.2.2.2.2.2.2.1, hInv6.2.2.2.2.2.2.2.1, hInv6.2.2.2.2.2.2.2.2.1,
         hInv6.2.2.2.2.2.2.2.2.2.1,
         by simp [rb7v, X86Regs.setRFlags, cmp2Flags, X86.computeSub, hInv6.2.2.2.2.2.2.2.2.2.2.1],
         hInv6.2.2.2.2.2.2.2.2.2.2.2⟩
      have hRax7 : rb7v.readReg64 .rax = b.zeroExtend 64 := by
        simp [rb7v, rb6v, rb5v, rb4v, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64,
          regFile_get_set_ne, regFile_get_set_eq]
      -- Step 8: 0x14 `lea r8d, [rax - 0x20]` (4B)
      let upper32 : BitVec 32 := b.zeroExtend 32 - 0x20#32
      let ct7 := ct6 ++ [.pc (base + 0x11#64)]
      refine ctUpper_step_pure (base := base) (off := 0x14) (len := 4)
        (inst := .lea .D32 .r8 { base := some .rax, disp := 0xffffffffffffffe0#64 })
        (nextPc := base + 0x18#64) (rb := rb7v)
        (rb' := rb7v.writeReg64 .r8 (upper32.zeroExtend 64))
        (uf := RFlagsMask.none) (ct := ct7) (ctDelta := [.pc (base + 0x14#64)])
        (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
        (fun s hRun hRip hRb => by
          have hregs : s.regs = _ := congrArg X86Regs.regs hRb
          have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
          have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
          have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
          have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
          have hpc18 : base + 0x14#64 + 4#64 = base + 0x18#64 := bv64_add_add base 0x14#64 4#64
          have hrax : s.readReg64 .rax = b.zeroExtend 64 := by
            simpa [CpuState.readReg64, X86Regs.readReg64, hregs] using hRax7
          have hlea : ((b.zeroExtend 64 + 0xffffffffffffffe0#64).truncate 32).zeroExtend 64 =
              upper32.zeroExtend 64 := bv_lea_sub_0x20 b
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          all_goals
            dsimp only [X86.execInstPure, X86.execInstWithSvc,
              X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
            simp [X86.evalEffectiveOffset,
              hrax, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, hlea, hRun, hRip, hpc18,
              hregs, hxmms, hfl, hmx, hvh, EvalResult.pure, CpuState.setRip,
              X86Regs.ofState, X86Regs.writeReg64, RFlagsMask.none,
              AsmCore.ctTrace?, AsmCore.ctEffect?])
        fun rb8 hag8 => ?_
      have hrb8 : rb8 = rb7v.writeReg64 .r8 (upper32.zeroExtend 64) :=
        X86Regs.agreeExcept_zero_iff.mp hag8
      subst hrb8
      let rb8v := rb7v.writeReg64 .r8 (upper32.zeroExtend 64)
      have hInv8 : ctUpperRegsInv rb0 curAddr len64 idx64 rb8v :=
        ⟨(regFile_get_set_ne _ _ (by decide)).trans hInv7.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv7.2.2.2.2.2.2.2.2.2.1,
         hInv7.2.2.2.2.2.2.2.2.2.2.1, hInv7.2.2.2.2.2.2.2.2.2.2.2⟩
      -- Step 9: 0x18 `cmovb eax, r8d` (4B)
      let res32 := x86BranchlessUpper32 b
      let ct8 := ct7 ++ [.pc (base + 0x14#64)]
      refine ctUpper_step_pure (base := base) (off := 0x18) (len := 4)
        (inst := .cmovcc .b .D32 .rax (.reg .r8))
        (nextPc := base + 0x1C#64) (rb := rb8v)
        (rb' := rb8v.writeReg64 .rax (res32.zeroExtend 64))
        (uf := RFlagsMask.none) (ct := ct8) (ctDelta := [.pc (base + 0x18#64)])
        (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
        (fun s hRun hRip hRb => by
          have hregs : s.regs = _ := congrArg X86Regs.regs hRb
          have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
          have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
          have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
          have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
          have hpc1C : base + 0x18#64 + 4#64 = base + 0x1C#64 := bv64_add_add base 0x18#64 4#64
          have hr8 : (s.readReg32 .r8).zeroExtend 64 = upper32.zeroExtend 64 := by
            simp only [X86.CpuState.readReg32, hregs, rb8v, X86Regs.writeReg64, regFile_get_set_eq]
            exact bv_ze32_tr32_ze64 upper32
          have hrax : rb8v.regs.get .rax = b.zeroExtend 64 :=
            (regFile_get_set_ne rb7v.regs (upper32.zeroExtend 64) (by decide : Reg64.r8 ≠ .rax)).trans hRax7
          have hcond : X86.evalCond .b s.rflags = sub32.ult 0x1A#32 := by
            simp [X86.evalCond, hfl, rb8v, rb7v, X86Regs.writeReg64, X86Regs.setRFlags, hCmp2Cf]
          have hcondRb : X86.evalCond .b rb8v.rflags = sub32.ult 0x1A#32 := by
            simp [X86.evalCond, rb8v, rb7v, X86Regs.writeReg64, X86Regs.setRFlags, hCmp2Cf]
          have hzeB : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := bv_ze8_tr32_ze64 b
          have hzeU : ((upper32.zeroExtend 64).truncate 32).zeroExtend 64 = upper32.zeroExtend 64 := bv_ze32_tr32_ze64 upper32
          have hsel : (if sub32.ult 0x1A#32 = true then upper32.zeroExtend 64 else b.zeroExtend 64) =
              res32.zeroExtend 64 := bv_select_upper32 b
          have hd32 : (OpSize.D32 == OpSize.D32) = true := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          all_goals dsimp only [X86.execInstPure, X86.execInstWithSvc,
            X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
          · cases hc : sub32.ult 0x1A#32 <;>
              simp [X86.readRmOperand,
                X86.CpuState.readRegSize, hr8, hcond, hc, hd32, EvalResult.pure, CpuState.setRip,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg32, hRun]
          · cases hc : sub32.ult 0x1A#32 <;>
              simp [X86.readRmOperand,
                X86.CpuState.readRegSize, hr8, hcond, hc, hd32, EvalResult.pure, CpuState.setRip,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg32, hRip, hpc1C]
          · cases hc : sub32.ult 0x1A#32
            · simp only [X86.readRmOperand,
                X86.CpuState.readRegSize, hfl, hcondRb, hc, Bool.false_eq_true, ↓reduceIte, hd32,
                X86.CpuState.writeReg32, CpuState.readReg32, hregs, hrax, hzeB,
                EvalResult.pure, CpuState.setRip, X86Regs.ofState,
                X86Regs.writeReg64, hxmms, hmx, hvh]
              rw [← hsel]; simp [hc]
            · simp only [X86.readRmOperand,
                X86.CpuState.readRegSize, hr8, hfl, hcondRb, hc, ↓reduceIte,
                X86.CpuState.writeRegSize, X86.CpuState.writeReg32, hzeU,
                EvalResult.pure, CpuState.setRip, X86Regs.ofState,
                X86Regs.writeReg64, hregs, hxmms, hmx, hvh]
              rw [← hsel]; simp [hc]
          · cases hc : sub32.ult 0x1A#32 <;>
              simp [X86.readRmOperand, X86.CpuState.readRegSize,
                hr8, hcond, hc, hd32, EvalResult.pure, CpuState.setRip, X86.CpuState.writeRegSize,
                X86.CpuState.writeReg32]
          · cases hc : sub32.ult 0x1A#32 <;>
              simp [X86.readRmOperand, X86.CpuState.readRegSize,
                hr8, hcond, hc, hd32, EvalResult.pure, CpuState.setRip, X86.CpuState.writeRegSize,
                X86.CpuState.writeReg32]
          · cases hc : sub32.ult 0x1A#32 <;>
              simp [X86.readRmOperand, X86.CpuState.readRegSize,
                hr8, hcond, hc, hd32, EvalResult.pure, CpuState.setRip, X86.CpuState.writeRegSize,
                X86.CpuState.writeReg32]
          · cases hc : sub32.ult 0x1A#32 <;>
              simp [X86.readRmOperand, X86.CpuState.readRegSize,
                hr8, hcond, hc, hd32, EvalResult.pure, CpuState.setRip, X86.CpuState.writeRegSize,
                X86.CpuState.writeReg32]
          · cases hc : sub32.ult 0x1A#32 <;>
              simp [X86.readRmOperand, X86.CpuState.readRegSize,
                hr8, hcond, hc, hd32, EvalResult.pure]
          · cases hc : sub32.ult 0x1A#32 <;>
              simp [X86.readRmOperand, X86.CpuState.readRegSize,
                hr8, hcond, hc, hd32, EvalResult.pure, RFlagsMask.none]
          · simp [X86.rmReadEff,
              AsmCore.ctTrace?, AsmCore.ctEffect?])
        fun rb9 hag9 => ?_
      have hrb9 : rb9 = rb8v.writeReg64 .rax (res32.zeroExtend 64) :=
        X86Regs.agreeExcept_zero_iff.mp hag9
      subst hrb9
      let rb9v := rb8v.writeReg64 .rax (res32.zeroExtend 64)
      have hInv9 : ctUpperRegsInv rb0 curAddr len64 idx64 rb9v :=
        ⟨(regFile_get_set_ne _ _ (by decide)).trans hInv8.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.2.2.2.2.2.2.2.1,
         (regFile_get_set_ne _ _ (by decide)).trans hInv8.2.2.2.2.2.2.2.2.2.1,
         hInv8.2.2.2.2.2.2.2.2.2.2.1, hInv8.2.2.2.2.2.2.2.2.2.2.2⟩
      -- Step 10: 0x1C `mov [rdi], al` (2B, writes `[asciiUpperByte b]` to `curAddr`)
      let ct9 := ct8 ++ [.pc (base + 0x18#64)]
      have hdec1C : X86.decode ((x86CtUpperLoopBytes.drop 0x1C).take 2) =
          some (.mov .B8 (.mem { base := some .rdi }) (.reg8 .al), 2) :=
        dec_slice 0x1C 2 _ (by simp [x86CtUpperLoopSpec])
      have hstep1C := X86.ReachesEff.step_mem_write_ptsTo_ct
        (prog := Program.noSyscalls) (onExit := fun _ _ => False)
        (pc := base + 0x1C#64) (nextPc := base + 0x1E#64) (addr := curAddr)
        (bs := (x86CtUpperLoopBytes.drop 0x1C).take 2)
        (inst := .mov .B8 (.mem { base := some .rdi }) (.reg8 .al))
        (rb := rb9v) (rb' := rb9v) (bsOld := [b]) (bsNew := [asciiUpperByte b])
        (ug := 0#16) (uf := RFlagsMask.none) (ct := ct9)
        (ctDelta := [.pc (base + 0x1C#64), .memWrite curAddr 1])
        rfl (by decide) (by decide) hdec1C rfl (fun s hRun hRip hRb hCanW _ _ => by
          have hregs : s.regs = _ := congrArg X86Regs.regs hRb
          have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
          have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
          have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
          have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
          have hlen2 : ((x86CtUpperLoopBytes.drop 0x1C).take 2).length = 2 := rfl
          have hrdi : s.readReg64 .rdi = curAddr := by
            simpa [CpuState.readReg64, X86Regs.readReg64, hregs] using hInv9.1
          have hea : X86.evalAddr s { base := some .rdi } 2 = curAddr := by
            simp [X86.evalAddr, X86.evalEffectiveOffset, hrdi]
          have hal : s.readReg8 .al = asciiUpperByte b := by
            have h1 : s.readReg8 .al = res32.truncate 8 := by
              simp only [X86.CpuState.readReg8, Reg8.toReg64, Reg8.isHigh, Bool.false_eq_true,
                ↓reduceIte, hregs, rb9v, X86Regs.writeReg64, regFile_get_set_eq]
              exact bv_ze32_extract_lo8 res32
            exact h1.trans (x86BranchlessUpper32_trunc8_eq b)
          have hpc1E : base + 0x1C#64 + 2#64 = base + 0x1E#64 := bv64_add_add base 0x1C#64 2#64
          have hcanW1 : s.mem.canWrite curAddr 1 = true := hCanW
          have htrunc : ((asciiUpperByte b).zeroExtend 64).truncate 8 = asciiUpperByte b := bv_ze8_tr8 _
          have hwr : X86.writeOpSize s.mem .B8 curAddr ((asciiUpperByte b).zeroExtend 64) =
              some (s.mem.write8 curAddr (asciiUpperByte b)) := by
            simp [X86.writeOpSize, hcanW1, htrunc]
          rw [hlen2]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
          all_goals dsimp only [X86.execInstPure, X86.execInstWithSvc,
            X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
          · simp [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem, hRun]
          · simp [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem, hRip, hpc1E]
          · simp [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem,
              X86Regs.ofState, hregs, hxmms, hfl, hmx, hvh]
          · intro a
            simp only [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem,
              AsmCore.Mem.perm, AsmCore.Mem.write8]
            by_cases ha : a = curAddr
            · subst ha; simp only [↓reduceIte]
              cases s.mem.cells a with
              | none => rfl
              | some q => rcases q with ⟨om, _⟩; cases om with | none => rfl | some pv => rcases pv with ⟨_, _⟩; rfl
            · simp only [ha, ↓reduceIte]
          · intro a
            simp only [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem,
              AsmCore.Mem.isAnon, AsmCore.Mem.write8]
            by_cases ha : a = curAddr
            · subst ha; simp only [↓reduceIte]
              cases s.mem.cells a with
              | none => rfl
              | some q => rcases q with ⟨om, _⟩; cases om with | none => rfl | some pv => rcases pv with ⟨_, _⟩; rfl
            · simp only [ha, ↓reduceIte]
          · intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            have ha0 : curAddr + BitVec.ofNat 64 0 = curAddr := bv64_add_zero curAddr
            simp only [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem,
              ha0, List.getElem_cons_zero]
            exact ⟨by
                simp only [AsmCore.Mem.isLazyFree, AsmCore.Mem.write8, ↓reduceIte]
                cases s.mem.cells curAddr with
                | none => rfl
                | some q =>
                  rcases q with ⟨om, _⟩
                  cases om with
                  | none => rfl
                  | some pv => rcases pv with ⟨_, _⟩; rfl,
              by simp [AsmCore.Mem.read8, AsmCore.Mem.write8]⟩
          · intro a hout
            have hne : a ≠ curAddr := fun heq => hout (by subst heq; simp)
            simp only [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem,
              AsmCore.Mem.write8, hne, ↓reduceIte]
          · simp [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem]
          · simp [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem]
          · simp [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, CpuState.setRip, CpuState.setMem]
          · simp [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure]
          · simp [X86.readOperand, hal,
              X86.writeRmOperand, hea, hwr, EvalResult.pure, RFlagsMask.none]
          · simp [X86.rmWriteEff,
              X86.memWriteEff, X86.OpSize.bytes, hea, hcanW1, AsmCore.ctTrace?, AsmCore.ctEffect?])
      have hstep1CF := X86.ReachesEff.frame
        (X86.codeAt base x86CtUpperLoopBytes ∗ X86.retSlot rsp retAddr ∗
          X86.ptsTo (curAddr + 1#64) .full rest) hstep1C
      refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre ?_ hstep1CF) fun pc1E => ?_
      · refine X86.Entails.trans
          (X86.sepConj_mono (codeAt_extract_slice 0x1C 2 (by decide) (by decide)) X86.Entails.rfl) ?_
        sep_perm
      · refine X86.ReachesEff.mono_pre (by sep_perm) ?_
        refine X86.ReachesEff.pure_left fun hpc1E => ?_
        subst hpc1E
        refine X86.ReachesEff.mono_pre (by sep_perm :
          (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb9v rbFinal⌝ ∗
            X86.regsOwn rbFinal) ∗ X86.ptsTo curAddr .full [asciiUpperByte b] ∗
            X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct9 ++ [.pc (base + 0x1C#64), .memWrite curAddr 1]) ∗
            (X86.codeAt base x86CtUpperLoopBytes ∗ X86.retSlot rsp retAddr ∗
              X86.ptsTo (curAddr + 1#64) .full rest) ⊢
          (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb9v rbFinal⌝ ∗
            X86.regsOwn rbFinal) ∗
            (X86.codeAt base x86CtUpperLoopBytes ∗
              X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct9 ++ [.pc (base + 0x1C#64), .memWrite curAddr 1]) ∗
              (X86.ptsTo curAddr .full [asciiUpperByte b] ∗ X86.retSlot rsp retAddr ∗
                X86.ptsTo (curAddr + 1#64) .full rest))) ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.ReachesEff.exists_left fun rb10 => ?_
        refine X86.ReachesEff.mono_pre (by sep_perm) ?_
        refine X86.ReachesEff.pure_left fun hag10 => ?_
        have hrb10 : rb10 = rb9v := X86Regs.agreeExcept_zero_iff.mp hag10
        subst hrb10
        refine X86.ReachesEff.mono_pre (by sep_perm :
          X86.regsOwn rb9v ∗ X86.codeAt base x86CtUpperLoopBytes ∗
            X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct9 ++ [.pc (base + 0x1C#64), .memWrite curAddr 1]) ∗
            (X86.ptsTo curAddr .full [asciiUpperByte b] ∗ X86.retSlot rsp retAddr ∗
              X86.ptsTo (curAddr + 1#64) .full rest) ⊢
          X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn rb9v ∗
            X86.ctUnboundedCtx ∗ X86.ctTraceOwn (ct9 ++ [.pc (base + 0x1C#64), .memWrite curAddr 1]) ∗
            (X86.ptsTo curAddr .full [asciiUpperByte b] ∗ X86.retSlot rsp retAddr ∗
              X86.ptsTo (curAddr + 1#64) .full rest)) ?_
        -- Step 11: 0x1E `inc rdi` (3B)
        let ct10 := ct9 ++ [.pc (base + 0x1C#64), .memWrite curAddr 1]
        let inc1Fl := (X86.computeAdd .Q64 curAddr 1#64 false rb9v.rflags.df).2
        let rb10Next := (rb9v.writeReg64 .rdi (curAddr + 1#64)).setRFlags { inc1Fl with cf := rb9v.rflags.cf }
        refine ctUpper_step_pure (base := base) (off := 0x1E) (len := 3)
          (inst := .unary .inc .Q64 (.reg .rdi))
          (nextPc := base + 0x21#64) (rb := rb9v) (rb' := rb10Next)
          (uf := RFlagsMask.none) (ct := ct10) (ctDelta := [.pc (base + 0x1E#64)])
          (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
          (fun s hRun hRip hRb => by
            have hregs : s.regs = _ := congrArg X86Regs.regs hRb
            have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
            have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
            have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
            have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
            have hpc21 : base + 0x1E#64 + 3#64 = base + 0x21#64 := bv64_add_add base 0x1E#64 3#64
            have hrdi : rb9v.regs.get .rdi = curAddr := hInv9.1
            have hres : (X86.computeAdd .Q64 curAddr 1#64 false rb9v.rflags.df).1 = curAddr + 1#64 :=
              bv_computeAdd_inc64 curAddr rb9v.rflags.df
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
            all_goals
              dsimp only [X86.execInstPure, X86.execInstWithSvc,
                X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
              simp [X86.evalUnary, X86.readRmOperand,
                X86.CpuState.readRegSize, CpuState.readReg64, hrdi, X86.writeRmOperand,
                X86.CpuState.writeRegSize, hres, inc1Fl, rb10Next, hRun, hRip, hpc21,
                hregs, hxmms, hfl, hmx, hvh, EvalResult.pure, CpuState.setRip, CpuState.writeReg64,
                CpuState.setRFlags, X86Regs.ofState, X86Regs.writeReg64, X86Regs.setRFlags,
                RFlagsMask.none,
                X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
          fun rb11 hag11 => ?_
        have hrb11 : rb11 = rb10Next := X86Regs.agreeExcept_zero_iff.mp hag11
        subst hrb11
        have hInv11 : ctUpperRegsInv rb0 (curAddr + 1#64) len64 idx64 rb10Next :=
          ⟨regFile_get_set_eq _ .rdi _,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.2.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.2.2.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.2.2.2.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv9.2.2.2.2.2.2.2.2.2.1,
           by simp [rb10Next, X86Regs.setRFlags, inc1Fl, X86.computeAdd, hInv9.2.2.2.2.2.2.2.2.2.2.1],
           hInv9.2.2.2.2.2.2.2.2.2.2.2⟩
        -- Step 12: 0x21 `inc rcx` (3B)
        let ct11 := ct10 ++ [.pc (base + 0x1E#64)]
        let inc2Fl := (X86.computeAdd .Q64 idx64 1#64 false rb10Next.rflags.df).2
        let rb12Next := (rb10Next.writeReg64 .rcx (idx64 + 1#64)).setRFlags { inc2Fl with cf := rb10Next.rflags.cf }
        refine ctUpper_step_pure (base := base) (off := 0x21) (len := 3)
          (inst := .unary .inc .Q64 (.reg .rcx))
          (nextPc := base + 0x24#64) (rb := rb10Next) (rb' := rb12Next)
          (uf := RFlagsMask.none) (ct := ct11) (ctDelta := [.pc (base + 0x21#64)])
          (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
          (fun s hRun hRip hRb => by
            have hregs : s.regs = _ := congrArg X86Regs.regs hRb
            have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
            have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
            have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
            have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
            have hpc24 : base + 0x21#64 + 3#64 = base + 0x24#64 := bv64_add_add base 0x21#64 3#64
            have hrcx : rb10Next.regs.get .rcx = idx64 := hInv11.2.2.1
            have hres : (X86.computeAdd .Q64 idx64 1#64 false rb10Next.rflags.df).1 = idx64 + 1#64 :=
              bv_computeAdd_inc64 idx64 rb10Next.rflags.df
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
            all_goals
              dsimp only [X86.execInstPure, X86.execInstWithSvc,
                X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
              simp [X86.evalUnary, X86.readRmOperand,
                X86.CpuState.readRegSize, CpuState.readReg64, hrcx, X86.writeRmOperand,
                X86.CpuState.writeRegSize, hres, inc2Fl, rb12Next, hRun, hRip, hpc24,
                hregs, hxmms, hfl, hmx, hvh, EvalResult.pure, CpuState.setRip, CpuState.writeReg64,
                CpuState.setRFlags, X86Regs.ofState, X86Regs.writeReg64, X86Regs.setRFlags,
                RFlagsMask.none,
                X86.rmRmwEff, AsmCore.ctTrace?, AsmCore.ctEffect?])
          fun rb12 hag12 => ?_
        have hrb12 : rb12 = rb12Next := X86Regs.agreeExcept_zero_iff.mp hag12
        subst hrb12
        have hInv12 : ctUpperRegsInv rb0 (curAddr + 1#64) len64 (idx64 + 1#64) rb12Next :=
          ⟨(regFile_get_set_ne _ _ (by decide)).trans hInv11.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv11.2.1,
           regFile_get_set_eq _ .rcx _,
           (regFile_get_set_ne _ _ (by decide)).trans hInv11.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv11.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv11.2.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv11.2.2.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv11.2.2.2.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv11.2.2.2.2.2.2.2.2.1,
           (regFile_get_set_ne _ _ (by decide)).trans hInv11.2.2.2.2.2.2.2.2.2.1,
           by simp [rb12Next, X86Regs.setRFlags, inc2Fl, X86.computeAdd, hInv11.2.2.2.2.2.2.2.2.2.2.1],
           hInv11.2.2.2.2.2.2.2.2.2.2.2⟩
        -- Step 13: 0x24 `jmp -0x24` (2B -> base + 0x02)
        let ct12 := ct11 ++ [.pc (base + 0x21#64)]
        refine ctUpper_step_pure (base := base) (off := 0x24) (len := 2)
          (inst := .jmpRel 0xffffffffffffffdc#64)
          (nextPc := base + 0x02#64) (rb := rb12Next) (rb' := rb12Next)
          (uf := RFlagsMask.none) (ct := ct12) (ctDelta := [.pc (base + 0x24#64)])
          (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
          (fun s hRun hRip hRb => by
            have hregs : s.regs = _ := congrArg X86Regs.regs hRb
            have hxmms : s.xmms = _ := congrArg X86Regs.xmms hRb
            have hfl : s.rflags = _ := congrArg X86Regs.rflags hRb
            have hmx : s.mxcsr = _ := congrArg X86Regs.mxcsr hRb
            have hvh : s.vecHi = _ := congrArg X86Regs.vecHi hRb
            have hpc02 : base + 0x24#64 + 2#64 + 0xffffffffffffffdc#64 = base + 0x02#64 :=
              bv64_add_add_add base 0x24#64 2#64 0xffffffffffffffdc#64
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
            all_goals
              dsimp only [X86.execInstPure, X86.execInstWithSvc,
                X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
              simp [hRun, hRip, hpc02,
                hregs, hxmms, hfl, hmx, hvh, EvalResult.pure, CpuState.setRip, X86Regs.ofState,
                RFlagsMask.none,
                AsmCore.ctTrace?, AsmCore.ctEffect?])
          fun rb13 hag13 => ?_
        have hrb13 : rb13 = rb12Next := X86Regs.agreeExcept_zero_iff.mp hag13
        subst hrb13
        have hIdxNext : (idx64 + 1#64).toNat + rest.length = len64.toNat := by
          have hlt2 := len64.isLt
          simp only [List.length_cons] at hIdx
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
          omega
        have hrec := X86.ReachesEff.frame (X86.ptsTo curAddr .full [asciiUpperByte b])
          (ih (curAddr + 1#64) (idx64 + 1#64) rb12Next (ct12 ++ [.pc (base + 0x24#64)]) hIdxNext hInv12)
        refine X86.ReachesEff.conseq (by sep_perm) hrec fun pc' => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.sepExists_elim fun rbFinal => X86.Entails.trans ?_ (X86.sepExists_intro _ rbFinal)
        rw [hSplitOut]
        have htrEq :
            (ct12 ++ [.pc (base + 0x24#64)]) ++ x86CtUpperLoopEffTrace base (curAddr + 1#64) rsp rest.length =
            ct ++ x86CtUpperLoopEffTrace base curAddr rsp (b :: rest).length := by
          simp only [ct12, ct11, ct10, ct9, ct8, ct7, ct6, ct5, ct4, ct3, ct2,
            List.length_cons, x86CtUpperLoopEffTrace, List.append_assoc, List.cons_append, List.nil_append]
        rw [htrEq]
        sep_perm

/-- Full traced reachability of `x86_ct_upper_loop` from entry `base` (`0x00: xor ecx, ecx`)
    through `ret`, with zero `hTrace` assumptions. -/
private theorem x86CtUpperLoop_reachesEff (base rsp retAddr bufAddr : BitVec 64)
    (bs : List (BitVec 8)) (rb0 : X86Regs)
    (hrdi : rb0.readReg64 .rdi = bufAddr)
    (hrsi : rb0.readReg64 .rsi = BitVec.ofNat 64 bs.length)
    (hrsp : rb0.readReg64 .rsp = rsp)
    (hlen : bs.length < 2 ^ 64) :
    X86.ReachesEff Program.noSyscalls (fun _ _ => False) base
      (X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗ X86.ptsTo bufAddr .full bs ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' =>
        ∃ₛ rb' : X86Regs,
          ⌜pc' = retAddr ∧
            rb'.readReg64 .rsp = rsp + 8#64 ∧
            rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
            rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
            rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
            rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
            rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
            rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
            rb'.rflags.df = rb0.rflags.df ∧
            rb'.mxcsr = rb0.mxcsr⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
          X86.ptsTo bufAddr .full (asciiUpperBytes bs) ∗
          X86.ctTraceOwn (x86CtUpperEffTrace base bufAddr rsp bs.length)) := by
  have hbase0 : base + BitVec.ofNat 64 0 = base := BitVec.add_zero base
  suffices h0 : X86.ReachesEff Program.noSyscalls (fun _ _ => False) (base + BitVec.ofNat 64 0)
      (X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn rb0 ∗
        X86.retSlot rsp retAddr ∗ X86.ptsTo bufAddr .full bs ∗
        X86.ctUnboundedCtx ∗ X86.ctTraceOwn [])
      (fun pc' =>
        ∃ₛ rb' : X86Regs,
          ⌜pc' = retAddr ∧
            rb'.readReg64 .rsp = rsp + 8#64 ∧
            rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
            rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
            rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
            rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
            rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
            rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
            rb'.rflags.df = rb0.rflags.df ∧
            rb'.mxcsr = rb0.mxcsr⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗
          X86.ptsTo bufAddr .full (asciiUpperBytes bs) ∗
          X86.ctTraceOwn (x86CtUpperEffTrace base bufAddr rsp bs.length)) by
    simpa only [hbase0] using h0
  refine X86.ReachesEff.mono_pre (by sep_perm :
    X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn rb0 ∗
      X86.retSlot rsp retAddr ∗ X86.ptsTo bufAddr .full bs ∗
      X86.ctUnboundedCtx ∗ X86.ctTraceOwn [] ⊢
    X86.codeAt base x86CtUpperLoopBytes ∗ X86.regsOwn rb0 ∗
      X86.ctUnboundedCtx ∗ X86.ctTraceOwn [] ∗
      (X86.retSlot rsp retAddr ∗ X86.ptsTo bufAddr .full bs)) ?_
  -- Step 0: 0x00 `xor ecx, ecx` (2B -> base + 0x02, sets rcx := 0)
  let xorFl := X86.computeLogicFlags .D32 0#64 rb0.rflags.df
  refine ctUpper_step_pure (base := base) (off := 0x00) (len := 2)
    (inst := .alu .xor .D32 (.reg .rcx) (.reg .rcx))
    (nextPc := base + 0x02#64) (rb := rb0)
    (rb' := (rb0.writeReg64 .rcx 0#64).setRFlags xorFl.1)
    (uf := xorFl.2) (ct := []) (ctDelta := [.pc (base + 0x00#64)])
    (by simp [x86CtUpperLoopSpec]) (by decide) (by decide) (by decide)
    (fun s hRun hRip hRb => by
      subst hRb
      have hpc2 : base + BitVec.ofNat 64 0 + 2#64 = base + 0x02#64 := by rw [BitVec.add_zero]
      have hxor0 : ((s.readReg32 .rcx).zeroExtend 64 ^^^ (s.readReg32 .rcx).zeroExtend 64) &&&
          X86.opSizeMask .D32 = 0#64 := by rw [BitVec.xor_self]; exact BitVec.zero_and
      have hze0 : ((0#64 : BitVec 64).truncate 32).zeroExtend 64 = 0#64 := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      all_goals
        dsimp only [X86.execInstPure, X86.execInstWithSvc,
          X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.evalAlu, X86.readRmOperand,
          X86.readOperand, X86.CpuState.readRegSize, X86.writeRmOperand,
          X86.CpuState.writeRegSize, X86.CpuState.writeReg32, xorFl, hRun, hRip,
          CpuState.setRip, CpuState.setRFlags,
          X86Regs.ofState, X86Regs.writeReg64, X86Regs.setRFlags,
          X86.rmRmwEff,
          AsmCore.ctTrace?, AsmCore.ctEffect?])
    fun rb1 hag1 => ?_
  have hInv1 : ctUpperRegsInv rb0 bufAddr (BitVec.ofNat 64 bs.length) 0#64 rb1 :=
    ctUpperRegsInv_of_agree (rb1 := (rb0.writeReg64 .rcx 0#64).setRFlags xorFl.1)
      ⟨(regFile_get_set_ne _ _ (by decide)).trans hrdi,
       (regFile_get_set_ne _ _ (by decide)).trans hrsi,
       regFile_get_set_eq _ .rcx _,
       by simp [X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne],
       by simp [X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne],
       by simp [X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne],
       by simp [X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne],
       by simp [X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne],
       by simp [X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne],
       by simp [X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne],
       by simp [X86Regs.setRFlags, xorFl, X86.computeLogicFlags],
       rfl⟩ hag1
  have hIdx0 : (0#64 : BitVec 64).toNat + bs.length = (BitVec.ofNat 64 bs.length).toNat := by
    simp [Nat.mod_eq_of_lt hlen]
  have hloop := x86CtUpperLoop_loop_reachesEff base rsp retAddr rb0 (BitVec.ofNat 64 bs.length) hrsp
    bs bufAddr 0#64 rb1 ([] ++ [.pc (base + 0x00#64)]) hIdx0 hInv1
  refine X86.ReachesEff.mono_post hloop fun pc' => ?_
  refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  have htr : ([] ++ [.pc (base + 0x00#64)]) ++ x86CtUpperLoopEffTrace base bufAddr rsp bs.length =
      x86CtUpperEffTrace base bufAddr rsp bs.length := by
    simp [x86CtUpperEffTrace, BitVec.add_zero]
  rw [htr]
  exact X86.Entails.rfl

end CtUpperReaches

/-- Pure functional specification of `x86_ct_upper_loop` over arbitrary 32-bit buffer lengths. -/
def ctUpperFn (p : BitVec 32) (s : { bs : List (BitVec 8) // bs.length = p.toNat }) :
    { bs : List (BitVec 8) // bs.length = p.toNat } :=
  ⟨asciiUpperBytes s.val, by simp [asciiUpperBytes_length, s.property]⟩

/-- Machine encoding of `x86_ct_upper_loop(rdi = bufAddr, rsi = p.zeroExtend 64)` with
    in-place buffer ownership `(bufAddr ↦ₛ s.val)` disjoint from code and caller return slot. -/
def ctUpperEnc :
    FnEncoding (BitVec 64) (BitVec 32)
      (fun p => { bs : List (BitVec 8) // bs.length = p.toNat })
      (fun p => { bs : List (BitVec 8) // bs.length = p.toNat }) where
  validLayout := fun rsp bufAddr p =>
    rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat ∧
    bufAddr.toNat + p.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
    (∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - testCodeBase).toNat < x86CtUpperLoopBytes.length) ∧
    (∀ a, (a - bufAddr).toNat < p.toNat → ¬ (a - testCodeBase).toNat < x86CtUpperLoopBytes.length) ∧
    (∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - bufAddr).toNat < p.toNat)
  pre := fun bufAddr p s s0 =>
    ⌜s0.readReg64 .rdi = bufAddr ∧ s0.readReg64 .rsi = p.zeroExtend 64⌝ ∗ (bufAddr ↦ₛ s.val)
  post := fun bufAddr _ _ out _ _ =>
    (bufAddr ↦ₛ out.val)

private theorem ctUpperEnc_total :
    ctUpperEnc.TotalOnSecrets .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase x86CtUpperLoopBytes) testCodeBase := by
  have hcodeLen : x86CtUpperLoopBytes.length = 39 := rfl
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  refine totalOnSecrets_of_patchRw
    (hsecNe := fun p => ⟨⟨List.replicate p.toNat 0#8, List.length_replicate⟩⟩)
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_codeBytesLoaded hc)
    (mkLayout := fun _ => (testRsp, 0x100000000#64))
    (hlayout_ok := fun p => by
      have hp := p.isLt
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
      · change 0x100000000 + p.toNat ≤ X86_USER_VA_LIMIT.toNat; omega
      · intro i hi
        have hsub : ((testRsp + BitVec.ofNat 64 i) - testCodeBase).toNat = 0x100008 + i := by
          have h1 : (testRsp + BitVec.ofNat 64 i) - testCodeBase = 0x100008#64 + BitVec.ofNat 64 i := by
            rw [BitVec.sub_eq_add_neg, BitVec.add_comm testRsp, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.add_comm]; rfl
          have h0 : (0x100008#64 : BitVec 64).toNat = 0x100008 := by decide
          rw [h1, BitVec.toNat_add, h0, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub, hcodeLen]; omega
      · intro a ha
        have ha1 := a.isLt
        have hbase : (0x100000000#64 : BitVec 64).toNat = 0x100000000 := by decide
        have hcb : testCodeBase.toNat = 0x100000 := by decide
        rw [BitVec.toNat_sub, hbase] at ha
        have haLo : 0x100000000 ≤ a.toNat ∧ a.toNat < 0x100000000 + p.toNat := by omega
        rw [BitVec.toNat_sub, hcb]
        have : (2 ^ 64 - 0x100000 + a.toNat) % 2 ^ 64 = a.toNat - 0x100000 := by
          have hmod : 2 ^ 64 - 0x100000 + a.toNat = (a.toNat - 0x100000) + 2 ^ 64 := by omega
          rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, hcodeLen]; omega
      · intro i hi
        have hrsp : testRsp.toNat = 0x200008 := by decide
        have hbase : (0x100000000#64 : BitVec 64).toNat = 0x100000000 := by decide
        rw [BitVec.toNat_sub, BitVec.toNat_add, hrsp, hbase, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega)
    (baseMem := fun rsp bufAddr p => mkRxRwMem testCodeBase x86CtUpperLoopBytes rsp bufAddr p.toNat)
    (baseOs := fun _ _ _ => {})
    (baseFs := fun _ _ _ => 0#64)
    (baseGs := fun _ _ _ => 0#64)
    (mkRegs := fun cenv bufAddr p _ =>
      ((RegFile.empty.set .rsp cenv.rsp).set .rdi bufAddr).set .rsi (p.zeroExtend 64))
    (mkXmms := fun _ _ _ _ => XmmRegFile.empty)
    (mkPatches := fun bufAddr _ s => [(bufAddr, s.val)])
    (hbase_wf := fun rsp bufAddr p _ hvl => by
      obtain ⟨hrspVa, hbufVa, hrspNoCode, _, _⟩ := hvl
      refine ⟨mkRxRwMem_userVa testCodeBase x86CtUpperLoopBytes rsp bufAddr p.toNat (by decide) hrspVa hbufVa,
        by decide, by decide, rfl, rfl, rfl,
        mkRxRwMem_codeLoaded testCodeBase x86CtUpperLoopBytes rsp bufAddr p.toNat (by decide),
        fun i hi => mkRxRwMem_rw_at testCodeBase x86CtUpperLoopBytes rsp bufAddr
          (rsp + BitVec.ofNat 64 i) p.toNat (hrspNoCode i hi) (Or.inl (by
            have h : (rsp + BitVec.ofNat 64 i) - rsp = BitVec.ofNat 64 i := by
              rw [BitVec.add_comm, BitVec.add_sub_cancel]
            rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi))⟩)
    (hmkRegs_rsp := fun _ _ _ _ => rfl)
    (hpatches_disj_ret := fun rsp bufAddr p s a bs hvl hmem i hi => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      rw [s.property]
      exact hvl.2.2.2.2 i hi)
    (hbase_pre := fun rsp bufAddr p retAddr _ s _ hvl _ => by
      obtain ⟨_, _, hrspNoCode, hbufNoCode, hdisjRet⟩ := hvl
      let m0 := mkRxRwMem testCodeBase x86CtUpperLoopBytes rsp bufAddr p.toNat
      let m1 := patchRwBytesOnly m0 rsp (AsmCore.leBytes64 retAddr)
      let m2 := patchRwBytesOnly m1 bufAddr s.val
      let hRet : SpecsX86.Heap := ofGroundHeap
        { phys := fun a =>
            if hlt : (a - rsp).toNat < (AsmCore.leBytes64 retAddr).length then
              some (.rw ((AsmCore.leBytes64 retAddr)[(a - rsp).toNat]'hlt))
            else none }
      let hBuf : SpecsX86.Heap := ofGroundHeap
        { phys := fun a =>
            if hlt : (a - bufAddr).toNat < s.val.length then
              some (.rw (s.val[(a - bufAddr).toNat]'hlt))
            else none }
      have hdisj : hRet.Disjoint hBuf := by
        refine ⟨fun a => ?_, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
          fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h⟩
        by_cases hr : (a - rsp).toNat < 8
        · right; left
          have haEq : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have hnb : ¬ (a - bufAddr).toNat < s.val.length := by
            rw [s.property, ← haEq]; exact hdisjRet (a - rsp).toNat hr
          simp only [hBuf, ofGroundHeap, hnb, ↓reduceDIte, Option.map_none]
        · left
          have hr' : ¬ (a - rsp).toNat < (AsmCore.leBytes64 retAddr).length := by
            simpa [AsmCore.leBytes64] using hr
          simp only [hRet, ofGroundHeap, hr', ↓reduceDIte, Option.map_none]
      have hbufLen : s.val.length ≤ 2 ^ 64 := by rw [s.property]; have := p.isLt; omega
      refine ⟨SpecsX86.emp, hRet.union hBuf, ?_, ?_⟩
      · refine ⟨hRet, hBuf, hdisj, rfl, pointsTo64_holds_of_rw_map rsp retAddr, ?_⟩
        refine ⟨hBuf, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right hBuf,
          (specsHeap_union_empty_right hBuf).symm, ?_, rfl⟩
        refine ⟨SpecsX86.Heap.empty, hBuf, ?_, (specsHeap_union_empty_left hBuf).symm,
          ⟨rfl, by simp [CpuState.readReg64, regFile_get_set_ne, regFile_get_set_eq],
                by simp [CpuState.readReg64, regFile_get_set_eq]⟩,
          pointsToBytes_holds_of_rw_map bufAddr s.val hbufLen⟩
        exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
          fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩
      · have hm1_ret : hRet.Matches m1 := by
          refine rwMap_heap_matches (fun a hlt => ?_) (fun a hlt => ?_)
          · rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
            have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
            have haEq : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
            exact mkRxRwMem_rw_at testCodeBase x86CtUpperLoopBytes rsp bufAddr a p.toNat
              (by rw [← haEq]; exact hrspNoCode (a - rsp).toNat hlt8) (Or.inl hlt8)
          · have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
            have haEq : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
            have hrw0 := mkRxRwMem_rw_at testCodeBase x86CtUpperLoopBytes rsp bufAddr a p.toNat
              (by rw [← haEq]; exact hrspNoCode (a - rsp).toNat hlt8) (Or.inl hlt8)
            exact patchRwBytesOnly_read8_self hlt hrw0.1 hrw0.2
        have hm2_ret : hRet.Matches m2 := by
          refine patchRwBytesOnly_matches_of_disjoint hm1_ret fun a hlt => ?_
          simp only [hRet, ofGroundHeap]
          have hnr : ¬ (a - rsp).toNat < (AsmCore.leBytes64 retAddr).length := by
            intro hr
            have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hr
            have haEq : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
            rw [s.property, ← haEq] at hlt
            exact hdisjRet (a - rsp).toNat hlt8 hlt
          simp only [hnr, ↓reduceDIte, Option.map_none]
        have hm2_buf : hBuf.Matches m2 := by
          refine rwMap_heap_matches (fun a hlt => ?_) (fun a hlt => ?_)
          · rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree,
                patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
            have hltp : (a - bufAddr).toNat < p.toNat := by rwa [s.property] at hlt
            exact mkRxRwMem_rw_at testCodeBase x86CtUpperLoopBytes rsp bufAddr a p.toNat
              (hbufNoCode a hltp) (Or.inr hltp)
          · have hltp : (a - bufAddr).toNat < p.toNat := by rwa [s.property] at hlt
            have hrw0 := mkRxRwMem_rw_at testCodeBase x86CtUpperLoopBytes rsp bufAddr a p.toNat
              (hbufNoCode a hltp) (Or.inr hltp)
            exact patchRwBytesOnly_read8_self hlt
              (by rw [patchRwBytesOnly_perm]; exact hrw0.1)
              (by rw [patchRwBytesOnly_isLazyFree]; exact hrw0.2)
        exact specsHeap_matches_union hdisj hm2_ret hm2_buf)
    (hfiber := fun cenv bufAddr p s₁ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨_, ⟨h_ret, _, hd_ret_rest, rfl, hret_holds,
        ⟨_, h_R, hd_pre_R, rfl, ⟨_, h_buf1, hd_p_b1, rfl, ⟨rfl, _⟩, hbuf1_holds⟩, hR_holds⟩⟩, hmatches₁⟩
      rw [specsHeap_union_empty_left] at hd_pre_R hd_ret_rest hmatches₁
      have hlen1 : s₁.val.length ≤ 2 ^ 64 := by rw [s₁.property]; have := p.isLt; omega
      have hlen2 : s₂.val.length ≤ 2 ^ 64 := by rw [s₂.property]; have := p.isLt; omega
      let h_buf1_map : SpecsX86.Heap := ofGroundHeap
        ({ phys := fun a =>
            if hlt : (a - bufAddr).toNat < s₁.val.length then
              some (.rw (s₁.val[(a - bufAddr).toNat]'hlt))
            else none } : AtomSep.GroundHeap)
      have hbuf1_eq : h_buf1 = h_buf1_map := pointsToBytes_holds_iff_rw_map hlen1 hbuf1_holds
      subst hbuf1_eq
      let h_buf2 : SpecsX86.Heap := ofGroundHeap
        ({ phys := fun a =>
            if hlt : (a - bufAddr).toNat < s₂.val.length then
              some (.rw (s₂.val[(a - bufAddr).toNat]'hlt))
            else none } : AtomSep.GroundHeap)
      have hlenEq : s₂.val.length = s₁.val.length := s₂.property.trans s₁.property.symm
      have hsameDom : ∀ a, h_buf2.phys a = none ↔ h_buf1_map.phys a = none := fun a => by
        simp only [h_buf2, h_buf1_map, ofGroundHeap, hlenEq]
        split <;> simp
      have hdisj_b2_R : h_buf2.Disjoint h_R := by
        refine ⟨fun a => ?_, hd_pre_R.2.1, hd_pre_R.2.2.1, hd_pre_R.2.2.2⟩
        rcases hd_pre_R.1 a with h | h | ⟨_, h1, _⟩
        · exact Or.inl ((hsameDom a).mpr h)
        · exact Or.inr (Or.inl h)
        · simp only [h_buf1_map, ofGroundHeap] at h1
          split at h1 <;> simp [ofGroundCell] at h1
      have hdisj_ret_b2R : h_ret.Disjoint (h_buf2.union h_R) := by
        refine ⟨fun a => ?_, hd_ret_rest.2.1, hd_ret_rest.2.2.1, hd_ret_rest.2.2.2⟩
        rcases hd_ret_rest.1 a with h | h | ⟨b, hr, hub⟩
        · exact Or.inl h
        · right; left
          simp only [SpecsX86.Heap.union] at h ⊢
          cases hb1 : h_buf1_map.phys a with
          | none =>
            rw [(hsameDom a).mpr hb1]; rw [hb1] at h; exact h
          | some _ => rw [hb1] at h; cases h
        · right; right
          simp only [SpecsX86.Heap.union] at hub ⊢
          cases hb1 : h_buf1_map.phys a with
          | none =>
            rw [(hsameDom a).mpr hb1]; rw [hb1] at hub; exact ⟨b, hr, hub⟩
          | some c =>
            rw [hb1] at hub; cases hub
            simp only [h_buf1_map, ofGroundHeap] at hb1
            split at hb1 <;> simp [ofGroundCell] at hb1
      have hm_ret : h_ret.Matches s0₁.mem := by
        have h1 := AtomSep.GroundHeap.matches_union_left (toGroundHeap_disjoint hd_ret_rest)
          (by rw [← toGroundHeap_union]; exact toGroundHeap_matches hmatches₁)
        simpa [ofGroundHeap_toGroundHeap] using ofGroundHeap_matches h1
      have hm_rest : (h_buf1_map.union h_R).Matches s0₁.mem := by
        have h1 := AtomSep.GroundHeap.matches_union_right (toGroundHeap_disjoint hd_ret_rest)
          (by rw [← toGroundHeap_union]; exact toGroundHeap_matches hmatches₁)
        simpa [ofGroundHeap_toGroundHeap] using ofGroundHeap_matches h1
      have hm_b1 : h_buf1_map.Matches s0₁.mem := by
        have h1 := AtomSep.GroundHeap.matches_union_left (toGroundHeap_disjoint hd_pre_R)
          (by rw [← toGroundHeap_union]; exact toGroundHeap_matches hm_rest)
        simpa [ofGroundHeap_toGroundHeap] using ofGroundHeap_matches h1
      have hm_R : h_R.Matches s0₁.mem := by
        have h1 := AtomSep.GroundHeap.matches_union_right (toGroundHeap_disjoint hd_pre_R)
          (by rw [← toGroundHeap_union]; exact toGroundHeap_matches hm_rest)
        simpa [ofGroundHeap_toGroundHeap] using ofGroundHeap_matches h1
      have hrw_b1 : ∀ a, (a - bufAddr).toNat < s₂.val.length →
          s0₁.mem.perm a = some Perm.rw ∧ s0₁.mem.isLazyFree a = false := by
        intro a hlt
        have hlt1 : (a - bufAddr).toNat < s₁.val.length := hlenEq ▸ hlt
        have hc := hm_b1.1 a (.rw (s₁.val[(a - bufAddr).toNat]'hlt1))
          (by simp only [h_buf1_map, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some, ofGroundCell])
        have hlf : s0₁.mem.isLazyFree a = false := by
          have hmr := hc.2.2
          simp only [AsmCore.Mem.metaReadable] at hmr
          simp only [AsmCore.Mem.isLazyFree]
          cases hcell : s0₁.mem.cells a with
          | none => rfl
          | some q =>
            cases q with
            | mk om _ =>
              cases om with
              | none => rfl
              | some pv =>
                cases pv with
                | mk pm v =>
                  simp only [hcell] at hmr
                  cases hv : v.lazyFree with
                  | false => exact hv
                  | true =>
                    change (!v.lazyFree) = true at hmr
                    simp [hv] at hmr
        exact ⟨hc.2.1, hlf⟩
      have hm2_ret : h_ret.Matches (patchRwBytesOnly s0₁.mem bufAddr s₂.val) := by
        refine patchRwBytesOnly_matches_of_disjoint hm_ret fun a hlt => ?_
        have hlt1 : (a - bufAddr).toNat < s₁.val.length := hlenEq ▸ hlt
        rcases hd_ret_rest.1 a with h | h | ⟨_, _, hub⟩
        · exact h
        · simp only [SpecsX86.Heap.union, h_buf1_map, ofGroundHeap, hlt1, ↓reduceDIte,
            Option.map_some, ofGroundCell] at h
          cases h
        · simp only [SpecsX86.Heap.union, h_buf1_map, ofGroundHeap, hlt1, ↓reduceDIte,
            Option.map_some, ofGroundCell] at hub
          cases hub
      have hm2_R : h_R.Matches (patchRwBytesOnly s0₁.mem bufAddr s₂.val) := by
        refine patchRwBytesOnly_matches_of_disjoint hm_R fun a hlt => ?_
        have hlt1 : (a - bufAddr).toNat < s₁.val.length := hlenEq ▸ hlt
        rcases hd_pre_R.1 a with h | h | ⟨_, h1, _⟩
        · simp only [h_buf1_map, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some] at h
          cases h
        · exact h
        · simp only [h_buf1_map, ofGroundHeap, hlt1, ↓reduceDIte, Option.map_some, ofGroundCell] at h1
          cases h1
      have hm2_b2 : h_buf2.Matches (patchRwBytesOnly s0₁.mem bufAddr s₂.val) :=
        rwMap_heap_matches
          (fun a hlt => by
            rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
            exact hrw_b1 a hlt)
          (fun a hlt => patchRwBytesOnly_read8_self hlt (hrw_b1 a hlt).1 (hrw_b1 a hlt).2)
      refine ⟨R₁, h_ret.union (h_buf2.union h_R), ?_, ?_⟩
      · refine ⟨h_ret, h_buf2.union h_R, hdisj_ret_b2R, rfl, hret_holds,
          ⟨h_buf2, h_R, hdisj_b2_R, rfl,
            ⟨SpecsX86.Heap.empty, h_buf2,
              ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
               fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩,
              (specsHeap_union_empty_left h_buf2).symm,
              ⟨rfl, by simp [CpuState.readReg64, regFile_get_set_ne, regFile_get_set_eq],
                    by simp [CpuState.readReg64, regFile_get_set_eq]⟩,
              pointsToBytes_holds_of_rw_map bufAddr s₂.val hlen2⟩,
            hR_holds⟩⟩
      · exact specsHeap_matches_union hdisj_ret_b2R hm2_ret
          (specsHeap_matches_union hdisj_b2_R hm2_b2 hm2_R))

/-- **Inhabited end-to-end constant-time functional correctness on concrete `x86_ct_upper_loop`:**
    proves `SpecsX86.ComputesCT .classicCt .noSyscalls` on the exact 39-byte / 15-instruction
    machine code `x86CtUpperLoopBytes` with **zero** `hTrace` hypotheses and **zero** `sorry`. -/
theorem x86_ct_upper_loop_computesCt :
    ComputesCT .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase x86CtUpperLoopBytes) testCodeBase
      ctUpperFn ctUpperEnc := by
  refine computesCt_noSyscalls_of_reachesEff_classicCt
    (CodeBytesLoaded testCodeBase x86CtUpperLoopBytes) testCodeBase
    ctUpperFn ctUpperEnc
    (frozenDom := fun a => decide ((a - testCodeBase).toNat < x86CtUpperLoopBytes.length))
    (ctx := X86.codeAt testCodeBase x86CtUpperLoopBytes)
    ctUpperEnc_total (fun _ h => h)
    (fun _ hcode => codeBytesLoaded_frozenDom hcode)
    (fun _ hcode => codeBytesLoaded_memPool_to_codeAt (by decide) hcode)
    (fun cenv bufAddr p _ => ?_)
  refine ⟨x86CtUpperEffTrace testCodeBase bufAddr cenv.rsp p.toNat, fun s s0 h_pre hentry hpre => ?_⟩
  rcases hpre with ⟨h_p, h_b, hd_pb, rfl, ⟨rfl, hrdi, hrsi⟩, hb_holds⟩
  rw [specsHeap_union_empty_left]
  have hlen : s.val.length < 2 ^ 64 := by rw [s.property]; have := p.isLt; omega
  have hlenLe : s.val.length ≤ 2 ^ 64 := Nat.le_of_lt hlen
  have hrsp : (X86Regs.ofState s0).readReg64 .rsp = cenv.rsp := congrArg CallEnv.rsp hentry.2.1
  have hrsi' : (X86Regs.ofState s0).readReg64 .rsi = BitVec.ofNat 64 s.val.length := by
    have h1 : s0.readReg64 .rsi = p.zeroExtend 64 := hrsi
    rw [s.property]
    simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64, BitVec.zeroExtend] using h1
  have hreach := x86CtUpperLoop_reachesEff testCodeBase cenv.rsp cenv.retAddr bufAddr
    s.val (X86Regs.ofState s0) hrdi hrsi' hrsp hlen
  rw [s.property] at hreach
  refine ⟨X86.ptsTo bufAddr .full s.val,
    fun pc' rb' =>
      pc' = cenv.retAddr ∧
      rb'.readReg64 .rsp = cenv.rsp + 8#64 ∧
      rb'.readReg64 .rbx = (X86Regs.ofState s0).readReg64 .rbx ∧
      rb'.readReg64 .rbp = (X86Regs.ofState s0).readReg64 .rbp ∧
      rb'.readReg64 .r12 = (X86Regs.ofState s0).readReg64 .r12 ∧
      rb'.readReg64 .r13 = (X86Regs.ofState s0).readReg64 .r13 ∧
      rb'.readReg64 .r14 = (X86Regs.ofState s0).readReg64 .r14 ∧
      rb'.readReg64 .r15 = (X86Regs.ofState s0).readReg64 .r15 ∧
      rb'.rflags.df = (X86Regs.ofState s0).rflags.df ∧
      rb'.mxcsr = (X86Regs.ofState s0).mxcsr,
    fun _ _ => X86.ptsTo bufAddr .full (asciiUpperBytes s.val),
    fun _ _ => inferInstance,
    groundHoldsExact_pointsToBytes hlenLe hb_holds,
    hreach,
    fun sf h_post _ hPreg _ _ hAt => ?_⟩
  rcases hPreg with ⟨hrip, hrsp', hrbx, hrbp, hr12, hr13, hr14, hr15, hdf, hmx⟩
  obtain ⟨hspec, hsub, hholds⟩ :=
    groundHoldsAt_to_pointsToBytes (by simpa [asciiUpperBytes_length] using hlenLe) hAt
  have hsysv := hentry.1
  refine ⟨hrip, ⟨by rw [hrsp']; exact congrArg (· + 8#64) hrsp.symm, hrbx, hrbp, hr12, hr13, hr14, hr15,
    by rw [hdf]; exact hsysv.2.2.2.1,
    by rw [hmx]; rfl,
    by rw [hmx]; exact hsysv.2.2.2.2⟩,
    hspec, hsub, hholds⟩

/-! ## 4. Positive Witness: Operand-Precise `.nonDit` (`shl secret_limb, public_cl`) -/

/-- `mov rax, rdi; shl rax, cl; ret` (`48 89 F8 48 D3 E0 C3`): shifts a **secret** 64-bit limb
    (`rdi`) by a **public** shift count (`rcx`/`cl`). Under `.classicCt`, `shl rax, cl` emits
    `.nonDit [(cl).zeroExtend 64]` (public only), so it satisfies strict `ComputesCT`. -/
def shlPublicClBytes : List (BitVec 8) :=
  [0x48#8, 0x89#8, 0xF8#8, 0x48#8, 0xD3#8, 0xE0#8, 0xC3#8]

theorem decode_shlPublicCl_0 :
    X86.decode (shlPublicClBytes.take 3) = some (.mov .Q64 (.reg .rax) (.reg .rdi), 3) := by
  decide +kernel

theorem decode_shlPublicCl_1 :
    X86.decode ((shlPublicClBytes.drop 3).take 3) = some (.shift .shl .Q64 (.reg .rax) .cl, 3) := by
  decide +kernel

theorem decode_shlPublicCl_2 :
    X86.decode ((shlPublicClBytes.drop 6).take 1) = some (.ret 0#16, 1) := by
  decide +kernel

/-- Encoding with public shift-count register `rcx` and secret limb `rdi`, returning `rax`. -/
def shlPublicClEnc :
    FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun rsp _ _ =>
    rsp.toNat + 8 ≤ X86_USER_VA_LIMIT.toNat ∧
    (∀ i, i < 8 → ¬ ((rsp + BitVec.ofNat 64 i) - testCodeBase).toNat < shlPublicClBytes.length)
  pre := fun _ p s s0 =>
    ⌜s0.readReg64 .rcx = p ∧ s0.readReg64 .rdi = s⌝
  post := fun _ _ _ out _ sf =>
    ⌜sf.readReg64 .rax = out⌝

private theorem shlPublicClEnc_total :
    shlPublicClEnc.TotalOnSecrets .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase shlPublicClBytes) testCodeBase := by
  have hcodeLen : shlPublicClBytes.length = 7 := rfl
  refine totalOnSecrets_of_patchRw
    (hcode_patch := fun _ _ hc => patchRwBytesOnlyList_codeBytesLoaded hc)
    (mkLayout := fun _ => (testRsp, ()))
    (hlayout_ok := fun _ => by
      refine ⟨by decide, by decide, fun i hi => ?_⟩
      have hsub : ((testRsp + BitVec.ofNat 64 i) - testCodeBase).toNat = 0x100008 + i := by
        have h1 : (testRsp + BitVec.ofNat 64 i) - testCodeBase = 0x100008#64 + BitVec.ofNat 64 i := by
          rw [BitVec.sub_eq_add_neg, BitVec.add_comm testRsp, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.add_comm]; rfl
        have h0 : (0x100008#64 : BitVec 64).toNat = 0x100008 := by decide
        rw [h1, BitVec.toNat_add, h0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub, hcodeLen]; omega)
    (baseMem := fun rsp _ _ => mkRxRwMem testCodeBase shlPublicClBytes rsp 0#64 0)
    (baseOs := fun _ _ _ => {})
    (baseFs := fun _ _ _ => 0#64)
    (baseGs := fun _ _ _ => 0#64)
    (mkRegs := fun cenv _ p s => ((RegFile.empty.set .rsp cenv.rsp).set .rcx p).set .rdi s)
    (mkXmms := fun _ _ _ _ => XmmRegFile.empty)
    (mkPatches := fun _ _ _ => [])
    (hbase_wf := fun rsp _ _ _ hvl =>
      ⟨mkRxRwMem_userVa testCodeBase shlPublicClBytes rsp 0#64 0 (by decide) hvl.1 (by decide),
       by decide, by decide, rfl, rfl, rfl,
       mkRxRwMem_codeLoaded testCodeBase shlPublicClBytes rsp 0#64 0 (by decide),
       fun i hi => mkRxRwMem_rw_at testCodeBase shlPublicClBytes rsp 0#64
         (rsp + BitVec.ofNat 64 i) 0 (hvl.2 i hi) (Or.inl (by
           have h : (rsp + BitVec.ofNat 64 i) - rsp = BitVec.ofNat 64 i := by
             rw [BitVec.add_comm, BitVec.add_sub_cancel]
           rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi))⟩)
    (hmkRegs_rsp := fun _ _ _ _ => rfl)
    (hpatches_disj_ret := fun _ _ _ _ _ _ _ hm => by cases hm)
    (hbase_pre := fun rsp _ p retAddr _ s _ hvl _ => by
      let m0 := mkRxRwMem testCodeBase shlPublicClBytes rsp 0#64 0
      let hRet : SpecsX86.Heap := ofGroundHeap
        { phys := fun a =>
            if hlt : (a - rsp).toNat < (AsmCore.leBytes64 retAddr).length then
              some (.rw ((AsmCore.leBytes64 retAddr)[(a - rsp).toNat]'hlt))
            else none }
      refine ⟨SpecsX86.emp, hRet, ?_, ?_⟩
      · refine ⟨hRet, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right hRet,
          (specsHeap_union_empty_right hRet).symm, pointsTo64_holds_of_rw_map rsp retAddr,
          ⟨SpecsX86.Heap.empty, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right _, rfl,
            ⟨rfl, by simp [CpuState.readReg64, regFile_get_set_ne, regFile_get_set_eq],
                  by simp [CpuState.readReg64, regFile_get_set_eq]⟩, rfl⟩⟩
      · simp only [patchRwBytesOnlyList, List.foldl_cons, List.foldl_nil]
        refine rwMap_heap_matches (fun a hlt => ?_) (fun a hlt => ?_)
        · rw [patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
          have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
          have haEq : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          exact mkRxRwMem_rw_at testCodeBase shlPublicClBytes rsp 0#64 a 0
            (by rw [← haEq]; exact hvl.2 (a - rsp).toNat hlt8) (Or.inl hlt8)
        · have hlt8 : (a - rsp).toNat < 8 := by simpa [AsmCore.leBytes64] using hlt
          have haEq : rsp + BitVec.ofNat 64 (a - rsp).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have hrw0 := mkRxRwMem_rw_at testCodeBase shlPublicClBytes rsp 0#64 a 0
            (by rw [← haEq]; exact hvl.2 (a - rsp).toNat hlt8) (Or.inl hlt8)
          exact patchRwBytesOnly_read8_self hlt hrw0.1 hrw0.2)
    (hfiber := fun cenv _ p _ R₁ s0₁ s₂ _ _ hsat₁ => by
      rcases hsat₁ with ⟨_, ⟨h_ret, _, hd1, rfl, hretH, ⟨_, h_R, hd2, rfl, ⟨rfl, _⟩, hRH⟩⟩, hm₁⟩
      rw [specsHeap_union_empty_left] at hd1 hm₁
      refine ⟨R₁, h_ret.union h_R, ?_, hm₁⟩
      exact ⟨h_ret, h_R, hd1, rfl, hretH,
        ⟨SpecsX86.Heap.empty, h_R,
          ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
           fun _ _ _ _ h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩,
          (specsHeap_union_empty_left h_R).symm,
          ⟨rfl, by simp [CpuState.readReg64, regFile_get_set_ne, regFile_get_set_eq],
                by simp [CpuState.readReg64, regFile_get_set_eq]⟩, hRH⟩⟩)

/-- **Positive operand-precise `.nonDit` witness:** `mov rax, rdi; shl rax, cl; ret` satisfies
    inhabited `SpecsX86.ComputesCT .classicCt .noSyscalls` when shifting a secret limb (`rdi`) by
    a public shift count (`cl`). -/
theorem shl_secret_limb_public_cl_computesCt :
    ComputesCT .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase shlPublicClBytes) testCodeBase
      (fun (p s : BitVec 64) => s <<< ((p.truncate 8).toNat &&& 63)) shlPublicClEnc := by
  refine computesCt_noSyscalls_of_reachesEff_classicCt
    (CodeBytesLoaded testCodeBase shlPublicClBytes) testCodeBase
    (fun (p s : BitVec 64) => s <<< ((p.truncate 8).toNat &&& 63)) shlPublicClEnc
    (frozenDom := fun a => decide ((a - testCodeBase).toNat < shlPublicClBytes.length))
    (ctx := X86.codeAt testCodeBase shlPublicClBytes)
    shlPublicClEnc_total (fun _ h => h)
    (fun _ hcode => codeBytesLoaded_frozenDom hcode)
    (fun _ hcode => codeBytesLoaded_memPool_to_codeAt (by decide) hcode)
    (fun cenv _ p _ => ?_)
  let clWord : BitVec 64 := (p.truncate 8).zeroExtend 64
  refine ⟨[.pc testCodeBase, .pc (testCodeBase + 3#64), .nonDit [clWord],
      .pc (testCodeBase + 6#64), .memRead cenv.rsp 8],
    fun s s0 h_pre hentry hpre => ?_⟩
  rcases hpre with ⟨rfl, hrcx, hrdi⟩
  let rb0 := X86Regs.ofState s0
  have hrsp : rb0.readReg64 .rsp = cenv.rsp := congrArg CallEnv.rsp hentry.2.1
  let cnt : Nat := (p.truncate 8).toNat &&& 63
  let resVal : BitVec 64 := s <<< cnt
  -- Step 1: `mov rax, rdi` (3B)
  have hstep1 := X86.ReachesEff.step_pure_det_ct
    (prog := Program.noSyscalls) (onExit := fun _ _ => False)
    (pc := testCodeBase) (nextPc := testCodeBase + 3#64)
    (bs := shlPublicClBytes.take 3) (inst := .mov .Q64 (.reg .rax) (.reg .rdi))
    (rb := rb0) (rb' := rb0.writeReg64 .rax s)
    (ct := []) (ctDelta := [.pc testCodeBase])
    rfl (by decide) (by decide) decode_shlPublicCl_0 (fun st hRun hRip hRb => by
      have hregs : st.regs = rb0.regs := congrArg X86Regs.regs hRb
      have hxmms : st.xmms = rb0.xmms := congrArg X86Regs.xmms hRb
      have hfl : st.rflags = rb0.rflags := congrArg X86Regs.rflags hRb
      have hmx : st.mxcsr = rb0.mxcsr := congrArg X86Regs.mxcsr hRb
      have hvh : st.vecHi = rb0.vecHi := congrArg X86Regs.vecHi hRb
      have hrdi0 : rb0.regs.get .rdi = s := hrdi
      have htake3 : (shlPublicClBytes.take 3).length = 3 := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      all_goals
        dsimp only [X86.execInstPure, X86.execInstWithSvc,
          X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.readOperand,
          X86.CpuState.readRegSize, CpuState.readReg64, htake3, hrdi0, X86.writeRmOperand,
          X86.CpuState.writeRegSize, hRun, hRip, hregs, hxmms, hfl, hmx, hvh, EvalResult.pure,
          CpuState.setRip, CpuState.writeReg64, X86Regs.ofState, X86Regs.writeReg64, RFlagsMask.none,
          X86.rmWriteEff,
          AsmCore.ctTrace?, AsmCore.ctEffect?])
  -- Step 2: `shl rax, cl` (3B, emits `.nonDit [clWord]`)
  let rb1 := rb0.writeReg64 .rax s
  let dummyS : X86.State :=
    { regs := rb1.regs, xmms := rb1.xmms, vecHi := rb1.vecHi, rip := testCodeBase + 3#64,
      rflags := rb1.rflags, mxcsr := rb1.mxcsr, fsBase := 0#64, gsBase := 0#64,
      mem := AsmCore.Mem.empty, status := .Running, os := {} }
  let res2 := X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 dummyS
  have hcl1 : rb1.readReg8 .cl = p.truncate 8 := by
    have h1 : rb1.readReg64 .rcx = p := (regFile_get_set_ne _ _ (by decide)).trans hrcx
    simp only [X86Regs.readReg8, Reg8.toReg64, Reg8.isHigh, Bool.false_eq_true, ↓reduceIte]
    change (rb1.readReg64 .rcx).extractLsb' 0 8 = p.truncate 8
    rw [h1]
    ext i hi
    simp [BitVec.getElem_extractLsb', BitVec.getElem_setWidth]
  have hstep2 := X86.ReachesEff.step_pure_ct
    (prog := Program.noSyscalls) (onExit := fun _ _ => False)
    (pc := testCodeBase + 3#64) (nextPc := testCodeBase + 6#64)
    (bs := (shlPublicClBytes.drop 3).take 3) (inst := .shift .shl .Q64 (.reg .rax) .cl)
    (rb := rb1) (rb' := X86Regs.ofState res2.state)
    (ug := 0#16) (uf := res2.undefFlags)
    (ct := [] ++ [.pc testCodeBase]) (ctDelta := [.pc (testCodeBase + 3#64), .nonDit [clWord]])
    rfl (by decide) (by decide) decode_shlPublicCl_1 (fun st hRun hRip hRb => by
      have hregs : st.regs = rb1.regs := by rw [← hRb]; rfl
      have hxmms : st.xmms = rb1.xmms := by rw [← hRb]; rfl
      have hfl : st.rflags = rb1.rflags := by rw [← hRb]; rfl
      have hmx : st.mxcsr = rb1.mxcsr := by rw [← hRb]; rfl
      have hvh : st.vecHi = rb1.vecHi := by rw [← hRb]; rfl
      have hclS : st.readReg8 .cl = p.truncate 8 := by
        simpa [X86Regs.readReg8, CpuState.readReg8, hregs] using hcl1
      have hraxS : st.readReg64 .rax = s := by
        simp [CpuState.readReg64, hregs, rb1, X86Regs.writeReg64, regFile_get_set_eq]
      have hpc6 : testCodeBase + 3#64 + 3#64 = testCodeBase + 6#64 := by rw [BitVec.add_assoc]; rfl
      have hcntLt : cnt < 64 := by
        dsimp only [cnt]; exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
      have hq64 : (OpSize.Q64 == OpSize.Q64) = true := rfl
      have hnotRcl : (ShiftOp.shl == ShiftOp.rcl) = false := rfl
      have hnotRcr : (ShiftOp.shl == ShiftOp.rcr) = false := rfl
      have htake3 : ((shlPublicClBytes.drop 3).take 3).length = 3 := rfl
      by_cases hcz : cnt = 0
      · have hcz' : ((p.truncate 8).toNat &&& 63 == 0) = true := beq_iff_eq.mpr hcz
        have hdRax : dummyS.readReg64 .rax = s := by
          simp [dummyS, CpuState.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_eq]
        have heqS : X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st =
            EvalResult.pure ((st.writeReg64 .rax s).setRip (testCodeBase + 6#64)) := by
          dsimp only [X86.execInstPure, X86.execInstWithSvc]
          simp only [X86.evalShift, X86.readRmOperand,
            X86.CpuState.readRegSize, X86.readShiftCount, hclS, hq64, ↓reduceIte, hcz',
            hraxS, X86.writeRmOperand, X86.CpuState.writeRegSize, CpuState.writeReg64,
            CpuState.setRip, hRip, hpc6]
        have heqD : res2 = EvalResult.pure ((dummyS.writeReg64 .rax s).setRip (testCodeBase + 6#64)) := by
          dsimp only [res2, X86.execInstPure, X86.execInstWithSvc]
          simp only [X86.evalShift, X86.readRmOperand,
            X86.CpuState.readRegSize, X86.readShiftCount,
            show dummyS.readReg8 .cl = p.truncate 8 from hcl1, hq64, ↓reduceIte, hcz',
            hdRax, X86.writeRmOperand, X86.CpuState.writeRegSize, CpuState.writeReg64,
            CpuState.setRip, dummyS, hpc6]
        refine ⟨by rw [htake3, heqS]; exact hRun, by rw [htake3, heqS]; rfl,
          by rw [htake3, heqS, heqD]; exact X86Regs.ext (by simp [EvalResult.pure, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState, hregs, dummyS]) hxmms hfl hmx hvh,
          by rw [htake3, heqS]; rfl, by rw [htake3, heqS]; rfl, by rw [htake3, heqS]; rfl,
          by rw [htake3, heqS]; rfl, by rw [htake3, heqS]; rfl, by rw [htake3, heqS, heqD]; rfl,
          fun _ _ => ?_⟩
        dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.shiftCntVals,
          X86.rmRmwEff, hclS, clWord, hnotRcl, hnotRcr, AsmCore.ctTrace?, AsmCore.ctEffect?]
      · have hneB : (((p.truncate 8).toNat &&& 63) == 0) = false := beq_eq_false_iff_ne.mpr hcz
        have hresEq :
            (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).state.status = .Running ∧
            (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).state.rip = testCodeBase + 6#64 ∧
            X86Regs.ofState (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).state =
              X86Regs.ofState res2.state ∧
            (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).state.mem = st.mem ∧
            (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).state.fsBase = st.fsBase ∧
            (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).state.gsBase = st.gsBase ∧
            (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).state.os = st.os ∧
            (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).undefGpr = 0#16 ∧
            (X86.execInstPure (.shift .shl .Q64 (.reg .rax) .cl) 3 st).undefFlags = res2.undefFlags := by
          dsimp only [res2, X86.execInstPure, X86.execInstWithSvc]
          simp only [X86.evalShift, X86.readRmOperand,
            X86.CpuState.readRegSize, X86.readShiftCount, hclS,
            show dummyS.readReg8 .cl = p.truncate 8 from hcl1, hq64, ↓reduceIte,
            hneB, Bool.false_eq_true, X86.OpSize.bits,
            show st.readReg64 .rax = s from hraxS,
            show dummyS.readReg64 .rax = s by simp [dummyS, CpuState.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_eq],
            X86.writeRmOperand, X86.CpuState.writeRegSize, hfl, hRip, hpc6,
            CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64, X86Regs.ofState,
            hRun, hregs, hxmms, hmx, hvh, dummyS, and_self]
        rw [htake3]
        refine ⟨hresEq.1, hresEq.2.1, hresEq.2.2.1, hresEq.2.2.2.1, hresEq.2.2.2.2.1,
          hresEq.2.2.2.2.2.1, hresEq.2.2.2.2.2.2.1, hresEq.2.2.2.2.2.2.2.1,
          hresEq.2.2.2.2.2.2.2.2, fun _ _ => ?_⟩
        dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase]
        simp [X86.shiftCntVals,
          X86.rmRmwEff, hclS, clWord, hnotRcl, hnotRcr, AsmCore.ctTrace?, AsmCore.ctEffect?])
  have hres2Props :
      (X86Regs.ofState res2.state).readReg64 .rax = resVal ∧
      (X86Regs.ofState res2.state).readReg64 .rsp = cenv.rsp ∧
      (X86Regs.ofState res2.state).readReg64 .rbx = rb0.readReg64 .rbx ∧
      (X86Regs.ofState res2.state).readReg64 .rbp = rb0.readReg64 .rbp ∧
      (X86Regs.ofState res2.state).readReg64 .r12 = rb0.readReg64 .r12 ∧
      (X86Regs.ofState res2.state).readReg64 .r13 = rb0.readReg64 .r13 ∧
      (X86Regs.ofState res2.state).readReg64 .r14 = rb0.readReg64 .r14 ∧
      (X86Regs.ofState res2.state).readReg64 .r15 = rb0.readReg64 .r15 ∧
      (X86Regs.ofState res2.state).rflags.df = rb0.rflags.df ∧
      (X86Regs.ofState res2.state).mxcsr = rb0.mxcsr := by
    have hcntLt : cnt < 64 := by
      dsimp only [cnt]; exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
    have hq64 : (OpSize.Q64 == OpSize.Q64) = true := rfl
    by_cases hcz : cnt = 0
    · have hzero : resVal = s := by simp [resVal, hcz]
      have hcz' : ((p.truncate 8).toNat &&& 63 == 0) = true := beq_iff_eq.mpr hcz
      have hdRax : dummyS.readReg64 .rax = s := by
        simp [dummyS, CpuState.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_eq]
      have hpc6 : testCodeBase + 3#64 + 3#64 = testCodeBase + 6#64 := by rw [BitVec.add_assoc]; rfl
      have heqD : res2.state = (dummyS.writeReg64 .rax s).setRip (testCodeBase + 6#64) := by
        dsimp only [res2, X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalShift, X86.readRmOperand,
          X86.CpuState.readRegSize, X86.readShiftCount,
          show dummyS.readReg8 .cl = p.truncate 8 from hcl1, hq64, ↓reduceIte, hcz',
          hdRax, X86.writeRmOperand, X86.CpuState.writeRegSize, CpuState.writeReg64,
          CpuState.setRip, dummyS, hpc6, EvalResult.pure]
      rw [heqD, hzero]
      exact ⟨by simp [dummyS, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState,
          X86Regs.readReg64, regFile_get_set_eq],
        by simpa [dummyS, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState,
          X86Regs.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_ne] using hrsp,
        by simp [dummyS, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState,
          X86Regs.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [dummyS, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState,
          X86Regs.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [dummyS, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState,
          X86Regs.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [dummyS, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState,
          X86Regs.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [dummyS, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState,
          X86Regs.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [dummyS, CpuState.setRip, CpuState.writeReg64, X86Regs.ofState,
          X86Regs.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_ne],
        rfl, rfl⟩
    · have hneB : (((p.truncate 8).toNat &&& 63) == 0) = false := beq_eq_false_iff_ne.mpr hcz
      have hnotge : ¬ ((p.truncate 8).toNat &&& 63 ≥ 64) := Nat.not_le.mpr hcntLt
      have hdRax : dummyS.readReg64 .rax = s := by
        simp [dummyS, CpuState.readReg64, rb1, X86Regs.writeReg64, regFile_get_set_eq]
      have hsh : (s <<< ((p.truncate 8).toNat &&& 63)) &&& X86.opSizeMask .Q64 = resVal :=
        and_opSizeMask_Q64 _
      dsimp only [res2, X86.execInstPure, X86.execInstWithSvc]
      simp only [X86.evalShift, X86.readRmOperand,
        X86.CpuState.readRegSize, X86.readShiftCount,
        show dummyS.readReg8 .cl = p.truncate 8 from hcl1, hq64, ↓reduceIte,
        hneB, Bool.false_eq_true, X86.OpSize.bits, hnotge, hdRax, hsh,
        X86.writeRmOperand, X86.CpuState.writeRegSize, CpuState.setRip, CpuState.setRFlags,
        CpuState.writeReg64, X86Regs.ofState, X86Regs.readReg64, dummyS]
      exact ⟨regFile_get_set_eq _ .rax _,
        by simpa [rb1, X86Regs.writeReg64, X86Regs.readReg64, regFile_get_set_ne] using hrsp,
        by simp [rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [rb1, X86Regs.writeReg64, regFile_get_set_ne],
        by simp [rb1, X86Regs.writeReg64, regFile_get_set_ne],
        rfl, rfl⟩
  have hfull :
      X86.ReachesEff Program.noSyscalls (fun _ _ => False) testCodeBase
        (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes)
          (X86.sepConj (X86.regsOwn rb0)
            (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
              (X86.sepConj X86.emp
                (X86.sepConj X86.ctUnboundedCtx (X86.ctTraceOwn []))))))
        (fun pc' =>
          X86.sepExists fun rb' : X86Regs =>
            X86.sepConj
              (X86.pure (pc' = cenv.retAddr ∧
                rb'.readReg64 .rax = resVal ∧
                rb'.readReg64 .rsp = cenv.rsp + 8#64 ∧
                rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
                rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
                rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
                rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
                rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
                rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
                rb'.rflags.df = rb0.rflags.df ∧
                rb'.mxcsr = rb0.mxcsr))
              (X86.sepConj (X86.regsOwn rb')
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                  (X86.sepConj X86.emp
                    (X86.ctTraceOwn [.pc testCodeBase, .pc (testCodeBase + 3#64), .nonDit [clWord],
                      .pc (testCodeBase + 6#64), .memRead cenv.rsp 8]))))) := by
    have hs1F := X86.ReachesEff.frame
      (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes) (X86.retSlot cenv.rsp cenv.retAddr)) hstep1
    refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre ?_ hs1F) fun pc1 => ?_
    · refine X86.Entails.trans
        (X86.sepConj_mono (codeAt_extract_slice 0 3 (by decide) (by decide)) X86.Entails.rfl) ?_
      have h0 : testCodeBase + BitVec.ofNat 64 0 = testCodeBase := BitVec.add_zero _
      rw [h0]
      sep_perm
    · refine X86.ReachesEff.mono_pre (by sep_perm) ?_
      refine X86.ReachesEff.pure_left fun hpc1 => ?_
      subst hpc1
      have hs2F := X86.ReachesEff.frame
        (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes) (X86.retSlot cenv.rsp cenv.retAddr)) hstep2
      refine X86.ReachesEff.trans (X86.ReachesEff.mono_pre ?_ hs2F) fun pc2 => ?_
      · refine X86.Entails.trans (by sep_perm :
          X86.Entails
            (X86.sepConj (X86.regsOwn rb1)
              (X86.sepConj X86.ctUnboundedCtx
                (X86.sepConj (X86.ctTraceOwn ([] ++ [.pc testCodeBase]))
                  (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes) (X86.retSlot cenv.rsp cenv.retAddr)))))
            (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes)
              (X86.sepConj (X86.regsOwn rb1)
                (X86.sepConj X86.ctUnboundedCtx
                  (X86.sepConj (X86.ctTraceOwn ([] ++ [.pc testCodeBase]))
                    (X86.retSlot cenv.rsp cenv.retAddr)))))) ?_
        refine X86.Entails.trans
          (X86.sepConj_mono (codeAt_extract_slice 3 3 (by decide) (by decide)) X86.Entails.rfl) ?_
        sep_perm
      · refine X86.ReachesEff.mono_pre (by sep_perm) ?_
        refine X86.ReachesEff.pure_left fun hpc2 => ?_
        subst hpc2
        refine X86.ReachesEff.mono_pre (by sep_perm :
          X86.Entails
            (X86.sepConj
              (X86.sepExists fun rbFinal : X86Regs =>
                X86.sepConj (X86.pure (X86Regs.agreeExcept 0#16 res2.undefFlags (X86Regs.ofState res2.state) rbFinal))
                  (X86.regsOwn rbFinal))
              (X86.sepConj X86.ctUnboundedCtx
                (X86.sepConj
                  (X86.ctTraceOwn (([] ++ [.pc testCodeBase]) ++ [.pc (testCodeBase + 3#64), .nonDit [clWord]]))
                  (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes) (X86.retSlot cenv.rsp cenv.retAddr)))))
            (X86.sepConj
              (X86.sepExists fun rbFinal : X86Regs =>
                X86.sepConj (X86.pure (X86Regs.agreeExcept 0#16 res2.undefFlags (X86Regs.ofState res2.state) rbFinal))
                  (X86.regsOwn rbFinal))
              (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes)
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                  (X86.sepConj X86.ctUnboundedCtx
                    (X86.ctTraceOwn (([] ++ [.pc testCodeBase]) ++ [.pc (testCodeBase + 3#64), .nonDit [clWord]]))))))) ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.ReachesEff.exists_left fun rb2 => ?_
        refine X86.ReachesEff.mono_pre (by sep_perm) ?_
        refine X86.ReachesEff.pure_left fun hag2 => ?_
        refine X86.ReachesEff.mono_pre (by sep_perm :
          X86.Entails
            (X86.sepConj (X86.regsOwn rb2)
              (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes)
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                  (X86.sepConj X86.ctUnboundedCtx
                    (X86.ctTraceOwn (([] ++ [.pc testCodeBase]) ++ [.pc (testCodeBase + 3#64), .nonDit [clWord]]))))))
            (X86.sepConj (X86.codeAt testCodeBase shlPublicClBytes)
              (X86.sepConj (X86.regsOwn rb2)
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                  (X86.sepConj X86.ctUnboundedCtx
                    (X86.ctTraceOwn (([] ++ [.pc testCodeBase]) ++ [.pc (testCodeBase + 3#64), .nonDit [clWord]]))))))) ?_
        have hret := step_ret_ct (onExit := fun _ _ => False)
          (pc := testCodeBase + 6#64) (rsp := cenv.rsp) (retAddr := cenv.retAddr) (rb := rb2)
          (ct := ([] ++ [.pc testCodeBase]) ++ [.pc (testCodeBase + 3#64), .nonDit [clWord]])
          ((agreeExcept_readReg64 hag2 .rsp).trans hres2Props.2.1)
        refine X86.ReachesEff.conseq ?_ hret fun pc' => ?_
        · refine X86.Entails.trans
            (X86.sepConj_mono (codeAt_slice 6 1 (by decide) (by decide)) X86.Entails.rfl) ?_
          exact X86.Entails.rfl
        · refine X86.pure_sepConj_elim_left fun hpc' => ?_
          refine X86.Entails.trans (by sep_perm :
            X86.Entails
              (X86.sepConj (X86.regsOwn (rb2.writeReg64 .rsp (cenv.rsp + 8#64)))
                (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                  (X86.sepConj X86.ctUnboundedCtx
                    (X86.ctTraceOwn ((([] ++ [.pc testCodeBase]) ++ [.pc (testCodeBase + 3#64), .nonDit [clWord]]) ++
                      [.pc (testCodeBase + 6#64), .memRead cenv.rsp 8])))))
              (X86.sepConj
                (X86.sepConj (X86.regsOwn (rb2.writeReg64 .rsp (cenv.rsp + 8#64)))
                  (X86.sepConj (X86.retSlot cenv.rsp cenv.retAddr)
                    (X86.sepConj X86.emp
                      (X86.ctTraceOwn [.pc testCodeBase, .pc (testCodeBase + 3#64), .nonDit [clWord],
                        .pc (testCodeBase + 6#64), .memRead cenv.rsp 8]))))
                X86.ctUnboundedCtx)) ?_
          refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb2.writeReg64 .rsp (cenv.rsp + 8#64)))
          refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
          exact ⟨hpc',
            (regFile_get_set_ne _ _ (by decide)).trans ((agreeExcept_readReg64 hag2 .rax).trans hres2Props.1),
            regFile_get_set_eq _ .rsp _,
            (regFile_get_set_ne _ _ (by decide)).trans ((agreeExcept_readReg64 hag2 .rbx).trans hres2Props.2.2.1),
            (regFile_get_set_ne _ _ (by decide)).trans ((agreeExcept_readReg64 hag2 .rbp).trans hres2Props.2.2.2.1),
            (regFile_get_set_ne _ _ (by decide)).trans ((agreeExcept_readReg64 hag2 .r12).trans hres2Props.2.2.2.2.1),
            (regFile_get_set_ne _ _ (by decide)).trans ((agreeExcept_readReg64 hag2 .r13).trans hres2Props.2.2.2.2.2.1),
            (regFile_get_set_ne _ _ (by decide)).trans ((agreeExcept_readReg64 hag2 .r14).trans hres2Props.2.2.2.2.2.2.1),
            (regFile_get_set_ne _ _ (by decide)).trans ((agreeExcept_readReg64 hag2 .r15).trans hres2Props.2.2.2.2.2.2.2.1),
            (agreeExcept_df hag2).trans hres2Props.2.2.2.2.2.2.2.2.1,
            (agreeExcept_mxcsr hag2).trans hres2Props.2.2.2.2.2.2.2.2.2⟩
  refine ⟨X86.emp,
    fun pc' rb' =>
      pc' = cenv.retAddr ∧
      rb'.readReg64 .rax = resVal ∧
      rb'.readReg64 .rsp = cenv.rsp + 8#64 ∧
      rb'.readReg64 .rbx = rb0.readReg64 .rbx ∧
      rb'.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb'.readReg64 .r12 = rb0.readReg64 .r12 ∧
      rb'.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb'.readReg64 .r14 = rb0.readReg64 .r14 ∧
      rb'.readReg64 .r15 = rb0.readReg64 .r15 ∧
      rb'.rflags.df = rb0.rflags.df ∧
      rb'.mxcsr = rb0.mxcsr,
    fun _ _ => X86.emp,
    fun _ _ => inferInstance,
    groundHoldsExact_emp rfl,
    hfull,
    fun sf _ _ hPreg _ _ _ => ?_⟩
  rcases hPreg with ⟨hrip, hrax, hrsp', hrbx, hrbp, hr12, hr13, hr14, hr15, hdf, hmx⟩
  have hsysv := hentry.1
  exact ⟨hrip,
    ⟨by rw [hrsp']; exact congrArg (· + 8#64) hrsp.symm, hrbx, hrbp, hr12, hr13, hr14, hr15,
     by rw [hdf]; exact hsysv.2.2.2.1, by rw [hmx]; rfl, by rw [hmx]; exact hsysv.2.2.2.2⟩,
    AtomSep.GroundHeap.empty,
    AtomSep.GroundHeap.empty_sub _,
    ⟨rfl, hrax⟩⟩

/-! ## 5. Concrete Negative Witnesses (`HasTraceDivergence` & `HitsVarTime`) -/

private def defaultCenv : CallEnv where
  rsp := testRsp
  retAddr := testRetAddr
  fsBase := 0#64
  gsBase := 0#64
  mxcsrCtrl := 0x00001F80#32

private def mkWitnessMem (code : List (BitVec 8)) (bufLen : Nat := 0) : X86.Memory :=
  patchRwBytesOnly (mkRxRwMem testCodeBase code testRsp testBufAddr bufLen)
    testRsp (AsmCore.leBytes64 testRetAddr)

private def mkWitnessState (code : List (BitVec 8)) (regs : RegFile) (bufLen : Nat := 0) : X86.State where
  regs := regs.set .rsp testRsp
  xmms := XmmRegFile.empty
  rip := testCodeBase
  rflags := RFlags.zero
  mxcsr := 0x00001F80#32
  fsBase := 0#64
  gsBase := 0#64
  mem := mkWitnessMem code bufLen
  status := .Running
  os := {}

private theorem mkWitnessState_entryOk (code : List (BitVec 8)) (regs : RegFile) (bufLen : Nat)
    (hcodeLen : code.length ≤ 64) (hbufLen : bufLen ≤ 64) :
    CtEntryOk .classicCt (CodeBytesLoaded testCodeBase code) testCodeBase WellFormedEntry
      defaultCenv (mkWitnessState code regs bufLen) := by
  have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
  have hrwRet : ∀ i, i < 8 →
      (mkRxRwMem testCodeBase code testRsp testBufAddr bufLen).perm (testRsp + BitVec.ofNat 64 i) = some Perm.rw ∧
      (mkRxRwMem testCodeBase code testRsp testBufAddr bufLen).isLazyFree (testRsp + BitVec.ofNat 64 i) = false := by
    intro i hi
    refine mkRxRwMem_rw_at testCodeBase code testRsp testBufAddr (testRsp + BitVec.ofNat 64 i) bufLen ?_ (Or.inl ?_)
    · have hsub : ((testRsp + BitVec.ofNat 64 i) - testCodeBase).toNat = 0x100008 + i := by
        have h1 : (testRsp + BitVec.ofNat 64 i) - testCodeBase = 0x100008#64 + BitVec.ofNat 64 i := by
          rw [BitVec.sub_eq_add_neg, BitVec.add_comm testRsp, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.add_comm]; rfl
        have h0 : (0x100008#64 : BitVec 64).toNat = 0x100008 := by decide
        rw [h1, BitVec.toNat_add, h0, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have h : (testRsp + BitVec.ofNat 64 i) - testRsp = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi
  refine ⟨⟨rfl, rfl, by simp [CpuState.readReg64, mkWitnessState, regFile_get_set_eq, testRsp], rfl,
      by simp [mkWitnessState]; decide⟩,
    ?_, trivial,
    ⟨by
        have hcb : testCodeBase.toNat = 0x100000 := by decide
        have hba : testBufAddr.toNat = 0x300000 := by decide
        have hva := mkRxRwMem_userVa testCodeBase code testRsp testBufAddr bufLen
          (by omega) (by decide) (by omega)
        intro a ha
        rw [mkWitnessState, mkWitnessMem, patchRwBytesOnly_perm] at ha
        exact hva a ha,
      ⟨by simp [CpuState.sigPending, CpuState.sigMask, mkWitnessState],
       by simp [CpuState.sigPending, mkWitnessState]⟩, ⟨rfl, rfl, rfl⟩⟩,
    patchRwBytesOnly_codeBytesLoaded (mkRxRwMem_codeLoaded testCodeBase code testRsp testBufAddr bufLen
      (by have hcb : testCodeBase.toNat = 0x100000 := by decide;
          omega))⟩
  simp only [CallEnv.ofState, CpuState.readReg64, mkWitnessState, regFile_get_set_eq,
    mkWitnessMem, patchRwBytesOnly_read64_self hrwRet, defaultCenv]
  rfl

private theorem mkWitnessMem_sat_retSlot (code : List (BitVec 8)) (bufLen : Nat)
    (hcodeLen : code.length ≤ 64) {P : Prop} (hP : P) :
    mkWitnessMem code bufLen ⊨ (testRsp ↦₆₄ testRetAddr) ∗ ⌜P⌝ ∗ SpecsX86.emp := by
  let hRet : SpecsX86.Heap := ofGroundHeap
    { phys := fun a =>
        if hlt : (a - testRsp).toNat < (AsmCore.leBytes64 testRetAddr).length then
          some (.rw ((AsmCore.leBytes64 testRetAddr)[(a - testRsp).toNat]'hlt))
        else none }
  have hrw : ∀ a, (a - testRsp).toNat < 8 →
      (mkRxRwMem testCodeBase code testRsp testBufAddr bufLen).perm a = some Perm.rw ∧
      (mkRxRwMem testCodeBase code testRsp testBufAddr bufLen).isLazyFree a = false := by
    intro a hlt
    have haEq : testRsp + BitVec.ofNat 64 (a - testRsp).toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    refine mkRxRwMem_rw_at testCodeBase code testRsp testBufAddr a bufLen ?_ (Or.inl hlt)
    rw [← haEq]
    have hsub : ((testRsp + BitVec.ofNat 64 (a - testRsp).toNat) - testCodeBase).toNat =
        0x100008 + (a - testRsp).toNat := by
      have h1 : (testRsp + BitVec.ofNat 64 (a - testRsp).toNat) - testCodeBase =
          0x100008#64 + BitVec.ofNat 64 (a - testRsp).toNat := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_comm testRsp, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.add_comm]; rfl
      have h0 : (0x100008#64 : BitVec 64).toNat = 0x100008 := by decide
      rw [h1, BitVec.toNat_add, h0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hRet, ?_, ?_⟩
  · exact ⟨hRet, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right hRet,
      (specsHeap_union_empty_right hRet).symm, pointsTo64_holds_of_rw_map testRsp testRetAddr,
      ⟨SpecsX86.Heap.empty, SpecsX86.Heap.empty, specsHeap_disjoint_empty_right _, rfl, ⟨rfl, hP⟩, rfl⟩⟩
  · refine rwMap_heap_matches (fun a hlt => ?_) (fun a hlt => ?_)
    · rw [mkWitnessMem, patchRwBytesOnly_perm, patchRwBytesOnly_isLazyFree]
      exact hrw a (by simpa [AsmCore.leBytes64] using hlt)
    · have h0 := hrw a (by simpa [AsmCore.leBytes64] using hlt)
      exact patchRwBytesOnly_read8_self hlt h0.1 h0.2

private theorem mkWitnessMem_retAddr_unmapped (code : List (BitVec 8)) (bufLen : Nat)
    (hcodeLen : code.length ≤ 64) (hbufLen : bufLen ≤ 64) :
    Program.noSyscalls.fetchMem (mkWitnessMem code bufLen) testRetAddr = none := by
  refine fetchMem_none_of_perm_none ?_
  rw [mkWitnessMem, patchRwBytesOnly_perm]
  refine mkRxRwMem_unmapped_at testCodeBase code testRsp testBufAddr testRetAddr bufLen ?_ ?_ ?_
  · have : (testRetAddr - testCodeBase).toNat = 0xDE9DBEEF := by decide
    omega
  · have : (testRetAddr - testRsp).toNat = 0xDE8DBEE7 := by decide
    omega
  · have : (testRetAddr - testBufAddr).toNat = 0xDE7DBEEF := by decide
    omega

private theorem evalResult_agrees_self {res : EvalResult AsmCore.LinuxOsState AsmCore.LinuxVmMeta} :
    res.Agrees res.state :=
  ⟨RegFile.agreeExceptMask_refl _ _ _, rfl, rfl, rfl, rfl,
   ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mkWitness_fetch_at (code : List (BitVec 8)) (bufLen off len : Nat) (inst : X86.Instr)
    (hcodeLen : code.length ≤ 64) (hoff : off + len ≤ code.length)
    (hpos : 1 ≤ len) (hle15 : len ≤ 15)
    (hdec : X86.decode ((code.drop off).take 15) = some (inst, len)) :
    Program.noSyscalls.fetchMem (mkWitnessMem code bufLen) (testCodeBase + BitVec.ofNat 64 off) =
      some (inst, len) := by
  have hcb : testCodeBase.toNat = 0x100000 := by decide
  have hload := patchRwBytesOnly_codeBytesLoaded
    (addr := testRsp) (bs := AsmCore.leBytes64 testRetAddr)
    (mkRxRwMem_codeLoaded testCodeBase code testRsp testBufAddr bufLen (by omega))
  have hnotExecEnd : ∀ k, code.length ≤ off + k → off + k < 128 →
      ((mkWitnessMem code bufLen).perm (testCodeBase + BitVec.ofNat 64 (off + k))).x = false := by
    intro k hge hlt
    rw [mkWitnessMem, patchRwBytesOnly_perm]
    have hsubC : ((testCodeBase + BitVec.ofNat 64 (off + k)) - testCodeBase).toNat = off + k := by
      have h1 : (testCodeBase + BitVec.ofNat 64 (off + k)) - testCodeBase = BitVec.ofNat 64 (off + k) := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnotC : ¬ ((testCodeBase + BitVec.ofNat 64 (off + k)) - testCodeBase).toNat < code.length := by
      omega
    have hc : (mkRxRwMem testCodeBase code testRsp testBufAddr bufLen).cells
        (testCodeBase + BitVec.ofNat 64 (off + k)) = none ∨
        (mkRxRwMem testCodeBase code testRsp testBufAddr bufLen).cells
        (testCodeBase + BitVec.ofNat 64 (off + k)) = some (some (Perm.rw, {}), 0#8) := by
      simp only [mkRxRwMem, hnotC, ↓reduceDIte]
      split <;> simp
    rcases hc with hc | hc <;> simp [AsmCore.Mem.perm, hc, Option.x, Perm.rw]
  have hread : ∀ n k, off + k + n ≤ 128 →
      X86.readExecBytes (mkWitnessMem code bufLen) (testCodeBase + BitVec.ofNat 64 (off + k)) n =
        (code.drop (off + k)).take n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro k hk
      by_cases hlt : off + k < code.length
      · have hc := hload (off + k) hlt
        have hstep : testCodeBase + BitVec.ofNat 64 (off + k) + 1#64 =
            testCodeBase + BitVec.ofNat 64 (off + (k + 1)) := by
          have : BitVec.ofNat 64 (off + (k + 1)) = BitVec.ofNat 64 (off + k) + 1#64 := by
            rw [show off + (k + 1) = (off + k) + 1 by omega, BitVec.ofNat_add]
          rw [this, BitVec.add_assoc]
        have hperm : (mkWitnessMem code bufLen).perm (testCodeBase + BitVec.ofNat 64 (off + k)) = some Perm.rx := hc.1
        have hbyte : (mkWitnessMem code bufLen).read8 (testCodeBase + BitVec.ofNat 64 (off + k)) = code[off + k] := hc.2.2
        simp only [X86.readExecBytes, hperm, Option.x, Perm.rx, ↓reduceIte, hbyte, hstep,
          ih (k + 1) (by omega)]
        rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons,
          show off + k + 1 = off + (k + 1) by omega]
      · have hne := hnotExecEnd k (by omega) (by omega)
        simp only [X86.readExecBytes, hne, Bool.false_eq_true, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega), List.take_nil]
  have hcan : (mkWitnessMem code bufLen).canExec (testCodeBase + BitVec.ofNat 64 off) len = true := by
    have hall : ∀ n k, off + k + n ≤ code.length →
        (mkWitnessMem code bufLen).allPerm (·.x) (testCodeBase + BitVec.ofNat 64 (off + k)) n = true := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro k hk
        have hc := hload (off + k) (by omega)
        have hstep : testCodeBase + BitVec.ofNat 64 (off + k) + 1#64 =
            testCodeBase + BitVec.ofNat 64 (off + (k + 1)) := by
          have : BitVec.ofNat 64 (off + (k + 1)) = BitVec.ofNat 64 (off + k) + 1#64 := by
            rw [show off + (k + 1) = (off + k) + 1 by omega, BitVec.ofNat_add]
          rw [this, BitVec.add_assoc]
        simp only [AsmCore.Mem.allPerm, mkWitnessMem, hc.1, Option.x, Perm.rx, Bool.true_and, hstep]
        exact ih (k + 1) (by omega)
    simpa [AsmCore.Mem.canExec] using hall len 0 (by omega)
  simp only [CpuProgram.fetchMem, Program.noSyscalls, Program.pureWithSvc, CpuProgram.ofSvc,
    CpuProgram.externAt?, CpuProgram.hookAtOff?, List.findSome?_nil, Option.or_self,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, X86.fetchInst]
  have hr15 := hread 15 0 (by omega)
  simp only [Nat.add_zero] at hr15
  rw [hr15, hdec]
  simp [hpos, hcan]

private theorem not_stop_of_rip_ne {retAddr : BitVec 64} {st0 s : X86.State}
    (hrun : s.status = .Running) (hne : s.rip ≠ retAddr) :
    ¬ SubroutineStop retAddr st0 s := by
  rintro (⟨hrip, _, _⟩ | h | ⟨_, h⟩ | h)
  · exact hne hrip
  · rw [hrun] at h; cases h
  · rw [hrun] at h; cases h
  · rw [hrun] at h; cases h

/-- Negative witness 1: `shl rdi, cl; ret` with **secret** `rcx`/`cl` (`1` vs `2`) triggers
    `HasTraceDivergence` via `.nonDit [1]` vs `.nonDit [2]`. -/
def shlSecretClBytes : List (BitVec 8) := [0x48#8, 0xD3#8, 0xE7#8, 0xC3#8]

theorem shl_secret_cl_hasTraceDivergence :
    HasTraceDivergence .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase shlSecretClBytes) testCodeBase
      (fun (_ : BitVec 64) (_ : Unit) _ => True)
      (fun (_ : Unit) (p s : BitVec 64) st => ⌜st.readReg64 .rdi = p ∧ st.readReg64 .rcx = s⌝) := by
  let st1 := mkWitnessState shlSecretClBytes ((RegFile.empty.set .rdi 1#64).set .rcx 1#64)
  let st2 := mkWitnessState shlSecretClBytes ((RegFile.empty.set .rdi 1#64).set .rcx 2#64)
  let i0 := Instr.shift .shl .Q64 (.reg .rdi) .cl
  let i1 := Instr.ret 0#16
  have hf0 : Program.noSyscalls.fetchMem (mkWitnessMem shlSecretClBytes) testCodeBase = some (i0, 3) := by
    simpa [BitVec.add_zero] using
      mkWitness_fetch_at shlSecretClBytes 0 0 3 i0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf1 : Program.noSyscalls.fetchMem (mkWitnessMem shlSecretClBytes) (testCodeBase + 3#64) = some (i1, 1) :=
    mkWitness_fetch_at shlSecretClBytes 0 3 1 i1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let m1 := (X86.execInstPure i0 3 st1).state
  let f1 := (X86.execInstPure i1 1 m1).state
  let m2 := (X86.execInstPure i0 3 st2).state
  let f2 := (X86.execInstPure i1 1 m2).state
  have hm1_rip : m1.rip = testCodeBase + 3#64 := by decide +kernel
  have hm2_rip : m2.rip = testCodeBase + 3#64 := by decide +kernel
  have hm1_run : m1.status = .Running := by decide +kernel
  have hm2_run : m2.status = .Running := by decide +kernel
  have hm1_mem : m1.mem = mkWitnessMem shlSecretClBytes := by
    dsimp only [m1, i0, X86.execInstPure, X86.execInstWithSvc, X86.evalShift, X86.readRmOperand,
      X86.CpuState.readRegSize, X86.readShiftCount, X86.writeRmOperand, X86.CpuState.writeRegSize,
      EvalResult.pure, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64, st1, mkWitnessState]
    split <;> rfl
  have hm2_mem : m2.mem = mkWitnessMem shlSecretClBytes := by
    dsimp only [m2, i0, X86.execInstPure, X86.execInstWithSvc, X86.evalShift, X86.readRmOperand,
      X86.CpuState.readRegSize, X86.readShiftCount, X86.writeRmOperand, X86.CpuState.writeRegSize,
      EvalResult.pure, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64, st2, mkWitnessState]
    split <;> rfl
  have hf1_mem : f1.mem = mkWitnessMem shlSecretClBytes := by
    change (X86.execInstPure i1 1 m1).state.mem = _
    have : m1.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem shlSecretClBytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [i1, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm1_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hf2_mem : f2.mem = mkWitnessMem shlSecretClBytes := by
    change (X86.execInstPure i1 1 m2).state.mem = _
    have : m2.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem shlSecretClBytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [i1, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm2_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hU1 : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st1) [] st1 f1 _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm1_run (by rw [hm1_rip]; decide))
        (.exec hm1_run (by rw [hm1_mem, hm1_rip]; exact hf1) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  have hU2 : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st2) [] st2 f2 _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm2_run (by rw [hm2_rip]; decide))
        (.exec hm2_run (by rw [hm2_mem, hm2_rip]; exact hf1) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  refine ⟨(), defaultCenv, (), (), (1#64 : BitVec 64), (1#64 : BitVec 64), (2#64 : BitVec 64),
    SpecsX86.emp, SpecsX86.emp, st1, st2, f1, f2, _, _,
    [.pc testCodeBase, .nonDit [1#64], .pc (testCodeBase + 3#64), .memRead testRsp 8],
    [.pc testCodeBase, .nonDit [2#64], .pc (testCodeBase + 3#64), .memRead testRsp 8],
    trivial, trivial,
    mkWitnessState_entryOk shlSecretClBytes _ 0 (by decide) (by decide), rfl,
    mkWitnessMem_sat_retSlot shlSecretClBytes 0 (by decide) ⟨by decide, by decide⟩,
    mkWitnessState_entryOk shlSecretClBytes _ 0 (by decide) (by decide), rfl,
    mkWitnessMem_sat_retSlot shlSecretClBytes 0 (by decide) ⟨by decide, by decide⟩,
    hU1, hU2,
    fun hret => by rw [hf1_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped shlSecretClBytes 0 (by decide) (by decide),
    fun hret => by rw [hf2_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped shlSecretClBytes 0 (by decide) (by decide),
    by decide +kernel, by decide +kernel, by decide⟩

/-- Negative witness 2: `test rdi, rdi; jz +1; nop; ret` with secret `rdi` (`0` vs `1`) triggers
    `HasTraceDivergence` via secret conditional branch. -/
def secretBranchBytes : List (BitVec 8) :=
  [0x48#8, 0x85#8, 0xFF#8, 0x74#8, 0x01#8, 0x90#8, 0xC3#8]

theorem secret_branch_hasTraceDivergence :
    HasTraceDivergence .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase secretBranchBytes) testCodeBase
      (fun (_ : BitVec 64) (_ : Unit) _ => True)
      (fun (_ : Unit) (_ : Unit) (s : BitVec 64) st => ⌜st.readReg64 .rdi = s⌝) := by
  let st0 := mkWitnessState secretBranchBytes (RegFile.empty.set .rdi 0#64)
  let st1 := mkWitnessState secretBranchBytes (RegFile.empty.set .rdi 1#64)
  let iTest := Instr.test .Q64 (.reg .rdi) (.reg .rdi)
  let iJz := Instr.jccRel .e 1#64
  let iNop := Instr.nop
  let iRet := Instr.ret 0#16
  have hf0 : Program.noSyscalls.fetchMem (mkWitnessMem secretBranchBytes) testCodeBase = some (iTest, 3) := by
    simpa [BitVec.add_zero] using
      mkWitness_fetch_at secretBranchBytes 0 0 3 iTest (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf3 : Program.noSyscalls.fetchMem (mkWitnessMem secretBranchBytes) (testCodeBase + 3#64) = some (iJz, 2) :=
    mkWitness_fetch_at secretBranchBytes 0 3 2 iJz (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf5 : Program.noSyscalls.fetchMem (mkWitnessMem secretBranchBytes) (testCodeBase + 5#64) = some (iNop, 1) :=
    mkWitness_fetch_at secretBranchBytes 0 5 1 iNop (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf6 : Program.noSyscalls.fetchMem (mkWitnessMem secretBranchBytes) (testCodeBase + 6#64) = some (iRet, 1) :=
    mkWitness_fetch_at secretBranchBytes 0 6 1 iRet (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  -- Path 0 (rdi = 0): test -> jz (taken -> +6) -> ret
  let a1 := (X86.execInstPure iTest 3 st0).state
  let a2 := (X86.execInstPure iJz 2 a1).state
  let af := (X86.execInstPure iRet 1 a2).state
  -- Path 1 (rdi = 1): test -> jz (not taken -> +5) -> nop -> ret
  let b1 := (X86.execInstPure iTest 3 st1).state
  let b2 := (X86.execInstPure iJz 2 b1).state
  let b3 := (X86.execInstPure iNop 1 b2).state
  let bf := (X86.execInstPure iRet 1 b3).state
  have ha1_rip : a1.rip = testCodeBase + 3#64 := by decide +kernel
  have ha2_rip : a2.rip = testCodeBase + 6#64 := by decide +kernel
  have hb1_rip : b1.rip = testCodeBase + 3#64 := by decide +kernel
  have hb2_rip : b2.rip = testCodeBase + 5#64 := by decide +kernel
  have hb3_rip : b3.rip = testCodeBase + 6#64 := by decide +kernel
  have ha1_run : a1.status = .Running := by decide +kernel
  have ha2_run : a2.status = .Running := by decide +kernel
  have hb1_run : b1.status = .Running := by decide +kernel
  have hb2_run : b2.status = .Running := by decide +kernel
  have hb3_run : b3.status = .Running := by decide +kernel
  have ha2_mem : a2.mem = mkWitnessMem secretBranchBytes := rfl
  have hb3_mem : b3.mem = mkWitnessMem secretBranchBytes := rfl
  have haf_mem : af.mem = mkWitnessMem secretBranchBytes := by
    change (X86.execInstPure iRet 1 a2).state.mem = _
    have : a2.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem secretBranchBytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, ha2_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hbf_mem : bf.mem = mkWitnessMem secretBranchBytes := by
    change (X86.execInstPure iRet 1 b3).state.mem = _
    have : b3.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem secretBranchBytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hb3_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hU0 : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st0) [] st0 af _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne ha1_run (by rw [ha1_rip]; decide))
        (.exec ha1_run (by rw [show a1.mem = mkWitnessMem secretBranchBytes from rfl, ha1_rip]; exact hf3)
          (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.step (not_stop_of_rip_ne ha2_run (by rw [ha2_rip]; decide))
          (.exec ha2_run (by rw [ha2_mem, ha2_rip]; exact hf6) (by decide) (Or.inl rfl) evalResult_agrees_self)
          (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩))))
  have hU1 : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st1) [] st1 bf _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hb1_run (by rw [hb1_rip]; decide))
        (.exec hb1_run (by rw [show b1.mem = mkWitnessMem secretBranchBytes from rfl, hb1_rip]; exact hf3)
          (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.step (not_stop_of_rip_ne hb2_run (by rw [hb2_rip]; decide))
          (.exec hb2_run (by rw [show b2.mem = mkWitnessMem secretBranchBytes from rfl, hb2_rip]; exact hf5)
            (by decide) (Or.inl rfl) evalResult_agrees_self)
          (.step (not_stop_of_rip_ne hb3_run (by rw [hb3_rip]; decide))
            (.exec hb3_run (by rw [hb3_mem, hb3_rip]; exact hf6) (by decide) (Or.inl rfl) evalResult_agrees_self)
            (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))))
  refine ⟨(), defaultCenv, (), (), (), (0#64 : BitVec 64), (1#64 : BitVec 64),
    SpecsX86.emp, SpecsX86.emp, st0, st1, af, bf, _, _,
    [.pc testCodeBase, .pc (testCodeBase + 3#64), .branch true, .pc (testCodeBase + 6#64), .memRead testRsp 8],
    [.pc testCodeBase, .pc (testCodeBase + 3#64), .branch false, .pc (testCodeBase + 5#64),
     .pc (testCodeBase + 6#64), .memRead testRsp 8],
    trivial, trivial,
    mkWitnessState_entryOk secretBranchBytes _ 0 (by decide) (by decide), rfl,
    mkWitnessMem_sat_retSlot secretBranchBytes 0 (by decide) (by decide),
    mkWitnessState_entryOk secretBranchBytes _ 0 (by decide) (by decide), rfl,
    mkWitnessMem_sat_retSlot secretBranchBytes 0 (by decide) (by decide),
    hU0, hU1,
    fun hret => by rw [haf_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped secretBranchBytes 0 (by decide) (by decide),
    fun hret => by rw [hbf_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped secretBranchBytes 0 (by decide) (by decide),
    by decide +kernel, by decide +kernel, by decide⟩

/-- Negative witness 3: `mov al, [rsi + rdi]; ret` with secret index `rdi` (`0` vs `1`) triggers
    `HasTraceDivergence` via secret memory-read address. -/
def secretMemAddrBytes : List (BitVec 8) := [0x8A#8, 0x04#8, 0x3E#8, 0xC3#8]

theorem secret_mem_addr_hasTraceDivergence :
    HasTraceDivergence .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase secretMemAddrBytes) testCodeBase
      (fun (_ : BitVec 64) (_ : Unit) _ => True)
      (fun (_ : Unit) (p s : BitVec 64) st => ⌜st.readReg64 .rsi = p ∧ st.readReg64 .rdi = s⌝) := by
  let st0 := mkWitnessState secretMemAddrBytes ((RegFile.empty.set .rsi testBufAddr).set .rdi 0#64) 2
  let st1 := mkWitnessState secretMemAddrBytes ((RegFile.empty.set .rsi testBufAddr).set .rdi 1#64) 2
  let iLoad := Instr.mov .B8 (.reg8 .al) (.mem { base := some .rsi, index := some (.rdi, .s1) })
  let iRet := Instr.ret 0#16
  have hf0 : Program.noSyscalls.fetchMem (mkWitnessMem secretMemAddrBytes 2) testCodeBase = some (iLoad, 3) := by
    simpa [BitVec.add_zero] using
      mkWitness_fetch_at secretMemAddrBytes 2 0 3 iLoad (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf3 : Program.noSyscalls.fetchMem (mkWitnessMem secretMemAddrBytes 2) (testCodeBase + 3#64) = some (iRet, 1) :=
    mkWitness_fetch_at secretMemAddrBytes 2 3 1 iRet (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let m0 := (X86.execInstPure iLoad 3 st0).state
  let f0 := (X86.execInstPure iRet 1 m0).state
  let m1 := (X86.execInstPure iLoad 3 st1).state
  let f1 := (X86.execInstPure iRet 1 m1).state
  have hm0_rip : m0.rip = testCodeBase + 3#64 := by decide +kernel
  have hm1_rip : m1.rip = testCodeBase + 3#64 := by decide +kernel
  have hm0_run : m0.status = .Running := by decide +kernel
  have hm1_run : m1.status = .Running := by decide +kernel
  have hm0_mem : m0.mem = mkWitnessMem secretMemAddrBytes 2 := by
    have hc : st0.mem.canRead (X86.evalAddr st0 { base := some .rsi, index := some (.rdi, .s1) } 3) 1 = true := by decide +kernel
    dsimp only [m0, iLoad, X86.execInstPure, X86.execInstWithSvc, X86.readOperand, X86.readOpSize]
    rw [hc]; rfl
  have hm1_mem : m1.mem = mkWitnessMem secretMemAddrBytes 2 := by
    have hc : st1.mem.canRead (X86.evalAddr st1 { base := some .rsi, index := some (.rdi, .s1) } 3) 1 = true := by decide +kernel
    dsimp only [m1, iLoad, X86.execInstPure, X86.execInstWithSvc, X86.readOperand, X86.readOpSize]
    rw [hc]; rfl
  have hf0_mem : f0.mem = mkWitnessMem secretMemAddrBytes 2 := by
    change (X86.execInstPure iRet 1 m0).state.mem = _
    have : m0.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem secretMemAddrBytes 2).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm0_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hf1_mem : f1.mem = mkWitnessMem secretMemAddrBytes 2 := by
    change (X86.execInstPure iRet 1 m1).state.mem = _
    have : m1.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem secretMemAddrBytes 2).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm1_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hU0 : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st0) [] st0 f0 _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm0_run (by rw [hm0_rip]; decide))
        (.exec hm0_run (by rw [hm0_mem, hm0_rip]; exact hf3) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  have hU1 : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st1) [] st1 f1 _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm1_run (by rw [hm1_rip]; decide))
        (.exec hm1_run (by rw [hm1_mem, hm1_rip]; exact hf3) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  refine ⟨(), defaultCenv, (), (), testBufAddr, (0#64 : BitVec 64), (1#64 : BitVec 64),
    SpecsX86.emp, SpecsX86.emp, st0, st1, f0, f1, _, _,
    [.pc testCodeBase, .memRead testBufAddr 1, .pc (testCodeBase + 3#64), .memRead testRsp 8],
    [.pc testCodeBase, .memRead (testBufAddr + 1#64) 1, .pc (testCodeBase + 3#64), .memRead testRsp 8],
    trivial, trivial,
    mkWitnessState_entryOk secretMemAddrBytes _ 2 (by decide) (by decide), rfl,
    mkWitnessMem_sat_retSlot secretMemAddrBytes 2 (by decide) ⟨by decide, by decide⟩,
    mkWitnessState_entryOk secretMemAddrBytes _ 2 (by decide) (by decide), rfl,
    mkWitnessMem_sat_retSlot secretMemAddrBytes 2 (by decide) ⟨by decide, by decide⟩,
    hU0, hU1,
    fun hret => by rw [hf0_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped secretMemAddrBytes 2 (by decide) (by decide),
    fun hret => by rw [hf1_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped secretMemAddrBytes 2 (by decide) (by decide),
    by decide +kernel, by decide +kernel, by decide⟩

/-- Negative witness 4: `bsf rax, rdi; ret` with secret `rdi` (`1` vs `2`) triggers
    `HasTraceDivergence` via `.nonDit [1]` vs `.nonDit [2]`. -/
def secretBsfBytes : List (BitVec 8) := [0x48#8, 0x0F#8, 0xBC#8, 0xC7#8, 0xC3#8]

theorem secret_bsf_hasTraceDivergence :
    HasTraceDivergence .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase secretBsfBytes) testCodeBase
      (fun (_ : BitVec 64) (_ : Unit) _ => True)
      (fun (_ : Unit) (_ : Unit) (s : BitVec 64) st => ⌜st.readReg64 .rdi = s⌝) := by
  let st1 := mkWitnessState secretBsfBytes (RegFile.empty.set .rdi 1#64)
  let st2 := mkWitnessState secretBsfBytes (RegFile.empty.set .rdi 2#64)
  let iBsf := Instr.bsf .Q64 .rax (.reg .rdi)
  let iRet := Instr.ret 0#16
  have hf0 : Program.noSyscalls.fetchMem (mkWitnessMem secretBsfBytes) testCodeBase = some (iBsf, 4) := by
    simpa [BitVec.add_zero] using
      mkWitness_fetch_at secretBsfBytes 0 0 4 iBsf (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf4 : Program.noSyscalls.fetchMem (mkWitnessMem secretBsfBytes) (testCodeBase + 4#64) = some (iRet, 1) :=
    mkWitness_fetch_at secretBsfBytes 0 4 1 iRet (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let m1 := (X86.execInstPure iBsf 4 st1).state
  let f1 := (X86.execInstPure iRet 1 m1).state
  let m2 := (X86.execInstPure iBsf 4 st2).state
  let f2 := (X86.execInstPure iRet 1 m2).state
  have hm1_rip : m1.rip = testCodeBase + 4#64 := by decide +kernel
  have hm2_rip : m2.rip = testCodeBase + 4#64 := by decide +kernel
  have hm1_run : m1.status = .Running := by decide +kernel
  have hm2_run : m2.status = .Running := by decide +kernel
  have hm1_mem : m1.mem = mkWitnessMem secretBsfBytes := by
    dsimp only [m1, iBsf, X86.execInstPure, X86.execInstWithSvc, X86.evalBitScan,
      X86.readRmOperand, X86.CpuState.readRegSize, st1, mkWitnessState]
    cases X86.lowestSetBitAux _ _ _ <;> rfl
  have hm2_mem : m2.mem = mkWitnessMem secretBsfBytes := by
    dsimp only [m2, iBsf, X86.execInstPure, X86.execInstWithSvc, X86.evalBitScan,
      X86.readRmOperand, X86.CpuState.readRegSize, st2, mkWitnessState]
    cases X86.lowestSetBitAux _ _ _ <;> rfl
  have hf1_mem : f1.mem = mkWitnessMem secretBsfBytes := by
    change (X86.execInstPure iRet 1 m1).state.mem = _
    have : m1.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem secretBsfBytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm1_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hf2_mem : f2.mem = mkWitnessMem secretBsfBytes := by
    change (X86.execInstPure iRet 1 m2).state.mem = _
    have : m2.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem secretBsfBytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm2_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hU1 : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st1) [] st1 f1 _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm1_run (by rw [hm1_rip]; decide))
        (.exec hm1_run (by rw [hm1_mem, hm1_rip]; exact hf4) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  have hU2 : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st2) [] st2 f2 _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm2_run (by rw [hm2_rip]; decide))
        (.exec hm2_run (by rw [hm2_mem, hm2_rip]; exact hf4) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  refine ⟨(), defaultCenv, (), (), (), (1#64 : BitVec 64), (2#64 : BitVec 64),
    SpecsX86.emp, SpecsX86.emp, st1, st2, f1, f2, _, _,
    [.pc testCodeBase, .nonDit [1#64], .pc (testCodeBase + 4#64), .memRead testRsp 8],
    [.pc testCodeBase, .nonDit [2#64], .pc (testCodeBase + 4#64), .memRead testRsp 8],
    trivial, trivial,
    mkWitnessState_entryOk secretBsfBytes _ 0 (by decide) (by decide), rfl,
    mkWitnessMem_sat_retSlot secretBsfBytes 0 (by decide) (by decide),
    mkWitnessState_entryOk secretBsfBytes _ 0 (by decide) (by decide), rfl,
    mkWitnessMem_sat_retSlot secretBsfBytes 0 (by decide) (by decide),
    hU1, hU2,
    fun hret => by rw [hf1_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped secretBsfBytes 0 (by decide) (by decide),
    fun hret => by rw [hf2_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped secretBsfBytes 0 (by decide) (by decide),
    by decide +kernel, by decide +kernel, by decide⟩

/-- Negative witness 5a: `rcl rdi, 1; ret` fails closed with `HitsVarTime`. -/
def rcl1Bytes : List (BitVec 8) := [0x48#8, 0xD1#8, 0xD7#8, 0xC3#8]

theorem rcl1_hitsVarTime :
    HitsVarTime .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase rcl1Bytes) testCodeBase
      (fun (_ : BitVec 64) (_ : Unit) _ => True)
      (fun (_ : Unit) (_ : Unit) (s : BitVec 64) st => ⌜st.readReg64 .rdi = s⌝) := by
  let st := mkWitnessState rcl1Bytes (RegFile.empty.set .rdi 0#64)
  let iRcl := Instr.shift .rcl .Q64 (.reg .rdi) .one
  let iRet := Instr.ret 0#16
  have hf0 : Program.noSyscalls.fetchMem (mkWitnessMem rcl1Bytes) testCodeBase = some (iRcl, 3) := by
    simpa [BitVec.add_zero] using
      mkWitness_fetch_at rcl1Bytes 0 0 3 iRcl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf3 : Program.noSyscalls.fetchMem (mkWitnessMem rcl1Bytes) (testCodeBase + 3#64) = some (iRet, 1) :=
    mkWitness_fetch_at rcl1Bytes 0 3 1 iRet (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let m := (X86.execInstPure iRcl 3 st).state
  let f := (X86.execInstPure iRet 1 m).state
  have hm_rip : m.rip = testCodeBase + 3#64 := by decide +kernel
  have hm_run : m.status = .Running := by decide +kernel
  have hm_mem : m.mem = mkWitnessMem rcl1Bytes := by
    dsimp only [m, iRcl, X86.execInstPure, X86.execInstWithSvc, X86.evalShift,
      X86.readRmOperand, X86.CpuState.readRegSize, X86.readShiftCount, st, mkWitnessState]
    split <;> rfl
  have hf_mem : f.mem = mkWitnessMem rcl1Bytes := by
    change (X86.execInstPure iRet 1 m).state.mem = _
    have : m.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem rcl1Bytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hU : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st) [] st f _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm_run (by rw [hm_rip]; decide))
        (.exec hm_run (by rw [hm_mem, hm_rip]; exact hf3) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  refine ⟨(), defaultCenv, (), (), (0#64 : BitVec 64), SpecsX86.emp, st, f, _,
    trivial, trivial,
    mkWitnessState_entryOk rcl1Bytes _ 0 (by decide) (by decide),
    mkWitnessMem_sat_retSlot rcl1Bytes 0 (by decide) (by decide),
    hU,
    fun hret => by rw [hf_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped rcl1Bytes 0 (by decide) (by decide),
    by decide +kernel⟩

/-- Negative witness 5b: `rcl rdi, 0; ret` fails closed with `HitsVarTime` even when `count = 0`. -/
def rcl0Bytes : List (BitVec 8) := [0x48#8, 0xC1#8, 0xD7#8, 0x00#8, 0xC3#8]

theorem rcl0_hitsVarTime :
    HitsVarTime .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase rcl0Bytes) testCodeBase
      (fun (_ : BitVec 64) (_ : Unit) _ => True)
      (fun (_ : Unit) (_ : Unit) (s : BitVec 64) st => ⌜st.readReg64 .rdi = s⌝) := by
  let st := mkWitnessState rcl0Bytes (RegFile.empty.set .rdi 0#64)
  let iRcl := Instr.shift .rcl .Q64 (.reg .rdi) (.imm 0#8)
  let iRet := Instr.ret 0#16
  have hf0 : Program.noSyscalls.fetchMem (mkWitnessMem rcl0Bytes) testCodeBase = some (iRcl, 4) := by
    simpa [BitVec.add_zero] using
      mkWitness_fetch_at rcl0Bytes 0 0 4 iRcl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf4 : Program.noSyscalls.fetchMem (mkWitnessMem rcl0Bytes) (testCodeBase + 4#64) = some (iRet, 1) :=
    mkWitness_fetch_at rcl0Bytes 0 4 1 iRet (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let m := (X86.execInstPure iRcl 4 st).state
  let f := (X86.execInstPure iRet 1 m).state
  have hm_rip : m.rip = testCodeBase + 4#64 := by decide +kernel
  have hm_run : m.status = .Running := by decide +kernel
  have hm_mem : m.mem = mkWitnessMem rcl0Bytes := by
    dsimp only [m, iRcl, X86.execInstPure, X86.execInstWithSvc, X86.evalShift,
      X86.readRmOperand, X86.CpuState.readRegSize, X86.readShiftCount, st, mkWitnessState]
    split <;> rfl
  have hf_mem : f.mem = mkWitnessMem rcl0Bytes := by
    change (X86.execInstPure iRet 1 m).state.mem = _
    have : m.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem rcl0Bytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hU : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st) [] st f _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm_run (by rw [hm_rip]; decide))
        (.exec hm_run (by rw [hm_mem, hm_rip]; exact hf4) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  refine ⟨(), defaultCenv, (), (), (0#64 : BitVec 64), SpecsX86.emp, st, f, _,
    trivial, trivial,
    mkWitnessState_entryOk rcl0Bytes _ 0 (by decide) (by decide),
    mkWitnessMem_sat_retSlot rcl0Bytes 0 (by decide) (by decide),
    hU,
    fun hret => by rw [hf_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped rcl0Bytes 0 (by decide) (by decide),
    by decide +kernel⟩

/-- Negative witness 6: scalar FP `addsd xmm0, xmm1; ret` fails closed with `HitsVarTime`. -/
def addsdBytes : List (BitVec 8) := [0xF2#8, 0x0F#8, 0x58#8, 0xC1#8, 0xC3#8]

theorem addsd_hitsVarTime :
    HitsVarTime .classicCt .noSyscalls
      (CodeBytesLoaded testCodeBase addsdBytes) testCodeBase
      (fun (_ : BitVec 64) (_ : Unit) _ => True)
      (fun (_ : Unit) (_ : Unit) (s : BitVec 64) st => ⌜st.readReg64 .rdi = s⌝) := by
  let st := mkWitnessState addsdBytes (RegFile.empty.set .rdi 0#64)
  let iAddsd := Instr.sseFpBin .add .f64 .xmm0 (.xmm .xmm1)
  let iRet := Instr.ret 0#16
  have hf0 : Program.noSyscalls.fetchMem (mkWitnessMem addsdBytes) testCodeBase = some (iAddsd, 4) := by
    simpa [BitVec.add_zero] using
      mkWitness_fetch_at addsdBytes 0 0 4 iAddsd (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hf4 : Program.noSyscalls.fetchMem (mkWitnessMem addsdBytes) (testCodeBase + 4#64) = some (iRet, 1) :=
    mkWitness_fetch_at addsdBytes 0 4 1 iRet (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let m := (X86.execInstPure iAddsd 4 st).state
  let f := (X86.execInstPure iRet 1 m).state
  have hm_rip : m.rip = testCodeBase + 4#64 := by decide +kernel
  have hm_run : m.status = .Running := by decide +kernel
  have hm_mem : m.mem = mkWitnessMem addsdBytes := by
    have hmx : mxcsrModeSupported 0x00001F80#32 = true := by decide +kernel
    dsimp only [m, iAddsd, X86.execInstPure, X86.execInstWithSvc, X86.evalSseFpBin, st, mkWitnessState]
    simp [hmx, X86.readXmmRm64, X86.CpuState.writeXmm, X86.CpuState.setMxcsr, X86.CpuState.setRip,
      EvalResult.pure]
  have hf_mem : f.mem = mkWitnessMem addsdBytes := by
    change (X86.execInstPure iRet 1 m).state.mem = _
    have : m.readReg64 .rsp = testRsp := by decide +kernel
    have hr64 : (mkWitnessMem addsdBytes).canRead testRsp 8 = true := by decide +kernel
    dsimp only [iRet, X86.execInstPure, X86.execInstWithSvc]
    simp [this, X86.readOpSize, hm_mem, hr64,
      EvalResult.pure, CpuState.setRip, CpuState.writeReg64]
  have hU : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop testRetAddr st) [] st f _ :=
    .step (not_stop_of_rip_ne rfl (by decide))
      (.exec rfl hf0 (by decide) (Or.inl rfl) evalResult_agrees_self)
      (.step (not_stop_of_rip_ne hm_run (by rw [hm_rip]; decide))
        (.exec hm_run (by rw [hm_mem, hm_rip]; exact hf4) (by decide) (Or.inl rfl) evalResult_agrees_self)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  refine ⟨(), defaultCenv, (), (), (0#64 : BitVec 64), SpecsX86.emp, st, f, _,
    trivial, trivial,
    mkWitnessState_entryOk addsdBytes _ 0 (by decide) (by decide),
    mkWitnessMem_sat_retSlot addsdBytes 0 (by decide) (by decide),
    hU,
    fun hret => by rw [hf_mem, hret.1]; exact mkWitnessMem_retAddr_unmapped addsdBytes 0 (by decide) (by decide),
    by decide +kernel⟩

/-- Direct refutation corollaries showing none of the 7 leaky / variable-time kernels can satisfy
    `SpecsX86.ComputesCT .classicCt .noSyscalls` for any pure function `f`. -/
theorem negative_witnesses_refute_computesCt :
    (∀ f : BitVec 64 → BitVec 64 → BitVec 64,
      ¬ ComputesCT .classicCt .noSyscalls (CodeBytesLoaded testCodeBase shlSecretClBytes) testCodeBase f
        { validLayout := fun (_ : BitVec 64) (_ : Unit) _ => True
          pre := fun (_ : Unit) p s st => ⌜st.readReg64 .rdi = p ∧ st.readReg64 .rcx = s⌝
          post := fun (_ : Unit) _ _ out _ sf => ⌜sf.readReg64 .rdi = out⌝ }) ∧
    (∀ f : Unit → BitVec 64 → BitVec 64,
      ¬ ComputesCT .classicCt .noSyscalls (CodeBytesLoaded testCodeBase secretBranchBytes) testCodeBase f
        { validLayout := fun (_ : BitVec 64) (_ : Unit) _ => True
          pre := fun (_ : Unit) _ s st => ⌜st.readReg64 .rdi = s⌝
          post := fun (_ : Unit) _ _ out _ sf => ⌜sf.readReg64 .rax = out⌝ }) ∧
    (∀ f : BitVec 64 → BitVec 64 → BitVec 64,
      ¬ ComputesCT .classicCt .noSyscalls (CodeBytesLoaded testCodeBase secretMemAddrBytes) testCodeBase f
        { validLayout := fun (_ : BitVec 64) (_ : Unit) _ => True
          pre := fun (_ : Unit) p s st => ⌜st.readReg64 .rsi = p ∧ st.readReg64 .rdi = s⌝
          post := fun (_ : Unit) _ _ out _ sf => ⌜sf.readReg64 .rax = out⌝ }) ∧
    (∀ f : Unit → BitVec 64 → BitVec 64,
      ¬ ComputesCT .classicCt .noSyscalls (CodeBytesLoaded testCodeBase secretBsfBytes) testCodeBase f
        { validLayout := fun (_ : BitVec 64) (_ : Unit) _ => True
          pre := fun (_ : Unit) _ s st => ⌜st.readReg64 .rdi = s⌝
          post := fun (_ : Unit) _ _ out _ sf => ⌜sf.readReg64 .rax = out⌝ }) ∧
    (∀ f : Unit → BitVec 64 → BitVec 64,
      ¬ ComputesCT .classicCt .noSyscalls (CodeBytesLoaded testCodeBase rcl1Bytes) testCodeBase f
        { validLayout := fun (_ : BitVec 64) (_ : Unit) _ => True
          pre := fun (_ : Unit) _ s st => ⌜st.readReg64 .rdi = s⌝
          post := fun (_ : Unit) _ _ out _ sf => ⌜sf.readReg64 .rdi = out⌝ }) ∧
    (∀ f : Unit → BitVec 64 → BitVec 64,
      ¬ ComputesCT .classicCt .noSyscalls (CodeBytesLoaded testCodeBase rcl0Bytes) testCodeBase f
        { validLayout := fun (_ : BitVec 64) (_ : Unit) _ => True
          pre := fun (_ : Unit) _ s st => ⌜st.readReg64 .rdi = s⌝
          post := fun (_ : Unit) _ _ out _ sf => ⌜sf.readReg64 .rdi = out⌝ }) ∧
    (∀ f : Unit → BitVec 64 → BitVec 64,
      ¬ ComputesCT .classicCt .noSyscalls (CodeBytesLoaded testCodeBase addsdBytes) testCodeBase f
        { validLayout := fun (_ : BitVec 64) (_ : Unit) _ => True
          pre := fun (_ : Unit) _ s st => ⌜st.readReg64 .rdi = s⌝
          post := fun (_ : Unit) _ _ out _ sf => ⌜sf.readReg64 .rdi = out⌝ }) :=
  ⟨fun _ => not_computesCt_of_hasTraceDivergence shl_secret_cl_hasTraceDivergence,
   fun _ => not_computesCt_of_hasTraceDivergence secret_branch_hasTraceDivergence,
   fun _ => not_computesCt_of_hasTraceDivergence secret_mem_addr_hasTraceDivergence,
   fun _ => not_computesCt_of_hasTraceDivergence secret_bsf_hasTraceDivergence,
   fun _ => not_computesCt_of_hitsVarTime rcl1_hitsVarTime,
   fun _ => not_computesCt_of_hitsVarTime rcl0_hitsVarTime,
   fun _ => not_computesCt_of_hitsVarTime addsd_hitsVarTime⟩

/-! ## 6. Checker `.erased`-Gating & `.traced`-Capable `isaRaw` Verification -/

def sampleSymLocs : SymLocs :=
  [(.gpr .rax, 0), (.gpr .rcx, 1), (.gpr .rdx, 2), (.gpr .rdi, 3), (.gpr .rsi, 4),
   (.flag .cf, 5)]

def sampleMemAddr : X86.MemAddr := { base := some .rdi }

/-- Every `.varTime`, non-`isaRaw` `.nonDit`, and `.casAtm`-lowered op is rejected under
    `LeakModel.traced` while remaining accepted under `LeakModel.erased` (and CT-safe ops remain
    accepted under `LeakModel.traced`). -/
theorem checker_erased_gating_traced_vs_erased :
    -- `.rcl`/`.rcr` rejected in `.traced` (including count = 0!), accepted in `.erased`
    stepNormalInsn? .traced sampleSymLocs 0 (.shift .rcl .Q64 (.reg .rax) (.imm 0#8)) = none ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.shift .rcr .Q64 (.reg .rax) (.imm 0#8)) = none ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.shift .rcl .Q64 (.reg .rax) .one) = none ∧
    -- `.cl` shifts & `shld`/`shrd` rejected in `.traced`, accepted in `.erased`
    stepNormalInsn? .traced sampleSymLocs 0 (.shift .shl .Q64 (.reg .rax) .cl) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.shift .shl .Q64 (.reg .rax) .cl)).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.shift .shl .Q64 (.mem sampleMemAddr) .one) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.shift .shl .Q64 (.mem sampleMemAddr) .one)).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.shld .Q64 (.reg .rax) .rdx .cl) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.shld .Q64 (.reg .rax) .rdx .cl)).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.shrd .Q64 (.reg .rax) .rdx .cl) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.shrd .Q64 (.reg .rax) .rdx .cl)).isSome = true ∧
    -- `bsf`/`bsr` and profile-independent `tzcnt` rejected in `.traced`, accepted in `.erased`;
    -- CPUID-gated `lzcnt`/`popcnt` rejected unconditionally in both `.traced` and `.erased`
    stepNormalInsn? .traced sampleSymLocs 0 (.bsf .Q64 .rax (.reg .rdi)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.bsf .Q64 .rax (.reg .rdi))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.bsr .Q64 .rax (.reg .rdi)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.bsr .Q64 .rax (.reg .rdi))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.tzcnt .Q64 .rax (.reg .rdi)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.tzcnt .Q64 .rax (.reg .rdi))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.lzcnt .Q64 .rax (.reg .rdi)) = none ∧
    stepNormalInsn? .erased sampleSymLocs 0 (.lzcnt .Q64 .rax (.reg .rdi)) = none ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.popcnt .Q64 .rax (.reg .rdi)) = none ∧
    stepNormalInsn? .erased sampleSymLocs 0 (.popcnt .Q64 .rax (.reg .rdi)) = none ∧
    -- Atomics / LOCK ops rejected in `.traced`, accepted in `.erased`
    stepNormalInsn? .traced sampleSymLocs 0 (.cmpxchg .Q64 (.mem sampleMemAddr) (.reg .rdx)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.cmpxchg .Q64 (.mem sampleMemAddr) (.reg .rdx))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.lockCmpxchg .Q64 sampleMemAddr (.reg .rdx)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.lockCmpxchg .Q64 sampleMemAddr (.reg .rdx))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.xchgMem .Q64 sampleMemAddr (.reg .rdx)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.xchgMem .Q64 sampleMemAddr (.reg .rdx))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.lockAlu .add .Q64 sampleMemAddr (.reg .rdx)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.lockAlu .add .Q64 sampleMemAddr (.reg .rdx))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.lockIncDec .inc .Q64 sampleMemAddr) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.lockIncDec .inc .Q64 sampleMemAddr)).isSome = true ∧
    -- Relocatable `disp32` LOCK / `cmpxchg` rejected in `.traced`, accepted in `.erased`; non-lock accepted in `.traced`
    stepRelocDisp32ExtInsn? .traced sampleSymLocs none 0
      { op := .aluMemReg .add .Q64 true, regGpr := .rdx, base? := some .rdi, index? := none } = none ∧
    (stepRelocDisp32ExtInsn? .erased sampleSymLocs none 0
      { op := .aluMemReg .add .Q64 true, regGpr := .rdx, base? := some .rdi, index? := none }).isSome = true ∧
    (stepRelocDisp32ExtInsn? .traced sampleSymLocs none 0
      { op := .aluMemReg .add .Q64 false, regGpr := .rdx, base? := some .rdi, index? := none }).isSome = true ∧
    stepRelocDisp32ExtInsn? .traced sampleSymLocs none 0
      { op := .cmpxchgMem .Q64 false, regGpr := .rdx, base? := some .rdi, index? := none } = none ∧
    (stepRelocDisp32ExtInsn? .erased sampleSymLocs none 0
      { op := .cmpxchgMem .Q64 false, regGpr := .rdx, base? := some .rdi, index? := none }).isSome = true ∧
    -- `div` (64-bit reg, 32-bit reg/mem, reloc `div32`) rejected in `.traced`, accepted in `.erased`
    stepNormalInsn? .traced sampleSymLocs 0 (.mulDiv .div .Q64 (.reg .rcx)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.mulDiv .div .Q64 (.reg .rcx))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.mulDiv .div .D32 (.reg .rcx)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.mulDiv .div .D32 (.reg .rcx))).isSome = true ∧
    stepNormalInsn? .traced sampleSymLocs 0 (.mulDiv .div .D32 (.mem sampleMemAddr)) = none ∧
    (stepNormalInsn? .erased sampleSymLocs 0 (.mulDiv .div .D32 (.mem sampleMemAddr))).isSome = true ∧
    stepRelocDisp32Insn? .traced sampleSymLocs none 0
      { op := .div32, dstGpr := .rax, dstXmm := .xmm0, base? := some .rdi, index? := none, ripRel := false } = none ∧
    (stepRelocDisp32Insn? .erased sampleSymLocs none 0
      { op := .div32, dstGpr := .rax, dstXmm := .xmm0, base? := some .rdi, index? := none, ripRel := false }).isSome = true ∧
    -- CT-safe reg-only ops remain accepted under `.traced`
    (stepNormalInsn? .traced sampleSymLocs 0 (.bitTest .bt .Q64 (.reg .rax) (.reg .rdx))).isSome = true ∧
    (stepNormalInsn? .traced sampleSymLocs 0 (.xchg .Q64 (.reg .rax) (.reg .rdx))).isSome = true ∧
    (stepNormalInsn? .traced sampleSymLocs 0 (.shift .shr .Q64 (.reg .rax) (.imm 1#8))).isSome = true := by
  decide +kernel

/-- Under real CPS `x86V4Arch .traced`:
    1. `Op.isaRaw rawBsf64` emits CPS `x86EmitLeakTraced` with operand-precise `.nonDit [vSrc]`
       (never leaking secret `vDst`), agreeing exactly with `x86L0Machine.translateLeak`.
    2. Variable-time `Op.isaRaw rawAddsd` fails closed to `X86.pure False`.
    3. `x86V4Arch.wpSyscall .traced` fails closed to `X86.pure False` (mirroring ARM64). -/
theorem wpOp_x86V4Arch_traced_rawBsf64_and_rawAddsd
    (runCfg : X86.RunCfg) (envCtx : X86EnvCtx) (cfg : X86CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (vDst vSrc : BitVec 64) (env args : List Val)
    (k : List Val → X86.SepProp) (kSys : Val → X86.SepProp) :
    (x86LeakToEffects? (.rawInputs rawBsf64 [.int .w64 vDst, .int .w64 vSrc]) =
      some [.nonDit [vSrc]]) ∧
    (x86LeakToEffects? (.rawInputs rawBsf64 [.int .w64 vDst, .int .w64 vSrc]) =
      some ((x86L0Machine runCfg).translateLeak (.rawInputs rawBsf64 [.int .w64 vDst, .int .w64 vSrc]))) ∧
    (ProofLib.V4.wpOp x86V4Arch .traced envCtx cfg ab onExit
      (.isaRaw rawBsf64 [1, 0]) (.int .w64 vSrc :: .int .w64 vDst :: env) k =
      x86EmitLeakTraced (.rawInputs rawBsf64 [.int .w64 vDst, .int .w64 vSrc])
        (X86.sepForall fun outs =>
          X86.sepImp
            (X86.pure (x86V4Arch.rawRel cfg rawBsf64 [.int .w64 vDst, .int .w64 vSrc] outs ∧ outs.length = 7))
            (k (outs.reverse ++ .int .w64 vSrc :: .int .w64 vDst :: env)))) ∧
    (ProofLib.V4.wpOp x86V4Arch .traced envCtx cfg ab onExit
      (.isaRaw rawAddsd [1, 0]) (.int .w64 vSrc :: .int .w64 vDst :: env) k =
      X86.pure False) ∧
    (x86V4Arch.wpSyscall .traced cfg onExit X86.__NR_exit args kSys = X86.pure False) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  dsimp only [ProofLib.V4.wpOp, x86V4Arch, x86V4ArchWith,
    x86IslandSpec, rawAddsd, x86EmitLeakTraced, x86LeakToEffects?, x86IpmLogic]
  rfl

/-! ## 7. Conditional-Branch Consistency, Declassification Soundness, & Oracle Completeness -/

/-- An x86-64 `EnvModel` agrees with `X86.Step envM.prog` on all non-`SYSCALL` transitions
    (including `halt_unmapped` and conditional branches). -/
def _root_.SpecsX86.EnvModel.StandardNonSvc (envM : EnvModel) : Prop :=
  ∀ oracle tr s s',
    (∀ len, envM.prog.fetchMem s.mem s.rip ≠ some (.syscall, len)) →
    (envM.step oracle tr s s' ↔ X86.Step envM.prog s s')

theorem ofProgram_standardNonSvc (prog : Program) :
    (EnvModel.ofProgram prog).StandardNonSvc := by
  intro _ _ _ _ _; rfl

theorem noSyscalls_standardNonSvc : EnvModel.noSyscalls.StandardNonSvc :=
  ofProgram_standardNonSvc Program.noSyscalls

theorem linuxAlloc_standardNonSvc : EnvModel.linuxAlloc.StandardNonSvc := by
  intro oracle tr s s' hnsvc
  simp only [EnvModel.linuxAlloc]
  have hnotAlloc : isAllocSvc Program.alloc s = false := by
    unfold isAllocSvc
    cases hf : Program.alloc.fetchMem s.mem s.rip with
    | none => rfl
    | some p =>
      rcases p with ⟨inst, len⟩
      cases inst with
      | syscall => exact absurd hf (hnsvc len)
      | _ => rfl
  simp [hnotAlloc]

theorem linuxAllocRand_standardNonSvc : EnvModel.linuxAllocRand.StandardNonSvc := by
  intro oracle tr s s' hnsvc
  simp only [EnvModel.linuxAllocRand]
  have hnotAlloc : isAllocSvc Program.allocRand s = false := by
    unfold isAllocSvc
    cases hf : Program.allocRand.fetchMem s.mem s.rip with
    | none => rfl
    | some p =>
      rcases p with ⟨inst, len⟩
      cases inst with
      | syscall => exact absurd hf (hnsvc len)
      | _ => rfl
  simp [hnotAlloc]

/-- Every `EnvModel.linuxAlloc` transition refines `X86.Step Program.alloc`. -/
theorem linuxAlloc_step_refines {oracle : AllocOracle} {tr : List X86.Effect} {s s' : X86.State}
    (h : EnvModel.linuxAlloc.step oracle tr s s') :
    X86.Step Program.alloc s s' :=
  h.1

/-- Every `EnvModel.linuxAllocRand` transition refines `X86.Step Program.allocRand`. -/
theorem linuxAllocRand_step_refines {oracle : AllocOracle} {tr : List X86.Effect}
    {s s' : X86.State}
    (h : EnvModel.linuxAllocRand.step oracle tr s s') :
    X86.Step Program.allocRand s s' :=
  h.1

/-- `condBranchInfo?` matches `execInstPure` (with zero undefined registers/flags) and never
    matches `SYSCALL`. -/
theorem condBranchInfo?_spec {s : X86.State} {inst : Instr} {insnLen : Nat}
    {actual : Bool} {nextRip takenTarget : BitVec 64}
    (h : condBranchInfo? s inst insnLen = some (actual, nextRip, takenTarget)) :
    inst ≠ .syscall ∧
    execInstPure inst insnLen s =
      EvalResult.pure (s.setRip (if actual then takenTarget else nextRip)) := by
  cases inst with
  | jccRel cc disp =>
    simp only [condBranchInfo?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨(by intro hc; cases hc), by dsimp only [execInstPure, execInstWithSvc]⟩
  | _ => simp [condBranchInfo?] at h

private theorem condBranchInfo?_isNondetHw_false {s : X86.State} {inst : Instr} {insnLen : Nat}
    {actual : Bool} {nextRip takenTarget : BitVec 64}
    (h : condBranchInfo? s inst insnLen = some (actual, nextRip, takenTarget)) :
    inst.isNondetHw = false := by
  cases inst with
  | jccRel _ _ => rfl
  | _ => simp [condBranchInfo?] at h

/-- When `taken` equals the actual branch condition, `forcedBranchEffects` equals
    `LeakageModel.stepEffects` on x86-64. -/
theorem forcedBranchEffects_eq_stepEffects {model : LeakageModel} {prog : Program}
    {s s' : X86.State} {inst : Instr} {insnLen : Nat}
    {actual : Bool} {nextRip takenTarget : BitVec 64}
    (hfetch : prog.fetchMem s.mem s.rip = some (inst, insnLen))
    (hbr : condBranchInfo? s inst insnLen = some (actual, nextRip, takenTarget)) :
    forcedBranchEffects model s actual = model.stepEffects prog s s' := by
  cases inst with
  | jccRel cc disp =>
    simp only [condBranchInfo?, Option.some.injEq, Prod.mk.injEq] at hbr
    rcases hbr with ⟨rfl, rfl, rfl⟩
    cases model with
    | classicCt =>
      unfold forcedBranchEffects LeakageModel.stepEffects X86.stepEffects
      rw [hfetch]
      dsimp only [X86.instEffects, X86.instEffectsBase, X86.classicCtLeakVals]
  | _ => simp [condBranchInfo?] at hbr

private theorem eq_of_pure_agrees {st s' : X86.State} (h : (EvalResult.pure st).Agrees s') :
    s' = st := by
  rcases h with ⟨hreg, hxmm, hvhi, hkm, hrip, hfl, hmx, hfs, hgs, hmem, hst, hcpu, hos⟩
  dsimp only [EvalResult.pure] at hreg hxmm hvhi hkm hrip hfl hmx hfs hgs hmem hst hcpu hos
  have hr : ∀ g : Reg64, s'.regs.get g = st.regs.get g :=
    fun g => (RegFile.agreeExcept_of_agreeExceptMask_zero hreg g (by simp)).symm
  have hregs_eq : s'.regs = st.regs :=
    RegFile.ext (hr .rax) (hr .rcx) (hr .rdx) (hr .rbx) (hr .rsp) (hr .rbp) (hr .rsi) (hr .rdi)
      (hr .r8) (hr .r9) (hr .r10) (hr .r11) (hr .r12) (hr .r13) (hr .r14) (hr .r15)
  have hflags_eq : s'.rflags = st.rflags := by
    cases hf1 : st.rflags
    cases hf2 : s'.rflags
    rw [hf1, hf2] at hfl
    rcases hfl with ⟨hcf, hpf, haf, hzf, hsf, hof, hdf⟩
    simp only [RFlags.mk.injEq]
    exact ⟨(hcf rfl).symm, (hpf rfl).symm, (haf rfl).symm, (hzf rfl).symm,
      (hsf rfl).symm, (hof rfl).symm, hdf.symm⟩
  cases st; cases s'
  simp_all

private theorem pure_agrees_refl (st : X86.State) : (EvalResult.pure st).Agrees st :=
  ⟨RegFile.agreeExceptMask_refl _ _ _, rfl, rfl, rfl, rfl,
   ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem externAt?_none_of_fetchMem_some {prog : Program} {s : X86.State}
    {inst : Instr} {len : Nat} (hf : prog.fetchMem s.mem s.rip = some (inst, len)) :
    prog.externAt? s.rip = none := by
  unfold CpuProgram.fetchMem at hf
  cases he : prog.externAt? s.rip with
  | none => rfl
  | some _ => simp [he] at hf

private theorem step_det_of_pure_fetch {prog : Program} {s st s' : X86.State}
    {inst : Instr} {len : Nat}
    (hfetch : prog.fetchMem s.mem s.rip = some (inst, len))
    (hnsvc : inst ≠ .syscall)
    (hdet : inst.isNondetHw = false)
    (hpure : execInstPure inst len s = EvalResult.pure st)
    (hs : X86.Step prog s s') :
    s' = st := by
  cases hs with
  | exec _ hf _ _ hagree =>
    rw [hfetch] at hf
    injection hf with hf
    rcases Prod.mk.inj hf with ⟨rfl, rfl⟩
    rw [hpure] at hagree
    exact eq_of_pure_agrees hagree
  | exec_nondet _ hf hnondet _ =>
    rw [hfetch] at hf
    injection hf with hf
    rcases Prod.mk.inj hf with ⟨rfl, rfl⟩
    rw [hdet] at hnondet
    cases hnondet
  | exec_svc _ hf _ =>
    rw [hfetch] at hf
    injection hf with hf
    exact absurd (Prod.mk.inj hf).1 hnsvc
  | halt_unmapped _ hf _ => rw [hfetch] at hf; cases hf
  | extern _ he _ => rw [externAt?_none_of_fetchMem_some hfetch] at he; cases he
  | extern_fault _ he _ => rw [externAt?_none_of_fetchMem_some hfetch] at he; cases he

/-- Every real (`splice = false`) `DeclassReaches` derivation is a genuine `ModelStepReaches`
    derivation with the exact same accumulated effect trace. -/
theorem modelStepReaches_of_declassReaches_false {model : LeakageModel} {envM : EnvModel}
    (hstd : envM.StandardNonSvc) {oracle : envM.Oracle} {entryRsp : BitVec 64} {sites : CutMap}
    {done : X86.State → List X86.Effect → Prop} {leaks : List Declass}
    {s : X86.State} {tr : List X86.Effect}
    (h : DeclassReaches model envM oracle entryRsp sites false done leaks s tr) :
    ModelStepReaches model envM oracle done s tr := by
  induction h with
  | here hdone => exact .here hdone
  | stepNormal hrun _ hprog _ ih => exact .step hrun hprog ih
  | stepValue hrun _ hact hprog _ ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hact
    rcases hact with ⟨_, rfl⟩
    exact .step hrun hprog ih
  | @stepBranch b rest s tr invert actual inst insnLen nextRip takenTarget
      hrun _ hfetch hbr hchk _ ih =>
    have hact : actual = (b != invert) := hchk rfl
    rcases condBranchInfo?_spec hbr with ⟨hnsvc, hpure⟩
    have hdet : inst.isNondetHw = false := condBranchInfo?_isNondetHw_false hbr
    have hfne : ∀ len, envM.prog.fetchMem s.mem s.rip ≠ some (.syscall, len) := fun len hc => by
      rw [hfetch] at hc
      injection hc with hc
      exact hnsvc (Prod.mk.inj hc).1
    let sNext := s.setRip (if actual then takenTarget else nextRip)
    refine .step hrun
      ⟨sNext, (hstd _ _ _ _ hfne).mpr
        (.exec hrun hfetch hnsvc (Or.inl hdet) (hpure.symm ▸ pure_agrees_refl sNext))⟩
      fun s' hs' => ?_
    have hs'_eq : s' = sNext :=
      step_det_of_pure_fetch hfetch hnsvc hdet hpure ((hstd _ _ _ _ hfne).mp hs')
    subst hs'_eq
    have heff := forcedBranchEffects_eq_stepEffects (model := model) (s' := sNext) hfetch hbr
    rw [← hact, heff] at ih
    exact ih

/-- Any `ModelStepReaches` derivation lifts to `DeclassReaches` with empty `sites` and `[]` leaks. -/
theorem declassReaches_nil_of_modelStepReaches {model : LeakageModel} {envM : EnvModel}
    {oracle : envM.Oracle} {entryRsp : BitVec 64} {splice : Bool}
    {done : X86.State → List X86.Effect → Prop} {s : X86.State} {tr : List X86.Effect}
    (h : ModelStepReaches model envM oracle done s tr) :
    DeclassReaches model envM oracle entryRsp [] splice done [] s tr := by
  induction h with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih => exact .stepNormal hrun rfl hprog ih

/-- `ModelStepReaches` is monotone in its postcondition. -/
theorem modelStepReaches_mono {model : LeakageModel} {envM : EnvModel} {oracle : envM.Oracle}
    {done₁ done₂ : X86.State → List X86.Effect → Prop} {s : X86.State} {tr : List X86.Effect}
    (h : ModelStepReaches model envM oracle done₁ s tr)
    (himp : ∀ sf tr', done₁ sf tr' → done₂ sf tr') :
    ModelStepReaches model envM oracle done₂ s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Strict `subroutine_ct_with` is equivalent to `subroutine_ct_declass_with` with empty leakage
    `fun _ _ => []`. -/
theorem subroutine_ct_iff_declass_nil {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : SpecsX86.Spec (Layout × Sigma Sec)}
    {entryInv : X86.State → Prop} :
    subroutine_ct_with model envM abi codeLoaded entry_rip validLayout spec entryInv ↔
    subroutine_ct_declass_with model envM abi codeLoaded entry_rip validLayout spec
      (fun _ _ => []) entryInv := by
  constructor
  · intro hct
    refine ⟨[], fun oracle hval cenv envPub loc p hloc vs hvs => ?_⟩
    rcases hvs with ⟨_, rfl⟩
    obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := hct oracle hval cenv envPub loc p hloc
    refine ⟨trace, exitEnv, exitStatus, ?_, ?_⟩
    · intro s R st _ hOk hpub hPre
      exact declassReaches_nil_of_modelStepReaches (hrun s R st hOk hpub hPre)
    · intro s₀ R₀ st₀ hOk hpub hPre
      exact declassReaches_nil_of_modelStepReaches
        (modelStepReaches_mono (hrun s₀ R₀ st₀ hOk hpub hPre)
          fun _ _ hd => ⟨outcome_implies_stop hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩)
  · rintro ⟨sites, hdec⟩ oracle hval cenv envPub loc p hloc
    by_cases hne : Nonempty (Sec p)
    · rcases hne with ⟨sWit⟩
      obtain ⟨trace, exitEnv, exitStatus, hreal, _⟩ :=
        hdec oracle hval cenv envPub loc p hloc [] ⟨sWit, rfl⟩
      refine ⟨trace, exitEnv, exitStatus, fun s R s0 hOk hpub hPre => ?_⟩
      exact modelStepReaches_of_declassReaches_false hstd (hreal s R s0 rfl hOk hpub hPre)
    · refine ⟨[], ⟨0#64, 0#64, false, 0#32⟩, .Running, fun s => (hne ⟨s⟩).elim⟩

/-- Erase the accumulated trace from `ModelStepReaches` under `EnvModel.ofProgram prog`. -/
theorem stepReaches_of_modelStepReaches {model : LeakageModel} {prog : Program}
    {doneTr : X86.State → List X86.Effect → Prop} {done : X86.State → Prop}
    {s : X86.State} {tr : List X86.Effect}
    (h : ModelStepReaches model (.ofProgram prog) () doneTr s tr)
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    X86.StepReaches prog done s := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

private theorem read8_eq_of_sat_pointsTo8 {m : X86.Memory} {a : BitVec 64} {v : BitVec 8}
    {Q : SpecsX86.SepProp} (hsat : m ⊨ (a ↦₈ v) ∗ Q) :
    m.read8 a = v := by
  rcases hsat with ⟨_, ⟨h1, h2, _, rfl, h1eq, _⟩, hm⟩
  subst h1eq
  have hcell : (SpecsX86.Heap.singleton a v |>.union h2).phys a = some (.rw v) := by
    simp [SpecsX86.Heap.union, SpecsX86.Heap.singleton]
  exact (hm.1 a (.rw v) hcell).1

private theorem sep_assoc_sat {m : X86.Memory} {P Q R : SpecsX86.SepProp}
    (h : m ⊨ (P ∗ Q) ∗ R) : m ⊨ P ∗ (Q ∗ R) := by
  rcases h with ⟨_, ⟨h12, h3, hd12_3, rfl, ⟨h1, h2, hd12, rfl, hp1, hp2⟩, hp3⟩, hm⟩
  have hsub2 : ∀ a c, h2.phys a = some c → (h1.union h2).phys a = some c := by
    intro a c h2a
    simp only [SpecsX86.Heap.union]
    rcases hd12.1 a with h1n | h2n | ⟨v, h1v, h2v⟩
    · rw [h1n]; exact h2a
    · rw [h2n] at h2a; cases h2a
    · rw [h2v] at h2a; cases h2a; rw [h1v]
  have hsub1 : ∀ a c, h1.phys a = some c → (h1.union h2).phys a = some c := by
    intro a c h1a
    simp only [SpecsX86.Heap.union, h1a]
  have hd23 : h2.Disjoint h3 := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ mm k v hc => ?_⟩
    · rcases hd12_3.1 a with h12n | h3n | ⟨v, h12v, h3v⟩
      · cases h2a : h2.phys a with
        | none => exact .inl rfl
        | some c => rw [hsub2 a c h2a] at h12n; cases h12n
      · exact .inr (.inl h3n)
      · cases h2a : h2.phys a with
        | none => exact .inl rfl
        | some c =>
          rw [hsub2 a c h2a] at h12v; injection h12v with hc; subst hc
          exact .inr (.inr ⟨v, rfl, h3v⟩)
    · rcases hd12_3.2.1 γ with h12n | h3n
      · simp only [SpecsX86.Heap.union] at h12n
        cases h1g : h1.auth γ with
        | none => rw [h1g] at h12n; exact .inl h12n
        | some _ => rw [h1g] at h12n; cases h12n
      · exact .inr h3n
    · rcases hd12_3.2.2.1 γ k with h12n | h3n
      · simp only [SpecsX86.Heap.union] at h12n
        cases h1g : h1.frag γ k with
        | none => rw [h1g] at h12n; exact .inl h12n
        | some _ => rw [h1g] at h12n; cases h12n
      · exact .inr h3n
    · rcases hc with ⟨h2a, h3f⟩ | ⟨h3a, h2f⟩
      · apply hd12_3.2.2.2 γ mm k v (.inl ⟨?_, h3f⟩)
        rcases hd12.2.1 γ with h1n | h2n
        · simp [SpecsX86.Heap.union, h1n, h2a]
        · rw [h2n] at h2a; cases h2a
      · apply hd12_3.2.2.2 γ mm k v (.inr ⟨h3a, ?_⟩)
        rcases hd12.2.2.1 γ k with h1n | h2n
        · simp [SpecsX86.Heap.union, h1n, h2f]
        · rw [h2n] at h2f; cases h2f
  have hd1_23 : h1.Disjoint (h2.union h3) := by
    refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ mm k v hc => ?_⟩
    · cases h1a : h1.phys a with
      | none => exact .inl rfl
      | some c1 =>
        rcases hd12.1 a with h1n | h2n | ⟨v, h1v, h2v⟩
        · rw [h1n] at h1a; cases h1a
        · rcases hd12_3.1 a with h12n | h3n | ⟨v, h12v, h3v⟩
          · rw [hsub1 a c1 h1a] at h12n; cases h12n
          · exact .inr (.inl (by simp [SpecsX86.Heap.union, h2n, h3n]))
          · rw [hsub1 a c1 h1a] at h12v; injection h12v with hc; subst hc
            exact .inr (.inr ⟨v, rfl, by simp [SpecsX86.Heap.union, h2n, h3v]⟩)
        · rw [h1v] at h1a; injection h1a with hc; subst hc
          exact .inr (.inr ⟨v, rfl, by simp [SpecsX86.Heap.union, h2v]⟩)
    · rcases hd12.2.1 γ with h1n | h2n
      · exact .inl h1n
      · rcases hd12_3.2.1 γ with h12n | h3n
        · simp only [SpecsX86.Heap.union] at h12n
          cases h1g : h1.auth γ with
          | none => exact .inl rfl
          | some _ => rw [h1g] at h12n; cases h12n
        · exact .inr (by simp [SpecsX86.Heap.union, h2n, h3n])
    · rcases hd12.2.2.1 γ k with h1n | h2n
      · exact .inl h1n
      · rcases hd12_3.2.2.1 γ k with h12n | h3n
        · simp only [SpecsX86.Heap.union] at h12n
          cases h1g : h1.frag γ k with
          | none => exact .inl rfl
          | some _ => rw [h1g] at h12n; cases h12n
        · exact .inr (by simp [SpecsX86.Heap.union, h2n, h3n])
    · rcases hc with ⟨h1a, h23f⟩ | ⟨h23a, h1f⟩
      · simp only [SpecsX86.Heap.union] at h23f
        cases h2f : h2.frag γ k with
        | some v2 =>
          rw [h2f] at h23f; injection h23f with hv; subst hv
          exact hd12.2.2.2 γ mm k v2 (.inl ⟨h1a, h2f⟩)
        | none =>
          rw [h2f] at h23f
          exact hd12_3.2.2.2 γ mm k v (.inl ⟨by simp [SpecsX86.Heap.union, h1a], h23f⟩)
      · simp only [SpecsX86.Heap.union] at h23a
        cases h2a : h2.auth γ with
        | some m2 =>
          rw [h2a] at h23a; injection h23a with hm2; subst hm2
          exact hd12.2.2.2 γ m2 k v (.inr ⟨h2a, h1f⟩)
        | none =>
          rw [h2a] at h23a
          exact hd12_3.2.2.2 γ mm k v (.inr ⟨h23a, by simp [SpecsX86.Heap.union, h1f]⟩)
  have hu : (h1.union h2).union h3 = h1.union (h2.union h3) := by
    rcases h1 with ⟨p1, a1, f1⟩; rcases h2 with ⟨p2, a2, f2⟩; rcases h3 with ⟨p3, a3, f3⟩
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.mk.injEq]
    refine ⟨funext fun a => by cases p1 a <;> rfl,
      funext fun γ => by cases a1 γ <;> rfl,
      funext fun γ => funext fun k => by cases f1 γ k <;> rfl⟩
  rw [hu] at hm
  exact ⟨h1.union (h2.union h3), ⟨h1, h2.union h3, hd1_23, rfl, hp1, ⟨h2, h3, hd23, rfl, hp2, hp3⟩⟩, hm⟩

private theorem sep_drop_left_sat {m : X86.Memory} {P Q : SpecsX86.SepProp}
    (h : m ⊨ P ∗ Q) : m ⊨ Q := by
  rcases h with ⟨_, ⟨h1, h2, hd, rfl, _, hp2⟩, hm⟩
  refine ⟨h2, hp2, fun a c h2a => ?_, ?_⟩
  · apply hm.1 a c
    simp only [SpecsX86.Heap.union]
    rcases hd.1 a with h1n | h2n | ⟨v, h1v, h2v⟩
    · rw [h1n]; exact h2a
    · rw [h2n] at h2a; cases h2a
    · rw [h2v] at h2a; cases h2a; rw [h1v]
  · obtain ⟨⟨bound, hbound⟩, hfk, hag⟩ := hm.2
    refine ⟨⟨bound, fun γ hγ => ⟨?_, fun k => ?_⟩⟩, fun γ => ?_, fun γ mm k v h2a h2f => ?_⟩
    · have h0 := (hbound γ hγ).1
      simp only [SpecsX86.Heap.union] at h0
      cases h1a : h1.auth γ with
      | none => rw [h1a] at h0; exact h0
      | some _ => rw [h1a] at h0; cases h0
    · have h0 := (hbound γ hγ).2 k
      simp only [SpecsX86.Heap.union] at h0
      cases h1f : h1.frag γ k with
      | none => rw [h1f] at h0; exact h0
      | some _ => rw [h1f] at h0; cases h0
    · obtain ⟨bk, hbk⟩ := hfk γ
      refine ⟨bk, fun k hk => ?_⟩
      have h0 := hbk k hk
      simp only [SpecsX86.Heap.union] at h0
      cases h1f : h1.frag γ k with
      | none => rw [h1f] at h0; exact h0
      | some _ => rw [h1f] at h0; cases h0
    · apply hag γ mm k v
      · rcases hd.2.1 γ with h1n | h2n
        · simp [SpecsX86.Heap.union, h1n, h2a]
        · rw [h2n] at h2a; cases h2a
      · rcases hd.2.2.1 γ k with h1n | h2n
        · simp [SpecsX86.Heap.union, h1n, h2f]
        · rw [h2n] at h2f; cases h2f

private theorem bv_getLsbD_extract_of_lt {n : Nat} {v : BitVec n} {s w k : Nat}
    (hk : k < w) : (v.extractLsb' s w).getLsbD k = v.getLsbD (s + k) := by
  simp [hk]

private theorem read64_eq_of_sat_pointsTo64 {m : X86.Memory} {a v : BitVec 64}
    {Q : SpecsX86.SepProp} (hsat : m ⊨ (a ↦₆₄ v) ∗ Q) :
    m.read64 a = v := by
  unfold SpecsX86.pointsTo64 at hsat
  have h0sat := sep_assoc_sat hsat
  have hb0 := read8_eq_of_sat_pointsTo8 h0sat
  have h1sat := sep_assoc_sat (sep_drop_left_sat h0sat)
  have hb1 := read8_eq_of_sat_pointsTo8 h1sat
  have h2sat := sep_assoc_sat (sep_drop_left_sat h1sat)
  have hb2 := read8_eq_of_sat_pointsTo8 h2sat
  have h3sat := sep_assoc_sat (sep_drop_left_sat h2sat)
  have hb3 := read8_eq_of_sat_pointsTo8 h3sat
  have h4sat := sep_assoc_sat (sep_drop_left_sat h3sat)
  have hb4 := read8_eq_of_sat_pointsTo8 h4sat
  have h5sat := sep_assoc_sat (sep_drop_left_sat h4sat)
  have hb5 := read8_eq_of_sat_pointsTo8 h5sat
  have h6sat := sep_assoc_sat (sep_drop_left_sat h5sat)
  have hb6 := read8_eq_of_sat_pointsTo8 h6sat
  have hb7 := read8_eq_of_sat_pointsTo8 (sep_drop_left_sat h6sat)
  simp only [AsmCore.Mem.read64, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  ext k hk
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append]
  repeat (first | (rw [bv_getLsbD_extract_of_lt (by omega)]; congr 1; omega) | split)

/-- Every `subroutine_ct_declass_with` contract under `EnvModel.ofProgram prog` implies the
    functional-correctness Hoare triple `subroutine_ok_with` (when `validLayout` holds). -/
theorem subroutine_ok_with_of_declass {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {prog : Program} {abi : AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {leak : (p : Pub) → Sec p → List Declass}
    {entryInv : X86.State → Prop}
    (hct : subroutine_ct_declass_with model (.ofProgram prog) abi codeLoaded entry_rip
      validLayout spec leak entryInv)
    (hlayout : ∀ rsp loc p, validLayout rsp loc p) :
    subroutine_ok_with abi prog codeLoaded entry_rip spec
      (fun s0 => entryInv s0 ∧ model.Entry s0) := by
  rcases hct with ⟨_sites, hdec⟩
  intro retAddr ⟨loc, ⟨p, s⟩⟩ R s0 hsysv ⟨hinv, hmod⟩ hcode hpre
  have hret : (CallEnv.ofState s0).retAddr = retAddr := read64_eq_of_sat_pointsTo64 hpre
  obtain ⟨_trace, _exit, _status, hreal, _⟩ :=
    hdec () trivial (CallEnv.ofState s0) () loc p (hlayout _ _ _) (leak p s) ⟨s, rfl⟩
  have hpre' : s0.mem ⊨ ((CallEnv.ofState s0).rsp ↦₆₄ (CallEnv.ofState s0).retAddr) ∗
      spec.pre (loc, ⟨p, s⟩) s0 ∗ R := by
    rw [hret]; simpa [CallEnv.ofState] using hpre
  have hM := modelStepReaches_of_declassReaches_false (ofProgram_standardNonSvc prog)
    (hreal s R s0 rfl ⟨hsysv, rfl, hmod, hinv, hcode⟩ rfl hpre')
  exact stepReaches_of_modelStepReaches hM (fun _ _ hd => by simpa [hret] using hd.1)

/-- `ComputesCT` under `EnvModel.ofProgram prog` implies `subroutine_ok_with`. -/
theorem computesCT_implies_subroutine_ok_with {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {prog : Program}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : X86.State → Prop}
    (hct : ComputesCT model (.ofProgram prog) codeLoaded entry_rip f enc abi entryInv)
    (hlayout : ∀ rsp loc p, enc.validLayout rsp loc p) :
    subroutine_ok_with abi prog codeLoaded entry_rip (enc.toSpec f)
      (fun s0 => entryInv s0 ∧ model.Entry s0) :=
  subroutine_ok_with_of_declass
    ((subroutine_ct_iff_declass_nil (ofProgram_standardNonSvc prog)).mp hct.2) hlayout

/-! ### 7a. Oracle Completeness for `EnvModel.linuxAlloc` and `EnvModel.linuxAllocRand` -/

private theorem allPerm_of_perm_eq {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.allPerm f addr n = m₂.allPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.allPerm, hp addr, allPerm_of_perm_eq hp f (addr + 1#64) n]

private theorem allAnon_of_isAnon_eq {m₁ m₂ : X86.Memory} (ha : ∀ a, m₁.isAnon a = m₂.isAnon a)
    (addr : BitVec 64) :
    ∀ n, m₁.allAnon addr n = m₂.allAnon addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.allAnon, ha addr, allAnon_of_isAnon_eq ha (addr + 1#64) n]

private theorem countPerm_of_perm_eq {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countPerm f addr n = m₂.countPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.countPerm, hp addr, countPerm_of_perm_eq hp f (addr + 1#64) n]

private theorem countDataRw_of_perm_eq {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (isStack : BitVec 64 → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countDataRw isStack addr n = m₂.countDataRw isStack addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.countDataRw, hp addr, countDataRw_of_perm_eq hp isStack (addr + 1#64) n]

private theorem validMmapAddr_of_perm_eq {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (vaLim : Nat) (base : BitVec 64) (size : Nat) :
    AsmCore.ValidMmapAddr vaLim m₁ base size ↔ AsmCore.ValidMmapAddr vaLim m₂ base size := by
  simp only [AsmCore.ValidMmapAddr, AsmCore.Mem.canMap, allPerm_of_perm_eq hp]

private theorem unmapNonFrozen_perm_eq {m₁ m₂ : X86.Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m₁.unmapNonFrozen base len).perm a = (m₂.unmapNonFrozen base len).perm a := by
  have h : ∀ m : X86.Memory, (m.unmapNonFrozen base len).perm a =
      if ((a - base).toNat < len && !(m.perm a).frozen) = true then none else m.perm a := fun m => by
    by_cases hc : ((a - base).toNat < len && !(m.perm a).frozen) = true
    · rw [ite_eq_left hc]
      have hcell : (m.unmapNonFrozen base len).cells a = none := by
        dsimp only [AsmCore.Mem.unmapNonFrozen]; rw [ite_eq_left hc]
      simp only [AsmCore.Mem.perm, hcell]
    · rw [ite_eq_right hc]
      have hcell : (m.unmapNonFrozen base len).cells a = m.cells a := by
        dsimp only [AsmCore.Mem.unmapNonFrozen]; rw [ite_eq_right hc]
      simp only [AsmCore.Mem.perm, hcell]
  rw [h m₁, h m₂, hp a]

private theorem ite_transfer {c₁ c₂ t₁ e₁ t₂ e₂ : Prop} [Decidable c₁] [Decidable c₂]
    (h : if c₁ then t₁ else e₁) (hc : c₁ ↔ c₂) (ht : t₁ → t₂) (he : e₁ → e₂) :
    if c₂ then t₂ else e₂ := by
  by_cases h₂ : c₂
  · rw [ite_eq_left (hc.mpr h₂)] at h; rw [ite_eq_left h₂]; exact ht h
  · rw [ite_eq_right (fun h₁ => h₂ (hc.mp h₁))] at h; rw [ite_eq_right h₂]; exact he h

private theorem ite_ex_imp {α : Type} {c : Prop} [Decidable c] {P : α → Prop}
    {t₁ e₁ : Prop} {t₂ e₂ : α → Prop}
    (h : if c then t₁ else e₁)
    (ht : t₁ → ∃ r, P r ∧ t₂ r)
    (he : e₁ → ∃ r, P r ∧ e₂ r) :
    ∃ r, P r ∧ (if c then t₂ r else e₂ r) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    obtain ⟨r, hp, hr⟩ := ht h
    exact ⟨r, hp, by rw [ite_eq_left hc]; exact hr⟩
  · rw [ite_eq_right hc] at h
    obtain ⟨r, hp, hr⟩ := he h
    exact ⟨r, hp, by rw [ite_eq_right hc]; exact hr⟩

private theorem or_ex_imp {α : Type} {P : α → Prop} {a₁ b₁ : Prop} {a₂ b₂ : α → Prop}
    (h : a₁ ∨ b₁)
    (ha : a₁ → ∃ r, P r ∧ a₂ r)
    (hb : b₁ → ∃ r, P r ∧ b₂ r) :
    ∃ r, P r ∧ (a₂ r ∨ b₂ r) := by
  rcases h with h | h
  · obtain ⟨r, hp, hr⟩ := ha h; exact ⟨r, hp, .inl hr⟩
  · obtain ⟨r, hp, hr⟩ := hb h; exact ⟨r, hp, .inr hr⟩

private def SameSyscallOutcome (r₁ r₂ : AsmCore.SyscallResult) : Prop :=
  r₂.status = r₁.status ∧ r₂.writeRet = r₁.writeRet ∧ r₂.ret = r₁.ret

private def IsAllocSyscallStatus (r : AsmCore.SyscallResult) : Prop :=
  (r.status = .Running ∧ r.writeRet = true) ∨
  r.status = .OutOfMemory ∨
  ∃ msg, r.status = .Exception msg

private theorem execMmapRel_mono {abi : AsmCore.SyscallAbi} {args : AsmCore.SyscallArgs}
    {m : X86.Memory} {os : AsmCore.LinuxOsState} {p q : AsmCore.SyscallResult → Prop}
    (himp : ∀ r, p r → q r) (h : AsmCore.execMmapRel abi args m os p) :
    AsmCore.execMmapRel abi args m os q := by
  dsimp only [AsmCore.execMmapRel] at h ⊢
  split
  · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
  · rename_i hc; rw [ite_eq_right hc] at h
    split
    · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
    · rename_i hc; rw [ite_eq_right hc] at h
      split
      · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
      · rename_i hc; rw [ite_eq_right hc] at h
        split
        · rename_i hc; rw [ite_eq_left hc] at h
          split
          · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
          · rename_i hc; rw [ite_eq_right hc] at h
            split
            · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
            · rename_i hc; rw [ite_eq_right hc] at h
              split
              · rename_i hc; rw [ite_eq_left hc] at h
                split
                · rename_i hc; rw [ite_eq_left hc] at h
                  rcases h with h1 | h2 | h3
                  · exact Or.inl (himp _ h1)
                  · exact Or.inr (Or.inl (himp _ h2))
                  · exact Or.inr (Or.inr (himp _ h3))
                · rename_i hc; rw [ite_eq_right hc] at h; exact himp _ h
              · rename_i hc; rw [ite_eq_right hc] at h
                split
                · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
                · rename_i hc; rw [ite_eq_right hc] at h; exact himp _ h
        · rename_i hc; rw [ite_eq_right hc] at h
          split
          · rename_i hc; rw [ite_eq_left hc] at h
            split
            · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
            · rename_i hc; rw [ite_eq_right hc] at h
              split
              · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
              · rename_i hc; rw [ite_eq_right hc] at h; exact himp _ h
          · rename_i hc; rw [ite_eq_right hc] at h
            rcases h with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
            · exact .inl ⟨b, hb, himp _ hp⟩
            · exact .inr ⟨hn, himp _ hp⟩

private theorem execMremapRel_mono {abi : AsmCore.SyscallAbi} {args : AsmCore.SyscallArgs}
    {m : X86.Memory} {os : AsmCore.LinuxOsState} {p q : AsmCore.SyscallResult → Prop}
    (himp : ∀ r, p r → q r) (h : AsmCore.execMremapRel abi args m os p) :
    AsmCore.execMremapRel abi args m os q := by
  unfold AsmCore.execMremapRel at h ⊢
  change (if _ then _ else _) at h ⊢
  refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
  refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
  refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
  rcases h with h | h
  · exact .inl (himp _ h)
  · right
    change (if _ then _ else _) at h ⊢
    refine ite_transfer h Iff.rfl (fun h => ?_) (fun h => ?_)
    · refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      exact ite_transfer h Iff.rfl (himp _) (himp _)
    · refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      rcases h with h | h
      · exact .inl (himp _ h)
      · right
        change (if _ then _ else _) at h ⊢
        refine ite_transfer h Iff.rfl (fun h => ?_) (fun h => ?_)
        · refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
          refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
          refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
          exact ite_transfer h Iff.rfl (himp _) (himp _)
        · refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
          change (_ ∨ _) at h ⊢
          rcases h with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
          · exact .inl ⟨b, hb, himp _ hp⟩
          · exact .inr ⟨hn, himp _ hp⟩

private theorem execMmapAt_outcome_eq
    {m₁ m₂ base₁ base₂ : X86.Memory} {os₁ os₂ : AsmCore.LinuxOsState}
    {base : BitVec 64} {size : Nat} {prot : BitVec 64}
    {reclaimed oldMapped oldData : Nat}
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm) :
    let r₁ := AsmCore.execMmapAt m₁ os₁ base size prot base₁ reclaimed oldMapped oldData
    let r₂ := AsmCore.execMmapAt m₂ os₂ base size prot base₂ reclaimed oldMapped oldData
    IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂ := by
  have has : ∀ n, os₁.rlimitAsExceeded n = os₂.rlimitAsExceeded n := fun n => by
    simp only [AsmCore.LinuxOsState.rlimitAsExceeded, hrlim, htot]
  have hda : ∀ n, os₁.rlimitDataExceeded n = os₂.rlimitDataExceeded n := fun n => by
    simp only [AsmCore.LinuxOsState.rlimitDataExceeded, hrlim, hdata]
  dsimp only [AsmCore.execMmapAt]
  simp only [has, hda, hphys]
  split
  · split <;> exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · split
      · exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      · split
        · exact ⟨.inr (.inl rfl), rfl, rfl, rfl⟩
        · exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem execMmapRel_exists_res {abi : AsmCore.SyscallAbi} {args : AsmCore.SyscallArgs}
    {m : X86.Memory} {os : AsmCore.LinuxOsState} {P : AsmCore.SyscallResult → Prop}
    (h : AsmCore.execMmapRel abi args m os P) :
    ∃ r, P r ∧ AsmCore.execMmapRel abi args m os (· = r) := by
  dsimp only [AsmCore.execMmapRel] at h ⊢
  split at h
  · rename_i hc1; exact ⟨_, h, by rw [ite_eq_left hc1]⟩
  · rename_i hc1
    split at h
    · rename_i hc2; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_left hc2]⟩
    · rename_i hc2
      split at h
      · rename_i hc2b; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc2b]⟩
      · rename_i hc2b
        split at h
        · rename_i hc3n
          split at h
          · rename_i hn1; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc3n, ite_eq_left hn1]⟩
          · rename_i hn1
            split at h
            · rename_i hn2; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc3n, ite_eq_right hn1, ite_eq_left hn2]⟩
            · rename_i hn2
              split at h
              · rename_i hn3
                split at h
                · rename_i hn4
                  rcases h with h1 | h2 | h3
                  · exact ⟨_, h1, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc3n, ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hn3, ite_eq_left hn4]; exact Or.inl rfl⟩
                  · exact ⟨_, h2, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc3n, ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hn3, ite_eq_left hn4]; exact Or.inr (Or.inl rfl)⟩
                  · exact ⟨_, h3, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc3n, ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hn3, ite_eq_left hn4]; exact Or.inr (Or.inr rfl)⟩
                · rename_i hn4; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc3n, ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hn3, ite_eq_right hn4]⟩
              · rename_i hn3
                split at h
                · rename_i hn4; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc3n, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_left hn4]⟩
                · rename_i hn4; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc3n, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4]⟩
        · rename_i hc3n
          split at h
          · rename_i hc3
            split at h
            · rename_i hc4; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc3n, ite_eq_left hc3, ite_eq_left hc4]⟩
            · rename_i hc4
              split at h
              · rename_i hc5; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc3n, ite_eq_left hc3, ite_eq_right hc4, ite_eq_left hc5]⟩
              · rename_i hc5; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc3n, ite_eq_left hc3, ite_eq_right hc4, ite_eq_right hc5]⟩
          · rename_i hc3
            rcases h with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
            · exact ⟨_, hp, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc3n, ite_eq_right hc3]; exact .inl ⟨b, hb, rfl⟩⟩
            · exact ⟨_, hp, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc3n, ite_eq_right hc3]; exact .inr ⟨hn, rfl⟩⟩

private theorem execMremapRel_exists_res {abi : AsmCore.SyscallAbi} {args : AsmCore.SyscallArgs}
    {m : X86.Memory} {os : AsmCore.LinuxOsState} {P : AsmCore.SyscallResult → Prop}
    (h : AsmCore.execMremapRel abi args m os P) :
    ∃ r, P r ∧ AsmCore.execMremapRel abi args m os (· = r) := by
  unfold AsmCore.execMremapRel at h ⊢
  change (if _ then _ else _) at h
  change ∃ r, P r ∧ @ite Prop _ _ _ _
  refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
  refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
  refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
  refine or_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
  change (if _ then _ else _) at h
  change ∃ r, P r ∧ @ite Prop _ _ _ _
  refine ite_ex_imp h (fun h => ?_) (fun h => ?_)
  · refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    exact ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩)
  · refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine or_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    change (if _ then _ else _) at h
    change ∃ r, P r ∧ @ite Prop _ _ _ _
    refine ite_ex_imp h (fun h => ?_) (fun h => ?_)
    · refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
      refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
      refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
      exact ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩)
    · refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
      change (_ ∨ _) at h
      change ∃ r, P r ∧ (_ ∨ _)
      refine or_ex_imp h (fun ⟨b, hb, hp⟩ => ⟨_, hp, b, hb, rfl⟩) (fun ⟨hn, hp⟩ => ⟨_, hp, hn, rfl⟩)

private theorem execMmapRel_transfer_post
    {abi : AsmCore.SyscallAbi} {args₁ args₂ : AsmCore.SyscallArgs}
    {m₁ m₂ : X86.Memory} {os₁ os₂ : AsmCore.LinuxOsState} {post₁ : AsmCore.SyscallResult → Prop}
    (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hstk  : os₁.isStackByte = os₂.isStackByte)
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1)
    (ha2 : args₁.a2 = args₂.a2) (ha3 : args₁.a3 = args₂.a3) (ha5 : args₁.a5 = args₂.a5)
    (h1 : AsmCore.execMmapRel abi args₁ m₁ os₁ post₁) :
    AsmCore.execMmapRel abi args₂ m₂ os₂ (fun r₂ =>
      ∃ r₁, post₁ r₁ ∧ IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂) := by
  dsimp only [AsmCore.execMmapRel] at h1 ⊢
  rw [ha0, ha1, ha2, ha3, ha5] at h1
  split
  · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩
  · rename_i hc; rw [ite_eq_right hc] at h1
    split
    · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · rename_i hc; rw [ite_eq_right hc] at h1
      split
      · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      · rename_i hc; rw [ite_eq_right hc] at h1
        split
        · rename_i hc; rw [ite_eq_left hc] at h1
          split
          · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
          · rename_i hc; rw [ite_eq_right hc] at h1
            split
            · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
            · rename_i hc; rw [ite_eq_right hc] at h1
              have hcm : m₁.canMap args₂.a0 (AsmCore.pageAlignUp args₂.a1.toNat) =
                  m₂.canMap args₂.a0 (AsmCore.pageAlignUp args₂.a1.toNat) := by
                simp only [AsmCore.Mem.canMap, allPerm_of_perm_eq hperm]
              rw [hcm] at h1
              split
              · rename_i hc; rw [ite_eq_left hc] at h1
                split
                · rename_i hc; rw [ite_eq_left hc] at h1
                  rcases h1 with h1 | h1 | h1
                  · exact Or.inl ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
                  · exact Or.inr (Or.inl ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
                  · exact Or.inr (Or.inr ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
                · rename_i hc; rw [ite_eq_right hc] at h1; exact ⟨_, h1, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩
              · rename_i hc; rw [ite_eq_right hc] at h1
                split
                · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
                · rename_i hc; rw [ite_eq_right hc] at h1
                  exact ⟨_, h1, execMmapAt_outcome_eq hphys hrlim htot hdata⟩
        · rename_i hc; rw [ite_eq_right hc] at h1
          split
          · rename_i hc; rw [ite_eq_left hc] at h1
            split
            · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩
            · rename_i hc; rw [ite_eq_right hc] at h1
              rw [allPerm_of_perm_eq hperm] at h1
              split
              · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩
              · rename_i hc; rw [ite_eq_right hc] at h1
                rw [countPerm_of_perm_eq hperm, countDataRw_of_perm_eq hperm, hstk,
                  show m₁.countRw args₂.a0 (AsmCore.pageAlignUp args₂.a1.toNat) =
                    m₂.countRw args₂.a0 (AsmCore.pageAlignUp args₂.a1.toNat) from
                    countPerm_of_perm_eq hperm _ _ _] at h1
                exact ⟨_, h1, execMmapAt_outcome_eq hphys hrlim htot hdata⟩
          · rename_i hc; rw [ite_eq_right hc] at h1
            rcases h1 with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
            · exact .inl ⟨b, (validMmapAddr_of_perm_eq hperm _ _ _).mp hb,
                ⟨_, hp, execMmapAt_outcome_eq hphys hrlim htot hdata⟩⟩
            · have hn₂ : ¬ ∃ b, AsmCore.ValidMmapAddr abi.userVaLimit.toNat m₂ b
                  (AsmCore.pageAlignUp args₂.a1.toNat) := fun ⟨b, hb⟩ =>
                hn ⟨b, (validMmapAddr_of_perm_eq hperm _ _ _).mpr hb⟩
              exact .inr ⟨hn₂, ⟨_, hp, .inr (.inl rfl), rfl, rfl, rfl⟩⟩

private theorem execMremapRel_transfer_post
    {abi : AsmCore.SyscallAbi} {args₁ args₂ : AsmCore.SyscallArgs}
    {m₁ m₂ : X86.Memory} {os₁ os₂ : AsmCore.LinuxOsState} {post₁ : AsmCore.SyscallResult → Prop}
    (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (hanon : ∀ a, m₁.isAnon a = m₂.isAnon a)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hstk  : os₁.isStackByte = os₂.isStackByte)
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1)
    (ha2 : args₁.a2 = args₂.a2) (ha3 : args₁.a3 = args₂.a3)
    (h1 : AsmCore.execMremapRel abi args₁ m₁ os₁ post₁) :
    AsmCore.execMremapRel abi args₂ m₂ os₂ (fun r₂ =>
      ∃ r₁, post₁ r₁ ∧ IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂) := by
  have has : ∀ n, os₁.rlimitAsExceeded n = os₂.rlimitAsExceeded n := fun n => by
    simp only [AsmCore.LinuxOsState.rlimitAsExceeded, hrlim, htot]
  have hda : ∀ n, os₁.rlimitDataExceeded n = os₂.rlimitDataExceeded n := fun n => by
    simp only [AsmCore.LinuxOsState.rlimitDataExceeded, hrlim, hdata]
  have hcan : ∀ a n, m₁.canMap a n = m₂.canMap a n := fun a n => allPerm_of_perm_eq hperm _ a n
  unfold AsmCore.execMremapRel at h1 ⊢
  change (if _ then _ else _) at h1 ⊢
  rw [ha0, ha1, ha2, ha3] at h1
  refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
  refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
  refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
  rcases h1 with h1 | h1
  · exact .inl ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · right
    change (if _ then _ else _) at h1 ⊢
    refine ite_transfer h1 Iff.rfl (fun h1 => ?_) (fun h1 => ?_)
    · refine ite_transfer h1 (by simp only [hcan])
        (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
      refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
      exact ite_transfer h1 Iff.rfl
        (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
        (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
    · refine ite_transfer h1 (by simp only [allPerm_of_perm_eq hperm])
        (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
      refine ite_transfer h1 (by simp only [hcan])
        (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
      refine ite_transfer h1 (by simp only [allPerm_of_perm_eq hperm])
        (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
      refine ite_transfer h1 (by simp only [allAnon_of_isAnon_eq hanon])
        (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
      rcases h1 with h1 | h1
      · exact .inl ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      · right
        change (if _ then _ else _) at h1 ⊢
        refine ite_transfer h1 Iff.rfl (fun h1 => ?_) (fun h1 => ?_)
        · refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
          refine ite_transfer h1 (by simp only [hcan])
            (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
          refine ite_transfer h1 (by simp only [has, hda, hstk])
            (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
          exact ite_transfer h1 (by simp only [hphys])
            (fun h => ⟨_, h, .inr (.inl rfl), rfl, rfl, rfl⟩)
            (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
        · refine ite_transfer h1 (by simp only [has, hda, hstk])
            (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
          change (_ ∨ _) at h1 ⊢
          rcases h1 with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
          · refine .inl ⟨b, (validMmapAddr_of_perm_eq (unmapNonFrozen_perm_eq hperm _ _) _ _ _).mp hb, ?_⟩
            by_cases hc : (!decide (AsmCore.pageAlignUp args₂.a2.toNat ≤ os₂.physMemAvail + AsmCore.pageAlignUp args₂.a1.toNat)) = true
            · have hc1 : (!decide (AsmCore.pageAlignUp args₂.a2.toNat ≤ os₁.physMemAvail + AsmCore.pageAlignUp args₂.a1.toNat)) = true := by
                rwa [hphys]
              rw [ite_eq_left hc]; rw [ite_eq_left hc1] at hp
              exact ⟨_, hp, .inr (.inl rfl), rfl, rfl, rfl⟩
            · have hc1 : ¬ (!decide (AsmCore.pageAlignUp args₂.a2.toNat ≤ os₁.physMemAvail + AsmCore.pageAlignUp args₂.a1.toNat)) = true := by
                rwa [hphys]
              rw [ite_eq_right hc]; rw [ite_eq_right hc1] at hp
              exact ⟨_, hp, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
          · have hn₂ : ¬ ∃ b, AsmCore.ValidMmapAddr abi.userVaLimit.toNat
                (m₂.unmapNonFrozen (abi.untagAddr args₂.a0)
                  (AsmCore.pageAlignUp args₂.a1.toNat))
                b (AsmCore.pageAlignUp args₂.a2.toNat) := fun ⟨b, hb⟩ =>
              hn ⟨b, (validMmapAddr_of_perm_eq
                (unmapNonFrozen_perm_eq hperm _ _) _ _ _).mpr hb⟩
            exact .inr ⟨hn₂, ⟨_, hp, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩⟩

private theorem execMmapRel_outcome_transfer
    {abi : AsmCore.SyscallAbi} {args₁ args₂ : AsmCore.SyscallArgs}
    {m₁ m₂ : X86.Memory} {os₁ os₂ : AsmCore.LinuxOsState} {post₁ : AsmCore.SyscallResult → Prop}
    (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hstk  : os₁.isStackByte = os₂.isStackByte)
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1)
    (ha2 : args₁.a2 = args₂.a2) (ha3 : args₁.a3 = args₂.a3) (ha5 : args₁.a5 = args₂.a5)
    (h1 : AsmCore.execMmapRel abi args₁ m₁ os₁ post₁) :
    ∃ r₁ r₂, post₁ r₁ ∧ AsmCore.execMmapRel abi args₂ m₂ os₂ (· = r₂) ∧
      IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂ := by
  obtain ⟨r₂, ⟨r₁, hp₁, hstat, hsame⟩, hrel₂⟩ :=
    execMmapRel_exists_res (execMmapRel_transfer_post hperm hphys hrlim htot hdata hstk ha0 ha1 ha2 ha3 ha5 h1)
  exact ⟨r₁, r₂, hp₁, hrel₂, hstat, hsame⟩

private theorem execMremapRel_outcome_transfer
    {abi : AsmCore.SyscallAbi} {args₁ args₂ : AsmCore.SyscallArgs}
    {m₁ m₂ : X86.Memory} {os₁ os₂ : AsmCore.LinuxOsState} {post₁ : AsmCore.SyscallResult → Prop}
    (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (hanon : ∀ a, m₁.isAnon a = m₂.isAnon a)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hstk  : os₁.isStackByte = os₂.isStackByte)
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1)
    (ha2 : args₁.a2 = args₂.a2) (ha3 : args₁.a3 = args₂.a3)
    (h1 : AsmCore.execMremapRel abi args₁ m₁ os₁ post₁) :
    ∃ r₁ r₂, post₁ r₁ ∧ AsmCore.execMremapRel abi args₂ m₂ os₂ (· = r₂) ∧
      IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂ := by
  obtain ⟨r₂, ⟨r₁, hp₁, hstat, hsame⟩, hrel₂⟩ :=
    execMremapRel_exists_res (execMremapRel_transfer_post hperm hanon hphys hrlim htot hdata hstk ha0 ha1 ha2 ha3 h1)
  exact ⟨r₁, r₂, hp₁, hrel₂, hstat, hsame⟩

private def allocOutcomeOfState (s : X86.State) : AllocOutcome :=
  match s.status with
  | .Running => .ret (s.readReg64 .rax)
  | .OutOfMemory => .oom
  | _ => .trap

private theorem allocOutcomeOfState_matches_of_status {s s' : X86.State}
    {r : AsmCore.SyscallResult} {rcx' r11' : BitVec 64}
    (hs' : s' = ((wrapSvcState s (X86.applySyscallResult s r)).writeReg64 .rcx rcx').writeReg64 .r11 r11')
    (hstat : IsAllocSyscallStatus r) :
    (allocOutcomeOfState s').Matches s' := by
  subst hs'
  rcases hstat with ⟨hr, _⟩ | hoom | ⟨msg, hex⟩
  · have hst : (((wrapSvcState s (X86.applySyscallResult s r)).writeReg64 .rcx rcx').writeReg64 .r11 r11').status = .Running := by
      simp only [X86.applySyscallResult, wrapSvcState, hr]
      cases r.writeRet <;> cases r.advancePc <;> rfl
    simp [allocOutcomeOfState, AllocOutcome.Matches, hst]
  · have hst : (((wrapSvcState s (X86.applySyscallResult s r)).writeReg64 .rcx rcx').writeReg64 .r11 r11').status = .OutOfMemory := by
      simp only [X86.applySyscallResult, wrapSvcState, hoom]
      cases r.writeRet <;> cases r.advancePc <;> rfl
    simp [allocOutcomeOfState, AllocOutcome.Matches, hst]
  · have hst : (((wrapSvcState s (X86.applySyscallResult s r)).writeReg64 .rcx rcx').writeReg64 .r11 r11').status = .Exception msg := by
      simp only [X86.applySyscallResult, wrapSvcState, hex]
      cases r.writeRet <;> cases r.advancePc <;> rfl
    simp only [allocOutcomeOfState, AllocOutcome.Matches, hst]
    exact ⟨msg, rfl⟩

private theorem allocOutcomeOfState_transfer_matches {s₁ s₂ s₁' s₂' : X86.State}
    {r₁ r₂ : AsmCore.SyscallResult} {rcx₁' r11₁' rcx₂' r11₂' : BitVec 64}
    (hs₁' : s₁' = ((wrapSvcState s₁ (X86.applySyscallResult s₁ r₁)).writeReg64 .rcx rcx₁').writeReg64 .r11 r11₁')
    (hs₂' : s₂' = ((wrapSvcState s₂ (X86.applySyscallResult s₂ r₂)).writeReg64 .rcx rcx₂').writeReg64 .r11 r11₂')
    (hstat : IsAllocSyscallStatus r₁) (hsame : SameSyscallOutcome r₁ r₂) :
    (allocOutcomeOfState s₁').Matches s₂' := by
  subst hs₁' hs₂'
  rcases hsame with ⟨hstat_eq, hwr_eq, hret_eq⟩
  rcases hstat with ⟨hr, hwr⟩ | hoom | ⟨msg, hex⟩
  · have hr₂ : r₂.status = .Running := hstat_eq.trans hr
    have hwr₂ : r₂.writeRet = true := hwr_eq.trans hwr
    have hst1 : (((wrapSvcState s₁ (X86.applySyscallResult s₁ r₁)).writeReg64 .rcx rcx₁').writeReg64 .r11 r11₁').status = .Running := by
      simp only [X86.applySyscallResult, wrapSvcState, hr]
      cases r₁.writeRet <;> cases r₁.advancePc <;> rfl
    have hst2 : (((wrapSvcState s₂ (X86.applySyscallResult s₂ r₂)).writeReg64 .rcx rcx₂').writeReg64 .r11 r11₂').status = .Running := by
      simp only [X86.applySyscallResult, wrapSvcState, hr₂]
      cases r₂.writeRet <;> cases r₂.advancePc <;> rfl
    have hrax1 : (((wrapSvcState s₁ (X86.applySyscallResult s₁ r₁)).writeReg64 .rcx rcx₁').writeReg64 .r11 r11₁').readReg64 .rax = r₁.ret := by
      simp only [X86.applySyscallResult, wrapSvcState, hwr, ↓reduceIte]
      cases r₁.advancePc <;> simp [CpuState.setRip, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
    have hrax2 : (((wrapSvcState s₂ (X86.applySyscallResult s₂ r₂)).writeReg64 .rcx rcx₂').writeReg64 .r11 r11₂').readReg64 .rax = r₂.ret := by
      simp only [X86.applySyscallResult, wrapSvcState, hwr₂, ↓reduceIte]
      cases r₂.advancePc <;> simp [CpuState.setRip, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
    simp only [allocOutcomeOfState, hst1, AllocOutcome.Matches, hst2, hrax1, hrax2, hret_eq, and_self]
  · have hoom₂ : r₂.status = .OutOfMemory := hstat_eq.trans hoom
    have hst1 : (((wrapSvcState s₁ (X86.applySyscallResult s₁ r₁)).writeReg64 .rcx rcx₁').writeReg64 .r11 r11₁').status = .OutOfMemory := by
      simp only [X86.applySyscallResult, wrapSvcState, hoom]
      cases r₁.writeRet <;> cases r₁.advancePc <;> rfl
    have hst2 : (((wrapSvcState s₂ (X86.applySyscallResult s₂ r₂)).writeReg64 .rcx rcx₂').writeReg64 .r11 r11₂').status = .OutOfMemory := by
      simp only [X86.applySyscallResult, wrapSvcState, hoom₂]
      cases r₂.writeRet <;> cases r₂.advancePc <;> rfl
    simp [allocOutcomeOfState, hst1, AllocOutcome.Matches, hst2]
  · have hex₂ : r₂.status = .Exception msg := hstat_eq.trans hex
    have hst1 : (((wrapSvcState s₁ (X86.applySyscallResult s₁ r₁)).writeReg64 .rcx rcx₁').writeReg64 .r11 r11₁').status = .Exception msg := by
      simp only [X86.applySyscallResult, wrapSvcState, hex]
      cases r₁.writeRet <;> cases r₁.advancePc <;> rfl
    have hst2 : (((wrapSvcState s₂ (X86.applySyscallResult s₂ r₂)).writeReg64 .rcx rcx₂').writeReg64 .r11 r11₂').status = .Exception msg := by
      simp only [X86.applySyscallResult, wrapSvcState, hex₂]
      cases r₂.writeRet <;> cases r₂.advancePc <;> rfl
    simp only [allocOutcomeOfState, hst1, AllocOutcome.Matches, hst2]
    exact ⟨msg, rfl⟩

private theorem isAllocSvc_elim {prog : Program} {s : X86.State} (h : isAllocSvc prog s = true) :
    (∃ len, prog.fetchMem s.mem s.rip = some (.syscall, len)) ∧
    (s.readReg64 .rax = __NR_mmap ∨ s.readReg64 .rax = __NR_mremap) := by
  unfold isAllocSvc at h
  cases hf : prog.fetchMem s.mem s.rip with
  | none => rw [hf] at h; cases h
  | some p =>
    rcases p with ⟨inst, len⟩
    rw [hf] at h
    cases inst with
    | syscall =>
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact ⟨⟨len, rfl⟩, h⟩
    | _ => cases h

private theorem syscallPreState_args (len : Nat) (s : X86.State) :
    (syscallPreState len s).readReg64 .rax = s.readReg64 .rax ∧
    (syscallPreState len s).readReg64 .rdi = s.readReg64 .rdi ∧
    (syscallPreState len s).readReg64 .rsi = s.readReg64 .rsi ∧
    (syscallPreState len s).readReg64 .rdx = s.readReg64 .rdx ∧
    (syscallPreState len s).readReg64 .r10 = s.readReg64 .r10 ∧
    (syscallPreState len s).readReg64 .r8 = s.readReg64 .r8 ∧
    (syscallPreState len s).readReg64 .r9 = s.readReg64 .r9 ∧
    (syscallPreState len s).mem = s.mem ∧
    (syscallPreState len s).os = s.os := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;>
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]

private theorem step_alloc_outcome_transfer {tr₁ tr₂ : List X86.Effect} {s₁ s₁' s₂ : X86.State}
    (halloc₁ : isAllocSvc Program.alloc s₁ = true)
    (hstep₁ : X86.Step Program.alloc s₁ s₁')
    (hrun₂ : s₂.status = .Running) (halloc₂ : isAllocSvc Program.alloc s₂ = true)
    (hq : AllocQuery.ofState tr₁ s₁ = AllocQuery.ofState tr₂ s₂) :
    (allocOutcomeOfState s₁').Matches s₁' ∧
    ∃ s₂', X86.Step Program.alloc s₂ s₂' ∧ (allocOutcomeOfState s₁').Matches s₂' := by
  obtain ⟨⟨len₁, hf₁⟩, hnr₁⟩ := isAllocSvc_elim halloc₁
  obtain ⟨⟨len₂, hf₂⟩, _⟩ := isAllocSvc_elim halloc₂
  have hperm : ∀ a, s₁.mem.perm a = s₂.mem.perm a :=
    fun a => congrFun (congrArg AllocQuery.perm hq) a
  have hanon : ∀ a, s₁.mem.isAnon a = s₂.mem.isAnon a :=
    fun a => congrFun (congrArg AllocQuery.isAnon hq) a
  have hphys : s₁.os.physMemAvail = s₂.os.physMemAvail := congrArg AllocQuery.physMemAvail hq
  have hrlim : s₁.os.rlimits = s₂.os.rlimits := congrArg AllocQuery.rlimits hq
  have htot  : s₁.os.totalVm = s₂.os.totalVm := congrArg AllocQuery.totalVm hq
  have hdata : s₁.os.dataVm = s₂.os.dataVm := congrArg AllocQuery.dataVm hq
  have hstk  : s₁.os.isStackByte = s₂.os.isStackByte := congrArg AllocQuery.isStackByte hq
  have hnr_eq : s₁.readReg64 .rax = s₂.readReg64 .rax := congrArg AllocQuery.nr hq
  have ha0 : s₁.readReg64 .rdi = s₂.readReg64 .rdi := congrArg AllocQuery.a0 hq
  have ha1 : s₁.readReg64 .rsi = s₂.readReg64 .rsi := congrArg AllocQuery.a1 hq
  have ha2 : s₁.readReg64 .rdx = s₂.readReg64 .rdx := congrArg AllocQuery.a2 hq
  have ha3 : s₁.readReg64 .r10 = s₂.readReg64 .r10 := congrArg AllocQuery.a3 hq
  cases hstep₁ with
  | exec _ hf hnsvc _ _ =>
    rw [hf₁] at hf; injection hf with hf; exact absurd (Prod.mk.inj hf).1.symm hnsvc
  | exec_nondet _ hf hnondet _ =>
    rw [hf₁] at hf; injection hf with hf
    have h := (Prod.mk.inj hf).1
    rw [← h] at hnondet; cases hnondet
  | halt_unmapped _ hf _ => rw [hf₁] at hf; cases hf
  | extern _ he _ => rw [externAt?_none_of_fetchMem_some hf₁] at he; cases he
  | extern_fault _ he _ => rw [externAt?_none_of_fetchMem_some hf₁] at he; cases he
  | exec_svc _ hf hsvc =>
    rw [hf₁] at hf; injection hf with hf; rcases Prod.mk.inj hf with ⟨_, rfl⟩
    rcases hsvc with ⟨sRaw₁, rcx₁', r11₁', hrel₁, hs₁'⟩
    have hp1 := syscallPreState_args len₁ s₁
    have hp2 := syscallPreState_args len₂ s₂
    rcases hnr₁ with hnr₁ | hnr₁
    · have hnr₂ : s₂.readReg64 .rax = __NR_mmap := hnr_eq.symm.trans hnr₁
      have ha5 : s₁.readReg64 .r9 = s₂.readReg64 .r9 := by
        have h := congrArg AllocQuery.a5 hq
        simpa [AllocQuery.ofState, hnr₁, hnr₂] using h
      have hdisp₁ : X86.Syscall.alloc (syscallPreState len₁ s₁) sRaw₁ =
          X86.execMmapRel (syscallPreState len₁ s₁) sRaw₁ := by
        simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hp1.1, hnr₁]; rfl
      have hdisp₂ : ∀ sRaw₂, X86.Syscall.alloc (syscallPreState len₂ s₂) sRaw₂ =
          X86.execMmapRel (syscallPreState len₂ s₂) sRaw₂ := fun sRaw₂ => by
        simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hp2.1, hnr₂]; rfl
      change X86.Syscall.alloc (syscallPreState len₁ s₁) sRaw₁ at hrel₁
      rw [hdisp₁] at hrel₁
      unfold X86.execMmapRel X86.liftRel at hrel₁
      obtain ⟨r₁, r₂, hsRaw₁, hrel₂, hstat, hsame⟩ :=
        execMmapRel_outcome_transfer
          (args₂ := x86Args (syscallPreState len₂ s₂))
          (m₁ := (syscallPreState len₁ s₁).mem) (m₂ := (syscallPreState len₂ s₂).mem)
          (os₁ := (syscallPreState len₁ s₁).os) (os₂ := (syscallPreState len₂ s₂).os)
          (by simpa [hp1.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.1] using hperm)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using hphys)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using hrlim)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using htot)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using hdata)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using hstk)
          (by simpa [x86Args, hp1.2.1, hp2.2.1] using ha0)
          (by simpa [x86Args, hp1.2.2.1, hp2.2.2.1] using ha1)
          (by simpa [x86Args, hp1.2.2.2.1, hp2.2.2.2.1] using ha2)
          (by simpa [x86Args, hp1.2.2.2.2.1, hp2.2.2.2.2.1] using ha3)
          (by simpa [x86Args, hp1.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.1] using ha5)
          hrel₁
      subst hsRaw₁
      let sp₂ := syscallPreState len₂ s₂
      let s₂' := ((wrapSvcState sp₂ (X86.applySyscallResult sp₂ r₂)).writeReg64 .rcx 0#64).writeReg64 .r11 0#64
      refine ⟨allocOutcomeOfState_matches_of_status hs₁' hstat, s₂',
        .exec_svc hrun₂ hf₂ ⟨X86.applySyscallResult sp₂ r₂, 0#64, 0#64, ?_, rfl⟩,
        allocOutcomeOfState_transfer_matches hs₁' rfl hstat hsame⟩
      change X86.Syscall.alloc sp₂ _
      rw [hdisp₂]
      unfold X86.execMmapRel X86.liftRel
      exact execMmapRel_mono (fun _ hr => by rw [hr]) hrel₂
    · have hnr₂ : s₂.readReg64 .rax = __NR_mremap := hnr_eq.symm.trans hnr₁
      have hdisp₁ : X86.Syscall.alloc (syscallPreState len₁ s₁) sRaw₁ =
          X86.execMremapRel (syscallPreState len₁ s₁) sRaw₁ := by
        simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hp1.1, hnr₁]; rfl
      have hdisp₂ : ∀ sRaw₂, X86.Syscall.alloc (syscallPreState len₂ s₂) sRaw₂ =
          X86.execMremapRel (syscallPreState len₂ s₂) sRaw₂ := fun sRaw₂ => by
        simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hp2.1, hnr₂]; rfl
      change X86.Syscall.alloc (syscallPreState len₁ s₁) sRaw₁ at hrel₁
      rw [hdisp₁] at hrel₁
      unfold X86.execMremapRel X86.liftRel at hrel₁
      obtain ⟨r₁, r₂, hsRaw₁, hrel₂, hstat, hsame⟩ :=
        execMremapRel_outcome_transfer
          (args₂ := x86Args (syscallPreState len₂ s₂))
          (m₁ := (syscallPreState len₁ s₁).mem) (m₂ := (syscallPreState len₂ s₂).mem)
          (os₁ := (syscallPreState len₁ s₁).os) (os₂ := (syscallPreState len₂ s₂).os)
          (by simpa [hp1.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.1] using hperm)
          (by simpa [hp1.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.1] using hanon)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using hphys)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using hrlim)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using htot)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using hdata)
          (by simpa [hp1.2.2.2.2.2.2.2.2, hp2.2.2.2.2.2.2.2.2] using hstk)
          (by simpa [x86Args, hp1.2.1, hp2.2.1] using ha0)
          (by simpa [x86Args, hp1.2.2.1, hp2.2.2.1] using ha1)
          (by simpa [x86Args, hp1.2.2.2.1, hp2.2.2.2.1] using ha2)
          (by simpa [x86Args, hp1.2.2.2.2.1, hp2.2.2.2.2.1] using ha3)
          hrel₁
      subst hsRaw₁
      let sp₂ := syscallPreState len₂ s₂
      let s₂' := ((wrapSvcState sp₂ (X86.applySyscallResult sp₂ r₂)).writeReg64 .rcx 0#64).writeReg64 .r11 0#64
      refine ⟨allocOutcomeOfState_matches_of_status hs₁' hstat, s₂',
        .exec_svc hrun₂ hf₂ ⟨X86.applySyscallResult sp₂ r₂, 0#64, 0#64, ?_, rfl⟩,
        allocOutcomeOfState_transfer_matches hs₁' rfl hstat hsame⟩
      change X86.Syscall.alloc sp₂ _
      rw [hdisp₂]
      unfold X86.execMremapRel X86.liftRel
      exact execMremapRel_mono (fun _ hr => by rw [hr]) hrel₂

private theorem step_allocRand_to_alloc_of_isAllocSvc {s s' : X86.State}
    (halloc : isAllocSvc Program.allocRand s = true) (hstep : X86.Step Program.allocRand s s') :
    isAllocSvc Program.alloc s = true ∧ X86.Step Program.alloc s s' := by
  obtain ⟨⟨len, hf⟩, hnr⟩ := isAllocSvc_elim halloc
  have hfa : Program.alloc.fetchMem s.mem s.rip = some (.syscall, len) := hf
  have hallocA : isAllocSvc Program.alloc s = true := by
    unfold isAllocSvc
    rw [hfa]
    rcases hnr with h | h <;> simp [h]
  refine ⟨hallocA, ?_⟩
  cases hstep with
  | exec _ hf' hnsvc _ _ => rw [hf] at hf'; injection hf' with hf'; exact absurd (Prod.mk.inj hf').1.symm hnsvc
  | exec_nondet _ hf' hnondet _ =>
    rw [hf] at hf'; injection hf' with hf'
    have h := (Prod.mk.inj hf').1
    rw [← h] at hnondet; cases hnondet
  | halt_unmapped _ hf' _ => rw [hf] at hf'; cases hf'
  | extern _ he _ => rw [externAt?_none_of_fetchMem_some hf] at he; cases he
  | extern_fault _ he _ => rw [externAt?_none_of_fetchMem_some hf] at he; cases he
  | exec_svc hrun hf' hsvc =>
    rw [hf] at hf'; injection hf' with hf'; rcases Prod.mk.inj hf' with ⟨_, rfl⟩
    rcases hsvc with ⟨sRaw, rcx', r11', hrel, hs'⟩
    refine .exec_svc hrun hfa ⟨sRaw, rcx', r11', ?_, hs'⟩
    change X86.Syscall.alloc (syscallPreState len s) sRaw
    change X86.Syscall.allocRand (syscallPreState len s) sRaw at hrel
    have hpreRax := (syscallPreState_args len s).1
    rcases hnr with hnr | hnr
    · have h1 : X86.Syscall.allocRand (syscallPreState len s) sRaw =
          X86.execMmapRel (syscallPreState len s) sRaw := by
        simp only [X86.Syscall.allocRand, X86.Syscall.dispatch, hpreRax, hnr]; rfl
      have h2 : X86.Syscall.alloc (syscallPreState len s) sRaw =
          X86.execMmapRel (syscallPreState len s) sRaw := by
        simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hpreRax, hnr]; rfl
      rw [h2, ← h1]; exact hrel
    · have h1 : X86.Syscall.allocRand (syscallPreState len s) sRaw =
          X86.execMremapRel (syscallPreState len s) sRaw := by
        simp only [X86.Syscall.allocRand, X86.Syscall.dispatch, hpreRax, hnr]; rfl
      have h2 : X86.Syscall.alloc (syscallPreState len s) sRaw =
          X86.execMremapRel (syscallPreState len s) sRaw := by
        simp only [X86.Syscall.alloc, X86.Syscall.dispatch, hpreRax, hnr]; rfl
      rw [h2, ← h1]; exact hrel

/-- Every single-step effect emission on x86-64 retains at least one `ctHistory` entry (the leading
    `.pc s.rip` event), so `AllocQuery.ofState` history length strictly increases along every
    execution step — even across repeated `mmap` / `munmap` / `mmap` cycles. -/
theorem ctHistory_append_stepEffects_length_gt (model : LeakageModel) (prog : Program)
    (tr : List X86.Effect) (s s' : X86.State) :
    (ctHistory tr).length < (ctHistory (tr ++ model.stepEffects prog s s')).length := by
  have hpos : 0 < (ctHistory (model.stepEffects prog s s')).length := by
    cases model with
    | classicCt =>
      dsimp only [LeakageModel.stepEffects, X86.stepEffects, ctHistory]
      cases prog.fetchMem s.mem s.rip <;>
        (simp only [List.filterMap_cons, ctEffect?, List.length_cons]; omega)
  have hcat : ctHistory (tr ++ model.stepEffects prog s s') =
      ctHistory tr ++ ctHistory (model.stepEffects prog s s') := by
    simp [ctHistory, List.filterMap_append]
  rw [hcat, List.length_append]
  omega

private theorem stepReaches_allocEnv_of_all_valid_oracles
    {model : LeakageModel} {envM : EnvModel}
    (hOracle : envM.Oracle = AllocOracle)
    (hValid : ∀ o : AllocOracle, envM.Valid (hOracle ▸ o) ↔ AllocOracle.Valid o)
    (hStep : ∀ (o : AllocOracle) (tr : List X86.Effect) (s s' : X86.State),
      envM.step (hOracle ▸ o) tr s s' ↔
        X86.Step envM.prog s s' ∧
        (isAllocSvc envM.prog s = true → (o (AllocQuery.ofState tr s)).Matches s'))
    (hAllocStep : ∀ s s', isAllocSvc envM.prog s = true →
      X86.Step envM.prog s s' → isAllocSvc Program.alloc s = true ∧ X86.Step Program.alloc s s')
    {doneTr : X86.State → List X86.Effect → Prop} {done : X86.State → Prop} {s0 : X86.State}
    (hAll : ∀ oracle : envM.Oracle, envM.Valid oracle →
      ModelStepReaches model envM oracle doneTr s0 [])
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    X86.StepReaches envM.prog done s0 := by
  open Classical in
  exact Classical.byContradiction fun hNotReach => by
    let stepChoice : X86.State → Option X86.State := fun s =>
      if h : ∃ s', X86.Step envM.prog s s' ∧ ¬ X86.StepReaches envM.prog done s' then
        some (Classical.choose h)
      else
        none
    let traj : Nat → Option (X86.State × List X86.Effect) :=
      Nat.rec (some (s0, [])) fun _ prev =>
        match prev with
        | none => none
        | some (s, tr) =>
          match stepChoice s with
          | none => none
          | some s' => some (s', tr ++ model.stepEffects envM.prog s s')
    have htraj_inv : ∀ n s tr, traj n = some (s, tr) → ¬ X86.StepReaches envM.prog done s := by
      intro n
      induction n with
      | zero =>
        intro s tr h; injection h with h; cases h; exact hNotReach
      | succ n _ =>
        intro s' tr' h
        change (match traj n with
          | none => none
          | some (s, tr) =>
            match stepChoice s with
            | none => none
            | some s'' => some (s'', tr ++ model.stepEffects envM.prog s s'')) = some (s', tr') at h
        cases hprev : traj n with
        | none => rw [hprev] at h; cases h
        | some p =>
          rw [hprev] at h
          rcases p with ⟨s, tr⟩
          dsimp only [stepChoice] at h
          by_cases hex : ∃ s'', X86.Step envM.prog s s'' ∧ ¬ X86.StepReaches envM.prog done s''
          · rw [dite_eq_left_of_eq_true (eq_true hex)] at h
            dsimp only at h
            injection h with h
            cases h
            exact (Classical.choose_spec hex).2
          · rw [dite_eq_right_of_eq_false (eq_false hex)] at h
            cases h
    have htraj_step : ∀ n s tr s' tr',
        traj n = some (s, tr) → traj (n + 1) = some (s', tr') →
        X86.Step envM.prog s s' ∧ tr' = tr ++ model.stepEffects envM.prog s s' := by
      intro n s tr s' tr' hn hsucc
      change (match traj n with
        | none => none
        | some (s, tr) =>
          match stepChoice s with
          | none => none
          | some s'' => some (s'', tr ++ model.stepEffects envM.prog s s'')) = some (s', tr') at hsucc
      rw [hn] at hsucc
      dsimp only [stepChoice] at hsucc
      by_cases hex : ∃ s'', X86.Step envM.prog s s'' ∧ ¬ X86.StepReaches envM.prog done s''
      · rw [dite_eq_left_of_eq_true (eq_true hex)] at hsucc
        dsimp only at hsucc
        injection hsucc with hsucc
        cases hsucc
        exact ⟨(Classical.choose_spec hex).1, rfl⟩
      · rw [dite_eq_right_of_eq_false (eq_false hex)] at hsucc
        cases hsucc
    have htraj_len_lt : ∀ i j si ti sj tj, i < j →
        traj i = some (si, ti) → traj j = some (sj, tj) →
        (ctHistory ti).length < (ctHistory tj).length := by
      intro i j
      induction j with
      | zero => intro _ _ _ _ h; omega
      | succ k ih =>
        intro si ti sj tj hlt hi hsucc
        have hprev_some : ∃ sp tp, traj k = some (sp, tp) := by
          change (match traj k with
            | none => none
            | some (s, tr) =>
              match stepChoice s with
              | none => none
              | some s'' => some (s'', tr ++ model.stepEffects envM.prog s s'')) = some (sj, tj) at hsucc
          cases hk : traj k with
          | none => rw [hk] at hsucc; cases hsucc
          | some p => exact ⟨p.1, p.2, rfl⟩
        obtain ⟨sp, tp, hk⟩ := hprev_some
        have ⟨_, htrEq⟩ := htraj_step k sp tp sj tj hk hsucc
        have hgt : (ctHistory tp).length < (ctHistory tj).length := by
          rw [htrEq]
          exact ctHistory_append_stepEffects_length_gt model envM.prog tp sp sj
        by_cases hik : i = k
        · subst hik; rw [hi] at hk; injection hk with hk; cases hk; exact hgt
        · exact Nat.lt_trans (ih si ti sp tp (by omega) hi hk) hgt
    have htraj_query_inj : ∀ i j si ti sj tj,
        traj i = some (si, ti) → traj j = some (sj, tj) →
        AllocQuery.ofState ti si = AllocQuery.ofState tj sj → i = j := by
      intro i j si ti sj tj hi hj hq
      have hlen : (ctHistory ti).length = (ctHistory tj).length :=
        congrArg (fun q => q.hist.length) hq
      exact Classical.byContradiction fun hne => by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Nat.ne_of_lt (htraj_len_lt i j si ti sj tj hlt hi hj) hlen
        · exact Nat.ne_of_gt (htraj_len_lt j i sj tj si ti hgt hj hi) hlen
    obtain ⟨baseOracle, hbase⟩ := X86.Effects.linuxAlloc_valid_nonempty
    let OnTraj : AllocQuery → Prop := fun q =>
      ∃ (n : Nat) (s : X86.State) (tr : List X86.Effect) (s' : X86.State) (tr' : List X86.Effect),
        traj n = some (s, tr) ∧ traj (n + 1) = some (s', tr') ∧
        s.status = .Running ∧ isAllocSvc envM.prog s = true ∧ AllocQuery.ofState tr s = q
    let advOracle : AllocOracle := fun q =>
      if h : OnTraj q then
        let n := Classical.choose h
        let h1 := Classical.choose_spec h
        let s := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let tr := Classical.choose h2
        let h3 := Classical.choose_spec h2
        let s' := Classical.choose h3
        allocOutcomeOfState s'
      else
        baseOracle q
    have hadv_valid : AllocOracle.Valid advOracle := by
      intro tr₂ s₂ hrun₂ halloc₂
      dsimp only [advOracle]
      split
      · rename_i h
        let n := Classical.choose h
        have h1 := Classical.choose_spec h
        let s₁ := Classical.choose h1
        have h2 := Classical.choose_spec h1
        let tr₁ := Classical.choose h2
        have h3 := Classical.choose_spec h2
        let s₁' := Classical.choose h3
        have h4 := Classical.choose_spec h3
        obtain ⟨tr₁', hn, hsucc, _, halloc₁, hq⟩ := h4
        have hstep₁ : X86.Step envM.prog s₁ s₁' := (htraj_step n s₁ tr₁ s₁' tr₁' hn hsucc).1
        obtain ⟨halloc₁A, hstep₁A⟩ := hAllocStep s₁ s₁' halloc₁ hstep₁
        exact (step_alloc_outcome_transfer halloc₁A hstep₁A hrun₂ halloc₂ hq).2
      · exact hbase tr₂ s₂ hrun₂ halloc₂
    have hadv_traj : ∀ n s tr s' tr',
        traj n = some (s, tr) → traj (n + 1) = some (s', tr') →
        s.status = .Running → isAllocSvc envM.prog s = true →
        (advOracle (AllocQuery.ofState tr s)).Matches s' := by
      intro n s tr s' tr' hn hsucc hrun halloc
      have hon : OnTraj (AllocQuery.ofState tr s) := ⟨n, s, tr, s', tr', hn, hsucc, hrun, halloc, rfl⟩
      dsimp only [advOracle]
      rw [dite_eq_left_of_eq_true (eq_true hon)]
      let n₁ := Classical.choose hon
      have h1 := Classical.choose_spec hon
      let s₁ := Classical.choose h1
      have h2 := Classical.choose_spec h1
      let tr₁ := Classical.choose h2
      have h3 := Classical.choose_spec h2
      let s₁' := Classical.choose h3
      have h4 := Classical.choose_spec h3
      obtain ⟨tr₁', hn₁, hsucc₁, _, _, hq⟩ := h4
      have hneq : n₁ = n := htraj_query_inj n₁ n s₁ tr₁ s tr hn₁ hn hq
      have hs'eq : s₁' = s' := by
        have hcomb : some (s₁', tr₁') = some (s', tr') :=
          hsucc₁.symm.trans (by change traj (n₁ + 1) = some (s', tr'); rw [hneq]; exact hsucc)
        injection hcomb with hcomb
        exact (Prod.mk.inj hcomb).1
      change (allocOutcomeOfState s₁').Matches s'
      rw [hs'eq]
      have hstep := (htraj_step n s tr s' tr' hn hsucc).1
      obtain ⟨hallocA, hstepA⟩ := hAllocStep s s' halloc hstep
      exact (step_alloc_outcome_transfer (tr₁ := tr) (tr₂ := tr) hallocA hstepA hrun hallocA rfl).1
    have hM : ModelStepReaches model envM (hOracle ▸ advOracle) doneTr s0 [] :=
      hAll (hOracle ▸ advOracle) ((hValid advOracle).mpr hadv_valid)
    suffices ∀ s tr, ModelStepReaches model envM (hOracle ▸ advOracle) doneTr s tr →
        ∀ n, traj n = some (s, tr) → False from
      this s0 [] hM 0 rfl
    intro s tr hmr
    induction hmr with
    | here hdone =>
      intro n hn
      exact htraj_inv n _ _ hn (.here (himp _ _ hdone))
    | @step sCur trCur hrun hprog _ ih =>
      intro n hn
      have hnotR : ¬ X86.StepReaches envM.prog done sCur := htraj_inv n sCur trCur hn
      have hprogP : ∃ s', X86.Step envM.prog sCur s' := by
        rcases hprog with ⟨s', hs'⟩
        exact ⟨s', ((hStep advOracle trCur sCur s').mp hs').1⟩
      have hex : ∃ s', X86.Step envM.prog sCur s' ∧ ¬ X86.StepReaches envM.prog done s' :=
        Classical.byContradiction fun hno =>
          hnotR (.step hrun hprogP fun s' hs' =>
            Classical.byContradiction fun hnr' => hno ⟨s', hs', hnr'⟩)
      have hsucc : traj (n + 1) = some (Classical.choose hex,
          trCur ++ model.stepEffects envM.prog sCur (Classical.choose hex)) := by
        change (match traj n with
          | none => none
          | some (s, tr) =>
            match stepChoice s with
            | none => none
            | some s'' => some (s'', tr ++ model.stepEffects envM.prog s s'')) = _
        rw [hn]
        dsimp only [stepChoice]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hstepE : envM.step (hOracle ▸ advOracle) trCur sCur (Classical.choose hex) :=
        (hStep advOracle trCur sCur (Classical.choose hex)).mpr
          ⟨(Classical.choose_spec hex).1,
           fun halloc => hadv_traj n sCur trCur _ _ hn hsucc hrun halloc⟩
      exact ih (Classical.choose hex) hstepE (n + 1) hsucc

/-- Oracle completeness for x86-64 `EnvModel.linuxAlloc`: universal `ModelStepReaches` over all
    valid `AllocOracle`s implies unconditional demonic `X86.StepReaches Program.alloc`. -/
theorem stepReaches_alloc_of_all_valid_oracles {model : LeakageModel}
    {doneTr : X86.State → List X86.Effect → Prop} {done : X86.State → Prop} {s0 : X86.State}
    (hAll : ∀ oracle : AllocOracle, AllocOracle.Valid oracle →
      ModelStepReaches model .linuxAlloc oracle doneTr s0 [])
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    X86.StepReaches Program.alloc done s0 :=
  stepReaches_allocEnv_of_all_valid_oracles (envM := .linuxAlloc)
    rfl (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ halloc hstep => ⟨halloc, hstep⟩) hAll himp

/-- Oracle completeness for x86-64 `EnvModel.linuxAllocRand`: universal `ModelStepReaches` over
    all valid `AllocOracle`s implies unconditional demonic `X86.StepReaches Program.allocRand`. -/
theorem stepReaches_allocRand_of_all_valid_oracles {model : LeakageModel}
    {doneTr : X86.State → List X86.Effect → Prop} {done : X86.State → Prop} {s0 : X86.State}
    (hAll : ∀ oracle : AllocOracle, AllocOracle.Valid oracle →
      ModelStepReaches model .linuxAllocRand oracle doneTr s0 [])
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    X86.StepReaches Program.allocRand done s0 :=
  stepReaches_allocEnv_of_all_valid_oracles (envM := .linuxAllocRand)
    rfl (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ halloc hstep => step_allocRand_to_alloc_of_isAllocSvc halloc hstep) hAll himp

/-- Every x86-64 `subroutine_ct_declass_with` contract under `EnvModel.linuxAlloc` implies
    `subroutine_ok_with` over `Program.alloc`. -/
theorem subroutine_ok_with_of_linuxAlloc_declass {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {leak : (p : Pub) → Sec p → List Declass}
    {entryInv : X86.State → Prop}
    (hct : subroutine_ct_declass_with model .linuxAlloc abi codeLoaded entry_rip
      validLayout spec leak entryInv)
    (hlayout : ∀ rsp loc p, validLayout rsp loc p) :
    subroutine_ok_with abi Program.alloc codeLoaded entry_rip spec
      (fun s0 => entryInv s0 ∧ model.Entry s0) := by
  rcases hct with ⟨_sites, hdec⟩
  intro retAddr ⟨loc, ⟨p, s⟩⟩ R s0 hsysv ⟨hinv, hmod⟩ hcode hpre
  have hret : (CallEnv.ofState s0).retAddr = retAddr := read64_eq_of_sat_pointsTo64 hpre
  have hpre' : s0.mem ⊨ ((CallEnv.ofState s0).rsp ↦₆₄ (CallEnv.ofState s0).retAddr) ∗
      spec.pre (loc, ⟨p, s⟩) s0 ∗ R := by
    rw [hret]; simpa [CallEnv.ofState] using hpre
  refine stepReaches_alloc_of_all_valid_oracles (model := model)
    (doneTr := fun sf _ => SubroutineOutcomeWith abi spec retAddr (loc, ⟨p, s⟩) R s0 sf)
    (fun oracle hval => ?_) (fun _ _ hd => hd)
  obtain ⟨_trace, _exit, _status, hreal, _⟩ :=
    hdec oracle hval (CallEnv.ofState s0) (LinuxVmPub.ofState s0) loc p
      (hlayout _ _ _) (leak p s) ⟨s, rfl⟩
  exact modelStepReaches_mono
    (modelStepReaches_of_declassReaches_false linuxAlloc_standardNonSvc
      (hreal s R s0 rfl ⟨hsysv, rfl, hmod, hinv, hcode⟩ rfl hpre'))
    (fun _ _ hd => by simpa [hret] using hd.1)

/-- x86-64 `ComputesCT` under `EnvModel.linuxAlloc` implies `subroutine_ok_with` over
    `Program.alloc`. -/
theorem computesCT_linuxAlloc_implies_subroutine_ok_with {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : X86.State → Prop}
    (hct : ComputesCT model .linuxAlloc codeLoaded entry_rip f enc abi entryInv)
    (hlayout : ∀ rsp loc p, enc.validLayout rsp loc p) :
    subroutine_ok_with abi Program.alloc codeLoaded entry_rip (enc.toSpec f)
      (fun s0 => entryInv s0 ∧ model.Entry s0) :=
  subroutine_ok_with_of_linuxAlloc_declass
    ((subroutine_ct_iff_declass_nil linuxAlloc_standardNonSvc).mp hct.2) hlayout

/-- Every x86-64 `subroutine_ct_declass_with` contract under `EnvModel.linuxAllocRand` implies
    `subroutine_ok_with` over `Program.allocRand`. -/
theorem subroutine_ok_with_of_linuxAllocRand_declass {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : SpecsX86.Spec (Layout × Sigma Sec)} {leak : (p : Pub) → Sec p → List Declass}
    {entryInv : X86.State → Prop}
    (hct : subroutine_ct_declass_with model .linuxAllocRand abi codeLoaded entry_rip
      validLayout spec leak entryInv)
    (hlayout : ∀ rsp loc p, validLayout rsp loc p) :
    subroutine_ok_with abi Program.allocRand codeLoaded entry_rip spec
      (fun s0 => entryInv s0 ∧ model.Entry s0) := by
  rcases hct with ⟨_sites, hdec⟩
  intro retAddr ⟨loc, ⟨p, s⟩⟩ R s0 hsysv ⟨hinv, hmod⟩ hcode hpre
  have hret : (CallEnv.ofState s0).retAddr = retAddr := read64_eq_of_sat_pointsTo64 hpre
  have hpre' : s0.mem ⊨ ((CallEnv.ofState s0).rsp ↦₆₄ (CallEnv.ofState s0).retAddr) ∗
      spec.pre (loc, ⟨p, s⟩) s0 ∗ R := by
    rw [hret]; simpa [CallEnv.ofState] using hpre
  refine stepReaches_allocRand_of_all_valid_oracles (model := model)
    (doneTr := fun sf _ => SubroutineOutcomeWith abi spec retAddr (loc, ⟨p, s⟩) R s0 sf)
    (fun oracle hval => ?_) (fun _ _ hd => hd)
  obtain ⟨_trace, _exit, _status, hreal, _⟩ :=
    hdec oracle hval (CallEnv.ofState s0) (LinuxVmPub.ofState s0) loc p
      (hlayout _ _ _) (leak p s) ⟨s, rfl⟩
  exact modelStepReaches_mono
    (modelStepReaches_of_declassReaches_false linuxAllocRand_standardNonSvc
      (hreal s R s0 rfl ⟨hsysv, rfl, hmod, hinv, hcode⟩ rfl hpre'))
    (fun _ _ hd => by simpa [hret] using hd.1)

/-- x86-64 `ComputesCT` under `EnvModel.linuxAllocRand` implies `subroutine_ok_with` over
    `Program.allocRand`. -/
theorem computesCT_linuxAllocRand_implies_subroutine_ok_with {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : X86.State → Prop}
    (hct : ComputesCT model .linuxAllocRand codeLoaded entry_rip f enc abi entryInv)
    (hlayout : ∀ rsp loc p, enc.validLayout rsp loc p) :
    subroutine_ok_with abi Program.allocRand codeLoaded entry_rip (enc.toSpec f)
      (fun s0 => entryInv s0 ∧ model.Entry s0) :=
  subroutine_ok_with_of_linuxAllocRand_declass
    ((subroutine_ct_iff_declass_nil linuxAllocRand_standardNonSvc).mp hct.2) hlayout

end ProofLib.X86.Testing.Effects.SubroutineCtTests
