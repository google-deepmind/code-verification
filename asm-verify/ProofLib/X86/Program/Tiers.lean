/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Program.Link
public import ProofLib.X86.Object.Atoms
public import ProofLib.Core.V5
import ProofLib.Core.Pure.Bytes

/-!
# ProofLib V5 Two-Tier Composition for x86-64 (`ProofLib.X86.Program.Tiers`)

- **Layer / Role**: Untrusted x86-64 V5 tier-composition layer (`ProofLib.X86:Proof`, zero `Iris`
  and zero `Arm64` imports).
- **Purpose**: Composes `ProofLib.X86.Program.progLink_sound` directly with both
  `ProofLib.Core.V5` proof tiers, exiting directly to `ProofLib.X86.ABI.FnSpecAt`:
  1. **Tier 0 (`MidProg`)**: `x86_fnSpec_of_midProg`, `x86_fnSpec_of_midProg_ctx`;
  2. **Tier 1 (`Mem2Reg` + `BufReaches` + `FuncM`)**: `x86WpFuncM`, `x86WpPromotedBlock`,
     `X86BufWitness`, `x86_fnSpec_of_mem2reg`, `x86_fnSpec_of_mem2reg_noKept`,
     `x86_fnSpec_of_bufReaches`, `x86_fnSpec_of_pureReaches`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.Program

open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.X86.V4 ProofLib.Core.V5
open ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 0. Shared Alloca & Buffer Simplification Lemmas -/

private theorem boundedAllocasAux_eq_midAllocaResAux
    (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    boundedAllocasAux x86V4Arch.logic idx allocas ab =
      midAllocaResAux x86V4Arch.logic idx allocas ab := by
  induction allocas generalizing idx with
  | nil => rfl
  | cons d rest ih =>
      show (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab idx) d.size ∗
        boundedAllocasAux x86V4Arch.logic (idx + 1) rest ab) =
        (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab idx) d.size ∗
          midAllocaResAux x86V4Arch.logic (idx + 1) rest ab)
      rw [ih (idx + 1)]

@[simp] theorem boundedAllocas_eq_midAllocaRes
    (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    boundedAllocas x86V4Arch.logic allocas ab = midAllocaRes x86V4Arch.logic allocas ab :=
  boundedAllocasAux_eq_midAllocaResAux 0 allocas ab

@[simp] theorem interpBufMem_x86_nil : interpBufMem x86V4Arch.logic [] = X86.emp := rfl

@[simp] theorem interpBufMem_x86_init
    (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rest : BufMem) :
    interpBufMem x86V4Arch.logic (.init a dq bs :: rest) =
      (X86.ptsTo a dq bs ∗ interpBufMem x86V4Arch.logic rest) := rfl

@[simp] theorem interpBufMem_x86_uninit (a : BitVec 64) (n : Nat) (rest : BufMem) :
    interpBufMem x86V4Arch.logic (.uninit a n :: rest) =
      (X86.ptsToUninit a n ∗ interpBufMem x86V4Arch.logic rest) := rfl

@[simp] theorem outCellRes_x86_none (a : BitVec 64) (w : MemW) :
    outCellRes x86V4Arch.logic (a, w, none) = X86.ptsToUninit a w.bytes := rfl

@[simp] theorem outCellRes_x86_some (a : BitVec 64) (w : MemW) (v : Val) :
    outCellRes x86V4Arch.logic (a, w, some v) = X86.ptsTo a .full (Val.encodeLE w v) := rfl

/-- No-wrap bounds for every alloca slot base assigned by `ab`. -/
@[expose] def AllocaBounds (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) : Prop :=
  ∀ (i : Nat) (d : AllocaSlot), allocas[i]? = some d → (ab i).toNat + d.size ≤ 2 ^ 64

private theorem midAllocaResAux_extract_bounds :
    ∀ (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64),
      midAllocaResAux x86V4Arch.logic idx allocas ab ⊢
        (⌜∀ (i : Nat) (d : AllocaSlot), allocas[i]? = some d →
          (ab (idx + i)).toNat + d.size ≤ 2 ^ 64⌝ ∗
          midAllocaResAux x86V4Arch.logic idx allocas ab)
  | _, [], _ => X86.pure_sepConj_intro_left (fun _ _ h => by simp at h) X86.Entails.rfl
  | idx, d :: rest, ab => by
      change (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab idx) d.size ∗
        midAllocaResAux x86V4Arch.logic (idx + 1) rest ab) ⊢ _
      refine X86.pure_sepConj_elim_left fun h0 => ?_
      refine X86.Entails.trans
        (X86.sepConj_mono_right _ (midAllocaResAux_extract_bounds (idx + 1) rest ab)) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜∀ (i : Nat) (d : AllocaSlot), rest[i]? = some d →
            (ab (idx + 1 + i)).toNat + d.size ≤ 2 ^ 64⌝ ∗
          (X86.ptsToUninit (ab idx) d.size ∗
            midAllocaResAux x86V4Arch.logic (idx + 1) rest ab))) ?_
      refine X86.pure_sepConj_elim_left fun hRest => ?_
      refine X86.pure_sepConj_intro_left (fun i d' hi => ?_)
        (X86.pure_sepConj_intro_left h0 X86.Entails.rfl)
      cases i with
      | zero => simp at hi; subst hi; simpa using h0
      | succ i' =>
          simp at hi
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hRest i' d' hi

theorem midAllocaRes_extract_bounds (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    midAllocaRes x86V4Arch.logic allocas ab ⊢
      (⌜AllocaBounds allocas ab⌝ ∗ midAllocaRes x86V4Arch.logic allocas ab) := by
  simpa [AllocaBounds, midAllocaRes] using midAllocaResAux_extract_bounds 0 allocas ab

private theorem with_allocaBounds {allocas : List AllocaSlot} {ab : AllocaId → BitVec 64}
    {P Q : X86.SepProp}
    (h : AllocaBounds allocas ab → (P ∗ boundedAllocas x86V4Arch.logic allocas ab) ⊢ Q) :
    (P ∗ boundedAllocas x86V4Arch.logic allocas ab) ⊢ Q := by
  rw [boundedAllocas_eq_midAllocaRes]
  refine X86.Entails.trans (X86.sepConj_mono_right P (midAllocaRes_extract_bounds allocas ab)) ?_
  refine X86.Entails.trans (by sep_perm :
    (P ∗ ⌜AllocaBounds allocas ab⌝ ∗ midAllocaRes x86V4Arch.logic allocas ab) ⊢
    (⌜AllocaBounds allocas ab⌝ ∗ (P ∗ midAllocaRes x86V4Arch.logic allocas ab))) ?_
  refine X86.pure_sepConj_elim_left fun hB => ?_
  rw [← boundedAllocas_eq_midAllocaRes]
  exact h hB

/-! ## 1. Tier 0 (`MidProg`) Convenience Exports -/

/-- **Tier 0 (`MidProg`)**: directly export a verified `wpProgCall` function (under either
    `lm = .erased` or `lm = .traced` constant-time) as an `ABI.FnSpecAt`. -/
theorem x86_fnSpec_of_midProg {runCfg : X86.RunCfg} {lm : LeakModel} {P : MidProg}
    {env : X86EnvCtx} {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc}
    {spec : V4CallSpec X86.SepProp}
    (hLinked : X86ProgLinked runCfg lm P env)
    (hLookup : env.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall x86V4Arch lm P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
        sym ccId args (spec.post args)) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec lm sym cc spec) :=
  fnSpec_of_wpProgCall hLinked hLookup hWp

/-- **Tier 0 (`MidProg` with persistent `env.ctx`)**: export a verified `wpProgCall` function
    whose proof reads persistent code/data invariants from `env.ctx`. -/
theorem x86_fnSpec_of_midProg_ctx {runCfg : X86.RunCfg} {lm : LeakModel} {P : MidProg}
    {env : X86EnvCtx} {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc}
    {spec : V4CallSpec X86.SepProp}
    (hLinked : X86ProgLinked runCfg lm P env)
    (hLookup : env.callConvs.lookup ccId = some cc)
    (hWp : ∀ args, (env.ctx ∗ spec.pre args) ⊢
      wpProgCall x86V4Arch lm P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
        sym ccId args (spec.post args)) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec lm sym cc spec) :=
  fnSpec_of_wpProgCall_ctx hLinked hLookup hWp

/-! ## 2. Tier 1 (`Mem2Reg` + `BufReaches` + `FuncM`) Exports -/

/-- Tier-1 `wpFuncM` specialized to `progArch x86V4Arch .erased P env.toV4 env.callCfg`. -/
@[expose] def x86WpFuncM (runCfg : X86.RunCfg) (P : MidProg) (env : X86EnvCtx)
    {α : Type} (post : α → X86.SepProp) (tailPost : List Val → X86.SepProp)
    (m : FuncM α) : X86.SepProp :=
  wpFuncM (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg (fun o _ => runCfg.onExit o) post tailPost m

/-- Tier-1 `wpPromotedBlock` specialized to `progArch x86V4Arch .erased P env.toV4 env.callCfg`. -/
@[expose] def x86WpPromotedBlock (runCfg : X86.RunCfg) (P : MidProg) (env : X86EnvCtx)
    (ab : AllocaId → BitVec 64) (fn : V4Fn) (plan : Mem2RegPlan)
    (post tailPost : List Val → X86.SepProp)
    (blkId : BlockId) (args : List Val) (regs : RegEnv) : X86.SepProp :=
  wpPromotedBlock (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o) fn plan post tailPost blkId args regs

/-- Existential `BufReaches` witness connecting pure buffer execution to an `X86.SepProp`
    postcondition. -/
abbrev X86BufWitness (pfn : PromotedFn) (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tlsBase : BitVec 64) (entry : BlockId)
    (args : List Val) (init : RegEnv) (post : List Val → X86.SepProp) : X86.SepProp :=
  ∃ₛ (m₀ m₁ : BufMem) (F : X86.SepProp) (rets : List Val),
    ⌜BufReaches pfn symAddr ab tlsBase
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) entry args init m₀⌝ ∗
    interpBufMem x86V4Arch.logic m₀ ∗ F ∗
    ((interpBufMem x86V4Arch.logic m₁ ∗ F) -∗ post rets)

/-- Syscall framing witness for `progArch x86V4Arch .erased P env.toV4 env.callCfg`. -/
theorem x86ProgSyscallFrame (runCfg : X86.RunCfg) (P : MidProg) (env : X86EnvCtx) :
    SyscallFrameHyp
      (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
      .erased env.callCfg (fun o _ => runCfg.onExit o) :=
  x86V4ArchWith_syscallFrame (x86EmitLeak .traced) .erased env.callCfg
    (fun o _ => runCfg.onExit o)

section Tier1Rules

variable {runCfg : X86.RunCfg} {P : MidProg} {env : X86EnvCtx} {ab : AllocaId → BitVec 64}
  {α : Type} {fn : V4Fn} {plan : Mem2RegPlan}
  {Q : α → X86.SepProp} {Qtail post tailPost : List Val → X86.SepProp}

@[simp] theorem x86WpFuncM_ret {a : α} :
    x86WpFuncM runCfg P env Q Qtail (.ret a) = Q a := rfl

theorem x86WpPromotedBlock_step (hValid : checkMem2Reg fn plan = true)
    {blkId : BlockId} {args : List Val} {regs : RegEnv} :
    x86WpFuncM runCfg P env
      (fun out => match out with
        | .jump nb nvs nrs => x86WpPromotedBlock runCfg P env ab fn plan post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes x86V4Arch.logic fn.allocas plan ab ∗ post vals))
      (fun vals => |==> (planKeptRes x86V4Arch.logic fn.allocas plan ab ∗ tailPost vals))
      (evalPromotedBlockStep (promoteFn fn plan) env.symAddr ab env.callCfg.tlsBase blkId args regs) ⊢
    x86WpPromotedBlock runCfg P env ab fn plan post tailPost blkId args regs :=
  wpPromotedBlock_step
    (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o)
    (x86ProgSyscallFrame runCfg P env)
    fn plan hValid post tailPost blkId args regs

theorem x86WpPromotedBlock_loop_nat (loopBlk : BlockId) (Inv : Nat → List Val → RegEnv → X86.SepProp)
    (hStep : ∀ n args regs,
      (∀ m < n, ∀ args' regs',
        Inv m args' regs' ⊢ x86WpPromotedBlock runCfg P env ab fn plan post tailPost loopBlk args' regs') →
      Inv n args regs ⊢ x86WpPromotedBlock runCfg P env ab fn plan post tailPost loopBlk args regs) :
    ∀ n args regs,
      Inv n args regs ⊢ x86WpPromotedBlock runCfg P env ab fn plan post tailPost loopBlk args regs :=
  wpPromotedBlock_loop_nat
    (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o) fn plan post tailPost loopBlk Inv hStep

instance instX86ProgArchBufRawSoundEmpty (runCfg : X86.RunCfg) (P : MidProg) (env : X86EnvCtx) :
    BufRawSound BufRawSem.empty
      (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)) env.callCfg where
  rawTable_ok _ _ _ _ h := nomatch h
  rawRel_ok _ _ _ _ h := nomatch h

theorem x86WpPromotedBlock_of_bufReaches (hValid : checkMem2Reg fn plan = true)
    {Stop : StepOutcome → BufMem → Prop} {F : X86.SepProp}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hReach : BufReaches (promoteFn fn plan) env.symAddr ab env.callCfg.tlsBase Stop b vs rs m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem x86V4Arch.logic m' ∗ F) ⊢
        x86WpPromotedBlock runCfg P env ab fn plan post tailPost nb nvs nrs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem x86V4Arch.logic m' ∗ F) ⊢
        |==> (planKeptRes x86V4Arch.logic fn.allocas plan ab ∗ post vals)) :
    (interpBufMem x86V4Arch.logic m ∗ F) ⊢
      x86WpPromotedBlock runCfg P env ab fn plan post tailPost b vs rs :=
  wpPromotedBlock_of_bufReaches
    (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o)
    (x86ProgSyscallFrame runCfg P env)
    fn plan hValid post tailPost Stop F hReach hJump hRet

theorem x86BufWitness_intro {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {tlsBase : BitVec 64}
    {entry : BlockId} {args rets : List Val} {init : RegEnv} {m₀ m₁ : BufMem} {F Pre : X86.SepProp}
    (hReach : BufReaches pfn symAddr ab tlsBase
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) entry args init m₀)
    (hPre : Pre ⊢ interpBufMem x86V4Arch.logic m₀ ∗ F)
    (hPost : (interpBufMem x86V4Arch.logic m₁ ∗ F) ⊢ post rets) :
    Pre ⊢ X86BufWitness pfn symAddr ab tlsBase entry args init post := by
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ m₀)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ m₁)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ F)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rets)
  refine X86.pure_sepConj_intro_left hReach (X86.Entails.trans hPre ?_)
  have hWand : X86.emp ⊢ ((interpBufMem x86V4Arch.logic m₁ ∗ F) -∗ post rets) :=
    X86.sepImp_intro (by rw [X86.emp_sepConj]; exact hPost)
  rw [show (interpBufMem x86V4Arch.logic m₀ ∗ F) =
      (interpBufMem x86V4Arch.logic m₀ ∗ F ∗ X86.emp) by sep_perm]
  exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hWand)

end Tier1Rules

/-- **Tier 1 (`Mem2Reg`)**: compose `X86ProgLinked` (`progLink_sound`) with `wpPromotedBlock`
    (with kept allocas `planKeptRes`), exiting directly to `ABI.FnSpecAt`. -/
theorem x86_fnSpec_of_mem2reg {runCfg : X86.RunCfg} {P : MidProg} {env : X86EnvCtx}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc} {mf : MidFn}
    {plan : Mem2RegPlan} {spec : V4CallSpec X86.SepProp}
    (hLinked : X86ProgLinked runCfg .erased P env)
    (hFn : P.fns sym = some mf) (hCc : mf.cc = ccId)
    (hConv : env.callConvs.lookup ccId = some cc)
    (hValid : checkMem2Reg mf.fn plan = true)
    (hProof : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      mf.abPred ab → AllocaBounds mf.fn.allocas ab →
      (spec.pre args ∗ planKeptRes x86V4Arch.logic mf.fn.allocas plan ab) ⊢
        x86WpPromotedBlock runCfg P env ab mf.fn plan (spec.post args) (spec.post args)
          mf.fn.entry args (initRegs plan)) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec .erased sym cc spec) := by
  refine fnSpec_of_wpProgCall hLinked hConv fun args =>
    wpProgCall_enter (A := x86V4Arch) hFn hCc fun ab hab => ?_
  change (spec.pre args ∗ midAllocaRes x86V4Arch.logic mf.fn.allocas ab) ⊢ _
  rw [← boundedAllocas_eq_midAllocaRes mf.fn.allocas ab]
  refine with_allocaBounds fun hB => ?_
  exact wpFnTerm_of_wpPromotedBlock
    (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o) mf.fn plan hValid
    (spec.pre args) (spec.post args) (spec.post args) args (hProof args ab hab hB)

/-- **Tier 1 (`Mem2Reg`, `plan.kept = []`)**: zero-kept variant where all stack allocas are
    promoted to registers, exiting directly to `ABI.FnSpecAt`. -/
theorem x86_fnSpec_of_mem2reg_noKept {runCfg : X86.RunCfg} {P : MidProg} {env : X86EnvCtx}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc} {mf : MidFn}
    {plan : Mem2RegPlan} {spec : V4CallSpec X86.SepProp}
    (hLinked : X86ProgLinked runCfg .erased P env)
    (hFn : P.fns sym = some mf) (hCc : mf.cc = ccId)
    (hConv : env.callConvs.lookup ccId = some cc)
    (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hProof : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      mf.abPred ab → AllocaBounds mf.fn.allocas ab →
      spec.pre args ⊢
        x86WpPromotedBlock runCfg P env ab mf.fn plan (spec.post args) (spec.post args)
          mf.fn.entry args (initRegs plan)) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec .erased sym cc spec) := by
  refine fnSpec_of_wpProgCall hLinked hConv fun args =>
    wpProgCall_enter (A := x86V4Arch) hFn hCc fun ab hab => ?_
  change (spec.pre args ∗ midAllocaRes x86V4Arch.logic mf.fn.allocas ab) ⊢ _
  rw [← boundedAllocas_eq_midAllocaRes mf.fn.allocas ab]
  refine with_allocaBounds fun hB => ?_
  exact wpFnTerm_of_wpPromotedBlock_noKept
    (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o) mf.fn plan hValid hNil
    (spec.pre args) (spec.post args) (spec.post args) args (hProof args ab hab hB)

/-- **Tier 1 (`BufReaches`)**: compose `X86ProgLinked` (`progLink_sound`) with pure buffer-indexed
    `BufReaches` (`X86BufWitness`), exiting directly to `ABI.FnSpecAt`. -/
theorem x86_fnSpec_of_bufReaches {runCfg : X86.RunCfg} {P : MidProg} {env : X86EnvCtx}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc} {mf : MidFn}
    {plan : Mem2RegPlan} {spec : V4CallSpec X86.SepProp}
    (hLinked : X86ProgLinked runCfg .erased P env)
    (hFn : P.fns sym = some mf) (hCc : mf.cc = ccId)
    (hConv : env.callConvs.lookup ccId = some cc)
    (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hWit : ∀ (args : List Val) (ab : AllocaId → BitVec 64), mf.abPred ab →
      spec.pre args ⊢
        X86BufWitness (promoteFn mf.fn plan) env.symAddr ab env.callCfg.tlsBase
          mf.fn.entry args (initRegs plan) (spec.post args)) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec .erased sym cc spec) := by
  refine fnSpec_of_wpProgCall hLinked hConv fun args =>
    wpProgCall_enter (A := x86V4Arch) hFn hCc fun ab hab => ?_
  change (spec.pre args ∗ midAllocaRes x86V4Arch.logic mf.fn.allocas ab) ⊢ _
  rw [← boundedAllocas_eq_midAllocaRes mf.fn.allocas ab]
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hWit args ab hab)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun m₀ => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun m₁ => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun F => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rets => ?_
  rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hReach => ?_
  refine wpFnTerm_of_bufReaches_noKept
    (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o)
    (x86ProgSyscallFrame runCfg P env)
    mf.fn plan hValid hNil args rets m₀ m₁
    (F ∗ ((interpBufMem x86V4Arch.logic m₁ ∗ F) -∗ spec.post args rets))
    (spec.post args) (spec.post args) hReach ?_
  change (interpBufMem x86V4Arch.logic m₁ ∗
    (F ∗ ((interpBufMem x86V4Arch.logic m₁ ∗ F) -∗ spec.post args rets))) ⊢ spec.post args rets
  exact X86.Entails.trans
    (by sep_perm : _ ⊢ (((interpBufMem x86V4Arch.logic m₁ ∗ F) -∗ spec.post args rets) ∗
      (interpBufMem x86V4Arch.logic m₁ ∗ F)))
    (X86.sepImp_elim X86.Entails.rfl)

/-- **Tier 1 (`PureReaches`)**: memory-free, call-free `BufReaches` with `m₀ = m₁ = []`, exiting
    directly to `ABI.FnSpecAt`. -/
theorem x86_fnSpec_of_pureReaches {runCfg : X86.RunCfg} {P : MidProg} {env : X86EnvCtx}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv X86Loc} {mf : MidFn}
    {plan : Mem2RegPlan} {spec : V4CallSpec X86.SepProp}
    (hLinked : X86ProgLinked runCfg .erased P env)
    (hFn : P.fns sym = some mf) (hCc : mf.cc = ccId)
    (hConv : env.callConvs.lookup ccId = some cc)
    (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hPure : ∀ (args : List Val) (ab : AllocaId → BitVec 64), mf.abPred ab →
      ∃ rets : List Val,
        BufReaches (promoteFn mf.fn plan) env.symAddr ab env.callCfg.tlsBase
          (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = [])
          mf.fn.entry args (initRegs plan) [] ∧
        (spec.pre args ⊢ spec.post args rets)) :
    FnSpecAt runCfg (env.symAddr sym) env.ctx (env.mkFnSpec .erased sym cc spec) := by
  refine fnSpec_of_wpProgCall hLinked hConv fun args =>
    wpProgCall_enter (A := x86V4Arch) hFn hCc fun ab hab => ?_
  change (spec.pre args ∗ midAllocaRes x86V4Arch.logic mf.fn.allocas ab) ⊢ _
  rw [← boundedAllocas_eq_midAllocaRes mf.fn.allocas ab]
  obtain ⟨rets, hReach, hPost⟩ := hPure args ab hab
  exact wpFnTerm_of_pureReaches
    (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
    env.toV4 env.callCfg ab (fun o _ => runCfg.onExit o)
    (x86ProgSyscallFrame runCfg P env)
    mf.fn plan hValid hNil args rets (spec.pre args) (spec.post args) (spec.post args)
    hReach hPost

end ProofLib.X86.Program

end
