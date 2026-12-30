/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Dsl.Core
import ProofLib.Arm64.Concurrent.Dsl
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import Iris.BI.DerivedLaws

/-!
# Concurrent Specification DSL Unit & Elaboration Tests (`ProofLib.Arm64.Testing.Concurrency.ConcurrentSpecDslTests`)

- **Layer / Role**: Untrusted regression & elaboration test suite (`Role::Test`, `0` TCB edits).
- **Coverage**:
  1. Definitional (`rfl`) lowering of `MtFnTriple` onto `MtWpUnified.wpModeStop`.
  2. First-class persistent `FnSpecAtMt` (`Persistent`, exact `↔` bijections with `MtFnTriple` /
     `MtFnTripleWith`).
  3. Concrete AArch64 machine-code proof (`ADD X0, X0, X1; RET`) against an `mt_c_spec` via
     `mt_spec_start`, `mt_steps`, and `mt_spec_ret` (both `.tot` and `.div`).
  4. Sealed concurrent runtime specs: mutex lock/unlock + client composition via `FnSpecAtMt` +
     `mt_call`, atomic CAS with `view_shift` + disjunctive named return, dependent ghost
     quantifiers + pinned wildcards + `later_credit`, `stack_bytes` + `let` + `slice8` + `u32_zext`.
  5. Concurrent allocator interface `structure` using inline `mt_fn_spec%` fields (`mask ⊤`,
     `excl_mon arbitrary`, `stack`, `tpidr`, `preserves`, `exists`, `ensures_pure`, named return)
     and multi-call client composition (`malloc → free`).
  6. Higher-order function-pointer callback (`FnSpecAtMt` inside `requires`), AAPCS64 stack spills
     (`≥ 8` args), `u128`, `f32`/`f64`, `sret`, `MtSemType` (`arg`/`ret`), `env A ⇝ B`,
     `mt_rust_spec`, and visibility/expose/abbrev modifiers.
  7. Negative `#guard_msgs` elaboration error diagnostics.
-/

set_option autoImplicit false

local stepindex Nat

namespace ProofLib.Arm64.Testing.Concurrency.ConcurrentSpecDslTests

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep (MachineRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open ProofLib.Arm64.Concurrent.Dsl
open Iris Iris.BI

/-! ## 1. Definitional (`rfl`) Lowering & `FnSpecAtMt` Persistence / Bijection -/

private mt_c_spec add64_spec {Extra : Nat → Iris.GFunctor} (m : WpMode) (code : MtIPropFor Extra)
    fn% (a : u64, b : u64) : u64
  where
    mode m
    requires code
    returns a + b

/-- `MtFnTriple` elaborates definitionally onto `MtWpUnified.wpModeStop` (`rfl`). -/
theorem add64_triple_defeq {Extra : Nat → Iris.GFunctor} (m : WpMode)
    (code : MtIPropFor Extra) (stop : MtState → List Arm64.Effect → Prop) (pc : BitVec 64) :
    MtFnTriple stop pc (add64_spec m code) =
      (∀ (x : BitVec 64 × BitVec 64) (tid : Tid) (E : CoPset) (rb : MachineRegs) (_ : ExclRes),
        True → True → (rb.x0 = x.1 ∧ rb.x1 = x.2) →
        iprop((erasedTrace ∗ regsOwnAt tid rb ∗ code) ∗
              (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
                regsOwnAt tid rb' -∗ ⌜rb'.x0 = x.1 + x.2⌝ -∗
                wpModeStop m Program.pureMem stop tid E rb.x30)) ⊢
          wpModeStop m Program.pureMem stop tid E pc) :=
  rfl

/-- `FnSpecAtMt` is unconditionally `Persistent`. -/
example {Extra : Nat → Iris.GFunctor} (m : WpMode) (code : MtIPropFor Extra)
    (stop : MtState → List Arm64.Effect → Prop) (pc : BitVec 64) :
    Persistent (FnSpecAtMt stop pc (add64_spec m code)) :=
  inferInstance

/-- Exact bijection between `MtFnTriple` and `emp ⊢ FnSpecAtMt`. -/
example {Extra : Nat → Iris.GFunctor} (m : WpMode) (code : MtIPropFor Extra)
    (stop : MtState → List Arm64.Effect → Prop) (pc : BitVec 64) :
    ((iprop(emp) : MtIPropFor Extra) ⊢ FnSpecAtMt stop pc (add64_spec m code)) ↔
      MtFnTriple stop pc (add64_spec m code) :=
  fnSpecAtMt_iff_mtFnTriple

/-! ## 2. Concrete AArch64 Machine-Code Verification Against `mt_c_spec` -/

private abbrev wAddX0X0X1 : BitVec 32 := 0x8b010000#32 -- add x0, x0, x1
private abbrev wRet       : BitVec 32 := 0xd65f03c0#32 -- ret

private abbrev add64Code {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) : MtIPropFor Extra :=
  iprop(codeWord pc wAddX0X0X1 ∗ codeWord (pc + 4#64) wRet)

private theorem eval_add_x0_x1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc wAddX0X0X1 rb = some (pc + 4#64, { rb with x0 := rb.x0 + rb.x1 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode wAddX0X0X1 = some (.addSubShift .W64 .ADD .x0 .x0 .x1 .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, shiftVal, shift64, MachineRegs.readReg,
    MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64,
    MachineRegs.writeGpr]

private theorem eval_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc wRet rb = some (rb.x30, rb) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode wRet = some (.ret .x30) by decide]
  rfl

/-- Verify `add x0, x0, x1; ret` directly against `add64_spec` in `.div` (`wpStop`). -/
theorem add64_verified_div {Extra : Nat → Iris.GFunctor}
    (stop : MtState → List Arm64.Effect → Prop) (pc : BitVec 64)
    (halign : pc.toNat % 4 = 0) :
    MtFnTriple stop pc (add64_spec (Extra := Extra) .div (add64Code pc)) := by
  dsimp only [add64Code]
  mt_spec_start as ⟨⟨#hTr, ⟨hRegs, ⟨#hW0, #hW1⟩⟩⟩, hCont⟩
  rcases x with ⟨a, b⟩
  rcases hPre with ⟨hx0, hx1⟩
  have halign4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  mt_step using (eval_add_x0_x1 pc rb)
  mt_step using (eval_ret (pc + 4#64) { rb with x0 := rb.x0 + rb.x1 })
  mt_spec_ret hCont
  mt_split
  · mt_pure
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · mt_pure
    simp [hx0, hx1]

/-- Same routine proved in `.tot` (`twpStop`) and packed into persistent `FnSpecAtMt`. -/
theorem add64_verified_tot_fnSpec {Extra : Nat → Iris.GFunctor}
    (stop : MtState → List Arm64.Effect → Prop) (pc : BitVec 64)
    (halign : pc.toNat % 4 = 0) :
    (iprop(emp) : MtIPropFor Extra) ⊢ FnSpecAtMt stop pc (add64_spec .tot (add64Code pc)) := by
  dsimp only [add64Code]
  mt_spec_start as ⟨⟨#hTr, ⟨hRegs, ⟨#hW0, #hW1⟩⟩⟩, hCont⟩
  rcases x with ⟨a, b⟩
  rcases hPre with ⟨hx0, hx1⟩
  have halign4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  mt_step using (eval_add_x0_x1 pc rb)
  mt_step using (eval_ret (pc + 4#64) { rb with x0 := rb.x0 + rb.x1 })
  mt_spec_ret hCont
  mt_split
  · mt_pure
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · mt_pure
    simp [hx0, hx1]

/-! ## 3. Sealed Concurrent Runtime Patterns (`Mutex`, `AtomicCAS`, `WaitGroup`, `Chan`, `OnceCell`) -/

section SealedRuntimePatterns

variable {Extra : Nat → Iris.GFunctor}

/-- Mutex acquire spec (`mask_contains`, `excl_mon clobber`, arbitrary non-timeless `R`). -/
public mt_c_spec mutex_lock_spec (RuntimeCode : MtIPropFor Extra)
    (Mutex : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra)
    (N : AtomSep.MtIris.Namespace) (R : MtIPropFor Extra)
    fn% (m : ptr) : void
  where
    mask_contains N.mask
    excl_mon clobber
    requires RuntimeCode ∗ Mutex N m R
    ensures R

/-- Mutex release spec (`mask_contains`, `excl_mon clobber`, arbitrary non-timeless `R`). -/
public mt_c_spec mutex_unlock_spec (RuntimeCode : MtIPropFor Extra)
    (Mutex : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra)
    (N : AtomSep.MtIris.Namespace) (R : MtIPropFor Extra)
    fn% (m : ptr) : void
  where
    mask_contains N.mask
    excl_mon clobber
    requires RuntimeCode ∗ Mutex N m R ∗ R

/-- Sealed client composition: `lock → critical section → unlock` purely through `FnSpecAtMt`
    and `mt_call`, without unfolding any runtime predicate or writing raw BI combinators. -/
theorem sealed_mutex_lock_unlock_compose
    {RuntimeCode : MtIPropFor Extra} [Persistent RuntimeCode]
    {Mutex : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra}
    [∀ N m R, Persistent (Mutex N m R)]
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {lockPc unlockPc m : BitVec 64} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = m)
    (hCrit : ∀ rb1 : MachineRegs, PreservesCalleeRegs rb rb1 →
      iprop(regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ R ∗
            (∀ rb2 : MachineRegs, ⌜rb2.x0 = m⌝ -∗ regsOwnAt tid rb2 -∗ exclMonAt tid none -∗ R -∗
              wpStop Program.pureMem stop tid E unlockPc)) ⊢
        wpStop Program.pureMem stop tid E rb.x30)
    (hDone : ∀ rb2 : MachineRegs,
      iprop(regsOwnAt (Extra := Extra) tid rb2 ∗ exclMonAt tid none) ⊢
        wpStop Program.pureMem stop tid E rb2.x30) :
    iprop(FnSpecAtMt stop lockPc (mutex_lock_spec RuntimeCode Mutex N R) ∗
          FnSpecAtMt stop unlockPc (mutex_unlock_spec RuntimeCode Mutex N R) ∗
          RuntimeCode ∗ Mutex N m R ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r) ⊢
      wpStop Program.pureMem stop tid E lockPc := by
  mt_start as ⟨#hLock, ⟨#hUnlock, ⟨#hCode, ⟨#hMu, ⟨#hTr, ⟨hRegs, hExcl⟩⟩⟩⟩⟩⟩
  mt_call hLock with m
  mt_intro %rb1 %hcal hRegs1 hExcl1 hR
  mt_apply (hCrit rb1 hcal)
  mt_frame [hRegs1, hExcl1, hR]
  mt_intro %rb2 %hx0' hRegs2 hExcl2 hR2
  mt_call hUnlock with m
  mt_intro %rb3 %hcal3 hRegs3 hExcl3 _
  have hlr : rb3.x30 = rb2.x30 := hcal3.x30_eq
  rw [← hlr]
  mt_apply (hDone rb3)
  mt_frame

/-- Atomic 64-bit CAS spec with `view_shift` over `E \ N.mask`, named return `: (ret : u64)`,
    and disjunctive success/failure postcondition. -/
private mt_c_spec atomic_u64_cas_spec (RuntimeCode : MtIPropFor Extra)
    (AtomicU64 : AtomSep.MtIris.Namespace → BitVec 64 → (BitVec 64 → MtIPropFor Extra) → MtIPropFor Extra)
    (N : AtomSep.MtIris.Namespace) (J : BitVec 64 → MtIPropFor Extra)
    (P_in Q_ok : MtIPropFor Extra) (Q_fail : BitVec 64 → MtIPropFor Extra)
    fn% (a : ptr, expected : u64, desired : u64) : (ret : u64)
  where
    mask_contains N.mask
    excl_mon clobber
    view_shift iprop(J expected ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J desired ∗ Q_ok)
    view_shift ∀ old : BitVec 64, old ≠ expected →
      iprop(J old ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J old ∗ Q_fail old)
    requires RuntimeCode ∗ AtomicU64 N a J ∗ P_in
    ensures (⌜ret = 1#64⌝ ∗ Q_ok) ∨
            (⌜ret = 0#64⌝ ∗ ∃ old : BitVec 64, ⌜old ≠ expected⌝ ∗ Q_fail old)

/-- WaitGroup `done` spec with dependent ghost quantifiers `∀ (M : Nat) (i : Fin M) (Q : Fin M → ...)`. -/
private mt_c_spec wg_done_spec (RuntimeCode : MtIPropFor Extra) (WgHandle : Type)
    (WaitGroup : AtomSep.MtIris.Namespace → BitVec 64 → WgHandle → (M : Nat) → (Fin M → MtIPropFor Extra) → MtIPropFor Extra)
    (WgWorkerTok : WgHandle → Nat → MtIPropFor Extra)
    (N : AtomSep.MtIris.Namespace)
    fn% (wg : ptr) : void
    ∀ (γ : WgHandle) (M : Nat) (i : Fin M) (Q : Fin M → MtIPropFor Extra)
  where
    mask_contains N.mask
    excl_mon clobber
    requires RuntimeCode ∗ WaitGroup N wg γ M Q ∗ WgWorkerTok γ i.val ∗ Q i

/-- WaitGroup `add(wg, 1)` with pinned wildcard `_ : u32 := 1#32` and `later_credit`. -/
private mt_c_spec wg_add_one_spec (RuntimeCode : MtIPropFor Extra) (WgHandle : Type)
    (WaitGroup : AtomSep.MtIris.Namespace → BitVec 64 → WgHandle → (M : Nat) → (Fin M → MtIPropFor Extra) → MtIPropFor Extra)
    (WgAdder : WgHandle → Nat → MtIPropFor Extra)
    (WgWorkerTok : WgHandle → Nat → MtIPropFor Extra)
    (N : AtomSep.MtIris.Namespace)
    fn% (wg : ptr, _ : u32 := 1#32) : void
    ∀ (γ : WgHandle) (M k : Nat) (Q : Fin M → MtIPropFor Extra)
  where
    mask_contains N.mask
    excl_mon clobber
    later_credit
    requires_cond k < M
    requires RuntimeCode ∗ WaitGroup N wg γ M Q ∗ WgAdder γ k
    ensures WgAdder γ (k + 1) ∗ WgWorkerTok γ k

/-- Channel send spec with `stack_bytes 64`, `mask_contains` twice, and view-shift update. -/
private mt_c_spec chan_send_spec (RuntimeCode : MtIPropFor Extra)
    (Chan : AtomSep.MtIris.Namespace → AtomSep.MtIris.Namespace → BitVec 64 → BitVec 64 → Nat →
      (List (BitVec 64 × BitVec 64) → Bool → MtIPropFor Extra) → MtIPropFor Extra)
    (N_mu N_seq : AtomSep.MtIris.Namespace) (buf : BitVec 64) (cap : Nat)
    (UserGhost : List (BitVec 64 × BitVec 64) → Bool → MtIPropFor Extra)
    (P_in P_out : MtIPropFor Extra)
    fn% (ch : ptr, a : u64, b : u64) : void
  where
    mask_contains N_mu.mask
    mask_contains N_seq.mask
    excl_mon clobber
    stack_bytes 64
    view_shift ∀ q closed, q.length < cap →
      iprop(P_in ∗ UserGhost q closed) ⊢ iprop(|={E}=> UserGhost (q ++ [(a, b)]) closed ∗ P_out)
    requires RuntimeCode ∗ Chan N_mu N_seq ch buf cap UserGhost ∗ P_in
    ensures P_out

/-- Slice helper using `let`, `slice8 bs`, `u32_zext`, and `bool64` return. -/
private mt_c_spec slice_check_spec (RuntimeCode : MtIPropFor Extra)
    (checkFn : BitVec 32 → List (BitVec 8) → Bool)
    fn% (seed : u32_zext, buf : slice8 bs) : bool64
    ∀ (dq : DFrac) (bs : List (BitVec 8))
  where
    let n := bs.length
    requires_cond n < 2 ^ 64
    requires RuntimeCode
    preserves ptsToBytes buf dq bs
    returns checkFn seed bs

/-- Higher-order `once_call(o, initFn)` taking a first-class persistent `FnSpecAtMt` callback! -/
private mt_c_spec once_call_spec (RuntimeCode : MtIPropFor Extra)
    (OnceCell : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra → MtIPropFor Extra)
    (stop : MtState → List Arm64.Effect → Prop)
    (N : AtomSep.MtIris.Namespace) (Pre Post : MtIPropFor Extra)
    fn% (o : ptr, initFn : ptr) : void
  where
    mask_contains N.mask
    excl_mon clobber
    stack_bytes 16
    requires RuntimeCode ∗ OnceCell N o Pre Post ∗
      FnSpecAtMt stop initFn (mt_fn_spec%
        fn% () : void
        where
          excl_mon clobber
          requires Pre
          ensures Post)
    ensures Post

end SealedRuntimePatterns

/-! ## 4. Concurrent Allocator Interface Structure Using Inline `mt_fn_spec%` -/

/-- Generic concurrent allocator API modeled with inline `mt_fn_spec%` fields (`mask ⊤`,
    `excl_mon arbitrary`, `stack stackNeed`, `tpidr tpVal`, `preserves`, `exists`, named return). -/
private structure DemoAllocatorApi (Extra : Nat → Iris.GFunctor)
    (stop : MtState → List Arm64.Effect → Prop)
    (initPc tlsPtrPc mallocPc freePc posixMemalignPc : BitVec 64)
    (workerSlotAddr : BitVec 64) (maxAlloc maxAlign : Nat) where
  AllocatorCode : MtIPropFor Extra
  allocatorCode_persistent : Persistent AllocatorCode
  IsAllocator : MtIPropFor Extra
  isAllocator_persistent : Persistent IsAllocator
  ThreadSlotOwn : BitVec 64 → MtIPropFor Extra
  AllocCredit : Nat → MtIPropFor Extra
  BlockOwn : BitVec 64 → Nat → List (BitVec 8) → MtIPropFor Extra
  stackNeed : Nat
  tls_ptr_wp :
    MtFnTriple stop tlsPtrPc (mt_fn_spec%
      fn% () : ptr
      where
        callee exact
        requires AllocatorCode
        ensures_pure rb' = { rb with x0 := workerSlotAddr })
  init_wp :
    MtFnTriple stop initPc (mt_fn_spec%
      fn% () : u64
      where
        mask ⊤
        excl_mon arbitrary
        stack stackNeed
        requires AllocatorCode
        returns 1#64
        ensures IsAllocator ∗ ThreadSlotOwn 0#64 ∗ ThreadSlotOwn workerSlotAddr)
  malloc_wp :
    MtFnTriple stop mallocPc (mt_fn_spec%
      fn% (size : usize) : (ret : ptr)
      ∀ (tpVal : BitVec 64)
      where
        mask ⊤
        excl_mon arbitrary
        stack stackNeed
        requires_cond size.toNat ≤ maxAlloc
        requires IsAllocator
        tpidr tpVal
        preserves ThreadSlotOwn tpVal
        requires AllocCredit size.toNat
        exists (bs : List (BitVec 8))
        ensures BlockOwn ret size.toNat bs)
  free_wp :
    MtFnTriple stop freePc (mt_fn_spec%
      fn% (p : ptr) : void
      ∀ (tpVal : BitVec 64) (len : Nat) (bs : List (BitVec 8))
      where
        mask ⊤
        excl_mon arbitrary
        stack stackNeed
        requires IsAllocator
        tpidr tpVal
        preserves ThreadSlotOwn tpVal
        requires BlockOwn p len bs)
  posix_memalign_wp :
    MtFnTriple stop posixMemalignPc (mt_fn_spec%
      fn% (memptr : ptr, alignment : usize, size : usize) : u64
      ∀ (tpVal oldPtr : BitVec 64)
      where
        mask ⊤
        excl_mon arbitrary
        stack stackNeed
        requires_cond 8 ≤ alignment.toNat ∧ alignment.toNat ≤ maxAlign
        requires_cond size.toNat ≤ maxAlloc
        requires IsAllocator
        tpidr tpVal
        preserves ThreadSlotOwn tpVal
        requires ptsTo64 memptr (.own 1) oldPtr ∗ AllocCredit size.toNat
        returns 0#64
        exists (newPtr : BitVec 64) (bs : List (BitVec 8))
        ensures_pure newPtr.toNat % alignment.toNat = 0
        ensures ptsTo64 memptr (.own 1) newPtr ∗ BlockOwn newPtr size.toNat bs)

/-- Client composing `malloc_wp` and `free_wp` directly from `DemoAllocatorApi` via `mt_call`. -/
theorem demo_allocator_malloc_free_compose {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {initPc tlsPtrPc mallocPc freePc posixMemalignPc workerSlotAddr : BitVec 64}
    {maxAlloc maxAlign : Nat}
    (api : DemoAllocatorApi Extra stop initPc tlsPtrPc mallocPc freePc posixMemalignPc
      workerSlotAddr maxAlloc maxAlign)
    {tid : Tid} {tpVal sz : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (hsp : rb.sp.toNat % 16 = 0) (hstkn : api.stackNeed ≤ rb.sp.toNat)
    (hsz : sz.toNat ≤ maxAlloc) (hx0 : rb.x0 = sz)
    (hAfterMalloc : ∀ (rb1 : MachineRegs) (r1 : ExclRes) (bs : List (BitVec 8)),
      PreservesCalleeRegs rb rb1 →
      iprop(regsOwnAt tid rb1 ∗ exclMonAt tid r1 ∗
            mtStackUninit rb.sp api.stackNeed ∗ api.ThreadSlotOwn tpVal ∗
            api.BlockOwn rb1.x0 sz.toNat bs ∗
            (∀ rb2 : MachineRegs, ⌜rb2.x0 = rb1.x0 ∧ rb2.sp = rb.sp⌝ -∗
              regsOwnAt tid rb2 -∗ exclMonAt tid r1 -∗
              mtStackUninit rb.sp api.stackNeed -∗ api.ThreadSlotOwn tpVal -∗
              api.BlockOwn rb1.x0 sz.toNat bs -∗
              wpStop Program.pureMem stop tid ⊤ freePc)) ⊢
        wpStop Program.pureMem stop tid ⊤ rb.x30)
    (hDone : ∀ (rb3 : MachineRegs) (r3 : ExclRes),
      iprop(regsOwnAt tid rb3 ∗ exclMonAt tid r3 ∗
            mtStackUninit rb.sp api.stackNeed ∗ api.ThreadSlotOwn tpVal) ⊢
        wpStop Program.pureMem stop tid ⊤ rb3.x30) :
    iprop(api.IsAllocator ∗ erasedTrace ∗ tpidrOwnAt tid .discard tpVal ∗
          api.ThreadSlotOwn tpVal ∗ api.AllocCredit sz.toNat ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ mtStackUninit rb.sp api.stackNeed) ⊢
      wpStop Program.pureMem stop tid ⊤ mallocPc := by
  haveI := api.isAllocator_persistent
  mt_start as ⟨#hAlloc, ⟨#hTr, ⟨#hTp, ⟨hSlot, ⟨hCred, ⟨hRegs, ⟨hExcl, hStk⟩⟩⟩⟩⟩⟩⟩
  mt_call api.malloc_wp with (sz, tpVal)
  · exact ⟨hsp, hstkn⟩
  · exact ⟨hx0, hsz⟩
  mt_intro %rb1 %hcal1 hRegs1 %r1 hExcl1 hStk1 hPost1
  mt_cases hPost1 as ⟨%bs, ⟨hSlot1, hBlk1⟩⟩
  mt_apply (hAfterMalloc rb1 r1 bs hcal1)
  mt_frame [hRegs1, hExcl1, hStk1, hSlot1, hBlk1]
  mt_intro %rb2 %hrb2 hRegs2 hExcl2 hStk2 hSlot2 hBlk2
  rcases hrb2 with ⟨hx0_2, hsp_2⟩
  have hStkEq : mtStackUninit (Extra := Extra) rb2.sp api.stackNeed =
      mtStackUninit rb.sp api.stackNeed := by rw [hsp_2]
  mt_call api.free_wp with (rb1.x0, tpVal, sz.toNat, bs)
  · exact ⟨by simpa [hsp_2] using hsp, by simpa [hsp_2] using hstkn⟩
  · rw [hStkEq]; mt_frame
    mt_intro %rb3 %hcal3 hRegs3 %r3 hExcl3 hStk3 hSlot3
    have hlr : rb3.x30 = rb2.x30 := hcal3.x30_eq
    rw [← hlr]
    mt_apply (hDone rb3 r3)
    mt_frame

/-! ## 5. Full AAPCS64 Surface: Stack Spills, `u128`, `f32`/`f64`, `sret`, `MtSemType`, `env`, `mt_rust_spec` -/

section FullAbiSurface

variable {Extra : Nat → Iris.GFunctor}

/-- 10-argument function exercising AAPCS64 stack-spilled slots `a8` (`sp + 0`) and `a9` (`sp + 8`). -/
private mt_c_spec ten_args_spec {Extra : Nat → Iris.GFunctor}
    fn% (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : u64) : u64
  where
    returns a0 + a8 + a9

/-- 128-bit even-register aligned parameter (`x0` → `u64`, `x1` skipped, `(x2, x3)` → `u128`)
    plus FP parameters `f32`/`f64` (`s0`/`d1`) and `sret` (`x8`). -/
private mt_c_spec wide_fp_sret_spec {Extra : Nat → Iris.GFunctor}
    fn% (tag : u64, wide : u128, f : f32, d : f64, out : sret) : pair_u64
  where
    returns (tag, wide.extractLsb' 0 64)

/-- Opt-in `MtSemType` refinement clauses (`arg` / `ret`) and `env A ⇝ B` transition syntax. -/
private mt_rust_spec sem_type_refinement_spec (StateA StateB : MtIPropFor Extra)
    fn% (cell : ptr, buf : ptr) : (ret : ptr)
    ∀ (v : BitVec 64) (bs : List (BitVec 8))
  where
    arg cell : MutRef MtU64Cell v ⇝ (v + 1#64)
    arg buf : ShrRef (MtBytes (.own 1)) bs
    ret : Own MtU64Cell (v + 1#64)
    env StateA ⇝ StateB

/-- Modifier combinations: `@[expose] public abbrev mt_c_spec` and `trace none`. -/
@[expose] public abbrev mt_c_spec exposed_abbrev_spec {Extra : Nat → Iris.GFunctor}
    fn% (x : u32) : u32
  where
    trace none
    returns x + 1#32

/-- Named return dotted projections (`ret.toNat`, `ret.fst`, `ret.snd`), named `u32_zext`
    zero-extension canonicalization, named `option_u64`/`option_u8`, and `arg`/`ret` preceding
    `extra`. -/
private mt_c_spec aligned_ret_proj_spec {Extra : Nat → Iris.GFunctor}
    fn% (alignment : usize) : (ret : ptr)
  where
    requires_cond alignment.toNat > 0
    ensures_pure ret.toNat % alignment.toNat = 0

private mt_c_spec pair_ret_proj_spec {Extra : Nat → Iris.GFunctor}
    fn% (a : u64, b : u64) : (ret : pair_u64)
  where
    ensures_pure ret.fst = a ∧ ret.snd = b

private mt_c_spec u32_zext_named_ret_spec {Extra : Nat → Iris.GFunctor}
    fn% (x : u32_zext) : (ret : u32_zext)
  where
    ensures_pure ret = x

/-- Verify `: (ret : u32_zext)` retains upper-32-bit zero-extension canonicalization in `post`. -/
theorem u32_zext_named_ret_canon {Extra : Nat → Iris.GFunctor}
    (x : BitVec 32) (tid : Tid) (E : CoPset) (rb rb' : MachineRegs) :
    (u32_zext_named_ret_spec (Extra := Extra)).post x tid E rb rb' =
      iprop(⌜rb'.x0 = (rb'.x0.truncate 32).zeroExtend 64 ∧ rb'.x0.truncate 32 = x⌝) :=
  rfl

private mt_c_spec option_u64_named_ret_spec {Extra : Nat → Iris.GFunctor}
    fn% (x : u64) : (ret : option_u64)
  where
    ensures_pure ret.fst = 1#32 ∧ ret.snd = x

private mt_c_spec option_u8_named_ret_spec {Extra : Nat → Iris.GFunctor}
    fn% (b : u8) : (ret : option_u8)
  where
    ensures_pure ret.fst = 1#32 ∧ ret.snd = b

private abbrev TestExtra : Nat → Iris.GFunctor := fun _ => ⟨Iris.constOF Unit⟩

/-- `arg` / `ret` clauses appearing before `extra TestExtra` (without an outer `Extra` binder). -/
private mt_c_spec arg_ret_before_extra_spec
    fn% (cell : ptr) : (ret : ptr)
    ∀ (v : BitVec 64)
  where
    arg cell : Own MtU64Cell v
    ret : Own MtU64Cell v
    extra TestExtra

/-- Same clause-ordering invariance inside inline `mt_fn_spec%`. -/
private def inline_arg_ret_before_extra :=
  mt_fn_spec%
    fn% (cell : ptr) : (ret : ptr)
    ∀ (v : BitVec 64)
    where
      arg cell : Own MtU64Cell v
      ret : Own MtU64Cell v
      extra TestExtra

end FullAbiSurface

/-! ## 6. Negative Elaboration Diagnostics (`#guard_msgs`) -/

/-- error: unknown ABI parameter type 'bogus_ty'; expected u8, i8, u16, i16, u32, i32, u32_zext, u64, i64, u128, i128, usize, isize, ptr, f32, f64, bool, rust_bool, bool32, bool64, sret, sp, slice8, or slice64 -/
#guard_msgs in
private mt_c_spec bad_abi_ty {Extra : Nat → Iris.GFunctor}
    fn% (x : bogus_ty) : void
  where
    extra Extra

/-- error: unknown 'excl_mon' mode 'bogus'; expected 'none', 'clobber', or 'arbitrary' -/
#guard_msgs in
private mt_c_spec bad_excl_mon {Extra : Nat → Iris.GFunctor}
    fn% (x : u64) : void
  where
    extra Extra
    excl_mon bogus

/-- error: duplicate 'excl_mon' clause -/
#guard_msgs in
private mt_c_spec dup_excl_mon {Extra : Nat → Iris.GFunctor}
    fn% (x : u64) : void
  where
    extra Extra
    excl_mon clobber
    excl_mon arbitrary

/-- error: unknown 'callee' mode 'bogus'; expected 'aapcs64' or 'exact' -/
#guard_msgs in
private mt_c_spec bad_callee {Extra : Nat → Iris.GFunctor}
    fn% (x : u64) : void
  where
    extra Extra
    callee bogus

/-- error: duplicate 'stack' / 'stack_bytes' clause -/
#guard_msgs in
private mt_c_spec dup_stack {Extra : Nat → Iris.GFunctor}
    fn% (x : u64) : void
  where
    extra Extra
    stack 16
    stack_bytes 32

/-- error: `arg nope` does not name an ABI parameter of `fn% (...)` -/
#guard_msgs in
private mt_c_spec bad_arg_name {Extra : Nat → Iris.GFunctor}
    fn% (x : ptr) : void
  where
    extra Extra
    arg nope : Own MtU64Cell 0#64

end ProofLib.Arm64.Testing.Concurrency.ConcurrentSpecDslTests
