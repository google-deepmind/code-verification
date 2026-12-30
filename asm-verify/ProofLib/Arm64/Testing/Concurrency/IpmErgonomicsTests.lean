/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Core.MtWpUnified
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Core.MtInvariants
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.CompiledProtocols
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.SpscRing
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import Iris.BI.DerivedLaws

/-!
# IPM + CompiledProtocols Ergonomics & Before-vs-After Benchmark Suite

Untrusted regression and ergonomics benchmark suite (`Role::Test`, `0` TCB edits, zero Iris in
public signatures) demonstrating how `ProofLib.Arm64.Concurrent.Lib.Ipm` (`mt_*` tactics) and
`ProofLib.Arm64.Concurrent.Lib.CompiledProtocols` simplify multi-threaded AArch64 proofs:

1. **Test 1 — Compiled `SWPA`+`STLR` Spinlock (`compiledSpinLock_acquire_spec` / `release_spec`)**:
   4-insn acquire (`mov w8,#1; swpa w8,w8,[x0]; cbnz w8,-4; ret`) + 2-insn release
   (`stlr wzr,[x0]; ret`) over arbitrary (possibly non-timeless) `R` via `mt_loeb` + `mt_step` +
   `CompiledSpinLockInv`.
2. **Test 2 — Higher-Order Non-Timeless `£ 1` Invariant + Custom `{Extra}` Ghost State**:
   `OneShotUR (BitVec 64)` + `ExclTokUR` with a non-timeless invariant opened via
   `mt_inv ... using hLc` + `mt_mod` + `mt_frame`, with zero `[Timeless P]` assumption.
3. **Test 3 — Complete Closed 2-Thread `ProcessPartialRunsTo` Shared-Counter End-to-End Theorem**:
   Parent spawns worker via `SYS_clone(0x50f00)`, both acquire `CompiledSpinLockInv`, increment a
   shared 64-bit counter, release, synchronize on `CompiledLatchInv`, worker calls `SYS_exit(0)`,
   parent reads `counter = 2` and calls `SYS_exit_group(2)`.
-/

set_option autoImplicit false
local stepindex Nat

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs MachineFrag UserVaMapped SigStateInvCore stdioOutFdEntry
  fragSigAltStack fragSigMask fragSigPending fragStdout fragStderr fragFsEntries)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

namespace ProofLib.Arm64.Testing.Concurrency

/-! ## Custom Ghost Camera Bundle & Shared Helpers -/

private abbrev DemoExtra : Nat → Iris.GFunctor
  | 0 => ⟨Iris.constOF (OneShotUR Unit)⟩
  | 1 => ⟨Iris.constOF ExclTokUR⟩
  | 2 => ⟨Iris.constOF (GhostVarUR Nat)⟩
  | 3 => ⟨Iris.constOF (OneShotUR (BitVec 64))⟩
  | _ => ⟨Iris.constOF Unit⟩

local instance : InConstG DemoExtra (OneShotUR Unit) := ⟨0, rfl⟩
local instance : InConstG DemoExtra ExclTokUR := ⟨1, rfl⟩
local instance : InConstG DemoExtra (GhostVarUR Nat) := ⟨2, rfl⟩
local instance : InConstG DemoExtra (OneShotUR (BitVec 64)) := ⟨3, rfl⟩

private abbrev wNop       : BitVec 32 := 0xd503201f#32 -- nop
private abbrev wMovW8_1   : BitVec 32 := 0x52800028#32 -- movz w8, #1
private abbrev wSwpaW8X0  : BitVec 32 := 0xb8a88008#32 -- swpa w8, w8, [x0]
private abbrev wCbnzW8M4  : BitVec 32 := 0x35ffffe8#32 -- cbnz w8, #-4
private abbrev wCbzW8M4   : BitVec 32 := 0x34ffffe8#32 -- cbz  w8, #-4
private abbrev wRet       : BitVec 32 := 0xd65f03c0#32 -- ret
private abbrev wStlrWzrX0 : BitVec 32 := 0x889ffc1f#32 -- stlr wzr, [x0]
private abbrev wStlrW8X0  : BitVec 32 := 0x889ffc08#32 -- stlr w8, [x0]
private abbrev wLdarW8X0  : BitVec 32 := 0x88dffc08#32 -- ldar w8, [x0]

private abbrev compiledAcqWords  : List (BitVec 32) := [wMovW8_1, wSwpaW8X0, wCbnzW8M4, wRet]
private abbrev compiledRelWords  : List (BitVec 32) := [wStlrWzrX0, wRet]
private abbrev compiledSigWords  : List (BitVec 32) := [wMovW8_1, wStlrW8X0, wRet]
private abbrev compiledWaitWords : List (BitVec 32) := [wLdarW8X0, wCbzW8M4, wRet]

/-- Forward-chaining cut for any Iris entailment `h : A ⊢ B` inside `MT-IPM`. -/
private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

/-- Non-destructive pure observation: extract `φ` from `A ⊢ ⌜φ⌝` while retaining `A`. -/
private theorem pure_observe {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) : iprop(A ∗ (∀ (_ : φ), A -∗ Q)) ⊢ Q :=
  wand_elim ((and_intro h .rfl).trans (imp_elim (pure_elim' fun hφ =>
    imp_intro (and_elim_r.trans (wand_intro ((sep_mono .rfl (forall_elim hφ)).trans
      (sep_comm.mp.trans (wand_elim .rfl))))))))

private theorem writeReg_w32_x8 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x8 (v.zeroExtend 64) = { rb with x8 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

/-- Symbolic non-zero `CBNZ W8, #-4` step rule (`mt_step` uses definitional `whnf`). -/
private theorem wpStop_cbnz_w8_nz {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnz : rb.x8.truncate 32 ≠ 0#32) :
    iprop(codeWord (Extra := Extra) pc wCbnzW8M4 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ wpStop prog stop tid E (pc - 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : evalPureWord? pc wCbnzW8M4 rb = some (pc - 4#64, rb) := by
    have hneq : ((rb.x8.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
      hnz (by simpa using congrArg (BitVec.truncate 32) h)
    have hpc : pc + 0xfffffffffffffffc#64 = pc - 4#64 := by bv_omega
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x35ffffe8#32 = some (.cbz .W32 true .x8 0xfffffffffffffffc#64) by decide]
    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr]
    change some (if ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x8) == 0#64) != true) = true then
      pc + 0xfffffffffffffffc#64 else pc + 4#64, rb) = some (pc - 4#64, rb)
    simp only [hneq, hpc]; rfl
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗ wpStop prog stop tid E (pc - 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩; mt_specialize hK with hLc hR; mt_exact hK

/-- Symbolic non-zero `CBZ W8, #-4` fallthrough step rule. -/
private theorem wpStop_cbz_w8_nz {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnz : rb.x8.truncate 32 ≠ 0#32) :
    iprop(codeWord (Extra := Extra) pc wCbzW8M4 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  have heval : evalPureWord? pc wCbzW8M4 rb = some (pc + 4#64, rb) := by
    have hneq : ((rb.x8.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
      hnz (by simpa using congrArg (BitVec.truncate 32) h)
    dsimp only [evalPureWord?]
    rw [show Arm64.decode 0x34ffffe8#32 = some (.cbz .W32 false .x8 0xfffffffffffffffc#64) by decide]
    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr]
    change some (if (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x8) == 0#64) = true then
      pc + 0xfffffffffffffffc#64 else pc + 4#64, rb) = some (pc + 4#64, rb)
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop(regsOwnAt tid rb -∗ wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK

/-! ## Test 1: Compiled `SWPA`+`STLR` Spinlock Specs via `mt_loeb` + `mt_step` + `CompiledSpinLockInv` -/

/-- Acquire spec for compiler-emitted `mov w8,#1; swpa w8,w8,[x0]; cbnz w8,-4; ret`
    against `CompiledSpinLockInv N l R` for arbitrary (possibly non-timeless) `R`. -/
private theorem compiledSpinLock_acquire_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {acqPc l : BitVec 64}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : acqPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(mtCpuLse ∗ codeWords acqPc compiledAcqWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (regsOwnAt tid { rb with x8 := 0#64 } -∗ exclMonAt tid none -∗ R -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E acqPc := by
  have ha4 : (acqPc + 4#64).toNat % 4 = 0 := by bv_omega
  have ha8 : (acqPc + 8#64).toNat % 4 = 0 := by bv_omega
  have ha12 : (acqPc + 12#64).toNat % 4 = 0 := by bv_omega
  have hpc8 : acqPc + 4#64 + 4#64 = acqPc + 8#64 := by bv_omega
  have hpc12 : acqPc + 8#64 + 4#64 = acqPc + 12#64 := by bv_omega
  have hpc4 : acqPc + 8#64 - 4#64 = acqPc + 4#64 := by bv_omega
  let Post : MtIPropFor Extra := iprop(regsOwnAt tid { rb with x8 := 0#64 } -∗
    exclMonAt tid none -∗ R -∗ wpStop prog stop tid E rb.x30)
  let Loop : MtIPropFor Extra := iprop(∀ (w : BitVec 32) (r : ExclRes) (_ : w ≠ 0#32),
    (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x8 := w.zeroExtend 64 } -∗
    exclMonAt tid r -∗ Post -∗ wpStop prog stop tid E (acqPc + 4#64))
  have hLoop : iprop(mtCpuLse ∗ codeWords acqPc compiledAcqWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace) ⊢
      Loop := by
    mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLock, #hErased⟩⟩⟩
    mt_loeb as IH
    dsimp only [Loop]
    mt_intro %w %r' %hw hLc hRegs hExcl hK
    mt_apply (compiledSpinLock_swpa_step_lc_later (prog := prog) (stop := stop)
      (tid := tid) (N := N) (E := E) (pc := acqPc + 4#64) (l := l) (word := wSwpaW8X0)
      (acq := true) (rel := false) (rs := .x8) (rn := .x0) (rt := .x8)
      (rb := { rb with x8 := w.zeroExtend 64 }) (r := r') (R := R) (L := Loop)
      (F := iprop(codeWords acqPc compiledAcqWords ∗ erasedTrace ∗ Post))
      ha4 (by decide) (by decide) hx0
      (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hw) hsub .rfl fun old => ?_)
    · mt_frame
      mt_apply (codeWords_lookup (pc := acqPc) (ws := compiledAcqWords) 1 rfl (by bv_omega))
      mt_exact hCode
    · have hrbOld : ({ rb with x8 := w.zeroExtend 64 }).writeReg .W32 .x8 (old.zeroExtend 64) =
          { rb with x8 := old.zeroExtend 64 } := by
        simpa using writeReg_w32_x8 { rb with x8 := w.zeroExtend 64 } old
      rw [hpc8, hrbOld]
      by_cases hold : old = 0#32
      · subst hold; simp only [↓reduceIte, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
        mt_start as ⟨_, ⟨hRegs', ⟨hExcl', ⟨hR, ⟨_, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩⟩
        mt_step; rw [hpc12]; mt_step
        dsimp only [Post]
        mt_specialize hK' with hRegs' hExcl' hR; mt_exact hK'
      · simp only [hold, ↓reduceIte]
        mt_start as ⟨_, ⟨hRegs', ⟨hExcl', ⟨_, ⟨hIH, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩⟩
        mt_apply (wpStop_cbnz_w8_nz (rb := { rb with x8 := old.zeroExtend 64 }) ha8 (by simpa using hold))
        mt_frame; mt_splitl []
        · mt_apply (codeWords_lookup (pc := acqPc) (ws := compiledAcqWords) 2 rfl (by bv_omega))
          mt_exact hCode'
        · rw [hpc4]; mt_intro hLc' hRegs''
          dsimp only [Loop]
          mt_specialize hIH with %old %none %hold hLc' hRegs'' hExcl' hK'; mt_exact hIH
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hLock, ⟨#hErased, ⟨hRegs, ⟨hExcl, hK⟩⟩⟩⟩⟩⟩
  mt_step with hLc
  mt_apply (entails_cut hLoop)
  mt_splitl []; · mt_frame
  · mt_intro hL
    dsimp only [Loop]
    mt_specialize hL with %1#32 %r %(by decide : (1#32 : BitVec 32) ≠ 0#32) hLc hRegs hExcl hK
    mt_exact hL

/-- Release spec for compiler-emitted `stlr wzr,[x0]; ret` against `CompiledSpinLockInv N l R`
    for arbitrary (possibly non-timeless) `R`. -/
private theorem compiledSpinLock_release_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {relPc l : BitVec 64}
    {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : relPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = l) :
    iprop(codeWords relPc compiledRelWords ∗ CompiledSpinLockInv N l R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ R ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E relPc := by
  have ha4 : (relPc + 4#64).toNat % 4 = 0 := by bv_omega
  mt_start as ⟨#hCode, ⟨#hLock, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hR, hK⟩⟩⟩⟩⟩⟩
  mt_apply (compiledSpinLock_stlr_release_step_div (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := relPc) (l := l) (word := wStlrWzrX0)
    (rn := .x0) (rt := .xzr) (rb := rb) (r := r) (R := R)
    (F := iprop(codeWords relPc compiledRelWords ∗ erasedTrace ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ wpStop prog stop tid E rb.x30)))
    halign (by decide) (by decide) hx0 rfl hsub .rfl ?_)
  · mt_frame
    mt_apply (codeWords_lookup (pc := relPc) (ws := compiledRelWords) 0 rfl (by bv_omega))
    mt_exact hCode
  · mt_start as ⟨hRegs', ⟨hExcl', ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩
    mt_step; mt_specialize hK' with hRegs' hExcl'; mt_exact hK'

/-! ## Test 2: Non-Timeless `£ 1` Invariant + Custom `{Extra}` Ghost State (`OneShot` + `Excl`) -/

/-- Higher-order deposit invariant body over arbitrary (non-timeless) `P : MtIPropFor DemoExtra`. -/
private def hoDepositBody (γos γp γc : GName) (P : MtIPropFor DemoExtra) (v : BitVec 64) :
    MtIPropFor DemoExtra :=
  iprop(pending (α := BitVec 64) γos ∨ (shot γos v ∗ exclTok γp ∗ (P ∨ exclTok γc)))

/-- Producer opens the non-timeless invariant via `mt_inv ... using hLc`, transitions `OneShot` via
    `mt_mod` (`pending_shoot`), deposits arbitrary non-timeless `P`, and returns `shot γos v`. -/
private theorem hoDeposit_produce_wp {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {pc : BitVec 64}
    {N : AtomSep.MtIris.Namespace} {γos γp γc : GName} {P : MtIPropFor DemoExtra} {v : BitVec 64}
    {rb : MachineRegs} (halign : pc.toNat % 4 = 0) :
    iprop(codeWord pc wNop ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          inv N.mask (hoDepositBody γos γp γc P v) ∗ (£ 1 : MtIPropFor DemoExtra) ∗
          exclTok γp ∗ P ∗
          (regsOwnAt tid rb -∗ shot γos v -∗ wpStop prog stop tid ⊤ (pc + 4#64))) ⊢
      wpStop prog stop tid ⊤ pc := by
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨#hInv, ⟨hLc, ⟨hProd, ⟨hP, hK⟩⟩⟩⟩⟩⟩⟩
  mt_inv hInv using hLc as hBody
  dsimp only [hoDepositBody]
  mt_cases hBody as (hPend | ⟨#hShot, ⟨hProd2, _⟩⟩)
  · mt_apply (entails_cut (pending_shoot (Extra := DemoExtra) γos v))
    mt_splitl [hPend]; · mt_exact hPend
    · mt_intro hBupd; mt_mod hBupd as hShot0; mt_cases hShot0 as #hShot
      mt_apply (wpOneStepModeStop_mode_run_of_tot
        (wpOneStep_evalPureWord halign (show evalPureWord? pc wNop rb = some (pc + 4#64, rb) from rfl))
        (R := iprop(shot (Extra := DemoExtra) γos v ∗ exclTok γp ∗ P ∗
          (regsOwnAt tid rb -∗ shot γos v -∗ wpStop prog stop tid ⊤ (pc + 4#64)))) .rfl ?_)
      · mt_frame
      · rw [threadContOf_runnable]
        mt_start as ⟨hRegs', ⟨#hShot', ⟨hProd', ⟨hP', hK'⟩⟩⟩⟩
        mt_modintro; mt_splitl [hProd', hP']
        · mt_apply (or_intro_r (P := pending (Extra := DemoExtra) (α := BitVec 64) γos))
          mt_frame; mt_apply (or_intro_l (Q := exclTok (Extra := DemoExtra) γc)); mt_exact hP'
        · mt_specialize hK' with hRegs' hShot'; mt_exact hK'
  · mt_apply (pure_elim' (φ := False) False.elim)
    mt_apply (exclTok_exclusive (Extra := DemoExtra) γp); mt_frame

/-- Consumer mints `£ 1` via `mt_step with hLc`, opens the non-timeless invariant via
    `mt_inv ... using hLc`, and extracts arbitrary non-timeless `P` WITHOUT `▷`. -/
private theorem hoDeposit_consume_wp {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {pc : BitVec 64}
    {N : AtomSep.MtIris.Namespace} {γos γp γc : GName} {P : MtIPropFor DemoExtra} {v : BitVec 64}
    {rb : MachineRegs} (halign : pc.toNat % 4 = 0) :
    iprop(codeWords pc [wNop, wNop] ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          inv N.mask (hoDepositBody γos γp γc P v) ∗ shot γos v ∗ exclTok γc ∗
          (regsOwnAt tid rb -∗ P -∗ wpStop prog stop tid ⊤ (pc + 8#64))) ⊢
      wpStop prog stop tid ⊤ pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨#hInv, ⟨#hShot, ⟨hCons, hK⟩⟩⟩⟩⟩⟩
  mt_step with hLc
  mt_inv hInv using hLc as hBody
  dsimp only [hoDepositBody]
  mt_cases hBody as (hPend | ⟨#hShot2, ⟨hProd, hPorC⟩⟩)
  · mt_apply (pure_elim' (φ := False) False.elim)
    mt_apply (pending_shot_false (Extra := DemoExtra) γos v); mt_frame
  · mt_cases hPorC as (hP | hCons2)
    · mt_apply (wpOneStepModeStop_mode_run_of_tot
        (wpOneStep_evalPureWord ha4 (show evalPureWord? (pc + 4#64) wNop rb = some (pc + 8#64, rb) by
          rw [← hpc8]; rfl))
        (R := iprop(shot (Extra := DemoExtra) γos v ∗ exclTok γc ∗ exclTok γp ∗ P ∗
          (regsOwnAt tid rb -∗ P -∗ wpStop prog stop tid ⊤ (pc + 8#64)))) .rfl ?_)
      · mt_frame
        mt_apply (codeWords_lookup (pc := pc) (ws := [wNop, wNop]) 1 rfl (by bv_omega))
        mt_exact hCode
      · rw [threadContOf_runnable]
        mt_start as ⟨hRegs', ⟨#hShot', ⟨hCons', ⟨hProd', ⟨hP', hK'⟩⟩⟩⟩⟩
        mt_modintro; mt_splitl [hProd', hCons']
        · mt_apply (or_intro_r (P := pending (Extra := DemoExtra) (α := BitVec 64) γos))
          mt_frame; mt_apply (or_intro_r (P := P)); mt_exact hCons'
        · mt_specialize hK' with hRegs' hP'; mt_exact hK'
    · mt_apply (pure_elim' (φ := False) False.elim)
      mt_apply (exclTok_exclusive (Extra := DemoExtra) γc); mt_frame

/-! ## Test 3: Complete Closed 2-Thread `ProcessPartialRunsTo` Shared-Counter Theorem -/

private abbrev demoAcqPc    : BitVec 64 := 0x1000#64
private abbrev demoRelPc    : BitVec 64 := 0x1010#64
private abbrev demoSigPc    : BitVec 64 := 0x1018#64
private abbrev demoWaitPc   : BitVec 64 := 0x1024#64
private abbrev demoIncPc    : BitVec 64 := 0x1030#64
private abbrev demoMainPc   : BitVec 64 := 0x1058#64
private abbrev demoFailPc   : BitVec 64 := 0x1098#64
private abbrev demoWorkerPc : BitVec 64 := 0x10a4#64
private abbrev demoLockAddr : BitVec 64 := 0x4000#64
private abbrev demoCtrAddr  : BitVec 64 := 0x4008#64
private abbrev demoFlagAddr : BitVec 64 := 0x4010#64

private abbrev demoIncWords : List (BitVec 32) :=
  [ 0xaa1e03f3#32, 0xd2880000#32, 0x97fffff2#32, 0xd2880101#32, 0xf9400022#32,
    0x91000442#32, 0xf9000022#32, 0xd2880000#32, 0x97fffff0#32, 0xd61f0260#32 ]
  -- mov x19,x30; movz x0,#0x4000; bl acq; movz x1,#0x4008; ldr x2,[x1];
  -- add x2,x2,#1; str x2,[x1]; movz x0,#0x4000; bl rel; br x19

private abbrev demoMainWords : List (BitVec 32) :=
  [ 0xd281e000#32, 0xf2a000a0#32, 0xd2800001#32, 0xd2801b88#32, svc0WordU,
    0xb40001c0#32, 0xb7f80140#32, 0x97ffffef#32, 0xd2880200#32, 0x97ffffea#32,
    0xd2880000#32, 0x97ffffdf#32, 0xd2880101#32, 0xf9400020#32, 0xd2800bc8#32, svc0WordU ]
  -- clone(0x50f00); cbz worker; tbnz fail; bl inc; bl wait; bl acq; ldr x0,[ctr]; exit_group

private abbrev demoFailWords : List (BitVec 32) :=
  [ 0xd2800160#32, 0xd2800bc8#32, svc0WordU ] -- movz x0,#11; movz x8,#94; svc #0

private abbrev demoWorkerWords : List (BitVec 32) :=
  [ 0x97ffffe3#32, 0xd2880200#32, 0x97ffffdb#32, 0xd2800000#32, 0xd2800ba8#32, svc0WordU ]
  -- bl inc; movz x0,#0x4010; bl sig; movz x0,#0; movz x8,#93; svc #0

private abbrev demoCodeWords : List (BitVec 32) :=
  compiledAcqWords ++ compiledRelWords ++ compiledSigWords ++ compiledWaitWords ++
  demoIncWords ++ demoMainWords ++ demoFailWords ++ demoWorkerWords

private def demoCodeBytes : List (BitVec 8) := wordsToBytes demoCodeWords

private theorem demoCodeBytes_length : demoCodeBytes.length = 188 := by
  dsimp only [demoCodeBytes]; rw [wordsToBytes_length]; rfl

/-- Normalize unreduced `pc'` and `rb'` terms left by `mt_step` / `mt_steps` without unfolding `codeWords`. -/
local macro "mt_norm" : tactic =>
  `(tactic| simp [-codeWords_cons, -codeWords_nil,
    demoAcqPc, demoRelPc, demoSigPc, demoWaitPc, demoIncPc, demoMainPc, demoFailPc, demoWorkerPc,
    demoLockAddr, demoCtrAddr, demoFlagAddr, AtomSep.applyOptPState, AtomSep.evalLogicalPure,
    AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry, MachineRegs.readReg,
    MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg,
    MachineRegs.writeReg64, MachineRegs.writeGpr, shiftVal, shift64, RegWidth.ofBool,
    LogicalOp.ofBits, AddSubOp.ofBits, ShiftType.ofBits, Reg.fromZRBits, Reg.fromSPBits, Reg.lr,
    BitVec.zero_or])

/-- Latch signal spec (`mov w8,#1; stlr w8,[x0]; ret`) via `CompiledLatchInv`. -/
private theorem compiledLatch_signal_spec {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {sigPc flag : BitVec 64}
    {γ : CompiledLatchHandle} {R : MtIPropFor Extra} {rb : MachineRegs} {r : ExclRes}
    (halign : sigPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = flag) :
    iprop(codeWords sigPc compiledSigWords ∗ CompiledLatchInv N flag γ R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ LatchProducer γ ∗ R ∗
          (regsOwnAt tid { rb with x8 := 1#64 } -∗ exclMonAt tid none -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E sigPc := by
  have ha4 : (sigPc + 4#64).toNat % 4 = 0 := by bv_omega
  have ha8 : (sigPc + 8#64).toNat % 4 = 0 := by bv_omega
  have hpc8 : sigPc + 4#64 + 4#64 = sigPc + 8#64 := by bv_omega
  mt_start as ⟨#hCode, ⟨#hLatch, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hProd, ⟨hR, hK⟩⟩⟩⟩⟩⟩⟩
  mt_step
  mt_apply (compiledLatch_stlr_signal_step_div (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := sigPc + 4#64) (flag := flag) (γ := γ) (word := wStlrW8X0)
    (rn := .x0) (rt := .x8) (rb := { rb with x8 := 1#64 }) (r := r) (R := R)
    (F := iprop(codeWords sigPc compiledSigWords ∗ erasedTrace ∗
      (regsOwnAt tid { rb with x8 := 1#64 } -∗ exclMonAt tid none -∗
        wpStop prog stop tid E rb.x30)))
    ha4 (by decide) (by decide) hx0
    (show (({ rb with x8 := 1#64 }).readReg64 .x8).truncate 32 ≠ 0#32 by
      simp [MachineRegs.readReg64, MachineRegs.readGpr]) hsub .rfl ?_)
  · mt_frame
    mt_apply (codeWords_lookup (pc := sigPc) (ws := compiledSigWords) 1 rfl (by bv_omega))
    mt_exact hCode
  · rw [hpc8]; mt_start as ⟨hRegs', ⟨hExcl', ⟨_, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩
    mt_step; mt_specialize hK' with hRegs' hExcl'; mt_exact hK'

/-- Latch spin-wait spec (`ldar w8,[x0]; cbz w8,-4; ret`) via `mt_loeb` + `CompiledLatchInv`. -/
private theorem compiledLatch_wait_spec {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {waitPc flag : BitVec 64}
    {γ : CompiledLatchHandle} {R : MtIPropFor Extra} {rb : MachineRegs}
    (halign : waitPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = flag) :
    iprop(codeWords waitPc compiledWaitWords ∗ CompiledLatchInv N flag γ R ∗ erasedTrace) ⊢
      iprop(∀ (w : BitVec 64), (£ 1 : MtIPropFor Extra) -∗
        regsOwnAt tid { rb with x8 := w } -∗ LatchConsumer γ -∗
        (∀ v : BitVec 32, regsOwnAt tid { rb with x8 := v.zeroExtend 64 } -∗ R -∗
          wpStop prog stop tid E rb.x30) -∗
        wpStop prog stop tid E waitPc) := by
  have ha4 : (waitPc + 4#64).toNat % 4 = 0 := by bv_omega
  have ha8 : (waitPc + 8#64).toNat % 4 = 0 := by bv_omega
  have hpc8 : waitPc + 4#64 + 4#64 = waitPc + 8#64 := by bv_omega
  have hpc0 : waitPc + 4#64 + 0xfffffffffffffffc#64 = waitPc := by bv_omega
  let Post : MtIPropFor Extra := iprop(∀ v : BitVec 32,
    regsOwnAt tid { rb with x8 := v.zeroExtend 64 } -∗ R -∗ wpStop prog stop tid E rb.x30)
  let Loop : MtIPropFor Extra := iprop(∀ (w : BitVec 64), (£ 1 : MtIPropFor Extra) -∗
    regsOwnAt tid { rb with x8 := w } -∗ LatchConsumer γ -∗ Post -∗ wpStop prog stop tid E waitPc)
  mt_start as ⟨#hCode, ⟨#hLatch, #hErased⟩⟩
  mt_loeb as IH
  mt_intro %w hLc hRegs hCons hK
  mt_apply (compiledLatch_ldar_poll_step_lc_later (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := waitPc) (flag := flag) (γ := γ) (word := wLdarW8X0)
    (rn := .x0) (rt := .x8) (rb := { rb with x8 := w }) (R := R) (L := Loop)
    (F := iprop(codeWords waitPc compiledWaitWords ∗ erasedTrace ∗ Post))
    halign (by decide) (by decide) hx0 hsub .rfl ?_ fun v hv => ?_)
  · mt_frame
    mt_apply (codeWords_lookup (pc := waitPc) (ws := compiledWaitWords) 0 rfl (by bv_omega))
    mt_exact hCode
  · have hrb0 : ({ rb with x8 := w }).writeReg .W32 .x8 0#64 = { rb with x8 := 0#64 } := by
      simpa using writeReg_w32_x8 { rb with x8 := w } 0#32
    rw [hrb0]
    mt_start as ⟨_, ⟨hRegs', ⟨hCons', ⟨hIH, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩
    have hev0 : evalPureWord? (waitPc + 4#64) wCbzW8M4 { rb with x8 := 0#64 } =
        some (waitPc, { rb with x8 := 0#64 }) := by
      have h0 : evalPureWord? (waitPc + 4#64) wCbzW8M4 { rb with x8 := 0#64 } =
          some (waitPc + 4#64 + 0xfffffffffffffffc#64, { rb with x8 := 0#64 }) := rfl
      simpa only [hpc0] using h0
    mt_apply (wpStop_step_run_lc (wpOneStep_evalPureWord ha4 hev0)
      (R := iprop(LatchConsumer (Extra := Extra) γ ∗ Loop ∗ Post)) .rfl ?_)
    · mt_frame
      mt_apply (codeWords_lookup (pc := waitPc) (ws := compiledWaitWords) 1 rfl (by bv_omega))
      mt_exact hCode'
    · mt_start as ⟨hLc', ⟨hRegs'', ⟨hCons'', ⟨hIH', hK''⟩⟩⟩⟩
      dsimp only [Loop]
      mt_specialize hIH' with %0#64 hLc' hRegs'' hCons'' hK''; mt_exact hIH'
  · have hrbV : ({ rb with x8 := w }).writeReg .W32 .x8 (v.zeroExtend 64) =
        { rb with x8 := v.zeroExtend 64 } := by simpa using writeReg_w32_x8 { rb with x8 := w } v
    rw [hrbV]
    mt_start as ⟨_, ⟨hRegs', ⟨hR, ⟨_, ⟨_, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩⟩⟩⟩
    mt_apply (wpStop_cbz_w8_nz (rb := { rb with x8 := v.zeroExtend 64 }) ha4 (by simpa using hv))
    mt_frame; mt_splitl []
    · mt_apply (codeWords_lookup (pc := waitPc) (ws := compiledWaitWords) 1 rfl (by bv_omega))
      mt_exact hCode'
    · rw [hpc8]; mt_intro hRegs''
      mt_apply (wpStop_step_run_lc (wpOneStep_evalPureWord ha8
          (show evalPureWord? (waitPc + 8#64) wRet { rb with x8 := v.zeroExtend 64 } =
            some (rb.x30, { rb with x8 := v.zeroExtend 64 }) from rfl))
        (R := iprop(R ∗ Post)) .rfl ?_)
      · mt_frame
        mt_apply (codeWords_lookup (pc := waitPc) (ws := compiledWaitWords) 2 rfl (by bv_omega))
        mt_exact hCode'
      · mt_start as ⟨_, ⟨hRegs3, ⟨hR', hK''⟩⟩⟩
        dsimp only [Post]
        mt_specialize hK'' with %v hRegs3 hR'; mt_exact hK''

/-- IPM wrapper for 64-bit `LDR Rt, [Rn, #0]`. -/
private theorem wpStop_ldr64_0 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn 0#64)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
      (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_ldr64 (Extra := Extra) (dq := dq) (v := v) halign hdec hrn
      (by simpa using hea))
    (R := iprop(regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, hPt⟩, hK⟩⟩; mt_specialize hK with hR hPt; mt_exact hK

/-- IPM wrapper for 64-bit `STR Rt, [Rn, #0]`. -/
private theorem wpStop_str64_0 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn 0#64)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
        wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (wpOneStep_str64 (Extra := Extra) (old := old) (r := r) halign hdec hrn
      (by simpa using hea))
    (R := iprop(regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
      wpStop prog stop tid E (pc + 4#64)))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨⟨hR, ⟨hEx, hPt⟩⟩, hK⟩⟩; mt_specialize hK with hR hEx hPt; mt_exact hK

/-- Lock-protected 64-bit counter resource tracking parent (`γp`) and worker (`γc`) contributions
    using self-naming `"h" ∷ P` wrappers (unpacked directly via bare `mt_cases hBody`). -/
private def counterBody (γp γc : GName) : MtIPropFor DemoExtra :=
  iprop(∃ (np nc : Nat),
    "hCtr" ∷ ptsTo64 demoCtrAddr (.own 1) (BitVec.ofNat 64 (np + nc)) ∗
    "hGp" ∷ ghostHalf γp np ∗
    "hGc" ∷ ghostHalf γc nc)

/-- Ghost update advancing either parent's (`isParent = true`) or worker's (`false`) `ghostHalf`
    from `0` to `1` and re-establishing `counterBody γp γc` after incrementing `[demoCtrAddr]`. -/
private theorem counterBody_inc_bupd (γp γc : GName) (isParent : Bool) (np nc : Nat) :
    iprop(ghostHalf (Extra := DemoExtra) (if isParent then γp else γc) 0 ∗
          ptsTo64 demoCtrAddr (.own 1) (BitVec.ofNat 64 (np + nc) + 1#64) ∗
          ghostHalf γp np ∗ ghostHalf γc nc) ⊢
      |==> iprop(ghostHalf (if isParent then γp else γc) 1 ∗ counterBody γp γc) := by
  mt_start as ⟨hHalf, ⟨hCtr, ⟨hGp, hGc⟩⟩⟩
  cases isParent with
  | true =>
    mt_apply (pure_observe (ghostHalf_agree (Extra := DemoExtra) γp 0 np))
    mt_splitl [hHalf, hGp]; · mt_frame
    · mt_intro %hnp ⟨hHalf', hGp'⟩; subst hnp
      mt_apply (entails_cut (ghostHalf_update (Extra := DemoExtra) γp 0 0 1))
      mt_splitl [hHalf', hGp']; · mt_frame
      · mt_intro hUpd; mt_mod hUpd as hBoth; mt_cases hBoth as ⟨hHalf1, hGp1⟩
        mt_modintro; mt_splitl [hHalf1]; · mt_exact hHalf1
        · dsimp only [counterBody]; mt_exists 1, nc
          rw [show BitVec.ofNat 64 (0 + nc) + 1#64 = BitVec.ofNat 64 (1 + nc) by bv_omega]; mt_frame
  | false =>
    mt_apply (pure_observe (ghostHalf_agree (Extra := DemoExtra) γc 0 nc))
    mt_splitl [hHalf, hGc]; · mt_frame
    · mt_intro %hnc ⟨hHalf', hGc'⟩; subst hnc
      mt_apply (entails_cut (ghostHalf_update (Extra := DemoExtra) γc 0 0 1))
      mt_splitl [hHalf', hGc']; · mt_frame
      · mt_intro hUpd; mt_mod hUpd as hBoth; mt_cases hBoth as ⟨hHalf1, hGc1⟩
        mt_modintro; mt_splitl [hHalf1]; · mt_exact hHalf1
        · dsimp only [counterBody]; mt_exists np, 1
          rw [show BitVec.ofNat 64 (np + 0) + 1#64 = BitVec.ofNat 64 (np + 1) by bv_omega]; mt_frame

/-- Shared critical-section spec for `demoIncWords` (`bl acq; ldr/add/str; bl rel; br x19`),
    reused by BOTH parent (`isParent = true`) and worker (`isParent = false`). -/
private theorem demoInc_spec {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {Nlock : AtomSep.MtIris.Namespace} {γp γc : GName} {rb : MachineRegs} {r : ExclRes}
    (isParent : Bool) :
    iprop(mtCpuLse ∗ codeWords demoAcqPc compiledAcqWords ∗ codeWords demoRelPc compiledRelWords ∗
          codeWords demoIncPc demoIncWords ∗
          CompiledSpinLockInv Nlock demoLockAddr (counterBody γp γc) ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ghostHalf (if isParent then γp else γc) 0 ∗
          (∀ rb' : MachineRegs, exclMonAt tid none -∗
            ghostHalf (if isParent then γp else γc) 1 -∗ regsOwnAt tid rb' -∗
            wpStop prog stop tid ⊤ rb.x30)) ⊢
      wpStop prog stop tid ⊤ demoIncPc := by
  mt_start as ⟨#hLse, ⟨#hAcq, ⟨#hRel, ⟨#hInc, ⟨#hLock, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hHalf, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_step; mt_step; mt_step; mt_norm
  mt_apply (compiledSpinLock_acquire_spec (N := Nlock) (acqPc := demoAcqPc) (l := demoLockAddr)
    (R := counterBody γp γc) (rb := { rb with x0 := demoLockAddr, x19 := rb.x30, x30 := 0x103c#64 })
    (r := r) (by decide) Nlock.sub_top rfl)
  mt_frame; mt_intro hRegs' hExcl' hBody
  mt_cases hBody
  mt_step; mt_norm
  mt_apply (wpStop_ldr64_0 (pc := 0x1040#64) (ea := demoCtrAddr) (word := 0xf9400022#32)
    (rn := .x1) (rt := .x2)
    (rb := { rb with x0 := demoLockAddr, x1 := demoCtrAddr, x8 := 0#64, x19 := rb.x30, x30 := 0x103c#64 })
    (dq := .own 1) (v := BitVec.ofNat 64 (np + nc)) (by decide) (by decide) (by decide) rfl)
  mt_splitl []
  · mt_apply (codeWords_lookup (pc := demoIncPc) (ws := demoIncWords) 4 rfl (by decide)); mt_exact hInc
  · mt_frame; mt_intro hRegs1 hCtr1; mt_norm; mt_step; mt_norm
    mt_apply (wpStop_str64_0 (pc := 0x1048#64) (ea := demoCtrAddr) (word := 0xf9000022#32)
      (rn := .x1) (rt := .x2)
      (rb := { rb with x0 := demoLockAddr, x1 := demoCtrAddr,
                       x2 := BitVec.ofNat 64 (np + nc) + 1#64, x8 := 0#64,
                       x19 := rb.x30, x30 := 0x103c#64 })
      (old := BitVec.ofNat 64 (np + nc)) (r := none) (by decide) (by decide) (by decide) rfl)
    mt_splitl []
    · mt_apply (codeWords_lookup (pc := demoIncPc) (ws := demoIncWords) 6 rfl (by decide)); mt_exact hInc
    · mt_frame; mt_intro hRegs2 hExcl2 hCtr2; mt_norm
      mt_apply (entails_cut (counterBody_inc_bupd γp γc isParent np nc))
      mt_splitl [hHalf, hCtr2, hGp, hGc]; · mt_frame
      · mt_intro hUpd; mt_mod hUpd as hBoth; mt_cases hBoth as ⟨hHalf1, hBody1⟩
        mt_step; mt_step; mt_norm
        let rbRel : MachineRegs := { rb with x0 := demoLockAddr, x1 := demoCtrAddr,
                                             x2 := BitVec.ofNat 64 (np + nc) + 1#64, x8 := 0#64,
                                             x19 := rb.x30, x30 := 0x1054#64 }
        mt_apply (compiledSpinLock_release_spec (N := Nlock) (relPc := demoRelPc)
          (l := demoLockAddr) (R := counterBody γp γc) (rb := rbRel) (r := none)
          (by decide) Nlock.sub_top rfl)
        mt_frame; mt_intro hRegs3 hExcl3
        dsimp only [rbRel]; mt_step; mt_norm
        mt_specialize hK with %rbRel hExcl3 hHalf1 hRegs3; mt_exact hK

/-- Initial AArch64 machine state hosting the 47-instruction 2-thread counter program at `0x1000`
    and 20 zeroed RW bytes at `0x4000` (spinlock, 64-bit counter, latch flag). -/
public def demoCounterInitState : Arm64.State :=
  { regs := RegFile.empty, vregs := VRegFile.empty, sp := 0x40000#64, pc := demoMainPc,
    pstate := PState.zero,
    mem := Mem.ofFn
      (fun a => if h : (a - demoAcqPc).toNat < demoCodeBytes.length then demoCodeBytes[(a - demoAcqPc).toNat]'h else 0#8)
      (fun a =>
        if (a - demoAcqPc).toNat < demoCodeBytes.length then some Perm.rx
        else if (a - demoLockAddr).toNat < 20 then some Perm.rw
        else none),
    tpidrEl0 := 0#64, fpsr := 0#32, dit := false, exclFails := [], sve := SveState.empty,
    cpu := CpuProfile.armv8_1, status := .Running,
    os := { fs := (initFsState {}).setTree { names := [] } } }

/-- Postcondition: clean exit with code `2` on successful spawn (or `11` on clone failure). -/
public def demoCounterOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
  (out.exitCode = 2#64 ∨ out.exitCode = 11#64)

private abbrev demoExitPhi : MtState → TermOutcome → List Arm64.Effect → Prop :=
  fun _ term _ => match term with
    | .exited out => demoCounterOutcomePost out
    | .oom _ => False

private def demoInitFrag : MachineFrag :=
  AtomSep.fragCodeAt demoAcqPc demoCodeBytes •
  (AtomSep.fragPtsTo demoLockAddr (.own 1) (List.replicate 20 0#8) •
  (AtomSep.fragRegs (MachineRegs.ofState demoCounterInitState) •
  (AtomSep.fragTpidr .discard 0#64 • (fragSigAltStack {} • (fragSigMask 0#64 •
  (fragStdout [] • (fragStderr [] • (fragFsEntries (.own 1) (fun _ => none) •
  AtomSep.fragCpuProfile CpuProfile.armv8_1))))))))

private theorem demoCounterInitState_valid :
    let s0 := demoCounterInitState; let f0 := atTid mainTid demoInitFrag
    s0.status = .Running ∧ UserVaMapped s0.mem ∧ SigStateInvCore s0.os ∧
    MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧ MtTpidrDiscardOnly f0 ∧
    MtDitRel (GhostMtState.ofSingle s0) f0 ∧ MtExclMonUnknownOnly f0 := by
  have hclen : demoCodeBytes.length = 188 := demoCodeBytes_length
  refine ⟨rfl, ?_, ⟨by dsimp only [demoCounterInitState]; decide,
    by dsimp only [demoCounterInitState]; decide, rfl⟩,
    ?_, (mtTpidrDiscardOnly_atTid_iff _ _).mpr (tpidrDiscardOnly_discard _),
    mtDitRel_atTid _ _ _, (mtExclMonUnknownOnly_atTid_iff _ _).mpr trivial⟩
  · intro a hm; dsimp only [demoCounterInitState, Mem.ofFn, Mem.perm] at hm
    change a.toNat < USER_VA_LIMIT
    by_cases h1 : (a - demoAcqPc).toNat < demoCodeBytes.length
    · rw [hclen] at h1; dsimp only [USER_VA_LIMIT]; bv_omega
    · by_cases h2 : (a - demoLockAddr).toNat < 20
      · dsimp only [USER_VA_LIMIT]; bv_omega
      · simp only [h1, h2, ↓reduceIte, Option.map_none] at hm; cases hm
  · rw [mtMachineRelProp_ofSingle_iff, AtomSep.machineRelProp_iff_cpu_linux _ _ (fun _ => rfl)]
    refine ⟨⟨⟨rfl, ⟨trivial, rfl⟩, ?_, ?_, fun _ hk => (by cases hk), fun _ _ _ => Nat.le_refl _, fun _ _ hr => by
      simp only [demoInitFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo, AtomSep.fragRegs,
        AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask, fragStdout,
        fragStderr, fragFsEntries, AtomSep.fragCpuProfile, AtomSep.fragCpuBitsCore] at hr
      cases hr⟩, ?_⟩, trivial, ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩⟩
    · intro a mc hmc
      have hmc' : (AtomSep.fragPtsTo demoLockAddr (.own 1) (List.replicate 20 0#8)).dataMem a = some mc := by
        have hEq : demoInitFrag.dataMem a =
            (AtomSep.fragPtsTo demoLockAddr (.own 1) (List.replicate 20 0#8)).dataMem a := by
          change ((none : Option AtomSep.DataCellUR) •
            ((AtomSep.fragPtsTo demoLockAddr (.own 1) (List.replicate 20 0#8)).dataMem a •
              (none : Option AtomSep.DataCellUR))) = _
          cases (AtomSep.fragPtsTo demoLockAddr (.own 1) (List.replicate 20 0#8)).dataMem a <;> rfl
        exact hEq ▸ hmc
      simp only [AtomSep.fragPtsTo, List.length_replicate, show (20 : Nat) ≤ 2 ^ 64 by omega, ↓reduceIte] at hmc'
      by_cases hIdx : (a - demoLockAddr).toNat < 20
      · simp only [hIdx, ↓reduceDIte] at hmc'
        have hnotCode : ¬ ((a - demoAcqPc).toNat < demoCodeBytes.length) := by
          rw [hclen]; revert hIdx; bv_omega
        have hmcEq : mc = Iris.Csum.inr (Iris.DFrac.own 1, Iris.toAgree ⟨0#8⟩) := by
          have h1 := Option.some.inj hmc'; rw [List.getElem_replicate] at h1; exact h1.symm
        subst hmcEq
        exact ⟨Iris.DFrac.valid_own_one, 0#8, rfl,
          by simp only [AtomSep.linuxCpuView, demoCounterInitState, Mem.ofFn, Mem.metaReadable, hnotCode, hIdx, ↓reduceIte]; rfl,
          by simp only [AtomSep.linuxCpuView, demoCounterInitState, Mem.ofFn, Mem.read8, hnotCode, ↓reduceDIte],
          by simp only [AtomSep.linuxCpuView, demoCounterInitState, Mem.ofFn, Mem.perm, hnotCode, hIdx, ↓reduceIte]; rfl⟩
      · simp only [hIdx, ↓reduceDIte] at hmc'; cases hmc'
    · intro a ag ha
      have ha' : (AtomSep.fragCodeAt demoAcqPc demoCodeBytes).codeMem a = some ag := by
        have hEq : demoInitFrag.codeMem a = (AtomSep.fragCodeAt demoAcqPc demoCodeBytes).codeMem a := by
          change ((AtomSep.fragCodeAt demoAcqPc demoCodeBytes).codeMem a • (none : Option AtomSep.CodeCellUR)) = _
          cases (AtomSep.fragCodeAt demoAcqPc demoCodeBytes).codeMem a <;> rfl
        exact hEq ▸ ha
      simp only [AtomSep.fragCodeAt, show demoCodeBytes.length ≤ 2 ^ 64 by rw [hclen]; omega, ↓reduceIte] at ha'
      by_cases hIdx : (a - demoAcqPc).toNat < demoCodeBytes.length
      · simp only [hIdx, ↓reduceDIte] at ha'
        exact ⟨demoCodeBytes[(a - demoAcqPc).toNat]'hIdx, (Option.some.inj ha').symm,
          by simp only [AtomSep.linuxCpuView, demoCounterInitState, Mem.ofFn, Mem.perm, hIdx, ↓reduceIte]; rfl,
          by simp only [AtomSep.linuxCpuView, demoCounterInitState, Mem.ofFn, Mem.metaReadable, hIdx, ↓reduceIte]; rfl,
          by simp only [AtomSep.linuxCpuView, demoCounterInitState, Mem.ofFn, Mem.read8, hIdx, ↓reduceDIte]⟩
      · simp only [hIdx, ↓reduceDIte] at ha'; cases ha'
    · exact ⟨fun _ _ h => (by cases h), trivial, Nat.zero_le _, ⟨fun _ => AtomSep.fsOfdInv_setTree (AtomSep.fsOfdInv_initFsState {}) _, fun _ _ h => (by cases h)⟩,
        Nat.zero_le _, trivial,
        ⟨by dsimp only [demoCounterInitState]; decide, ⟨stdioOutFdEntry, rfl, rfl, rfl⟩, rfl⟩,
        ⟨by dsimp only [demoCounterInitState]; decide, ⟨stdioOutFdEntry, rfl, rfl, rfl⟩, rfl⟩,
        ⟨Iris.DFrac.valid_own_one, ⟨.plain (fun _ => none), rfl, ⟨rfl, rfl, rfl⟩⟩⟩,
        ⟨.gib64,
          fun _ _ => ⟨by simp [demoInitFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo, AtomSep.fragRegs,
              AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask, fragStdout,
              fragStderr, fragFsEntries, AtomSep.fragCpuProfile, AtomSep.fragCpuBitsCore, AtomSep.VaPool.add],
            fun _ _ => by simp [demoInitFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo, AtomSep.fragRegs,
              AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask, fragStdout,
              fragStderr, fragFsEntries, AtomSep.fragCpuProfile, AtomSep.fragCpuBitsCore, AtomSep.VaPool.add]⟩,
          Or.inl ⟨by simp [demoInitFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo, AtomSep.fragRegs,
              AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask, fragStdout,
              fragStderr, fragFsEntries, AtomSep.fragCpuProfile, AtomSep.fragCpuBitsCore, AtomSep.VaPool.add],
            fun _ _ => by simp [demoInitFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo, AtomSep.fragRegs,
              AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask, fragStdout,
              fragStderr, fragFsEntries, AtomSep.fragCpuProfile, AtomSep.fragCpuBitsCore, AtomSep.VaPool.add]⟩⟩,
        trivial, rfl, rfl, trivial, fun _ h => (by cases h), fun _ => trivial⟩

/-- End-to-end closed multi-threaded 2-thread shared-counter `ProcessPartialRunsTo` theorem. -/
public theorem demoCounter_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle demoCounterInitState)
      demoCounterOutcomePost (fun _ => False) (fun _ _ => True) := by
  obtain ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := demoCounterInitState_valid
  have hhw : MtHwMonRel .conc (GhostMtState.ofSingle demoCounterInitState) (atTid mainTid demoInitFrag) :=
    ⟨⟨(mtExclMonAddrUnknownOnly_atTid_iff mainTid _).mpr trivial,
      fun _ _ _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
      fun _ => by dsimp only [atTid, toThreadCpu]; split <;> trivial,
      fun _ ⟨_, hc⟩ => by dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc⟩,
      ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h; rfl)⟩⟩
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := DemoExtra)
    hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := hhw)
  rw [wpGen_eq]
  have hUnpack : ownMtFrag (Extra := DemoExtra) (atTid mainTid demoInitFrag) ⊢
      iprop(codeWords demoAcqPc compiledAcqWords ∗ codeWords demoRelPc compiledRelWords ∗
            codeWords demoSigPc compiledSigWords ∗ codeWords demoWaitPc compiledWaitWords ∗
            codeWords demoIncPc demoIncWords ∗ codeWords demoMainPc demoMainWords ∗
            codeWords demoFailPc demoFailWords ∗ codeWords demoWorkerPc demoWorkerWords ∗
            ptsTo32 demoLockAddr (.own 1) 0#32 ∗ ptsTo64 demoCtrAddr (.own 1) 0#64 ∗
            ptsTo32 demoFlagAddr (.own 1) 0#32 ∗
            regsOwnAt mainTid (MachineRegs.ofState demoCounterInitState) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (fun _ => none))) ∗
            mtCpuLse) := by
    have hCode : ownMtFrag (Extra := DemoExtra)
        (atTid mainTid (AtomSep.fragCodeAt demoAcqPc demoCodeBytes)) ⊢
        iprop(codeWords demoAcqPc compiledAcqWords ∗ codeWords demoRelPc compiledRelWords ∗
              codeWords demoSigPc compiledSigWords ∗ codeWords demoWaitPc compiledWaitWords ∗
              codeWords demoIncPc demoIncWords ∗ codeWords demoMainPc demoMainWords ∗
              codeWords demoFailPc demoFailWords ∗ codeWords demoWorkerPc demoWorkerWords) := by
      refine (codeWords_of_frag (Extra := DemoExtra) demoAcqPc demoCodeWords (by decide)).trans ?_
      simp only [demoCodeWords, codeWords_append, List.length_append, List.length_cons, List.length_nil]
      mt_start as ⟨⟨⟨⟨⟨⟨⟨#h0, #h1⟩, #h2⟩, #h3⟩, #h4⟩, #h5⟩, #h6⟩, #h7⟩; mt_frame
    have hData : ownMtFrag (Extra := DemoExtra)
        (atTid mainTid (AtomSep.fragPtsTo demoLockAddr (.own 1) (List.replicate 20 0#8))) ⊢
        iprop(ptsTo32 demoLockAddr (.own 1) 0#32 ∗ ptsTo64 demoCtrAddr (.own 1) 0#64 ∗
              ptsTo32 demoFlagAddr (.own 1) 0#32) := by
      rw [← ptsToBytes_eq_atTid]
      rw [show (List.replicate 20 (0#8 : BitVec 8)) = List.replicate (4 + 16) 0#8 from rfl,
        ptsToBytes_replicate_split (Extra := DemoExtra) demoLockAddr (.own 1) 0#8 4 16 (by omega),
        show (List.replicate 16 (0#8 : BitVec 8)) = List.replicate (4 + 12) 0#8 from rfl,
        ptsToBytes_replicate_split (Extra := DemoExtra) _ (.own 1) 0#8 4 12 (by omega),
        show (List.replicate 12 (0#8 : BitVec 8)) = List.replicate (8 + 4) 0#8 from rfl,
        ptsToBytes_replicate_split (Extra := DemoExtra) _ (.own 1) 0#8 8 4 (by omega),
        show (List.replicate 8 (0#8 : BitVec 8)) = List.replicate (4 + 4) 0#8 from rfl,
        ptsToBytes_replicate_split (Extra := DemoExtra) _ (.own 1) 0#8 4 4 (by omega),
        show (List.replicate 4 (0#8 : BitVec 8)) = leBytes32 0#32 from rfl]
      simp only [ptsToBytes_leBytes32_eq]
      mt_start as ⟨hL, ⟨_, ⟨⟨hC0, hC1⟩, hF⟩⟩⟩; mt_frame
      mt_apply (ptsTo64_of_ptsTo32 (Extra := DemoExtra) demoCtrAddr (.own 1) 0#64); mt_frame
    dsimp only [demoInitFrag]; simp only [atTid_op, ownMtFrag_op]
    mt_start as ⟨hC, ⟨hD, hRest⟩⟩
    mt_apply (entails_cut hCode); mt_splitl [hC]; · mt_exact hC
    · mt_intro ⟨#h0, ⟨#h1, ⟨#h2, ⟨#h3, ⟨#h4, ⟨#h5, ⟨#h6, #h7⟩⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut hData); mt_splitl [hD]; · mt_exact hD
      · mt_intro ⟨hL, ⟨hCtr, hFl⟩⟩
        mt_cases hRest as ⟨hR, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hOut, ⟨hErr, ⟨hFs, hCpu⟩⟩⟩⟩⟩⟩⟩
        rw [regsOwnAt_eq, tpidrOwnAt_eq]
        mt_frame
        mt_apply (mtCpuLse_of_profile (Extra := DemoExtra) (c := CpuProfile.armv8_1) rfl)
        rw [mtCpuProfileOwn_eq]; mt_exact hCpu
  mt_start as ⟨hSingle, ⟨hFrag, ⟨#hErased, hExcl⟩⟩⟩
  mt_apply (entails_cut hUnpack); mt_splitl [hFrag]; · mt_exact hFrag
  · mt_intro ⟨#hAcq, ⟨#hRel, ⟨#hSig, ⟨#hWait, ⟨#hInc, ⟨#hMain, ⟨#hFail, ⟨#hWork,
      ⟨hLockPt, ⟨hCtrPt, ⟨hFlagPt, ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hOut, ⟨hErr, ⟨hFs, #hLse⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_apply (entails_cut (ghostHalf_alloc (Extra := DemoExtra) (0 : Nat)))
    mt_splitl []; · mt_frame
    · mt_intro hAP; mt_mod hAP as hP0; mt_cases hP0 as ⟨%γp, ⟨hGpIn, hGpOut⟩⟩
      mt_apply (entails_cut (ghostHalf_alloc (Extra := DemoExtra) (0 : Nat)))
      mt_splitl []; · mt_frame
      · mt_intro hAC; mt_mod hAC as hC0; mt_cases hC0 as ⟨%γc, ⟨hGcIn, hGcOut⟩⟩
        let Nlock : AtomSep.MtIris.Namespace := nsLeft nsRoot
        let Nlatch : AtomSep.MtIris.Namespace := nsRight nsRoot
        mt_apply (entails_cut (compiledSpinLock_alloc (Extra := DemoExtra) Nlock ⊤
          (l := demoLockAddr) (counterBody γp γc) (by decide)))
        mt_splitl [hLockPt, hCtrPt, hGpIn, hGcIn]
        · mt_frame; dsimp only [counterBody]; mt_exists 0, 0; mt_frame
        · mt_intro hAL; mt_mod hAL as hLock0; mt_cases hLock0 as #hLock
          mt_apply (entails_cut (compiledLatch_alloc (Extra := DemoExtra) Nlatch ⊤
            (flag := demoFlagAddr) (ghostHalf (Extra := DemoExtra) γc 1) (by decide) (by decide)))
          mt_splitl [hFlagPt]; · mt_exact hFlagPt
          · mt_intro hAF; mt_mod hAF as hLatch0
            mt_cases hLatch0 as ⟨%γl, ⟨#hLatch, ⟨hProd, hCons⟩⟩⟩
            mt_modintro
            -- Step `main`: set up `SYS_clone(0x50f00)` and spawn worker thread 2!
            let rb0 := MachineRegs.ofState demoCounterInitState
            rw [show demoCounterInitState.pc = demoMainPc from rfl]
            mt_steps; mt_norm
            mt_apply (wpStop_clone_first_sysvsem (prog := Program.pureMem) (tid := mainTid)
              (E := ⊤) (pc := 0x1068#64)
              (rb := { rb0 with x0 := 0x50f00#64, x1 := 0#64, x8 := 220#64 })
              (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64) rfl (by decide) rfl rfl)
            mt_splitl []
            · mt_apply (codeWords_lookup (pc := demoMainPc) (ws := demoMainWords) 4 rfl (by decide))
              mt_exact hMain
            · mt_frame; mt_splitl [hGcOut, hProd]
              · -- Worker thread (`2 ≤ childTid`): `cbz workerPc` -> `inc` -> `sig` -> `SYS_exit(0)`
                mt_intro %childTid %hChildLo ⟨#hMt, ⟨hWR, ⟨_, ⟨_, ⟨_, ⟨_, hWEx⟩⟩⟩⟩⟩⟩
                mt_norm; mt_step; mt_step; mt_norm
                mt_apply (demoInc_spec (Nlock := Nlock) (γp := γp) (γc := γc)
                  (rb := { rb0 with x0 := 0#64, x1 := 0#64, x8 := 220#64, x30 := 0x10a8#64 })
                  (r := none) false)
                mt_frame; mt_intro %rbW1 hWEx1 hGc1 hWR1
                mt_step; mt_step; mt_norm
                mt_apply (compiledLatch_signal_spec (N := Nlatch) (sigPc := demoSigPc)
                  (flag := demoFlagAddr) (γ := γl) (R := ghostHalf γc 1)
                  (rb := { rbW1 with x0 := demoFlagAddr, x30 := 0x10b0#64 }) (r := none)
                  (by decide) Nlatch.sub_top rfl)
                mt_frame; mt_intro hWR2 _
                mt_steps; mt_norm
                mt_apply (wpStop_exit_thread (prog := Program.pureMem) (tid := childTid) (E := ⊤)
                  (pc := 0x10b8#64) (rb := { rbW1 with x0 := 0#64, x8 := 93#64, x30 := 0x10b0#64 })
                  rfl (by decide) (by dsimp only [Arm64.Process.Tid, mainTid] at hChildLo ⊢; omega) rfl)
                mt_splitl []
                · mt_apply (codeWords_lookup (pc := demoWorkerPc) (ws := demoWorkerWords) 5 rfl (by decide))
                  mt_exact hWork
                · mt_frame
              · -- Parent thread (`tid = 1`): spawn success (`2 ≤ retTid < PID_MAX_LIMIT`) vs failure (`-EAGAIN`/`-ENOMEM`)
                mt_intro ⟨_, ⟨_, ⟨_, ⟨_, hBranch⟩⟩⟩⟩
                mt_cases hBranch as (⟨%retTid, ⟨%hret, ⟨#hMt, hPR⟩⟩⟩ | ⟨%err, ⟨%herr, ⟨hSingle', hPR⟩⟩⟩)
                · mt_norm
                  have hRetNz : (BitVec.ofNat 64 retTid == 0#64) = false := by
                    refine beq_eq_false_iff_ne.mpr fun h => ?_
                    have hnat := congrArg BitVec.toNat h
                    simp only [BitVec.toNat_ofNat] at hnat
                    have ⟨hlo, hhi⟩ := hret
                    dsimp only [Arm64.Process.Tid] at hlo hhi
                    unfold Arm64.Process.PID_MAX_LIMIT at hhi
                    rw [Nat.mod_eq_of_lt (by omega)] at hnat
                    omega
                  have hRetPos : (BitVec.ofNat 64 retTid).getLsbD 63 = false := by
                    rw [BitVec.getLsbD_ofNat]
                    have hhi := hret.2
                    dsimp only [Arm64.Process.Tid] at hhi
                    unfold Arm64.Process.PID_MAX_LIMIT at hhi
                    have hlt : (retTid : Nat) < 2 ^ 63 := Nat.lt_trans hhi (by decide)
                    simp [Nat.testBit_lt_two_pow hlt]
                  have hevalCbz : evalPureWord? 0x106c#64 0xb40001c0#32
                      { rb0 with x0 := BitVec.ofNat 64 retTid, x1 := 0#64, x8 := 220#64 } =
                      some (0x1070#64, { rb0 with x0 := BitVec.ofNat 64 retTid, x1 := 0#64, x8 := 220#64 }) := by
                    dsimp only [evalPureWord?]
                    rw [show Arm64.decode 0xb40001c0#32 = some (.cbz .W64 false .x0 0x38#64) by decide]
                    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64,
                      MachineRegs.readGpr]
                    change some (if (BitVec.ofNat 64 retTid == 0#64) = true then _ else _, _) = _
                    rw [hRetNz]; rfl
                  have hevalTbnz : evalPureWord? 0x1070#64 0xb7f80140#32
                      { rb0 with x0 := BitVec.ofNat 64 retTid, x1 := 0#64, x8 := 220#64 } =
                      some (0x1074#64, { rb0 with x0 := BitVec.ofNat 64 retTid, x1 := 0#64, x8 := 220#64 }) := by
                    dsimp only [evalPureWord?]
                    rw [show Arm64.decode 0xb7f80140#32 = some (.tbz .W64 true .x0 63 0x28#64) by decide]
                    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr]
                    change some (if ((BitVec.ofNat 64 retTid).getLsbD 63 == true) = true then _ else _, _) = _
                    rw [hRetPos]; rfl
                  mt_step using hevalCbz; mt_step using hevalTbnz; mt_step; mt_norm
                  mt_apply (demoInc_spec (Nlock := Nlock) (γp := γp) (γc := γc)
                    (rb := { rb0 with x0 := BitVec.ofNat 64 retTid, x1 := 0#64, x8 := 220#64, x30 := 0x1078#64 })
                    (r := none) true)
                  mt_frame; mt_intro %rbP1 hPEx1 hGp1 hPR1
                  mt_step; mt_step with hLcW; mt_norm
                  have hWaitSpec := compiledLatch_wait_spec (Extra := DemoExtra)
                    (prog := Program.pureMem) (stop := termStop demoExitPhi) (tid := mainTid)
                    (N := Nlatch) (E := ⊤) (waitPc := demoWaitPc) (flag := demoFlagAddr)
                    (γ := γl) (R := ghostHalf γc 1)
                    (rb := { rbP1 with x0 := demoFlagAddr, x30 := 0x1080#64 })
                    (by decide) Nlatch.sub_top rfl
                  mt_apply (entails_cut hWaitSpec); mt_splitl []; · mt_frame
                  · mt_intro hWL
                    mt_specialize hWL with %rbP1.x8 hLcW hPR1 hCons
                    mt_apply hWL; mt_intro %v hPR2 hGc1
                    mt_step; mt_step; mt_norm
                    mt_apply (compiledSpinLock_acquire_spec (N := Nlock) (acqPc := demoAcqPc)
                      (l := demoLockAddr) (R := counterBody γp γc)
                      (rb := { rbP1 with x0 := demoLockAddr, x8 := v.zeroExtend 64, x30 := 0x1088#64 })
                      (r := none) (by decide) Nlock.sub_top rfl)
                    mt_frame; mt_intro hPR3 _ hBody
                    dsimp only [counterBody]; mt_cases hBody as ⟨%np, ⟨%nc, ⟨hCtr, ⟨hGpIn', hGcIn'⟩⟩⟩⟩
                    mt_apply (entails_cut (ghostHalf_agree (Extra := DemoExtra) γp 1 np))
                    mt_splitl [hGp1, hGpIn']; · mt_frame
                    · mt_intro %hnp; subst hnp
                      mt_apply (entails_cut (ghostHalf_agree (Extra := DemoExtra) γc 1 nc))
                      mt_splitl [hGc1, hGcIn']; · mt_frame
                      · mt_intro %hnc; subst hnc
                        mt_step; mt_norm
                        mt_apply (wpStop_ldr64_0 (pc := 0x108c#64) (ea := demoCtrAddr)
                          (word := 0xf9400020#32) (rn := .x1) (rt := .x0)
                          (rb := { rbP1 with x0 := demoLockAddr, x1 := demoCtrAddr, x8 := 0#64,
                                             x30 := 0x1088#64 })
                          (dq := .own 1) (v := BitVec.ofNat 64 (1 + 1))
                          (by decide) (by decide) (by decide) rfl)
                        mt_splitl []
                        · mt_apply (codeWords_lookup (pc := demoMainPc) (ws := demoMainWords) 13 rfl (by decide))
                          mt_exact hMain
                        · mt_frame; mt_intro hPR4 _; mt_norm; mt_step; mt_norm
                          mt_apply (wpStop_exit_group_multi (prog := Program.pureMem)
                            (Φ_exit := demoExitPhi) (tid := mainTid) (E := ⊤) (pc := 0x1094#64)
                            (rb := { rbP1 with x0 := 2#64, x1 := demoCtrAddr, x8 := 94#64, x30 := 0x1088#64 })
                            (outBytes := []) (errBytes := []) (dq := .own 1) (entries := fun _ => none)
                            rfl (by decide) rfl
                            (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inl (show (2#64 &&& 0xff#64) = 2#64 by decide)⟩))
                          mt_splitl []
                          · mt_apply (codeWords_lookup (pc := demoMainPc) (ws := demoMainWords) 15 rfl (by decide))
                            mt_exact hMain
                          · mt_frame
                · rcases herr with rfl | rfl <;> (
                    mt_norm; mt_steps; mt_norm
                    mt_apply (wpStop_exit_group_single (prog := Program.pureMem)
                      (Φ_exit := demoExitPhi) (tid := mainTid) (E := ⊤) (pc := 0x10a0#64)
                      (rb := { rb0 with x0 := 11#64, x1 := 0#64, x8 := 94#64 })
                      (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1)
                      (entries := fun _ => none) rfl (by decide) rfl
                      (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inr (show (11#64 &&& 0xff#64) = 11#64 by decide)⟩))
                    mt_splitl []
                    · mt_apply (codeWords_lookup (pc := demoFailPc) (ws := demoFailWords) 2 rfl (by decide))
                      mt_exact hFail
                    · mt_frame)

/-- Smoke test for `wpStop_futex_wait_bitset_inv_lc` on both `FUTEX_WAIT_BITSET_PRIVATE` and
    `FUTEX_WAIT_BITSET_PRIVATE | FUTEX_CLOCK_REALTIME` with `X3 = 0` and
    `X5 = FUTEX_BITSET_MATCH_ANY`. -/
private theorem futex_wait_bitset_inv_lc_smoke
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc uaddr : BitVec 64} {rb : MachineRegs}
    (hsub : N ⊆ E)
    (halign : pc.toNat % 4 = 0)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAIT_BITSET_PRIVATE ∨
           rb.x1.truncate 32 = (FUTEX_WAIT_BITSET_PRIVATE ||| FUTEX_CLOCK_REALTIME))
    (htimeout : rb.x3 = 0#64)
    (hval3 : rb.x5.truncate 32 = FUTEX_BITSET_MATCH_ANY)
    (huaddr : rb.x0 = uaddr)
    (hcont : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = -Arm64.EAGAIN) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ emp) ⊢
        wpStop Program.pureMem stop tid E (pc + 4#64)) :
    iprop(inv N (∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v) ∗
          (£ 1 : MtIPropFor Extra) ∗ codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ emp) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hop' : ((rb.x1.truncate 32 &&& 0xffffff7f#32) &&& 0xfffffeff#32) = FUTEX_WAIT_BITSET := by
    rcases hop with h | h <;> (rw [h]; decide)
  exact wpStop_futex_wait_bitset_inv_lc
    (I := iprop(∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v))
    (R := iprop(emp))
    rfl halign hnr hop' htimeout hval3 huaddr huaddr_align huaddr_va
    hsub .rfl
    (exists_elim fun v =>
      (sep_emp.mpr.trans (sep_mono .rfl (wand_intro
        (emp_sep.mp.trans (exists_intro (Ψ := fun a => ptsTo32 (Extra := Extra) uaddr (.own 1) a) v))))).trans
        (exists_intro (Ψ := fun v => iprop(ptsTo32 (Extra := Extra) uaddr (.own 1) v ∗
          (ptsTo32 uaddr (.own 1) v -∗ ∃ a, ptsTo32 (Extra := Extra) uaddr (.own 1) a))) v))
    hcont

/-- Smoke test for `wpStop_futex_wait_bitset_mask_inv_lc` with a non-`MATCH_ANY` 32-bit bitset
    mask (`0x00000005#32`). -/
private theorem futex_wait_bitset_mask_inv_lc_smoke
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc uaddr : BitVec 64} {rb : MachineRegs}
    (hsub : N ⊆ E)
    (halign : pc.toNat % 4 = 0)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAIT_BITSET_PRIVATE)
    (htimeout : rb.x3 = 0#64)
    (hval3 : rb.x5.truncate 32 = 0x00000005#32)
    (huaddr : rb.x0 = uaddr)
    (hcont : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = -Arm64.EAGAIN) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ emp) ⊢
        wpStop Program.pureMem stop tid E (pc + 4#64)) :
    iprop(inv N (∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v) ∗
          (£ 1 : MtIPropFor Extra) ∗ codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ emp) ⊢
      wpStop Program.pureMem stop tid E pc :=
  wpStop_futex_wait_bitset_mask_inv_lc
    (I := iprop(∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v))
    (R := iprop(emp))
    rfl halign hnr (by rw [hop]; decide) htimeout (by rw [hval3]; decide)
    huaddr huaddr_align huaddr_va hsub .rfl
    (exists_elim fun v =>
      (sep_emp.mpr.trans (sep_mono .rfl (wand_intro
        (emp_sep.mp.trans (exists_intro (Ψ := fun a => ptsTo32 (Extra := Extra) uaddr (.own 1) a) v))))).trans
        (exists_intro (Ψ := fun v => iprop(ptsTo32 (Extra := Extra) uaddr (.own 1) v ∗
          (ptsTo32 uaddr (.own 1) v -∗ ∃ a, ptsTo32 (Extra := Extra) uaddr (.own 1) a))) v))
    hcont

/-- Smoke test for `wpOneStep_futex_wake_bitset_private` with a non-`MATCH_ANY` 32-bit bitset
    mask (`0x00000005#32`). -/
private theorem futex_wake_bitset_private_smoke
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_BITSET_PRIVATE)
    (hval3 : rb.x5.truncate 32 = 0x00000005#32)
    (huaddr : rb.x0 = uaddr) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ n : Nat,
            ⌜n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat)⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) :=
  wpOneStep_futex_wake_bitset_private rfl halign hnr hop (by rw [hval3]; decide)
    huaddr huaddr_align huaddr_va

/-- Smoke test for `wpOneStep_futex_wake_op_private` encoding `FUTEX_OP_ADD` (`+1`) with
    `FUTEX_OP_CMP_EQ 0` (`val3 = 0x10001000#32`). -/
private theorem futex_wake_op_private_smoke
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr uaddr2 : BitVec 64}
    {oldVal : BitVec 32} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (huaddr2_align : uaddr2.toNat % 4 = 0)
    (huaddr2_va : uaddr2.toNat + 4 ≤ USER_VA_LIMIT)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_OP_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr2 : rb.x4 = uaddr2)
    (hval3 : rb.x5.truncate 32 = 0x10001000#32) :
    let maxWake1 : Nat := if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat
    let maxWake2 : Nat :=
      if !(oldVal == 0#32) then 0
      else if (rb.x3.truncate 32).toInt ≤ 0 then 1 else (rb.x3.truncate 32).toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsTo32 uaddr2 (.own 1) oldVal ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ptsTo32 uaddr2 (.own 1) (oldVal + 1#32) ∗ exclMonAt tid none ∗
          ∃ n : Nat, ⌜n ≤ maxWake1 + maxWake2⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) := by
  have hcomp : futexWakeOpCompute (futexWakeOpDecode (rb.x5.truncate 32)).1 oldVal
      (futexWakeOpDecode (rb.x5.truncate 32)).2.2.1 = some (oldVal + 1#32) := by
    rw [hval3]; rfl
  have hcmp : futexWakeOpCmp (futexWakeOpDecode (rb.x5.truncate 32)).2.1 oldVal
      (futexWakeOpDecode (rb.x5.truncate 32)).2.2.2 = some (oldVal == 0#32) := by
    rw [hval3]; rfl
  exact wpOneStep_futex_wake_op_private rfl halign hnr hop
    huaddr huaddr_align huaddr_va huaddr2 huaddr2_align huaddr2_va hcomp hcmp

/-- Smoke test for `wpOneStep_futex_requeue_private` (waking up to `X2` and requeuing up to `X3`
    waiters from `uaddr` to `uaddr2` without memory ownership). -/
private theorem futex_requeue_private_smoke
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc uaddr uaddr2 : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (huaddr2_align : uaddr2.toNat % 4 = 0)
    (huaddr2_va : uaddr2.toNat + 4 ≤ USER_VA_LIMIT)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_REQUEUE_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr2 : rb.x4 = uaddr2)
    (hval_nonneg : 0 ≤ (rb.x2.truncate 32).toInt)
    (hval2_nonneg : 0 ≤ (rb.x3.truncate 32).toInt) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot Program.pureMem stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          ∃ n : Nat,
            ⌜n ≤ (rb.x2.truncate 32).toNat + (rb.x3.truncate 32).toNat⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n })) :=
  wpOneStep_futex_requeue_private rfl halign hnr hop
    huaddr huaddr_align huaddr_va huaddr2 huaddr2_align huaddr2_va hval_nonneg hval2_nonneg

/-- Smoke test for `wpStop_futex_cmp_requeue_private_inv_lc` (atomic compare-and-requeue opening
    an invariant over `ptsTo32 uaddr (.own 1) v` with one later credit `£ 1`). -/
private theorem futex_cmp_requeue_private_inv_lc_smoke
    {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N E : CoPset} {pc uaddr uaddr2 : BitVec 64} {rb : MachineRegs}
    (hsub : N ⊆ E)
    (halign : pc.toNat % 4 = 0)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (huaddr2_align : uaddr2.toNat % 4 = 0)
    (huaddr2_va : uaddr2.toNat + 4 ≤ USER_VA_LIMIT)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_CMP_REQUEUE_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr2 : rb.x4 = uaddr2)
    (hval_nonneg : 0 ≤ (rb.x2.truncate 32).toInt)
    (hval2_nonneg : 0 ≤ (rb.x3.truncate 32).toInt)
    (hcont : ∀ ret : BitVec 64,
      (ret = -Arm64.EAGAIN ∨
        ∃ n : Nat, n ≤ (rb.x2.truncate 32).toNat + (rb.x3.truncate 32).toNat ∧
          ret = BitVec.ofNat 64 n) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ emp) ⊢
        wpStop Program.pureMem stop tid E (pc + 4#64)) :
    iprop(inv N (∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v) ∗
          (£ 1 : MtIPropFor Extra) ∗ codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ emp) ⊢
      wpStop Program.pureMem stop tid E pc :=
  wpStop_futex_cmp_requeue_private_inv_lc
    (I := iprop(∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v))
    (R := iprop(emp))
    rfl halign hnr hop huaddr huaddr_align huaddr_va huaddr2 huaddr2_align huaddr2_va
    hval_nonneg hval2_nonneg hsub .rfl
    (exists_elim fun v =>
      (sep_emp.mpr.trans (sep_mono .rfl (wand_intro
        (emp_sep.mp.trans (exists_intro (Ψ := fun a => ptsTo32 (Extra := Extra) uaddr (.own 1) a) v))))).trans
        (exists_intro (Ψ := fun v => iprop(ptsTo32 (Extra := Extra) uaddr (.own 1) v ∗
          (ptsTo32 uaddr (.own 1) v -∗ ∃ a, ptsTo32 (Extra := Extra) uaddr (.own 1) a))) v))
    hcont

end ProofLib.Arm64.Testing.Concurrency
