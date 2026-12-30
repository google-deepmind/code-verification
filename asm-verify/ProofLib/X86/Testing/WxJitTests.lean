/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.SepProp
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Core.Decode
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.WorldBase

/-!
# x86-64 One-Way W^X Dynamic Codegen Tests (`ProofLib.X86.Testing.WxJitTests`)

Self-contained engine tests verifying one-way monotonic W^X dynamic code generation on x86-64:
1. A 64-bit store (`mov [rdi], rsi`) writes a dynamically generated x86-64 function
   (`lea rax, [rdi + 1]; ret`, padded with `nop` to 8 bytes) into a writable page;
2. `mprotect(PROT_READ | PROT_EXEC)` freezes the RW page
   (`Reaches.step_syscall_mprotect_rw_to_rx_uninit_tail`) into persistent `codeAt base jitIncBytes`;
3. Iris persistence (`SepPersistent (codeAt ...)`, `pers_dup`) lets the caller invoke the freshly
   frozen function twice with different arguments (`v1`, `v2`), returning `v1 + 1` and `v2 + 1`
   while framing arbitrary caller state `F`.
-/

set_option autoImplicit false

namespace X86.Testing

open AtomSep (Dfrac)
open scoped X86.SepNotation

/-! ## Concrete x86-64 Encodings -/

/-- `lea rax, [rdi + 1]` (`48 8d 47 01`). -/
@[expose] public def leaRaxRdiPlus1Bytes : List (BitVec 8) := [0x48#8, 0x8d#8, 0x47#8, 0x01#8]

/-- `ret` (`c3`). -/
@[expose] public def jitRetBytes : List (BitVec 8) := [0xc3#8]

/-- 8-byte dynamically emitted function: `lea rax, [rdi + 1]; ret; nop; nop; nop`. -/
@[expose] public def jitIncBytes : List (BitVec 8) :=
  leaRaxRdiPlus1Bytes ++ jitRetBytes ++ [0x90#8, 0x90#8, 0x90#8]

/-- 64-bit little-endian word encoding `jitIncBytes`. -/
@[expose] public def jitIncWord64 : BitVec 64 := 0x909090c301478d48#64

/-- `mov [rdi], rsi` (`48 89 37`): 64-bit store of `rsi` into `[rdi]`. -/
@[expose] public def movMemRdiRsiBytes : List (BitVec 8) := [0x48#8, 0x89#8, 0x37#8]

public theorem decode_leaRaxRdiPlus1 :
    X86.decode leaRaxRdiPlus1Bytes =
      some (.lea .Q64 .rax { base := some .rdi, disp := 1#64 }, 4) := by
  decide +kernel

public theorem decode_jitRet :
    X86.decode jitRetBytes = some (.ret 0#16, 1) := by
  decide +kernel

public theorem decode_movMemRdiRsi :
    X86.decode movMemRdiRsiBytes =
      some (.mov .Q64 (.mem { base := some .rdi }) (.reg .rsi), 3) := by
  decide +kernel

private theorem leBytes64_jitIncWord64 : AsmCore.leBytes64 jitIncWord64 = jitIncBytes := by
  decide +kernel

/-! ## Step 1: Reusable Spec for Frozen JIT Function (`lea rax, [rdi + 1]; ret`) -/

/-- Calling a frozen `jitIncBytes` function at `jitAddr` with return address `retAddr` on `[rsp]`
    computes `rax := rdi + 1`, pops `rsp := rsp + 8`, and returns to `retAddr`.
    Because `codeAt jitAddr jitIncBytes` is `SepPersistent`, callers can duplicate and invoke it
    arbitrarily many times with zero exclusive code cost. -/
public theorem jit_inc_spec {cfg : RunCfg} {jitAddr retAddr : BitVec 64} {rb : X86Regs}
    {q : Dfrac} {F : SepProp}
    (hext0 : cfg.prog.externAt? jitAddr = none)
    (hext1 : cfg.prog.externAt? (jitAddr + 4#64) = none) :
    Reaches cfg jitAddr
      (codeAt jitAddr jitIncBytes ∗ regsOwn rb ∗ ptsToU64 (rb.readReg64 .rsp) q retAddr ∗ F)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        regsOwn ((rb.writeReg64 .rax (rb.readReg64 .rdi + 1#64)).writeReg64 .rsp
          (rb.readReg64 .rsp + 8#64)) ∗
        ptsToU64 (rb.readReg64 .rsp) q retAddr ∗ F) := by
  let rb1 := rb.writeReg64 .rax (rb.readReg64 .rdi + 1#64)
  have hsplit : codeAt jitAddr jitIncBytes =
      (codeAt jitAddr leaRaxRdiPlus1Bytes ∗ codeAt (jitAddr + 4#64) jitRetBytes ∗
        codeAt (jitAddr + 5#64) [0x90#8, 0x90#8, 0x90#8]) := by
    change codeAt jitAddr (leaRaxRdiPlus1Bytes ++ (jitRetBytes ++ [0x90#8, 0x90#8, 0x90#8])) = _
    rw [codeAt_append (by decide), codeAt_append (by decide)]
    have h4 : BitVec.ofNat 64 leaRaxRdiPlus1Bytes.length = 4#64 := rfl
    have h5 : jitAddr + 4#64 + BitVec.ofNat 64 jitRetBytes.length = jitAddr + 5#64 := by
      change jitAddr + 4#64 + 1#64 = jitAddr + 5#64; bv_omega
    rw [h4, h5]
  have hlea : Reaches cfg jitAddr
      (codeAt jitAddr leaRaxRdiPlus1Bytes ∗ regsOwn rb)
      (fun pc' => ⌜pc' = jitAddr + 4#64⌝ ∗ regsOwn rb1) := by
    refine Reaches.step_pure_det hext0 (by decide) (by decide) decode_leaRaxRdiPlus1 ?_
    intro s hrun hrip hrb
    have hdi : s.readReg64 .rdi = rb.readReg64 .rdi := by rw [← hrb]; rfl
    have hres : X86.execInstPure (.lea .Q64 .rax { base := some .rdi, disp := 1#64 })
        leaRaxRdiPlus1Bytes.length s =
        EvalResult.pure ((s.writeReg64 .rax (rb.readReg64 .rdi + 1#64)).setRip (jitAddr + 4#64)) := by
      dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, CpuState.writeRegSize,
        EvalResult.pure, leaRaxRdiPlus1Bytes, List.length_cons, List.length_nil]
      rw [hdi, hrip]
      have h4 : BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = 4#64 := rfl
      rw [h4]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [hres]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change X86Regs.ofState ((s.writeReg64 .rax (rb.readReg64 .rdi + 1#64)).setRip (jitAddr + 4#64)) =
      rb.writeReg64 .rax (rb.readReg64 .rdi + 1#64)
    rw [← hrb]; rfl
  have hrsp1 : rb1.readReg64 .rsp = rb.readReg64 .rsp := by
    simp [rb1, X86Regs.writeReg64, X86Regs.readReg64, X86.RegFile.set, X86.RegFile.get]
  rw [hsplit]
  refine Reaches.bind_at (nextPc := jitAddr + 4#64)
    (Q := codeAt (jitAddr + 4#64) jitRetBytes ∗ regsOwn rb1 ∗
      ptsToU64 (rb1.readReg64 .rsp) q retAddr ∗ F) ?_ ?_
  · refine reaches_conseq
      ?_ (fun _ => by rw [hrsp1]; exact Entails.of_eq (by sep_perm))
      (reaches_frame (codeAt (jitAddr + 4#64) jitRetBytes ∗ ptsToU64 (rb.readReg64 .rsp) q retAddr ∗ F) hlea)
    calc (codeAt jitAddr leaRaxRdiPlus1Bytes ∗ codeAt (jitAddr + 4#64) jitRetBytes ∗
            codeAt (jitAddr + 5#64) [0x90#8, 0x90#8, 0x90#8]) ∗
          regsOwn rb ∗ ptsToU64 (rb.readReg64 .rsp) q retAddr ∗ F
      _ = ((codeAt jitAddr leaRaxRdiPlus1Bytes ∗ regsOwn rb) ∗
            (codeAt (jitAddr + 4#64) jitRetBytes ∗ ptsToU64 (rb.readReg64 .rsp) q retAddr ∗ F)) ∗
            codeAt (jitAddr + 5#64) [0x90#8, 0x90#8, 0x90#8] := by sep_perm
      _ ⊢ (codeAt jitAddr leaRaxRdiPlus1Bytes ∗ regsOwn rb) ∗
            (codeAt (jitAddr + 4#64) jitRetBytes ∗ ptsToU64 (rb.readReg64 .rsp) q retAddr ∗ F) :=
          sepConj_elim_left _ _
  · refine reaches_conseq (by simp only [sepConj_assoc]; exact Entails.refl _)
      (fun _ => by rw [hrsp1]; exact Entails.of_eq (by sep_perm))
      (reaches_frame F (step_ret (cfg := cfg) (pc := jitAddr + 4#64) (retAddr := retAddr)
        (rb := rb1) (q := q) hext1))

/-! ## Step 2: End-to-End W^X Sequence (Store → `mprotect(RW → RX)` → Persistent Double Call) -/

/-- Writes `jitIncWord64` (`lea rax, [rdi + 1]; ret; nop; nop; nop`) into an uninitialized
    writable page `[jitAddr, jitAddr + 4096)` via `mov [rdi], rsi`, leaving
    `ptsTo jitAddr .full jitIncBytes ∗ ptsToUninit (jitAddr + 8) 4088` ready to freeze. -/
public theorem x86_wx_jit_emit_bytes
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop}
    {pcWrite jitAddr : BitVec 64}
    {rbWrite : X86Regs} {F : SepProp}
    (hrdi : rbWrite.regs.get .rdi = jitAddr)
    (hrsi : rbWrite.regs.get .rsi = jitIncWord64) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    Reaches cfg pcWrite
      (codeAt pcWrite movMemRdiRsiBytes ∗ regsOwn rbWrite ∗ ptsToUninit jitAddr 4096 ∗ F)
      (fun pc' => ⌜pc' = pcWrite + 3#64⌝ ∗ regsOwn rbWrite ∗
        ptsTo jitAddr .full jitIncBytes ∗ ptsToUninit (jitAddr + 8#64) 4088 ∗ F) := by
  intro cfg
  have hsplit : ptsToUninit jitAddr 4096 =
      (ptsToUninit jitAddr 8 ∗ ptsToUninit (jitAddr + 8#64) 4088) :=
    ptsToUninit_add (addr := jitAddr) (n := 8) (m := 4088) (by decide)
  rw [hsplit]
  have hstore : Reaches cfg pcWrite
      (codeAt pcWrite movMemRdiRsiBytes ∗ regsOwn rbWrite ∗ ptsToUninit jitAddr 8)
      (fun pc' => ⌜pc' = pcWrite + 3#64⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rbWrite rbFinal⌝ ∗
          regsOwn rbFinal) ∗
        ptsTo jitAddr .full jitIncBytes) := by
    refine Reaches.step_mem_write_uninit (cfg := cfg) (pc := pcWrite) (nextPc := pcWrite + 3#64)
      (addr := jitAddr) (bs := movMemRdiRsiBytes) (rb := rbWrite) (rb' := rbWrite)
      (bsNew := jitIncBytes) (ug := 0#16) (uf := RFlagsMask.none)
      rfl (by decide) (by decide) decode_movMemRdiRsi ?_
    intro s hrun hrip hrb hcw
    have hs_rdi : s.readReg64 .rdi = jitAddr := by
      have : s.regs.get .rdi = rbWrite.regs.get .rdi := by rw [← hrb]; rfl
      simpa [X86.CpuState.readReg64, hrdi] using this
    have hs_rsi : s.readReg64 .rsi = jitIncWord64 := by
      have : s.regs.get .rsi = rbWrite.regs.get .rsi := by rw [← hrb]; rfl
      simpa [X86.CpuState.readReg64, hrsi] using this
    have hlen8 : jitIncBytes.length = 8 := rfl
    have hcw8 : s.mem.canWrite jitAddr 8 = true := hlen8 ▸ hcw
    have hea : X86.evalAddr s { base := some .rdi } movMemRdiRsiBytes.length = jitAddr := by
      simp [X86.evalAddr, X86.evalEffectiveOffset, hs_rdi]
    have hres :
        X86.execInstPure (.mov .Q64 (.mem { base := some .rdi }) (.reg .rsi))
          movMemRdiRsiBytes.length s =
        EvalResult.pure ((s.setMem (s.mem.writeBytes jitAddr (AsmCore.leBytes64 jitIncWord64))).setRip
          (pcWrite + 3#64)) := by
      have hlen3 : movMemRdiRsiBytes.length = 3 := rfl
      dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, EvalResult.pure]
      rw [hea, hrip, hlen3]
      have hr64 : s.readRegSize .Q64 .rsi = jitIncWord64 := hs_rsi
      rw [hr64]
      simp only [writeOpSize, hcw8, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        mem_write64_eq_writeBytes]
    dsimp only; rw [hres]
    refine ⟨hrun, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · exact hrb
    · intro a; exact mem_writeBytes_perm s.mem jitAddr _ a
    · intro a; exact mem_writeBytes_anon s.mem jitAddr _ a
    · intro i hi
      rw [leBytes64_jitIncWord64]
      exact mem_writeBytes_in s.mem jitAddr jitIncBytes (by decide) i hi
    · intro a hout
      rw [leBytes64_jitIncWord64]
      exact mem_writeBytes_cells_out s.mem jitAddr jitIncBytes (by decide) hout
  refine reaches_conseq (Entails.of_eq (by sep_perm)) (fun pc' => ?_)
    (reaches_frame (ptsToUninit (jitAddr + 8#64) 4088 ∗ F) hstore)
  calc (⌜pc' = pcWrite + 3#64⌝ ∗
          (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rbWrite rbFinal⌝ ∗
            regsOwn rbFinal) ∗
          ptsTo jitAddr .full jitIncBytes) ∗
        (ptsToUninit (jitAddr + 8#64) 4088 ∗ F)
    _ = ⌜pc' = pcWrite + 3#64⌝ ∗
          (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rbWrite rbFinal⌝ ∗
            regsOwn rbFinal) ∗
          (ptsTo jitAddr .full jitIncBytes ∗ ptsToUninit (jitAddr + 8#64) 4088 ∗ F) := by sep_perm
    _ ⊢ ⌜pc' = pcWrite + 3#64⌝ ∗
          regsOwn rbWrite ∗
          (ptsTo jitAddr .full jitIncBytes ∗ ptsToUninit (jitAddr + 8#64) 4088 ∗ F) := by
        refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
        refine sepExists_elim fun rbFinal => pure_sepConj_elim_left fun hag => ?_
        have heq : rbFinal = rbWrite := X86Regs.agreeExcept_zero_iff.mp hag
        rw [heq]; exact Entails.refl _

/-- End-to-end x86-64 W^X freeze + persistent double invocation:
    freezes `ptsTo jitAddr .full jitIncBytes ∗ ptsToUninit (jitAddr + 8) 4088` via
    `mprotect(PROT_READ | PROT_EXEC)` into persistent `codeAt jitAddr jitIncBytes`, then invokes
    the frozen JIT function twice (on `v1` and `v2`) by duplicating persistent `codeAt` via
    `pers_dup` (`SepPersistent`). -/
public theorem x86_wx_jit_mprotect_and_double_call
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop}
    {pcMprot jitAddr ret1 ret2 v1 v2 : BitVec 64}
    {rbMprot rbCall1 rbCall2 : X86Regs} {F : SepProp}
    (hnr : rbMprot.regs.get .rax = __NR_mprotect)
    (hrdi : rbMprot.regs.get .rdi = jitAddr)
    (hrsi : rbMprot.regs.get .rsi = 4096#64)
    (hrdx : rbMprot.regs.get .rdx = AsmCore.MMAP_PROT_RX)
    (hpg : jitAddr.toNat % AsmCore.PAGE_SIZE = 0)
    (hlim : jitAddr.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hv1 : rbCall1.readReg64 .rdi = v1)
    (hv2 : rbCall2.readReg64 .rdi = v2) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    Reaches cfg pcMprot
      (codeAt pcMprot Reaches.syscallBytes ∗ regsOwn rbMprot ∗
        ptsTo jitAddr .full jitIncBytes ∗ ptsToUninit (jitAddr + 8#64) 4088 ∗ anonRange jitAddr 4096 ∗ F)
      (fun pc' => ⌜pc' = pcMprot + 2#64⌝ ∗ Reaches.afterSyscallRegsOwn rbMprot 0#64 ∗
        codeAt jitAddr jitIncBytes ∗ anonRange jitAddr 4096 ∗ F) ∧
    (∀ q : Dfrac,
      Reaches cfg jitAddr
        (codeAt jitAddr jitIncBytes ∗ regsOwn rbCall1 ∗ ptsToU64 (rbCall1.readReg64 .rsp) q ret1 ∗ F)
        (fun pc' => ⌜pc' = ret1⌝ ∗
          regsOwn ((rbCall1.writeReg64 .rax (v1 + 1#64)).writeReg64 .rsp
            (rbCall1.readReg64 .rsp + 8#64)) ∗
          ptsToU64 (rbCall1.readReg64 .rsp) q ret1 ∗ codeAt jitAddr jitIncBytes ∗ F)) ∧
    (∀ q : Dfrac,
      Reaches cfg jitAddr
        (codeAt jitAddr jitIncBytes ∗ regsOwn rbCall2 ∗ ptsToU64 (rbCall2.readReg64 .rsp) q ret2 ∗ F)
        (fun pc' => ⌜pc' = ret2⌝ ∗
          regsOwn ((rbCall2.writeReg64 .rax (v2 + 1#64)).writeReg64 .rsp
            (rbCall2.readReg64 .rsp + 8#64)) ∗
          ptsToU64 (rbCall2.readReg64 .rsp) q ret2 ∗ codeAt jitAddr jitIncBytes ∗ F)) := by
  intro cfg
  have hpg' : (rbMprot.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0 := by rw [hrdi]; exact hpg
  have halign4096 : AsmCore.pageAlignUp (rbMprot.regs.get .rsi).toNat = 4096 := by
    rw [hrsi]; decide
  have hlim' : (rbMprot.regs.get .rdi).toNat + AsmCore.pageAlignUp (rbMprot.regs.get .rsi).toNat ≤
      X86_USER_VA_LIMIT.toNat := by rw [hrdi, halign4096]; exact hlim
  refine ⟨?_, ?_, ?_⟩
  · have hm := Reaches.step_syscall_mprotect_rw_to_rx_uninit_tail (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := pcMprot) (rb := rbMprot) (bs := jitIncBytes)
      hnr hrdx hpg' hlim' (by rw [halign4096]; decide)
    dsimp only at hm
    rw [hrdi, halign4096] at hm
    exact reaches_conseq (Entails.of_eq (by sep_perm)) (fun _ => Entails.of_eq (by sep_perm))
      (reaches_frame F hm)
  · intro q
    have hdup : codeAt jitAddr jitIncBytes =
        (codeAt jitAddr jitIncBytes ∗ codeAt jitAddr jitIncBytes) :=
      pers_dup (codeAt jitAddr jitIncBytes)
    rw [← hv1]
    refine reaches_conseq ?_ (fun _ => Entails.of_eq (by sep_perm))
      (jit_inc_spec (cfg := cfg) (jitAddr := jitAddr) (retAddr := ret1) (rb := rbCall1)
        (q := q) (F := codeAt jitAddr jitIncBytes ∗ F) rfl rfl)
    exact Entails.of_eq (by
      calc codeAt jitAddr jitIncBytes ∗ regsOwn rbCall1 ∗ ptsToU64 (rbCall1.readReg64 .rsp) q ret1 ∗ F
        _ = (codeAt jitAddr jitIncBytes ∗ codeAt jitAddr jitIncBytes) ∗
              regsOwn rbCall1 ∗ ptsToU64 (rbCall1.readReg64 .rsp) q ret1 ∗ F := by rw [← hdup]
        _ = codeAt jitAddr jitIncBytes ∗ regsOwn rbCall1 ∗ ptsToU64 (rbCall1.readReg64 .rsp) q ret1 ∗
              (codeAt jitAddr jitIncBytes ∗ F) := by sep_perm)
  · intro q
    have hdup : codeAt jitAddr jitIncBytes =
        (codeAt jitAddr jitIncBytes ∗ codeAt jitAddr jitIncBytes) :=
      pers_dup (codeAt jitAddr jitIncBytes)
    rw [← hv2]
    refine reaches_conseq ?_ (fun _ => Entails.of_eq (by sep_perm))
      (jit_inc_spec (cfg := cfg) (jitAddr := jitAddr) (retAddr := ret2) (rb := rbCall2)
        (q := q) (F := codeAt jitAddr jitIncBytes ∗ F) rfl rfl)
    exact Entails.of_eq (by
      calc codeAt jitAddr jitIncBytes ∗ regsOwn rbCall2 ∗ ptsToU64 (rbCall2.readReg64 .rsp) q ret2 ∗ F
        _ = (codeAt jitAddr jitIncBytes ∗ codeAt jitAddr jitIncBytes) ∗
              regsOwn rbCall2 ∗ ptsToU64 (rbCall2.readReg64 .rsp) q ret2 ∗ F := by rw [← hdup]
        _ = codeAt jitAddr jitIncBytes ∗ regsOwn rbCall2 ∗ ptsToU64 (rbCall2.readReg64 .rsp) q ret2 ∗
              (codeAt jitAddr jitIncBytes ∗ F) := by sep_perm)

end X86.Testing
