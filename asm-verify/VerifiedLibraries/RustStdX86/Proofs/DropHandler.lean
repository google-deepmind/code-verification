/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs
public import VerifiedLibraries.RustStdX86.Proofs.MakeHandler

import ProofLib.X86.Lowering.Placement
import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
import VerifiedLibraries.RustStdX86.Proofs.OnceCallTail

/-!
# Verified `stack_overflow::imp::drop_handler` (`VerifiedLibraries.RustStdX86.Proofs.DropHandler`)

Placement-generic `FnSpecAt` proof of
`std::sys::pal::unix::stack_overflow::imp::drop_handler` for both:
- `handlerVal = 0#64` (no altstack installed; directly runs `thread_info::delete_current_info`),
- `handlerVal ≠ 0#64` (`getauxval(AT_MINSIGSTKSZ)` -> `sigaltstack(SS_DISABLE)` ->
  `munmap(handlerVal - pageSize, ssSize + pageSize)` -> `thread_info::delete_current_info`).

Also exports reusable RIP-relative atomic/memory step lemmas shared with `LangStartDeps`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

public section

/-- Code atom for `std::sys::pal::unix::stack_overflow::imp::drop_handler`. -/
public abbrev dropHandlerAtom : CodeAtom :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom

public abbrev threadInfoLockAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info4LOCKAtomId

public abbrev threadInfoSpinAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info9SPIN_LOCKAtomId

public abbrev threadInfoRootAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow11thread_info11THREAD_INFO_0AtomId

/-- Thread-info globals owned by `drop_handler` when `THREAD_INFO` is empty and uncontended. -/
@[expose] def dropHandlerGlobals (pl : LinkPlacement)
    (qPanic qPoison qRoot : Dfrac) (poisonByte : BitVec 8) : X86.SepProp :=
  X86.ptsToU32 (pl.atomAddr threadInfoLockAtomId) .full 0#32 ∗
  X86.ptsTo (pl.atomAddr threadInfoLockAtomId + 4#64) qPoison [poisonByte] ∗
  X86.ptsToU64 (pl.atomAddr threadInfoSpinAtomId) .full 0#64 ∗
  X86.ptsToU64 (pl.atomAddr threadInfoRootAtomId) qRoot 0#64 ∗
  X86.ptsToU64 (pl.symAddr globalPanicCountSym) qPanic 0#64

/-- Callee `FnSpec` for `sigaltstack(uss, 0)` with `SS_DISABLE = 2#32`. -/
@[expose] def dhSigaltstackDisableFnSpec (uss ssSize : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = uss ∧ a1 = 0#64 ∧ uss ≠ 0#64⌝ ∗
          X86.ptsToU64 uss .full 0#64 ∗
          X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
          X86.ptsToUninit (uss + 12#64) 4 ∗
          X86.ptsToU64 (uss + 16#64) .full ssSize ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 uss .full 0#64 ∗
        X86.ptsToU32 (uss + 8#64) .full 2#32 ∗
        X86.ptsToUninit (uss + 12#64) 4 ∗
        X86.ptsToU64 (uss + 16#64) .full ssSize ∗ Q }

/-- Callee `FnSpec` for `munmap(addr, len)`. -/
@[expose] def dhMunmapFnSpec (addr len : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ => ⌜a0 = addr ∧ a1 = len⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => Q }

/-- `FnSpec` for `stack_overflow::imp::drop_handler(handlerVal)` returning `1#64`. -/
@[expose] def dropHandlerFnSpec (handlerVal : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = handlerVal⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 1#64]⌝ ∗ Q }

end

/-! ## Reusable RIP-Relative & Atomic Step Helpers -/

private theorem elim_agree0_dh {rb : X86Regs} {P : X86.SepProp} :
    ((∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ X86.regsOwn rb') ∗ P) ⊢
      (X86.regsOwn rb ∗ P) := by
  refine X86.sepConj_mono_left _ ?_
  refine X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hag => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl

private theorem mem_read64_of_leBytes64_dh {m : AsmCore.Memory} {addr v : BitVec 64}
    (h : ∀ i (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]) :
    m.read64 addr = v := by
  have hb : ∀ i : Nat, i < 8 → m.read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes64]; omega)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes64] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read64, BitVec.add_zero,
    show m.read8 addr = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

private theorem mem_read32_of_leBytes32_dh {m : AsmCore.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ i (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]) :
    m.read32 addr = v := by
  have hb : ∀ i : Nat, i < 4 → m.read8 (addr + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    have := h i (by simp [AsmCore.leBytes32]; omega)
    rcases i with _ | _ | _ | _ | i <;>
      first | (simpa [AsmCore.leBytes32] using this) | omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AsmCore.Mem.read32, BitVec.add_zero,
    show m.read8 addr = v.extractLsb' 0 8 from by simpa [BitVec.add_zero] using hb 0 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

private theorem bv32_trunc_zext64_dh (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

private theorem bv64_and_mask64_dh (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

public abbrev ripAddrDh (disp : BitVec 64) : MemAddr := { ripRel := true, disp := disp }

/-- `mov r64, [rip + disp]` reading 64-bit value `v` at `pc + bs.length + disp`. -/
public theorem step_mov_reg64_rip_mem64_w5 {cfg : RunCfg} {pc disp v : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {dq : Dfrac}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (ripAddrDh disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr dq v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 addr dq v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_dh)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := dq) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none) hNoExt hpos hle15 hdec
      fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64_dh hRdBs
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem (ripAddrDh disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, OpSize.bytes, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd8' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hRd8
    have hVal' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = v := hVal
    rw [hRd8', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only; rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movzbl r32, [rip + disp]` reading 1 byte `b` at `pc + bs.length + disp`. -/
public theorem step_movzx_reg32_rip_mem8_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {dq : Dfrac} {b : BitVec 8}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem (ripAddrDh disp)), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr dq [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗ X86.ptsTo addr dq [b]) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_dh)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (b.zeroExtend 64)) (q := dq) (memBs := [b])
      (ug := 0#16) (uf := RFlagsMask.none) hNoExt hpos hle15 hdec
      fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd1 : s.mem.canRead addr 1 = true := hRd
  have hVal : s.mem.read8 addr = b := by
    simpa [BitVec.add_zero] using hRdBs 0 (by simp)
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.mem (ripAddrDh disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (b.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, OpSize.bytes, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd1' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 1 = true := hRd1
    have hVal' : s.mem.read8 (s.rip + BitVec.ofNat 64 bs.length + disp) = b := hVal
    rw [hRd1', hVal']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hZ : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 b))).getLsbD i =
        (BitVec.setWidth 64 b).getLsbD i
      by_cases h8 : i < 8
      · simp [h8, hi]
      · simp [hi]
    dsimp only [CpuState.writeReg32]
    rw [hZ]; rfl
  dsimp only; rw [hres]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `lock cmpxchg [rip + disp], src32` (equal case: `eax = oldVal`). -/
public theorem step_lock_cmpxchg_rip32_eq_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs} {oldVal : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .D32 (ripAddrDh disp) (.reg src), bs.length))
    (hEq : (rb.readReg64 .rax).truncate 32 = oldVal) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let newVal := (rb.readReg64 src).truncate 32
    let rf := (computeSub .D32 (oldVal.zeroExtend 64) (oldVal.zeroExtend 64) false rb.rflags.df).2
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU32 addr .full newVal) := by
  intro addr newVal rf
  have hzf : rf.zf = true := by
    simp only [rf, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.sub_self]; decide
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_dh)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf)
      (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := hWr
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = oldVal := mem_read32_of_leBytes32_dh hRdBs
  have hres : X86.execInstPure (.lockCmpxchg .D32 (ripAddrDh disp) (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 newVal))).setRFlags rf).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, writeOpSize,
      CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAcc : s.readReg32 .rax = oldVal := hEq
    have hRd4' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hRd4
    have hWr4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hWr4
    have hVal' : s.mem.read32 (s.rip + BitVec.ofNat 64 bs.length + disp) = oldVal := hVal
    rw [hRd4', hVal', hAcc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if rf.zf = true then _ else _) = _
    rw [hzf]; simp only [↓reduceIte, hWr4', bv32_trunc_zext64_dh, X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `lock cmpxchg [rip + disp], src64` (equal case: `rax = oldVal`). -/
public theorem step_lock_cmpxchg_rip64_eq_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs} {oldVal : BitVec 64}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .Q64 (ripAddrDh disp) (.reg src), bs.length))
    (hEq : rb.readReg64 .rax = oldVal) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let newVal := rb.readReg64 src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rf : RFlags, ⌜rf.zf = true ∧ rf.df = rb.rflags.df⌝ ∗
          X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr .full newVal) := by
  intro addr newVal
  let rf := (computeSub .Q64 oldVal oldVal false rb.rflags.df).2
  have hzf : rf.zf = true := by
    simp only [rf, computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [BitVec.sub_self]; decide
  have hdf : rf.df = rb.rflags.df := by simp [rf, computeSub]
  refine X86.Reaches.mono_post (fun _ =>
    X86.sepConj_mono_right _ (X86.Entails.trans elim_agree0_dh
      (X86.Entails.trans
        (X86.pure_sepConj_intro_left ⟨hzf, hdf⟩ X86.Entails.rfl)
        (X86.sepExists_intro (fun rf' : RFlags =>
          ⌜rf'.zf = true ∧ rf'.df = rb.rflags.df⌝ ∗
            X86.regsOwn (rb.setRFlags rf') ∗ X86.ptsToU64 addr .full newVal) rf))))
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf)
      (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = oldVal := mem_read64_of_leBytes64_dh hRdBs
  have hres : X86.execInstPure (.lockCmpxchg .Q64 (ripAddrDh disp) (.reg src)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 newVal))).setRFlags rf).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, writeOpSize,
      CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAcc : s.readReg64 .rax = oldVal := hEq
    have hRd8' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hRd8
    have hWr8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hWr8
    have hVal' : s.mem.read64 (s.rip + BitVec.ofNat 64 bs.length + disp) = oldVal := hVal
    rw [hRd8', hVal', hAcc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if rf.zf = true then _ else _) = _
    rw [hzf]; simp only [↓reduceIte, hWr8', X86.mem_write64_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `xchg [rip + disp], r32`. -/
public theorem step_xchg_rip32_reg32_w5 {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {r : Reg64} {rb : X86Regs} {oldVal : BitVec 32}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.xchgMem .D32 (ripAddrDh disp) (.reg r), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    let newVal := (rb.readReg64 r).truncate 32
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 r (oldVal.zeroExtend 64)) ∗ X86.ptsToU32 addr .full newVal) := by
  intro addr newVal
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_dh)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 r (oldVal.zeroExtend 64))
      (bsOld := AsmCore.leBytes32 oldVal) (bsNew := AsmCore.leBytes32 newVal)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes32]) fun s hrun hrip hrb hWr hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hWr4 : s.mem.canWrite addr 4 = true := hWr
  have hRd4 : s.mem.canRead addr 4 = true := hRd
  have hVal : s.mem.read32 addr = oldVal := mem_read32_of_leBytes32_dh hRdBs
  have hres : X86.execInstPure (.xchgMem .D32 (ripAddrDh disp) (.reg r)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 newVal))).writeReg64 r
        (oldVal.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, readOpSize, writeOpSize,
      CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hRd4' : s.mem.canRead (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hRd4
    have hWr4' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 4 = true := hWr4
    have hVal' : s.mem.read32 (s.rip + BitVec.ofNat 64 bs.length + disp) = oldVal := hVal
    rw [hRd4', hVal', hWr4']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv32_trunc_zext64_dh,
      X86.mem_write32_eq_writeBytes]
    rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 newVal).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes32]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen4,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- `movq [rip + disp], imm` overwriting existing `ptsToU64`. -/
public theorem step_mov_rip_mem64_imm_w5 {cfg : RunCfg} {pc disp imm oldVal : BitVec 64}
    {bs : List (BitVec 8)} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (ripAddrDh disp)) (.imm imm), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr .full oldVal)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full imm) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_dh)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb)
      (bsOld := AsmCore.leBytes64 oldVal) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec (by simp [AsmCore.leBytes64]) fun s hrun hrip hrb hWr _ _ => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (ripAddrDh disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, ripAddrDh, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64_dh]
    have hWr8' : s.mem.canWrite (s.rip + BitVec.ofNat 64 bs.length + disp) 8 = true := hWr8
    rw [hWr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

public abbrev baseDispAddrDh (base : Reg64) (disp : BitVec 64) : MemAddr :=
  { base := some base, disp := disp }

/-- `movq [base + disp], imm` into uninitialized 8 bytes. -/
public theorem step_mov_mem64_imm_uninit_w5 {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddrDh base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full imm) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_dh)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddrDh base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddrDh, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_and_mask64_dh]
    have hWr8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr8
    rw [hWr8']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 := by simp [AsmCore.leBytes64]
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_write8_eq_writeBytes_dh (m : AsmCore.Memory) (a : BitVec 64) (b : BitVec 8) :
    m.write8 a b = m.writeBytes a [b] := by
  simp [AsmCore.Mem.writeBytes]

private theorem bv8_trunc8_zext64_dh (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 8 (BitVec.setWidth 64 b)).getLsbD i = b.getLsbD i
  simp [hi]

private theorem readReg64_writeReg8_cl_of_ne (rb : X86Regs) (v : BitVec 8) {r : Reg64} (hr : r ≠ .rcx) :
    (rb.writeReg8 .cl v).readReg64 r = rb.readReg64 r := by
  cases r <;> first | exact absurd rfl hr | rfl

/-- `mov BYTE PTR [base + disp], src8` (`Operand.reg8`) into uninitialized 1-byte memory. -/
private theorem step_mov_mem8_reg8_uninit_dh {cfg : RunCfg} {pc disp : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {src : Reg8} {rb : X86Regs}
    (hNoExt : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem (baseDispAddrDh base disp)) (.reg8 src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let b := rb.readReg8 src
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsTo addr .full [b]) := by
  intro addr b
  have hLen1 : ([b] : List (BitVec 8)).length = 1 := rfl
  refine X86.Reaches.mono_pre (by rw [hLen1]; exact X86.Entails.rfl)
    (X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree0_dh)
      (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
        (addr := addr) (rb' := rb) (bsNew := [b])
        (ug := 0#16) (uf := RFlagsMask.none)
        hNoExt hpos hle15 hdec fun s hrun hrip hrb hWr => ?_))
  subst hrb; subst hrip
  have hWr1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hWr
  have hres : X86.execInstPure (.mov .B8 (.mem (baseDispAddrDh base disp)) (.reg8 src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes (s.readReg64 base + disp) [b])).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readRmOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddrDh, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [bv8_trunc8_zext64_dh, hWr1, mem_write8_eq_writeBytes_dh]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  have hlen1' : ([b] : List (BitVec 8)).length ≤ 2 ^ 64 := by rw [hLen1]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen1',
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen1' hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ## `drop_handler` Relocation & Decode Helpers -/

private theorem dh_relocs_noTls_early :
    ∀ r' ∈ dropHandlerAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide

private theorem dh_notTlsPaired (r : RelocSite) : notTlsPaired dropHandlerAtom.relocs r :=
  fun r' hr' => ⟨fun h => absurd h (dh_relocs_noTls_early r' hr').1,
    fun h => absurd h (dh_relocs_noTls_early r' hr').2⟩

private theorem sysv_reg_eq_dh {rb rb' : X86Regs} {v : BitVec 64}
    (h : SysvPreserved sysv6Cc (rb.writeReg64 .rsp v) rb') (reg : Reg64)
    (hmem : X86Loc.gpr reg ∈ sysv6Cc.preservedLocs := by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    (hne : reg ≠ .rsp := by decide) :
    rb'.readReg64 reg = rb.readReg64 reg := by
  have h1 := h.2.2 (X86Loc.gpr reg) hmem
  change Val.int .w64 (rb'.readReg64 reg) = Val.int .w64 ((rb.writeReg64 .rsp v).readReg64 reg) at h1
  have h2 : rb'.readReg64 reg = (rb.writeReg64 .rsp v).readReg64 reg := by
    injection h1 with _ h2
  rwa [readReg64_writeReg64_of_ne _ hne.symm] at h2

private theorem dh_pc32_step_prep {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice dropHandlerAtom pl slice = true)
    (r : RelocSite) (off len : Nat) (preBytes sufBytes : List (BitVec 8))
    (targetAddr : BitVec 64)
    (hr : r ∈ dropHandlerAtom.relocs := by decide)
    (hkind : r.kind = .pc32 ∨ r.kind = .plt32 := by left; decide)
    (hnotTls : notTlsPaired dropHandlerAtom.relocs r := dh_notTlsPaired r)
    (hpre : off ≤ r.offset := by decide)
    (hsuf : r.offset + 4 ≤ off + len := by decide)
    (hoff : off + len ≤ dropHandlerAtom.bytes.length := by decide)
    (hnoPre : sliceHasNoReloc dropHandlerAtom.relocs off (r.offset - off) = true := by decide)
    (hnoSuf : off + len = r.offset + 4 ∨
      sliceHasNoReloc dropHandlerAtom.relocs (r.offset + 4) (off + len - (r.offset + 4)) = true := by left; decide)
    (hPreEq : (dropHandlerAtom.bytes.drop off).take (r.offset - off) = preBytes := by decide)
    (hSufEq : (dropHandlerAtom.bytes.drop (r.offset + 4)).take (off + len - (r.offset + 4)) = sufBytes := by decide)
    (hTarget : pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((off + len : Int) - (r.offset : Int))) = targetAddr := by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase]; try rfl; try bv_omega) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 len +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = targetAddr ∧
      X86.codeAt (pl.atomAddr dropHandlerAtom.id) slice ⊢
        X86.codeAt (pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off)
          (preBytes ++ [b0, b1, b2, b3] ++ sufBytes) := by
  obtain ⟨hlen, hAddrEq, hCode⟩ := codeAt_pc32_bytes hreal hr hkind hnotTls hpre hsuf hoff hnoPre hnoSuf
  rw [hPreEq, hSufEq] at hCode
  obtain ⟨b0, b1, b2, b3, hW⟩ := list_eq_four hlen
  refine ⟨b0, b1, b2, b3, ?_, ?_⟩
  · rw [hW] at hAddrEq
    have hAdd : pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 len +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((off + len : Int) - (r.offset : Int))) := by
      rw [← hAddrEq]
      have h1 : pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
          pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 (off + len) := by bv_omega
      rw [h1]
    rw [hAdd, hTarget]
  · rw [hW] at hCode; exact hCode

private theorem dh_got_clear (r : RelocSite) (hCheck :
    dropHandlerAtom.relocs.all (fun r1 =>
      !(r1.offset < r.offset) ||
      (r1.kind != .tlsld &&
       (if r1.kind == .tlsgd then r1.offset + 12 + 3 ≤ r.offset
        else r1.offset + relocWidth r1.kind + 3 ≤ r.offset))) = true) :
    ∀ r1 ∈ dropHandlerAtom.relocs, r1.offset < r.offset →
      r1.kind ≠ .tlsld ∧
      (r1.kind = .tlsgd → r1.offset + 12 + 3 ≤ r.offset) ∧
      (r1.kind ≠ .tlsgd → r1.offset + relocWidth r1.kind + 3 ≤ r.offset) := by
  intro r1 hmem hlt
  have h := List.all_eq_true.mp hCheck r1 hmem
  simp only [hlt, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at h
  refine ⟨h.1, fun hgd => ?_, fun hngd => ?_⟩
  · have h2 := h.2; rw [ite_eq_left (beq_iff_eq.mpr hgd)] at h2; exact of_decide_eq_true h2
  · have h2 := h.2; rw [ite_eq_right (by rw [beq_eq_false_iff_ne.mpr hngd]; decide)] at h2
    exact of_decide_eq_true h2

private theorem bv32_append_eq_word32OfBytesLE_dh (b0 b1 b2 b3 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [X86.Obj.word32OfBytesLE]

private theorem decode_mov_r15_rip64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x8b#8, 0x3d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .r15) (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_dh]; rfl

private theorem decode_mov_rsi_rip64 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x35#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rsi) (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE_dh]; rfl

private theorem decode_lock_cmpxchg_rip32_ecx (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xf0#8, 0x0f#8, 0xb1#8, 0x0d#8, b0, b1, b2, b3] =
      some (.lockCmpxchg .D32 (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)) (.reg .rcx), 8) := by
  rw [← bv32_append_eq_word32OfBytesLE_dh]; rfl

private theorem decode_movzx_r13d_rip8 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x44#8, 0x0f#8, 0xb6#8, 0x2d#8, b0, b1, b2, b3] =
      some (.movzx .D32 .B8 .r13 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))), 8) := by
  rw [← bv32_append_eq_word32OfBytesLE_dh]; rfl

private theorem decode_lock_cmpxchg_rip64_r14 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x35#8, b0, b1, b2, b3] =
      some (.lockCmpxchg .Q64 (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)) (.reg .r14), 9) := by
  rw [← bv32_append_eq_word32OfBytesLE_dh]; rfl

private theorem decode_movq_rip64_0 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x05#8, b0, b1, b2, b3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] =
      some (.mov .Q64 (.mem (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64))) (.imm 0#64), 11) := by
  rw [← bv32_append_eq_word32OfBytesLE_dh]; rfl

private theorem decode_xchg_rip32_eax (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x87#8, 0x05#8, b0, b1, b2, b3] =
      some (.xchgMem .D32 (ripAddrDh ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)) (.reg .rax), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE_dh]; rfl

private theorem step_bind_dh {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C0 P0 P1 Q1 R : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc (C0 ∗ P1) (fun pc' => ⌜pc' = nextPc⌝ ∗ (C0 ∗ Q1)))
    (hpre : P0 ⊢ (C0 ∗ P1) ∗ R)
    (hk : X86.Reaches cfg nextPc (Q1 ∗ R) Q) :
    X86.Reaches cfg pc P0 Q := by
  refine X86.Reaches.trans (X86.Reaches.mono_pre hpre (X86.Reaches.frame R hstep)) ?_
  intro pc'
  refine X86.Reaches.mono_pre (by sep_perm :
    (⌜pc' = nextPc⌝ ∗ (C0 ∗ Q1)) ∗ R ⊢ ⌜pc' = nextPc⌝ ∗ (C0 ∗ (Q1 ∗ R))) ?_
  refine X86.reaches_pure_elim fun hpc => ?_
  subst hpc
  exact X86.Reaches.mono_pre (X86.sepConj_elim_right C0 (Q1 ∗ R)) hk

private theorem step_bind_exists_pure {cfg : RunCfg} {pc nextPc : BitVec 64}
    {C0 C1 P0 P1 R : X86.SepProp} [X86.SepPersistent C0]
    {ug : BitVec 16} {uf : RFlagsMask} {rbRef : X86Regs}
    {Q : BitVec 64 → X86.SepProp}
    (hcode : C0 ⊢ C1)
    (hstep : X86.Reaches cfg pc (C1 ∗ P1) (fun pc' => ⌜pc' = nextPc⌝ ∗
      ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept ug uf rbRef rb'⌝ ∗ X86.regsOwn rb'))
    (hpre : P0 ⊢ (C0 ∗ P1) ∗ R)
    (hk : ∀ rb' : X86Regs, X86Regs.agreeExcept ug uf rbRef rb' →
      X86.Reaches cfg nextPc (X86.regsOwn rb' ∗ R) Q) :
    X86.Reaches cfg pc P0 Q := by
  have h1 := step_with_code hcode hstep
  refine X86.Reaches.trans (X86.Reaches.mono_pre hpre (X86.Reaches.frame R h1)) ?_
  intro pc'
  refine X86.Reaches.mono_pre (by sep_perm :
    (⌜pc' = nextPc⌝ ∗ (C0 ∗ ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept ug uf rbRef rb'⌝ ∗ X86.regsOwn rb')) ∗ R ⊢
      ⌜pc' = nextPc⌝ ∗ (C0 ∗ ((∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept ug uf rbRef rb'⌝ ∗ X86.regsOwn rb') ∗ R))) ?_
  refine X86.reaches_pure_elim fun hpc => ?_
  subst hpc
  refine X86.Reaches.mono_pre (X86.sepConj_elim_right C0 _) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.reaches_exists_elim fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    (⌜X86Regs.agreeExcept ug uf rbRef rb'⌝ ∗ X86.regsOwn rb') ∗ R ⊢
      ⌜X86Regs.agreeExcept ug uf rbRef rb'⌝ ∗ (X86.regsOwn rb' ∗ R)) ?_
  exact X86.reaches_pure_elim (hk rb')

/-- Execute a 6-byte `call [GOT]` instruction inside any non-TLS `CodeAtom`. -/
public theorem step_got_call_atom_w5 {runCfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {r : RelocSite} {off : Nat} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hsortedEq : sortRelocsByOffset atom.relocs = atom.relocs)
    (hpairwise : atom.relocs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ atom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap2 : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset)
    (hclearAll : ∀ r1 ∈ atom.relocs, ∀ r2 ∈ atom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 2)
    (hr : r ∈ atom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hoff : r.offset = off + 2) (hadd : r.addend = -4)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hOrig : (atom.bytes.drop off).take 2 = [0xFF#8, 0x15#8])
    (hBound : off + 6 ≤ atom.bytes.length)
    (hGotSlot : ctx ⊢ GotSlotFrozen pl r.target)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec)
    (hLm : fnSpec.lm = .erased := by rfl) :
    let base := pl.atomAddr atom.id
    let pc := base + BitVec.ofNat 64 off
    let nextRip := base + BitVec.ofNat 64 (off + 6)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro base pc nextRip rbEntry
  have hbytes : codeAtomRealizesBytes pl base 0 atom.bytes slice atom.relocs = true := by
    have h1 := hreal
    unfold codeAtomRealizesSlice at h1
    simp only [Bool.and_eq_true] at h1
    rw [hsortedEq] at h1
    exact h1.2
  have hlenEq : slice.length = atom.bytes.length := by
    have h1 := hreal
    unfold codeAtomRealizesSlice at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.1
  obtain ⟨s1, s2, s3, s4, s5, s6, hs6, hchk6⟩ :=
    codeAtomRealizesBytes_got6 hbytes hpairwise hnoTls hgap2 hclearAll
      (fun _ _ _ => Nat.zero_le _) hr hgot (Or.inl rfl)
      (by simpa [show r.offset - 2 - 0 = off by omega] using hOrig)
  rw [show r.offset - 2 - 0 = off by omega] at hs6
  have hSub : X86.codeAt base slice ⊢ X86.codeAt pc [s1, s2, s3, s4, s5, s6] := by
    rw [← hs6]
    exact codeAt_atom_subslice hreal (by omega)
  have hCallCore := step_got_call (hNoExt _) (hNoExt _) hgot hoff hadd hdef hGotSlot
    hNoRsp hAlign hRspGe hDf hCap hCallee hchk6
  have hDitPers : X86.SepPersistent (x86V4Arch.ditInv fnSpec.lm) := by
    rw [hLm]; exact X86.sepPersistent_emp
  have hDup : (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ⊢
      ((X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ∗
       (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm)) :=
    X86.Entails.of_eq (X86.pers_dup _)
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) ∗
           (X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))))
      (X86.Entails.trans (X86.sepConj_mono_left _ hDup)
        (X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
                X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) ∗
               (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm)))
          (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hSub))))) ?_
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.frame (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm) hCallCore)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  sep_perm

private theorem dh_relocs_sorted_eq :
    sortRelocsByOffset dropHandlerAtom.relocs = dropHandlerAtom.relocs := by decide

private theorem dh_relocs_pairwise :
    dropHandlerAtom.relocs.Pairwise (fun x y => x.offset < y.offset) := by decide

private theorem dh_relocs_noTls :
    ∀ r' ∈ dropHandlerAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide

private theorem dh_relocs_gap2 :
    ∀ r' ∈ dropHandlerAtom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset := by decide

private theorem dh_relocs_clearAll :
    ∀ r1 ∈ dropHandlerAtom.relocs, ∀ r2 ∈ dropHandlerAtom.relocs,
      r1.offset < r2.offset → r2.kind.isGotPcRel = true →
      r1.offset + relocWidth r1.kind ≤ r2.offset - 2 := by decide

private theorem dh_matchVerbatimGap_spec :
    ∀ {n : Nat} {a s a' s' : List (BitVec 8)},
      matchVerbatimGap n a s = some (a', s') →
      n ≤ a.length ∧ n ≤ s.length ∧ a.take n = s.take n ∧ a' = a.drop n ∧ s' = s.drop n
  | 0, _, _, _, _, h => by
    unfold matchVerbatimGap at h; injection h with hp; injection hp with ha hs
    exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, ha.symm, hs.symm⟩
  | n + 1, [], _, _, _, h => by unfold matchVerbatimGap at h; cases h
  | n + 1, _ :: _, [], _, _, h => by unfold matchVerbatimGap at h; cases h
  | n + 1, x :: xs, y :: ys, a', s', h => by
    unfold matchVerbatimGap at h
    by_cases hxy : x == y
    · rw [ite_eq_left hxy] at h
      have heq : x = y := beq_iff_eq.mp hxy
      obtain ⟨h1, h2, h3, h4, h5⟩ := dh_matchVerbatimGap_spec h
      refine ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2, ?_, h4, h5⟩
      simp [heq, h3]
    · rw [ite_eq_right hxy] at h; cases h

private theorem dh_got7_window_aux {pl : LinkPlacement} {base : BitVec 64}
    {aAll sAll : List (BitVec 8)} {pos : Nat} {rs : List RelocSite} {r : RelocSite}
    (h : codeAtomRealizesBytes pl base pos (aAll.drop pos) (sAll.drop pos) rs = true)
    (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    (hnoTls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    (hgap : pos + 3 ≤ r.offset)
    (hclear : ∀ r1 ∈ rs, r1.offset < r.offset → r1.offset + relocWidth r1.kind + 3 ≤ r.offset)
    (hsort : rs.Pairwise (fun x y => x.offset < y.offset)) :
    ∃ a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 : BitVec 8,
      (aAll.drop (r.offset - 3)).take 3 = [a0, a1, a2] ∧
      (sAll.drop (r.offset - 3)).take 7 = [s0, s1, s2, s3, s4, s5, s6] ∧
      r.offset + 4 ≤ sAll.length ∧
      checkGotWindow7 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true := by
  match rs with
  | [] => cases hr
  | r0 :: rest =>
    have hnoTlsRest : ∀ r' ∈ rest, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
      fun r' hr' => hnoTls r' (List.Mem.tail r0 hr')
    have hsortRest : rest.Pairwise (fun x y => x.offset < y.offset) := (List.pairwise_cons.mp hsort).2
    have hclearRest : ∀ r1 ∈ rest, r1.offset < r.offset → r1.offset + relocWidth r1.kind + 3 ≤ r.offset :=
      fun r1 hr1 hlt => hclear r1 (List.Mem.tail r0 hr1) hlt
    have hltOfMem : r ∈ rest → r0.offset < r.offset := fun hrRest =>
      (List.pairwise_cons.mp hsort).1 r hrRest
    unfold codeAtomRealizesBytes at h; dsimp only at h
    by_cases hGot0 : r0.kind.isGotPcRel = true
    · rw [ite_eq_left hGot0] at h
      have hw : relocWidth r0.kind = 4 := by
        cases hk : r0.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hGot0; all_goals rfl
      by_cases hge3 : r0.offset ≥ 3 ∧ pos ≤ r0.offset - 3
      · rw [ite_eq_left (decide_eq_true hge3)] at h
        cases hmg : matchVerbatimGap ((r0.offset - 3) - pos) (aAll.drop pos) (sAll.drop pos) with
        | none => rw [hmg] at h; cases h
        | some p =>
          rcases p with ⟨aG, sG⟩; rw [hmg] at h
          rcases aG with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
          rcases sG with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
          simp only [Bool.and_eq_true] at h
          rcases dh_matchVerbatimGap_spec hmg with ⟨_, _, _, ha', hs'⟩
          rw [List.drop_drop, show pos + (r0.offset - 3 - pos) = r0.offset - 3 by omega] at ha' hs'
          rcases List.mem_cons.mp hr with rfl | hrRest
          · have hlenS : r.offset + 4 ≤ sAll.length := by
              have := congrArg List.length hs'; simp only [List.length_drop, List.length_cons] at this; omega
            refine ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, ?_, ?_, hlenS, h.1⟩
            · have := congrArg (List.take 3) ha'; simpa using this.symm
            · have := congrArg (List.take 7) hs'; simpa using this.symm
          · have hlt := hltOfMem hrRest
            have hgap' : r0.offset + 4 + 3 ≤ r.offset := by
              have := hclear r0 (List.Mem.head _) hlt; omega
            have haN : aNext = aAll.drop (r0.offset + 4) := by
              have := congrArg (List.drop 7) ha'; simp only [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
              rw [show r0.offset - 3 + 7 = r0.offset + 4 by omega] at this; exact this
            have hsN : sNext = sAll.drop (r0.offset + 4) := by
              have := congrArg (List.drop 7) hs'; simp only [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
              rw [show r0.offset - 3 + 7 = r0.offset + 4 by omega] at this; exact this
            rw [haN, hsN] at h
            exact dh_got7_window_aux h.2 hrRest hgot hnoTlsRest (by omega) hclearRest hsortRest
      · rw [ite_eq_right (by simp [hge3])] at h
        have hne0 : r ≠ r0 := fun heq => by subst heq; omega
        have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left hne0
        have hlt := hltOfMem hrRest
        have hgap' : r0.offset + 4 + 3 ≤ r.offset := by
          have := hclear r0 (List.Mem.head _) hlt; omega
        by_cases hge2 : r0.offset ≥ 2 ∧ pos = r0.offset - 2
        · rw [ite_eq_left (decide_eq_true hge2)] at h
          rcases ha : aAll.drop pos with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩ <;>
            (rw [ha] at h; try cases h)
          rcases hs : sAll.drop pos with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩ <;>
            (rw [hs] at h; try cases h)
          simp only [Bool.and_eq_true] at h
          have haN : aNext = aAll.drop (r0.offset + 4) := by
            have := congrArg (List.drop 6) ha; simp only [List.drop_drop] at this
            simpa [show pos + 6 = r0.offset + 4 by omega] using this.symm
          have hsN : sNext = sAll.drop (r0.offset + 4) := by
            have := congrArg (List.drop 6) hs; simp only [List.drop_drop] at this
            simpa [show pos + 6 = r0.offset + 4 by omega] using this.symm
          rw [haN, hsN] at h
          exact dh_got7_window_aux h.2 hrRest hgot hnoTlsRest (by omega) hclearRest hsortRest
        · rw [ite_eq_right (by simp [hge2])] at h
          by_cases hle : pos ≤ r0.offset
          · rw [ite_eq_left (decide_eq_true hle)] at h
            cases hmg : matchVerbatimGap (r0.offset - pos) (aAll.drop pos) (sAll.drop pos) with
            | none => rw [hmg] at h; cases h
            | some p =>
              rcases p with ⟨aG, sG⟩; rw [hmg] at h
              rcases aG with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩ <;> try cases h
              rcases sG with _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩ <;> try cases h
              simp only [Bool.and_eq_true] at h
              rcases dh_matchVerbatimGap_spec hmg with ⟨_, _, _, ha', hs'⟩
              rw [List.drop_drop, show pos + (r0.offset - pos) = r0.offset by omega] at ha' hs'
              have haN : aNext = aAll.drop (r0.offset + 4) := by
                have := congrArg (List.drop 4) ha'; simp only [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this; exact this
              have hsN : sNext = sAll.drop (r0.offset + 4) := by
                have := congrArg (List.drop 4) hs'; simp only [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this; exact this
              rw [haN, hsN] at h
              exact dh_got7_window_aux h.2 hrRest hgot hnoTlsRest (by omega) hclearRest hsortRest
          · rw [ite_eq_right (by simp [hle])] at h; cases h
    · rw [ite_eq_right hGot0] at h
      have hne0 : r ≠ r0 := fun heq => by subst heq; exact hGot0 hgot
      have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left hne0
      have hlt : r0.offset < r.offset := hltOfMem hrRest
      have hnt0 := hnoTls r0 (List.Mem.head _)
      rw [ite_eq_right (by rw [beq_eq_false_iff_ne.mpr hnt0.1]; decide),
        ite_eq_right (by rw [beq_eq_false_iff_ne.mpr hnt0.2]; decide)] at h
      by_cases hle : pos ≤ r0.offset
      · rw [ite_eq_left (decide_eq_true hle)] at h
        cases hmg : matchVerbatimGap (r0.offset - pos) (aAll.drop pos) (sAll.drop pos) with
        | none => rw [hmg] at h; cases h
        | some p =>
          rcases p with ⟨aG, sG⟩; rw [hmg] at h; dsimp only at h
          by_cases hwid : relocWidth r0.kind ≤ aG.length ∧ relocWidth r0.kind ≤ sG.length
          · rw [ite_eq_left (decide_eq_true hwid)] at h
            simp only [Bool.and_eq_true] at h
            rcases dh_matchVerbatimGap_spec hmg with ⟨_, _, _, ha', hs'⟩
            have hgap' : r0.offset + relocWidth r0.kind + 3 ≤ r.offset := hclear r0 (List.Mem.head _) hlt
            have h2 := h.2
            rw [ha', hs'] at h2
            simp only [List.drop_drop,
              show pos + (r0.offset - pos) + relocWidth r0.kind = r0.offset + relocWidth r0.kind by omega] at h2
            exact dh_got7_window_aux h2 hrRest hgot hnoTlsRest hgap' hclearRest hsortRest
          · rw [ite_eq_right (by simp [hwid])] at h; cases h
      · rw [ite_eq_right (by simp [hle])] at h; cases h

private theorem dh_pre_got_eq {pl : LinkPlacement} {slice sub : List (BitVec 8)}
    {off len : Nat} {r : RelocSite}
    (hreal : codeAtomRealizesSlice dropHandlerAtom pl slice = true)
    (hlenPos : 1 ≤ len) (hoffEnd : off + len = r.offset - 2) (hr3 : 3 ≤ r.offset)
    (hnoPrefix : sliceHasNoReloc dropHandlerAtom.relocs off (len - 1) = true)
    (hbound : off + len ≤ 1110)
    (hr : r ∈ dropHandlerAtom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hclear : ∀ r1 ∈ dropHandlerAtom.relocs, r1.offset < r.offset →
      r1.offset + relocWidth r1.kind + 3 ≤ r.offset)
    (hOrig : (dropHandlerAtom.bytes.drop (r.offset - 2)).take 2 = [0xff#8, 0x15#8])
    (heq : (dropHandlerAtom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr dropHandlerAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off) sub := by
  have hLenB : 1110 ≤ dropHandlerAtom.bytes.length := by decide
  have hbytes : codeAtomRealizesBytes pl (pl.atomAddr dropHandlerAtom.id) 0
      dropHandlerAtom.bytes slice dropHandlerAtom.relocs = true := by
    have h1 := hreal; unfold codeAtomRealizesSlice at h1
    simp only [Bool.and_eq_true] at h1; rw [dh_relocs_sorted_eq] at h1; exact h1.2
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, ha3, hs7, hlenS, hchk7⟩ :=
    dh_got7_window_aux (pos := 0) (by simpa using hbytes) hr hgot dh_relocs_noTls (by omega) hclear dh_relocs_pairwise
  have ha12 : [a1, a2] = [0xff#8, 0x15#8] := by
    have := congrArg (List.drop 1) ha3
    simp only [List.drop_take, List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
    rw [show r.offset - 3 + 1 = r.offset - 2 by omega] at this
    exact this.symm.trans hOrig
  injection ha12 with ha1 ha2'; injection ha2' with ha2 _; subst ha1; subst ha2
  have hs0Eq : s0 = a0 := by
    unfold checkGotWindow7 at hchk7
    cases hdet : detectGotRelaxBytes 0xff#8 0x15#8 s1 s2 s6 (some a0) (some s0) with
    | none =>
      rw [hdet] at hchk7; simp only [Bool.and_eq_true, beq_iff_eq] at hchk7
      exact hchk7.1.1.1.1
    | some rk =>
      rw [hdet] at hchk7
      cases rk with
      | movToImm32 _ =>
        exfalso; unfold detectGotRelaxBytes at hdet
        simp only [show (0xff#8 == 0x8b#8) = false from rfl, Bool.false_and,
          beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hdet
        split at hdet
        · cases hdet
        · split at hdet <;> cases hdet
      | _ => simp only [Bool.and_eq_true, beq_iff_eq] at hchk7; exact hchk7.1
  have hPref : X86.codeAt (pl.atomAddr dropHandlerAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off)
        ((dropHandlerAtom.bytes.drop off).take (len - 1)) :=
    codeAt_atom_noReloc_eq hreal hnoPrefix (by omega) rfl
  have hLast : X86.codeAt (pl.atomAddr dropHandlerAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 (r.offset - 3)) [a0] := by
    have hs1 : (slice.drop (r.offset - 3)).take 1 = [a0] := by
      have := congrArg (List.take 1) hs7; simpa [hs0Eq, List.take_take] using this
    rw [← hs1]; exact codeAt_atom_subslice hreal (by omega)
  have hSubEq : (dropHandlerAtom.bytes.drop off).take (len - 1) ++ [a0] = sub := by
    have ha0 : (dropHandlerAtom.bytes.drop (r.offset - 3)).take 1 = [a0] := by
      have := congrArg (List.take 1) ha3; simpa [List.take_take] using this
    rw [← ha0, ← heq, show r.offset - 3 = off + (len - 1) by omega]
    have hsp : (dropHandlerAtom.bytes.drop off).take ((len - 1) + 1) =
        (dropHandlerAtom.bytes.drop off).take (len - 1) ++
        ((dropHandlerAtom.bytes.drop off).drop (len - 1)).take 1 := by
      rw [← List.take_append_drop (len - 1) ((dropHandlerAtom.bytes.drop off).take ((len - 1) + 1)),
        List.take_take, Nat.min_eq_left (by omega), List.drop_take]
      congr 1; simp [Nat.add_sub_cancel_left]
    rw [show len - 1 + 1 = len by omega, List.drop_drop] at hsp
    exact hsp.symm
  have hJoin : X86.codeAt (pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off) sub =
      (X86.codeAt (pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off)
        ((dropHandlerAtom.bytes.drop off).take (len - 1)) ∗
       X86.codeAt (pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 (r.offset - 3)) [a0]) := by
    have hL : ((dropHandlerAtom.bytes.drop off).take (len - 1)).length = len - 1 := by
      simp only [List.length_take, List.length_drop]; omega
    rw [← hSubEq, X86.codeAt_append (by simp only [List.length_singleton, hL]; omega),
      hL, show pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 (len - 1) =
        pl.atomAddr dropHandlerAtom.id + BitVec.ofNat 64 (r.offset - 3) by
          rw [show r.offset - 3 = off + (len - 1) by omega]; bv_omega]
  rw [hJoin]
  exact X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _))
    (X86.sepConj_mono hPref hLast)

private theorem step_got_mov_r12_dh {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb : X86Regs}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice dropHandlerAtom pl slice = true)
    (hDefPanic : pl.isUndefWeakTarget (.sym globalPanicCountSym false) = false)
    (hGotPanic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false)) :
    let base := pl.atomAddr dropHandlerAtom.id
    let pc := base + 0x99#64
    X86.Reaches runCfg pc
      (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 0xa0#64⌝ ∗ X86.codeAt base slice ∗ ctx ∗
        X86.regsOwn (rb.writeReg64 .r12 (pl.symAddr globalPanicCountSym))) := by
  intro base pc
  let r : RelocSite := { offset := 0x9c, kind := .gotpcrel, target := .sym globalPanicCountSym false, addend := -4 }
  have hbytes : codeAtomRealizesBytes pl base 0 dropHandlerAtom.bytes slice dropHandlerAtom.relocs = true := by
    have h1 := hreal; unfold codeAtomRealizesSlice at h1
    simp only [Bool.and_eq_true] at h1; rw [dh_relocs_sorted_eq] at h1; exact h1.2
  have hclear9c : ∀ r1 ∈ dropHandlerAtom.relocs, r1.offset < r.offset →
      r1.offset + relocWidth r1.kind + 3 ≤ r.offset := by decide
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, ha3, hs7, hlenS, hchk7⟩ :=
    dh_got7_window_aux (pos := 0) (by simpa using hbytes) (by decide) rfl dh_relocs_noTls
      (by decide) hclear9c dh_relocs_pairwise
  have haOrig : [a0, a1, a2] = [0x4c#8, 0x8b#8, 0x25#8] := ha3.symm.trans (by decide)
  injection haOrig with ha0 ha'; injection ha' with ha1 ha''; injection ha'' with ha2 _
  subst ha0; subst ha1; subst ha2
  have hSub : X86.codeAt base slice ⊢ X86.codeAt pc [s0, s1, s2, s3, s4, s5, s6] := by
    rw [← hs7]; exact codeAt_atom_subslice hreal
      (Nat.le_trans (by decide : (r.offset - 3) + 7 ≤ 1110) (by decide : 1110 ≤ dropHandlerAtom.bytes.length))
  have hTgt : pl.codeTargetBase r.target = pl.symAddr globalPanicCountSym := by
    simp [r, LinkPlacement.codeTargetBase, hDefPanic, LinkPlacement.targetBase]
  have hDispEq : ∀ d32 : BitVec 32,
      pc + 7#64 + d32.signExtend 64 = base + BitVec.ofNat 64 r.offset + 4#64 + d32.signExtend 64 := by
    intro d32; dsimp only [pc, r]; bv_omega
  unfold checkGotWindow7 at hchk7
  have hNextEq : pc + BitVec.ofNat 64 7 = base + 0xa0#64 := by dsimp only [pc]; bv_omega
  cases hdet : detectGotRelaxBytes 0x8b#8 0x25#8 s1 s2 s6 (some 0x4c#8) (some s0) with
  | none =>
    rw [hdet] at hchk7
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk7
    obtain ⟨⟨⟨⟨hs0e, hs1e⟩, hs2e⟩, hrange⟩, hslotEq⟩ := hchk7
    subst hs0e; subst hs1e; subst hs2e
    have hdec : X86.decode [0x4c#8, 0x8b#8, 0x25#8, s3, s4, s5, s6] =
        some (.mov .Q64 (.reg .r12) (.mem (ripAddrDh ((s6 ++ s5 ++ s4 ++ s3).signExtend 64))), 7) := rfl
    have hstep := step_mov_reg64_rip_mem64_w5 (cfg := runCfg) (pc := pc)
      (disp := (s6 ++ s5 ++ s4 ++ s3).signExtend 64)
      (bs := [0x4c#8, 0x8b#8, 0x25#8, s3, s4, s5, s6]) (dst := .r12) (rb := rb)
      (dq := .discarded) (v := pl.symAddr globalPanicCountSym)
      (hNoExt _) (by simp) (by simp) hdec
    dsimp only [List.length] at hstep
    have hAddrGot : pc + BitVec.ofNat 64 7 + (s6 ++ s5 ++ s4 ++ s3).signExtend 64 = pl.gotSlot r.target := by
      have h1 : s6 ++ s5 ++ s4 ++ s3 = X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 :=
        bv32_append_eq_word32OfBytesLE_dh s3 s4 s5 s6
      have hpatch : patchCodeRelocBytes r.kind (base + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend =
          X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind (base + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend) := rfl
      rw [h1, hslotEq, hpatch, ProofLib.X86.Lowering.word32OfBytesLE_leBytes32]
      have hpc := pcRel_target_eq (k := r.kind) (Or.inr (Or.inr rfl))
        (base := base) (target := pl.gotSlot r.target) (relocOff := r.offset) (nextOff := 0xa0)
        (addend := r.addend) hrange
      rw [show pc + BitVec.ofNat 64 7 = base + BitVec.ofNat 64 0xa0 by dsimp only [pc]; bv_omega, hpc]
      simp [r]
    rw [hAddrGot, hNextEq] at hstep
    have hGotP : ctx ⊢ X86.ptsToU64 (pl.gotSlot r.target) .discarded (pl.symAddr globalPanicCountSym) := by
      refine X86.Entails.trans hGotPanic ?_
      dsimp only [GotSlotFrozen, AtomSep.ObjLink.GotSlotFrozenG, r, LinkPlacement.targetBase, X86.ptsToU64]
      exact X86.Entails.rfl
    have hPre : (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb) ⊢
        ((X86.codeAt pc [0x4c#8, 0x8b#8, 0x25#8, s3, s4, s5, s6] ∗ X86.regsOwn rb ∗
          X86.ptsToU64 (pl.gotSlot r.target) .discarded (pl.symAddr globalPanicCountSym)) ∗
         (X86.codeAt base slice ∗ ctx)) := by
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _)))) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb ∗ ctx) ∗ (X86.codeAt base slice ∗ ctx))) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono hSub (X86.sepConj_mono_right _ hGotP))
    refine X86.Reaches.mono_post (fun pc' => ?_)
      (X86.Reaches.mono_pre hPre (X86.Reaches.frame (X86.codeAt base slice ∗ ctx) hstep))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 (pl.gotSlot r.target) .discarded (pl.symAddr globalPanicCountSym) ∗ _))
      (X86.sepConj_elim_right _ _)
  | some rk =>
    rw [hdet] at hchk7
    have hDetCases : (rk = .movToLea ∧ s1 = 0x8d#8 ∧ s2 = 0x25#8) ∨
        (rk = .movToImm32 true ∧ s0 = 0x49#8 ∧ s1 = 0xc7#8 ∧ s2 = 0xc4#8) := by
      have hdet' := hdet; unfold detectGotRelaxBytes at hdet'
      simp only [show (0x8b#8 == 0x8b#8) = true from rfl, show (0x25#8 &&& 0xc7#8) = 0x05#8 from rfl,
        show (0x25#8 >>> 3 &&& 0x07#8) = 0x04#8 from rfl, show (0xc0#8 ||| 0x04#8) = 0xc4#8 from rfl,
        show (0x4c#8 &&& 0xf0#8) = 0x40#8 from rfl, show X86.ObjLink.expectedMovImmRex 0x4c#8 = 0x49#8 from rfl,
        beq_self_eq_true, Bool.and_self, ↓reduceIte] at hdet'
      by_cases h1 : (s1 == 0x8d#8 && s2 == 0x25#8) = true
      · rw [ite_eq_left h1] at hdet'
        simp only [Option.some.injEq] at hdet'
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact Or.inl ⟨hdet'.symm, h1.1, h1.2⟩
      · rw [ite_eq_right h1] at hdet'
        by_cases h2 : (s1 == 0xc7#8) = true
        · rw [ite_eq_left h2] at hdet'
          by_cases h3 : (s2 == 0xc4#8) = true
          · rw [ite_eq_left h3] at hdet'
            by_cases h4 : (s0 == 0x49#8) = true
            · rw [ite_eq_left h4] at hdet'
              simp only [Option.some.injEq] at hdet'
              exact Or.inr ⟨hdet'.symm, beq_iff_eq.mp h4, beq_iff_eq.mp h2, beq_iff_eq.mp h3⟩
            · rw [ite_eq_right h4] at hdet'; cases hdet'
          · rw [ite_eq_right h3] at hdet'; cases hdet'
        · rw [ite_eq_right h2] at hdet'; cases hdet'
    rcases hDetCases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · dsimp only [gotRelaxDispOk] at hchk7
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk7
      obtain ⟨hs0e, hrange, hleaEq⟩ := hchk7
      subst hs0e
      have hdec : X86.decode [0x4c#8, 0x8d#8, 0x25#8, s3, s4, s5, s6] =
          some (.lea .Q64 .r12 (ripAddrDh ((s6 ++ s5 ++ s4 ++ s3).signExtend 64)), 7) := rfl
      have hstep := step_lea_rip (cfg := runCfg) (pc := pc)
        (disp := (s6 ++ s5 ++ s4 ++ s3).signExtend 64)
        (bs := [0x4c#8, 0x8d#8, 0x25#8, s3, s4, s5, s6]) (dst := .r12) (rb := rb)
        (hNoExt _) (by simp) (by simp) hdec
      dsimp only [List.length] at hstep
      have hAddrSym : pc + BitVec.ofNat 64 7 + (s6 ++ s5 ++ s4 ++ s3).signExtend 64 = pl.symAddr globalPanicCountSym := by
        have h1 : s6 ++ s5 ++ s4 ++ s3 = X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 :=
          bv32_append_eq_word32OfBytesLE_dh s3 s4 s5 s6
        have hpatch : patchCodeRelocBytes .pc32 (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend =
            X86.Obj.leBytes32 (X86.Obj.relocWord32 .pc32 (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend) := rfl
        rw [h1, hleaEq, hpatch, ProofLib.X86.Lowering.word32OfBytesLE_leBytes32]
        have hpc := pcRel_target_eq (k := .pc32) (Or.inl rfl)
          (base := base) (target := pl.codeTargetBase r.target) (relocOff := r.offset) (nextOff := 0xa0)
          (addend := r.addend) hrange
        rw [show pc + BitVec.ofNat 64 7 = base + BitVec.ofNat 64 0xa0 by dsimp only [pc]; bv_omega, hpc, hTgt]
        simp [r]
      rw [hAddrSym, hNextEq] at hstep
      have hPre : (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb) ⊢
          ((X86.codeAt pc [0x4c#8, 0x8d#8, 0x25#8, s3, s4, s5, s6] ∗ X86.regsOwn rb) ∗
           (X86.codeAt base slice ∗ ctx)) := by
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _))) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb) ∗ (X86.codeAt base slice ∗ ctx))) ?_
        exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hSub)
      refine X86.Reaches.mono_post (fun pc' => by sep_perm)
        (X86.Reaches.mono_pre hPre (X86.Reaches.frame (X86.codeAt base slice ∗ ctx) hstep))
    · dsimp only [gotRelaxDispOk] at hchk7
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk7
      obtain ⟨hrange, himmEq⟩ := hchk7
      have hdec : X86.decode [0x49#8, 0xc7#8, 0xc4#8, s3, s4, s5, s6] =
          some (.mov .Q64 (.reg .r12) (.imm ((s6 ++ s5 ++ s4 ++ s3).signExtend 64)), 7) := rfl
      have hstep := step_mov_reg64_imm (cfg := runCfg) (pc := pc)
        (imm := (s6 ++ s5 ++ s4 ++ s3).signExtend 64)
        (bs := [0x49#8, 0xc7#8, 0xc4#8, s3, s4, s5, s6]) (dst := .r12) (rb := rb)
        (hNoExt _) (by simp) (by simp) hdec
      dsimp only [List.length] at hstep
      have hImmVal : (s6 ++ s5 ++ s4 ++ s3).signExtend 64 = pl.symAddr globalPanicCountSym := by
        have h1 : s6 ++ s5 ++ s4 ++ s3 = X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 :=
          bv32_append_eq_word32OfBytesLE_dh s3 s4 s5 s6
        have hpatch : patchCodeRelocBytes .abs32s (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 4) =
            X86.Obj.leBytes32 (X86.Obj.relocWord32 .abs32s (base + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 4)) := rfl
        rw [h1, himmEq, hpatch, ProofLib.X86.Lowering.word32OfBytesLE_leBytes32,
          signExtend64_relocWord32_abs32s hrange, hTgt]
        simp [r]
      rw [hImmVal, hNextEq] at hstep
      have hPre : (X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb) ⊢
          ((X86.codeAt pc [0x49#8, 0xc7#8, 0xc4#8, s3, s4, s5, s6] ∗ X86.regsOwn rb) ∗
           (X86.codeAt base slice ∗ ctx)) := by
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup _))) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb) ∗ (X86.codeAt base slice ∗ ctx))) ?_
        exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hSub)
      refine X86.Reaches.mono_post (fun pc' => by sep_perm)
        (X86.Reaches.mono_pre hPre (X86.Reaches.frame (X86.codeAt base slice ∗ ctx) hstep))

private theorem step_got_call_dh {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {r : RelocSite} {off : Nat} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice dropHandlerAtom pl slice = true)
    (hr : r ∈ dropHandlerAtom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hoff : r.offset = off + 2)
    (hadd : r.addend = -4) (hdef : pl.isUndefWeakTarget r.target = false)
    (hOrig : (dropHandlerAtom.bytes.drop off).take 2 = [0xFF#8, 0x15#8])
    (hGotSlot : ctx ⊢ GotSlotFrozen pl r.target)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec)
    (hLm : fnSpec.lm = .erased := by rfl) :
    let base := pl.atomAddr dropHandlerAtom.id
    let pc := base + BitVec.ofNat 64 off
    let nextRip := base + BitVec.ofNat 64 (off + 6)
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗
        x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  have hBound : off + 6 ≤ dropHandlerAtom.bytes.length := by
    have hR : dropHandlerAtom.relocs.all (fun x => x.offset + 4 ≤ dropHandlerAtom.bytes.length) = true := by decide
    have hM := of_decide_eq_true (List.all_eq_true.mp hR r hr)
    omega
  exact step_got_call_atom_w5 hNoExt hreal dh_relocs_sorted_eq dh_relocs_pairwise
    dh_relocs_noTls dh_relocs_gap2 dh_relocs_clearAll hr hgot hoff hadd hdef hOrig hBound
    hGotSlot hNoRsp hAlign hRspGe hDf hCap hCallee hLm

/-! ## `drop_handler` Proof -/

private theorem dropHandler_tail411_reaches {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 rb411 : X86Regs} {retAddr pageSize vB0 vA8 spinVal : BitVec 64} {bA0 poisonByte : BitVec 8}
    {qPage qPanic qPoison qRoot : Dfrac} {P4 : X86.SepProp} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice dropHandlerAtom pl slice = true)
    (hCap216 : 216 ≤ cap) (hCap64 : cap ≤ 2 ^ 64)
    (hRsp : rb411.readReg64 .rsp = rb0.readReg64 .rsp - 216#64)
    (hRbx : rb411.readReg64 .rbx = 0#64)
    (hR12 : rb411.readReg64 .r12 = pl.symAddr globalPanicCountSym)
    (hDf : rb411.rflags.df = false)
    (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr dropHandlerAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rsp := rsp0 - 216#64
    let rbp := rsp0 - 8#64
    let cap' := cap - 216
    X86.Reaches runCfg (base + 0x411#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rb411 ∗ X86.stackBytes rsp cap' ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
       X86.ptsToU64 (rbp - 0xb0#64) .full vB0 ∗
       X86.ptsToU64 (rbp - 0xa8#64) .full vA8 ∗
       X86.ptsTo (rbp - 0xa0#64) .full [bA0] ∗
       X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
       X86.ptsToUninit (rbp - 0x98#64) 24 ∗
       X86.ptsToUninit (rbp - 0x80#64) 88 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
       X86.ptsToU64 (pl.symAddr globalPanicCountSym) qPanic 0#64 ∗
       X86.ptsToU32 (pl.atomAddr threadInfoLockAtomId) .full 1#32 ∗
       X86.ptsTo (pl.atomAddr threadInfoLockAtomId + 4#64) qPoison [poisonByte] ∗
       X86.ptsToU64 (pl.atomAddr threadInfoSpinAtomId) .full spinVal ∗
       X86.ptsToU64 (pl.atomAddr threadInfoRootAtomId) qRoot 0#64 ∗ P4)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [Val.int .w64 1#64]⌝ ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
          dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P4) := by
  intro base rsp0 rsp rbp cap'
  have hLenB : 1110 ≤ dropHandlerAtom.bytes.length := by decide
  have hcode : ∀ off len sub,
      sliceHasNoReloc dropHandlerAtom.relocs off len = true →
      off + len ≤ 1110 →
      (dropHandlerAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0x411 (10B): movabs rax, 0x7fffffffffffffff
  have h411 := step_movabs_reg64_imm (cfg := runCfg) (pc := base + 0x411#64) (imm := 0x7fffffffffffffff#64)
    (bs := [0x48#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x7f#8])
    (dst := .rax) (rb := rb411) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h411
  refine step_bind_dh (step_with_code (hcode 0x411 10 _ (by decide) (by decide) (by decide)) h411) (by sep_perm) ?_
  rw [show base + 0x411#64 + BitVec.ofNat 64 10 = base + 0x41b#64 by bv_omega]
  let rb41b := rb411.writeReg64 .rax 0x7fffffffffffffff#64
  -- 0x41b (11B): movq [SPIN_LOCK], 0
  obtain ⟨u0, u1, u2, u3, hAddr41b, hCode41b⟩ := dh_pc32_step_prep hreal
    { offset := 0x41e, kind := .pc32, target := .atom threadInfoSpinAtomId 0, addend := -8 }
    0x41b 11 [0x48#8, 0xc7#8, 0x05#8] [0x00#8, 0x00#8, 0x00#8, 0x00#8] (pl.atomAddr threadInfoSpinAtomId)
    (hnoSuf := Or.inr (by decide))
  have h41b := step_mov_rip_mem64_imm_w5 (cfg := runCfg) (pc := base + 0x41b#64)
    (disp := (X86.Obj.word32OfBytesLE [u0, u1, u2, u3] 0).signExtend 64) (imm := 0#64)
    (oldVal := spinVal)
    (bs := [0x48#8, 0xc7#8, 0x05#8, u0, u1, u2, u3, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb41b)
    (hNoExt _) (by simp) (by simp) (decode_movq_rip64_0 u0 u1 u2 u3)
  have hlen11u : ([0x48#8, 0xc7#8, 0x05#8, u0, u1, u2, u3, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 11 := rfl
  rw [hlen11u, hAddr41b] at h41b
  refine step_bind_dh (step_with_code (by simpa using hCode41b) h41b) (by sep_perm) ?_
  rw [show base + 0x41b#64 + BitVec.ofNat 64 11 = base + 0x426#64 by bv_omega]
  -- 0x426 (3B): test r13b, r13b
  have h426 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x426#64) (bs := [0x45#8, 0x84#8, 0xed#8])
    (r1 := .r13b) (r2 := .r13b) (rb := rb41b) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0x426 3 _ (by decide) (by decide) (by decide)) h426 (by sep_perm) fun rb429 hAg429 => ?_
  dsimp only [List.length]; rw [show base + 0x426#64 + BitVec.ofNat 64 3 = base + 0x429#64 by bv_omega]
  have hReg429 : ∀ r, rb429.readReg64 r = rb41b.readReg64 r := fun r => (readReg64_of_agree0 hAg429 r).symm
  have hDf429 : rb429.rflags.df = false := by rw [← rflags_df_of_agree_af hAg429]; exact hDf
  -- 0x429 (2B): test bl, bl
  have h429 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x429#64) (bs := [0x84#8, 0xdb#8])
    (r1 := .bl) (r2 := .bl) (rb := rb429) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0x429 2 _ (by decide) (by decide) (by decide)) h429 (by sep_perm) fun rb42b hAg42b => ?_
  dsimp only [List.length]; rw [show base + 0x429#64 + BitVec.ofNat 64 2 = base + 0x42b#64 by bv_omega]
  have hReg42b : ∀ r, rb42b.readReg64 r = rb429.readReg64 r := fun r => (readReg64_of_agree0 hAg42b r).symm
  have hDf42b : rb42b.rflags.df = false := by rw [← rflags_df_of_agree_af hAg42b]; exact hDf429
  have hBl0 : rb429.readReg8 .bl = 0#8 := by
    have hRbx429 : rb429.readReg64 .rbx = 0#64 := by
      simp [hReg429, rb41b, readReg64_writeReg64_of_ne, hRbx]
    change (rb429.readReg64 .rbx).truncate 8 = 0#8
    rw [hRbx429]; rfl
  have hZf42b : rb42b.rflags.zf = true := by
    rw [← rflags_zf_of_agree_af hAg42b]
    simp [computeLogicFlags, opSizeMask, hBl0, X86Regs.setRFlags]
  -- 0x42b (2B): jne 0x436 (NOT taken since bl = 0)
  have h42b := step_jcc_rel (cfg := runCfg) (pc := base + 0x42b#64) (cc := .ne) (disp := 0x9#64)
    (bs := [0x75#8, 0x09#8]) (rb := rb42b) (hNoExt _) (by decide) (by decide) (by decide)
  rw [show evalCond .ne rb42b.rflags = false by simp [evalCond, hZf42b], ite_eq_right (by decide)] at h42b
  dsimp only [List.length] at h42b
  refine step_bind_dh (step_with_code (hcode 0x42b 2 _ (by decide) (by decide) (by decide)) h42b) (by sep_perm) ?_
  rw [show base + 0x42b#64 + BitVec.ofNat 64 2 = base + 0x42d#64 by bv_omega]
  -- 0x42d (4B): mov rcx, [r12]
  have h42d := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x42d#64) (disp := 0#64)
    (bs := [0x49#8, 0x8b#8, 0x0c#8, 0x24#8]) (dst := .rcx) (base := .r12) (rb := rb42b)
    (q := qPanic) (v := 0#64) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h42d
  rw [show rb42b.readReg64 .r12 + 0#64 = pl.symAddr globalPanicCountSym by
    simp [hReg42b, hReg429, rb41b, readReg64_writeReg64_of_ne, hR12]] at h42d
  refine step_bind_dh (step_with_code (hcode 0x42d 4 _ (by decide) (by decide) (by decide)) h42d) (by sep_perm) ?_
  rw [show base + 0x42d#64 + BitVec.ofNat 64 4 = base + 0x431#64 by bv_omega]
  let rb431 := rb42b.writeReg64 .rcx 0#64
  -- 0x431 (3B): test rcx, rax
  have h431 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x431#64) (bs := [0x48#8, 0x85#8, 0xc1#8])
    (r1 := .rcx) (r2 := .rax) (rb := rb431) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0x431 3 _ (by decide) (by decide) (by decide)) h431 (by sep_perm) fun rb434 hAg434 => ?_
  dsimp only [List.length]; rw [show base + 0x431#64 + BitVec.ofNat 64 3 = base + 0x434#64 by bv_omega]
  have hReg434 : ∀ r, rb434.readReg64 r = rb431.readReg64 r := fun r => (readReg64_of_agree0 hAg434 r).symm
  have hDf434 : rb434.rflags.df = false := by rw [← rflags_df_of_agree_af hAg434]; exact hDf42b
  have hZf434 : rb434.rflags.zf = true := by
    rw [← rflags_zf_of_agree_af hAg434]
    simp [computeLogicFlags, opSizeMask, rb431, readReg64_writeReg64_self, X86Regs.setRFlags]
  -- 0x434 (2B): jne 0x4b5 (NOT taken)
  have h434 := step_jcc_rel (cfg := runCfg) (pc := base + 0x434#64) (cc := .ne) (disp := 0x7f#64)
    (bs := [0x75#8, 0x7f#8]) (rb := rb434) (hNoExt _) (by decide) (by decide) (by decide)
  rw [show evalCond .ne rb434.rflags = false by simp [evalCond, hZf434], ite_eq_right (by decide)] at h434
  dsimp only [List.length] at h434
  refine step_bind_dh (step_with_code (hcode 0x434 2 _ (by decide) (by decide) (by decide)) h434) (by sep_perm) ?_
  rw [show base + 0x434#64 + BitVec.ofNat 64 2 = base + 0x436#64 by bv_omega]
  -- 0x436 (2B): xor eax, eax
  have h436 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x436#64) (bs := [0x31#8, 0xc0#8])
    (r := .rax) (rb := rb434) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0x436 2 _ (by decide) (by decide) (by decide)) h436 (by sep_perm) fun rb438 hAg438 => ?_
  dsimp only [List.length]; rw [show base + 0x436#64 + BitVec.ofNat 64 2 = base + 0x438#64 by bv_omega]
  have hReg438 : ∀ r, rb438.readReg64 r = (rb434.writeReg64 .rax 0#64).readReg64 r := fun r => (readReg64_of_agree0 hAg438 r).symm
  have hDf438 : rb438.rflags.df = false := by rw [← rflags_df_of_agree_af hAg438]; exact hDf434
  -- 0x438 (6B): xchg eax, [thread_info::LOCK]
  obtain ⟨x0, x1, x2, x3, hAddr438, hCode438⟩ := dh_pc32_step_prep hreal
    { offset := 0x43a, kind := .pc32, target := .atom threadInfoLockAtomId 0, addend := -4 }
    0x438 6 [0x87#8, 0x05#8] [] (pl.atomAddr threadInfoLockAtomId)
  have h438 := step_xchg_rip32_reg32_w5 (cfg := runCfg) (pc := base + 0x438#64)
    (disp := (X86.Obj.word32OfBytesLE [x0, x1, x2, x3] 0).signExtend 64)
    (bs := [0x87#8, 0x05#8, x0, x1, x2, x3]) (r := .rax) (rb := rb438) (oldVal := 1#32)
    (hNoExt _) (by simp) (by simp) (decode_xchg_rip32_eax x0 x1 x2 x3)
  have hlen6x : ([0x87#8, 0x05#8, x0, x1, x2, x3] : List (BitVec 8)).length = 6 := rfl
  rw [hlen6x, hAddr438, show (rb438.readReg64 .rax).truncate 32 = 0#32 by simp [hReg438, readReg64_writeReg64_self],
    show (1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl] at h438
  refine step_bind_dh (step_with_code (by simpa using hCode438) h438) (by sep_perm) ?_
  rw [show base + 0x438#64 + BitVec.ofNat 64 6 = base + 0x43e#64 by bv_omega]
  let rb43e := rb438.writeReg64 .rax 1#64
  -- 0x43e (3B): cmp eax, 2
  have h43e := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0x43e#64) (imm := 2#64)
    (bs := [0x83#8, 0xf8#8, 0x02#8]) (r := .rax) (rb := rb43e) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h43e
  refine step_bind_dh (step_with_code (hcode 0x43e 3 _ (by decide) (by decide) (by decide)) h43e) (by sep_perm) ?_
  rw [show base + 0x43e#64 + BitVec.ofNat 64 3 = base + 0x441#64 by bv_omega]
  let rf441 := (computeSub .D32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (rb43e.readReg64 .rax)))
    (2#64 &&& 0xffffffff#64) false rb43e.rflags.df).2
  let rb441 := rb43e.setRFlags rf441
  -- 0x441 (2B): je 0x495 (NOT taken since 1 ≠ 2)
  have h441 := step_jcc_rel (cfg := runCfg) (pc := base + 0x441#64) (cc := .e) (disp := 0x52#64)
    (bs := [0x74#8, 0x52#8]) (rb := rb441) (hNoExt _) (by decide) (by decide) (by decide)
  have hE441 : evalCond .e rb441.rflags = false := by
    have : rb43e.readReg64 .rax = 1#64 := readReg64_writeReg64_self _ _ _
    simp only [evalCond, rb441, rf441, X86Regs.setRFlags, this, computeSub, opSizeMask,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; decide
  rw [hE441, ite_eq_right (by decide)] at h441; dsimp only [List.length] at h441
  refine step_bind_dh (step_with_code (hcode 0x441 2 _ (by decide) (by decide) (by decide)) h441) (by sep_perm) ?_
  rw [show base + 0x441#64 + BitVec.ofNat 64 2 = base + 0x443#64 by bv_omega]
  -- Epilogue 0x443..0x455: add rsp, 0xa8; pop rbx, r12, r13, r14, r15, rbp; ret
  have h443 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x443#64) (imm := 0xa8#64)
    (bs := [0x48#8, 0x81#8, 0xc4#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb441)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h443
  refine step_bind_dh (step_with_code (hcode 0x443 7 _ (by decide) (by decide) (by decide)) h443) (by sep_perm) ?_
  rw [show base + 0x443#64 + BitVec.ofNat 64 7 = base + 0x44a#64 by bv_omega]
  let rf44a := (computeAdd .Q64 (rb441.readReg64 .rsp) 0xa8#64 false rb441.rflags.df).2
  let rb44a := (rb441.writeReg64 .rsp (rb441.readReg64 .rsp + 0xa8#64)).setRFlags rf44a
  have hRsp44a : rb44a.readReg64 .rsp = rsp0 - 48#64 := by
    have hR : rb441.readReg64 .rsp = rsp := by
      simp [rb441, rb43e, hReg438, hReg434, rb431, hReg42b, hReg429, rb41b,
        readReg64_writeReg64_of_ne, readReg64_setRFlags, hRsp, rsp, rsp0]
    simp only [rb44a, readReg64_setRFlags, readReg64_writeReg64_self, hR, rsp]; bv_omega
  have h44a := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x44a#64)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb44a) (v := rb0.readReg64 .rbx)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h44a; rw [hRsp44a] at h44a
  refine step_bind_dh (step_with_code (hcode 0x44a 1 _ (by decide) (by decide) (by decide)) h44a) (by sep_perm) ?_
  rw [show base + 0x44a#64 + BitVec.ofNat 64 1 = base + 0x44b#64 by bv_omega]
  let rb44b := (rb44a.writeReg64 .rsp (rsp0 - 48#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  have h44b := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x44b#64)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb44b) (v := rb0.readReg64 .r12)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h44b
  rw [show rb44b.readReg64 .rsp = rsp0 - 40#64 by simp [rb44b, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h44b
  refine step_bind_dh (step_with_code (hcode 0x44b 2 _ (by decide) (by decide) (by decide)) h44b) (by sep_perm) ?_
  rw [show base + 0x44b#64 + BitVec.ofNat 64 2 = base + 0x44d#64 by bv_omega]
  let rb44d := (rb44b.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  have h44d := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x44d#64)
    (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb44d) (v := rb0.readReg64 .r13)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h44d
  rw [show rb44d.readReg64 .rsp = rsp0 - 32#64 by simp [rb44d, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h44d
  refine step_bind_dh (step_with_code (hcode 0x44d 2 _ (by decide) (by decide) (by decide)) h44d) (by sep_perm) ?_
  rw [show base + 0x44d#64 + BitVec.ofNat 64 2 = base + 0x44f#64 by bv_omega]
  let rb44f := (rb44d.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r13 (rb0.readReg64 .r13)
  have h44f := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x44f#64)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb44f) (v := rb0.readReg64 .r14)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h44f
  rw [show rb44f.readReg64 .rsp = rsp0 - 24#64 by simp [rb44f, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h44f
  refine step_bind_dh (step_with_code (hcode 0x44f 2 _ (by decide) (by decide) (by decide)) h44f) (by sep_perm) ?_
  rw [show base + 0x44f#64 + BitVec.ofNat 64 2 = base + 0x451#64 by bv_omega]
  let rb451 := (rb44f.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  have h451 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x451#64)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb451) (v := rb0.readReg64 .r15)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h451
  rw [show rb451.readReg64 .rsp = rsp0 - 16#64 by simp [rb451, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h451
  refine step_bind_dh (step_with_code (hcode 0x451 2 _ (by decide) (by decide) (by decide)) h451) (by sep_perm) ?_
  rw [show base + 0x451#64 + BitVec.ofNat 64 2 = base + 0x453#64 by bv_omega]
  let rb453 := (rb451.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  have h453 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x453#64)
    (bs := [0x5d#8]) (dst := .rbp) (rb := rb453) (v := rb0.readReg64 .rbp)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h453
  rw [show rb453.readReg64 .rsp = rsp0 - 8#64 by simp [rb453, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h453
  refine step_bind_dh (step_with_code (hcode 0x453 1 _ (by decide) (by decide) (by decide)) h453) (by sep_perm) ?_
  rw [show base + 0x453#64 + BitVec.ofNat 64 1 = base + 0x454#64 by bv_omega]
  let rb454 := (rb453.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hRsp454 : rb454.readReg64 .rsp = rsp0 := by
    simp [rb454, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega
  have h454 := X86.step_ret (q := .full) (cfg := runCfg) (pc := base + 0x454#64) (rb := rb454)
    (retAddr := retAddr) (hNoExt _)
  dsimp only at h454; rw [hRsp454] at h454
  refine step_bind_dh (step_with_code (hcode 0x454 1 _ (by decide) (by decide) (by decide)) h454)
    (by dsimp only [X86.retSlot]; sep_perm) ?_
  let rbFin := rb454.writeReg64 .rsp (rsp0 + 8#64)
  have hBupdFrame :
      (X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
       X86.ptsToU64 (rbp - 0xb0#64) .full vB0 ∗
       X86.ptsToU64 (rbp - 0xa8#64) .full vA8 ∗
       X86.ptsTo (rbp - 0xa0#64) .full [bA0] ∗
       X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
       X86.ptsToUninit (rbp - 0x98#64) 24 ∗
       X86.ptsToUninit (rbp - 0x80#64) 88 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ⊢ |==> X86.stackBytes rsp0 cap := by
    have hU := fun (a v : BitVec 64) => ptsToU64_to_uninit a v
    have hUb := X86.ptsTo_to_uninit (addr := rbp - 0xa0#64) (bs := [bA0])
    rw [show ([bA0] : List (BitVec 8)).length = 1 from rfl] at hUb
    have hMerge : ∀ (A B C D : X86.SepProp), (A ⊢ |==> B) → (C ⊢ |==> D) → (A ∗ C ⊢ |==> (B ∗ D)) :=
      fun _ _ _ _ h1 h2 => X86.Entails.trans (X86.sepConj_mono_left _ h1)
        (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.Entails.trans (X86.bupd_mono
          (X86.Entails.trans (X86.sepConj_mono_right _ h2) (X86.bupd_frame_l _ _))) (X86.bupd_idemp _)))
    have hAll := hMerge _ _ _ _ (hU (rbp - 0xb0#64) vB0) (hMerge _ _ _ _ (hU (rbp - 0xa8#64) vA8)
      (hMerge _ _ _ _ hUb (hMerge _ _ _ _ (hU (rsp0 - 48#64) (rb0.readReg64 .rbx))
      (hMerge _ _ _ _ (hU (rsp0 - 40#64) (rb0.readReg64 .r12))
      (hMerge _ _ _ _ (hU (rsp0 - 32#64) (rb0.readReg64 .r13))
      (hMerge _ _ _ _ (hU (rsp0 - 24#64) (rb0.readReg64 .r14))
      (hMerge _ _ _ _ (hU (rsp0 - 16#64) (rb0.readReg64 .r15))
        (hU (rsp0 - 8#64) (rb0.readReg64 .rbp)))))))))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (rbp - 0xb0#64) .full vB0 ∗ (X86.ptsToU64 (rbp - 0xa8#64) .full vA8 ∗
            (X86.ptsTo (rbp - 0xa0#64) .full [bA0] ∗ (X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
            (X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗ (X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
            (X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗ (X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
            X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp))))))))) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hAll) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    have j1 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 32) (m := 8) (by decide)
    have j2 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 40) (m := 8) (by decide)
    have j3 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 48) (m := 1) (by decide)
    have j4 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 49) (m := 7) (by decide)
    have j5 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 56) (m := 24) (by decide)
    have j6 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 80) (m := 88) (by decide)
    have j7 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 168) (m := 8) (by decide)
    have j8 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 176) (m := 8) (by decide)
    have j9 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 184) (m := 8) (by decide)
    have j10 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 192) (m := 8) (by decide)
    have j11 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 200) (m := 8) (by decide)
    have j12 := X86.ptsToUninit_add (addr := rbp - 0xd0#64) (n := 208) (m := 8) (by decide)
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 32 = rbp - 0xb0#64 by bv_omega] at j1
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 40 = rbp - 0xa8#64 by bv_omega] at j2
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 48 = rbp - 0xa0#64 by bv_omega] at j3
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 49 = rbp - 0x9f#64 by bv_omega] at j4
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 56 = rbp - 0x98#64 by bv_omega] at j5
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 80 = rbp - 0x80#64 by bv_omega] at j6
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 168 = rsp0 - 48#64 by dsimp only [rbp]; bv_omega] at j7
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 176 = rsp0 - 40#64 by dsimp only [rbp]; bv_omega] at j8
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 184 = rsp0 - 32#64 by dsimp only [rbp]; bv_omega] at j9
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 192 = rsp0 - 24#64 by dsimp only [rbp]; bv_omega] at j10
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 200 = rsp0 - 16#64 by dsimp only [rbp]; bv_omega] at j11
    rw [show rbp - 0xd0#64 + BitVec.ofNat 64 208 = rsp0 - 8#64 by dsimp only [rbp]; bv_omega] at j12
    have hStackJoin : (X86.stackBytes rsp cap' ∗ X86.ptsToUninit (rbp - 0xd0#64) 216) ⊢ X86.stackBytes rsp0 cap := by
      have h := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 216) hCap216 hCap64
      simpa [rsp, cap', show rsp0 - BitVec.ofNat 64 216 = rbp - 0xd0#64 by dsimp only [rbp]; bv_omega] using h
    refine X86.Entails.trans ?_ hStackJoin
    rw [j12, j11, j10, j9, j8, j7, j6, j5, j4, j3, j2, j1]; sep_perm
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((X86.stackBytes rsp cap' ∗
          X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
          X86.ptsToU64 (rbp - 0xb0#64) .full vB0 ∗
          X86.ptsToU64 (rbp - 0xa8#64) .full vA8 ∗
          X86.ptsTo (rbp - 0xa0#64) .full [bA0] ∗
          X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
          X86.ptsToUninit (rbp - 0x98#64) 24 ∗
          X86.ptsToUninit (rbp - 0x80#64) 88 ∗
          X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
  refine bupd_step hBupdFrame ?_
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg retAddr _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFin)
  refine X86.pure_sepConj_intro_left ?_ ?_
  · exact sysvPreserved_of_same_calleeSaved
      (by simp [rbFin, readReg64_writeReg64_self, rsp0])
      (by rw [hDf0]; simp [rbFin, rb454, rb453, rb451, rb44f, rb44d, rb44b, rb44a, rf44a, rb441, rf441,
        rb43e, X86Regs.writeReg64, X86Regs.setRFlags, computeAdd, computeSub, hDf438])
      (by simp [rbFin, rb454, rb453, rb451, rb44f, rb44d, rb44b, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rbFin, rb454, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rbFin, rb454, rb453, rb451, rb44f, rb44d, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rbFin, rb454, rb453, rb451, rb44f, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rbFin, rb454, rb453, rb451, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
      (by simp [rbFin, rb454, rb453, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
  · have hRet1 : readCallConvRets sysv6Cc rbFin = [Val.int .w64 1#64] := by
      rw [Helpers.readCallConvRets_sysv6]
      have hRax : rbFin.readReg64 .rax = 1#64 := by
        simp [rbFin, rb454, rb453, rb451, rb44f, rb44d, rb44b, rb44a, rb441, rb43e,
          readReg64_writeReg64_of_ne, readReg64_setRFlags, readReg64_writeReg64_self]
      rw [hRax]
    dsimp only [X86.retSlot, dropHandlerGlobals]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.regsOwn rbFin ∗ X86.ptsToU64 rsp0 .full retAddr ∗ X86.stackBytes rsp0 cap ∗
            (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
             (X86.ptsToU32 (pl.atomAddr threadInfoLockAtomId) .full 0#32 ∗
              X86.ptsTo (pl.atomAddr threadInfoLockAtomId + 4#64) qPoison [poisonByte] ∗
              X86.ptsToU64 (pl.atomAddr threadInfoSpinAtomId) .full 0#64 ∗
              X86.ptsToU64 (pl.atomAddr threadInfoRootAtomId) qRoot 0#64 ∗
              X86.ptsToU64 (pl.symAddr globalPanicCountSym) qPanic 0#64) ∗ P4)) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left hRet1 X86.Entails.rfl)))

private theorem computeLogicFlags_q64_zero_zf (df : Bool) :
    (computeLogicFlags .Q64 (0#64 &&& 0#64) df).1.zf = true := by
  cases df <;> decide

private theorem computeLogicFlags_df_dh (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.df = df := by
  simp [computeLogicFlags]

private theorem dropHandler_tailDf_reaches {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 rbdf : X86Regs} {retAddr pageSize vB0 vA8 : BitVec 64}
    {qPage qPanic qPoison qRoot : Dfrac} {bA0 poisonByte : BitVec 8}
    {P4 Q : X86.SepProp} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice dropHandlerAtom pl slice = true)
    (hPostEq : P4 = Q)
    (hCap216 : 216 ≤ cap) (hCap64 : cap ≤ 2 ^ 64)
    (hDf0 : rb0.rflags.df = false)
    (hRaxdf : rbdf.readReg64 .rax = 0#64)
    (hRspdf : rbdf.readReg64 .rsp = rb0.readReg64 .rsp - 216#64)
    (hRbxdf : rbdf.readReg64 .rbx = 0#64)
    (hR12df : rbdf.readReg64 .r12 = pl.symAddr globalPanicCountSym)
    (hDfdf : rbdf.rflags.df = false) :
    let base := pl.atomAddr dropHandlerAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rsp := rsp0 - 216#64
    let rbp := rsp0 - 8#64
    let cap' := cap - 216
    X86.Reaches runCfg (base + 0xdf#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rbdf ∗ X86.stackBytes rsp cap' ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
       X86.ptsToU64 (rbp - 0xb0#64) .full vB0 ∗
       X86.ptsToU64 (rbp - 0xa8#64) .full vA8 ∗
       X86.ptsTo (rbp - 0xa0#64) .full [bA0] ∗
       X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
       X86.ptsToUninit (rbp - 0x98#64) 24 ∗
       X86.ptsToUninit (rbp - 0x80#64) 88 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
       X86.ptsToU64 (pl.symAddr globalPanicCountSym) qPanic 0#64 ∗
       X86.ptsToU32 (pl.atomAddr threadInfoLockAtomId) .full 1#32 ∗
       X86.ptsTo (pl.atomAddr threadInfoLockAtomId + 4#64) qPoison [poisonByte] ∗
       X86.ptsToU64 (pl.atomAddr threadInfoSpinAtomId) .full 0#64 ∗
       X86.ptsToU64 (pl.atomAddr threadInfoRootAtomId) qRoot 0#64 ∗ P4)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [Val.int .w64 1#64]⌝ ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
          dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ Q) := by
  intro base rsp0 rsp rbp cap'
  have hLenB : 1110 ≤ dropHandlerAtom.bytes.length := by decide
  have hcode : ∀ off len sub,
      sliceHasNoReloc dropHandlerAtom.relocs off len = true →
      off + len ≤ 1110 →
      (dropHandlerAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0xdf (9B): lock cmpxchg [thread_info::SPIN_LOCK], r14
  obtain ⟨s0, s1, s2, s3, hAddrDf, hCodeDf⟩ := dh_pc32_step_prep hreal
    { offset := 0xe4, kind := .pc32, target := .atom threadInfoSpinAtomId 0, addend := -4 }
    0xdf 9 [0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x35#8] [] (pl.atomAddr threadInfoSpinAtomId)
  have hdf := step_lock_cmpxchg_rip64_eq_w5 (cfg := runCfg) (pc := base + 0xdf#64)
    (disp := (X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).signExtend 64)
    (bs := [0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x35#8, s0, s1, s2, s3]) (src := .r14) (rb := rbdf) (oldVal := 0#64)
    (hNoExt _) (by simp) (by simp) (decode_lock_cmpxchg_rip64_r14 s0 s1 s2 s3) hRaxdf
  have hlen9s : ([0xf0#8, 0x4c#8, 0x0f#8, 0xb1#8, 0x35#8, s0, s1, s2, s3] : List (BitVec 8)).length = 9 := rfl
  rw [hlen9s, hAddrDf] at hdf
  refine step_bind_dh (step_with_code (by simpa using hCodeDf) hdf) (by sep_perm) ?_
  rw [show base + 0xdf#64 + BitVec.ofNat 64 9 = base + 0xe8#64 by bv_omega]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((∃ₛ rf : RFlags, ⌜rf.zf = true ∧ rf.df = rbdf.rflags.df⌝ ∗
      X86.regsOwn (rbdf.setRFlags rf) ∗ X86.ptsToU64 (pl.atomAddr threadInfoSpinAtomId) .full (rbdf.readReg64 .r14)) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rfe8 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rfe8.zf = true ∧ rfe8.df = rbdf.rflags.df⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hZfE8, hDfE8⟩ => ?_
  let rbe8 := rbdf.setRFlags rfe8
  -- 0xe8 (2B): je 0x119 (TAKEN since ZF = 1)
  have he8 := step_jcc_rel (cfg := runCfg) (pc := base + 0xe8#64) (cc := .e) (disp := 0x2f#64)
    (bs := [0x74#8, 0x2f#8]) (rb := rbe8) (hNoExt _) (by decide) (by decide) (by decide)
  have hE8 : evalCond .e rbe8.rflags = true := by simp [evalCond, rbe8, X86Regs.setRFlags, hZfE8]
  rw [hE8, ite_eq_left rfl] at he8; dsimp only [List.length] at he8
  refine step_bind_dh (step_with_code (hcode 0xe8 2 _ (by decide) (by decide) (by decide)) he8) (by sep_perm) ?_
  rw [show base + 0xe8#64 + BitVec.ofNat 64 2 + 0x2f#64 = base + 0x119#64 by bv_omega]
  -- 0x119 (7B): mov rsi, [THREAD_INFO.0]
  obtain ⟨t0, t1, t2, t3, hAddr119, hCode119⟩ := dh_pc32_step_prep hreal
    { offset := 0x11c, kind := .pc32, target := .atom threadInfoRootAtomId 0, addend := -4 }
    0x119 7 [0x48#8, 0x8b#8, 0x35#8] [] (pl.atomAddr threadInfoRootAtomId)
  have h119 := step_mov_reg64_rip_mem64_w5 (cfg := runCfg) (pc := base + 0x119#64)
    (disp := (X86.Obj.word32OfBytesLE [t0, t1, t2, t3] 0).signExtend 64)
    (bs := [0x48#8, 0x8b#8, 0x35#8, t0, t1, t2, t3]) (dst := .rsi) (rb := rbe8) (dq := qRoot) (v := 0#64)
    (hNoExt _) (by simp) (by simp) (decode_mov_rsi_rip64 t0 t1 t2 t3)
  have hlen7t : ([0x48#8, 0x8b#8, 0x35#8, t0, t1, t2, t3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7t, hAddr119] at h119
  refine step_bind_dh (step_with_code (by simpa using hCode119) h119) (by sep_perm) ?_
  rw [show base + 0x119#64 + BitVec.ofNat 64 7 = base + 0x120#64 by bv_omega]
  let rb120 := rbe8.writeReg64 .rsi 0#64
  -- 0x120 (3B): test rsi, rsi
  have h120 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x120#64) (bs := [0x48#8, 0x85#8, 0xf6#8])
    (r1 := .rsi) (r2 := .rsi) (rb := rb120) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0x120 3 _ (by decide) (by decide) (by decide)) h120 (by sep_perm) fun rb123 hAg123 => ?_
  dsimp only [List.length]; rw [show base + 0x120#64 + BitVec.ofNat 64 3 = base + 0x123#64 by bv_omega]
  have hReg123 : ∀ r, rb123.readReg64 r = rb120.readReg64 r := fun r => (readReg64_of_agree0 hAg123 r).symm
  have hDf123 : rb123.rflags.df = false := by
    rw [← rflags_df_of_agree_af hAg123]
    change (computeLogicFlags .Q64 _ rb120.rflags.df).1.df = false
    rw [computeLogicFlags_df_dh]
    change rfe8.df = false
    rw [hDfE8]; exact hDfdf
  have hZf123 : rb123.rflags.zf = true := by
    rw [← rflags_zf_of_agree_af hAg123]
    change (computeLogicFlags .Q64 (rb120.readReg64 .rsi &&& rb120.readReg64 .rsi) rb120.rflags.df).1.zf = true
    rw [show rb120.readReg64 .rsi = 0#64 from readReg64_writeReg64_self _ _ _]
    exact computeLogicFlags_q64_zero_zf _
  -- 0x123 (6B): je 0x411 (TAKEN!)
  have h123 := step_jcc_rel (cfg := runCfg) (pc := base + 0x123#64) (cc := .e) (disp := 0x2e8#64)
    (bs := [0x0f#8, 0x84#8, 0xe8#8, 0x02#8, 0x00#8, 0x00#8]) (rb := rb123)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [show evalCond .e rb123.rflags = true by simp [evalCond, hZf123], ite_eq_left rfl] at h123
  dsimp only [List.length] at h123
  refine step_bind_dh (step_with_code (hcode 0x123 6 _ (by decide) (by decide) (by decide)) h123) (by sep_perm) ?_
  rw [show base + 0x123#64 + BitVec.ofNat 64 6 + 0x2e8#64 = base + 0x411#64 by bv_omega]
  subst hPostEq
  have hTail411 := dropHandler_tail411_reaches (runCfg := runCfg) (tls := tls) (pl := pl) (slice := slice)
    (ctx := ctx) (rb0 := rb0) (rb411 := rb123) (retAddr := retAddr) (pageSize := pageSize)
    (vB0 := vB0) (vA8 := vA8) (spinVal := rbdf.readReg64 .r14)
    (bA0 := bA0) (poisonByte := poisonByte)
    (qPage := qPage) (qPanic := qPanic) (qPoison := qPoison) (qRoot := qRoot) (P4 := P4) (cap := cap)
    hNoExt hreal hCap216 hCap64
    (by simp [hReg123, rb120, rbe8, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRspdf])
    (by simp [hReg123, rb120, rbe8, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbxdf])
    (by simp [hReg123, rb120, rbe8, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR12df])
    hDf123 hDf0
  exact X86.Reaches.mono_pre (by sep_perm) hTail411

private theorem dropHandler_tailC9_reaches {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 rbc9 : X86Regs} {retAddr pageSize : BitVec 64}
    {qPage qPanic qPoison qRoot : Dfrac} {poisonByte : BitVec 8}
    {P4 Q : X86.SepProp} {cap : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice dropHandlerAtom pl slice = true)
    (hPostEq : P4 = Q)
    (hCap216 : 216 ≤ cap) (hCap64 : cap ≤ 2 ^ 64)
    (hDf0 : rb0.rflags.df = false)
    (hRspc9 : rbc9.readReg64 .rsp = rb0.readReg64 .rsp - 216#64)
    (hRbpc9 : rbc9.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hRbxc9 : rbc9.readReg64 .rbx = 0#64)
    (hR12c9 : rbc9.readReg64 .r12 = pl.symAddr globalPanicCountSym)
    (hDfc9 : rbc9.rflags.df = false) :
    let base := pl.atomAddr dropHandlerAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rsp := rsp0 - 216#64
    let rbp := rsp0 - 8#64
    let cap' := cap - 216
    X86.Reaches runCfg (base + 0xc9#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rbc9 ∗ X86.stackBytes rsp cap' ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
       X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
       X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
       X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
       X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
       X86.ptsToUninit (rbp - 0x98#64) 24 ∗
       X86.ptsToUninit (rbp - 0x80#64) 88 ∗
       X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
       X86.ptsToU64 (pl.symAddr globalPanicCountSym) qPanic 0#64 ∗
       X86.ptsToU32 (pl.atomAddr threadInfoLockAtomId) .full 1#32 ∗
       X86.ptsTo (pl.atomAddr threadInfoLockAtomId + 4#64) qPoison [poisonByte] ∗
       X86.ptsToU64 (pl.atomAddr threadInfoSpinAtomId) .full 0#64 ∗
       X86.ptsToU64 (pl.atomAddr threadInfoRootAtomId) qRoot 0#64 ∗ P4)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [Val.int .w64 1#64]⌝ ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
          dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ Q) := by
  intro base rsp0 rsp rbp cap'
  have hLenB : 1110 ≤ dropHandlerAtom.bytes.length := by decide
  have hcode : ∀ off len sub,
      sliceHasNoReloc dropHandlerAtom.relocs off len = true →
      off + len ≤ 1110 →
      (dropHandlerAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  -- 0xc9 (7B): mov [rbp - 0xa8], rax
  have hc9 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0xc9#64) (disp := (-0xa8 : BitVec 64))
    (bs := [0x48#8, 0x89#8, 0x85#8, 0x58#8, 0xff#8, 0xff#8, 0xff#8]) (base := .rbp) (src := .rax) (rb := rbc9)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hc9
  rw [hRbpc9, show rbp + (-0xa8 : BitVec 64) = rbp - 0xa8#64 by bv_omega] at hc9
  refine step_bind_dh (step_with_code (hcode 0xc9 7 _ (by decide) (by decide) (by decide)) hc9) (by sep_perm) ?_
  rw [show base + 0xc9#64 + BitVec.ofNat 64 7 = base + 0xd0#64 by bv_omega]
  -- 0xd0 (6B): mov [rbp - 0xa0], bl
  have hd0 := step_mov_mem8_reg8_uninit_dh (cfg := runCfg) (pc := base + 0xd0#64) (disp := (-0xa0 : BitVec 64))
    (bs := [0x88#8, 0x9d#8, 0x60#8, 0xff#8, 0xff#8, 0xff#8]) (base := .rbp) (src := .bl) (rb := rbc9)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hd0
  rw [hRbpc9, show rbp + (-0xa0 : BitVec 64) = rbp - 0xa0#64 by bv_omega] at hd0
  refine step_bind_dh (step_with_code (hcode 0xd0 6 _ (by decide) (by decide) (by decide)) hd0) (by sep_perm) ?_
  rw [show base + 0xd0#64 + BitVec.ofNat 64 6 = base + 0xd6#64 by bv_omega]
  -- 0xd6 (7B): mov [rbp - 0xb0], rcx
  have hd6 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0xd6#64) (disp := (-0xb0 : BitVec 64))
    (bs := [0x48#8, 0x89#8, 0x8d#8, 0x50#8, 0xff#8, 0xff#8, 0xff#8]) (base := .rbp) (src := .rcx) (rb := rbc9)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hd6
  rw [hRbpc9, show rbp + (-0xb0 : BitVec 64) = rbp - 0xb0#64 by bv_omega] at hd6
  refine step_bind_dh (step_with_code (hcode 0xd6 7 _ (by decide) (by decide) (by decide)) hd6) (by sep_perm) ?_
  rw [show base + 0xd6#64 + BitVec.ofNat 64 7 = base + 0xdd#64 by bv_omega]
  -- 0xdd (2B): xor eax, eax
  have hdd := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xdd#64) (bs := [0x31#8, 0xc0#8])
    (r := .rax) (rb := rbc9) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0xdd 2 _ (by decide) (by decide) (by decide)) hdd (by sep_perm) fun rbdf hAgdf => ?_
  dsimp only [List.length]; rw [show base + 0xdd#64 + BitVec.ofNat 64 2 = base + 0xdf#64 by bv_omega]
  have hRegdf : ∀ r, rbdf.readReg64 r = (rbc9.writeReg64 .rax 0#64).readReg64 r := fun r => (readReg64_of_agree0 hAgdf r).symm
  have hDfdf : rbdf.rflags.df = false := by rw [← rflags_df_of_agree_af hAgdf]; exact hDfc9
  have hTailDf := dropHandler_tailDf_reaches (runCfg := runCfg) (tls := tls) (pl := pl) (slice := slice)
    (ctx := ctx) (rb0 := rb0) (rbdf := rbdf) (retAddr := retAddr) (pageSize := pageSize)
    (vB0 := rbc9.readReg64 .rcx) (vA8 := rbc9.readReg64 .rax)
    (qPage := qPage) (qPanic := qPanic) (qPoison := qPoison) (qRoot := qRoot)
    (bA0 := rbc9.readReg8 .bl) (poisonByte := poisonByte) (P4 := P4) (Q := Q) (cap := cap)
    hNoExt hreal hPostEq hCap216 hCap64 hDf0
    (by simp [hRegdf, readReg64_writeReg64_self])
    (by simp [hRegdf, readReg64_writeReg64_of_ne, hRspc9])
    (by simp [hRegdf, readReg64_writeReg64_of_ne, hRbxc9])
    (by simp [hRegdf, readReg64_writeReg64_of_ne, hR12c9])
    hDfdf
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (_ ∗ _))
      (X86.sepConj_elim_left _ _)) hTailDf

private theorem dropHandler_tail7b_reaches {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb0 rb7b : X86Regs} {retAddr pageSize errnoAddr : BitVec 64}
    {qPage qPanic qPoison qRoot : Dfrac} {poisonByte : BitVec 8}
    {P3 P4 Q : X86.SepProp} {cap calleeStackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice dropHandlerAtom pl slice = true)
    (hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hDefPanic : pl.isUndefWeakTarget (.sym globalPanicCountSym false) = false)
    (hGotPanic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false))
    (hErrnoLoc : FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
      (lsErrnoLocFnSpec errnoAddr P3 P4 calleeStackNeed tls))
    (hPostEq : P4 = Q)
    (hCap216 : 216 ≤ cap) (hCap64 : cap ≤ 2 ^ 64)
    (hRspAlign : X86.rspAligned16 (rb0.readReg64 .rsp - 216#64))
    (hRspGe8 : 8 ≤ (rb0.readReg64 .rsp - 216#64).toNat)
    (hCap' : calleeStackNeed + 8 ≤ cap - 216)
    (hDf0 : rb0.rflags.df = false)
    (hRsp7b : rb7b.readReg64 .rsp = rb0.readReg64 .rsp - 216#64)
    (hRbp7b : rb7b.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hDf7b : rb7b.rflags.df = false) :
    let base := pl.atomAddr dropHandlerAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rsp := rsp0 - 216#64
    let rbp := rsp0 - 8#64
    let cap' := cap - 216
    let savedRegs : X86.SepProp :=
      X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)
    X86.Reaches runCfg (base + 0x7b#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
       X86.regsOwn rb7b ∗ X86.stackBytes rsp cap' ∗ savedRegs ∗ X86.retSlot rsp0 retAddr ∗
       X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
       X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
       X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
       X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
       X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
       X86.ptsToUninit (rbp - 0x98#64) 24 ∗
       X86.ptsToUninit (rbp - 0x80#64) 88 ∗
       X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
       dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P3)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [Val.int .w64 1#64]⌝ ∗
          X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
          dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ Q) := by
  intro base rsp0 rsp rbp cap' savedRegs
  have hLenB : 1110 ≤ dropHandlerAtom.bytes.length := by decide
  have hcode : ∀ off len sub,
      sliceHasNoReloc dropHandlerAtom.relocs off len = true →
      off + len ≤ 1110 →
      (dropHandlerAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  dsimp only [dropHandlerGlobals]
  -- 0x7b (6B): call [GOT(__errno_location)]
  have hCallErr := step_got_call_dh (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    (r := { offset := 0x7d, kind := .gotpcrel, target := .sym "__errno_location" false, addend := -4 })
    (off := 0x7b) (fnSpec := lsErrnoLocFnSpec errnoAddr P3 P4 calleeStackNeed tls)
    (rb := rb7b) (cap := cap')
    hNoExt hreal (by decide) rfl rfl rfl hDefErrno (by decide) hGotErrno
    rsp_not_in_sysv6Cc_argLocs (by rw [hRsp7b]; exact hRspAlign) (by rw [hRsp7b]; exact hRspGe8) hDf7b hCap'
    (by simp [LinkPlacement.codeTargetBase, hDefErrno, LinkPlacement.targetBase]; exact hErrnoLoc)
  refine step_call_bind_frame_w5
    (PFrame := savedRegs ∗ X86.retSlot rsp0 retAddr ∗
      X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
      X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
      X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
      X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
      X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
      X86.ptsToUninit (rbp - 0x98#64) 24 ∗
      X86.ptsToUninit (rbp - 0x80#64) 88 ∗
      X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
      X86.ptsToU32 (pl.atomAddr threadInfoLockAtomId) .full 0#32 ∗
      X86.ptsTo (pl.atomAddr threadInfoLockAtomId + 4#64) qPoison [poisonByte] ∗
      X86.ptsToU64 (pl.atomAddr threadInfoSpinAtomId) .full 0#64 ∗
      X86.ptsToU64 (pl.atomAddr threadInfoRootAtomId) qRoot 0#64 ∗
      X86.ptsToU64 (pl.symAddr globalPanicCountSym) qPanic 0#64)
    (by dsimp only [lsErrnoLocFnSpec]; rw [hRsp7b]; sep_perm)
    hCallErr fun rb81 => ?_
  dsimp only [lsErrnoLocFnSpec]
  rw [show base + BitVec.ofNat 64 (0x7b + 6) = base + 0x81#64 by bv_omega,
    hRsp7b, Helpers.readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb81.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb7b.writeReg64 .rsp (rsp - 8#64)) rb81⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp81, hPres81⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜[Val.int .w64 (rb81.readReg64 .rax)] = [Val.int .w64 errnoAddr]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hErrRet => ?_
  have hRax81 : rb81.readReg64 .rax = errnoAddr := by injection hErrRet with h1; injection h1
  have hRbp81 : rb81.readReg64 .rbp = rbp := by
    rw [sysv_reg_eq_dh hPres81 .rbp]; exact hRbp7b
  have hDf81 : rb81.rflags.df = false := hPres81.2.1.trans hDf7b
  -- 0x81 (3B): mov r14, rax
  have h81 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x81#64) (bs := [0x49#8, 0x89#8, 0xc6#8])
    (dst := .r14) (src := .rax) (rb := rb81) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hRax81] at h81; dsimp only [List.length] at h81
  refine step_bind_dh (step_with_code (hcode 0x81 3 _ (by decide) (by decide) (by decide)) h81) (by sep_perm) ?_
  rw [show base + 0x81#64 + BitVec.ofNat 64 3 = base + 0x84#64 by bv_omega]
  let rb84 := rb81.writeReg64 .r14 errnoAddr
  -- 0x84 (5B): mov ecx, 1
  have h84 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x84#64) (imm := 1#64)
    (bs := [0xb9#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rcx) (rb := rb84)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h84
  rw [show ((1#64 : BitVec 64).truncate 32).zeroExtend 64 = 1#64 from rfl] at h84
  refine step_bind_dh (step_with_code (hcode 0x84 5 _ (by decide) (by decide) (by decide)) h84) (by sep_perm) ?_
  rw [show base + 0x84#64 + BitVec.ofNat 64 5 = base + 0x89#64 by bv_omega]
  let rb89 := rb84.writeReg64 .rcx 1#64
  -- 0x89 (2B): xor eax, eax
  have h89 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x89#64) (bs := [0x31#8, 0xc0#8])
    (r := .rax) (rb := rb89) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0x89 2 _ (by decide) (by decide) (by decide)) h89 (by sep_perm) fun rb8b hAg8b => ?_
  dsimp only [List.length]; rw [show base + 0x89#64 + BitVec.ofNat 64 2 = base + 0x8b#64 by bv_omega]
  have hReg8b : ∀ r, rb8b.readReg64 r = (rb89.writeReg64 .rax 0#64).readReg64 r := fun r => (readReg64_of_agree0 hAg8b r).symm
  have hDf8b : rb8b.rflags.df = false := by rw [← rflags_df_of_agree_af hAg8b]; exact hDf81
  -- 0x8b (8B): lock cmpxchg [thread_info::LOCK], ecx
  obtain ⟨l0, l1, l2, l3, hAddr8b, hCode8b⟩ := dh_pc32_step_prep hreal
    { offset := 0x8f, kind := .pc32, target := .atom threadInfoLockAtomId 0, addend := -4 }
    0x8b 8 [0xf0#8, 0x0f#8, 0xb1#8, 0x0d#8] [] (pl.atomAddr threadInfoLockAtomId)
  have h8b := step_lock_cmpxchg_rip32_eq_w5 (cfg := runCfg) (pc := base + 0x8b#64)
    (disp := (X86.Obj.word32OfBytesLE [l0, l1, l2, l3] 0).signExtend 64)
    (bs := [0xf0#8, 0x0f#8, 0xb1#8, 0x0d#8, l0, l1, l2, l3]) (src := .rcx) (rb := rb8b) (oldVal := 0#32)
    (hNoExt _) (by simp) (by simp) (decode_lock_cmpxchg_rip32_ecx l0 l1 l2 l3)
    (by simp [hReg8b, readReg64_writeReg64_self])
  have hlen8l : ([0xf0#8, 0x0f#8, 0xb1#8, 0x0d#8, l0, l1, l2, l3] : List (BitVec 8)).length = 8 := rfl
  rw [hlen8l, hAddr8b, show (rb8b.readReg64 .rcx).truncate 32 = 1#32 by
    simp [hReg8b, rb89, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]] at h8b
  refine step_bind_dh (step_with_code (by simpa using hCode8b) h8b) (by sep_perm) ?_
  rw [show base + 0x8b#64 + BitVec.ofNat 64 8 = base + 0x93#64 by bv_omega]
  let rf93 := (computeSub .D32 ((0#32 : BitVec 32).zeroExtend 64) ((0#32 : BitVec 32).zeroExtend 64) false rb8b.rflags.df).2
  let rb93 := rb8b.setRFlags rf93
  -- 0x93 (6B): jne 0x473 (NOT taken since ZF = 1)
  have h93 := step_jcc_rel (cfg := runCfg) (pc := base + 0x93#64) (cc := .ne) (disp := 0x3da#64)
    (bs := [0x0f#8, 0x85#8, 0xda#8, 0x03#8, 0x00#8, 0x00#8]) (rb := rb93)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hNe93 : evalCond .ne rb93.rflags = false := by
    simp only [evalCond, rb93, rf93, X86Regs.setRFlags, computeSub, opSizeMask,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; decide
  rw [hNe93, ite_eq_right (by decide)] at h93; dsimp only [List.length] at h93
  refine step_bind_dh (step_with_code (hcode 0x93 6 _ (by decide) (by decide) (by decide)) h93) (by sep_perm) ?_
  rw [show base + 0x93#64 + BitVec.ofNat 64 6 = base + 0x99#64 by bv_omega]
  -- 0x99 (7B): mov r12, [GOT(GLOBAL_PANIC_COUNT)]
  have h99 := step_got_mov_r12_dh (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
    (rb := rb93) hNoExt hreal hDefPanic hGotPanic
  refine step_bind_dh h99 (by sep_perm) ?_
  let rba0 := rb93.writeReg64 .r12 (pl.symAddr globalPanicCountSym)
  -- 0xa0 (4B): mov rax, [r12]
  have ha0 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0xa0#64) (disp := 0#64)
    (bs := [0x49#8, 0x8b#8, 0x04#8, 0x24#8]) (dst := .rax) (base := .r12) (rb := rba0)
    (q := qPanic) (v := 0#64) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at ha0
  rw [show rba0.readReg64 .r12 + 0#64 = pl.symAddr globalPanicCountSym by
    simp [rba0, readReg64_writeReg64_self]] at ha0
  refine step_bind_dh (step_with_code (hcode 0xa0 4 _ (by decide) (by decide) (by decide)) ha0) (by sep_perm) ?_
  rw [show base + 0xa0#64 + BitVec.ofNat 64 4 = base + 0xa4#64 by bv_omega]
  let rba4 := rba0.writeReg64 .rax 0#64
  -- 0xa4 (3B): shl rax, 1
  have ha4 := step_shl_reg64_one (cfg := runCfg) (pc := base + 0xa4#64) (bs := [0x48#8, 0xd1#8, 0xe0#8])
    (dst := .rax) (rb := rba4) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0xa4 3 _ (by decide) (by decide) (by decide)) ha4 (by sep_perm) fun rba7 hAga7 => ?_
  dsimp only [List.length]; rw [show base + 0xa4#64 + BitVec.ofNat 64 3 = base + 0xa7#64 by bv_omega]
  have hRega7 : ∀ r, rba7.readReg64 r = (rba4.writeReg64 .rax ((rba4.readReg64 .rax) <<< 1)).readReg64 r :=
    fun r => (readReg64_of_agree0 hAga7 r).symm
  have hDfa7 : rba7.rflags.df = false := by
    rw [← rflags_df_of_agree_all hAga7]
    simpa [rba4, rba0, rb93, rf93, computeSub, X86Regs.writeReg64, X86Regs.setRFlags] using hDf8b
  -- 0xa7 (3B): test rax, rax
  have ha7 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0xa7#64) (bs := [0x48#8, 0x85#8, 0xc0#8])
    (r1 := .rax) (r2 := .rax) (rb := rba7) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0xa7 3 _ (by decide) (by decide) (by decide)) ha7 (by sep_perm) fun rbaa hAgaa => ?_
  dsimp only [List.length]; rw [show base + 0xa7#64 + BitVec.ofNat 64 3 = base + 0xaa#64 by bv_omega]
  have hRegaa : ∀ r, rbaa.readReg64 r = rba7.readReg64 r := fun r => (readReg64_of_agree0 hAgaa r).symm
  have hDfaa : rbaa.rflags.df = false := by rw [← rflags_df_of_agree_af hAgaa]; exact hDfa7
  have hZfaa : rbaa.rflags.zf = true := by
    rw [← rflags_zf_of_agree_af hAgaa]
    have h0 : rba7.readReg64 .rax = 0#64 := by simp [hRega7, rba4, readReg64_writeReg64_self]
    simp [computeLogicFlags, opSizeMask, h0, X86Regs.setRFlags]
  -- 0xaa (6B): jne 0x485 (NOT taken)
  have haa := step_jcc_rel (cfg := runCfg) (pc := base + 0xaa#64) (cc := .ne) (disp := 0x3d5#64)
    (bs := [0x0f#8, 0x85#8, 0xd5#8, 0x03#8, 0x00#8, 0x00#8]) (rb := rbaa)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [show evalCond .ne rbaa.rflags = false by simp [evalCond, hZfaa], ite_eq_right (by decide)] at haa
  dsimp only [List.length] at haa
  refine step_bind_dh (step_with_code (hcode 0xaa 6 _ (by decide) (by decide) (by decide)) haa) (by sep_perm) ?_
  rw [show base + 0xaa#64 + BitVec.ofNat 64 6 = base + 0xb0#64 by bv_omega]
  -- 0xb0 (2B): xor ebx, ebx
  have hb0 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xb0#64) (bs := [0x31#8, 0xdb#8])
    (r := .rbx) (rb := rbaa) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0xb0 2 _ (by decide) (by decide) (by decide)) hb0 (by sep_perm) fun rbb2 hAgb2 => ?_
  dsimp only [List.length]; rw [show base + 0xb0#64 + BitVec.ofNat 64 2 = base + 0xb2#64 by bv_omega]
  have hRegb2 : ∀ r, rbb2.readReg64 r = (rbaa.writeReg64 .rbx 0#64).readReg64 r := fun r => (readReg64_of_agree0 hAgb2 r).symm
  have hDfb2 : rbb2.rflags.df = false := by rw [← rflags_df_of_agree_af hAgb2]; exact hDfaa
  -- 0xb2 (8B): movzbl r13d, [thread_info::LOCK + 4]
  obtain ⟨p0, p1, p2, p3, hAddrB2, hCodeB2⟩ := dh_pc32_step_prep hreal
    { offset := 0xb6, kind := .pc32, target := .atom threadInfoLockAtomId 0, addend := 0 }
    0xb2 8 [0x44#8, 0x0f#8, 0xb6#8, 0x2d#8] [] (pl.atomAddr threadInfoLockAtomId + 4#64)
  have hb2 := step_movzx_reg32_rip_mem8_w5 (cfg := runCfg) (pc := base + 0xb2#64)
    (disp := (X86.Obj.word32OfBytesLE [p0, p1, p2, p3] 0).signExtend 64)
    (bs := [0x44#8, 0x0f#8, 0xb6#8, 0x2d#8, p0, p1, p2, p3]) (dst := .r13) (rb := rbb2)
    (dq := qPoison) (b := poisonByte)
    (hNoExt _) (by simp) (by simp) (decode_movzx_r13d_rip8 p0 p1 p2 p3)
  have hlen8p : ([0x44#8, 0x0f#8, 0xb6#8, 0x2d#8, p0, p1, p2, p3] : List (BitVec 8)).length = 8 := rfl
  rw [hlen8p, hAddrB2] at hb2
  refine step_bind_dh (step_with_code (by simpa using hCodeB2) hb2) (by sep_perm) ?_
  rw [show base + 0xb2#64 + BitVec.ofNat 64 8 = base + 0xba#64 by bv_omega]
  let rbba := rbb2.writeReg64 .r13 (poisonByte.zeroExtend 64)
  -- 0xba (7B): lea rax, [thread_info::LOCK]
  obtain ⟨q0, q1, q2, q3, hAddrBa, hCodeBa⟩ := dh_pc32_step_prep hreal
    { offset := 0xbd, kind := .pc32, target := .atom threadInfoLockAtomId 0, addend := -4 }
    0xba 7 [0x48#8, 0x8d#8, 0x05#8] [] (pl.atomAddr threadInfoLockAtomId)
  have hba := step_lea_rip (cfg := runCfg) (pc := base + 0xba#64)
    (disp := (X86.Obj.word32OfBytesLE [q0, q1, q2, q3] 0).signExtend 64)
    (bs := [0x48#8, 0x8d#8, 0x05#8, q0, q1, q2, q3]) (dst := .rax) (rb := rbba)
    (hNoExt _) (by simp) (by simp) (decode_lea_rax_rip32 q0 q1 q2 q3)
  have hlen7q : ([0x48#8, 0x8d#8, 0x05#8, q0, q1, q2, q3] : List (BitVec 8)).length = 7 := rfl
  rw [hlen7q, hAddrBa] at hba
  refine step_bind_dh (step_with_code (by simpa using hCodeBa) hba) (by sep_perm) ?_
  rw [show base + 0xba#64 + BitVec.ofNat 64 7 = base + 0xc1#64 by bv_omega]
  let rbc1 := rbba.writeReg64 .rax (pl.atomAddr threadInfoLockAtomId)
  -- 0xc1 (2B): xor ecx, ecx
  have hc1 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xc1#64) (bs := [0x31#8, 0xc9#8])
    (r := .rcx) (rb := rbc1) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0xc1 2 _ (by decide) (by decide) (by decide)) hc1 (by sep_perm) fun rbc3 hAgc3 => ?_
  dsimp only [List.length]; rw [show base + 0xc1#64 + BitVec.ofNat 64 2 = base + 0xc3#64 by bv_omega]
  have hRegc3 : ∀ r, rbc3.readReg64 r = (rbc1.writeReg64 .rcx 0#64).readReg64 r := fun r => (readReg64_of_agree0 hAgc3 r).symm
  have hDfc3 : rbc3.rflags.df = false := by rw [← rflags_df_of_agree_af hAgc3]; exact hDfb2
  -- 0xc3 (3B): test r13b, r13b
  have hc3 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0xc3#64) (bs := [0x45#8, 0x84#8, 0xed#8])
    (r1 := .r13b) (r2 := .r13b) (rb := rbc3) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0xc3 3 _ (by decide) (by decide) (by decide)) hc3 (by sep_perm) fun rbc6 hAgc6 => ?_
  dsimp only [List.length]; rw [show base + 0xc3#64 + BitVec.ofNat 64 3 = base + 0xc6#64 by bv_omega]
  have hRegc6 : ∀ r, rbc6.readReg64 r = rbc3.readReg64 r := fun r => (readReg64_of_agree0 hAgc6 r).symm
  have hDfc6 : rbc6.rflags.df = false := by rw [← rflags_df_of_agree_af hAgc6]; exact hDfc3
  -- 0xc6 (3B): setne cl
  have hc6 := step_setcc_reg8 (cfg := runCfg) (pc := base + 0xc6#64) (cc := .ne)
    (bs := [0x0f#8, 0x95#8, 0xc1#8]) (dst := .cl) (rb := rbc6) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at hc6
  refine step_bind_dh (step_with_code (hcode 0xc6 3 _ (by decide) (by decide) (by decide)) hc6) (by sep_perm) ?_
  rw [show base + 0xc6#64 + BitVec.ofNat 64 3 = base + 0xc9#64 by bv_omega]
  let rbc9 := rbc6.writeReg8 .cl (if evalCond .ne rbc6.rflags = true then 1#8 else 0#8)
  have hTailC9 := dropHandler_tailC9_reaches (runCfg := runCfg) (tls := tls) (pl := pl) (slice := slice)
    (ctx := ctx) (rb0 := rb0) (rbc9 := rbc9) (retAddr := retAddr) (pageSize := pageSize)
    (qPage := qPage) (qPanic := qPanic) (qPoison := qPoison) (qRoot := qRoot)
    (poisonByte := poisonByte) (P4 := P4) (Q := Q) (cap := cap)
    hNoExt hreal hPostEq hCap216 hCap64 hDf0
    (by rw [readReg64_writeReg8_cl_of_ne (hr := by decide)]
        simp [hRegc6, hRegc3, rbc1, rbba, hRegb2, hRegaa, hRega7, rba4, rba0, rb93, hReg8b, rb89, rb84,
          readReg64_writeReg64_of_ne, readReg64_setRFlags, hRsp81, rsp, rsp0])
    (by rw [readReg64_writeReg8_cl_of_ne (hr := by decide)]
        simp [hRegc6, hRegc3, rbc1, rbba, hRegb2, hRegaa, hRega7, rba4, rba0, rb93, hReg8b, rb89, rb84,
          readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbp81, rbp, rsp0])
    (by rw [readReg64_writeReg8_cl_of_ne (hr := by decide)]
        simp [hRegc6, hRegc3, rbc1, rbba, hRegb2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
    (by rw [readReg64_writeReg8_cl_of_ne (hr := by decide)]
        simp [hRegc6, hRegc3, rbc1, rbba, hRegb2, hRegaa, hRega7, rba4, rba0,
          readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
    (by change rbc6.rflags.df = false; exact hDfc6)
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by dsimp only [savedRegs]; sep_perm : _ ⊢ (_ ∗ _))
      (X86.sepConj_elim_left _ _)) hTailC9

/-- Placement-generic `FnSpecAt` proof of `stack_overflow::imp::drop_handler` covering both
    `handlerVal = 0#64` (no altstack) and `handlerVal ≠ 0#64` (`getauxval` + `sigaltstack` +
    `munmap`). -/
public theorem dropHandler_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (handlerVal pageSize minSigStkSz ssSize errnoAddr : BitVec 64)
    (qPage qPanic qPoison qRoot : Dfrac) (poisonByte : BitVec 8)
    (P P1 P2 P3 P4 Q : X86.SepProp) (calleeStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded dropHandlerAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hDefPanic : pl.isUndefWeakTarget (.sym globalPanicCountSym false) = false)
    (hGotPanic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false))
    (hZeroEq : handlerVal = 0#64 → P = P3)
    (hActive : handlerVal ≠ 0#64 →
      ssSize = (if (8193#64).ule minSigStkSz then minSigStkSz else 8192#64) ∧
      pl.isUndefWeakTarget (.sym "getauxval" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "getauxval" false)) ∧
      pl.isUndefWeakTarget (.sym "sigaltstack" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "sigaltstack" false)) ∧
      pl.isUndefWeakTarget (.sym "munmap" false) = false ∧
      (ctx ⊢ GotSlotFrozen pl (.sym "munmap" false)) ∧
      FnSpecAt runCfg (pl.symAddr "getauxval") ctx
        (mhGetauxvalFnSpec minSigStkSz P P1 calleeStackNeed tls) ∧
      (∀ (uss : BitVec 64),
        FnSpecAt runCfg (pl.symAddr "sigaltstack") ctx
          (dhSigaltstackDisableFnSpec uss ssSize P1 P2 calleeStackNeed tls)) ∧
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        (dhMunmapFnSpec (handlerVal - pageSize) (ssSize + pageSize) P2 P3 calleeStackNeed tls))
    (hErrnoLoc : FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
      (lsErrnoLocFnSpec errnoAddr P3 P4 calleeStackNeed tls))
    (hPostEq : P4 = Q) :
    FnSpecAt runCfg (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerFnSpec handlerVal
        (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P)
        (X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ Q)
        (calleeStackNeed + 224) tls) := by
  intro rb0 retAddr cap hAlign0 hDf0 hCap
  dsimp only [dropHandlerFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb0.readReg64 .rdi = handlerVal⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hRdi0 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
      (X86.sepConj_mono_right ctx hCode))) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded dropHandlerAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (CodeAtomLoaded dropHandlerAtom pl ∗ _))
      (X86.sepConj_elim_right _ _)) ?_
  let base := pl.atomAddr dropHandlerAtom.id
  let rsp0 := rb0.readReg64 .rsp
  have hLenB : 1110 ≤ dropHandlerAtom.bytes.length := by decide
  have hcode : ∀ off len sub,
      sliceHasNoReloc dropHandlerAtom.relocs off len = true →
      off + len ≤ 1110 →
      (dropHandlerAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hnr hle hsub => codeAt_atom_noReloc_eq hreal hnr (Nat.le_trans hle hLenB) hsub
  have hcodePreGot : ∀ (off len : Nat) (sub : List (BitVec 8)) (r : RelocSite),
      1 ≤ len → off + len = r.offset - 2 → 3 ≤ r.offset →
      sliceHasNoReloc dropHandlerAtom.relocs off (len - 1) = true →
      off + len ≤ 1110 → r ∈ dropHandlerAtom.relocs → r.kind.isGotPcRel = true →
      (∀ r1 ∈ dropHandlerAtom.relocs, r1.offset < r.offset →
        r1.offset + relocWidth r1.kind + 3 ≤ r.offset) →
      (dropHandlerAtom.bytes.drop (r.offset - 2)).take 2 = [0xff#8, 0x15#8] →
      (dropHandlerAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub r hlp hend hr3 hnp hle hr hg hcl horig heq =>
      dh_pre_got_eq hreal hlp hend hr3 hnp hle hr hg hcl horig heq
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hCapLe hCap64 => ?_
  -- Split 216B frame (6 pushes = 48B + sub rsp, 0xa8 = 168B) from cap'
  have hCap216 : 216 ≤ cap := by omega
  let cap' := cap - 216
  let rsp := rsp0 - 216#64
  let rbp := rsp0 - 8#64
  have hRsp0Ge : 216 ≤ rsp0.toNat := Nat.le_trans hCap216 hCapLe
  have hRspGe8 : 8 ≤ rsp.toNat := by
    have : rsp.toNat = rsp0.toNat - 216 := bv64_toNat_sub_of_le hRsp0Ge
    omega
  have hUssNe : rbp - 0x98#64 ≠ 0#64 := by
    have hEq : rbp - 0x98#64 = rsp0 - 160#64 := by dsimp only [rbp]; bv_omega
    have hNat : (rsp0 - 160#64).toNat = rsp0.toNat - 160 := bv64_toNat_sub_of_le (by omega)
    intro h0; rw [hEq] at h0; rw [h0] at hNat; simp only [BitVec.toNat_ofNat] at hNat; omega
  have hRspAlign : X86.rspAligned16 rsp := by
    have h1 : X86.rspAligned16 (rsp0 - 8#64) := rspAlignedEntry_sub8_aligned16 hAlign0 (by omega)
    have h2 : rsp = (rsp0 - 8#64) - 208#64 := by dsimp only [rsp]; bv_omega
    rw [h2]
    exact rspAligned16_sub_aligned16 (k := 208) h1 (by decide) (by
      have : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := bv64_toNat_sub_of_le (by omega)
      omega)
  have hCap' : calleeStackNeed + 8 ≤ cap' := by omega
  have hFrameSplit : X86.stackBytes rsp0 cap ⊢
      (X86.stackBytes rsp cap' ∗
       X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
       X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
       X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
       X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
       X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
       X86.ptsToUninit (rbp - 0x98#64) 8 ∗
       X86.ptsToUninit (rbp - 0x90#64) 4 ∗
       X86.ptsToUninit (rbp - 0x8c#64) 4 ∗
       X86.ptsToUninit (rbp - 0x88#64) 8 ∗
       X86.ptsToUninit (rbp - 0x80#64) 88 ∗
       X86.ptsToUninit (rsp0 - 48#64) 8 ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗
       X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8) := by
    have hS0 := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 216) hCap216
    have hEq0 : rsp0 - BitVec.ofNat 64 216 = rsp := rfl
    rw [hEq0] at hS0
    have h1 := X86.ptsToUninit_add (addr := rsp) (n := 168) (m := 48) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp) (n := 32) (m := 136) (by decide)
    have h3 := X86.ptsToUninit_add (addr := rbp - 0xb0#64) (n := 8) (m := 128) (by decide)
    have h4 := X86.ptsToUninit_add (addr := rbp - 0xa8#64) (n := 8) (m := 120) (by decide)
    have h5 := X86.ptsToUninit_add (addr := rbp - 0xa0#64) (n := 1) (m := 119) (by decide)
    have h6 := X86.ptsToUninit_add (addr := rbp - 0x9f#64) (n := 7) (m := 112) (by decide)
    have h7 := X86.ptsToUninit_add (addr := rbp - 0x98#64) (n := 8) (m := 104) (by decide)
    have h8 := X86.ptsToUninit_add (addr := rbp - 0x90#64) (n := 4) (m := 100) (by decide)
    have h9 := X86.ptsToUninit_add (addr := rbp - 0x8c#64) (n := 4) (m := 96) (by decide)
    have h10 := X86.ptsToUninit_add (addr := rbp - 0x88#64) (n := 8) (m := 88) (by decide)
    have hp1 := X86.ptsToUninit_add (addr := rsp0 - 48#64) (n := 8) (m := 40) (by decide)
    have hp2 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (by decide)
    have hp3 := X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (by decide)
    have hp4 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
    have hp5 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
    rw [show rsp + BitVec.ofNat 64 168 = rsp0 - 48#64 by dsimp only [rsp]; bv_omega] at h1
    rw [show rsp + BitVec.ofNat 64 32 = rbp - 0xb0#64 by dsimp only [rsp, rbp]; bv_omega,
      show rsp = rbp - 0xd0#64 by dsimp only [rsp, rbp]; bv_omega] at h2
    rw [show rbp - 0xb0#64 + BitVec.ofNat 64 8 = rbp - 0xa8#64 by bv_omega] at h3
    rw [show rbp - 0xa8#64 + BitVec.ofNat 64 8 = rbp - 0xa0#64 by bv_omega] at h4
    rw [show rbp - 0xa0#64 + BitVec.ofNat 64 1 = rbp - 0x9f#64 by bv_omega] at h5
    rw [show rbp - 0x9f#64 + BitVec.ofNat 64 7 = rbp - 0x98#64 by bv_omega] at h6
    rw [show rbp - 0x98#64 + BitVec.ofNat 64 8 = rbp - 0x90#64 by bv_omega] at h7
    rw [show rbp - 0x90#64 + BitVec.ofNat 64 4 = rbp - 0x8c#64 by bv_omega] at h8
    rw [show rbp - 0x8c#64 + BitVec.ofNat 64 4 = rbp - 0x88#64 by bv_omega] at h9
    rw [show rbp - 0x88#64 + BitVec.ofNat 64 8 = rbp - 0x80#64 by bv_omega] at h10
    rw [show rsp0 - 48#64 + BitVec.ofNat 64 8 = rsp0 - 40#64 by bv_omega] at hp1
    rw [show rsp0 - 40#64 + BitVec.ofNat 64 8 = rsp0 - 32#64 by bv_omega] at hp2
    rw [show rsp0 - 32#64 + BitVec.ofNat 64 8 = rsp0 - 24#64 by bv_omega] at hp3
    rw [show rsp0 - 24#64 + BitVec.ofNat 64 8 = rsp0 - 16#64 by bv_omega] at hp4
    rw [show rsp0 - 16#64 + BitVec.ofNat 64 8 = rsp0 - 8#64 by bv_omega] at hp5
    refine X86.Entails.trans hS0 ?_
    rw [h1, show rsp = rbp - 0xd0#64 by dsimp only [rsp, rbp]; bv_omega,
      h2, h3, h4, h5, h6, h7, h8, h9, h10, hp1, hp2, hp3, hp4, hp5]
    sep_perm
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hFrameSplit) ?_
  -- Prologue 0x0..0x14: push rbp; mov rbp, rsp; push r15,r14,r13,r12,rbx; sub rsp, 0xa8
  have h00 := X86.step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8])
    (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h00
  refine step_bind_dh (step_with_code (by simpa using hcode 0 1 [0x55#8] (by decide) (by decide) (by decide)) h00)
    (by sep_perm) ?_
  let rb01 := rb0.writeReg64 .rsp rbp
  have h01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb01) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h01
  rw [show rb01.readReg64 .rsp = rbp by simp [rb01, readReg64_writeReg64_self]] at h01
  refine step_bind_dh (step_with_code (hcode 1 3 _ (by decide) (by decide) (by decide)) h01) (by sep_perm) ?_
  rw [show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 by bv_omega]
  let rb04 := rb01.writeReg64 .rbp rbp
  have h04 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x41#8, 0x57#8])
    (src := .r15) (rb := rb04) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h04
  rw [show rb04.readReg64 .rsp - 8#64 = rsp0 - 16#64 by simp [rb04, rb01, rbp, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega,
    show rb04.readReg64 .r15 = rb0.readReg64 .r15 by simp [rb04, rb01, readReg64_writeReg64_of_ne]] at h04
  refine step_bind_dh (step_with_code (hcode 4 2 _ (by decide) (by decide) (by decide)) h04) (by sep_perm) ?_
  rw [show base + 4#64 + BitVec.ofNat 64 2 = base + 6#64 by bv_omega]
  let rb06 := rb04.writeReg64 .rsp (rsp0 - 16#64)
  have h06 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (bs := [0x41#8, 0x56#8])
    (src := .r14) (rb := rb06) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h06
  rw [show rb06.readReg64 .rsp - 8#64 = rsp0 - 24#64 by simp [rb06, readReg64_writeReg64_self]; bv_omega,
    show rb06.readReg64 .r14 = rb0.readReg64 .r14 by simp [rb06, rb04, rb01, readReg64_writeReg64_of_ne]] at h06
  refine step_bind_dh (step_with_code (hcode 6 2 _ (by decide) (by decide) (by decide)) h06) (by sep_perm) ?_
  rw [show base + 6#64 + BitVec.ofNat 64 2 = base + 8#64 by bv_omega]
  let rb08 := rb06.writeReg64 .rsp (rsp0 - 24#64)
  have h08 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 8#64) (bs := [0x41#8, 0x55#8])
    (src := .r13) (rb := rb08) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h08
  rw [show rb08.readReg64 .rsp - 8#64 = rsp0 - 32#64 by simp [rb08, readReg64_writeReg64_self]; bv_omega,
    show rb08.readReg64 .r13 = rb0.readReg64 .r13 by simp [rb08, rb06, rb04, rb01, readReg64_writeReg64_of_ne]] at h08
  refine step_bind_dh (step_with_code (hcode 8 2 _ (by decide) (by decide) (by decide)) h08) (by sep_perm) ?_
  rw [show base + 8#64 + BitVec.ofNat 64 2 = base + 0xa#64 by bv_omega]
  let rb0a := rb08.writeReg64 .rsp (rsp0 - 32#64)
  have h0a := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64) (bs := [0x41#8, 0x54#8])
    (src := .r12) (rb := rb0a) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0a
  rw [show rb0a.readReg64 .rsp - 8#64 = rsp0 - 40#64 by simp [rb0a, readReg64_writeReg64_self]; bv_omega,
    show rb0a.readReg64 .r12 = rb0.readReg64 .r12 by simp [rb0a, rb08, rb06, rb04, rb01, readReg64_writeReg64_of_ne]] at h0a
  refine step_bind_dh (step_with_code (hcode 0xa 2 _ (by decide) (by decide) (by decide)) h0a) (by sep_perm) ?_
  rw [show base + 0xa#64 + BitVec.ofNat 64 2 = base + 0xc#64 by bv_omega]
  let rb0c := rb0a.writeReg64 .rsp (rsp0 - 40#64)
  have h0c := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xc#64) (bs := [0x53#8])
    (src := .rbx) (rb := rb0c) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0c
  rw [show rb0c.readReg64 .rsp - 8#64 = rsp0 - 48#64 by simp [rb0c, readReg64_writeReg64_self]; bv_omega,
    show rb0c.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_writeReg64_of_ne]] at h0c
  refine step_bind_dh (step_with_code (hcode 0xc 1 _ (by decide) (by decide) (by decide)) h0c) (by sep_perm) ?_
  rw [show base + 0xc#64 + BitVec.ofNat 64 1 = base + 0xd#64 by bv_omega]
  let rb0d := rb0c.writeReg64 .rsp (rsp0 - 48#64)
  have h0d := step_sub_reg64_imm (cfg := runCfg) (pc := base + 0xd#64) (imm := 0xa8#64)
    (bs := [0x48#8, 0x81#8, 0xec#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb0d)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0d
  refine step_bind_dh (step_with_code (hcode 0xd 7 _ (by decide) (by decide) (by decide)) h0d) (by sep_perm) ?_
  rw [show base + 0xd#64 + BitVec.ofNat 64 7 = base + 0x14#64 by bv_omega]
  let rf14 := (computeSub .Q64 (rb0d.readReg64 .rsp) 0xa8#64 false rb0d.rflags.df).2
  let rb14 := (rb0d.writeReg64 .rsp (rb0d.readReg64 .rsp - 0xa8#64)).setRFlags rf14
  have hRsp14 : rb14.readReg64 .rsp = rsp := by
    simp only [rb14, rb0d, rsp, readReg64_setRFlags, readReg64_writeReg64_self]; bv_omega
  have hRbp14 : rb14.readReg64 .rbp = rbp := by
    simp [rb14, rb0d, rb0c, rb0a, rb08, rb06, rb04, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRdi14 : rb14.readReg64 .rdi = handlerVal := by
    simp [rb14, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdi0]
  have hDf14 : rb14.rflags.df = false := by
    change rf14.df = false
    simpa [rf14, computeSub, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, X86Regs.writeReg64] using hDf0
  -- Saved callee-saved stack slots
  let savedRegs : X86.SepProp :=
    X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
    X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
    X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by
      dsimp only [savedRegs, rsp0, rb14, rf14]
      sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
            X86.regsOwn rb14 ∗ X86.stackBytes rsp cap' ∗ savedRegs ∗ X86.retSlot rsp0 retAddr ∗
            X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
            X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
            X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
            X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
            X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
            X86.ptsToUninit (rbp - 0x98#64) 8 ∗
            X86.ptsToUninit (rbp - 0x90#64) 4 ∗
            X86.ptsToUninit (rbp - 0x8c#64) 4 ∗
            X86.ptsToUninit (rbp - 0x88#64) 8 ∗
            X86.ptsToUninit (rbp - 0x80#64) 88 ∗
            X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
            dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P) ∗ _))
      (X86.sepConj_elim_left _ _)) ?_
  -- Common tail from base + 0x7b..0x455 (shared by handlerVal = 0 and handlerVal ≠ 0)
  have hTail7b : ∀ (rb7b : X86Regs),
      rb7b.readReg64 .rsp = rsp → rb7b.readReg64 .rbp = rbp → rb7b.rflags.df = false →
      X86.Reaches runCfg (base + 0x7b#64)
        (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
         X86.regsOwn rb7b ∗ X86.stackBytes rsp cap' ∗ savedRegs ∗ X86.retSlot rsp0 retAddr ∗
         X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
         X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
         X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
         X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
         X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
         X86.ptsToUninit (rbp - 0x98#64) 24 ∗
         X86.ptsToUninit (rbp - 0x80#64) 88 ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
         dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ P3)
        (fun pc' =>
          ⌜pc' = retAddr⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
            ⌜readCallConvRets sysv6Cc rb' = [Val.int .w64 1#64]⌝ ∗
            X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
            dropHandlerGlobals pl qPanic qPoison qRoot poisonByte ∗ Q) :=
    fun rb7b hRsp7b hRbp7b hDf7b =>
      dropHandler_tail7b_reaches hNoExt hreal hDefErrno hGotErrno hDefPanic hGotPanic
        hErrnoLoc hPostEq hCap216 hCap64 hRspAlign hRspGe8 hCap' hDf0 hRsp7b hRbp7b hDf7b
  -- 0x14 (3B): test rdi, rdi
  have h14 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x14#64) (bs := [0x48#8, 0x85#8, 0xff#8])
    (r1 := .rdi) (r2 := .rdi) (rb := rb14) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (hcode 0x14 3 _ (by decide) (by decide) (by decide)) h14 (by sep_perm) fun rb17 hAg17 => ?_
  dsimp only [List.length]; rw [show base + 0x14#64 + BitVec.ofNat 64 3 = base + 0x17#64 by bv_omega]
  have hReg17 : ∀ r, rb17.readReg64 r = rb14.readReg64 r := fun r => (readReg64_of_agree0 hAg17 r).symm
  have hDf17 : rb17.rflags.df = false := by rw [← rflags_df_of_agree_af hAg17]; exact hDf14
  have hZf17 : rb17.rflags.zf = (handlerVal == 0#64) := by
    rw [← rflags_zf_of_agree_af hAg17]
    simp [computeLogicFlags, opSizeMask, bv64_and_mask64_dh, hRdi14, X86Regs.setRFlags]
  -- 0x17 (2B): je 0x7b
  have h17 := step_jcc_rel (cfg := runCfg) (pc := base + 0x17#64) (cc := .e) (disp := 0x62#64)
    (bs := [0x74#8, 0x62#8]) (rb := rb17) (hNoExt _) (by decide) (by decide) (by decide)
  by_cases hH0 : handlerVal = 0#64
  · -- Zero path: jump directly to 0x7b
    rw [show evalCond .e rb17.rflags = true by simp [evalCond, hZf17, hH0], ite_eq_left rfl] at h17
    dsimp only [List.length] at h17
    refine step_bind_dh (step_with_code (hcode 0x17 2 _ (by decide) (by decide) (by decide)) h17) (by sep_perm) ?_
    rw [show base + 0x17#64 + BitVec.ofNat 64 2 + 0x62#64 = base + 0x7b#64 by bv_omega]
    have hJoin24 : (X86.ptsToUninit (rbp - 0x98#64) 8 ∗ X86.ptsToUninit (rbp - 0x90#64) 4 ∗
        X86.ptsToUninit (rbp - 0x8c#64) 4 ∗ X86.ptsToUninit (rbp - 0x88#64) 8) ⊢
        X86.ptsToUninit (rbp - 0x98#64) 24 := by
      have j1 := X86.ptsToUninit_add (addr := rbp - 0x98#64) (n := 8) (m := 4) (by decide)
      have j2 := X86.ptsToUninit_add (addr := rbp - 0x98#64) (n := 12) (m := 4) (by decide)
      have j3 := X86.ptsToUninit_add (addr := rbp - 0x98#64) (n := 16) (m := 8) (by decide)
      rw [show rbp - 0x98#64 + BitVec.ofNat 64 8 = rbp - 0x90#64 by bv_omega] at j1
      rw [show rbp - 0x98#64 + BitVec.ofNat 64 12 = rbp - 0x8c#64 by bv_omega] at j2
      rw [show rbp - 0x98#64 + BitVec.ofNat 64 16 = rbp - 0x88#64 by bv_omega] at j3
      rw [j3, j2, j1]; sep_perm
    rw [hZeroEq hH0]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToUninit (rbp - 0x98#64) 8 ∗ X86.ptsToUninit (rbp - 0x90#64) 4 ∗
            X86.ptsToUninit (rbp - 0x8c#64) 4 ∗ X86.ptsToUninit (rbp - 0x88#64) 8) ∗ _)) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hJoin24) ?_
    refine X86.Reaches.mono_pre (by sep_perm) (hTail7b rb17
      (by rw [hReg17]; exact hRsp14) (by rw [hReg17]; exact hRbp14) hDf17)
  · -- Active path: getauxval(0x33) -> sigaltstack(SS_DISABLE) -> munmap -> 0x7b
    obtain ⟨hSsSz, hDefAux, hGotAux, hDefSig, hGotSig, hDefMun, hGotMun, hAux, hSig, hMun⟩ := hActive hH0
    rw [show evalCond .e rb17.rflags = false by simp [evalCond, hZf17, beq_false_of_ne hH0],
      ite_eq_right (by decide)] at h17
    dsimp only [List.length] at h17
    refine step_bind_dh (step_with_code (hcode 0x17 2 _ (by decide) (by decide) (by decide)) h17) (by sep_perm) ?_
    rw [show base + 0x17#64 + BitVec.ofNat 64 2 = base + 0x19#64 by bv_omega]
    -- 0x19 (3B): mov rbx, rdi
    have h19 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x19#64) (bs := [0x48#8, 0x89#8, 0xfb#8])
      (dst := .rbx) (src := .rdi) (rb := rb17) (hNoExt _) (by decide) (by decide) (by decide)
    rw [hReg17, hRdi14] at h19; dsimp only [List.length] at h19
    refine step_bind_dh (step_with_code (hcode 0x19 3 _ (by decide) (by decide) (by decide)) h19) (by sep_perm) ?_
    rw [show base + 0x19#64 + BitVec.ofNat 64 3 = base + 0x1c#64 by bv_omega]
    let rb1c := rb17.writeReg64 .rbx handlerVal
    -- 0x1c (5B): mov edi, 0x33
    have h1c := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x1c#64) (imm := 0x33#64)
      (bs := [0xbf#8, 0x33#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb1c)
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h1c
    rw [show ((0x33#64 : BitVec 64).truncate 32).zeroExtend 64 = 0x33#64 from rfl] at h1c
    refine step_bind_dh (step_with_code (hcodePreGot 0x1c 5 _
      { offset := 0x23, kind := .gotpcrel, target := .sym "getauxval" false, addend := -4 }
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)) h1c) (by sep_perm) ?_
    rw [show base + 0x1c#64 + BitVec.ofNat 64 5 = base + 0x21#64 by bv_omega]
    let rb21 := rb1c.writeReg64 .rdi 0x33#64
    have hRsp21 : rb21.readReg64 .rsp = rsp := by
      simp [rb21, rb1c, hReg17, readReg64_writeReg64_of_ne, hRsp14]
    -- 0x21 (6B): call [GOT(getauxval)]
    have hCallAux := step_got_call_dh (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
      (r := { offset := 0x23, kind := .gotpcrel, target := .sym "getauxval" false, addend := -4 })
      (off := 0x21) (fnSpec := mhGetauxvalFnSpec minSigStkSz P P1 calleeStackNeed tls)
      (rb := rb21) (cap := cap')
      hNoExt hreal (by decide) rfl rfl rfl hDefAux (by decide) hGotAux
      rsp_not_in_sysv6Cc_argLocs (by rw [hRsp21]; exact hRspAlign) (by rw [hRsp21]; exact hRspGe8) hDf17 hCap'
      (by simp [LinkPlacement.codeTargetBase, hDefAux, LinkPlacement.targetBase]; exact hAux)
    refine step_call_bind_frame_w5
      (PFrame := savedRegs ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
        X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
        X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
        X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
        X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
        X86.ptsToUninit (rbp - 0x98#64) 8 ∗
        X86.ptsToUninit (rbp - 0x90#64) 4 ∗
        X86.ptsToUninit (rbp - 0x8c#64) 4 ∗
        X86.ptsToUninit (rbp - 0x88#64) 8 ∗
        X86.ptsToUninit (rbp - 0x80#64) 88 ∗
        X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
        dropHandlerGlobals pl qPanic qPoison qRoot poisonByte)
      (by
        dsimp only [mhGetauxvalFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp21]; dsimp only
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                X86.regsOwn rb21 ∗ X86.stackBytes rsp cap' ∗ P) ∗
               ((savedRegs ∗ X86.retSlot rsp0 retAddr ∗
                 X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
                 X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
                 X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
                 X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
                 X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
                 X86.ptsToUninit (rbp - 0x98#64) 8 ∗
                 X86.ptsToUninit (rbp - 0x90#64) 4 ∗
                 X86.ptsToUninit (rbp - 0x8c#64) 4 ∗
                 X86.ptsToUninit (rbp - 0x88#64) 8 ∗
                 X86.ptsToUninit (rbp - 0x80#64) 88 ∗
                 X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
                 dropHandlerGlobals pl qPanic qPoison qRoot poisonByte) ∗ _))) ?_
        exact X86.sepConj_mono
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.pure_sepConj_intro_left (readReg64_writeReg64_self _ _ _) X86.Entails.rfl)))))))
          (X86.sepConj_elim_left _ _))
      hCallAux fun rb27 => ?_
    dsimp only [mhGetauxvalFnSpec]
    rw [show base + BitVec.ofNat 64 (0x21 + 6) = base + 0x27#64 by bv_omega,
      hRsp21, Helpers.readCallConvRets_sysv6]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb27.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb21.writeReg64 .rsp (rsp - 8#64)) rb27⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hRsp27, hPres27⟩ => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜[Val.int .w64 (rb27.readReg64 .rax)] = [Val.int .w64 minSigStkSz]⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun hAuxRet => ?_
    have hRax27 : rb27.readReg64 .rax = minSigStkSz := by injection hAuxRet with h1; injection h1
    have hRbp27 : rb27.readReg64 .rbp = rbp := by
      rw [sysv_reg_eq_dh hPres27 .rbp]; simp [rb21, rb1c, hReg17, readReg64_writeReg64_of_ne, hRbp14]
    have hRbx27 : rb27.readReg64 .rbx = handlerVal := by
      rw [sysv_reg_eq_dh hPres27 .rbx]; simp [rb21, rb1c, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hDf27 : rb27.rflags.df = false := hPres27.2.1.trans hDf17
    -- 0x27 (6B): cmp rax, 0x2001
    have h27 := step_cmp_reg64_imm (cfg := runCfg) (pc := base + 0x27#64) (imm := 0x2001#64)
      (bs := [0x48#8, 0x3d#8, 0x01#8, 0x20#8, 0x00#8, 0x00#8]) (r := .rax) (rb := rb27)
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h27
    refine step_bind_dh (step_with_code (hcode 0x27 6 _ (by decide) (by decide) (by decide)) h27) (by sep_perm) ?_
    rw [show base + 0x27#64 + BitVec.ofNat 64 6 = base + 0x2d#64 by bv_omega]
    let rf2d := (computeSub .Q64 (rb27.readReg64 .rax) 0x2001#64 false rb27.rflags.df).2
    let rb2d := rb27.setRFlags rf2d
    -- 0x2d (6B): mov r14d, 0x2000
    have h2d := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x2d#64) (imm := 0x2000#64)
      (bs := [0x41#8, 0xbe#8, 0x00#8, 0x20#8, 0x00#8, 0x00#8]) (dst := .r14) (rb := rb2d)
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h2d
    rw [show ((0x2000#64 : BitVec 64).truncate 32).zeroExtend 64 = 0x2000#64 from rfl] at h2d
    refine step_bind_dh (step_with_code (hcode 0x2d 6 _ (by decide) (by decide) (by decide)) h2d) (by sep_perm) ?_
    rw [show base + 0x2d#64 + BitVec.ofNat 64 6 = base + 0x33#64 by bv_omega]
    let rb33 := rb2d.writeReg64 .r14 0x2000#64
    -- 0x33 (4B): cmovae r14, rax
    have h33 := step_cmovcc_reg64_reg64 (cfg := runCfg) (pc := base + 0x33#64) (cc := .ae)
      (bs := [0x4c#8, 0x0f#8, 0x43#8, 0xf0#8]) (dst := .r14) (src := .rax) (rb := rb33)
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h33
    have hCmovEq : (if evalCond .ae rb33.rflags = true then rb33.writeReg64 .r14 (rb33.readReg64 .rax) else rb33) =
        rb33.writeReg64 .r14 ssSize := by
      have hRax33 : rb33.readReg64 .rax = minSigStkSz := by
        simp [rb33, rb2d, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRax27]
      have hCond : evalCond .ae rb33.rflags = (8193#64).ule minSigStkSz := by
        simp only [evalCond, rb33, rb2d, rf2d, hRax27, X86Regs.setRFlags, X86Regs.writeReg64,
          computeSub, opSizeMask, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          BitVec.ule, BitVec.toNat_ofNat]
        rw [bv64_and_mask64_dh, bv64_and_mask64_dh]
        by_cases h : (8193 : Nat) ≤ minSigStkSz.toNat
        · have h1 : ¬(minSigStkSz.toNat < 8193) := by omega
          simp [h, h1]
        · have h1 : minSigStkSz.toNat < 8193 := by omega
          simp [h, h1]
      rw [hCond, hRax33, hSsSz]
      cases hU : (8193#64).ule minSigStkSz
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change rb2d.writeReg64 .r14 0x2000#64 = (rb2d.writeReg64 .r14 0x2000#64).writeReg64 .r14 0x2000#64
        dsimp only [X86Regs.writeReg64]; congr 1
      · rfl
    rw [hCmovEq] at h33
    refine step_bind_dh (step_with_code (hcode 0x33 4 _ (by decide) (by decide) (by decide)) h33) (by sep_perm) ?_
    rw [show base + 0x33#64 + BitVec.ofNat 64 4 = base + 0x37#64 by bv_omega]
    let rb37 := rb33.writeReg64 .r14 ssSize
    -- 0x37 (7B): mov r15, [PAGE_SIZE.0]
    obtain ⟨g0, g1, g2, g3, hAddr37, hCode37⟩ := dh_pc32_step_prep hreal
      { offset := 0x3a, kind := .pc32, target := .atom lsPageSizeAtomId 0, addend := -4 }
      0x37 7 [0x4c#8, 0x8b#8, 0x3d#8] [] (pl.atomAddr lsPageSizeAtomId)
    have h37 := step_mov_reg64_rip_mem64_w5 (cfg := runCfg) (pc := base + 0x37#64)
      (disp := (X86.Obj.word32OfBytesLE [g0, g1, g2, g3] 0).signExtend 64)
      (bs := [0x4c#8, 0x8b#8, 0x3d#8, g0, g1, g2, g3]) (dst := .r15) (rb := rb37)
      (dq := qPage) (v := pageSize) (hNoExt _) (by simp) (by simp) (decode_mov_r15_rip64 g0 g1 g2 g3)
    have hlen7g : ([0x4c#8, 0x8b#8, 0x3d#8, g0, g1, g2, g3] : List (BitVec 8)).length = 7 := rfl
    rw [hlen7g, hAddr37] at h37
    refine step_bind_dh (step_with_code (by simpa using hCode37) h37) (by sep_perm) ?_
    rw [show base + 0x37#64 + BitVec.ofNat 64 7 = base + 0x3e#64 by bv_omega]
    let rb3e := rb37.writeReg64 .r15 pageSize
    have hRbp3e : rb3e.readReg64 .rbp = rbp := by
      simp [rb3e, rb37, rb33, rb2d, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbp27]
    -- 0x3e (11B): movq [rbp - 0x98], 0
    have h3e := step_mov_mem64_imm_uninit_w5 (cfg := runCfg) (pc := base + 0x3e#64)
      (disp := (-0x98 : BitVec 64)) (imm := 0#64)
      (bs := [0x48#8, 0xc7#8, 0x85#8, 0x68#8, 0xff#8, 0xff#8, 0xff#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
      (base := .rbp) (rb := rb3e) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h3e
    rw [hRbp3e, show rbp + (-0x98 : BitVec 64) = rbp - 0x98#64 by bv_omega] at h3e
    refine step_bind_dh (step_with_code (hcode 0x3e 11 _ (by decide) (by decide) (by decide)) h3e) (by sep_perm) ?_
    rw [show base + 0x3e#64 + BitVec.ofNat 64 11 = base + 0x49#64 by bv_omega]
    -- 0x49 (10B): movl [rbp - 0x90], 2
    have h49 := step_mov_mem32_imm_uninit_w5 (cfg := runCfg) (pc := base + 0x49#64)
      (disp := (-0x90 : BitVec 64)) (imm := 2#64)
      (bs := [0xc7#8, 0x85#8, 0x70#8, 0xff#8, 0xff#8, 0xff#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
      (base := .rbp) (rb := rb3e) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h49
    rw [hRbp3e, show rbp + (-0x90 : BitVec 64) = rbp - 0x90#64 by bv_omega,
      show (2#64 : BitVec 64).truncate 32 = 2#32 from rfl] at h49
    refine step_bind_dh (step_with_code (hcode 0x49 10 _ (by decide) (by decide) (by decide)) h49) (by sep_perm) ?_
    rw [show base + 0x49#64 + BitVec.ofNat 64 10 = base + 0x53#64 by bv_omega]
    -- 0x53 (7B): mov [rbp - 0x88], r14
    have h53 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x53#64)
      (disp := (-0x88 : BitVec 64))
      (bs := [0x4c#8, 0x89#8, 0xb5#8, 0x78#8, 0xff#8, 0xff#8, 0xff#8])
      (base := .rbp) (src := .r14) (rb := rb3e) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h53
    rw [hRbp3e, show rbp + (-0x88 : BitVec 64) = rbp - 0x88#64 by bv_omega,
      show rb3e.readReg64 .r14 = ssSize by simp [rb3e, rb37, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]] at h53
    refine step_bind_dh (step_with_code (hcode 0x53 7 _ (by decide) (by decide) (by decide)) h53) (by sep_perm) ?_
    rw [show base + 0x53#64 + BitVec.ofNat 64 7 = base + 0x5a#64 by bv_omega]
    -- 0x5a (7B): lea rdi, [rbp - 0x98]
    have h5a := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x5a#64) (disp := (-0x98 : BitVec 64))
      (bs := [0x48#8, 0x8d#8, 0xbd#8, 0x68#8, 0xff#8, 0xff#8, 0xff#8]) (dst := .rdi) (base := .rbp) (rb := rb3e)
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h5a
    rw [hRbp3e, show rbp + (-0x98 : BitVec 64) = rbp - 0x98#64 by bv_omega] at h5a
    refine step_bind_dh (step_with_code (hcode 0x5a 7 _ (by decide) (by decide) (by decide)) h5a) (by sep_perm) ?_
    rw [show base + 0x5a#64 + BitVec.ofNat 64 7 = base + 0x61#64 by bv_omega]
    let rb61 := rb3e.writeReg64 .rdi (rbp - 0x98#64)
    -- 0x61 (2B): xor esi, esi
    have h61 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0x61#64) (bs := [0x31#8, 0xf6#8])
      (r := .rsi) (rb := rb61) (hNoExt _) (by decide) (by decide) (by decide)
    refine step_bind_exists_pure (hcodePreGot 0x61 2 _
      { offset := 0x65, kind := .gotpcrel, target := .sym "sigaltstack" false, addend := -4 }
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)) h61 (by sep_perm) fun rb63 hAg63 => ?_
    dsimp only [List.length]; rw [show base + 0x61#64 + BitVec.ofNat 64 2 = base + 0x63#64 by bv_omega]
    have hReg63 : ∀ r, rb63.readReg64 r = (rb61.writeReg64 .rsi 0#64).readReg64 r := fun r => (readReg64_of_agree0 hAg63 r).symm
    have hDf63 : rb63.rflags.df = false := by
      rw [← rflags_df_of_agree_af hAg63]
      simp [rb61, rb3e, rb37, rb33, rb2d, rf2d, X86Regs.writeReg64, X86Regs.setRFlags,
        computeLogicFlags, computeSub, hDf27]
    have hRsp63 : rb63.readReg64 .rsp = rsp := by
      simp [hReg63, rb61, rb3e, rb37, rb33, rb2d, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRsp27]
    -- 0x63 (6B): call [GOT(sigaltstack)]
    have hCallSig := step_got_call_dh (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
      (r := { offset := 0x65, kind := .gotpcrel, target := .sym "sigaltstack" false, addend := -4 })
      (off := 0x63) (fnSpec := dhSigaltstackDisableFnSpec (rbp - 0x98#64) ssSize P1 P2 calleeStackNeed tls)
      (rb := rb63) (cap := cap')
      hNoExt hreal (by decide) rfl rfl rfl hDefSig (by decide) hGotSig
      rsp_not_in_sysv6Cc_argLocs (by rw [hRsp63]; exact hRspAlign) (by rw [hRsp63]; exact hRspGe8) hDf63 hCap'
      (by simp [LinkPlacement.codeTargetBase, hDefSig, LinkPlacement.targetBase]; exact hSig (rbp - 0x98#64))
    refine step_call_bind_frame_w5
      (PFrame := savedRegs ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
        X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
        X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
        X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
        X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
        X86.ptsToUninit (rbp - 0x80#64) 88 ∗
        X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
        dropHandlerGlobals pl qPanic qPoison qRoot poisonByte)
      (by
        dsimp only [dhSigaltstackDisableFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp63]; dsimp only
        rw [show rbp - 0x98#64 + 8#64 = rbp - 0x90#64 by bv_omega,
          show rbp - 0x98#64 + 12#64 = rbp - 0x8c#64 by bv_omega,
          show rbp - 0x98#64 + 16#64 = rbp - 0x88#64 by bv_omega]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                X86.regsOwn rb63 ∗ X86.stackBytes rsp cap' ∗
                (X86.ptsToU64 (rbp - 0x98#64) .full 0#64 ∗
                 X86.ptsToU32 (rbp - 0x90#64) .full 2#32 ∗
                 X86.ptsToUninit (rbp - 0x8c#64) 4 ∗
                 X86.ptsToU64 (rbp - 0x88#64) .full ssSize ∗ P1)) ∗
               ((savedRegs ∗ X86.retSlot rsp0 retAddr ∗
                 X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
                 X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
                 X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
                 X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
                 X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
                 X86.ptsToUninit (rbp - 0x80#64) 88 ∗
                 X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
                 dropHandlerGlobals pl qPanic qPoison qRoot poisonByte) ∗ _))) ?_
        exact X86.sepConj_mono
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.pure_sepConj_intro_left
                ⟨by simp [hReg63, rb61, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
                 by simp [hReg63, readReg64_writeReg64_self],
                 hUssNe⟩ X86.Entails.rfl)))))))
          (X86.sepConj_elim_left _ _))
      hCallSig fun rb69 => ?_
    dsimp only [dhSigaltstackDisableFnSpec]
    rw [show base + BitVec.ofNat 64 (0x63 + 6) = base + 0x69#64 by bv_omega, hRsp63]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb69.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb63.writeReg64 .rsp (rsp - 8#64)) rb69⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hRsp69, hPres69⟩ => ?_
    have hRbp69 : rb69.readReg64 .rbp = rbp := by
      rw [sysv_reg_eq_dh hPres69 .rbp]; simp [hReg63, rb61, readReg64_writeReg64_of_ne, hRbp3e]
    have hRbx69 : rb69.readReg64 .rbx = handlerVal := by
      rw [sysv_reg_eq_dh hPres69 .rbx]
      simp [hReg63, rb61, rb3e, rb37, rb33, rb2d, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbx27]
    have hR14_69 : rb69.readReg64 .r14 = ssSize := by
      rw [sysv_reg_eq_dh hPres69 .r14]
      simp [hReg63, rb61, rb3e, rb37, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hR15_69 : rb69.readReg64 .r15 = pageSize := by
      rw [sysv_reg_eq_dh hPres69 .r15]
      simp [hReg63, rb61, rb3e, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hDf69 : rb69.rflags.df = false := hPres69.2.1.trans hDf63
    -- 0x69 (3B): sub rbx, r15
    have h69 := step_sub_reg64_reg64 (cfg := runCfg) (pc := base + 0x69#64) (bs := [0x4c#8, 0x29#8, 0xfb#8])
      (dst := .rbx) (src := .r15) (rb := rb69) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h69
    refine step_bind_dh (step_with_code (hcode 0x69 3 _ (by decide) (by decide) (by decide)) h69) (by sep_perm) ?_
    rw [show base + 0x69#64 + BitVec.ofNat 64 3 = base + 0x6c#64 by bv_omega]
    let rf6c := (computeSub .Q64 (rb69.readReg64 .rbx) (rb69.readReg64 .r15) false rb69.rflags.df).2
    let rb6c := (rb69.writeReg64 .rbx (rb69.readReg64 .rbx - rb69.readReg64 .r15)).setRFlags rf6c
    -- 0x6c (3B): add r14, r15
    have h6c := step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x6c#64) (bs := [0x4d#8, 0x01#8, 0xfe#8])
      (dst := .r14) (src := .r15) (rb := rb6c) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h6c
    refine step_bind_dh (step_with_code (hcode 0x6c 3 _ (by decide) (by decide) (by decide)) h6c) (by sep_perm) ?_
    rw [show base + 0x6c#64 + BitVec.ofNat 64 3 = base + 0x6f#64 by bv_omega]
    let rf6f := (computeAdd .Q64 (rb6c.readReg64 .r14) (rb6c.readReg64 .r15) false rb6c.rflags.df).2
    let rb6f := (rb6c.writeReg64 .r14 (rb6c.readReg64 .r14 + rb6c.readReg64 .r15)).setRFlags rf6f
    -- 0x6f (3B): mov rdi, rbx
    have h6f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x6f#64) (bs := [0x48#8, 0x89#8, 0xdf#8])
      (dst := .rdi) (src := .rbx) (rb := rb6f) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h6f
    refine step_bind_dh (step_with_code (hcode 0x6f 3 _ (by decide) (by decide) (by decide)) h6f) (by sep_perm) ?_
    rw [show base + 0x6f#64 + BitVec.ofNat 64 3 = base + 0x72#64 by bv_omega]
    let rb72 := rb6f.writeReg64 .rdi (rb6f.readReg64 .rbx)
    -- 0x72 (3B): mov rsi, r14
    have h72 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x72#64) (bs := [0x4c#8, 0x89#8, 0xf6#8])
      (dst := .rsi) (src := .r14) (rb := rb72) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at h72
    refine step_bind_dh (step_with_code (hcodePreGot 0x72 3 _
      { offset := 0x77, kind := .gotpcrel, target := .sym "munmap" false, addend := -4 }
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)) h72) (by sep_perm) ?_
    rw [show base + 0x72#64 + BitVec.ofNat 64 3 = base + 0x75#64 by bv_omega]
    let rb75 := rb72.writeReg64 .rsi (rb72.readReg64 .r14)
    have hRsp75 : rb75.readReg64 .rsp = rsp := by
      simp [rb75, rb72, rb6f, rb6c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRsp69]
    have hDf75 : rb75.rflags.df = false := by
      simp [rb75, rb72, rb6f, rf6f, rb6c, rf6c, X86Regs.writeReg64, X86Regs.setRFlags,
        computeAdd, computeSub, hDf69]
    -- 0x75 (6B): call [GOT(munmap)]
    have hCallMun := step_got_call_dh (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx)
      (r := { offset := 0x77, kind := .gotpcrel, target := .sym "munmap" false, addend := -4 })
      (off := 0x75) (fnSpec := dhMunmapFnSpec (handlerVal - pageSize) (ssSize + pageSize) P2 P3 calleeStackNeed tls)
      (rb := rb75) (cap := cap')
      hNoExt hreal (by decide) rfl rfl rfl hDefMun (by decide) hGotMun
      rsp_not_in_sysv6Cc_argLocs (by rw [hRsp75]; exact hRspAlign) (by rw [hRsp75]; exact hRspGe8) hDf75 hCap'
      (by simp [LinkPlacement.codeTargetBase, hDefMun, LinkPlacement.targetBase]; exact hMun)
    refine step_call_bind_frame_w5
      (PFrame := savedRegs ∗ X86.retSlot rsp0 retAddr ∗
        X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
        X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
        X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
        X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
        X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
        X86.ptsToU64 (rbp - 0x98#64) .full 0#64 ∗
        X86.ptsToU32 (rbp - 0x98#64 + 8#64) .full 2#32 ∗
        X86.ptsToUninit (rbp - 0x98#64 + 12#64) 4 ∗
        X86.ptsToU64 (rbp - 0x98#64 + 16#64) .full ssSize ∗
        X86.ptsToUninit (rbp - 0x80#64) 88 ∗
        X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
        dropHandlerGlobals pl qPanic qPoison qRoot poisonByte)
      (by
        dsimp only [dhMunmapFnSpec]; rw [Helpers.readCallConvArgs_sysv6, hRsp75]; dsimp only
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
                X86.regsOwn rb75 ∗ X86.stackBytes rsp cap' ∗ P2) ∗
               ((savedRegs ∗ X86.retSlot rsp0 retAddr ∗
                 X86.ptsToUninit (rbp - 0xd0#64) 32 ∗
                 X86.ptsToUninit (rbp - 0xb0#64) 8 ∗
                 X86.ptsToUninit (rbp - 0xa8#64) 8 ∗
                 X86.ptsToUninit (rbp - 0xa0#64) 1 ∗
                 X86.ptsToUninit (rbp - 0x9f#64) 7 ∗
                 X86.ptsToU64 (rbp - 0x98#64) .full 0#64 ∗
                 X86.ptsToU32 (rbp - 0x98#64 + 8#64) .full 2#32 ∗
                 X86.ptsToUninit (rbp - 0x98#64 + 12#64) 4 ∗
                 X86.ptsToU64 (rbp - 0x98#64 + 16#64) .full ssSize ∗
                 X86.ptsToUninit (rbp - 0x80#64) 88 ∗
                 X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) qPage pageSize ∗
                 dropHandlerGlobals pl qPanic qPoison qRoot poisonByte) ∗ _))) ?_
        exact X86.sepConj_mono
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.pure_sepConj_intro_left
                ⟨by simp [rb75, rb72, rb6f, rb6c, readReg64_writeReg64_of_ne, readReg64_setRFlags,
                      readReg64_writeReg64_self, hRbx69, hR15_69],
                 by simp [rb75, rb72, rb6f, rb6c, readReg64_writeReg64_of_ne, readReg64_setRFlags,
                      readReg64_writeReg64_self, hR14_69, hR15_69]⟩ X86.Entails.rfl)))))))
          (X86.sepConj_elim_left _ _))
      hCallMun fun rb7b => ?_
    dsimp only [dhMunmapFnSpec]
    rw [show base + BitVec.ofNat 64 (0x75 + 6) = base + 0x7b#64 by bv_omega, hRsp75]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb7b.readReg64 .rsp = rsp ∧ SysvPreserved sysv6Cc (rb75.writeReg64 .rsp (rsp - 8#64)) rb7b⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hRsp7b, hPres7b⟩ => ?_
    have hRbp7b : rb7b.readReg64 .rbp = rbp := by
      rw [sysv_reg_eq_dh hPres7b .rbp]
      simp [rb75, rb72, rb6f, rb6c, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRbp69]
    have hDf7b : rb7b.rflags.df = false := hPres7b.2.1.trans hDf75
    -- Reclaim uss 24B back to ptsToUninit (rbp - 0x98) 24 and enter common tail
    have hUss24 : (X86.ptsToU64 (rbp - 0x98#64) .full 0#64 ∗
        X86.ptsToU32 (rbp - 0x98#64 + 8#64) .full 2#32 ∗
        X86.ptsToUninit (rbp - 0x98#64 + 12#64) 4 ∗
        X86.ptsToU64 (rbp - 0x98#64 + 16#64) .full ssSize) ⊢ |==> X86.ptsToUninit (rbp - 0x98#64) 24 := by
      have hMerge : ∀ (A B C D : X86.SepProp), (A ⊢ |==> B) → (C ⊢ |==> D) → (A ∗ C ⊢ |==> (B ∗ D)) :=
        fun _ _ _ _ h1 h2 => X86.Entails.trans (X86.sepConj_mono_left _ h1)
          (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.Entails.trans (X86.bupd_mono
            (X86.Entails.trans (X86.sepConj_mono_right _ h2) (X86.bupd_frame_l _ _))) (X86.bupd_idemp _)))
      have hB := hMerge _ _ _ _ (ptsToU64_to_uninit (rbp - 0x98#64) 0#64)
        (hMerge _ _ _ _ (ptsToU32_to_uninit (rbp - 0x98#64 + 8#64) 2#32)
          (hMerge _ _ _ _ (X86.bupd_intro (X86.ptsToUninit (rbp - 0x98#64 + 12#64) 4))
            (ptsToU64_to_uninit (rbp - 0x98#64 + 16#64) ssSize)))
      refine X86.Entails.trans hB (X86.bupd_mono ?_)
      have j1 := X86.ptsToUninit_add (addr := rbp - 0x98#64) (n := 8) (m := 4) (by decide)
      have j2 := X86.ptsToUninit_add (addr := rbp - 0x98#64) (n := 12) (m := 4) (by decide)
      have j3 := X86.ptsToUninit_add (addr := rbp - 0x98#64) (n := 16) (m := 8) (by decide)
      rw [j3, j2, j1]; sep_perm
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (rbp - 0x98#64) .full 0#64 ∗
            X86.ptsToU32 (rbp - 0x98#64 + 8#64) .full 2#32 ∗
            X86.ptsToUninit (rbp - 0x98#64 + 12#64) 4 ∗
            X86.ptsToU64 (rbp - 0x98#64 + 16#64) .full ssSize) ∗ _)) ?_
    refine bupd_step hUss24 ?_
    refine X86.Reaches.mono_pre (by sep_perm) (hTail7b rb7b hRsp7b hRbp7b hDf7b)

end VerifiedLibraries.RustStdX86
