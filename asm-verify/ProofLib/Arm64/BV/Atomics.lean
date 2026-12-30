/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.BV.MemEval
public import ProofLib.Arm64.Logic.Syscalls

/-!
# Pure Atomic RMW & Exclusive-Store Evaluators & Slice Steppers (`ProofLib.BV.Atomics`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, zero `Iris` / `Model` imports).
- **Purpose**: Reflection-friendly total pure evaluators (`checkAtomicAligned`, `evalMemRmwAddr?`,
  `evalMemRmwFinish?`, `evalStxrBytes`) for LSE atomic read-modify-write instructions (`CAS*`,
  `SWP*`, `LDADD*`, `LDCLR*`, `LDEOR*`, `LDSET*`, `LDSMAX*`, `LDSMIN*`, `LDUMAX*`, `LDUMIN*`) and
  load-exclusive / store-exclusive (`STXR*`, `STLXR*`) loops with `exclFuel`, paired with exact and
  in-place byte-subslice `Reaches` steppers in persistent code contexts.
-/

set_option autoImplicit false

@[expose] public section

namespace AtomSep

open Arm64
open Arm64.Process

/-! ## Pure Alignment Check & Two-Phase Atomic RMW Evaluator -/

/-- Architectural SP-alignment and natural-alignment guard required by atomic memory instructions
    (`CAS*`, `SWP*`/`LD<op>*`, and `STXR*`/`STLXR*`) on `rb : MachineRegs`. -/
def checkAtomicAligned (inst : Instr) (rb : MachineRegs) : Bool :=
  match inst with
  | .cas sz _ _ _ rn _          => checkRegSPAlignedPure rb rn && sz.isAligned (rb.readReg64 rn)
  | .atomicRmw _ sz _ _ _ rn _  => checkRegSPAlignedPure rb rn && sz.isAligned (rb.readReg64 rn)
  | .stxr sz _ _ rn _           => checkRegSPAlignedPure rb rn && sz.isAligned (rb.readReg64 rn)
  | _                           => true

/-- Phase 1 of pure deterministic atomic RMW evaluation: returns `some (effAddr, width)` when
    `inst` is `CAS*` or `atomicRmw` (`SWP*`, `LD<op>*`, `ST<op>*`), or `none` otherwise. -/
def evalMemRmwAddr? (inst : Instr) (rb : MachineRegs) : Option (BitVec 64 × Nat) :=
  match inst with
  | .cas sz _acq _rel _rs rn _rt          => some (rb.readReg64 rn, sz.bytes)
  | .atomicRmw _op sz _acq _rel _rs rn _rt => some (rb.readReg64 rn, sz.bytes)
  | _                                      => none

/-- Expected comparison value in `CAS*` truncated/zero-extended to `sz`. -/
def casExpectedPure (sz : MemWidth) (rsv : BitVec 64) : BitVec 64 :=
  match sz with
  | .B8  => (rsv.truncate 8).zeroExtend 64
  | .H16 => (rsv.truncate 16).zeroExtend 64
  | .W32 => (rsv.truncate 32).zeroExtend 64
  | .X64 => rsv

/-- Phase 2 of pure deterministic atomic RMW evaluation: given the `width`-byte slice `oldBs`
    currently stored at `effAddr`, computes `some (newBs, nextPc, rb')`. -/
def evalMemRmwFinish? (pc : BitVec 64) (inst : Instr) (rb : MachineRegs)
    (oldBs : List (BitVec 8)) : Option (List (BitVec 8) × BitVec 64 × MachineRegs) :=
  match inst with
  | .cas sz _acq _rel rs _rn rt =>
    let w : Width := match sz with | .X64 => .W64 | _ => .W32
    let old := decodeMemSizedPure sz false oldBs 0
    let expected := casExpectedPure sz (rb.readReg64 rs)
    let newBs := if old == expected then encodeMemSizedPure sz (rb.readReg64 rt) else oldBs
    some (newBs, pc + 4#64, rb.writeReg w rs old)
  | .atomicRmw op sz _acq _rel rs _rn rt =>
    let w : Width := match sz with | .X64 => .W64 | _ => .W32
    let old := decodeMemSizedPure sz false oldBs 0
    let newVal := evalAtomicOp op sz old (rb.readReg64 rs)
    let newBs := encodeMemSizedPure sz newVal
    some (newBs, pc + 4#64, rb.writeReg w rt old)
  | _ => none

/-- Little-endian byte payload written by `STXR*` / `STLXR*` on success (`Ws = 0`). -/
def evalStxrBytes (sz : MemWidth) (rt : Reg) (rb : MachineRegs) : List (BitVec 8) :=
  encodeMemSizedPure sz (rb.readReg64 rt)

@[simp]
theorem length_evalStxrBytes (sz : MemWidth) (rt : Reg) (rb : MachineRegs) :
    (evalStxrBytes sz rt rb).length = sz.bytes :=
  length_encodeMemSizedPure sz (rb.readReg64 rt)

/-! ## Soundness of `evalMemRmwAddr?` + `evalMemRmwFinish?` -/

private theorem state_writeReg_status_atom (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).status = s.status := by
  cases w <;> cases r <;> rfl
private theorem state_writeReg_mem_atom (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  cases w <;> cases r <;> rfl
private theorem state_writeReg_pc_atom (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).pc = s.pc := by
  cases w <;> cases r <;> rfl
private theorem state_writeReg_tpidr_atom (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).tpidrEl0 = s.tpidrEl0 := by
  cases w <;> cases r <;> rfl
private theorem state_writeReg_excl_atom (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).exclFails = s.exclFails := by
  cases w <;> cases r <;> rfl
private theorem state_writeReg_fpcr_atom (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).fpcr = s.fpcr := by
  cases w <;> cases r <;> rfl
private theorem ofState_advancePC_atom (s : State) :
    MachineRegs.ofState s.advancePC = MachineRegs.ofState s := rfl
private theorem ofState_setMem_atom (s : State) (m : Memory) :
    MachineRegs.ofState (s.setMem m) = MachineRegs.ofState s := rfl
private theorem ofState_storeMem_atom (s : State) (m : Memory) :
    MachineRegs.ofState (s.storeMem m) = MachineRegs.ofState s := rfl
private theorem ofState_clearExclMon_atom (s : State) :
    MachineRegs.ofState s.clearExclMon = MachineRegs.ofState s := rfl
private theorem ofState_setExclMon_atom (s : State) (mon : Option ExclMonitor) :
    MachineRegs.ofState (s.setExclMon mon) = MachineRegs.ofState s := rfl
private theorem state_setExclMon_status_atom (s : State) (mon : Option ExclMonitor) :
    (s.setExclMon mon).status = s.status := rfl
private theorem state_setExclMon_pc_atom (s : State) (mon : Option ExclMonitor) :
    (s.setExclMon mon).pc = s.pc := rfl
private theorem state_setExclMon_mem_atom (s : State) (mon : Option ExclMonitor) :
    (s.setExclMon mon).mem = s.mem := rfl
private theorem state_setExclMon_tpidr_atom (s : State) (mon : Option ExclMonitor) :
    (s.setExclMon mon).tpidrEl0 = s.tpidrEl0 := rfl
private theorem state_setExclMon_excl_atom (s : State) (mon : Option ExclMonitor) :
    (s.setExclMon mon).exclFails = s.exclFails := rfl

/-- `evalMemRmwFinish?` preserves slice byte-length (`newBs.length = oldBs.length`) and advances
    `pc` to `pc + 4#64`. -/
theorem evalMemRmw_length_and_pc {pc nextPc addr : BitVec 64} {inst : Instr}
    {rb rb' : MachineRegs} {oldBs newBs : List (BitVec 8)} {width : Nat}
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (hlen : oldBs.length = width)
    (hfin : evalMemRmwFinish? pc inst rb oldBs = some (newBs, nextPc, rb')) :
    oldBs.length = newBs.length ∧ nextPc = pc + 4#64 := by
  cases inst with
  | cas sz _acq _rel rs rn rt =>
    injection had with hp; rcases hp with ⟨_, rfl⟩
    injection hfin with hq; rcases hq with ⟨rfl, rfl, _⟩
    refine ⟨?_, rfl⟩
    split
    · rw [length_encodeMemSizedPure, hlen]
    · rfl
  | atomicRmw op sz _acq _rel rs rn rt =>
    injection had with hp; rcases hp with ⟨_, rfl⟩
    injection hfin with hq; rcases hq with ⟨rfl, rfl, _⟩
    exact ⟨by rw [length_encodeMemSizedPure, hlen], rfl⟩
  | _ => cases had

private theorem untagDataAddr_eq_of_lt_2_48_atom (s : State) {addr : BitVec 64}
    (hlt : addr.toNat < 2 ^ 48) : s.untagDataAddr addr = addr := by
  dsimp only [CpuState.untagDataAddr]
  split
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and]
    change addr.toNat &&& (2 ^ 56 - 1) = addr.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · rfl

private theorem evalMemRmwAddr?_width_pos {inst : Instr} {rb : MachineRegs}
    {addr : BitVec 64} {width : Nat}
    (had : evalMemRmwAddr? inst rb = some (addr, width)) : 0 < width := by
  cases inst with
  | cas sz _ _ _ _ _ =>
    injection had with hp
    have := congrArg Prod.snd hp
    dsimp only at this; subst this
    cases sz <;> decide
  | atomicRmw _ sz _ _ _ _ _ =>
    injection had with hp
    have := congrArg Prod.snd hp
    dsimp only at this; subst this
    cases sz <;> decide
  | _ => cases had

private theorem evalMemRmw_sound_at {pc addr : BitVec 64} {inst : Instr}
    {rb rb' : MachineRegs} {oldBs newBs : List (BitVec 8)} {width : Nat}
    {s : State}
    (hal : checkAtomicAligned inst rb = true)
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (hlen : oldBs.length = width)
    (hfin : evalMemRmwFinish? pc inst rb oldBs = some (newBs, pc + 4#64, rb'))
    (hrun : s.status = .Running)
    (hpc : s.pc = pc)
    (hrb : MachineRegs.ofState s = rb)
    (hlse : s.cpu.lse = true)
    (huntag_addr : s.untagDataAddr addr = addr)
    (hcanR : s.mem.canRead addr oldBs.length = true)
    (hcanW : s.mem.canWrite addr oldBs.length = true)
    (hread8 : ∀ (i : Nat) (hi : i < oldBs.length),
      s.mem.read8 (addr + BitVec.ofNat 64 i) = oldBs[i]'hi) :
    let s' := execInstPure inst s
    s'.status = .Running ∧
    s'.pc = pc + 4#64 ∧
    MachineRegs.ofState s' = rb' ∧
    ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes addr newBs) ∧
    s'.tpidrEl0 = s.tpidrEl0 ∧
    s'.brkStart = s.brkStart ∧
    s'.brk = s.brk ∧
    s'.physMemAvail = s.physMemAvail ∧
    s'.fs = s.fs ∧
    s'.trace = s.trace ∧
    s'.sigActions = s.sigActions ∧
    s'.sigAltStack = s.sigAltStack ∧
    s'.sigMask = s.sigMask ∧
    s'.sigPending = s.sigPending ∧
    s'.exclFails = s.exclFails ∧
    s'.fpcr = s.fpcr := by
  subst hrb
  cases inst with
  | cas sz _acq _rel rs rn rt =>
    injection had with hp
    have had1 := congrArg Prod.fst hp
    have had2 := congrArg Prod.snd hp
    dsimp only at had1 had2
    subst had1; subst had2
    injection hfin with hq
    have hnewBs := congrArg Prod.fst hq
    have hrb' := congrArg (fun p => p.2.2) hq
    dsimp only at hnewBs hrb'
    subst hrb'
    have hal_pair : checkRegSPAligned s rn = true ∧ sz.isAligned (s.readReg64 rn) = true := by
      simpa [checkAtomicAligned, Bool.and_eq_true] using hal
    have hcanR' : s.mem.canRead (s.readReg64 rn) sz.bytes = true := by
      simpa [hlen] using hcanR
    have hcanW' : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
      simpa [hlen] using hcanW
    have huntag : s.untagDataAddr (s.readReg64 rn) = s.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using huntag_addr
    have hread8' : ∀ (i : Nat) (hi : i < oldBs.length),
        s.mem.read8 (s.readReg64 rn + BitVec.ofNat 64 i) = oldBs[i]'hi := fun i hi => by
      simpa [MachineRegs.readReg64_ofState] using hread8 i hi
    have hread : s.mem.readSized sz false (s.readReg64 rn) = decodeMemSizedPure sz false oldBs 0 :=
      mem_readSized_zero s.mem (s.readReg64 rn) oldBs hread8' sz false (by omega)
    cases sz <;> (
      dsimp only [execInstPure, casExpectedPure] at hnewBs ⊢
      rw [hlse, hal_pair.1, huntag, hal_pair.2, hcanR', hcanW']
      simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      rw [hread]
      simp only [mem_writeSized_eq_writeBytes, MachineRegs.readReg64_ofState] at hnewBs ⊢
      split at hnewBs
      · rename_i hcmp
        subst hnewBs
        simp only [hcmp, ↓reduceIte]
        refine ⟨?_, ?_, ?_, Or.inr ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_writeReg_status_atom]; exact hrun
        · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_writeReg_pc_atom]; exact congrArg (· + 4#64) hpc
        · rw [ofState_advancePC_atom, MachineRegs.ofState_writeReg, ofState_storeMem_atom]
        · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_writeReg_mem_atom]; rfl
        · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_tpidr_atom _ _ _ _
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_excl_atom _ _ _ _
        · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_fpcr_atom _ _ _ _
      · rename_i hcmp
        subst hnewBs
        have hcmpF : _ = false := Bool.eq_false_iff.mpr hcmp
        simp only [hcmpF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, Or.inl ⟨?_, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_writeReg_status_atom]; exact hrun
        · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_writeReg_pc_atom]; exact congrArg (· + 4#64) hpc
        · rw [ofState_advancePC_atom, MachineRegs.ofState_writeReg, ofState_clearExclMon_atom]
        · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_mem_atom _ _ _ _
        · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_tpidr_atom _ _ _ _
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_excl_atom _ _ _ _
        · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_fpcr_atom _ _ _ _)
  | atomicRmw op sz _acq _rel rs rn rt =>
    injection had with hp
    have had1 := congrArg Prod.fst hp
    have had2 := congrArg Prod.snd hp
    dsimp only at had1 had2
    subst had1; subst had2
    injection hfin with hq
    have hnewBs := congrArg Prod.fst hq
    have hrb' := congrArg (fun p => p.2.2) hq
    dsimp only at hnewBs hrb'
    subst hnewBs; subst hrb'
    have hal_pair : checkRegSPAligned s rn = true ∧ sz.isAligned (s.readReg64 rn) = true := by
      simpa [checkAtomicAligned, Bool.and_eq_true] using hal
    have hcanR' : s.mem.canRead (s.readReg64 rn) sz.bytes = true := by
      simpa [hlen] using hcanR
    have hcanW' : s.mem.canWrite (s.readReg64 rn) sz.bytes = true := by
      simpa [hlen] using hcanW
    have huntag : s.untagDataAddr (s.readReg64 rn) = s.readReg64 rn := by
      simpa [MachineRegs.readReg64_ofState] using huntag_addr
    have hread8' : ∀ (i : Nat) (hi : i < oldBs.length),
        s.mem.read8 (s.readReg64 rn + BitVec.ofNat 64 i) = oldBs[i]'hi := fun i hi => by
      simpa [MachineRegs.readReg64_ofState] using hread8 i hi
    have hread : s.mem.readSized sz false (s.readReg64 rn) = decodeMemSizedPure sz false oldBs 0 :=
      mem_readSized_zero s.mem (s.readReg64 rn) oldBs hread8' sz false (by omega)
    cases sz <;> (
      dsimp only [execInstPure]
      rw [hlse, hal_pair.1, huntag, hal_pair.2, hcanR', hcanW']
      simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      rw [hread]
      simp only [mem_writeSized_eq_writeBytes, MachineRegs.readReg64_ofState]
      refine ⟨?_, ?_, ?_, Or.inr ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_writeReg_status_atom]; exact hrun
      · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_writeReg_pc_atom]; exact congrArg (· + 4#64) hpc
      · rw [ofState_advancePC_atom, MachineRegs.ofState_writeReg, ofState_storeMem_atom]
      · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_writeReg_mem_atom]; rfl
      · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_tpidr_atom _ _ _ _
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_excl_atom _ _ _ _
      · dsimp only [CpuState.advancePC, CpuState.setPC]; exact state_writeReg_fpcr_atom _ _ _ _)
  | _ => cases had

/-- Master soundness theorem for `evalMemRmwAddr?` + `evalMemRmwFinish?`, matching the `heval`
    premise of `Reaches.step_mem_rmw_ptsTo_va`. -/
theorem evalMemRmw_sound {pc addr : BitVec 64} {inst : Instr}
    {rb rb' : MachineRegs} {oldBs newBs : List (BitVec 8)} {width : Nat}
    (hal : checkAtomicAligned inst rb = true)
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (hlen : oldBs.length = width)
    (hfin : evalMemRmwFinish? pc inst rb oldBs = some (newBs, pc + 4#64, rb')) :
    ∀ s : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedMem s.mem →
      s.cpu.lse = true →
      s.mem.canRead addr oldBs.length = true →
      s.mem.canWrite addr oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = pc + 4#64 ∧
      MachineRegs.ofState s' = rb' ∧
      ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes addr newBs) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.fpcr = s.fpcr := fun s hrun hpc hrb hva hlse hcanR hcanW hread8 =>
  evalMemRmw_sound_at hal had hlen hfin hrun hpc hrb hlse
    (untagDataAddr_eq_of_canReadMem s hva (hlen ▸ evalMemRmwAddr?_width_pos had) hcanR)
    hcanR hcanW hread8

/-! ## Direct & Subslice `Reaches` Steppers for Atomic RMW & `STXR*`/`STLXR*` -/

namespace Reaches

private theorem extract_ptsTo_length_le_atom {ctx regAtom R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    (ctx ∗ regAtom ∗ ptsTo base dq bs ∗ R) ⊢ ⌜bs.length ≤ 2 ^ 64⌝ :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_left _ _) (ptsTo_length_le base dq bs)))

private theorem extract_ptsToUninit_length_le_atom {ctx regAtom R : SepProp}
    {base : BitVec 64} {len : Nat} :
    (ctx ∗ regAtom ∗ ptsToUninit base len ∗ R) ⊢ ⌜len ≤ 2 ^ 64⌝ :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_left _ _) (ptsToUninit_length_le base len)))

/-- Primitive `Reaches` step for a deterministic atomic RMW instruction (`CAS*` or `atomicRmw`),
    requiring persistent `cpuLse` (`FEAT_LSE`). -/
theorem step_evalMemRmw_ptsTo {onExit : ProcessOutcome → Prop} {pc nextPc addr : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)} {width : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hal : checkAtomicAligned inst rb = true)
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (hlen : oldBs.length = width)
    (hfin : evalMemRmwFinish? pc inst rb oldBs = some (newBs, nextPc, rb')) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ cpuLse ∗ (regsOwn rb ∗ ptsTo addr .full oldBs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwn rb' ∗ ptsTo addr .full newBs)) := by
  obtain ⟨hlen_eq, rfl⟩ := evalMemRmw_length_and_pc had hlen hfin
  rw [cpuLse_eq]
  exact step_mem_rmw_ptsTo_va_cpu (Pcpu := fun c => c.lse = true) halign hdec hlen_eq
    (fun s h1 h2 h3 hva hlse h4 h5 h6 => evalMemRmw_sound hal had hlen hfin s h1 h2 h3 hva hlse h4 h5 h6)
    (by intro h; subst h; simp [evalMemRmwAddr?] at had)
    (by split <;> first | rfl | exact nomatch had)
    (by unfold isDetPureInst; split <;> first | rfl | exact nomatch had)
    (by unfold isMovprfxInst; split <;> first | rfl | exact nomatch had)
    (by unfold isExclLoadInst; split <;> first | rfl | exact nomatch had)

/-- Primitive `Reaches` step for a deterministic atomic RMW instruction preserving an active
    exclusive reservation (`regsOwnExcl rb → regsOwnExcl rb'`), requiring persistent `cpuLse`. -/
theorem step_evalMemRmw_ptsTo_excl {onExit : ProcessOutcome → Prop} {pc nextPc addr : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)} {width : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hal : checkAtomicAligned inst rb = true)
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (hlen : oldBs.length = width)
    (hfin : evalMemRmwFinish? pc inst rb oldBs = some (newBs, nextPc, rb')) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ cpuLse ∗ (regsOwnExcl rb ∗ ptsTo addr .full oldBs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwnExcl rb' ∗ ptsTo addr .full newBs)) := by
  obtain ⟨hlen_eq, rfl⟩ := evalMemRmw_length_and_pc had hlen hfin
  have hpos : 0 < oldBs.length := hlen ▸ evalMemRmwAddr?_width_pos had
  have hne : oldBs ≠ [] := List.ne_nil_of_length_pos hpos
  refine assert_pure
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (ptsTo_va_bound hne)))) fun hva_addr => ?_
  have hlt : addr.toNat < 2 ^ 48 := by unfold USER_VA_LIMIT at hva_addr; omega
  rw [cpuLse_eq]
  exact step_mem_rmw_ptsTo_excl_cpu (onExit := onExit) (Pcpu := fun c => c.lse = true) halign hdec hlen_eq
    (fun s hrun hpc hrb hlse hcr hcw hr8 =>
      let h := evalMemRmw_sound_at hal had hlen hfin hrun hpc hrb hlse
        (untagDataAddr_eq_of_lt_2_48_atom s hlt) hcr hcw hr8
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
       h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
       h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
       h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    ⟨(fun _ _ _ _ h => by subst h; simp [evalMemRmwAddr?] at had),
     (fun _ _ _ _ _ h => by subst h; simp [evalMemRmwAddr?] at had),
     (fun _ _ _ _ _ h => by subst h; simp [evalMemRmwAddr?] at had),
     (fun _ _ _ _ _ _ h => by subst h; simp [evalMemRmwAddr?] at had),
     (fun _ h => by subst h; simp [evalMemRmwAddr?] at had),
     (fun h => by subst h; simp [evalMemRmwAddr?] at had)⟩
    (by split <;> first | rfl | exact nomatch had)
    (fun _ h => by subst h; simp [evalMemRmwAddr?] at had)
    (by unfold isDetPureInst; split <;> first | rfl | exact nomatch had)
    (by unfold isMovprfxInst; split <;> first | rfl | exact nomatch had)

/-- Exact-match atomic RMW step over `ptsTo addr .full oldBs` in persistent code context `ctx`
    providing `cpuLse`. -/
theorem step_evalMemRmw_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {oldBs newBs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (hlse : ctx ⊢ cpuLse)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hal : checkAtomicAligned inst rb = true)
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (hlen : oldBs.length = width)
    (hfin : evalMemRmwFinish? pc inst rb oldBs = some (newBs, nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo addr .full newBs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr .full oldBs ∗ R) post := by
  have hsplit : (ctx ∗ regsOwn rb ∗ ptsTo addr .full oldBs ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗ cpuLse ∗ (regsOwn rb ∗ ptsTo addr .full oldBs)) ∗ (ctx ∗ R)) := by
    have hdup : ctx ⊢ (ctx ∗ ctx ∗ ctx) :=
      Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_right _ (Entails.of_eq (pers_dup ctx)))
    have h1 := sepConj_mono_left (regsOwn rb ∗ ptsTo addr .full oldBs ∗ R) hdup
    have h2 : ((ctx ∗ ctx ∗ ctx) ∗ regsOwn rb ∗ ptsTo addr .full oldBs ∗ R) ⊢
        ((codeAt pc (leBytes32 word) ∗ cpuLse ∗ (regsOwn rb ∗ ptsTo addr .full oldBs)) ∗ (ctx ∗ R)) :=
      Entails.trans (Entails.of_eq (by ac_rfl))
        (sepConj_mono_left (ctx ∗ R)
          (sepConj_mono hcode (sepConj_mono hlse (Entails.refl _))))
    exact Entails.trans h1 h2
  refine Reaches.mono_pre hsplit
    (Reaches.bind (Reaches.frame (ctx ∗ R) (step_evalMemRmw_ptsTo halign hdec hal had hlen hfin))
      (fun pc' => ?_))
  rw [sepConj_assoc]
  exact Reaches.pure_left fun hpc' => by
    subst hpc'
    exact Reaches.mono_pre (Entails.of_eq (by ac_rfl)) hcont

/-- Subslice-at-offset atomic RMW step: atomically reads `AtomSep.Pure.readSlice fullBs off width`
    at `addr = base + BitVec.ofNat 64 off` (`off + width ≤ fullBs.length`) inside
    `ptsTo base .full fullBs` and updates the buffer in-place to
    `ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs)`. -/
theorem step_evalMemRmw_slice_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {fullBs newBs : List (BitVec 8)}
    {off width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (hlse : ctx ⊢ cpuLse)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hal : checkAtomicAligned inst rb = true)
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemRmwFinish? pc inst rb (AtomSep.Pure.readSlice fullBs off width) =
      some (newBs, nextPc, rb'))
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) ∗ R)
      post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo base .full fullBs ∗ R) post := by
  refine assert_pure extract_ptsTo_length_le_atom fun hlen64 => ?_
  subst haddr
  let midBs := AtomSep.Pure.readSlice fullBs off width
  have hmid_len : midBs.length = width := AtomSep.Pure.readSlice_length hbnd
  obtain ⟨hlen_eq, _⟩ := evalMemRmw_length_and_pc had hmid_len hfin
  have hnew_len : newBs.length = width := by omega
  have hbnd_new : off + newBs.length ≤ fullBs.length := by omega
  let preBs := fullBs.take off
  let sufBs := fullBs.drop (off + width)
  have hsplit := ptsTo_split_slice (base := base) (dq := .full) hbnd hlen64
  have hrecomb := ptsTo_writeSlice_recombine (base := base) (dq := .full) (newBs := newBs)
    hbnd_new hlen64
  have hpre_eq :
      (ctx ∗ regsOwn rb ∗ ptsTo base .full fullBs ∗ R) =
        (ctx ∗ regsOwn rb ∗ ptsTo (base + BitVec.ofNat 64 off) .full midBs ∗
          (ptsTo base .full preBs ∗
            ptsTo (base + BitVec.ofNat 64 (off + width)) .full sufBs ∗ R)) := by
    rw [hsplit]; dsimp only [preBs, midBs, sufBs]; ac_rfl
  have hpost_eq :
      (ctx ∗ regsOwn rb' ∗ ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
        (ptsTo base .full preBs ∗
          ptsTo (base + BitVec.ofNat 64 (off + width)) .full sufBs ∗ R)) =
        (ctx ∗ regsOwn rb' ∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) ∗ R) := by
    have hrecomb' :
        (ptsTo base .full preBs ∗
         ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
         ptsTo (base + BitVec.ofNat 64 (off + width)) .full sufBs) =
          ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) := by
      dsimp only [preBs, sufBs]
      rw [← hnew_len]
      exact hrecomb
    rw [← hrecomb']; ac_rfl
  rw [hpre_eq]
  refine step_evalMemRmw_in_ctx hcode hlse halign hdec hal had hmid_len hfin ?_
  rw [hpost_eq]
  exact hcont

/-- Named `CAS*` exact-match `Reaches` step in persistent code context `ctx`. -/
abbrev step_cas_in_ctx := @step_evalMemRmw_in_ctx

/-- Named `CAS*` sub-slice `Reaches` step in persistent code context `ctx`. -/
abbrev step_cas_slice_in_ctx := @step_evalMemRmw_slice_in_ctx

/-- Named `atomicRmw` (`SWP*`, `LD<op>*`) exact-match `Reaches` step in persistent code context `ctx`. -/
abbrev step_atomicRmw_in_ctx := @step_evalMemRmw_in_ctx

/-- Named `atomicRmw` (`SWP*`, `LD<op>*`) sub-slice `Reaches` step in persistent code context `ctx`. -/
abbrev step_atomicRmw_slice_in_ctx := @step_evalMemRmw_slice_in_ctx

/-- Exact-match atomic RMW step over `ptsTo addr .full oldBs` preserving `regsOwnExcl`, in
    persistent context `ctx` providing `cpuLse`. -/
theorem step_evalMemRmw_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {oldBs newBs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (hlse : ctx ⊢ cpuLse)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hal : checkAtomicAligned inst rb = true)
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (hlen : oldBs.length = width)
    (hfin : evalMemRmwFinish? pc inst rb oldBs = some (newBs, nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr .full newBs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo addr .full oldBs ∗ R) post := by
  have hsplit : (ctx ∗ regsOwnExcl rb ∗ ptsTo addr .full oldBs ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗ cpuLse ∗ (regsOwnExcl rb ∗ ptsTo addr .full oldBs)) ∗ (ctx ∗ R)) := by
    have hdup : ctx ⊢ (ctx ∗ ctx ∗ ctx) :=
      Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_right _ (Entails.of_eq (pers_dup ctx)))
    have h1 := sepConj_mono_left (regsOwnExcl rb ∗ ptsTo addr .full oldBs ∗ R) hdup
    have h2 : ((ctx ∗ ctx ∗ ctx) ∗ regsOwnExcl rb ∗ ptsTo addr .full oldBs ∗ R) ⊢
        ((codeAt pc (leBytes32 word) ∗ cpuLse ∗ (regsOwnExcl rb ∗ ptsTo addr .full oldBs)) ∗ (ctx ∗ R)) :=
      Entails.trans (Entails.of_eq (by ac_rfl))
        (sepConj_mono_left (ctx ∗ R)
          (sepConj_mono hcode (sepConj_mono hlse (Entails.refl _))))
    exact Entails.trans h1 h2
  refine Reaches.mono_pre hsplit
    (Reaches.bind (Reaches.frame (ctx ∗ R) (step_evalMemRmw_ptsTo_excl halign hdec hal had hlen hfin))
      (fun pc' => ?_))
  rw [sepConj_assoc]
  exact Reaches.pure_left fun hpc' => by
    subst hpc'
    exact Reaches.mono_pre (Entails.of_eq (by ac_rfl)) hcont

/-- Subslice-at-offset atomic RMW step preserving `regsOwnExcl`, in persistent context `ctx`
    providing `cpuLse`. -/
theorem step_evalMemRmw_slice_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {fullBs newBs : List (BitVec 8)}
    {off width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (hlse : ctx ⊢ cpuLse)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hal : checkAtomicAligned inst rb = true)
    (had : evalMemRmwAddr? inst rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemRmwFinish? pc inst rb (AtomSep.Pure.readSlice fullBs off width) =
      some (newBs, nextPc, rb'))
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) ∗ R)
      post) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo base .full fullBs ∗ R) post := by
  refine assert_pure extract_ptsTo_length_le_atom fun hlen64 => ?_
  subst haddr
  let midBs := AtomSep.Pure.readSlice fullBs off width
  have hmid_len : midBs.length = width := AtomSep.Pure.readSlice_length hbnd
  obtain ⟨hlen_eq, _⟩ := evalMemRmw_length_and_pc had hmid_len hfin
  have hnew_len : newBs.length = width := by omega
  have hbnd_new : off + newBs.length ≤ fullBs.length := by omega
  let preBs := fullBs.take off
  let sufBs := fullBs.drop (off + width)
  have hsplit := ptsTo_split_slice (base := base) (dq := .full) hbnd hlen64
  have hrecomb := ptsTo_writeSlice_recombine (base := base) (dq := .full) (newBs := newBs)
    hbnd_new hlen64
  have hpre_eq :
      (ctx ∗ regsOwnExcl rb ∗ ptsTo base .full fullBs ∗ R) =
        (ctx ∗ regsOwnExcl rb ∗ ptsTo (base + BitVec.ofNat 64 off) .full midBs ∗
          (ptsTo base .full preBs ∗
            ptsTo (base + BitVec.ofNat 64 (off + width)) .full sufBs ∗ R)) := by
    rw [hsplit]; dsimp only [preBs, midBs, sufBs]; ac_rfl
  have hpost_eq :
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
        (ptsTo base .full preBs ∗
          ptsTo (base + BitVec.ofNat 64 (off + width)) .full sufBs ∗ R)) =
        (ctx ∗ regsOwnExcl rb' ∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) ∗ R) := by
    have hrecomb' :
        (ptsTo base .full preBs ∗
         ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
         ptsTo (base + BitVec.ofNat 64 (off + width)) .full sufBs) =
          ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) := by
      dsimp only [preBs, sufBs]
      rw [← hnew_len]
      exact hrecomb
    rw [← hrecomb']; ac_rfl
  rw [hpre_eq]
  refine step_evalMemRmw_excl_in_ctx hcode hlse halign hdec hal had hmid_len hfin ?_
  rw [hpost_eq]
  exact hcont

/-! ### `STXR*` / `STLXR*` Steppers with `exclFuel` -/

/-- Exact-match `STXR*` / `STLXR*` step over `ptsTo ea .full oldBs` and `exclFuel k` in persistent
    code context `ctx`, consuming an active exact local exclusive reservation
    `regsOwnExclAt rb ea sz.bytes` and returning cleared `regsOwn` on both `Ws = 0` (success) and
    `Ws = 1` (spurious failure). -/
theorem step_stxr_in_ctx {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hal : checkAtomicAligned (.stxr sz rel rs rn rt) rb = true)
    (hea : rb.readReg64 rn = ea)
    (hlen_old : oldBs.length = sz.bytes)
    (hnew : evalStxrBytes sz rt rb = newBs)
    (hcont_ok : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k ∗ R) post)
    (hcont_fail : 0 < k → Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗ ptsTo ea .full oldBs ∗ exclFuel (k - 1) ∗ R)
      post) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea sz.bytes ∗ ptsTo ea .full oldBs ∗ exclFuel k ∗ R) post := by
  subst hea
  have hal_pair : checkRegSPAlignedPure rb rn = true ∧ sz.isAligned (rb.readReg64 rn) = true :=
    (Bool.and_eq_true _ _).mp hal
  have hlen_new : newBs.length = sz.bytes := by
    rw [← hnew, length_evalStxrBytes]
  have hwrite : ∀ m : Memory,
      m.writeSized sz (rb.readReg64 rn) (rb.readReg64 rt) = m.writeBytes (rb.readReg64 rn) newBs := by
    intro m
    rw [← hnew, evalStxrBytes, mem_writeSized_eq_writeBytes]
  have hpre :
      (ctx ∗ regsOwnExclAt rb (rb.readReg64 rn) sz.bytes ∗ ptsTo (rb.readReg64 rn) .full oldBs ∗ exclFuel k ∗ R) =
        (ctx ∗ (regsOwnExclAt rb (rb.readReg64 rn) sz.bytes ∗ ptsTo (rb.readReg64 rn) .full oldBs ∗ exclFuel k) ∗ R) := by ac_rfl
  rw [hpre]
  refine step_code_in_ctx hcode
    (step_stxr_ptsTo halign hdec rfl (by cases rn <;> exact hal_pair.1) hal_pair.2
      hlen_old hlen_new hwrite) ?_
  refine or_in_ctx ?_ ?_
  · rw [show (ctx ∗ (regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo (rb.readReg64 rn) .full newBs ∗ exclFuel k) ∗ R) =
        (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo (rb.readReg64 rn) .full newBs ∗ exclFuel k ∗ R)
        by ac_rfl]
    exact hcont_ok
  · refine pure_in_ctx fun hk => ?_
    rw [show (ctx ∗ (regsOwn (rb.writeReg .W32 rs 1#64) ∗ ptsTo (rb.readReg64 rn) .full oldBs ∗ exclFuel (k - 1)) ∗ R) =
        (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗ ptsTo (rb.readReg64 rn) .full oldBs ∗ exclFuel (k - 1) ∗ R)
        by ac_rfl]
    exact hcont_fail hk

/-- Subslice-at-offset `STXR*` / `STLXR*` step over `ptsTo base .full fullBs` (`ea = base + off`,
    `off + sz.bytes ≤ fullBs.length`) and `exclFuel k` in persistent code context `ctx`,
    consuming `regsOwnExclAt rb ea sz.bytes` and returning `regsOwn`. -/
theorem step_stxr_slice_in_ctx {onExit : ProcessOutcome → Prop} {pc base ea : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {fullBs newBs : List (BitVec 8)} {off k : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hal : checkAtomicAligned (.stxr sz rel rs rn rt) rb = true)
    (hea : rb.readReg64 rn = ea)
    (haddr : ea = base + BitVec.ofNat 64 off)
    (hbnd : off + sz.bytes ≤ fullBs.length)
    (hnew : evalStxrBytes sz rt rb = newBs)
    (hcont_ok : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗
        ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) ∗ exclFuel k ∗ R) post)
    (hcont_fail : 0 < k → Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
        ptsTo base .full fullBs ∗ exclFuel (k - 1) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea sz.bytes ∗ ptsTo base .full fullBs ∗ exclFuel k ∗ R) post := by
  refine assert_pure (extract_ptsTo_length_le_atom (R := exclFuel k ∗ R)) fun hlen64 => ?_
  subst haddr
  have hnew_len : newBs.length = sz.bytes := by rw [← hnew, length_evalStxrBytes]
  have hbnd_new : off + newBs.length ≤ fullBs.length := by omega
  let preBs := fullBs.take off
  let midBs := AtomSep.Pure.readSlice fullBs off sz.bytes
  let sufBs := fullBs.drop (off + sz.bytes)
  have hsplit := ptsTo_split_slice (base := base) (dq := .full) hbnd hlen64
  have hrecomb := ptsTo_writeSlice_recombine (base := base) (dq := .full) (newBs := newBs)
    hbnd_new hlen64
  have hpre_eq :
      (ctx ∗ regsOwnExclAt rb (base + BitVec.ofNat 64 off) sz.bytes ∗ ptsTo base .full fullBs ∗ exclFuel k ∗ R) =
        (ctx ∗ regsOwnExclAt rb (base + BitVec.ofNat 64 off) sz.bytes ∗ ptsTo (base + BitVec.ofNat 64 off) .full midBs ∗ exclFuel k ∗
          (ptsTo base .full preBs ∗
            ptsTo (base + BitVec.ofNat 64 (off + sz.bytes)) .full sufBs ∗ R)) := by
    rw [hsplit]; dsimp only [preBs, midBs, sufBs]; ac_rfl
  rw [hpre_eq]
  refine step_stxr_in_ctx hcode halign hdec hal hea (AtomSep.Pure.readSlice_length hbnd) hnew ?_ ?_
  · have hok_eq :
        (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗
          ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗ exclFuel k ∗
          (ptsTo base .full preBs ∗
            ptsTo (base + BitVec.ofNat 64 (off + sz.bytes)) .full sufBs ∗ R)) =
          (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗
            ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) ∗ exclFuel k ∗ R) := by
      have hrecomb' :
          (ptsTo base .full preBs ∗
           ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
           ptsTo (base + BitVec.ofNat 64 (off + sz.bytes)) .full sufBs) =
            ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) := by
        dsimp only [preBs, sufBs]
        rw [← hnew_len]
        exact hrecomb
      rw [← hrecomb']; ac_rfl
    rw [hok_eq]
    exact hcont_ok
  · intro hk
    have hfail_eq :
        (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
          ptsTo (base + BitVec.ofNat 64 off) .full midBs ∗ exclFuel (k - 1) ∗
          (ptsTo base .full preBs ∗
            ptsTo (base + BitVec.ofNat 64 (off + sz.bytes)) .full sufBs ∗ R)) =
          (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
            ptsTo base .full fullBs ∗ exclFuel (k - 1) ∗ R) := by
      rw [hsplit]; dsimp only [preBs, midBs, sufBs]; ac_rfl
    rw [hfail_eq]
    exact hcont_fail hk

/-- Exact-match `STXR*` / `STLXR*` step over uninitialized `ptsToUninit ea sz.bytes` and
    `exclFuel k` in persistent code context `ctx`, consuming `regsOwnExclAt rb ea sz.bytes` and
    returning `regsOwn`. -/
theorem step_stxr_uninit_in_ctx {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {k : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hal : checkAtomicAligned (.stxr sz rel rs rn rt) rb = true)
    (hea : rb.readReg64 rn = ea)
    (hnew : evalStxrBytes sz rt rb = newBs)
    (hcont_ok : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k ∗ R) post)
    (hcont_fail : 0 < k → Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗ ptsToUninit ea sz.bytes ∗ exclFuel (k - 1) ∗ R)
      post) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea sz.bytes ∗ ptsToUninit ea sz.bytes ∗ exclFuel k ∗ R) post := by
  subst hea
  have hal_pair : checkRegSPAlignedPure rb rn = true ∧ sz.isAligned (rb.readReg64 rn) = true :=
    (Bool.and_eq_true _ _).mp hal
  have hlen_new : newBs.length = sz.bytes := by
    rw [← hnew, length_evalStxrBytes]
  have hwrite : ∀ m : Memory,
      m.writeSized sz (rb.readReg64 rn) (rb.readReg64 rt) = m.writeBytes (rb.readReg64 rn) newBs := by
    intro m
    rw [← hnew, evalStxrBytes, mem_writeSized_eq_writeBytes]
  have hpre :
      (ctx ∗ regsOwnExclAt rb (rb.readReg64 rn) sz.bytes ∗ ptsToUninit (rb.readReg64 rn) sz.bytes ∗ exclFuel k ∗ R) =
        (ctx ∗ (regsOwnExclAt rb (rb.readReg64 rn) sz.bytes ∗ ptsToUninit (rb.readReg64 rn) sz.bytes ∗ exclFuel k) ∗ R) := by ac_rfl
  rw [hpre]
  refine step_code_in_ctx hcode
    (step_stxr_uninit halign hdec rfl (by cases rn <;> exact hal_pair.1) hal_pair.2
      hlen_new hwrite) ?_
  refine or_in_ctx ?_ ?_
  · rw [show (ctx ∗ (regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo (rb.readReg64 rn) .full newBs ∗ exclFuel k) ∗ R) =
        (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo (rb.readReg64 rn) .full newBs ∗ exclFuel k ∗ R)
        by ac_rfl]
    exact hcont_ok
  · refine pure_in_ctx fun hk => ?_
    rw [show (ctx ∗ (regsOwn (rb.writeReg .W32 rs 1#64) ∗ ptsToUninit (rb.readReg64 rn) sz.bytes ∗ exclFuel (k - 1)) ∗ R) =
        (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗ ptsToUninit (rb.readReg64 rn) sz.bytes ∗ exclFuel (k - 1) ∗ R)
        by ac_rfl]
    exact hcont_fail hk

/-- Subslice-at-offset `STXR*` / `STLXR*` step over `ptsToUninit base totalLen` (`ea = base + off`,
    `off + sz.bytes ≤ totalLen`) and `exclFuel k` in persistent code context `ctx`, consuming
    `regsOwnExclAt rb ea sz.bytes` and returning `regsOwn`. -/
theorem step_stxr_uninit_slice_in_ctx {onExit : ProcessOutcome → Prop} {pc base ea : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {totalLen off k : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hal : checkAtomicAligned (.stxr sz rel rs rn rt) rb = true)
    (hea : rb.readReg64 rn = ea)
    (haddr : ea = base + BitVec.ofNat 64 off)
    (hbnd : off + sz.bytes ≤ totalLen)
    (hnew : evalStxrBytes sz rt rb = newBs)
    (hcont_ok : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗
        ptsToUninit base off ∗
        ptsTo ea .full newBs ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + sz.bytes)) (totalLen - (off + sz.bytes)) ∗
        exclFuel k ∗ R) post)
    (hcont_fail : 0 < k → Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
        ptsToUninit base totalLen ∗ exclFuel (k - 1) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea sz.bytes ∗ ptsToUninit base totalLen ∗ exclFuel k ∗ R) post := by
  refine assert_pure (extract_ptsToUninit_length_le_atom (R := exclFuel k ∗ R)) fun hlen64 => ?_
  subst haddr
  have hsplit := ptsToUninit_split_three (base := base) hbnd hlen64
  have hpre_eq :
      (ctx ∗ regsOwnExclAt rb (base + BitVec.ofNat 64 off) sz.bytes ∗ ptsToUninit base totalLen ∗ exclFuel k ∗ R) =
        (ctx ∗ regsOwnExclAt rb (base + BitVec.ofNat 64 off) sz.bytes ∗ ptsToUninit (base + BitVec.ofNat 64 off) sz.bytes ∗ exclFuel k ∗
          (ptsToUninit base off ∗
            ptsToUninit (base + BitVec.ofNat 64 (off + sz.bytes)) (totalLen - (off + sz.bytes)) ∗ R)) := by
    rw [hsplit]; ac_rfl
  rw [hpre_eq]
  refine step_stxr_uninit_in_ctx hcode halign hdec hal hea hnew ?_ ?_
  · have hok_eq :
        (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗
          ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗ exclFuel k ∗
          (ptsToUninit base off ∗
            ptsToUninit (base + BitVec.ofNat 64 (off + sz.bytes)) (totalLen - (off + sz.bytes)) ∗ R)) =
          (ctx ∗ regsOwn (rb.writeReg .W32 rs 0#64) ∗
            ptsToUninit base off ∗
            ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
            ptsToUninit (base + BitVec.ofNat 64 (off + sz.bytes)) (totalLen - (off + sz.bytes)) ∗
            exclFuel k ∗ R) := by ac_rfl
    rw [hok_eq]
    exact hcont_ok
  · intro hk
    have hfail_eq :
        (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
          ptsToUninit (base + BitVec.ofNat 64 off) sz.bytes ∗ exclFuel (k - 1) ∗
          (ptsToUninit base off ∗
            ptsToUninit (base + BitVec.ofNat 64 (off + sz.bytes)) (totalLen - (off + sz.bytes)) ∗ R)) =
          (ctx ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
            ptsToUninit base totalLen ∗ exclFuel (k - 1) ∗ R) := by
      rw [hsplit]; ac_rfl
    rw [hfail_eq]
    exact hcont_fail hk

/-! ### `LDXR*` / `CLREX` & Exclusive-Reservation-Preserving Steppers -/

private theorem evalLdxr_sound_of_lt_2_48 {pc nextPc addr : BitVec 64}
    {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {width : Nat} {bs : List (BitVec 8)}
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb bs = some (nextPc, rb'))
    (hlt : addr.toNat < 2 ^ 48) :
    ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead addr bs.length = true →
      s.mem.readBytes addr bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure (.ldxr sz acq rn rt) s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails := by
  intro s hrun hpc hrb hcr _ hread8
  subst hrb
  dsimp only [evalMemReadAddr?] at had
  injection had with hp
  have had1 := congrArg Prod.fst hp
  have had2 := congrArg Prod.snd hp
  dsimp only at had1 had2
  subst had1; subst had2
  dsimp only [evalMemReadFinish?] at hfin
  injection hfin with hq
  have hpc' := congrArg Prod.fst hq
  have hrb' := congrArg Prod.snd hq
  dsimp only at hpc' hrb'
  subst hpc'; subst hrb'
  have hal_pair : checkRegSPAligned s rn = true ∧ sz.isAligned (s.readReg64 rn) = true := by
    simpa [checkMemSPAligned, Bool.and_eq_true] using hsp
  have hcanR' : s.mem.canRead (s.readReg64 rn) sz.bytes = true := by
    simpa [hlen] using hcr
  have huntag : s.untagDataAddr (s.readReg64 rn) = s.readReg64 rn := by
    have hlt' : (s.readReg64 rn).toNat < 2 ^ 48 := by
      simpa [MachineRegs.readReg64_ofState] using hlt
    exact untagDataAddr_eq_of_lt_2_48_atom s hlt'
  have hread8' : ∀ (i : Nat) (hi : i < bs.length),
      s.mem.read8 (s.readReg64 rn + BitVec.ofNat 64 i) = bs[i]'hi := fun i hi => by
    simpa [MachineRegs.readReg64_ofState] using hread8 i hi
  have hread : s.mem.readSized sz false (s.readReg64 rn) = decodeMemSizedPure sz false bs 0 :=
    mem_readSized_zero s.mem (s.readReg64 rn) bs hread8' sz false (by omega)
  dsimp only [execInstPure]
  rw [hal_pair.1, huntag, hal_pair.2, hcanR', hread]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_setExclMon_status_atom, state_writeReg_status_atom]; exact hrun
  · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_setExclMon_pc_atom, state_writeReg_pc_atom]; exact congrArg (· + 4#64) hpc
  · rw [ofState_advancePC_atom, ofState_setExclMon_atom, MachineRegs.ofState_writeReg]; rfl
  · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_setExclMon_mem_atom]; exact state_writeReg_mem_atom _ _ _ _
  · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_setExclMon_tpidr_atom]; exact state_writeReg_tpidr_atom _ _ _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · dsimp only [CpuState.advancePC, CpuState.setPC]; rw [state_setExclMon_excl_atom]; exact state_writeReg_excl_atom _ _ _ _

private theorem evalLdxr_at_sound_of_lt_2_48 {pc nextPc addr : BitVec 64}
    {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {width : Nat} {bs : List (BitVec 8)}
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb bs = some (nextPc, rb'))
    (hlt : addr.toNat < 2 ^ 48) :
    ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMappedMem s.mem →
      s.mem.canRead addr bs.length = true →
      s.mem.readBytes addr bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure (.ldxr sz acq rn rt) s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.exclMon = some ⟨addr, sz.bytes⟩ := by
  intro s hrun hpc hrb _ hcr hrb_bytes hread8
  have hbase := evalLdxr_sound_of_lt_2_48 hsp had hlen hfin hlt s hrun hpc hrb hcr hrb_bytes hread8
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  subst hrb
  dsimp only [evalMemReadAddr?] at had
  injection had with hp
  have had1 := congrArg Prod.fst hp
  have had2 := congrArg Prod.snd hp
  dsimp only at had1 had2
  subst had1; subst had2
  have hal_pair : checkRegSPAligned s rn = true ∧ sz.isAligned (s.readReg64 rn) = true := by
    simpa [checkMemSPAligned, Bool.and_eq_true] using hsp
  have hcanR' : s.mem.canRead (s.readReg64 rn) sz.bytes = true := by
    simpa [hlen] using hcr
  have huntag : s.untagDataAddr (s.readReg64 rn) = s.readReg64 rn := by
    have hlt' : (s.readReg64 rn).toNat < 2 ^ 48 := by
      simpa [MachineRegs.readReg64_ofState] using hlt
    exact untagDataAddr_eq_of_lt_2_48_atom s hlt'
  dsimp only [execInstPure]
  rw [hal_pair.1, huntag, hal_pair.2, hcanR']
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MachineRegs.readReg64_ofState]
  rfl

/-- Exact-match `LDXR*` / `LDAXR*` step upgrading `regsOwn rb` to `regsOwnExcl rb'` in persistent
    code context `ctx`. -/
theorem step_evalLdxr_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb bs = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr dq bs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ R) post := by
  have hpos : 0 < bs.length := by
    dsimp only [evalMemReadAddr?] at had
    injection had with hp
    have := congrArg Prod.snd hp
    dsimp only at this; rw [hlen, ← this]; cases sz <;> decide
  have hne : bs ≠ [] := List.ne_nil_of_length_pos hpos
  refine assert_pure
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hne)))) fun hva_addr => ?_
  have hlt : addr.toNat < 2 ^ 48 := by unfold USER_VA_LIMIT at hva_addr; omega
  have hpre : (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo addr dq bs) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExcl rb' ∗ ptsTo addr dq bs) ∗ R) =
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr dq bs ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwn rb ∗ ptsTo addr dq bs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwnExcl rb' ∗ ptsTo addr dq bs)) :=
    Reaches.conseq (Entails.of_eq (by ac_rfl)) (fun _ => Entails.of_eq (by ac_rfl))
      (step_ldxr_mem_read halign hdec (evalLdxr_sound_of_lt_2_48 hsp had hlen hfin hlt))
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-- Exact-match `LDXR*` / `LDAXR*` step refreshing an active reservation
    (`regsOwnExcl rb → regsOwnExcl rb'`) in persistent code context `ctx`. -/
theorem step_evalLdxr_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb bs = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr dq bs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo addr dq bs ∗ R) post := by
  have hpos : 0 < bs.length := by
    dsimp only [evalMemReadAddr?] at had
    injection had with hp
    have := congrArg Prod.snd hp
    dsimp only at this; rw [hlen, ← this]; cases sz <;> decide
  have hne : bs ≠ [] := List.ne_nil_of_length_pos hpos
  refine assert_pure
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hne)))) fun hva_addr => ?_
  have hlt : addr.toNat < 2 ^ 48 := by unfold USER_VA_LIMIT at hva_addr; omega
  have hpre : (ctx ∗ regsOwnExcl rb ∗ ptsTo addr dq bs ∗ R) =
      (ctx ∗ (regsOwnExcl rb ∗ ptsTo addr dq bs) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExcl rb' ∗ ptsTo addr dq bs) ∗ R) =
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr dq bs ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwnExcl rb ∗ ptsTo addr dq bs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwnExcl rb' ∗ ptsTo addr dq bs)) :=
    Reaches.conseq (Entails.of_eq (by ac_rfl)) (fun _ => Entails.of_eq (by ac_rfl))
      (step_ldxr_mem_read_excl halign hdec (evalLdxr_sound_of_lt_2_48 hsp had hlen hfin hlt))
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-- Subslice-at-offset `LDXR*` / `LDAXR*` step upgrading `regsOwn rb` to `regsOwnExcl rb'`. -/
theorem step_evalLdxr_slice_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off width : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb
      (AtomSep.Pure.readSlice fullBs off width) = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo base dq fullBs ∗ R) post := by
  refine assert_pure extract_ptsTo_length_le_atom fun hlen64 => ?_
  subst haddr
  have hsplit := ptsTo_split_slice (base := base) (dq := dq) hbnd hlen64
  have hpre :
      (ctx ∗ regsOwn rb ∗ ptsTo base dq fullBs ∗ R) =
        (ctx ∗ regsOwn rb ∗ ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
          (ptsTo base dq (fullBs.take off) ∗
            ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) := by
    rw [hsplit]; ac_rfl
  have hpost :
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
        (ptsTo base dq (fullBs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) =
        (ctx ∗ regsOwnExcl rb' ∗ ptsTo base dq fullBs ∗ R) := by
    rw [hsplit]; ac_rfl
  rw [hpre]
  refine step_evalLdxr_in_ctx hcode halign hdec hsp had (AtomSep.Pure.readSlice_length hbnd) hfin ?_
  rw [hpost]
  exact hcont

/-- Subslice-at-offset `LDXR*` / `LDAXR*` step refreshing `regsOwnExcl rb → regsOwnExcl rb'`. -/
theorem step_evalLdxr_slice_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off width : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb
      (AtomSep.Pure.readSlice fullBs off width) = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo base dq fullBs ∗ R) post := by
  refine assert_pure extract_ptsTo_length_le_atom fun hlen64 => ?_
  subst haddr
  have hsplit := ptsTo_split_slice (base := base) (dq := dq) hbnd hlen64
  have hpre :
      (ctx ∗ regsOwnExcl rb ∗ ptsTo base dq fullBs ∗ R) =
        (ctx ∗ regsOwnExcl rb ∗ ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
          (ptsTo base dq (fullBs.take off) ∗
            ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) := by
    rw [hsplit]; ac_rfl
  have hpost :
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
        (ptsTo base dq (fullBs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) =
        (ctx ∗ regsOwnExcl rb' ∗ ptsTo base dq fullBs ∗ R) := by
    rw [hsplit]; ac_rfl
  rw [hpre]
  refine step_evalLdxr_excl_in_ctx hcode halign hdec hsp had (AtomSep.Pure.readSlice_length hbnd) hfin ?_
  rw [hpost]
  exact hcont

/-- `CLREX` step in persistent code context `ctx` over `regsOwn rb → regsOwn rb`. -/
theorem step_clrex_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {crm : BitVec 4} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 2#3))
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  step_code_in_ctx hcode (step_clrex halign hdec) hcont

/-- `CLREX` step in persistent code context `ctx` clearing `regsOwnExcl rb → regsOwn rb`. -/
theorem step_clrex_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {crm : BitVec 4} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 2#3))
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ R) post :=
  step_code_in_ctx hcode (step_clrex_excl halign hdec) hcont

private theorem effStep_erased_all :
    EffStep (fun _ => True) (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) := by
  have h := EffStep.ofChannels (Pdelta := fun _ => True) .ignored .ignored .ignored .any .unbounded
  simpa only [emp_sepConj] using h

private theorem reaches_of_reachesEff_erased_channels {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {P Q : SepProp}
    (h : ReachesEff (fun out _ => onExit out) pc
      (codeAt pc (leBytes32 word) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗ P)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗ Q))) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ P)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ Q) := by
  rw [reaches_iff_reachesEff_erased]
  refine ReachesEff.conseq ?_ h (fun _ => sepConj_mono_right _ (sepConj_elim_right _ _))
  exact Entails.trans (sepConj_mono_left _ effErased_to_channels) (Entails.of_eq (by ac_rfl))

/-- Pure/branching register-only instruction step in persistent code context `ctx` preserving an
    active exclusive reservation (`regsOwnExcl rb → regsOwnExcl rb'`). -/
theorem step_evalPure_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ R) post)
    (h_not_clrex : (match (generalizing := false) inst with | .barrier _ 2#3 => false | _ => true) = true := by rfl)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ R) post := by
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwnExcl rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwnExcl rb') := by
    refine reaches_of_reachesEff_erased_channels
      (ReachesEff.step_pure_instr_excl_eff_inv halign hdec effStep_erased_all
        (fun s hrun hpc hrb _ _ hfpcr => ?_)
        ⟨(fun _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ _ h => by subst h; cases heval),
         (fun crm h => by subst h; cases h_not_clrex),
         (fun h => by subst h; cases heval)⟩
        (hdet := by unfold isDetPureInst; split <;> first | rfl | cases heval)
        (hnm := by unfold isMovprfxInst; split <;> first | rfl | cases heval)
        (hexclMon := fun s _ hpc hrb _ hfpcr => by
          rw [evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval)
            (instrSupportedBy_of_baseline hcpu s.cpu)]; rfl))
    have heq := evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval)
      (instrSupportedBy_of_baseline hcpu s.cpu)
    have hdit := evalPureInstr?_dit_eq heval s
    dsimp only
    rw [heq]
    simp [hrun, hdit, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
      CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask,
      CpuState.sigPending]
    rfl
  exact step_code_in_ctx hcode hstep hcont

/-- `CpuProfile`-gated pure/branching register-only instruction step in persistent context `ctx`
    preserving an active exclusive reservation (`regsOwnExcl rb → regsOwnExcl rb'`). -/
theorem step_evalPure_excl_cpu_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (hcpu : ctx ⊢ cpuProp (fun c => instrSupportedBy c inst = true))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ R) post)
    (h_not_clrex : (match (generalizing := false) inst with | .barrier _ 2#3 => false | _ => true) = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ R) post := by
  have hraw := ReachesEff.step_pure_instr_raw_eff_inv_cpu (onExit := fun out _ => onExit out)
    (Pcpu := fun c => instrSupportedBy c inst = true)
    halign hdec effStep_erased_all
    (fun s hrun hpc hrb _ _ hfpcr hcpu_s => by
      have heq := evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval) hcpu_s
      have hdit := evalPureInstr?_dit_eq heval s
      dsimp only
      rw [heq]
      simp [hrun, hdit, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
        CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask,
        CpuState.sigPending]
      exact ⟨rfl, rfl, rfl⟩)
    ⟨(fun _ _ _ _ h => by subst h; cases heval),
     (fun _ _ _ _ _ h => by subst h; cases heval),
     (fun _ _ _ _ _ h => by subst h; cases heval),
     (fun _ _ _ _ _ _ h => by subst h; cases heval),
     (fun crm h => by subst h; cases h_not_clrex),
     (fun h => by subst h; cases heval)⟩
    (h_not_dit := by split <;> first | cases heval | rfl)
    (hdet := by unfold isDetPureInst; split <;> first | rfl | cases heval)
    (hnm := by unfold isMovprfxInst; split <;> first | rfl | cases heval)
    (hexclMon := fun s _ hpc hrb _ hfpcr hcpu_s => by
      rw [evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval) hcpu_s]; rfl)
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ cpuProp (fun c => instrSupportedBy c inst = true) ∗ regsOwnExcl rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwnExcl rb') := by
    refine reaches_of_reachesEff_erased_channels ?_
    rw [regsOwnExcl_eq_raw_sep_exclMon, regsOwnExcl_eq_raw_sep_exclMon]
    exact ReachesEff.conseq (Entails.of_eq (by ac_rfl))
      (ReachesEff.frame (exclMonOwn (some true)) hraw)
      (fun _ => Entails.of_eq (by ac_rfl))
  have hdup : (ctx ∗ regsOwnExcl rb ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗ cpuProp (fun c => instrSupportedBy c inst = true) ∗ regsOwnExcl rb) ∗
        (ctx ∗ R)) := by
    have hctx3 : ctx ⊢ ((codeAt pc (leBytes32 word) ∗ cpuProp (fun c => instrSupportedBy c inst = true)) ∗ ctx) :=
      Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_left ctx
          (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode hcpu)))
    exact Entails.trans (sepConj_mono_left (regsOwnExcl rb ∗ R) hctx3) (Entails.of_eq (by ac_rfl))
  refine Reaches.mono_pre hdup (Reaches.bind (Reaches.frame (ctx ∗ R) hstep) fun pc' => ?_)
  refine Reaches.mono_pre (Entails.of_eq (by ac_rfl) :
      ((⌜pc' = nextPc⌝ ∗ regsOwnExcl rb') ∗ (ctx ∗ R)) ⊢ (⌜pc' = nextPc⌝ ∗ (ctx ∗ regsOwnExcl rb' ∗ R))) ?_
  exact Reaches.pure_left fun hpc => by subst hpc; exact hcont

/-- Exact-match non-`LDXR` memory load step in persistent code context `ctx` preserving
    `regsOwnExcl rb → regsOwnExcl rb'`. -/
theorem step_evalMemRead_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr dq bs ∗ R) post)
    (h_not_ldxr : (match (generalizing := false) inst with | .ldxr _ _ _ _ => false | _ => true) = true := by rfl)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo addr dq bs ∗ R) post := by
  have hpre : (ctx ∗ regsOwnExcl rb ∗ ptsTo addr dq bs ∗ R) =
      (ctx ∗ (regsOwnExcl rb ∗ ptsTo addr dq bs) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExcl rb' ∗ ptsTo addr dq bs) ∗ R) =
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr dq bs ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwnExcl rb ∗ ptsTo addr dq bs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwnExcl rb' ∗ ptsTo addr dq bs)) :=
    reaches_of_reachesEff_erased_channels
      (ReachesEff.step_mem_read_excl_eff_va halign hdec effStep_erased_all
        (fun s hrun hpc hrb _ hva _ hcr hrb_bytes hr8 =>
          let h := evalMemRead_sound hsp had hlen hfin hcpu s hrun hpc hrb hva hcr hrb_bytes hr8
          have hdit : (execInstPure inst s).dit = s.dit := by
            rw [evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcr hr8
              (instrSupportedBy_of_baseline hcpu s.cpu)]; rfl
          ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
           h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdit, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
        ⟨(fun _ _ _ _ h => by subst h; cases h_not_ldxr),
         (fun _ _ _ _ _ h => by subst h; simp [evalMemReadAddr?] at had),
         (fun _ _ _ _ _ h => by subst h; simp [evalMemReadAddr?] at had),
         (fun _ _ _ _ _ _ h => by subst h; simp [evalMemReadAddr?] at had),
         (fun _ h => by subst h; simp [evalMemReadAddr?] at had),
         (fun h => by subst h; simp [evalMemReadAddr?] at had)⟩
        (hdet := by unfold isDetPureInst; split <;> first | rfl | exact nomatch had)
        (hnm := by unfold isMovprfxInst; split <;> first | rfl | exact nomatch had)
        (hexclMon := fun s _ hpc hrb hva _ hcr _ hr8 => by
          rw [evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcr hr8
            (instrSupportedBy_of_baseline hcpu s.cpu)]
          cases inst <;> first | rfl | cases h_not_ldxr))
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-- Subslice-at-offset non-`LDXR` memory load step preserving `regsOwnExcl`. -/
theorem step_evalMemRead_slice_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off width : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemReadFinish? pc inst rb (AtomSep.Pure.readSlice fullBs off width) =
      some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo base dq fullBs ∗ R) post)
    (h_not_ldxr : (match (generalizing := false) inst with | .ldxr _ _ _ _ => false | _ => true) = true := by rfl)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo base dq fullBs ∗ R) post := by
  refine assert_pure extract_ptsTo_length_le_atom fun hlen64 => ?_
  subst haddr
  have hsplit := ptsTo_split_slice (base := base) (dq := dq) hbnd hlen64
  have hpre :
      (ctx ∗ regsOwnExcl rb ∗ ptsTo base dq fullBs ∗ R) =
        (ctx ∗ regsOwnExcl rb ∗ ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
          (ptsTo base dq (fullBs.take off) ∗
            ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) := by
    rw [hsplit]; ac_rfl
  have hpost :
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
        (ptsTo base dq (fullBs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) =
        (ctx ∗ regsOwnExcl rb' ∗ ptsTo base dq fullBs ∗ R) := by
    rw [hsplit]; ac_rfl
  rw [hpre]
  refine step_evalMemRead_excl_in_ctx hcode halign hdec hsp had
    (AtomSep.Pure.readSlice_length hbnd) hfin ?_ h_not_ldxr hcpu
  rw [hpost]
  exact hcont

/-- Exact-match memory store over `ptsTo addr .full oldBs` preserving `regsOwnExcl`. -/
theorem step_evalMemWrite_ptsTo_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {oldBs newBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (addr, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr .full newBs ∗ R) post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo addr .full oldBs ∗ R) post := by
  have hpre : (ctx ∗ regsOwnExcl rb ∗ ptsTo addr .full oldBs ∗ R) =
      (ctx ∗ (regsOwnExcl rb ∗ ptsTo addr .full oldBs) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExcl rb' ∗ ptsTo addr .full newBs) ∗ R) =
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr .full newBs ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwnExcl rb ∗ ptsTo addr .full oldBs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwnExcl rb' ∗ ptsTo addr .full newBs)) :=
    reaches_of_reachesEff_erased_channels
      (ReachesEff.step_mem_write_excl_eff_va halign hdec hlen effStep_erased_all
        (fun s hrun hpc hrb _ hva _ hcw =>
          let h := evalMemWrite_sound hsp heval hcpu s hrun hpc hrb hva hcw
          have hdit : (execInstPure inst s).dit = s.dit := by
            rw [evalMemWrite_evalInst_eq hpc hrb hva hsp heval hcw
              (instrSupportedBy_of_baseline hcpu s.cpu)]; rfl
          ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
           h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdit, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
        ⟨(fun _ _ _ _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun _ _ _ _ _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun _ _ _ _ _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun _ _ _ _ _ _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun h => by subst h; simp [evalMemWrite?] at heval)⟩
        (hdet := by unfold isDetPureInst; split <;> first | rfl | exact nomatch heval)
        (hnm := by unfold isMovprfxInst; split <;> first | rfl | exact nomatch heval))
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-- Exact-match memory store into `ptsToUninit addr newBs.length` preserving `regsOwnExcl`. -/
theorem step_evalMemWrite_uninit_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {newBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (addr, newBs, nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr .full newBs ∗ R) post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsToUninit addr newBs.length ∗ R) post := by
  have hpre : (ctx ∗ regsOwnExcl rb ∗ ptsToUninit addr newBs.length ∗ R) =
      (ctx ∗ (regsOwnExcl rb ∗ ptsToUninit addr newBs.length) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExcl rb' ∗ ptsTo addr .full newBs) ∗ R) =
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo addr .full newBs ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwnExcl rb ∗ ptsToUninit addr newBs.length))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwnExcl rb' ∗ ptsTo addr .full newBs)) :=
    reaches_of_reachesEff_erased_channels
      (ReachesEff.step_mem_write_uninit_excl_eff_va halign hdec effStep_erased_all
        (fun s hrun hpc hrb _ hva _ hcw =>
          let h := evalMemWrite_sound hsp heval hcpu s hrun hpc hrb hva hcw
          have hdit : (execInstPure inst s).dit = s.dit := by
            rw [evalMemWrite_evalInst_eq hpc hrb hva hsp heval hcw
              (instrSupportedBy_of_baseline hcpu s.cpu)]; rfl
          ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
           h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdit, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
        ⟨(fun _ _ _ _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun _ _ _ _ _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun _ _ _ _ _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun _ _ _ _ _ _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun _ h => by subst h; simp [evalMemWrite?] at heval),
         (fun h => by subst h; simp [evalMemWrite?] at heval)⟩
        (hdet := by unfold isDetPureInst; split <;> first | rfl | exact nomatch heval)
        (hnm := by unfold isMovprfxInst; split <;> first | rfl | exact nomatch heval))
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-- Subslice-at-offset memory store over `ptsTo base .full fullBs` preserving `regsOwnExcl`. -/
theorem step_evalMemWrite_slice_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {fullBs newBs : List (BitVec 8)}
    {off : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (addr, newBs, nextPc, rb'))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + newBs.length ≤ fullBs.length)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) ∗ R)
      post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo base .full fullBs ∗ R) post := by
  refine assert_pure extract_ptsTo_length_le_atom fun hlen64 => ?_
  subst haddr
  have hsplit := ptsTo_split_slice (base := base) (dq := .full) hbnd hlen64
  have hrecomb := ptsTo_writeSlice_recombine (base := base) (dq := .full) (newBs := newBs)
    hbnd hlen64
  have hpre :
      (ctx ∗ regsOwnExcl rb ∗ ptsTo base .full fullBs ∗ R) =
        (ctx ∗ regsOwnExcl rb ∗
          ptsTo (base + BitVec.ofNat 64 off) .full (AtomSep.Pure.readSlice fullBs off newBs.length) ∗
          (ptsTo base .full (fullBs.take off) ∗
            ptsTo (base + BitVec.ofNat 64 (off + newBs.length)) .full (fullBs.drop (off + newBs.length)) ∗ R)) := by
    rw [hsplit]; ac_rfl
  have hpost :
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
        (ptsTo base .full (fullBs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 (off + newBs.length)) .full (fullBs.drop (off + newBs.length)) ∗ R)) =
        (ctx ∗ regsOwnExcl rb' ∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs off newBs) ∗ R) := by
    rw [← hrecomb]; ac_rfl
  rw [hpre]
  refine step_evalMemWrite_ptsTo_excl_in_ctx hcode halign hdec hsp heval
    (AtomSep.Pure.readSlice_length hbnd) ?_ hcpu
  rw [hpost]
  exact hcont

/-- Subslice-at-offset memory store into `ptsToUninit base totalLen` preserving `regsOwnExcl`. -/
theorem step_evalMemWrite_uninit_slice_excl_in_ctx {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {newBs : List (BitVec 8)} {totalLen off : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (addr, newBs, nextPc, rb'))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + newBs.length ≤ totalLen)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwnExcl rb' ∗
        ptsToUninit base off ∗
        ptsTo addr .full newBs ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + newBs.length)) (totalLen - (off + newBs.length)) ∗ R)
      post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsToUninit base totalLen ∗ R) post := by
  refine assert_pure extract_ptsToUninit_length_le_atom fun hlen64 => ?_
  subst haddr
  have hsplit := ptsToUninit_split_three (base := base) hbnd hlen64
  have hpre :
      (ctx ∗ regsOwnExcl rb ∗ ptsToUninit base totalLen ∗ R) =
        (ctx ∗ regsOwnExcl rb ∗ ptsToUninit (base + BitVec.ofNat 64 off) newBs.length ∗
          (ptsToUninit base off ∗
            ptsToUninit (base + BitVec.ofNat 64 (off + newBs.length)) (totalLen - (off + newBs.length)) ∗ R)) := by
    rw [hsplit]; ac_rfl
  have hpost :
      (ctx ∗ regsOwnExcl rb' ∗ ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
        (ptsToUninit base off ∗
          ptsToUninit (base + BitVec.ofNat 64 (off + newBs.length)) (totalLen - (off + newBs.length)) ∗ R)) =
        (ctx ∗ regsOwnExcl rb' ∗
          ptsToUninit base off ∗
          ptsTo (base + BitVec.ofNat 64 off) .full newBs ∗
          ptsToUninit (base + BitVec.ofNat 64 (off + newBs.length)) (totalLen - (off + newBs.length)) ∗ R) := by
    ac_rfl
  rw [hpre]
  refine step_evalMemWrite_uninit_excl_in_ctx hcode halign hdec hsp heval ?_ hcpu
  rw [hpost]
  exact hcont

/-- Prefix (`off = 0`) store into `ptsToUninit base totalLen` preserving `regsOwnExcl`. -/
theorem step_evalMemWrite_uninit_prefix_excl_in_ctx {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {newBs : List (BitVec 8)} {totalLen : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (addr, newBs, nextPc, rb'))
    (haddr : addr = base)
    (hbnd : newBs.length ≤ totalLen)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwnExcl rb' ∗
        ptsTo base .full newBs ∗
        ptsToUninit (base + BitVec.ofNat 64 newBs.length) (totalLen - newBs.length) ∗ R)
      post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsToUninit base totalLen ∗ R) post := by
  subst haddr
  refine step_evalMemWrite_uninit_slice_excl_in_ctx (off := 0) hcode halign hdec hsp heval
    (by simp) (by omega) ?_ hcpu
  simpa only [Nat.zero_add, ptsToUninit_zero, emp_sepConj] using hcont

/-- Suffix (`off + newBs.length = totalLen`) store into `ptsToUninit base totalLen` preserving
    `regsOwnExcl`. -/
theorem step_evalMemWrite_uninit_suffix_excl_in_ctx {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {newBs : List (BitVec 8)} {totalLen off : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (addr, newBs, nextPc, rb'))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + newBs.length = totalLen)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwnExcl rb' ∗ ptsToUninit base off ∗ ptsTo addr .full newBs ∗ R) post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsToUninit base totalLen ∗ R) post := by
  refine step_evalMemWrite_uninit_slice_excl_in_ctx hcode halign hdec hsp heval haddr (by omega) ?_ hcpu
  simpa only [hbnd, Nat.sub_self, ptsToUninit_zero, emp_sepConj] using hcont

/-- Exact full-buffer store into `ptsToUninit base totalLen` preserving `regsOwnExcl`. -/
theorem step_evalMemWrite_uninit_exact_excl_in_ctx {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {newBs : List (BitVec 8)} {totalLen : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (addr, newBs, nextPc, rb'))
    (haddr : addr = base)
    (hlen : newBs.length = totalLen)
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExcl rb' ∗ ptsTo base .full newBs ∗ R) post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsToUninit base totalLen ∗ R) post := by
  subst haddr; subst hlen
  exact step_evalMemWrite_uninit_excl_in_ctx hcode halign hdec hsp heval hcont hcpu

/-- `MRS Xt, TPIDR_EL0` step in persistent code context `ctx` preserving `regsOwnExcl`. -/
theorem step_mrs_tpidr_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rt : Reg} {rb : MachineRegs} {dq : Dfrac} {tp : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt))
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwnExcl (rb.writeReg64 rt tp) ∗ tpidrOwn dq tp ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ tpidrOwn dq tp ∗ R) post := by
  have hpre : (ctx ∗ regsOwnExcl rb ∗ tpidrOwn dq tp ∗ R) =
      (ctx ∗ (regsOwnExcl rb ∗ tpidrOwn dq tp) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExcl (rb.writeReg64 rt tp) ∗ tpidrOwn dq tp) ∗ R) =
      (ctx ∗ regsOwnExcl (rb.writeReg64 rt tp) ∗ tpidrOwn dq tp ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwnExcl rb ∗ tpidrOwn dq tp))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwnExcl (rb.writeReg64 rt tp) ∗ tpidrOwn dq tp)) :=
    Reaches.conseq (Entails.of_eq (by ac_rfl)) (fun _ => Entails.of_eq (by ac_rfl))
      (step_mrs_tpidr_excl halign hdec)
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-! ### Exact Exclusive Reservation (`regsOwnExclAt`) Stepping Helpers -/

/-- Exact-match `LDXR*` / `LDAXR*` step setting the exact architectural exclusive reservation
    `regsOwn rb → regsOwnExclAt rb' addr sz.bytes` in persistent code context `ctx`. -/
theorem step_evalLdxr_at_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb bs = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' addr sz.bytes ∗ ptsTo addr dq bs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ R) post := by
  have hpos : 0 < bs.length := by
    dsimp only [evalMemReadAddr?] at had
    injection had with hp
    have := congrArg Prod.snd hp
    dsimp only at this; rw [hlen, ← this]; cases sz <;> decide
  have hne : bs ≠ [] := List.ne_nil_of_length_pos hpos
  refine assert_pure
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hne)))) fun hva_addr => ?_
  have hlt : addr.toNat < 2 ^ 48 := by unfold USER_VA_LIMIT at hva_addr; omega
  have hpre : (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo addr dq bs) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExclAt rb' addr sz.bytes ∗ ptsTo addr dq bs) ∗ R) =
      (ctx ∗ regsOwnExclAt rb' addr sz.bytes ∗ ptsTo addr dq bs ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwn rb ∗ ptsTo addr dq bs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwnExclAt rb' addr sz.bytes ∗ ptsTo addr dq bs)) :=
    Reaches.conseq (Entails.of_eq (by ac_rfl)) (fun _ => Entails.of_eq (by ac_rfl))
      (step_ldxr_mem_read_at halign hdec (evalLdxr_at_sound_of_lt_2_48 hsp had hlen hfin hlt))
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-- Subslice-at-offset `LDXR*` / `LDAXR*` step setting the exact exclusive reservation
    `regsOwn rb → regsOwnExclAt rb' addr sz.bytes` in persistent code context `ctx`. -/
theorem step_evalLdxr_slice_at_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off width : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb
      (AtomSep.Pure.readSlice fullBs off width) = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' addr sz.bytes ∗ ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo base dq fullBs ∗ R) post := by
  refine assert_pure extract_ptsTo_length_le_atom fun hlen64 => ?_
  subst haddr
  have hsplit := ptsTo_split_slice (base := base) (dq := dq) hbnd hlen64
  have hpre :
      (ctx ∗ regsOwn rb ∗ ptsTo base dq fullBs ∗ R) =
        (ctx ∗ regsOwn rb ∗
          ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
          (ptsTo base dq (fullBs.take off) ∗
            ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) := by
    rw [hsplit]; ac_rfl
  have hpost :
      (ctx ∗ regsOwnExclAt rb' (base + BitVec.ofNat 64 off) sz.bytes ∗
        ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
        (ptsTo base dq (fullBs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) =
        (ctx ∗ regsOwnExclAt rb' (base + BitVec.ofNat 64 off) sz.bytes ∗ ptsTo base dq fullBs ∗ R) := by
    rw [hsplit]; ac_rfl
  rw [hpre]
  refine step_evalLdxr_at_in_ctx hcode halign hdec hsp had
    (AtomSep.Pure.readSlice_length hbnd) hfin ?_
  rw [hpost]
  exact hcont

/-- `CLREX` step clearing an exact local exclusive reservation (`regsOwnExclAt rb ea sz → regsOwn rb`)
    in persistent code context `ctx`. -/
theorem step_clrex_exclAt_in_ctx {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64} {sz : Nat}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {crm : BitVec 4} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.barrier crm 2#3))
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea sz ∗ R) post :=
  step_code_in_ctx hcode (step_clrex_exclAt halign hdec) hcont

/-- Pure register/branch instruction step preserving an exact local exclusive reservation
    (`regsOwnExclAt rb ea sz → regsOwnExclAt rb' ea sz`) in persistent code context `ctx`. -/
theorem step_evalPure_exclAt_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {sz : Nat} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' ea sz ∗ R) post)
    (h_not_clrex : (match (generalizing := false) inst with | .barrier _ 2#3 => false | _ => true) = true := by rfl)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea sz ∗ R) post := by
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwnExclAt rb ea sz)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwnExclAt rb' ea sz) := by
    refine reaches_of_reachesEff_erased_channels
      (ReachesEff.step_pure_instr_exclAt_eff_inv halign hdec effStep_erased_all
        (fun s hrun hpc hrb _ _ hfpcr => ?_)
        ⟨(fun _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ _ h => by subst h; cases heval),
         (fun crm h => by subst h; cases h_not_clrex),
         (fun h => by subst h; cases heval)⟩
        (hdet := by unfold isDetPureInst; split <;> first | rfl | cases heval)
        (hnm := by unfold isMovprfxInst; split <;> first | rfl | cases heval)
        (hexclMon := fun s _ hpc hrb _ hfpcr => by
          rw [evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval)
            (instrSupportedBy_of_baseline hcpu s.cpu)]; rfl))
    have heq := evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval)
      (instrSupportedBy_of_baseline hcpu s.cpu)
    have hdit := evalPureInstr?_dit_eq heval s
    dsimp only
    rw [heq]
    simp [hrun, hdit, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
      CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask,
      CpuState.sigPending]
    rfl
  exact step_code_in_ctx hcode hstep hcont

/-- `CpuProfile`-gated pure register/branch instruction step preserving an exact local exclusive
    reservation (`regsOwnExclAt rb ea sz → regsOwnExclAt rb' ea sz`) in persistent context `ctx`. -/
theorem step_evalPure_exclAt_cpu_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {sz : Nat} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (hcpu : ctx ⊢ cpuProp (fun c => instrSupportedBy c inst = true))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' ea sz ∗ R) post)
    (h_not_clrex : (match (generalizing := false) inst with | .barrier _ 2#3 => false | _ => true) = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea sz ∗ R) post := by
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ cpuProp (fun c => instrSupportedBy c inst = true) ∗ regsOwnExclAt rb ea sz)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwnExclAt rb' ea sz) := by
    refine reaches_of_reachesEff_erased_channels
      (ReachesEff.step_pure_instr_exclAt_eff_inv_cpu
        (Pcpu := fun c => instrSupportedBy c inst = true)
        halign hdec effStep_erased_all
        (fun s hrun hpc hrb _ _ hfpcr hcpu_s => ?_)
        ⟨(fun _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ h => by subst h; cases heval),
         (fun _ _ _ _ _ _ h => by subst h; cases heval),
         (fun crm h => by subst h; cases h_not_clrex),
         (fun h => by subst h; cases heval)⟩
        (h_not_dit := by split <;> first | cases heval | rfl)
        (hdet := by unfold isDetPureInst; split <;> first | rfl | cases heval)
        (hnm := by unfold isMovprfxInst; split <;> first | rfl | cases heval)
        (hexclMon := fun s _ hpc hrb _ hfpcr hcpu_s => by
          rw [evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval) hcpu_s]; rfl))
    have heq := evalPureInstr?_sound hpc hfpcr (by simpa only [hrb] using heval) hcpu_s
    have hdit := evalPureInstr?_dit_eq heval s
    dsimp only
    rw [heq]
    simp [hrun, hdit, CpuState.brkStart, CpuState.brk, CpuState.physMemAvail, CpuState.fs,
      CpuState.trace, CpuState.sigActions, CpuState.sigAltStack, CpuState.sigMask,
      CpuState.sigPending]
    rfl
  have hdup : (ctx ∗ regsOwnExclAt rb ea sz ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗ cpuProp (fun c => instrSupportedBy c inst = true) ∗ regsOwnExclAt rb ea sz) ∗
        (ctx ∗ R)) := by
    have hctx3 : ctx ⊢ ((codeAt pc (leBytes32 word) ∗ cpuProp (fun c => instrSupportedBy c inst = true)) ∗ ctx) :=
      Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_left ctx
          (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode hcpu)))
    exact Entails.trans (sepConj_mono_left (regsOwnExclAt rb ea sz ∗ R) hctx3) (Entails.of_eq (by ac_rfl))
  refine Reaches.mono_pre hdup (Reaches.bind (Reaches.frame (ctx ∗ R) hstep) fun pc' => ?_)
  refine Reaches.mono_pre (Entails.of_eq (by ac_rfl) :
      ((⌜pc' = nextPc⌝ ∗ regsOwnExclAt rb' ea sz) ∗ (ctx ∗ R)) ⊢ (⌜pc' = nextPc⌝ ∗ (ctx ∗ regsOwnExclAt rb' ea sz ∗ R))) ?_
  exact Reaches.pure_left fun hpc => by subst hpc; exact hcont

/-- Exact-match non-`LDXR` memory load step in persistent code context `ctx` preserving
    `regsOwnExclAt rb ea0 sz0 → regsOwnExclAt rb' ea0 sz0`. -/
theorem step_evalMemRead_exclAt_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc ea0 : BitVec 64}
    {sz0 : Nat} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' ea0 sz0 ∗ ptsTo addr dq bs ∗ R) post)
    (h_not_ldxr : (match (generalizing := false) inst with | .ldxr _ _ _ _ => false | _ => true) = true := by rfl)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea0 sz0 ∗ ptsTo addr dq bs ∗ R) post := by
  have hpre : (ctx ∗ regsOwnExclAt rb ea0 sz0 ∗ ptsTo addr dq bs ∗ R) =
      (ctx ∗ (regsOwnExclAt rb ea0 sz0 ∗ ptsTo addr dq bs) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExclAt rb' ea0 sz0 ∗ ptsTo addr dq bs) ∗ R) =
      (ctx ∗ regsOwnExclAt rb' ea0 sz0 ∗ ptsTo addr dq bs ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwnExclAt rb ea0 sz0 ∗ ptsTo addr dq bs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (regsOwnExclAt rb' ea0 sz0 ∗ ptsTo addr dq bs)) :=
    reaches_of_reachesEff_erased_channels
      (ReachesEff.step_mem_read_exclAt_eff_va halign hdec effStep_erased_all
        (fun s hrun hpc hrb _ hva _ hcr hrb_bytes hr8 =>
          let h := evalMemRead_sound hsp had hlen hfin hcpu s hrun hpc hrb hva hcr hrb_bytes hr8
          have hdit : (execInstPure inst s).dit = s.dit := by
            rw [evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcr hr8
              (instrSupportedBy_of_baseline hcpu s.cpu)]; rfl
          ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
           h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdit, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
        ⟨(fun _ _ _ _ h => by subst h; cases h_not_ldxr),
         (fun _ _ _ _ _ h => by subst h; simp [evalMemReadAddr?] at had),
         (fun _ _ _ _ _ h => by subst h; simp [evalMemReadAddr?] at had),
         (fun _ _ _ _ _ _ h => by subst h; simp [evalMemReadAddr?] at had),
         (fun _ h => by subst h; simp [evalMemReadAddr?] at had),
         (fun h => by subst h; simp [evalMemReadAddr?] at had)⟩
        (hdet := by unfold isDetPureInst; split <;> first | rfl | exact nomatch had)
        (hnm := by unfold isMovprfxInst; split <;> first | rfl | exact nomatch had)
        (hexclMon := fun s _ hpc hrb hva _ hcr _ hr8 => by
          rw [evalMemRead_evalInst_eq hpc hrb hva hsp had hlen hfin hcr hr8
            (instrSupportedBy_of_baseline hcpu s.cpu)]
          cases inst <;> first | rfl | cases h_not_ldxr))
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-- Subslice-at-offset non-`LDXR` memory load step preserving `regsOwnExclAt`. -/
theorem step_evalMemRead_slice_exclAt_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc ea0 : BitVec 64}
    {sz0 : Nat} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off width : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemReadFinish? pc inst rb (AtomSep.Pure.readSlice fullBs off width) = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' ea0 sz0 ∗ ptsTo base dq fullBs ∗ R) post)
    (h_not_ldxr : (match (generalizing := false) inst with | .ldxr _ _ _ _ => false | _ => true) = true := by rfl)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea0 sz0 ∗ ptsTo base dq fullBs ∗ R) post := by
  refine assert_pure extract_ptsTo_length_le_atom fun hlen64 => ?_
  subst haddr
  have hsplit := ptsTo_split_slice (base := base) (dq := dq) hbnd hlen64
  have hpre :
      (ctx ∗ regsOwnExclAt rb ea0 sz0 ∗ ptsTo base dq fullBs ∗ R) =
        (ctx ∗ regsOwnExclAt rb ea0 sz0 ∗
          ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
          (ptsTo base dq (fullBs.take off) ∗
            ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) := by
    rw [hsplit]; ac_rfl
  have hpost :
      (ctx ∗ regsOwnExclAt rb' ea0 sz0 ∗
        ptsTo (base + BitVec.ofNat 64 off) dq (AtomSep.Pure.readSlice fullBs off width) ∗
        (ptsTo base dq (fullBs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 (off + width)) dq (fullBs.drop (off + width)) ∗ R)) =
        (ctx ∗ regsOwnExclAt rb' ea0 sz0 ∗ ptsTo base dq fullBs ∗ R) := by
    rw [hsplit]; ac_rfl
  rw [hpre]
  refine step_evalMemRead_exclAt_in_ctx hcode halign hdec hsp had
    (AtomSep.Pure.readSlice_length hbnd) hfin ?_ h_not_ldxr hcpu
  rw [hpost]
  exact hcont

/-- `MRS Xt, TPIDR_EL0` step in persistent code context `ctx` preserving `regsOwnExclAt`. -/
theorem step_mrs_tpidr_exclAt_in_ctx {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64} {sz : Nat}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rt : Reg} {rb : MachineRegs} {dq : Dfrac} {tp : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt))
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwnExclAt (rb.writeReg64 rt tp) ea sz ∗ tpidrOwn dq tp ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea sz ∗ tpidrOwn dq tp ∗ R) post := by
  have hpre : (ctx ∗ regsOwnExclAt rb ea sz ∗ tpidrOwn dq tp ∗ R) =
      (ctx ∗ (regsOwnExclAt rb ea sz ∗ tpidrOwn dq tp) ∗ R) := by ac_rfl
  have hpost : (ctx ∗ (regsOwnExclAt (rb.writeReg64 rt tp) ea sz ∗ tpidrOwn dq tp) ∗ R) =
      (ctx ∗ regsOwnExclAt (rb.writeReg64 rt tp) ea sz ∗ tpidrOwn dq tp ∗ R) := by ac_rfl
  rw [hpre]
  have hstep : Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwnExclAt rb ea sz ∗ tpidrOwn dq tp))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwnExclAt (rb.writeReg64 rt tp) ea sz ∗ tpidrOwn dq tp)) :=
    Reaches.conseq (Entails.of_eq (by ac_rfl)) (fun _ => Entails.of_eq (by ac_rfl))
      (reaches_of_reachesEff_erased_channels
        (ReachesEff.step_mrs_tpidr_exclAt_eff halign hdec effStep_erased_all (fun _ _ => trivial)))
  refine step_code_in_ctx hcode hstep ?_
  rw [hpost]
  exact hcont

/-- Exact-match `LDXR*` / `LDAXR*` step replacing an active `regsOwnExcl` reservation with
    `regsOwnExclAt rb' addr sz.bytes` in persistent code context `ctx`. -/
theorem step_evalLdxr_at_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb bs = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' addr sz.bytes ∗ ptsTo addr dq bs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo addr dq bs ∗ R) post := by
  refine Reaches.mono_pre (Entails.of_eq (by ac_rfl))
    (Reaches.weaken_regsOwnExcl (R := ctx ∗ ptsTo addr dq bs ∗ R)
      (Reaches.mono_pre (Entails.of_eq (by ac_rfl))
        (step_evalLdxr_at_in_ctx hcode halign hdec hsp had hlen hfin hcont)))

/-- Exact-match `LDXR*` / `LDAXR*` step replacing an active `regsOwnExclAt rb ea0 sz0` reservation
    with `regsOwnExclAt rb' addr sz.bytes` in persistent code context `ctx`. -/
theorem step_evalLdxr_at_exclAt_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc ea0 : BitVec 64}
    {sz0 : Nat} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb bs = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' addr sz.bytes ∗ ptsTo addr dq bs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea0 sz0 ∗ ptsTo addr dq bs ∗ R) post := by
  refine Reaches.mono_pre (Entails.of_eq (by ac_rfl))
    (Reaches.weaken_regsOwnExclAt (R := ctx ∗ ptsTo addr dq bs ∗ R)
      (Reaches.mono_pre (Entails.of_eq (by ac_rfl))
        (step_evalLdxr_at_in_ctx hcode halign hdec hsp had hlen hfin hcont)))

/-- Subslice-at-offset `LDXR*` / `LDAXR*` step replacing `regsOwnExcl` with
    `regsOwnExclAt rb' addr sz.bytes` in persistent code context `ctx`. -/
theorem step_evalLdxr_slice_at_excl_in_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off width : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb
      (AtomSep.Pure.readSlice fullBs off width) = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' addr sz.bytes ∗ ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExcl rb ∗ ptsTo base dq fullBs ∗ R) post := by
  refine Reaches.mono_pre (Entails.of_eq (by ac_rfl))
    (Reaches.weaken_regsOwnExcl (R := ctx ∗ ptsTo base dq fullBs ∗ R)
      (Reaches.mono_pre (Entails.of_eq (by ac_rfl))
        (step_evalLdxr_slice_at_in_ctx hcode halign hdec hsp had haddr hbnd hfin hcont)))

/-- Subslice-at-offset `LDXR*` / `LDAXR*` step replacing `regsOwnExclAt rb ea0 sz0` with
    `regsOwnExclAt rb' addr sz.bytes` in persistent code context `ctx`. -/
theorem step_evalLdxr_slice_at_exclAt_in_ctx {onExit : ProcessOutcome → Prop}
    {pc nextPc ea0 : BitVec 64} {sz0 : Nat} {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {sz : MemWidth} {acq : Bool} {rn rt : Reg}
    {rb rb' : MachineRegs} {base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {off width : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr sz acq rn rt))
    (hsp : checkMemSPAligned (.ldxr sz acq rn rt) rb = true)
    (had : evalMemReadAddr? pc (.ldxr sz acq rn rt) rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + width ≤ fullBs.length)
    (hfin : evalMemReadFinish? pc (.ldxr sz acq rn rt) rb
      (AtomSep.Pure.readSlice fullBs off width) = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwnExclAt rb' addr sz.bytes ∗ ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwnExclAt rb ea0 sz0 ∗ ptsTo base dq fullBs ∗ R) post := by
  refine Reaches.mono_pre (Entails.of_eq (by ac_rfl))
    (Reaches.weaken_regsOwnExclAt (R := ctx ∗ ptsTo base dq fullBs ∗ R)
      (Reaches.mono_pre (Entails.of_eq (by ac_rfl))
        (step_evalLdxr_slice_at_in_ctx hcode halign hdec hsp had haddr hbnd hfin hcont)))

end Reaches

end AtomSep
