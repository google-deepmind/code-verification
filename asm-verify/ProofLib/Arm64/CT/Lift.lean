/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.CfgCheck
import ProofLib.Arm64.CT.StepSound
import ProofLib.Arm64.CT.LrParam
import ProofLib.Arm64.Effects.SubroutineCt
import ProofLib.Arm64.Core.Model

/-!
# Certified Functional-to-Constant-Time Lifting Metatheorem (`ProofLib.Arm64.CT.Lift`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**: Upgrades any `.erased` functional `StepReaches` / `subroutine_ok_with` proof to
  a full `Specs.Dsl.subroutine_ct_with` / `Specs.Dsl.ComputesCT` theorem via a single `by decide`
  call to `checkCtBytes` (or `checkCtAuto`), with **zero body re-proof** and **zero manual trace
  construction**.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

/-- Post-step abstract state carried by an `InstrEffect`. -/
@[inline, expose] def InstrEffect.nextAbs : InstrEffect → AbsState
  | .fallthrough a | .jump _ a | .condBranch _ a | .ret a => a

/-! ## 1. Code Region Stability (`CodeRegionOk`) -/

/-- A 4-byte-aligned executable word array `ws` mapped `Perm.rx` and I-cache `.synced` at `base`
    in machine state `s`. -/
structure CodeRegionOk (base : BitVec 64) (ws : Array (BitVec 32)) (s : State) : Prop where
  aligned : base.toNat % 4 = 0
  rx_ok   : ∀ (i : Nat), i < ws.size → ∀ k : Nat, k < 4 →
              let a := base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k
              s.mem.perm a = some Perm.rx ∧ s.icache a = .synced
  word_ok : ∀ (i : Nat) (hi : i < ws.size),
              s.mem.read32 (base + BitVec.ofNat 64 (4 * i)) = ws[i]

theorem aligned_slot_mod4 {base : BitVec 64} (halign : base.toNat % 4 = 0) (i : Nat) :
    (base + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem aligned_slot_ne_one {base : BitVec 64} (halign : base.toNat % 4 = 0) (i : Nat) :
    base + BitVec.ofNat 64 (4 * i) ≠ 1#64 := by
  intro heq
  have h1 := congrArg (fun x : BitVec 64 => x.toNat % 4) heq
  rw [aligned_slot_mod4 halign i] at h1
  have h2 : (1#64 : BitVec 64).toNat % 4 = 1 := rfl
  omega

theorem fetchState_one_eq_none (prog : Program) {s : State} (hpc : s.pc = 1#64) :
    prog.fetchState s = none := by
  simp only [CpuProgram.fetchState, CpuProgram.fetchMem, hpc]
  split
  · rfl
  · simp

namespace CodeRegionOk

private theorem add_zero_64 (a : BitVec 64) : a + 0#64 = a := BitVec.add_zero a
private theorem add_one_one_64 (a : BitVec 64) : a + 1#64 + 1#64 = a + 2#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem add_two_one_64 (a : BitVec 64) : a + 2#64 + 1#64 = a + 3#64 := by
  rw [BitVec.add_assoc]; rfl

theorem fetchState_eq {base : BitVec 64} {ws : Array (BitVec 32)} {s : State}
    (hreg : CodeRegionOk base ws s) (prog : Program) {i : Nat} (hi : i < ws.size)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    prog.fetchState s = decode ws[i] := by
  have hmod := aligned_slot_mod4 hreg.aligned i
  have hsync : s.allIcacheSynced (base + BitVec.ofNat 64 (4 * i)) 4 = true := by
    have h0 : s.icache (base + BitVec.ofNat 64 (4 * i)) = .synced := by
      simpa [add_zero_64] using (hreg.rx_ok i hi 0 (by omega)).2
    have h1 : s.icache (base + BitVec.ofNat 64 (4 * i) + 1#64) = .synced :=
      (hreg.rx_ok i hi 1 (by omega)).2
    have h2 : s.icache (base + BitVec.ofNat 64 (4 * i) + 2#64) = .synced :=
      (hreg.rx_ok i hi 2 (by omega)).2
    have h3 : s.icache (base + BitVec.ofNat 64 (4 * i) + 3#64) = .synced :=
      (hreg.rx_ok i hi 3 (by omega)).2
    simp [CpuState.allIcacheSynced, add_one_one_64, add_two_one_64, h0, h1, h2, h3]
  have hexec : s.mem.canExec (base + BitVec.ofNat 64 (4 * i)) 4 = true := by
    have h0 : s.mem.perm (base + BitVec.ofNat 64 (4 * i)) = some Perm.rx := by
      simpa [add_zero_64] using (hreg.rx_ok i hi 0 (by omega)).1
    have h1 : s.mem.perm (base + BitVec.ofNat 64 (4 * i) + 1#64) = some Perm.rx :=
      (hreg.rx_ok i hi 1 (by omega)).1
    have h2 : s.mem.perm (base + BitVec.ofNat 64 (4 * i) + 2#64) = some Perm.rx :=
      (hreg.rx_ok i hi 2 (by omega)).1
    have h3 : s.mem.perm (base + BitVec.ofNat 64 (4 * i) + 3#64) = some Perm.rx :=
      (hreg.rx_ok i hi 3 (by omega)).1
    simp [Mem.canExec, Mem.allPerm, Perm.rx, add_one_one_64, add_two_one_64, h0, h1, h2, h3]
  simp only [CpuProgram.fetchState, CpuProgram.fetchMem, hpc, hsync, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hmod, ne_eq, not_true_eq_false, hexec, hreg.word_ok i hi]

theorem execInstPure {base : BitVec 64} {ws : Array (BitVec 32)} {s : State}
    (hreg : CodeRegionOk base ws s) (inst : Instr) :
    CodeRegionOk base ws (_root_.Arm64.execInstPure inst s) := by
  have hkf := AtomSep.Effects.execInstPure_keepsFrozen inst s
  refine ⟨hreg.aligned, ?_, ?_⟩
  · intro i hi k hk
    have hr := hreg.rx_ok i hi k hk
    have hfr : s.mem.Frozen (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) := by
      simp [Mem.Frozen, hr.1, Perm.rx, Perm.frozen]
    have hcell := hkf (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) hfr
    refine ⟨?_, AtomSep.Effects.execInstPure_icache_synced inst hr.2⟩
    simp only [Mem.perm, hcell]; exact hr.1
  · intro i hi
    have hcell : ∀ k, k < 4 →
        (_root_.Arm64.execInstPure inst s).mem.read8 (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) =
        s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) := by
      intro k hk
      have hr := hreg.rx_ok i hi k hk
      have hfr : s.mem.Frozen (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) := by
        simp [Mem.Frozen, hr.1, Perm.rx, Perm.frozen]
      have hc := hkf (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) hfr
      simp only [Mem.read8, hc]
    have h0 : (_root_.Arm64.execInstPure inst s).mem.read8 (base + BitVec.ofNat 64 (4 * i) + 0#64) =
        s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + 0#64) := hcell 0 (by omega)
    have h1 : (_root_.Arm64.execInstPure inst s).mem.read8 (base + BitVec.ofNat 64 (4 * i) + 1#64) =
        s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + 1#64) := hcell 1 (by omega)
    have h2 : (_root_.Arm64.execInstPure inst s).mem.read8 (base + BitVec.ofNat 64 (4 * i) + 2#64) =
        s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + 2#64) := hcell 2 (by omega)
    have h3 : (_root_.Arm64.execInstPure inst s).mem.read8 (base + BitVec.ofNat 64 (4 * i) + 3#64) =
        s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + 3#64) := hcell 3 (by omega)
    have hword := hreg.word_ok i hi
    simp only [Mem.read32] at hword ⊢
    rw [h0, h1, h2, h3]; exact hword

theorem writeReg64_lr {base : BitVec 64} {ws : Array (BitVec 32)} {s : State}
    (hreg : CodeRegionOk base ws s) (lr : BitVec 64) :
    CodeRegionOk base ws (s.writeReg64 .lr lr) :=
  ⟨hreg.aligned, hreg.rx_ok, hreg.word_ok⟩

/-- Build `CodeRegionOk` from any `codeLoaded` predicate implying `CodeBytesLoaded base bs`. -/
theorem of_codeBytesLoaded {codeLoaded : Memory → Prop} {base : BitVec 64} {bs : List (BitVec 8)}
    {s : State}
    (halign : base.toNat % 4 = 0)
    (hmod4 : bs.length % 4 = 0)
    (himp : ∀ m, codeLoaded m → CodeBytesLoaded base bs m)
    (hcl : codeLoaded s.mem)
    (hic : CodeIcacheSynced codeLoaded s.icache) :
    CodeRegionOk base (bytesToWordList bs).toArray s := by
  have hlen := bytesToWordList_len hmod4
  have hcb := himp s.mem hcl
  refine ⟨halign, ?_, ?_⟩
  · intro i hi k hk
    have hlt : 4 * i + k < bs.length := by
      simp only [List.size_toArray] at hi; omega
    have haddr : base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k =
        base + BitVec.ofNat 64 (4 * i + k) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [haddr]
    refine ⟨(hcb (4 * i + k) hlt).1, hic _ fun m hm => ?_⟩
    have hp := (himp m hm (4 * i + k) hlt).1
    simp [hp, Perm.frozen, Perm.rx]
  · intro i hi
    have hiList : i < (bytesToWordList bs).length := by simpa using hi
    have hget : (bytesToWordList bs)[i]? = some ((bytesToWordList bs).toArray[i]) := by
      simp [List.getElem?_eq_getElem hiList]
    obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, hweq⟩ := bytesToWordList_getElem? hget
    have hlt0 : 4 * i < bs.length := by omega
    have hlt1 : 4 * i + 1 < bs.length := by omega
    have hlt2 : 4 * i + 2 < bs.length := by omega
    have hlt3 : 4 * i + 3 < bs.length := by omega
    have hr0 : s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + 0#64) = b0 := by
      rw [add_zero_64]
      have := (hcb (4 * i) hlt0).2.2
      rw [List.getElem?_eq_getElem hlt0, Option.some.injEq] at h0
      exact this.trans h0
    have hr1 : s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + 1#64) = b1 := by
      have := (hcb (4 * i + 1) hlt1).2.2
      rw [List.getElem?_eq_getElem hlt1, Option.some.injEq] at h1
      rw [show base + BitVec.ofNat 64 (4 * i) + 1#64 = base + BitVec.ofNat 64 (4 * i + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact this.trans h1
    have hr2 : s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + 2#64) = b2 := by
      have := (hcb (4 * i + 2) hlt2).2.2
      rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at h2
      rw [show base + BitVec.ofNat 64 (4 * i) + 2#64 = base + BitVec.ofNat 64 (4 * i + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact this.trans h2
    have hr3 : s.mem.read8 (base + BitVec.ofNat 64 (4 * i) + 3#64) = b3 := by
      have := (hcb (4 * i + 3) hlt3).2.2
      rw [List.getElem?_eq_getElem hlt3, Option.some.injEq] at h3
      rw [show base + BitVec.ofNat 64 (4 * i) + 3#64 = base + BitVec.ofNat 64 (4 * i + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact this.trans h3
    simp only [Mem.read32, hr0, hr1, hr2, hr3]
    exact hweq.symm

end CodeRegionOk

/-! ## 2. Environment Non-SVC Determinism (`EnvNonSvcDet`) -/

/-- `envM` agrees with `Step envM.prog` on every non-`SVC #0` instruction. -/
def EnvNonSvcDet (envM : EnvModel) : Prop :=
  ∀ (o : envM.Oracle) (tr : List Effect) (s s' : State) (inst : Instr),
    envM.prog.fetchState s = some inst → inst ≠ .system false 0#16 →
    (envM.step o tr s s' ↔ Step envM.prog s s')

theorem envNonSvcDet_ofProgram (prog : Program) : EnvNonSvcDet (EnvModel.ofProgram prog) :=
  fun _ _ _ _ _ _ _ => Iff.rfl

theorem envNonSvcDet_noSyscalls : EnvNonSvcDet EnvModel.noSyscalls :=
  envNonSvcDet_ofProgram Program.noSyscalls

theorem envNonSvcDet_linuxAlloc : EnvNonSvcDet EnvModel.linuxAlloc := by
  intro o tr s s' inst hfetch hne
  change Program.alloc.fetchState s = some inst at hfetch
  have his : isAllocSvc Program.alloc s = false := by
    simp only [isAllocSvc, hfetch]
    cases inst with
    | system isBrk imm =>
      cases isBrk
      · by_cases himm : imm = 0#16
        · subst himm; exact absurd rfl hne
        · have hne0 : (imm == 0#16) = false := beq_false_of_ne himm
          change (match some (Instr.system false imm) with
            | some (Instr.system false 0#16) =>
                s.sve.pendingMovprfx.isNone &&
                (s.readReg64 Reg.x8 == SYS_MMAP || s.readReg64 Reg.x8 == SYS_MREMAP)
            | _ => false) = false
          split
          · rename_i heq; injection heq with heq'; injection heq' with _ himm'; exact absurd himm' himm
          · rfl
      · rfl
    | _ => rfl
  simp [EnvModel.linuxAlloc, his]

theorem step_iff_execInstPure {prog : Program} {s s' : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchState s = some inst)
    (hne : inst ≠ .system false 0#16)
    (hmov : s.sve.pendingMovprfx = none)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    Step prog s s' ↔ s' = execInstPure inst s := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ hf _ hex =>
      rw [hfetch] at hf; injection hf with hf; subst hf
      unfold execInst at hex; rw [hmov, hdet] at hex
      exact hex
    | exec_svc _ hf _ _ =>
      rw [hfetch] at hf; injection hf with hf; exact absurd hf hne
    | exec_svc_movprfx _ hf _ =>
      rw [hfetch] at hf; injection hf with hf; exact absurd hf hne
    | halt_unmapped _ hf =>
      rw [hfetch] at hf; cases hf
  · intro heq; subst heq
    exact Step.exec hrun hfetch hne (by unfold execInst; rw [hmov, hdet]; rfl)

/-! ## 3. Certified Execution Trace (`CertRun`) & Sentinel `freshLr = 1#64` Extraction -/

/-- Inductive witness of a certified constant-time execution through `ws` starting at slot `i`
    under invariant `inv[i] = some abs`, ending at `RET .lr` with `exitDitOk`. -/
inductive CertRun (model : LeakageModel) (envM : EnvModel) (base : BitVec 64)
    (ws : Array (BitVec 32)) (inv : Array (Option AbsState))
    (cenv_lr : BitVec 64) :
    Nat → AbsState → State → State → List Effect → Prop where
  | ret {i : Nat} {abs abs' : AbsState} {s : State}
      (hi : i < ws.size) (hinv : inv[i]? = some (some abs))
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (hrun : s.status = .Running)
      (hmov : s.sve.pendingMovprfx = none)
      (hlr : s.readReg64 .lr = cenv_lr)
      (hdec : decode ws[i] = some (.ret .lr))
      (hfetch : envM.prog.fetchState s = some (.ret .lr))
      (hchk : checkInstr model abs (.ret .lr) = some (.ret abs'))
      (hdit : exitDitOk model abs' = true) :
      CertRun model envM base ws inv cenv_lr i abs s (execInstPure (.ret .lr) s)
        (model.stepEffects envM.prog s (execInstPure (.ret .lr) s))
  | step {i j : Nat} {abs invJ : AbsState} {inst : Instr} {eff : InstrEffect}
      {s sf : State} {tr : List Effect}
      (hi : i < ws.size) (hinv : inv[i]? = some (some abs))
      (hpc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (hrun : s.status = .Running)
      (hmov : s.sve.pendingMovprfx = none)
      (hdec : decode (ws[i]'hi) = some inst)
      (hfetch : envM.prog.fetchState s = some inst)
      (hnotRet : match eff with | .ret _ => False | _ => True)
      (hnoLr : noLrTouch inst = true)
      (hchk : checkInstr model abs inst = some eff)
      (hrun' : (execInstPure inst s).status = .Running)
      (hj : j < ws.size) (hinvJ : inv[j]? = some (some invJ))
      (hpc' : (execInstPure inst s).pc = base + BitVec.ofNat 64 (4 * j))
      (hle : eff.nextAbs.le invJ = true)
      (hrest : CertRun model envM base ws inv cenv_lr j invJ (execInstPure inst s) sf tr) :
      CertRun model envM base ws inv cenv_lr i abs s sf
        (model.stepEffects envM.prog s (execInstPure inst s) ++ tr)

private theorem done_of_stepReaches_at_one {prog : Program} {done : State → Prop} {s : State}
    (hd : StepReaches prog done s)
    (hpc : s.pc = 1#64)
    (hnoHalt : ∀ st, st.status = .Halted → ¬ done st) :
    done s := by
  cases hd with
  | here hdone => exact hdone
  | step hrun _ hnext =>
    have hf := fetchState_one_eq_none prog hpc
    have hd2 := hnext { s with status := .Halted } (Step.halt_unmapped hrun hf)
    cases hd2 with
    | here hdone => exact absurd hdone (hnoHalt _ rfl)
    | step hrun' _ _ => cases hrun'

private theorem checkInstr_ne_svc {model : LeakageModel} {abs : AbsState} {inst : Instr}
    {eff : InstrEffect} (hchk : checkInstr model abs inst = some eff) :
    inst ≠ .system false 0#16 := by
  intro heq; subst heq; simp [checkInstr] at hchk

private theorem checkInstr_execInstCore_det {model : LeakageModel} {abs : AbsState} {inst : Instr}
    {eff : InstrEffect} (hchk : checkInstr model abs inst = some eff) (s : State) :
    execInstCore inst s = .det (execInstPure inst s) := by
  cases inst with
  | sve _ => simp [checkInstr] at hchk
  | _ => rfl

private theorem checkInstr_not_movprfx {model : LeakageModel} {abs : AbsState} {inst : Instr}
    {eff : InstrEffect} (hchk : checkInstr model abs inst = some eff) :
    inst.isMovprfx = false := by
  cases inst with
  | sve _ => simp [checkInstr] at hchk
  | _ => rfl

private theorem lowEqv_self {cenv_lr : BitVec 64} {abs : AbsState} {s : State}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hdit : ∀ b, abs.ditKnown = some b → s.dit = b)
    (hlr : abs.lrOrig = true → s.readReg64 .lr = cenv_lr) :
    LowEqv cenv_lr cenv_lr abs s s :=
  { run₁ := hrun, run₂ := hrun, pc_eq := rfl, dit_eq := rfl, dit_known := hdit,
    tpidr_eq := rfl, excl_eq := rfl, fpcr_eq := rfl, fpsr_eq := rfl,
    cpu_eq := rfl, va₁ := hva, va₂ := hva,
    sp_eq := fun _ => rfl, nzcv_eq := fun _ => rfl,
    lr_orig := fun h => ⟨hlr h, hlr h⟩,
    gpr_eq := fun _ _ _ => rfl, vreg_eq := fun _ _ => rfl }

private theorem lr_preserved_of_noLrTouch {inst : Instr} (hnoLr : noLrTouch inst = true)
    {s : State} {lr : BitVec 64} (hlr : s.readReg64 .lr = lr) :
    (execInstPure inst s).readReg64 .lr = lr := by
  have hsame : s.writeReg64 .lr lr = s := by
    cases s with
    | mk regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [CpuState.writeReg64, show (30#5 == 31#5) = false by decide,
        Bool.false_eq_true, ↓reduceIte, CpuState.mk.injEq, and_true]
      cases regs with
      | mk f =>
        simp only [RegFile.write, RegFile.mk.injEq]
        funext j; by_cases hj30 : j = 30#5
        · subst hj30; simpa [CpuState.readReg64, Reg.lr, RegFile.read] using hlr.symm
        · simp [hj30]
  have h2 := execInstPure_writeReg64_lr hnoLr s lr
  rw [hsame] at h2
  rw [h2]
  simp [CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]

/-- Extract a concrete `CertRun` starting from `s` (with `s.readReg64 .lr = cenv_lr`) by
    inducing on an `.erased` `StepReaches` derivation from `s.writeReg64 .lr 1#64`. -/
theorem certRun_of_stepReaches {model : LeakageModel} {envM : EnvModel} {prog_e : Program}
    {base : BitVec 64} {ws : Array (BitVec 32)} {inv : Array (Option AbsState)}
    {entryIdx : Nat} {entryAbs : AbsState} {cenv_lr : BitVec 64}
    {done : State → Prop}
    (hinvOk : checkCtInv model ws entryIdx entryAbs inv = true)
    (hdonePc : ∀ st, done st → st.pc = 1#64 ∧ st.status = .Running)
    (hnoHalt : ∀ st, st.status = .Halted → ¬ done st) :
    ∀ {sf_in : State},
      StepReaches prog_e done sf_in →
      ∀ {i : Nat} {abs : AbsState} {s : State},
        sf_in = s.writeReg64 .lr 1#64 →
        i < ws.size → inv[i]? = some (some abs) →
        s.pc = base + BitVec.ofNat 64 (4 * i) →
        s.status = .Running →
        s.sve.pendingMovprfx = none →
        UserVaMapped s.mem →
        (∀ b, abs.ditKnown = some b → s.dit = b) →
        s.readReg64 .lr = cenv_lr →
        CodeRegionOk base ws s →
        ∃ sf tr,
          CertRun model envM base ws inv cenv_lr i abs s sf tr ∧
          sf.pc = cenv_lr ∧ sf.status = .Running ∧ sf.readReg64 .lr = cenv_lr ∧
          done ((sf.setPC 1#64).writeReg64 .lr 1#64) := by
  obtain ⟨hsz, _, _, _, hslots⟩ := checkCtInv_spec hinvOk
  intro sf_in hd
  induction hd with
  | here hdone =>
    intro i abs s heq _ _ hpc _ _ _ _ _ hreg
    have hpc1 := (hdonePc _ hdone).1
    rw [heq] at hpc1
    have hpcEq : (s.writeReg64 .lr 1#64).pc = s.pc := rfl
    rw [hpcEq, hpc] at hpc1
    exact absurd hpc1 (aligned_slot_ne_one hreg.aligned i)
  | step _ _ hnext ih =>
    intro i abs s heq hi hinv hpc hrun hmov hva hdit hlr hreg
    have hslot := hslots i abs hi hinv
    simp only [checkSlot, Array.getElem?_eq_getElem hi] at hslot
    cases hdec : decode ws[i] with
    | none => rw [hdec] at hslot; cases hslot
    | some inst =>
      rw [hdec] at hslot; dsimp only at hslot
      cases hchk : checkInstr model abs inst with
      | none => rw [hchk] at hslot; cases hslot
      | some eff =>
        rw [hchk] at hslot; dsimp only at hslot
        have hneSvc := checkInstr_ne_svc hchk
        have hdet_e := checkInstr_execInstCore_det hchk (s.writeReg64 .lr 1#64)
        have hmov' : (execInstPure inst s).sve.pendingMovprfx = none :=
          AtomSep.execInstPure_pendingMovprfx_none inst hmov (checkInstr_not_movprfx hchk)
        have hfetch_e : prog_e.fetchState (s.writeReg64 .lr 1#64) = some inst :=
          ((hreg.writeReg64_lr 1#64).fetchState_eq prog_e hi (show (s.writeReg64 .lr 1#64).pc = _ from hpc)).trans hdec
        have hfetch_m : envM.prog.fetchState s = some inst :=
          (hreg.fetchState_eq envM.prog hi hpc).trans hdec
        have hstep_in : Step prog_e (s.writeReg64 .lr 1#64) (execInstPure inst (s.writeReg64 .lr 1#64)) :=
          Step.exec hrun hfetch_e hneSvc (by
            unfold execInst
            have hmov_lr : (s.writeReg64 .lr 1#64).sve.pendingMovprfx = none := hmov
            rw [hmov_lr, hdet_e]; rfl)
        have hnext_inst := hnext (execInstPure inst (s.writeReg64 .lr 1#64)) (by rw [heq]; exact hstep_in)
        have hself : LowEqv cenv_lr cenv_lr abs s s := lowEqv_self hrun hva hdit (fun _ => hlr)
        cases eff with
        | ret abs' =>
          simp only [Bool.and_eq_true] at hslot
          have hinstRet : inst = .ret .lr := by
            have h1 := hslot.1; split at h1
            · rfl
            · cases h1
          subst hinstRet
          have hexec_fresh := execInstPure_ret_lr s 1#64
          rw [hexec_fresh] at hnext_inst
          have hdoneRet := done_of_stepReaches_at_one hnext_inst rfl hnoHalt
          have hexec_real : execInstPure (.ret .lr) s = s.setPC cenv_lr := by
            simp [execInstPure, hlr]
          refine ⟨execInstPure (.ret .lr) s, _,
            CertRun.ret hi hinv hpc hrun hmov hlr hdec hfetch_m hchk hslot.2, ?_, ?_, ?_, ?_⟩
          · rw [hexec_real]; rfl
          · rw [hexec_real]; exact hrun
          · rw [hexec_real]; exact hlr
          · rw [hexec_real]; exact hdoneRet
        | fallthrough abs' =>
          simp only [Bool.and_eq_true] at hslot
          obtain ⟨hnoLr, hedge⟩ := hslot
          obtain ⟨invJ, hj', hinvJ, hle⟩ := checkEdge_spec hedge
          have hj : i + 1 < ws.size := by omega
          have hcomm := execInstPure_writeReg64_lr hnoLr s 1#64
          have hrun' : (execInstPure inst s).status = .Running := by
            cases hnext_inst with
            | here hdone => have := (hdonePc _ hdone).2; rw [hcomm] at this; exact this
            | step hrunF _ _ => rw [hcomm] at hrunF; exact hrunF
          have hstepOk := checkInstr_sound hself hfetch_m hfetch_m hrun' hrun' hchk
          obtain ⟨_, _, _, _, hpcS, hlo'⟩ := hstepOk
          have hpc' : (execInstPure inst s).pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
            rw [hpcS, hpc, fallthrough_pc_eq]
          have hlr' : (execInstPure inst s).readReg64 .lr = cenv_lr :=
            lr_preserved_of_noLrTouch hnoLr hlr
          have hloW := hlo'.weaken hle
          obtain ⟨sf, tr, hcert, hsfPc, hsfRun, hsfLr, hdone⟩ :=
            ih (execInstPure inst (s.writeReg64 .lr 1#64)) (by rw [heq]; exact hstep_in)
              hcomm hj hinvJ hpc' hrun' hmov' hloW.va₁ hloW.dit_known hlr' (hreg.execInstPure inst)
          exact ⟨sf, _, CertRun.step hi hinv hpc hrun hmov hdec hfetch_m trivial hnoLr hchk hrun' hj hinvJ
            hpc' hle hcert, hsfPc, hsfRun, hsfLr, hdone⟩
        | jump off abs' =>
          simp only [Bool.and_eq_true] at hslot
          obtain ⟨hnoLr, htar⟩ := hslot
          cases ht : targetIdx? ws.size i off with
          | none => rw [ht] at htar; cases htar
          | some j =>
            rw [ht] at htar
            obtain ⟨hj, hpcT⟩ := targetIdx?_sound ht base
            obtain ⟨invJ, _, hinvJ, hle⟩ := checkEdge_spec htar
            have hcomm := execInstPure_writeReg64_lr hnoLr s 1#64
            have hrun' : (execInstPure inst s).status = .Running := by
              cases hnext_inst with
              | here hdone => have := (hdonePc _ hdone).2; rw [hcomm] at this; exact this
              | step hrunF _ _ => rw [hcomm] at hrunF; exact hrunF
            have hstepOk := checkInstr_sound hself hfetch_m hfetch_m hrun' hrun' hchk
            obtain ⟨_, _, _, _, hpcS, hlo'⟩ := hstepOk
            have hpc' : (execInstPure inst s).pc = base + BitVec.ofNat 64 (4 * j) := by
              rw [hpcS, hpc, hpcT]
            have hlr' : (execInstPure inst s).readReg64 .lr = cenv_lr :=
              lr_preserved_of_noLrTouch hnoLr hlr
            have hloW := hlo'.weaken hle
            obtain ⟨sf, tr, hcert, hsfPc, hsfRun, hsfLr, hdone⟩ :=
              ih (execInstPure inst (s.writeReg64 .lr 1#64)) (by rw [heq]; exact hstep_in)
                hcomm hj hinvJ hpc' hrun' hmov' hloW.va₁ hloW.dit_known hlr' (hreg.execInstPure inst)
            exact ⟨sf, _, CertRun.step hi hinv hpc hrun hmov hdec hfetch_m trivial hnoLr hchk hrun' hj hinvJ
              hpc' hle hcert, hsfPc, hsfRun, hsfLr, hdone⟩
        | condBranch off abs' =>
          simp only [Bool.and_eq_true] at hslot
          obtain ⟨⟨hnoLr, hedgeFall⟩, htar⟩ := hslot
          cases ht : targetIdx? ws.size i off with
          | none => rw [ht] at htar; cases htar
          | some j =>
            rw [ht] at htar
            obtain ⟨hj, hpcT⟩ := targetIdx?_sound ht base
            obtain ⟨invF, hfall', hinvF, hleF⟩ := checkEdge_spec hedgeFall
            obtain ⟨invJ, _, hinvJ, hleJ⟩ := checkEdge_spec htar
            have hfall : i + 1 < ws.size := by omega
            have hcomm := execInstPure_writeReg64_lr hnoLr s 1#64
            have hrun' : (execInstPure inst s).status = .Running := by
              cases hnext_inst with
              | here hdone => have := (hdonePc _ hdone).2; rw [hcomm] at this; exact this
              | step hrunF _ _ => rw [hcomm] at hrunF; exact hrunF
            have hstepOk := checkInstr_sound hself hfetch_m hfetch_m hrun' hrun' hchk
            obtain ⟨_, _, _, _, hpcS, hlo'⟩ := hstepOk
            have hlr' : (execInstPure inst s).readReg64 .lr = cenv_lr :=
              lr_preserved_of_noLrTouch hnoLr hlr
            rcases hpcS with hbranch | hnofall
            · have hpc' : (execInstPure inst s).pc = base + BitVec.ofNat 64 (4 * j) := by
                rw [hbranch, hpc, hpcT]
              have hloW := hlo'.weaken hleJ
              obtain ⟨sf, tr, hcert, hsfPc, hsfRun, hsfLr, hdone⟩ :=
                ih (execInstPure inst (s.writeReg64 .lr 1#64)) (by rw [heq]; exact hstep_in)
                  hcomm hj hinvJ hpc' hrun' hmov' hloW.va₁ hloW.dit_known hlr' (hreg.execInstPure inst)
              exact ⟨sf, _, CertRun.step hi hinv hpc hrun hmov hdec hfetch_m trivial hnoLr hchk hrun' hj hinvJ
                hpc' hleJ hcert, hsfPc, hsfRun, hsfLr, hdone⟩
            · have hpc' : (execInstPure inst s).pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
                rw [hnofall, hpc, fallthrough_pc_eq]
              have hloW := hlo'.weaken hleF
              obtain ⟨sf, tr, hcert, hsfPc, hsfRun, hsfLr, hdone⟩ :=
                ih (execInstPure inst (s.writeReg64 .lr 1#64)) (by rw [heq]; exact hstep_in)
                  hcomm hfall hinvF hpc' hrun' hmov' hloW.va₁ hloW.dit_known hlr' (hreg.execInstPure inst)
              exact ⟨sf, _, CertRun.step hi hinv hpc hrun hmov hdec hfetch_m trivial hnoLr hchk hrun' hfall hinvF
                hpc' hleF hcert, hsfPc, hsfRun, hsfLr, hdone⟩

/-! ## 4. Lockstep Constant-Time Simulation (`certRun_lockstep`) -/

private theorem ctTrace?_append_isSome {a b : List Effect}
    (ha : (ctTrace? a).isSome = true) (hb : (ctTrace? b).isSome = true) :
    (ctTrace? (a ++ b)).isSome = true := by
  induction a with
  | nil => exact hb
  | cons e rest ih =>
    simp only [List.cons_append, ctTrace?, List.mapM_cons] at ha ⊢
    cases hce : ctEffect? e with
    | none => simp [hce] at ha
    | some e' =>
      cases hcr : rest.mapM ctEffect? with
      | none => simp [hce, hcr] at ha
      | some r' =>
        have hih := ih (by simp [ctTrace?, hcr])
        rcases Option.isSome_iff_exists.mp hih with ⟨ab', hab'⟩
        unfold ctTrace? at hab'
        simp [hab']

private theorem exitDitOk_sound {model : LeakageModel} {abs : AbsState}
    {s0 sf₁ sf₂ : State} (hditEq : sf₁.dit = sf₂.dit)
    (hditKnown : ∀ b, abs.ditKnown = some b → sf₁.dit = b)
    (hok : exitDitOk model abs = true) :
    model.Exit s0 sf₂ := by
  cases model with
  | classicCt => trivial
  | armFeatDit dit =>
    simp only [exitDitOk, beq_iff_eq] at hok
    have h2 : sf₂.dit = true := hditEq.symm.trans (hditKnown true hok)
    cases dit <;> simp [LeakageModel.Exit, DitPolicy.Exit, h2]
  | armFeatDitPlusFmov dit =>
    simp only [exitDitOk, beq_iff_eq] at hok
    have h2 : sf₂.dit = true := hditEq.symm.trans (hditKnown true hok)
    cases dit <;> simp [LeakageModel.Exit, DitPolicy.Exit, h2]

private theorem certRun_slot_eq {base : BitVec 64} {n i₁ i₂ : Nat}
    (h1 : i₁ < n) (h2 : i₂ < n) (hn : n < 2 ^ 60)
    (heq : base + BitVec.ofNat 64 (4 * i₁) = base + BitVec.ofNat 64 (4 * i₂)) :
    i₁ = i₂ := by
  have hsub := congrArg (fun x => x - base) heq
  have hc : ∀ a : BitVec 64, (base + a) - base = a := fun a => by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [hc] at hsub
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  have hl1 : 4 * i₁ < 2 ^ 64 := by omega
  have hl2 : 4 * i₂ < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hnat
  omega

/-- Lockstep constant-time simulation: any two certified runs starting from `LowEqv`-related states
    at the same slot `i` emit identical traces `tr₁ = tr₂` with zero `.varTime`, identical
    `ExitEnv`, `model.Exit`, and build a `ModelStepReaches` derivation for `s₂`. -/
theorem certRun_lockstep {model : LeakageModel} {envM : EnvModel} {oracle : envM.Oracle}
    {base : BitVec 64} {ws : Array (BitVec 32)} {inv : Array (Option AbsState)}
    {cenv_lr : BitVec 64} {s0₂ : State}
    (henv : EnvNonSvcDet envM)
    (hn : ws.size < 2 ^ 60)
    {i : Nat} {abs : AbsState} {s₁ s₂ sf₁ sf₂ : State} {tr₁ tr₂ : List Effect}
    (h1 : CertRun model envM base ws inv cenv_lr i abs s₁ sf₁ tr₁)
    (h2 : CertRun model envM base ws inv cenv_lr i abs s₂ sf₂ tr₂)
    (hlo : LowEqv cenv_lr cenv_lr abs s₁ s₂) :
    ∀ (pref : List Effect),
      tr₁ = tr₂ ∧
      (ctTrace? tr₁).isSome = true ∧
      ExitEnv.ofState sf₁ = ExitEnv.ofState sf₂ ∧
      sf₂.status = .Running ∧
      model.Exit s0₂ sf₂ ∧
      ModelStepReaches model envM oracle (fun sf tr => sf = sf₂ ∧ tr = pref ++ tr₁) s₂ pref := by
  induction h1 generalizing s₂ sf₂ tr₂ with
  | @ret i abs abs' s₁ hi hinv hpc₁ hrun₁ _ hlr₁ hdec₁ hfetch₁ hchk₁ hdit₁ =>
    intro pref
    cases h2 with
    | @ret _ _ abs2' _ _ hinv₂ hpc₂ hrun₂ hmov₂ hlr₂ hdec₂ hfetch₂ hchk₂ hdit₂ =>
      have hrun'₁ : (execInstPure (.ret .lr) s₁).status = .Running := hrun₁
      have hrun'₂ : (execInstPure (.ret .lr) s₂).status = .Running := hrun₂
      have hok := checkInstr_sound hlo hfetch₁ hfetch₂ hrun'₁ hrun'₂ hchk₁
      obtain ⟨hneSvc, _, hvt, hstepEq, _, _, hditEq, hditKnown, htpidrEq, hexclEq, hfpcrEq, hfpsrEq⟩ := hok
      have hEq : model.stepEffects envM.prog s₁ (execInstPure (.ret .lr) s₁) =
          model.stepEffects envM.prog s₂ (execInstPure (.ret .lr) s₂) := hstepEq rfl
      have hexitEnv : ExitEnv.ofState (execInstPure (.ret .lr) s₁) =
          ExitEnv.ofState (execInstPure (.ret .lr) s₂) := by
        simp [ExitEnv.ofState, htpidrEq, hditEq, hexclEq, hfpcrEq, hfpsrEq]
      have hstep₂ : envM.step oracle pref s₂ (execInstPure (.ret .lr) s₂) :=
        (henv oracle pref s₂ _ (.ret .lr) hfetch₂ hneSvc).mpr
          (Step.exec hrun₂ hfetch₂ hneSvc (by unfold execInst; rw [hmov₂]; rfl))
      refine ⟨hEq, hvt, hexitEnv, hrun'₂, exitDitOk_sound hditEq hditKnown hdit₁, ?_⟩
      refine ModelStepReaches.step hrun₂ ⟨_, hstep₂⟩ fun s₂' hs₂' => ?_
      have hs₂'Eq : s₂' = execInstPure (.ret .lr) s₂ :=
        (step_iff_execInstPure hrun₂ hfetch₂ hneSvc hmov₂).mp
          ((henv oracle pref s₂ s₂' (.ret .lr) hfetch₂ hneSvc).mp hs₂')
      subst hs₂'Eq
      exact ModelStepReaches.here ⟨rfl, by rw [hEq]⟩
    | @step _ _ _ _ inst₂ eff₂ _ _ _ _ _ _ _ _ hdec₂ _ hnotRet₂ _ hchk₂ _ _ _ _ _ _ =>
      rw [hdec₁] at hdec₂; injection hdec₂ with hinstEq; subst hinstEq
      rw [hchk₁] at hchk₂; injection hchk₂ with heffEq; subst heffEq
      exact False.elim hnotRet₂
  | @step i j₁ abs invJ₁ inst₁ eff₁ s₁ sf₁ tr₁ hi hinv hpc₁ hrun₁ _ hdec₁ hfetch₁ hnotRet₁ hnoLr₁
      hchk₁ hrun'₁ hj₁ hinvJ₁ hpc'₁ hle₁ hrest₁ ih =>
    intro pref
    cases h2 with
    | @ret _ _ abs2' _ _ _ _ _ _ _ hdec₂ _ hchk₂ _ =>
      rw [hdec₁] at hdec₂; injection hdec₂ with hinstEq; subst hinstEq
      rw [hchk₁] at hchk₂; injection hchk₂ with heffEq; subst heffEq
      exact False.elim hnotRet₁
    | @step _ j₂ _ invJ₂ inst₂ eff₂ _ _ tr₂ _ _ hpc₂ hrun₂ hmov₂ hdec₂ hfetch₂ _ _ hchk₂ hrun'₂ hj₂
        hinvJ₂ hpc'₂ hle₂ hrest₂ =>
      rw [hdec₁] at hdec₂; injection hdec₂ with hinstEq; subst hinstEq
      rw [hchk₁] at hchk₂; injection hchk₂ with heffEq; subst heffEq
      have hok := checkInstr_sound hlo hfetch₁ hfetch₂ hrun'₁ hrun'₂ hchk₁
      obtain ⟨hneSvc, _, hvtStep, hstepEq, hpost⟩ := hok
      have hloNext : LowEqv cenv_lr cenv_lr eff₁.nextAbs
          (execInstPure inst₁ s₁) (execInstPure inst₁ s₂) := by
        cases eff₁ with
        | ret _ => exact False.elim hnotRet₁
        | fallthrough _ => exact hpost.2
        | jump _ _ => exact hpost.2
        | condBranch _ _ => exact hpost.2
      have hpcNextEq : (execInstPure inst₁ s₁).pc = (execInstPure inst₁ s₂).pc := hloNext.pc_eq
      have hjEq : j₁ = j₂ := certRun_slot_eq hj₁ hj₂ hn (by rw [← hpc'₁, ← hpc'₂, hpcNextEq])
      subst hjEq
      have hinvEq : invJ₁ = invJ₂ := by
        rw [hinvJ₁] at hinvJ₂; exact Option.some.inj (Option.some.inj hinvJ₂)
      subst hinvEq
      have hloW : LowEqv cenv_lr cenv_lr invJ₁ (execInstPure inst₁ s₁) (execInstPure inst₁ s₂) :=
        hloNext.weaken hle₁
      have hEqStep : model.stepEffects envM.prog s₁ (execInstPure inst₁ s₁) =
          model.stepEffects envM.prog s₂ (execInstPure inst₁ s₂) := hstepEq rfl
      obtain ⟨htrEq, hvtRest, hexitEnv, hsfRun, hmodelExit, hmsr⟩ :=
        ih hrest₂ hloW (pref ++ model.stepEffects envM.prog s₁ (execInstPure inst₁ s₁))
      have hdet₂ := checkInstr_execInstCore_det hchk₁ s₂
      have hstep₂ : envM.step oracle pref s₂ (execInstPure inst₁ s₂) :=
        (henv oracle pref s₂ _ inst₁ hfetch₂ hneSvc).mpr
          (Step.exec hrun₂ hfetch₂ hneSvc (by unfold execInst; rw [hmov₂, hdet₂]; rfl))
      refine ⟨by rw [hEqStep, htrEq], ctTrace?_append_isSome hvtStep hvtRest,
        hexitEnv, hsfRun, hmodelExit, ?_⟩
      refine ModelStepReaches.step hrun₂ ⟨_, hstep₂⟩ fun s₂' hs₂' => ?_
      have hs₂'Eq : s₂' = execInstPure inst₁ s₂ :=
        (step_iff_execInstPure hrun₂ hfetch₂ hneSvc hmov₂ hdet₂).mp
          ((henv oracle pref s₂ s₂' inst₁ hfetch₂ hneSvc).mp hs₂')
      subst hs₂'Eq
      rw [← hEqStep]
      simpa [List.append_assoc] using hmsr

/-! ## 5. `SubroutineOutcomeWith` Transfer Across Sentinel `LR = 1#64` -/

private theorem callingConv_transfer {abi : AbiPolicy} {s0 sf : State} {lr : BitVec 64}
    (hcc : CallingConventionPreservedWith abi (s0.writeReg64 .lr lr) ((sf.setPC lr).writeReg64 .lr lr)) :
    CallingConventionPreservedWith abi s0 sf := by
  have hread : ∀ (st : State) (r : Reg), (r != .lr) = true →
      (st.writeReg64 .lr lr).readReg64 r = st.readReg64 r :=
    fun st r hr => readReg64_writeReg64_lr hr st lr
  obtain ⟨⟨hsp, hcs⟩, ⟨hx18, htpidr⟩⟩ := hcc
  refine ⟨⟨hsp, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [CalleeSavedPreserved, calleeSavedVRegs,
      hread _ (.gpr 19#5) rfl, hread _ (.gpr 20#5) rfl, hread _ (.gpr 21#5) rfl,
      hread _ (.gpr 22#5) rfl, hread _ (.gpr 23#5) rfl, hread _ (.gpr 24#5) rfl,
      hread _ (.gpr 25#5) rfl, hread _ (.gpr 26#5) rfl, hread _ (.gpr 27#5) rfl,
      hread _ (.gpr 28#5) rfl, hread _ Reg.fp rfl] at hcs
    exact hcs
  · cases hx : abi.x18 with
    | callerClobbered => trivial
    | reserved =>
      simp only [X18Policy.Preserved, hx, hread _ (.gpr 18#5) rfl] at hx18 ⊢
      exact hx18
  · cases ht : abi.tpidr with
    | unconstrained => trivial
    | preserved =>
      simp only [TpidrPolicy.Preserved, ht] at htpidr ⊢
      exact htpidr

theorem subroutineOutcomeWith_of_freshLr {α : Type} {abi : AbiPolicy} {spec : Spec α}
    {x : α} {R : SepProp} {s0 sf : State}
    (hout : SubroutineOutcomeWith abi spec x R (s0.writeReg64 .lr 1#64) ((sf.setPC 1#64).writeReg64 .lr 1#64))
    (hsfPc : sf.pc = s0.readReg64 .lr)
    (hsfRun : sf.status = .Running)
    (hpost : spec.post x (s0.writeReg64 .lr 1#64) ((sf.setPC 1#64).writeReg64 .lr 1#64) = spec.post x s0 sf) :
    SubroutineOutcomeWith abi spec x R s0 sf := by
  rcases hout with ⟨hret, hcc, hmem⟩ | ⟨hp, _⟩ | ⟨_, he, _⟩ | ⟨ho, _⟩
  · left
    refine ⟨⟨hsfPc, hret.2.1, hsfRun⟩, callingConv_transfer hcc, ?_⟩
    rw [← hpost]; exact hmem
  · have hst : ((sf.setPC 1#64).writeReg64 .lr 1#64).status = .Running := hsfRun
    rw [hst] at hp; cases hp
  · have hst : ((sf.setPC 1#64).writeReg64 .lr 1#64).status = .Running := hsfRun
    rw [hst] at he; cases he
  · have hst : ((sf.setPC 1#64).writeReg64 .lr 1#64).status = .Running := hsfRun
    rw [hst] at ho; cases ho

private theorem subroutineOutcomeWith_not_halted {α : Type} {abi : AbiPolicy} {spec : Spec α}
    {x : α} {R : SepProp} {s0 sf : State}
    (hhalt : sf.status = .Halted) :
    ¬ SubroutineOutcomeWith abi spec x R s0 sf := by
  intro hout
  rcases hout with ⟨hret, _, _⟩ | ⟨hp, _⟩ | ⟨_, he, _⟩ | ⟨ho, _⟩
  · unfold Returned at hret; rw [hhalt] at hret; cases hret.2.2
  · rw [hhalt] at hp; cases hp
  · rw [hhalt] at he; cases he
  · rw [hhalt] at ho; cases ho

private theorem subroutineOutcomeWith_pc_status_of_noFault {α : Type} {abi : AbiPolicy} {spec : Spec α}
    {x : α} {R : SepProp} {s0 sf : State}
    (hnoPanic : ∀ s0' sf', spec.onPanic x s0' sf' = Specs.Dsl.SepProp.pure False)
    (hnoExit : ∀ c s0' sf', spec.onExit x c s0' sf' = Specs.Dsl.SepProp.pure False)
    (hnoOom : ∀ s0' sf', spec.onOom x s0' sf' = Specs.Dsl.SepProp.pure False)
    (hout : SubroutineOutcomeWith abi spec x R s0 sf) :
    sf.pc = s0.readReg64 .lr ∧ sf.status = .Running := by
  rcases hout with ⟨hret, _, _⟩ | ⟨_, hmem⟩ | ⟨c, _, hmem⟩ | ⟨_, hmem⟩
  · exact ⟨hret.1, hret.2.2⟩
  · rw [hnoPanic] at hmem
    rcases hmem with ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩; exact False.elim hf
  · rw [hnoExit] at hmem
    rcases hmem with ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩; exact False.elim hf
  · rw [hnoOom] at hmem
    rcases hmem with ⟨_, ⟨_, _, _, _, ⟨_, hf⟩, _⟩, _⟩; exact False.elim hf

/-! ## 6. Master Functional-to-Constant-Time Lifting Metatheorems -/

/-- Monotonicity helper for `ModelStepReaches`. -/
private theorem modelStepReaches_mono {model : LeakageModel} {envM : EnvModel}
    {oracle : envM.Oracle} {P Q : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : ModelStepReaches model envM oracle P s tr)
    (himp : ∀ sf tr', P sf tr' → Q sf tr') :
    ModelStepReaches model envM oracle Q s tr := by
  induction h with
  | here hp => exact ModelStepReaches.here (himp _ _ hp)
  | step hrun hprog _ ih => exact ModelStepReaches.step hrun hprog fun s' hs' => ih s' hs'

/-- Master ISA-level functional-to-constant-time lifting metatheorem.

    Given:
    - a single `by decide` certificate `checkCtBytes model bs entryIdx entryAbs = true`,
    - an existing `.erased` functional proof `hErased : subroutine_ok_with abi prog_e codeLoaded entry_pc spec entryInv`,
    - proof that `entryAbs` holds across any two entry states for the same public input `(cenv, envPub, loc, p)`,
    - and trivial `LR`-independence of `spec.pre`, `spec.post`, and `entryInv`,

    produces a full `Specs.Dsl.subroutine_ct_with` judgment with **zero body re-proof** and
    **zero manual trace construction**. -/
theorem subroutine_ct_with_of_erased_ct_lift
    {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} {abi : AbiPolicy} {prog_e : Program}
    {codeLoaded : Memory → Prop} {base entry_pc : BitVec 64}
    {bs : List (BitVec 8)} {entryIdx : Nat} {entryAbs : AbsState}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (hchk : checkCtBytes model bs entryIdx entryAbs = true)
    (halign : base.toNat % 4 = 0)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, codeLoaded m → CodeBytesLoaded base bs m)
    (henv : EnvNonSvcDet envM)
    (hnoPanic : ∀ x s0 sf, spec.onPanic x s0 sf = Specs.Dsl.SepProp.pure False)
    (hnoExit : ∀ x c s0 sf, spec.onExit x c s0 sf = Specs.Dsl.SepProp.pure False)
    (hnoOom : ∀ x s0 sf, spec.onOom x s0 sf = Specs.Dsl.SepProp.pure False)
    (hEntryInvLr : ∀ s0, entryInv s0 → entryInv (s0.writeReg64 .lr 1#64))
    (hPreLr : ∀ x s0, spec.pre x (s0.writeReg64 .lr 1#64) = spec.pre x s0)
    (hPostLr : ∀ x s0 sf, spec.post x (s0.writeReg64 .lr 1#64) ((sf.setPC 1#64).writeReg64 .lr 1#64) =
        spec.post x s0 sf)
    (hLowEntry : ∀ cenv envPub loc p (s₁ s₂ : Sec p) R₁ R₂ s0₁ s0₂,
        validLayout cenv.sp loc p →
        CtEntryOk model codeLoaded entry_pc entryInv cenv s0₁ →
        CtEntryOk model codeLoaded entry_pc entryInv cenv s0₂ →
        envM.pubState s0₁ = envPub → envM.pubState s0₂ = envPub →
        (s0₁.mem ⊨ spec.pre (loc, ⟨p, s₁⟩) s0₁ ∗ R₁) →
        (s0₂.mem ⊨ spec.pre (loc, ⟨p, s₂⟩) s0₂ ∗ R₂) →
        LowEqv cenv.lr cenv.lr entryAbs s0₁ s0₂)
    (hErased : subroutine_ok_with abi prog_e codeLoaded entry_pc spec entryInv) :
    subroutine_ct_with model envM abi codeLoaded entry_pc validLayout spec entryInv := by
  simp only [checkCtBytes, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hmod4, hauto⟩ := hchk
  obtain ⟨inv, hinvOk⟩ := checkCtAuto_sound hauto
  obtain ⟨hsz, hn, hentryLt, ⟨abs0, hinv0, hle0⟩, _⟩ := checkCtInv_spec hinvOk
  intro oracle _horacle cenv envPub loc p hvl
  by_cases hex : ∃ (s : Sec p) (R : SepProp) (s0 : State),
      CtEntryOk model codeLoaded entry_pc entryInv cenv s0 ∧
      envM.pubState s0 = envPub ∧
      (s0.mem ⊨ spec.pre (loc, ⟨p, s⟩) s0 ∗ R)
  · rcases hex with ⟨s_ref, R_ref, s0_ref, hct_ref, hpub_ref, hpre_ref⟩
    have hreg_ref : CodeRegionOk base (bytesToWordList bs).toArray s0_ref :=
      CodeRegionOk.of_codeBytesLoaded halign hmod4 hcode hct_ref.2.2.2.2.1 hct_ref.2.2.2.2.2
    have hlo_ref_self : LowEqv cenv.lr cenv.lr entryAbs s0_ref s0_ref :=
      hLowEntry cenv envPub loc p s_ref s_ref R_ref R_ref s0_ref s0_ref
        hvl hct_ref hct_ref hpub_ref hpub_ref hpre_ref hpre_ref
    have hlo_ref0 : LowEqv cenv.lr cenv.lr abs0 s0_ref s0_ref := hlo_ref_self.weaken hle0
    have haapcs_ref : AapcsEntry (s0_ref.writeReg64 .lr 1#64) entry_pc :=
      ⟨hct_ref.1.1, hct_ref.1.2.1, hct_ref.1.2.2⟩
    have hd_ref : StepReaches prog_e
        (SubroutineOutcomeWith abi spec (loc, ⟨p, s_ref⟩) R_ref (s0_ref.writeReg64 .lr 1#64))
        (s0_ref.writeReg64 .lr 1#64) :=
      hErased (loc, ⟨p, s_ref⟩) R_ref (s0_ref.writeReg64 .lr 1#64) haapcs_ref
        (hEntryInvLr s0_ref hct_ref.2.2.2.1) hct_ref.2.2.2.2.1 hct_ref.2.2.2.2.2
        (by rw [hPreLr]; exact hpre_ref)
    have hlr_ref : s0_ref.readReg64 .lr = cenv.lr := by
      have := congrArg CallEnv.lr hct_ref.2.1; exact this
    obtain ⟨sf_ref, tr_ref, hcert_ref, _, _, _, _⟩ :=
      certRun_of_stepReaches (envM := envM) hinvOk
        (fun st hst => by
          have := subroutineOutcomeWith_pc_status_of_noFault
            (hnoPanic _) (hnoExit _) (hnoOom _) hst
          simpa [CpuState.readReg64, CpuState.writeReg64, Reg.lr, RegFile.read, RegFile.write] using this)
        (fun st hst => subroutineOutcomeWith_not_halted hst)
        hd_ref rfl hentryLt hinv0 (hct_ref.1.1.trans hentryPc) hct_ref.1.2.1
        hct_ref.1.2.2.2 hlo_ref0.va₁ hlo_ref0.dit_known hlr_ref hreg_ref
    obtain ⟨_, hvt_ref, _, _, _, _⟩ :=
      certRun_lockstep (oracle := oracle) (s0₂ := s0_ref) henv hn hcert_ref hcert_ref hlo_ref0 []
    rcases Option.isSome_iff_exists.mp hvt_ref with ⟨trace, htrace⟩
    refine ⟨trace, ExitEnv.ofState sf_ref, .Running, ?_⟩
    intro s R s0 hct hpub hpre
    have hreg : CodeRegionOk base (bytesToWordList bs).toArray s0 :=
      CodeRegionOk.of_codeBytesLoaded halign hmod4 hcode hct.2.2.2.2.1 hct.2.2.2.2.2
    have hlo_entry : LowEqv cenv.lr cenv.lr entryAbs s0_ref s0 :=
      hLowEntry cenv envPub loc p s_ref s R_ref R s0_ref s0
        hvl hct_ref hct hpub_ref hpub hpre_ref hpre
    have hlo0 : LowEqv cenv.lr cenv.lr abs0 s0_ref s0 := hlo_entry.weaken hle0
    have haapcs : AapcsEntry (s0.writeReg64 .lr 1#64) entry_pc :=
      ⟨hct.1.1, hct.1.2.1, hct.1.2.2⟩
    have hd : StepReaches prog_e
        (SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R (s0.writeReg64 .lr 1#64))
        (s0.writeReg64 .lr 1#64) :=
      hErased (loc, ⟨p, s⟩) R (s0.writeReg64 .lr 1#64) haapcs
        (hEntryInvLr s0 hct.2.2.2.1) hct.2.2.2.2.1 hct.2.2.2.2.2
        (by rw [hPreLr]; exact hpre)
    have hlr : s0.readReg64 .lr = cenv.lr := by
      have := congrArg CallEnv.lr hct.2.1; exact this
    have hdit0 : ∀ b, abs0.ditKnown = some b → s0.dit = b := fun b hb =>
      hlo0.dit_eq.symm.trans (hlo0.dit_known b hb)
    obtain ⟨sf, tr, hcert, hsfPc, hsfRun, _, hout_fresh⟩ :=
      certRun_of_stepReaches (envM := envM) hinvOk
        (fun st hst => by
          have := subroutineOutcomeWith_pc_status_of_noFault
            (hnoPanic _) (hnoExit _) (hnoOom _) hst
          simpa [CpuState.readReg64, CpuState.writeReg64, Reg.lr, RegFile.read, RegFile.write] using this)
        (fun st hst => subroutineOutcomeWith_not_halted hst)
        hd rfl hentryLt hinv0 (hct.1.1.trans hentryPc) hct.1.2.1 hct.1.2.2.2 hlo0.va₂ hdit0 hlr hreg
    obtain ⟨_, _, hexitEnv, _, hmodelExit, hmsr⟩ :=
      certRun_lockstep (oracle := oracle) (s0₂ := s0) henv hn hcert_ref hcert hlo0 []
    have hout : SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf :=
      subroutineOutcomeWith_of_freshLr hout_fresh (hsfPc.trans hlr.symm) hsfRun (hPostLr _ _ _)
    exact modelStepReaches_mono hmsr fun sf' tr' ⟨hsfEq, htrEq⟩ => by
      subst hsfEq; simp only [List.nil_append] at htrEq; subst htrEq
      exact ⟨hout, hsfRun, fun _ => ⟨hmodelExit, hexitEnv.symm⟩, htrace⟩
  · -- Vacuous fiber: no entry state exists for `(cenv, envPub, loc, p)`
    refine ⟨[], ⟨0#64, false, [], 0#32, 0#32⟩, .Running, fun s R s0 hct hpub hpre =>
      False.elim (hex ⟨s, R, s0, hct, hpub, hpre⟩)⟩

/-- One-call `Specs.Dsl.ComputesCT` lifter from `TotalOnSecrets` + `subroutine_ok_with` +
    `checkCtBytes ... = true`. -/
theorem computesCt_of_subroutine_ok_with
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} {abi : AbiPolicy} {prog_e : Program}
    {codeLoaded : Memory → Prop} {base entry_pc : BitVec 64}
    {bs : List (BitVec 8)} {entryIdx : Nat} {entryAbs : AbsState}
    {f : (p : Pub) → Sec p → Out p}
    {enc : FnEncoding Layout Pub Sec Out}
    {entryInv : State → Prop}
    (htot : enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv)
    (hchk : checkCtBytes model bs entryIdx entryAbs = true)
    (halign : base.toNat % 4 = 0)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, codeLoaded m → CodeBytesLoaded base bs m)
    (henv : EnvNonSvcDet envM)
    (hEntryInvLr : ∀ s0, entryInv s0 → entryInv (s0.writeReg64 .lr 1#64))
    (hPreLr : ∀ loc p (s : Sec p) s0,
        enc.pre loc p s (s0.writeReg64 .lr 1#64) = enc.pre loc p s s0)
    (hPostLr : ∀ loc p (s : Sec p) s0 sf,
        enc.post loc p s (f p s) (s0.writeReg64 .lr 1#64) ((sf.setPC 1#64).writeReg64 .lr 1#64) =
          enc.post loc p s (f p s) s0 sf)
    (hLowEntry : ∀ cenv envPub loc p (s₁ s₂ : Sec p) R₁ R₂ s0₁ s0₂,
        enc.validLayout cenv.sp loc p →
        CtEntryOk model codeLoaded entry_pc entryInv cenv s0₁ →
        CtEntryOk model codeLoaded entry_pc entryInv cenv s0₂ →
        envM.pubState s0₁ = envPub → envM.pubState s0₂ = envPub →
        (s0₁.mem ⊨ enc.pre loc p s₁ s0₁ ∗ R₁) →
        (s0₂.mem ⊨ enc.pre loc p s₂ s0₂ ∗ R₂) →
        LowEqv cenv.lr cenv.lr entryAbs s0₁ s0₂)
    (hErased : subroutine_ok_with abi prog_e codeLoaded entry_pc (enc.toSpec f) entryInv) :
    ComputesCT model envM codeLoaded entry_pc f enc abi entryInv :=
  ⟨htot, subroutine_ct_with_of_erased_ct_lift hchk halign hentryPc hcode henv
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    hEntryInvLr (fun x s0 => hPreLr x.1 x.2.1 x.2.2 s0)
    (fun x s0 sf => hPostLr x.1 x.2.1 x.2.2 s0 sf) hLowEntry hErased⟩

end ProofLib.Arm64.CT

end

