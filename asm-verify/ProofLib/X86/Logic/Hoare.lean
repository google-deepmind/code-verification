/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.SepProp

/-!
# x86-64 Instruction-Level Hoare Combinators & `ReachesAt` (`ProofLib.X86.Logic.Hoare`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.X86:Proof`, zero `Iris` imports).
- **Purpose**: Provides ergonomic Hoare rules over sealed `X86.Reaches` and single-exit `ReachesAt`:
  1. Core structural rules (`reaches_refl`, `reaches_frame`, `reaches_conseq`, `reaches_bupd`,
     `reaches_pure_elim`, `reaches_exists_elim`) and sequencing (`bind_at`, `branch_bool`,
     `or_left`).
  2. Persistent-code-context continuation combinators (`step_code_in_ctx`, `step_pure_in_ctx`,
     `step_pure_det_in_ctx`, `step_fault_in_ctx`, `step_mem_fault_in_ctx`, `step_mem_read_in_ctx`,
     `step_mem_write_ptsTo_in_ctx`, `step_mem_write_uninit_in_ctx`,
     `step_mem_read_write_uninit_in_ctx`, `step_mem_read_write_ptsTo_in_ctx`).
  3. Single-exit `ReachesAt` block judgment and combinators.
-/

set_option autoImplicit false

public section

namespace X86

open AtomSep (Dfrac)
open scoped X86.SepNotation

/-! ## 1. Core `Reaches` Structural Rules & Aliases -/

theorem reaches_refl (cfg : RunCfg) (pc : BitVec 64) (P : SepProp) :
    Reaches cfg pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) :=
  Reaches.refl cfg pc P

theorem reaches_frame {cfg : RunCfg} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp} (R : SepProp) (h : Reaches cfg pc P post) :
    Reaches cfg pc (P ∗ R) (fun pc' => post pc' ∗ R) :=
  Reaches.frame R h

theorem reaches_conseq {cfg : RunCfg} {pc : BitVec 64} {P P' : SepProp}
    {post post' : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (hpost : ∀ pc', post' pc' ⊢ post pc') (h : Reaches cfg pc P' post') :
    Reaches cfg pc P post :=
  Reaches.conseq hpre hpost h

theorem reaches_bupd {cfg : RunCfg} {pc : BitVec 64} {P Q : SepProp}
    {post : BitVec 64 → SepProp} (hupd : P ⊢ |==> Q) (h : Reaches cfg pc Q post) :
    Reaches cfg pc P post :=
  Reaches.bupd_left hupd h

theorem reaches_pure_elim {cfg : RunCfg} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    {post : BitVec 64 → SepProp} (h : φ → Reaches cfg pc P post) :
    Reaches cfg pc (⌜φ⌝ ∗ P) post :=
  Reaches.pure_left h

theorem reaches_exists_elim {α : Sort _} {cfg : RunCfg} {pc : BitVec 64}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches cfg pc (Φ x) post) :
    Reaches cfg pc (∃ₛ x, Φ x) post :=
  Reaches.exists_left h

theorem reaches_step_pure {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) :=
  Reaches.step_pure hext hpos hle15 hdec heval hdet hnoHi32

theorem reaches_step_pure_det {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb') :=
  Reaches.step_pure_det hext hpos hle15 hdec heval hdet hnoHi32

theorem reaches_step_pure_cpu {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {c : CpuProfile} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.cpu = c →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        cpuOwn c) :=
  Reaches.step_pure_cpu hext hpos hle15 hdec heval hdet hnoHi32

theorem reaches_step_nondet_hw {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb : X86Regs} {c : CpuProfile} {Ppost : X86Regs → Prop}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnondet : inst.isNondetHw = true := by rfl)
    (hstep : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.cpu = c →
      (∃ s', X86.NondetHwStep inst bs.length s s') ∧
      ∀ s', X86.NondetHwStep inst bs.length s s' →
        s'.rip = nextPc ∧ Ppost (X86Regs.ofState s')) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ regsOwn rbFinal) ∗
        cpuOwn c) :=
  Reaches.step_nondet_hw hext hpos hle15 hdec hnondet hstep

theorem reaches_step_fault {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb : X86Regs} {msg : String} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h_not_svc : inst ≠ .syscall)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      (X86.execInstPure inst bs.length s).state.status = .Exception msg)
    (hfault : cfg.onFault msg) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb) post :=
  Reaches.step_fault hext hpos hle15 hdec h_not_svc heval hfault

theorem reaches_step_mem_read_write_uninit {cfg : RunCfg}
    {pc nextPc readAddr writeAddr : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {q : Dfrac} {readBs bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead readAddr readBs.length = true →
      (∀ (i : Nat) (hi : i < readBs.length), s.mem.read8 (readAddr + BitVec.ofNat 64 i) = readBs[i]'hi) →
      s.mem.canWrite writeAddr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (writeAddr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - writeAddr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsToUninit writeAddr bsNew.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew) :=
  Reaches.step_mem_read_write_uninit hext hpos hle15 hdec heval hdet hnoHi32 hnoLdmxcsr

theorem reaches_step_mem_read_write_ptsTo {cfg : RunCfg}
    {pc nextPc readAddr writeAddr : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {q : Dfrac} {readBs bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead readAddr readBs.length = true →
      (∀ (i : Nat) (hi : i < readBs.length), s.mem.read8 (readAddr + BitVec.ofNat 64 i) = readBs[i]'hi) →
      s.mem.canRead writeAddr bsOld.length = true →
      s.mem.canWrite writeAddr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (writeAddr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - writeAddr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsOld)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew) :=
  Reaches.step_mem_read_write_ptsTo hext hpos hle15 hdec hlenEq heval hdet hnoHi32 hnoLdmxcsr

/-! ## 2. Sequencing, Disjunction, & Context Combinators -/

namespace Reaches

theorem bind_at {cfg : RunCfg} {pc nextPc : BitVec 64} {P Q : SepProp}
    {post : BitVec 64 → SepProp}
    (h1 : Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (h2 : Reaches cfg nextPc Q post) :
    Reaches cfg pc P post :=
  trans h1 fun _ => pure_left fun heq => heq ▸ h2

theorem branch_bool (c : Bool) {cfg : RunCfg} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp}
    (ht : c = true → Reaches cfg pc P post)
    (hf : c = false → Reaches cfg pc P post) :
    Reaches cfg pc P post := by
  cases c
  · exact hf rfl
  · exact ht rfl

theorem or_left {cfg : RunCfg} {pc : BitVec 64} {P1 P2 : SepProp}
    {post : BitVec 64 → SepProp}
    (h1 : Reaches cfg pc P1 post) (h2 : Reaches cfg pc P2 post) :
    Reaches cfg pc (P1 ∨ₛ P2) post := by
  rw [iff_execAt] at h1 h2 ⊢
  exact Entails.trans (Entails.of_eq (sepOr_sepConj_left P1 P2 _)) (sepOr_elim h1 h2)

theorem or_in_ctx {cfg : RunCfg} {pc : BitVec 64} {ctx P1 P2 R : SepProp}
    {post : BitVec 64 → SepProp}
    (h1 : Reaches cfg pc (ctx ∗ P1 ∗ R) post)
    (h2 : Reaches cfg pc (ctx ∗ P2 ∗ R) post) :
    Reaches cfg pc (ctx ∗ (P1 ∨ₛ P2) ∗ R) post := by
  have heq : (ctx ∗ (P1 ∨ₛ P2) ∗ R) = ((P1 ∨ₛ P2) ∗ (ctx ∗ R)) := by sep_perm
  rw [heq, sepOr_sepConj_left]
  refine or_left ?_ ?_
  · exact mono_pre (by sep_perm) h1
  · exact mono_pre (by sep_perm) h2

theorem exists_in_ctx {α : Sort _} {cfg : RunCfg} {pc : BitVec 64} {ctx R : SepProp}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x : α, Reaches cfg pc (ctx ∗ Φ x ∗ R) post) :
    Reaches cfg pc (ctx ∗ (∃ₛ x, Φ x) ∗ R) post := by
  have heq : (ctx ∗ (∃ₛ x, Φ x) ∗ R) = ((∃ₛ x, Φ x) ∗ (ctx ∗ R)) := by sep_perm
  rw [heq, sepExists_sepConj_left]
  exact exists_left fun x => mono_pre (by sep_perm) (h x)

theorem pure_in_ctx {φ : Prop} {cfg : RunCfg} {pc : BitVec 64} {ctx P R : SepProp}
    {post : BitVec 64 → SepProp}
    (h : φ → Reaches cfg pc (ctx ∗ P ∗ R) post) :
    Reaches cfg pc (ctx ∗ (⌜φ⌝ ∗ P) ∗ R) post := by
  have heq : (ctx ∗ (⌜φ⌝ ∗ P) ∗ R) = (⌜φ⌝ ∗ (ctx ∗ P ∗ R)) := by sep_perm
  rw [heq]
  exact pure_left h

theorem bupd_in_ctx {cfg : RunCfg} {pc : BitVec 64} {ctx P Q R : SepProp}
    {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q)
    (hcont : Reaches cfg pc (ctx ∗ Q ∗ R) post) :
    Reaches cfg pc (ctx ∗ P ∗ R) post :=
  bupd_left (bupd_frame_mid hupd) hcont

/-- Generic persistent-code-context sequencing combinator for any single-exit `Reaches` step. -/
theorem step_code_in_ctx {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx P Q R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc bs)
    (hstep : Reaches cfg pc (codeAt pc bs ∗ P) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hcont : Reaches cfg nextPc (ctx ∗ Q ∗ R) post) :
    Reaches cfg pc (ctx ∗ P ∗ R) post := by
  have hpre : (ctx ∗ P ∗ R) = ((codeAt pc bs ∗ P) ∗ (ctx ∗ R)) := by
    conv => lhs; rw [extract_pers_eq hcode]
    sep_perm
  rw [hpre]
  refine trans (frame (ctx ∗ R) hstep) fun pc' => ?_
  have hpost : ((⌜pc' = nextPc⌝ ∗ Q) ∗ (ctx ∗ R)) = (⌜pc' = nextPc⌝ ∗ (ctx ∗ Q ∗ R)) := by
    sep_perm
  rw [hpost]
  exact pure_left fun heq => heq ▸ hcont

/-- Persistent-code-context rule for register-only / branching instructions with `undefGpr`/`undefFlags`. -/
theorem step_pure_in_ctx {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {ug : BitVec 16} {uf : RFlagsMask} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept ug uf rb' rbFinal →
      Reaches cfg nextPc (ctx ∗ regsOwn rbFinal ∗ R) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ R) post :=
  step_code_in_ctx hcode (step_pure hext hpos hle15 hdec heval hdet hnoHi32)
    (exists_in_ctx fun rbFinal => pure_in_ctx fun hagree => hcont rbFinal hagree)

/-- Deterministic persistent-code-context rule (`undefGpr = 0`, `undefFlags = .none`). -/
theorem step_pure_det_in_ctx {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hcont : Reaches cfg nextPc (ctx ∗ regsOwn rb' ∗ R) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ R) post :=
  step_code_in_ctx hcode (step_pure_det hext hpos hle15 hdec heval hdet hnoHi32) hcont

/-- Persistent-code-context continuation rule for register-only / branching instructions whose
    evaluation depends on `cpuOwn c` (extracted from persistent `ctx`). -/
theorem step_pure_cpu_in_ctx {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs} {c : CpuProfile}
    {ug : BitVec 16} {uf : RFlagsMask} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hcpu : ctx ⊢ cpuOwn c)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.cpu = c →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept ug uf rb' rbFinal →
      Reaches cfg nextPc (ctx ∗ regsOwn rbFinal ∗ R) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hpre : (ctx ∗ regsOwn rb ∗ R) = ((codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c) ∗ (ctx ∗ R)) := by
    conv => lhs; rw [extract_pers_eq hcode]
    conv => lhs; rw [show (codeAt pc bs ∗ ctx) ∗ regsOwn rb ∗ R = ctx ∗ codeAt pc bs ∗ regsOwn rb ∗ R by sep_perm]
    conv => lhs; rw [extract_pers_eq hcpu]
    sep_perm
  rw [hpre]
  refine trans (frame (ctx ∗ R) (step_pure_cpu hext hpos hle15 hdec heval hdet hnoHi32)) fun pc' => ?_
  refine mono_pre (by sep_perm : _ ⊢ (⌜pc' = nextPc⌝ ∗ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗ (cpuOwn c ∗ ctx ∗ R)))) ?_
  refine pure_left fun heq => heq ▸ ?_
  rw [sepExists_sepConj_left]
  refine exists_left fun rbFinal => ?_
  refine mono_pre (by sep_perm : _ ⊢ (⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ (ctx ∗ regsOwn rbFinal ∗ R ∗ cpuOwn c))) ?_
  refine pure_left fun hag => ?_
  exact mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_left _ _))) (hcont rbFinal hag)

/-- Persistent-code-context continuation rule for enabled hardware-nondeterministic instructions
    (`CPUID`, `XGETBV`, `RDRAND`, `RDSEED`, `RDTSC`, `RDTSCP`) extracting `codeAt` and `cpuOwn c`
    from persistent `ctx`. -/
theorem step_nondet_hw_in_ctx {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb : X86Regs} {c : CpuProfile}
    {Ppost : X86Regs → Prop} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hcpu : ctx ⊢ cpuOwn c)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnondet : inst.isNondetHw = true := by rfl)
    (hstep : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.cpu = c →
      (∃ s', X86.NondetHwStep inst bs.length s s') ∧
      ∀ s', X86.NondetHwStep inst bs.length s s' →
        s'.rip = nextPc ∧ Ppost (X86Regs.ofState s'))
    (hcont : ∀ rbFinal : X86Regs, Ppost rbFinal →
      Reaches cfg nextPc (ctx ∗ regsOwn rbFinal ∗ R) post) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hpre : (ctx ∗ regsOwn rb ∗ R) = ((codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c) ∗ (ctx ∗ R)) := by
    conv => lhs; rw [extract_pers_eq hcode]
    conv => lhs; rw [show (codeAt pc bs ∗ ctx) ∗ regsOwn rb ∗ R = ctx ∗ codeAt pc bs ∗ regsOwn rb ∗ R by sep_perm]
    conv => lhs; rw [extract_pers_eq hcpu]
    sep_perm
  rw [hpre]
  refine trans (frame (ctx ∗ R) (step_nondet_hw hext hpos hle15 hdec hnondet hstep)) fun pc' => ?_
  refine mono_pre (by sep_perm : _ ⊢ (⌜pc' = nextPc⌝ ∗ ((∃ₛ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ regsOwn rbFinal) ∗ (cpuOwn c ∗ ctx ∗ R)))) ?_
  refine pure_left fun heq => heq ▸ ?_
  rw [sepExists_sepConj_left]
  refine exists_left fun rbFinal => ?_
  refine mono_pre (by sep_perm : _ ⊢ (⌜Ppost rbFinal⌝ ∗ (ctx ∗ regsOwn rbFinal ∗ R ∗ cpuOwn c))) ?_
  refine pure_left fun hp => ?_
  exact mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_left _ _))) (hcont rbFinal hp)

/-- Persistent-code-context rule for architecturally faulting instructions (`#DE`, `#GP`). -/
theorem step_fault_in_ctx {cfg : RunCfg} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb : X86Regs} {msg : String}
    {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h_not_svc : inst ≠ .syscall)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      (X86.execInstPure inst bs.length s).state.status = .Exception msg)
    (hfault : cfg.onFault msg) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hpre : (ctx ∗ regsOwn rb ∗ R) = ((codeAt pc bs ∗ regsOwn rb) ∗ (ctx ∗ R)) := by
    conv => lhs; rw [extract_pers_eq hcode]
    sep_perm
  rw [hpre]
  exact mono_post (fun _ => pure_sepConj_elim_left False.elim)
    (frame (ctx ∗ R) (step_fault (post := fun _ => ⌜False⌝) hext hpos hle15 hdec h_not_svc heval hfault))

/-- Persistent-code-context continuation rule for memory-reading instructions. -/
theorem step_mem_read_in_ctx {cfg : RunCfg} {pc nextPc addr : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {q : Dfrac} {memBs : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept ug uf rb' rbFinal →
      Reaches cfg nextPc (ctx ∗ regsOwn rbFinal ∗ ptsTo addr q memBs ∗ R) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ ptsTo addr q memBs ∗ R) post := by
  have hpre : (ctx ∗ regsOwn rb ∗ ptsTo addr q memBs ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo addr q memBs) ∗ R) := by sep_perm
  rw [hpre]
  refine step_code_in_ctx hcode (step_mem_read hext hpos hle15 hdec heval hdet hnoHi32 hnoLdmxcsr) ?_
  have hmid : (ctx ∗ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      ptsTo addr q memBs) ∗ R) =
      (ctx ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      (ptsTo addr q memBs ∗ R)) := by sep_perm
  rw [hmid]
  exact exists_in_ctx fun rbFinal => pure_in_ctx fun hagree =>
    mono_pre (by sep_perm) (hcont rbFinal hagree)

/-- Persistent-code-context continuation rule for overwriting `ptsTo addr .full bsOld`. -/
theorem step_mem_write_ptsTo_in_ctx {cfg : RunCfg} {pc nextPc addr : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {bsOld bsNew : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept ug uf rb' rbFinal →
      Reaches cfg nextPc (ctx ∗ regsOwn rbFinal ∗ ptsTo addr .full bsNew ∗ R) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ ptsTo addr .full bsOld ∗ R) post := by
  have hpre : (ctx ∗ regsOwn rb ∗ ptsTo addr .full bsOld ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo addr .full bsOld) ∗ R) := by sep_perm
  rw [hpre]
  refine step_code_in_ctx hcode (step_mem_write_ptsTo hext hpos hle15 hdec hlenEq heval hdet hnoHi32 hnoLdmxcsr) ?_
  have hmid : (ctx ∗ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      ptsTo addr .full bsNew) ∗ R) =
      (ctx ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      (ptsTo addr .full bsNew ∗ R)) := by sep_perm
  rw [hmid]
  exact exists_in_ctx fun rbFinal => pure_in_ctx fun hagree =>
    mono_pre (by sep_perm) (hcont rbFinal hagree)

/-- Persistent-code-context continuation rule for initializing `ptsToUninit addr bsNew.length`. -/
theorem step_mem_write_uninit_in_ctx {cfg : RunCfg} {pc nextPc addr : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {bsNew : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept ug uf rb' rbFinal →
      Reaches cfg nextPc (ctx ∗ regsOwn rbFinal ∗ ptsTo addr .full bsNew ∗ R) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr bsNew.length ∗ R) post := by
  have hpre : (ctx ∗ regsOwn rb ∗ ptsToUninit addr bsNew.length ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsToUninit addr bsNew.length) ∗ R) := by sep_perm
  rw [hpre]
  refine step_code_in_ctx hcode (step_mem_write_uninit hext hpos hle15 hdec heval hdet hnoHi32 hnoLdmxcsr) ?_
  have hmid : (ctx ∗ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      ptsTo addr .full bsNew) ∗ R) =
      (ctx ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      (ptsTo addr .full bsNew ∗ R)) := by sep_perm
  rw [hmid]
  exact exists_in_ctx fun rbFinal => pure_in_ctx fun hagree =>
    mono_pre (by sep_perm) (hcont rbFinal hagree)

/-- Persistent-code-context continuation rule for 2-address read + uninit-write instructions. -/
theorem step_mem_read_write_uninit_in_ctx {cfg : RunCfg}
    {pc nextPc readAddr writeAddr : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {q : Dfrac} {readBs bsNew : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead readAddr readBs.length = true →
      (∀ (i : Nat) (hi : i < readBs.length), s.mem.read8 (readAddr + BitVec.ofNat 64 i) = readBs[i]'hi) →
      s.mem.canWrite writeAddr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (writeAddr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - writeAddr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept ug uf rb' rbFinal →
      Reaches cfg nextPc (ctx ∗ regsOwn rbFinal ∗ ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew ∗ R) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsToUninit writeAddr bsNew.length ∗ R) post := by
  have hpre : (ctx ∗ regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsToUninit writeAddr bsNew.length ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsToUninit writeAddr bsNew.length) ∗ R) := by sep_perm
  rw [hpre]
  refine step_code_in_ctx hcode (step_mem_read_write_uninit hext hpos hle15 hdec heval hdet hnoHi32 hnoLdmxcsr) ?_
  have hmid : (ctx ∗ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew) ∗ R) =
      (ctx ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      (ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew ∗ R)) := by sep_perm
  rw [hmid]
  exact exists_in_ctx fun rbFinal => pure_in_ctx fun hagree =>
    mono_pre (by sep_perm) (hcont rbFinal hagree)

/-- Persistent-code-context continuation rule for 2-address read + ptsTo-write instructions. -/
theorem step_mem_read_write_ptsTo_in_ctx {cfg : RunCfg}
    {pc nextPc readAddr writeAddr : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {q : Dfrac} {readBs bsOld bsNew : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hcode : ctx ⊢ codeAt pc bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead readAddr readBs.length = true →
      (∀ (i : Nat) (hi : i < readBs.length), s.mem.read8 (readAddr + BitVec.ofNat 64 i) = readBs[i]'hi) →
      s.mem.canRead writeAddr bsOld.length = true →
      s.mem.canWrite writeAddr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (writeAddr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - writeAddr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hcont : ∀ rbFinal : X86Regs, X86Regs.agreeExcept ug uf rb' rbFinal →
      Reaches cfg nextPc (ctx ∗ regsOwn rbFinal ∗ ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew ∗ R) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (ctx ∗ regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsOld ∗ R) post := by
  have hpre : (ctx ∗ regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsOld ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsOld) ∗ R) := by sep_perm
  rw [hpre]
  refine step_code_in_ctx hcode (step_mem_read_write_ptsTo hext hpos hle15 hdec hlenEq heval hdet hnoHi32 hnoLdmxcsr) ?_
  have hmid : (ctx ∗ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew) ∗ R) =
      (ctx ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
      (ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew ∗ R)) := by sep_perm
  rw [hmid]
  exact exists_in_ctx fun rbFinal => pure_in_ctx fun hagree =>
    mono_pre (by sep_perm) (hcont rbFinal hagree)

end Reaches

/-! ## 3. Single-Exit Block Judgment (`ReachesAt`) -/

/-- Single-exit specialization of `X86.Reaches`: starting at `pc` under `P`, execution reaches
    `nextPc` establishing `Q` (or terminates cleanly / faults per `cfg`). -/
@[expose] def ReachesAt (cfg : RunCfg) (pc nextPc : BitVec 64) (P Q : SepProp) : Prop :=
  Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q)

namespace ReachesAt

theorem refl (cfg : RunCfg) (pc : BitVec 64) (P : SepProp) : ReachesAt cfg pc pc P P :=
  Reaches.refl cfg pc P

theorem trans {cfg : RunCfg} {pc1 pc2 pc3 : BitVec 64} {P Q R : SepProp}
    (h1 : ReachesAt cfg pc1 pc2 P Q) (h2 : ReachesAt cfg pc2 pc3 Q R) :
    ReachesAt cfg pc1 pc3 P R :=
  Reaches.bind_at h1 h2

theorem conseq {cfg : RunCfg} {pc nextPc : BitVec 64} {P P' Q Q' : SepProp}
    (hpre : P ⊢ P') (hpost : Q' ⊢ Q) (h : ReachesAt cfg pc nextPc P' Q') :
    ReachesAt cfg pc nextPc P Q :=
  Reaches.conseq hpre (fun _ => sepConj_mono_right _ hpost) h

theorem frame {cfg : RunCfg} {pc nextPc : BitVec 64} {P Q : SepProp} (R : SepProp)
    (h : ReachesAt cfg pc nextPc P Q) : ReachesAt cfg pc nextPc (P ∗ R) (Q ∗ R) :=
  Reaches.mono_post (fun _ => Entails.of_eq (sepConj_assoc _ _ _)) (Reaches.frame R h)

theorem frame_left {cfg : RunCfg} {pc nextPc : BitVec 64} {P Q : SepProp} (L : SepProp)
    (h : ReachesAt cfg pc nextPc P Q) : ReachesAt cfg pc nextPc (L ∗ P) (L ∗ Q) := by
  rw [sepConj_comm L P, sepConj_comm L Q]; exact frame L h

theorem pure_left {cfg : RunCfg} {pc nextPc : BitVec 64} {φ : Prop} {P Q : SepProp}
    (h : φ → ReachesAt cfg pc nextPc P Q) : ReachesAt cfg pc nextPc (⌜φ⌝ ∗ P) Q :=
  Reaches.pure_left h

theorem exists_left {α : Sort _} {cfg : RunCfg} {pc nextPc : BitVec 64}
    {Φ : α → SepProp} {Q : SepProp} (h : ∀ x, ReachesAt cfg pc nextPc (Φ x) Q) :
    ReachesAt cfg pc nextPc (∃ₛ x, Φ x) Q :=
  Reaches.exists_left h

theorem bupd_left {cfg : RunCfg} {pc nextPc : BitVec 64} {P P' Q : SepProp}
    (hupd : P ⊢ |==> P') (h : ReachesAt cfg pc nextPc P' Q) :
    ReachesAt cfg pc nextPc P Q :=
  Reaches.bupd_left hupd h

end ReachesAt

end X86
