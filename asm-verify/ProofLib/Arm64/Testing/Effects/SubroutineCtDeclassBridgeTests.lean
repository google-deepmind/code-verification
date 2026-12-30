/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Effects.SubroutineCtDeclass
public import ProofLib.Arm64.Testing.Effects.SubroutineCtTests

/-!
# Compositional Bridge Tests for `ProofLib.Effects.SubroutineCtDeclass`

Verifies the 0-TCB compositional declassification proof library across single-cut, multi-cut,
`EnvModel.linuxAlloc`, multi-buffer framing, and fail-closed boundary guards:
1. **Positive `.branch` cut (`tagCheck_computesCTDeclass_branch`):** proves `ComputesCTDeclass`
   (under `.armFeatDit .callerEnabled` and `.noSyscalls`) for a multi-instruction tag-check and
   conditional cleanup subroutine (`EOR; CBZ; MOVZ/RET | MOV/RET`) using
   `computesCTDeclass_of_single_branch` / `subroutine_ct_declass_single_branch`.
2. **Positive `.value` cut (`seedLookup_computesCTDeclass_value`):** proves `ComputesCTDeclass`
   (under `.armFeatDit .callerEnabled` and `.noSyscalls`) for a stack-allocating subroutine that
   derives an 8-byte public seed into BOTH a stack buffer (`[SP, SP + 8)`) and GPR `X3`, then
   performs a seed-indexed byte load (`LDRB`) and conditional branch (`TBZ`) while combining with
   a separate non-declassified secret in `X2`, using `computesCTDeclass_of_single_value`,
   `mem_writeBytes_memRegion_frame`, and `spliceCopies?_preserves_memRegion_sepProp`.
3. **Positive two-cut composition (`twoCut_computesCTDeclass`):** proves `ComputesCTDeclass` for
   a variable-length two-cut subroutine (`.branch` cut followed on the non-matching path by an
   intermediate non-cut step and a `.value` cut) using `subroutine_ct_declass_of_phases`,
   `DeclassReaches.branchCut`, `DeclassReaches.bind_avoiding`, and `DeclassReaches.valueCut`.
4. **Positive `EnvModel.linuxAlloc` Phase-2 composition (`tagCheck_computesCTDeclass_linuxAlloc`):**
   proves a standalone `∀ o', o'.Valid → ...` Phase-2 reachability theorem from `[]` and composes
   it into `ComputesCTDeclass ... .linuxAlloc` via `phase2_linuxAlloc_adapter` and
   `AllocOracle.shift_valid`, instantiated against `linuxAlloc_valid_nonempty` alongside the
   `AllocOracle.shift_*` and `ctEffect?_idem` / `ctHistory_*` laws.
5. **Multi-buffer framing & negative/boundary guards:** proves compositional two-buffer + GPR
   framing via `spliceCopies?_cons_eq_some`, `ByteLoc.writeAt?_pointsToBytes_frame`,
   `sepProp_sepConj_{comm,assoc}`, `spliceCopies?_append`, and `spliceCopies?_pointsToBytes_update`;
   verifies both `checkCopies` and `spliceCopies?` (including partial multi-copy failure) fail
   closed on `LR`, `SP`/`XZR`, width overflow, non-RW/lazy memory, byte mismatch, and empty/OOB
   slices; verifies `SplicePreserves` and `ByteLoc.read?_write?_eq`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.SubroutineCtDeclassBridge

open Arm64 Arm64.Process Specs.Dsl AtomSep.Effects
open scoped Specs.Dsl

/-! ## 1. Shared Concrete Assembly & Memory Helpers -/

private def mkRxMem (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  ⟨fun a =>
    let off := (a - base).toNat
    match bs[off]? with
    | some b => some (some (Perm.rx, VmMeta.defaultMeta), b)
    | none => none⟩

private theorem mkRxMem_loaded (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length < 2 ^ 64) :
    CodeBytesLoaded base bs (mkRxMem base bs) := by
  intro i hi
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have : base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hget : bs[(base + BitVec.ofNat 64 i - base).toNat]? = some (bs[i]'hi) := by
    rw [hsub, List.getElem?_eq_getElem hi]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mkRxMem, Mem.perm, hget]
  · simp only [mkRxMem, AsmCore.Mem.isLazyFree, hget, VmMeta.defaultMeta]
  · simp only [mkRxMem, Mem.read8, hget]

private theorem mkRxMem_userVa (base : BitVec 64) (bs : List (BitVec 8))
    (hbound : base.toNat + bs.length ≤ USER_VA_LIMIT) :
    UserVaMapped (mkRxMem base bs) := by
  intro a hmap
  simp only [mkRxMem, Mem.perm] at hmap
  cases hget : bs[(a - base).toNat]? with
  | none => rw [hget] at hmap; cases hmap
  | some _ =>
    have hlt : (a - base).toNat < bs.length := by
      by_cases h : (a - base).toNat < bs.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hsub : (a - base).toNat = (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 := by
      simp [BitVec.toNat_sub]
    have hbase : base.toNat < 2 ^ 64 := base.isLt
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega

private def mkRxRwMem (codeBase : BitVec 64) (code : List (BitVec 8))
    (rwBase : BitVec 64) (rwLen : Nat) : Memory :=
  ⟨fun a =>
    if InRegion rwBase rwLen a then
      some (some (Perm.rw, VmMeta.defaultMeta), 0#8)
    else
      let off := (a - codeBase).toNat
      match code[off]? with
      | some b => some (some (Perm.rx, VmMeta.defaultMeta), b)
      | none => none⟩

private theorem mkRxRwMem_loaded (codeBase : BitVec 64) (code : List (BitVec 8))
    (rwBase : BitVec 64) (rwLen : Nat)
    (hlen : code.length < 2 ^ 64)
    (hdisj : ∀ i < code.length, ¬ InRegion rwBase rwLen (codeBase + BitVec.ofNat 64 i)) :
    CodeBytesLoaded codeBase code (mkRxRwMem codeBase code rwBase rwLen) := by
  intro i hi
  have hout := hdisj i hi
  have hsub : (codeBase + BitVec.ofNat 64 i - codeBase).toNat = i := by
    have : codeBase + BitVec.ofNat 64 i - codeBase = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hget : code[(codeBase + BitVec.ofNat 64 i - codeBase).toNat]? = some (code[i]'hi) := by
    rw [hsub, List.getElem?_eq_getElem hi]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mkRxRwMem, Mem.perm, hout, ↓reduceIte, hget]
  · simp only [mkRxRwMem, AsmCore.Mem.isLazyFree, hout, ↓reduceIte, hget, VmMeta.defaultMeta]
  · simp only [mkRxRwMem, Mem.read8, hout, ↓reduceIte, hget]

private theorem mkRxRwMem_userVa (codeBase : BitVec 64) (code : List (BitVec 8))
    (rwBase : BitVec 64) (rwLen : Nat)
    (hcBound : codeBase.toNat + code.length ≤ USER_VA_LIMIT)
    (hrBound : rwBase.toNat + rwLen ≤ USER_VA_LIMIT) :
    UserVaMapped (mkRxRwMem codeBase code rwBase rwLen) := by
  intro a hmap
  by_cases hin : InRegion rwBase rwLen a
  · simp only [InRegion] at hin
    have hsub : (a - rwBase).toNat = (2 ^ 64 - rwBase.toNat + a.toNat) % 2 ^ 64 := by
      simp [BitVec.toNat_sub]
    have hbase : rwBase.toNat < 2 ^ 64 := rwBase.isLt
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega
  · simp only [mkRxRwMem, Mem.perm, hin, ↓reduceIte] at hmap
    cases hget : code[(a - codeBase).toNat]? with
    | none => rw [hget] at hmap; cases hmap
    | some _ =>
      have hlt : (a - codeBase).toNat < code.length := by
        by_cases h : (a - codeBase).toNat < code.length
        · exact h
        · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
      have hsub : (a - codeBase).toNat = (2 ^ 64 - codeBase.toNat + a.toNat) % 2 ^ 64 := by
        simp [BitVec.toNat_sub]
      have hbase : codeBase.toNat < 2 ^ 64 := codeBase.isLt
      have ha : a.toNat < 2 ^ 64 := a.isLt
      have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
      omega

private theorem mkRxRwMem_memRegion (codeBase : BitVec 64) (code : List (BitVec 8))
    (rwBase : BitVec 64) (rwLen : Nat) :
    mkRxRwMem codeBase code rwBase rwLen ⊨ memRegion rwBase rwLen ∗ emp := by
  let m0 : Mem Unit := ⟨fun _ => some (some (Perm.rw, ()), 0#8)⟩
  refine ⟨regionHeap rwBase rwLen m0,
    ⟨regionHeap rwBase rwLen m0, Heap.empty, ?_, ?_, ⟨m0, rfl⟩, rfl⟩, ?_, ?_⟩
  · refine ⟨fun _ => .inr (.inl rfl), fun _ => .inr rfl, fun _ _ => .inr rfl, ?_⟩
    rintro _ _ _ _ (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [Heap.empty, regionHeap] at h1 h2
  · cases h : regionHeap rwBase rwLen m0 with
    | mk p a f =>
      simp only [Heap.union, Heap.empty]
      congr 1 <;> (try funext x; cases p x <;> rfl)
      · funext γ; cases a γ <;> rfl
      · funext γ k; cases f γ k <;> rfl
  · intro a c hc
    simp only [regionHeap] at hc
    by_cases hin : InRegion rwBase rwLen a
    · simp only [hin, ↓reduceIte] at hc
      cases hc
      simp [m0, mkRxRwMem, hin, Mem.read8, Mem.perm, Mem.metaReadable,
        VmMeta.readable, VmMeta.defaultMeta]
    · simp [hin] at hc
  · refine ⟨⟨0, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ => ⟨0, fun _ _ => rfl⟩, ?_⟩
    intro _ _ _ _ h; cases h

private theorem sat_pure_sep_emp (m : Memory) {φ : Prop} (hφ : φ) :
    m ⊨ (⌜φ⌝ : SepProp) ∗ emp := by
  refine ⟨Heap.empty, ⟨Heap.empty, Heap.empty, ?_, ?_, ⟨rfl, hφ⟩, rfl⟩, ?_⟩
  · simp [Heap.Disjoint, Heap.empty]
  · simp [Heap.union, Heap.empty]
  · simp [Heap.Matches, Heap.GhostValid, Heap.empty]

private theorem sat_pure_sep_elim {m : Memory} {φ ψ : Prop} {R : SepProp}
    (h : m ⊨ (⌜φ⌝ : SepProp) ∗ R) (hψ : ψ) :
    φ ∧ (m ⊨ (⌜ψ⌝ : SepProp) ∗ R) := by
  rcases h with ⟨hp, ⟨h1, h2, hdisj, heq, ⟨hh1, hφ⟩, hR⟩, hmat⟩
  exact ⟨hφ, hp, ⟨h1, h2, hdisj, heq, ⟨hh1, hψ⟩, hR⟩, hmat⟩

private theorem sat_pure_sep_left_elim {m : Memory} {φ : Prop} {P R : SepProp}
    (h : m ⊨ ((⌜φ⌝ : SepProp) ∗ P) ∗ R) :
    φ ∧ (m ⊨ P ∗ R) := by
  rcases h with ⟨hp, ⟨h1, h2, hdisj, rfl, ⟨hφ1, hP, hdisjP, rfl, ⟨rfl, hφ⟩, hhP⟩, hhR⟩, hmat⟩
  have hun : Heap.empty.union hP = hP := by
    cases hP; simp [Heap.union, Heap.empty]
  rw [hun] at hdisj hmat
  exact ⟨hφ, hP.union h2, ⟨hP, h2, hdisj, rfl, hhP, hhR⟩, hmat⟩

private theorem sat_pure_sep_left_intro {m : Memory} {φ : Prop} {P R : SepProp}
    (hφ : φ) (h : m ⊨ P ∗ R) :
    m ⊨ ((⌜φ⌝ : SepProp) ∗ P) ∗ R := by
  rcases h with ⟨hp, ⟨hP, hR, hdisj, rfl, hhP, hhR⟩, hmat⟩
  have hun : Heap.empty.union hP = hP := by
    cases hP; simp [Heap.union, Heap.empty]
  have hd0 : Heap.empty.Disjoint hP := by
    refine ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ _ => .inl rfl, ?_⟩
    rintro _ _ _ _ (⟨h1, _⟩ | ⟨_, h2⟩)
    · simp [Heap.empty] at h1
    · simp [Heap.empty] at h2
  refine ⟨(Heap.empty.union hP).union hR,
    ⟨Heap.empty.union hP, hR, by rwa [hun], rfl, ⟨Heap.empty, hP, hd0, rfl, ⟨rfl, hφ⟩, hhP⟩, hhR⟩,
    by rwa [hun]⟩

private theorem fetchMem_of_codeBytesLoaded_word {prog : Program} {m : Memory}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hcode : CodeBytesLoaded base bs m)
    (halign : (base + BitVec.ofNat 64 off).toNat % 4 = 0)
    (h0 : off + 3 < bs.length)
    (hw : bs[off + 3]'(by omega) ++ bs[off + 2]'(by omega) ++
          bs[off + 1]'(by omega) ++ bs[off]'(by omega) = w) :
    prog.fetchMem m (base + BitVec.ofNat 64 off) = decode w := by
  have hc0 := hcode off (by omega)
  have hc1 := hcode (off + 1) (by omega)
  have hc2 := hcode (off + 2) (by omega)
  have hc3 := hcode (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha0 : base + BitVec.ofNat 64 off + 0#64 = base + BitVec.ofNat 64 off := BitVec.add_zero _
  have hcan : m.canExec (base + BitVec.ofNat 64 off) 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, ha1,
      show base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hc0.1, hc1.1, hc2.1, hc3.1]
    rfl
  have hread : m.read32 (base + BitVec.ofNat 64 off) = w := by
    simp only [Mem.read32, ha0, ha1, ha2, ha3, hc0.2.2, hc1.2.2, hc2.2.2, hc3.2.2, hw]
  simp only [CpuProgram.fetchMem, halign, ne_eq, not_true_eq_false, ↓reduceIte, hcan,
    Bool.not_true, Bool.false_eq_true, hread]

private theorem fetchState_of_fetchMem_synced {prog : Program} {s : State}
    {base pc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    (hic : CodeIcacheSynced (CodeBytesLoaded base bs) s.icache)
    (hpc : s.pc = pc)
    (hfetch : prog.fetchMem s.mem pc = some inst)
    (hoff : (pc - base).toNat + 3 < bs.length := by decide) :
    prog.fetchState s = some inst := by
  have hof : BitVec.ofNat 64 (pc - base).toNat = pc - base :=
    BitVec.eq_of_toNat_eq (by simp)
  have hbase : base + BitVec.ofNat 64 (pc - base).toNat = pc := by
    rw [hof]; bv_omega
  have hbyte : ∀ k, k < 4 → s.icache (pc + BitVec.ofNat 64 k) = .synced := fun k hk => by
    have ha : pc + BitVec.ofNat 64 k = base + BitVec.ofNat 64 ((pc - base).toNat + k) :=
      calc pc + BitVec.ofNat 64 k
        _ = (base + BitVec.ofNat 64 (pc - base).toNat) + BitVec.ofNat 64 k := by rw [hbase]
        _ = base + (BitVec.ofNat 64 (pc - base).toNat + BitVec.ofNat 64 k) := BitVec.add_assoc ..
        _ = base + BitVec.ofNat 64 ((pc - base).toNat + k) := by rw [← BitVec.ofNat_add]
    rw [ha]
    exact hic _ fun m hm => by rw [(hm ((pc - base).toNat + k) (by omega)).1]; rfl
  have hb0 : s.icache pc = .synced := by simpa using hbyte 0 (by omega)
  have hb1 : s.icache (pc + 1#64) = .synced := hbyte 1 (by omega)
  have hb2 : s.icache (pc + 1#64 + 1#64) = .synced := by
    rw [show pc + 1#64 + 1#64 = pc + 2#64 by bv_omega]; exact hbyte 2 (by omega)
  have hb3 : s.icache (pc + 1#64 + 1#64 + 1#64) = .synced := by
    rw [show pc + 1#64 + 1#64 + 1#64 = pc + 3#64 by bv_omega]; exact hbyte 3 (by omega)
  have hall : s.allIcacheSynced pc 4 = true := by
    simp only [CpuState.allIcacheSynced, hb0, hb1, hb2, hb3, beq_self_eq_true, Bool.and_self]
  simp only [CpuProgram.fetchState, hpc, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfetch]

private theorem step_det_of_fetch {prog : Program} {s : State} {inst : Instr}
    (hfetch : prog.fetchState s = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    {s' : State} (hs : Step prog s s')
    (hmov : s.sve.pendingMovprfx = none := by first | rfl | assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    s' = execInstPure inst s := by
  cases hs with
  | exec _ hf _ hrel =>
    rw [hfetch] at hf; cases hf
    simp [execInst, hmov, hdet, ExecResult.Rel] at hrel
    exact hrel
  | exec_svc _ hf _ _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
  | exec_svc_movprfx _ hf _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

/-- Deterministic single-step rule for `ModelStepReaches` under `EnvModel.noSyscalls`. -/
private theorem modelStep_noSyscalls_exec {model : LeakageModel}
    {done : State → List Effect → Prop} {s : State} {tr : List Effect} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.noSyscalls.fetchState s = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    (hnext : ModelStepReaches model .noSyscalls () done (execInstPure inst s)
      (tr ++ model.stepEffects Program.noSyscalls s (execInstPure inst s)))
    (hmov : s.sve.pendingMovprfx = none := by first | rfl | assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    ModelStepReaches model .noSyscalls () done s tr := by
  have hrel : (execInst inst s).Rel (execInstPure inst s) := by
    simp [execInst, hmov, hdet, ExecResult.Rel]
  refine .step hrun ⟨_, .exec hrun hfetch hnsvc hrel⟩ fun s' hs' => ?_
  have hs'_eq := step_det_of_fetch hfetch hnsvc hs' hmov hdet
  subst hs'_eq
  exact hnext

private def mkTripleRegState (m : Memory) (cenv : CallEnv) (x0 x1 x2 : BitVec 64) : State :=
  ({ pc := 0x1000#64, sp := cenv.sp, tpidrEl0 := cenv.tpidrEl0, dit := cenv.dit,
     exclFails := cenv.exclFails, fpcr := cenv.fpcr, fpsr := cenv.fpsr,
     cpu := cenv.cpu, mem := m, os := {} } : State)
    |>.writeReg64 .x0 x0 |>.writeReg64 .x1 x1 |>.writeReg64 .x2 x2 |>.writeReg64 Reg.lr cenv.lr

private theorem mkTripleRegState_cenv (m : Memory) (cenv : CallEnv) (x0 x1 x2 : BitVec 64) :
    CallEnv.ofState (mkTripleRegState m cenv x0 x1 x2) = cenv := by
  cases cenv
  simp [CallEnv.ofState, mkTripleRegState, CpuState.writeReg64, CpuState.readReg64,
    RegFile.write, RegFile.read]

private theorem mkTripleRegState_x0 (m : Memory) (cenv : CallEnv) (x0 x1 x2 : BitVec 64) :
    (mkTripleRegState m cenv x0 x1 x2).readReg64 .x0 = x0 := by
  simp [mkTripleRegState, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]

private theorem mkTripleRegState_x1 (m : Memory) (cenv : CallEnv) (x0 x1 x2 : BitVec 64) :
    (mkTripleRegState m cenv x0 x1 x2).readReg64 .x1 = x1 := by
  simp [mkTripleRegState, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]

private theorem mkTripleRegState_x2 (m : Memory) (cenv : CallEnv) (x0 x1 x2 : BitVec 64) :
    (mkTripleRegState m cenv x0 x1 x2).readReg64 .x2 = x2 := by
  simp [mkTripleRegState, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]

private theorem addWithCarry64_add (a b : BitVec 64) :
    (AddWithCarry64 a b false).1 = a + b := by
  simp only [AddWithCarry64, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addWithCarry64_sub (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp only [AddWithCarry64, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

private theorem aligned16_sub16 {x : BitVec 64} (h : (x &&& 0b1111#64) = 0#64) :
    ((x - 16#64) &&& 0b1111#64) = 0#64 := by
  have hmod : x.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]
  have := x.isLt
  simp only [show (16#64 : BitVec 64).toNat = 16 by decide, BitVec.toNat_ofNat]
  omega

/-! ## 2. Positive Test 1: `.branch` Declassification via `subroutine_ct_declass_single_branch` -/

/-- Tag-check + conditional cleanup / early exit subroutine at `0x1000`:
    - `0x1000`: `EOR X3, X0, X1` (`0xca010003`) — constant-time tag difference `p ^^^ actualTag`
    - `0x1004`: `CBZ X3, .+12` (`0xb4000063`) — cut site `(0x1004#64, .branch false)`
    - `0x1008`: `MOVZ X0, #0` (`0xd2800000`) — mismatch cleanup path: zero output
    - `0x100c`: `RET` (`0xd65f03c0`)
    - `0x1010`: `ORR X0, XZR, X2` (`0xaa0203e0`) — match path: return secret payload `X2`
    - `0x1014`: `RET` (`0xd65f03c0`) -/
def tagCheckBytes : List (BitVec 8) :=
  leBytes32 0xca010003#32 ++ leBytes32 0xb4000063#32 ++
  leBytes32 0xd2800000#32 ++ leBytes32 0xd65f03c0#32 ++
  leBytes32 0xaa0203e0#32 ++ leBytes32 0xd65f03c0#32

/-- Encoding for tag-check subroutine: public expected tag `p` in `X0`, secret `(actualTag, payload)`
    in `(X1, X2)`, output in `X0`. -/
def tagCheckEnc :
    FnEncoding Unit (BitVec 64) (fun _ => BitVec 64 × BitVec 64) (fun _ => BitVec 64) where
  pre  _ p s   s0   := ⌜s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = s.1 ∧ s0.readReg64 .x2 = s.2⌝
  post _ _ _ y _ sf := ⌜sf.readReg64 .x0 = y⌝

/-- Functional specification: returns `payload` iff `actualTag == expectedTag`, else `0`. -/
def tagCheckFn (p : BitVec 64) (s : BitVec 64 × BitVec 64) : BitVec 64 :=
  if s.1 == p then s.2 else 0#64

private theorem tagCheckEnc_totalOnSecrets :
    tagCheckEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 tagCheckBytes) 0x1000#64 := by
  let m := mkRxMem 0x1000#64 tagCheckBytes
  refine ⟨⟨0#64⟩, fun _ => ⟨(0#64, 0#64)⟩, ⟨(), trivial⟩, fun _ => ⟨0x2000#64, (), by decide, trivial⟩, ?_, ?_⟩
  · intro sp () p hsp _
    let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
    have hcpu0 : (LeakageModel.armFeatDit .callerEnabled).entryCpu cpu0 := ⟨by decide, rfl⟩
    refine ⟨0#64, 0#32, cpu0, (), fun lr dit exclFails fpsr hdit s =>
      ⟨mkTripleRegState m { sp, lr, tpidrEl0 := 0#64, dit, exclFails, fpcr := 0#32, fpsr, cpu := cpu0 } p s.1 s.2, emp, ?_, rfl, ?_⟩⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkTripleRegState_cenv m _ p s.1 s.2, ⟨hdit, hcpu0⟩,
        ⟨mkRxMem_userVa _ _ (by decide), ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
        mkRxMem_loaded _ _ (by decide), fun _ _ => rfl⟩
      simp [CpuState.spAligned, mkTripleRegState, CpuState.writeReg64, hsp]
    · exact sat_pure_sep_emp _
        ⟨mkTripleRegState_x0 .., mkTripleRegState_x1 .., mkTripleRegState_x2 ..⟩
  · intro cenv () () p _ _ s0₁ _ ⟨⟨_, _, hsp, _⟩, hcenv, ⟨hdit, hcpu⟩, hwf, _, _⟩ _ _ s₂
    have hsp' : (cenv.sp &&& 0b1111#64) = 0#64 := by
      have : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv
      simpa [CpuState.spAligned, this] using hsp
    have hdit' : (LeakageModel.armFeatDit .callerEnabled).entryDit cenv.dit := by
      have : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv
      rwa [← this]
    have hcpu' : (LeakageModel.armFeatDit .callerEnabled).entryCpu cenv.cpu := by
      have : s0₁.cpu = cenv.cpu := congrArg CallEnv.cpu hcenv
      rwa [← this]
    have hfpcr' : cenv.fpcr = 0#32 := (congrArg CallEnv.fpcr hcenv).symm.trans hwf.2.2.2
    refine ⟨mkTripleRegState m cenv p s₂.1 s₂.2, emp, ?_, rfl, ?_⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkTripleRegState_cenv m cenv p s₂.1 s₂.2, ⟨hdit', hcpu'⟩,
        ⟨mkRxMem_userVa _ _ (by decide), ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, hfpcr'⟩,
        mkRxMem_loaded _ _ (by decide), fun _ _ => rfl⟩
      simp [CpuState.spAligned, mkTripleRegState, CpuState.writeReg64, hsp']
    · exact sat_pure_sep_emp _
        ⟨mkTripleRegState_x0 .., mkTripleRegState_x1 .., mkTripleRegState_x2 ..⟩

private theorem xor_eq_zero_iff_eq (a b : BitVec 64) : ((a ^^^ b) == 0#64) = (b == a) := by
  by_cases h : b = a
  · subst h; simp
  · have hne : a ^^^ b ≠ 0#64 := by
      intro hz; apply h
      have := congrArg (a ^^^ ·) hz
      simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at this
      exact this
    simp [beq_false_of_ne h, beq_false_of_ne hne]

/-- Positive test 1: `tagCheckBytes` satisfies `ComputesCTDeclass` under `.armFeatDit .callerEnabled`
    and `.noSyscalls` when declassifying ONLY the 1-bit tag-match result `s.1 == p` at static
    breakpoint `(0x1004#64, .branch false)`, proved via `computesCTDeclass_of_single_branch`. -/
theorem tagCheck_computesCTDeclass_branch :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 tagCheckBytes) 0x1000#64
      tagCheckFn (fun p s => [.bit (s.1 == p)]) tagCheckEnc := by
  let iEor := Instr.logicalShift .W64 .EOR (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .LSL 0
  let iCbz := Instr.cbz .W64 false (.gpr 3#5) 12#64
  let iMov0 := Instr.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
  let iMov2 := Instr.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 2#5) .LSL 0
  let iRet := Instr.ret (.gpr 30#5)
  let CutInv : Unit → CallEnv → Unit → Unit → (p : BitVec 64) →
      (BitVec 64 × BitVec 64) → SepProp → State → State → Prop :=
    fun _ cenv _ _ p s R st st_cut =>
      st_cut = (st.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC ∧
      CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded 0x1000#64 tagCheckBytes)
        0x1000#64 WellFormedEntry cenv st ∧
      (st.mem ⊨ (tagCheckEnc.toSpec tagCheckFn).pre ((), ⟨p, s⟩) st ∗ R)
  refine computesCTDeclass_of_single_branch 0x1004#64 false tagCheckEnc_totalOnSecrets CutInv ?_
  intro () _ cenv () () p _
  refine ⟨[.pc 0x1000#64], traceAvoidsSites_of_bool (by decide), ?_, ?_⟩
  · -- Phase 1: entry `0x1000` → cut `0x1004` (`EOR X3, X0, X1`)
    intro s R st hOk _ hPre
    have hOkCopy := hOk
    rcases hOk with ⟨⟨hpc, hrun, _, hmov⟩, hcenv, ⟨hdit, _⟩, _, hcode, hic⟩
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1, _hx2⟩, _⟩
    have hf0 : Program.noSyscalls.fetchMem st.mem 0x1000#64 = some iEor :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xca010003#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some iCbz :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xb4000063#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hfs0 : Program.noSyscalls.fetchState st = some iEor :=
      fetchState_of_fetchMem_synced hic hpc hf0
    refine modelStep_noSyscalls_exec hrun hfs0 (by decide) ?_
    have hexec : execInstPure iEor st = (st.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC := by
      simp [iEor, execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg,
        CpuState.writeReg, show st.readReg64 (.gpr 0#5) = p from hx0,
        show st.readReg64 (.gpr 1#5) = s.1 from hx1]
    have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls st
        (execInstPure iEor st) = [.pc 0x1000#64] := by
      simp [LeakageModel.stepEffects, stepEffects, hpc, hfs0, iEor, instEffects, instEffectsBase,
        isDitCovered, show st.dit = true from hdit]
    rw [heff0, hexec]
    refine .here ⟨⟨rfl, hOkCopy, hPre⟩, hrun, ?_, ⟨iCbz, (p ^^^ s.1) == 0#64, 12#64, ?_, ?_, ?_⟩, rfl⟩
    · simp [CpuState.advancePC, CpuState.writeReg64, hpc]
    · exact fetchState_of_fetchMem_synced hic (by simp [CpuState.advancePC, CpuState.writeReg64, hpc]) hf1
    · simp [condBranchInfo?, hmov, iCbz, CpuState.readReg, CpuState.advancePC, CpuState.writeReg64,
        CpuState.readReg64, RegFile.read, RegFile.write]
    · simp [xor_eq_zero_iff_eq]
  · -- Phase 2 (for realized `b : Bool`): single pass covering both real `s` and forced dummy `s₀`!
    intro b _
    cases b with
    | false =>
      -- Mismatch path (`taken = false`, fallthrough to `0x1008`: `MOVZ X0, #0; RET`)
      refine ⟨[.pc 0x1004#64, .branch false], [.pc 0x1008#64, .pc 0x100c#64],
        ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running,
        traceAvoidsSites_of_bool (by decide), ?_⟩
      intro s R st st_cut tr₁ inst actual offset ⟨hcutEq, hOk, hPre⟩ hrun hpc hfetch hbr hact htr₁
      rcases hOk with ⟨⟨hpc0, hrun0, _, hmov0⟩, hcenv, ⟨hdit, _⟩, _, hcode, hic0⟩
      have hmovCut : st_cut.sve.pendingMovprfx = none := by rw [hcutEq]; exact hmov0
      have hditCut : st_cut.dit = true := by rw [hcutEq]; exact hdit
      have hicCut : CodeIcacheSynced (CodeBytesLoaded 0x1000#64 tagCheckBytes) st_cut.icache := by
        rw [hcutEq]; exact hic0
      have hfe := ctTrace?_forcedBranchEffects_of_dit (.armFeatDit .callerEnabled) st_cut
        st_cut.advancePC inst false hditCut
      rw [hpc] at hfe
      refine ⟨hfe, ?_⟩
      have hf2 : Program.noSyscalls.fetchMem st.mem 0x1008#64 = some iMov0 :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 8)
          (w := 0xd2800000#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf3 : Program.noSyscalls.fetchMem st.mem 0x100c#64 = some iRet :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 12)
          (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hfeRaw : forcedBranchEffects (.armFeatDit .callerEnabled) st_cut st_cut.advancePC
          inst false = [.pc 0x1004#64, .branch false] := by
        rw [forcedBranchEffects_of_dit _ _ _ _ _ hditCut, hpc]
      change ModelStepReaches _ _ _ _ st_cut.advancePC
        (tr₁ ++ forcedBranchEffects (.armFeatDit .callerEnabled) st_cut st_cut.advancePC inst false)
      rw [hfeRaw]
      have hmemCut : st_cut.mem = st.mem := by rw [hcutEq]; rfl
      have hpcA : st_cut.advancePC.pc = 0x1008#64 := by simp [CpuState.advancePC, hpc]
      have hfs2 : Program.noSyscalls.fetchState st_cut.advancePC = some iMov0 :=
        fetchState_of_fetchMem_synced hicCut hpcA (by rw [CpuState.advancePC, hmemCut]; exact hf2)
      refine modelStep_noSyscalls_exec hrun hfs2 (by decide) ?_
      have heff2 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
          st_cut.advancePC (execInstPure iMov0 st_cut.advancePC) = [.pc 0x1008#64] := by
        rw [LeakageModel.stepEffects, stepEffects, hfs2, hpcA]
        simp [CpuState.advancePC, iMov0, instEffects, instEffectsBase, isDitCovered, hditCut]
      rw [heff2]
      have hexec2 : execInstPure iMov0 st_cut.advancePC =
          (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC := by
        simp [iMov0, execInstPure, CpuState.writeReg]
      rw [hexec2]
      have hpcB : (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC.pc = 0x100c#64 := by
        simp [CpuState.advancePC, CpuState.writeReg64, hpc]
      have hfs3 : Program.noSyscalls.fetchState
          (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC = some iRet :=
        fetchState_of_fetchMem_synced hicCut hpcB
          (by simpa [CpuState.advancePC, CpuState.writeReg64, hmemCut] using hf3)
      refine modelStep_noSyscalls_exec hrun hfs3 (by decide) ?_
      have heff3 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
          (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC
          (execInstPure iRet (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC) =
          [.pc 0x100c#64] := by
        rw [LeakageModel.stepEffects, stepEffects, hfs3, hpcB]
        simp [CpuState.advancePC, CpuState.writeReg64, iRet, instEffects,
          instEffectsBase, isDitCovered, hditCut]
      rw [heff3]
      have hret : Returned st
          (execInstPure iRet (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC) := by
        refine ⟨?_, ?_, hrun⟩
        · simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
            hcutEq, CpuState.readReg64, RegFile.read, RegFile.write]
        · simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hcutEq]
      refine .here ⟨⟨.inl hret, fun hb => ?_⟩, hrun, fun _ => ⟨?_, ?_⟩, ?_⟩
      · refine .inl ⟨hret, ⟨⟨hret.2.1, ?_⟩, trivial, ?_⟩, ?_⟩
        · simp [CalleeSavedPreserved, calleeSavedVRegs, iRet, execInstPure, CpuState.setPC,
            CpuState.advancePC, CpuState.writeReg64, hcutEq, CpuState.readReg64,
            RegFile.read, RegFile.write]
        · simp [TpidrPolicy.Preserved, AbiPolicy.sysvPreserveTpidr, iRet, execInstPure,
            CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hcutEq]
        · have hx0' : (execInstPure iRet
              (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC).readReg64 .x0 =
              tagCheckFn p s := by
            simp [tagCheckFn, hb, iRet, execInstPure, CpuState.setPC, CpuState.advancePC,
              CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
          have hmemF : (execInstPure iRet
              (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC).mem = st.mem := by
            simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hmemCut]
          rw [hmemF]
          exact (sat_pure_sep_elim hPre hx0').2
      · simp [LeakageModel.Exit, DitPolicy.Exit, iRet, execInstPure, CpuState.setPC,
          CpuState.advancePC, CpuState.writeReg64, hditCut]
      · cases hcenv
        simp [ExitEnv.ofState, CallEnv.ofState, iRet, execInstPure, CpuState.setPC,
          CpuState.advancePC, CpuState.writeReg64, hcutEq]
      · simp only [List.append_assoc]
        exact ctTrace?_append_some htr₁ rfl
    | true =>
      -- Match path (`taken = true`, branch to `0x1010`: `ORR X0, XZR, X2; RET`)
      refine ⟨[.pc 0x1004#64, .branch true], [.pc 0x1010#64, .pc 0x1014#64],
        ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running,
        traceAvoidsSites_of_bool (by decide), ?_⟩
      intro s R st st_cut tr₁ inst actual offset ⟨hcutEq, hOk, hPre⟩ hrun hpc hfetch hbr hact htr₁
      rcases hOk with ⟨⟨hpc0, hrun0, _, hmov0⟩, hcenv, ⟨hdit, _⟩, _, hcode, hic0⟩
      have hmovCut : st_cut.sve.pendingMovprfx = none := by rw [hcutEq]; exact hmov0
      have hditCut : st_cut.dit = true := by rw [hcutEq]; exact hdit
      have hmemCut : st_cut.mem = st.mem := by rw [hcutEq]; rfl
      have hicCut : CodeIcacheSynced (CodeBytesLoaded 0x1000#64 tagCheckBytes) st_cut.icache := by
        rw [hcutEq]; exact hic0
      have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some iCbz :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
          (w := 0xb4000063#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hinst : inst = iCbz := by
        have hfs1 : Program.noSyscalls.fetchState st_cut = some iCbz :=
          fetchState_of_fetchMem_synced hicCut hpc (by rw [hmemCut]; exact hf1)
        change Program.noSyscalls.fetchState st_cut = some inst at hfetch
        rw [hfs1] at hfetch; exact (Option.some.inj hfetch).symm
      subst hinst
      have hoff : offset = 12#64 := by
        simp [condBranchInfo?, hmovCut, iCbz] at hbr; exact hbr.2.symm
      subst hoff
      have hfe := ctTrace?_forcedBranchEffects_of_dit (.armFeatDit .callerEnabled) st_cut
        (st_cut.setPC (0x1004#64 + 12#64)) iCbz true hditCut
      rw [hpc] at hfe
      refine ⟨hfe, ?_⟩
      have hf4 : Program.noSyscalls.fetchMem st.mem 0x1010#64 = some iMov2 :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 16)
          (w := 0xaa0203e0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf5 : Program.noSyscalls.fetchMem st.mem 0x1014#64 = some iRet :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 20)
          (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hfeRaw : forcedBranchEffects (.armFeatDit .callerEnabled) st_cut
          (st_cut.setPC (0x1004#64 + 12#64)) iCbz true = [.pc 0x1004#64, .branch true] := by
        rw [forcedBranchEffects_of_dit _ _ _ _ _ hditCut, hpc]
      change ModelStepReaches _ _ _ _ (st_cut.setPC (0x1004#64 + 12#64))
        (tr₁ ++ forcedBranchEffects (.armFeatDit .callerEnabled) st_cut
          (st_cut.setPC (0x1004#64 + 12#64)) iCbz true)
      rw [hfeRaw]
      have hpcA : (st_cut.setPC (0x1004#64 + 12#64)).pc = 0x1010#64 := by
        simp [CpuState.setPC]
      have hfs4 : Program.noSyscalls.fetchState (st_cut.setPC (0x1004#64 + 12#64)) = some iMov2 :=
        fetchState_of_fetchMem_synced hicCut hpcA (by rw [CpuState.setPC, hmemCut]; exact hf4)
      refine modelStep_noSyscalls_exec hrun hfs4 (by decide) ?_
      have heff4 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
          (st_cut.setPC (0x1004#64 + 12#64))
          (execInstPure iMov2 (st_cut.setPC (0x1004#64 + 12#64))) = [.pc 0x1010#64] := by
        rw [LeakageModel.stepEffects, stepEffects, hfs4, hpcA]
        simp [CpuState.setPC, iMov2, instEffects, instEffectsBase, isDitCovered, hditCut]
      rw [heff4]
      rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨_, _, hx2⟩, _⟩
      have hx2Cut : st_cut.readReg64 (.gpr 2#5) = s.2 := by
        rw [hcutEq]
        simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.read, RegFile.write] using hx2
      have hexec4 : execInstPure iMov2 (st_cut.setPC (0x1004#64 + 12#64)) =
          ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC := by
        have hxzr : (st_cut.setPC 0x1010#64).readReg64 .xzr = 0#64 := rfl
        have hx2S : (st_cut.setPC 0x1010#64).readReg64 (.gpr 2#5) = s.2 := hx2Cut
        simp [iMov2, execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg,
          CpuState.writeReg, hxzr, hx2S]
      rw [hexec4]
      have hpcB : ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC.pc =
          0x1014#64 := by
        simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setPC]
      have hfs5 : Program.noSyscalls.fetchState
          ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC = some iRet :=
        fetchState_of_fetchMem_synced hicCut hpcB
          (by simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.setPC, hmemCut] using hf5)
      refine modelStep_noSyscalls_exec hrun hfs5 (by decide) ?_
      have heff5 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
          ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC
          (execInstPure iRet
            ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC) =
          [.pc 0x1014#64] := by
        rw [LeakageModel.stepEffects, stepEffects, hfs5, hpcB]
        simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setPC, iRet,
          instEffects, instEffectsBase, isDitCovered, hditCut]
      rw [heff5]
      have hret : Returned st (execInstPure iRet
          ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC) := by
        refine ⟨?_, ?_, hrun⟩
        · simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
            hcutEq, CpuState.readReg64, RegFile.read, RegFile.write]
        · simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hcutEq]
      refine .here ⟨⟨.inl hret, fun hb => ?_⟩, hrun, fun _ => ⟨?_, ?_⟩, ?_⟩
      · refine .inl ⟨hret, ⟨⟨hret.2.1, ?_⟩, trivial, ?_⟩, ?_⟩
        · simp [CalleeSavedPreserved, calleeSavedVRegs, iRet, execInstPure, CpuState.setPC,
            CpuState.advancePC, CpuState.writeReg64, hcutEq, CpuState.readReg64,
            RegFile.read, RegFile.write]
        · simp [TpidrPolicy.Preserved, AbiPolicy.sysvPreserveTpidr, iRet, execInstPure,
            CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hcutEq]
        · have hx0' : (execInstPure iRet
              ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC).readReg64
              .x0 = tagCheckFn p s := by
            simp [tagCheckFn, hb, iRet, execInstPure, CpuState.setPC, CpuState.advancePC,
              CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
          have hmemF : (execInstPure iRet
              ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC).mem =
              st.mem := by
            simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
              hmemCut]
          rw [hmemF]
          exact (sat_pure_sep_elim hPre hx0').2
      · simp [LeakageModel.Exit, DitPolicy.Exit, iRet, execInstPure, CpuState.setPC,
          CpuState.advancePC, CpuState.writeReg64, hditCut]
      · cases hcenv
        simp [ExitEnv.ofState, CallEnv.ofState, iRet, execInstPure, CpuState.setPC,
          CpuState.advancePC, CpuState.writeReg64, hcutEq]
      · simp only [List.append_assoc]
        exact ctTrace?_append_some htr₁ rfl

/-! ## 3. Positive Test 2: Multi-Location `.value` Declassification via `subroutine_ct_declass_single_value` -/

/-- Seed-derivation & lookup subroutine at `0x1000` (13 instructions):
    Phase 1 (`0x1000..0x1008`):
    - `0x1000`: `SUB SP, SP, #16` (`0xd10043ff`) — allocate 16-byte stack frame
    - `0x1004`: `EOR X3, X0, X1` (`0xca010003`) — derive 8-byte public seed `p ^^^ rawSeed` in `X3`
    - `0x1008`: `STR X3, [SP]` (`0xf90003e3`) — spill seed into `[SP, SP + 8)`
    Cut site at `0x100c` (`copies = [⟨0, 8, .memReg .sp 0#64⟩, ⟨0, 8, .gpr 3#5⟩]`):
    - `0x100c`: `AND X4, X3, #7` (`0x92400864`) — extract 3-bit index `seed &&& 7` from GPR `X3`
    Phase 2 (`0x1010..0x1030`, branches & memory-indexes on declassified bytes while keeping `X2` hidden):
    - `0x1010`: `ADD X5, SP, #0` (`0x910003e5`)
    - `0x1014`: `ADD X5, X5, X4` (`0x8b0400a5`)
    - `0x1018`: `LDRB W4, [X5]` (`0x394000a4`) — seed-indexed byte load from spliced stack buffer
    - `0x101c`: `TBZ X3, #0, .+12` (`0x36000063`) — branch on bit 0 of spliced GPR `X3`
    - `0x1020`: `ADD X0, X2, X4` (`0x8b040040`) — odd-seed path: combine hidden `X2` with loaded byte
    - `0x1024`: `B .+8` (`0x14000002`)
    - `0x1028`: `EOR X0, X2, X4` (`0xca040040`) — even-seed path: combine hidden `X2` with loaded byte
    - `0x102c`: `ADD SP, SP, #16` (`0x910043ff`) — restore stack pointer
    - `0x1030`: `RET` (`0xd65f03c0`) -/
def seedLookupBytes : List (BitVec 8) :=
  leBytes32 0xd10043ff#32 ++ leBytes32 0xca010003#32 ++ leBytes32 0xf90003e3#32 ++
  leBytes32 0x92400864#32 ++ leBytes32 0x910003e5#32 ++ leBytes32 0x8b0400a5#32 ++
  leBytes32 0x394000a4#32 ++ leBytes32 0x36000063#32 ++ leBytes32 0x8b040040#32 ++
  leBytes32 0x14000002#32 ++ leBytes32 0xca040040#32 ++ leBytes32 0x910043ff#32 ++
  leBytes32 0xd65f03c0#32

/-- Multi-location `.value` copy descriptor: both the 8-byte stack buffer `[SP, SP + 8)` and GPR
    `X3` simultaneously hold the declassified 8-byte seed at `0x100c`. -/
def seedCopies : List SliceCopy :=
  [⟨0, 8, .memReg .sp 0#64⟩, ⟨0, 8, .gpr 3#5⟩]

/-- Encoding for `seedLookupBytes`: public salt `p` in `X0`, secret `(rawSeed, hidden)` in
    `(X1, X2)`, owned 16-byte downward stack frame `memRegion (sp - 16) 16`, output in `X0`. -/
def seedLookupEnc :
    FnEncoding Unit (BitVec 64) (fun _ => BitVec 64 × BitVec 64) (fun _ => BitVec 64) where
  validLayout sp _ _ := 0x2000 ≤ sp.toNat ∧ sp.toNat ≤ USER_VA_LIMIT
  pre  _ p s   s0   :=
    ⌜s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = s.1 ∧ s0.readReg64 .x2 = s.2⌝ ∗
    memRegion (s0.sp - 16#64) 16
  post _ _ _ y s0 sf :=
    ⌜sf.readReg64 .x0 = y⌝ ∗ memRegion (s0.sp - 16#64) 16

/-- Functional specification of `seedLookupBytes`: indexes byte `seed &&& 7` of `seed = p ^^^ rawSeed`
    and combines it with hidden secret `s.2` via `+` (if bit 0 of `seed` is `1`) or `^^^` (if `0`). -/
def seedLookupFn (p : BitVec 64) (s : BitVec 64 × BitVec 64) : BitVec 64 :=
  let seed := p ^^^ s.1
  let idx := (seed &&& 7#64).toNat
  let selByte : BitVec 64 := ((bvToLeBytes seed 8).getD idx 0#8).zeroExtend 64
  if seed.getLsbD 0 then s.2 + selByte else s.2 ^^^ selByte

private theorem seedLookupEnc_totalOnSecrets :
    seedLookupEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 seedLookupBytes) 0x1000#64 := by
  refine ⟨⟨0#64⟩, fun _ => ⟨(0#64, 0#64)⟩, ⟨(), trivial⟩,
    fun _ => ⟨0x2000#64, (), by decide, by simp [seedLookupEnc]; decide⟩, ?_, ?_⟩
  · intro sp () p hsp ⟨hlo, hhi⟩
    let rwBase := sp - 16#64
    let m := mkRxRwMem 0x1000#64 seedLookupBytes rwBase 16
    have hrwToNat : rwBase.toNat = sp.toNat - 16 := by
      simp only [rwBase]
      bv_omega
    have hdisj : ∀ i < seedLookupBytes.length,
        ¬ InRegion rwBase 16 (0x1000#64 + BitVec.ofNat 64 i) := by
      intro i hi hin
      have hlen : seedLookupBytes.length = 52 := by decide
      simp only [InRegion] at hin
      have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
      have ha : (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
        have h4096 : (0x1000#64 : BitVec 64).toNat = 0x1000 := by decide
        have := BitVec.toNat_add (0x1000#64) (BitVec.ofNat 64 i)
        rw [h4096, BitVec.toNat_ofNat] at this
        have hlt2 : i < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      have hsub : ((0x1000#64 + BitVec.ofNat 64 i) - rwBase).toNat =
          (2 ^ 64 - rwBase.toNat + (0x1000 + i)) % 2 ^ 64 := by
        rw [BitVec.toNat_sub, ha]
      omega
    have hload := mkRxRwMem_loaded 0x1000#64 seedLookupBytes rwBase 16 (by decide) hdisj
    have huva := mkRxRwMem_userVa 0x1000#64 seedLookupBytes rwBase 16 (by decide) (by omega)
    let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
    have hcpu0 : (LeakageModel.armFeatDit .callerEnabled).entryCpu cpu0 := ⟨by decide, rfl⟩
    refine ⟨0#64, 0#32, cpu0, (), fun lr dit exclFails fpsr hdit s =>
      ⟨mkTripleRegState m { sp, lr, tpidrEl0 := 0#64, dit, exclFails, fpcr := 0#32, fpsr, cpu := cpu0 } p s.1 s.2, emp, ?_, rfl, ?_⟩⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkTripleRegState_cenv m _ p s.1 s.2, ⟨hdit, hcpu0⟩,
        ⟨huva, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hload, fun _ _ => rfl⟩
      simp [CpuState.spAligned, mkTripleRegState, CpuState.writeReg64, hsp]
    · exact sat_pure_sep_left_intro
        ⟨mkTripleRegState_x0 .., mkTripleRegState_x1 .., mkTripleRegState_x2 ..⟩
        (mkRxRwMem_memRegion 0x1000#64 seedLookupBytes rwBase 16)
  · intro cenv () () p _ _ s0₁ ⟨hlo, hhi⟩ ⟨⟨_, _, hsp, _⟩, hcenv, ⟨hdit, hcpu⟩, hwf, _, _⟩ _ _ s₂
    have hsp' : (cenv.sp &&& 0b1111#64) = 0#64 := by
      have : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv
      simpa [CpuState.spAligned, this] using hsp
    have hdit' : (LeakageModel.armFeatDit .callerEnabled).entryDit cenv.dit := by
      have : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv
      rwa [← this]
    have hcpu' : (LeakageModel.armFeatDit .callerEnabled).entryCpu cenv.cpu := by
      have : s0₁.cpu = cenv.cpu := congrArg CallEnv.cpu hcenv
      rwa [← this]
    have hfpcr' : cenv.fpcr = 0#32 := (congrArg CallEnv.fpcr hcenv).symm.trans hwf.2.2.2
    let rwBase := cenv.sp - 16#64
    let m := mkRxRwMem 0x1000#64 seedLookupBytes rwBase 16
    have hrwToNat : rwBase.toNat = cenv.sp.toNat - 16 := by
      simp only [rwBase]
      bv_omega
    have hdisj : ∀ i < seedLookupBytes.length,
        ¬ InRegion rwBase 16 (0x1000#64 + BitVec.ofNat 64 i) := by
      intro i hi hin
      have hlen : seedLookupBytes.length = 52 := by decide
      simp only [InRegion] at hin
      have hsp_lt : cenv.sp.toNat < 2 ^ 64 := cenv.sp.isLt
      have ha : (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
        have h4096 : (0x1000#64 : BitVec 64).toNat = 0x1000 := by decide
        have := BitVec.toNat_add (0x1000#64) (BitVec.ofNat 64 i)
        rw [h4096, BitVec.toNat_ofNat] at this
        have hlt2 : i < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      have hsub : ((0x1000#64 + BitVec.ofNat 64 i) - rwBase).toNat =
          (2 ^ 64 - rwBase.toNat + (0x1000 + i)) % 2 ^ 64 := by
        rw [BitVec.toNat_sub, ha]
      omega
    have hload := mkRxRwMem_loaded 0x1000#64 seedLookupBytes rwBase 16 (by decide) hdisj
    have huva := mkRxRwMem_userVa 0x1000#64 seedLookupBytes rwBase 16 (by decide) (by omega)
    refine ⟨mkTripleRegState m cenv p s₂.1 s₂.2, emp, ?_, rfl, ?_⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkTripleRegState_cenv m cenv p s₂.1 s₂.2, ⟨hdit', hcpu'⟩,
        ⟨huva, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, hfpcr'⟩, hload, fun _ _ => rfl⟩
      simp [CpuState.spAligned, mkTripleRegState, CpuState.writeReg64, hsp']
    · exact sat_pure_sep_left_intro
        ⟨mkTripleRegState_x0 .., mkTripleRegState_x1 .., mkTripleRegState_x2 ..⟩
        (mkRxRwMem_memRegion 0x1000#64 seedLookupBytes rwBase 16)

private theorem write64_eq_writeBytes_bvToLeBytes (m : Memory) (addr v : BitVec 64) :
    m.write64 addr v = m.writeBytes addr (bvToLeBytes v 8) := by
  have h0 : v.truncate 8 = v.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have h1 : (v >>> 8).truncate 8 = v.extractLsb' 8 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_ushiftRight, hi]
  have h2 : ((v >>> 8) >>> 8).truncate 8 = v.extractLsb' 16 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_ushiftRight, hi]
  have h3 : (((v >>> 8) >>> 8) >>> 8).truncate 8 = v.extractLsb' 24 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_ushiftRight, hi]
  have h4 : ((((v >>> 8) >>> 8) >>> 8) >>> 8).truncate 8 = v.extractLsb' 32 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_ushiftRight, hi]
  have h5 : (((((v >>> 8) >>> 8) >>> 8) >>> 8) >>> 8).truncate 8 = v.extractLsb' 40 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_ushiftRight, hi]
  have h6 : ((((((v >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8).truncate 8 = v.extractLsb' 48 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_ushiftRight, hi]
  have h7 : (((((((v >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8) >>> 8).truncate 8 =
      v.extractLsb' 56 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_ushiftRight, hi]
  simp only [Mem.write64, bvToLeBytes, Mem.writeBytes, h0, h1, h2, h3, h4, h5, h6, h7,
    BitVec.add_zero]
  have ha2 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have ha3 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
  have ha4 : addr + 3#64 + 1#64 = addr + 4#64 := by bv_omega
  have ha5 : addr + 4#64 + 1#64 = addr + 5#64 := by bv_omega
  have ha6 : addr + 5#64 + 1#64 = addr + 6#64 := by bv_omega
  have ha7 : addr + 6#64 + 1#64 = addr + 7#64 := by bv_omega
  simp only [ha2, ha3, ha4, ha5, ha6, ha7]

private theorem read8_of_readBytes {m : Memory} {base : BitVec 64} {bs : List (BitVec 8)}
    {k : Nat} (hk : k < bs.length) (hr : m.readBytes base bs.length = bs) :
    m.read8 (base + BitVec.ofNat 64 k) = bs.getD k 0#8 := by
  induction bs generalizing base k with
  | nil => simp at hk
  | cons b rest ih =>
    simp only [List.length_cons, Mem.readBytes, List.cons.injEq] at hr
    cases k with
    | zero =>
      simpa using hr.1
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have haddr : base + BitVec.ofNat 64 (k' + 1) = (base + 1#64) + BitVec.ofNat 64 k' := by
        bv_omega
      rw [haddr]
      exact ih hk' hr.2

/-- Positive test 2: `seedLookupBytes` satisfies `ComputesCTDeclass` under `.armFeatDit .callerEnabled`
    and `.noSyscalls` with multi-location `.value` declassification (`seedCopies` = stack buffer + GPR
    `X3`), proved via `computesCTDeclass_of_single_value`. -/
theorem seedLookup_computesCTDeclass_value :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 seedLookupBytes) 0x1000#64
      seedLookupFn (fun p s => [.bytes (bvToLeBytes (p ^^^ s.1) 8)]) seedLookupEnc := by
  let iSubSp := Instr.addSubImm .W64 .SUB .sp .sp 16#12 false
  let iEor3 := Instr.logicalShift .W64 .EOR (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .LSL 0
  let iStr3 := Instr.str .X64 (.gpr 3#5) (.Offset .sp 0#64)
  let iAnd4 := Instr.logicalImm .W64 .AND (.gpr 4#5) (.gpr 3#5) 7#64
  let iMovSp := Instr.addSubImm .W64 .ADD (.gpr 5#5) .sp 0#12 false
  let iAdd5 := Instr.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 4#5) .LSL 0
  let iLdrb := Instr.ldr .W32 .B8 false (.gpr 4#5) (.Offset (.gpr 5#5) 0#64)
  let iTbz := Instr.tbz .W32 false (.gpr 3#5) 0 12#64
  let iAdd0 := Instr.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 2#5) (.gpr 4#5) .LSL 0
  let iB := Instr.b 8#64
  let iEor0 := Instr.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 2#5) (.gpr 4#5) .LSL 0
  let iAddSp := Instr.addSubImm .W64 .ADD .sp .sp 16#12 false
  let iRet := Instr.ret (.gpr 30#5)
  let CutInv : Unit → CallEnv → Unit → Unit → (p : BitVec 64) →
      (BitVec 64 × BitVec 64) → SepProp → State → State → Prop :=
    fun _ cenv _ _ p s R st st_cut =>
      CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded 0x1000#64 seedLookupBytes)
        0x1000#64 WellFormedEntry cenv st ∧
      st_cut.status = .Running ∧
      st_cut.sve.pendingMovprfx = none ∧
      st_cut.pc = 0x100c#64 ∧
      st_cut.sp = cenv.sp - 16#64 ∧
      st_cut.dit = true ∧
      st_cut.tpidrEl0 = cenv.tpidrEl0 ∧
      st_cut.exclFails = cenv.exclFails ∧
      st_cut.fpcr = cenv.fpcr ∧
      st_cut.fpsr = cenv.fpsr ∧
      CodeIcacheSynced (CodeBytesLoaded 0x1000#64 seedLookupBytes) st_cut.icache ∧
      st_cut.readReg64 Reg.lr = cenv.lr ∧
      st_cut.readReg64 (.gpr 2#5) = s.2 ∧
      st_cut.readReg64 (.gpr 3#5) = p ^^^ s.1 ∧
      CalleeSavedPreserved st st_cut ∧
      CodeBytesLoaded 0x1000#64 seedLookupBytes st_cut.mem ∧
      (st_cut.mem ⊨ memRegion (cenv.sp - 16#64) 16 ∗ R) ∧
      st_cut.mem.readBytes (cenv.sp - 16#64) 8 = bvToLeBytes (p ^^^ s.1) 8
  let PostSpliceInv : Unit → CallEnv → Unit → Unit → (p : BitVec 64) →
      List (BitVec 8) → (BitVec 64 × BitVec 64) → SepProp → State → State → Prop :=
    fun _ cenv _ _ _ bs s R st sCut =>
      ∃ seed : BitVec 64,
        bs = bvToLeBytes seed 8 ∧
        CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded 0x1000#64 seedLookupBytes)
          0x1000#64 WellFormedEntry cenv st ∧
        sCut.status = .Running ∧
        sCut.sve.pendingMovprfx = none ∧
        sCut.pc = 0x100c#64 ∧
        sCut.sp = cenv.sp - 16#64 ∧
        sCut.dit = true ∧
        sCut.tpidrEl0 = cenv.tpidrEl0 ∧
        sCut.exclFails = cenv.exclFails ∧
        sCut.fpcr = cenv.fpcr ∧
        sCut.fpsr = cenv.fpsr ∧
        CodeIcacheSynced (CodeBytesLoaded 0x1000#64 seedLookupBytes) sCut.icache ∧
        sCut.readReg64 Reg.lr = cenv.lr ∧
        sCut.readReg64 (.gpr 2#5) = s.2 ∧
        sCut.readReg64 (.gpr 3#5) = seed ∧
        CalleeSavedPreserved st sCut ∧
        CodeBytesLoaded 0x1000#64 seedLookupBytes sCut.mem ∧
        (sCut.mem ⊨ memRegion (cenv.sp - 16#64) 16 ∗ R) ∧
        sCut.mem.readBytes (cenv.sp - 16#64) 8 = bs
  refine computesCTDeclass_of_single_value 0x100c#64 seedCopies
    seedLookupEnc_totalOnSecrets CutInv PostSpliceInv ?_
  intro () _ cenv () () p hvl
  let spCut := cenv.sp - 16#64
  refine ⟨[.pc 0x1000#64, .pc 0x1004#64, .pc 0x1008#64, .memWrite spCut 8],
    traceAvoidsSites_of_bool (by simp [traceAvoidsSitesB, effectAvoidsSitesB, CutMap.lookup]), ?_, ?_⟩
  · -- Phase 1: `SUB SP, SP, #16; EOR X3, X0, X1; STR X3, [SP]` (`0x1000..0x1008` → `0x100c`)
    intro s R st hOk _ hPre
    have hOkCopy := hOk
    rcases hOk with ⟨⟨hpc, hrun, hspAl, hmov⟩, hcenv, ⟨hdit, _⟩, hwf, hcode, hic⟩
    have hspEq : st.sp = cenv.sp := congrArg CallEnv.sp hcenv
    have hlrEq : st.readReg64 Reg.lr = cenv.lr := congrArg CallEnv.lr hcenv
    have htpEq : st.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv
    have hexEq : st.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv
    have hfpcrEq : st.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv
    have hfpsrEq : st.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv
    rcases sat_pure_sep_left_elim hPre with ⟨⟨hx0, hx1, hx2⟩, hreg⟩
    rw [hspEq] at hreg
    have hf0 : Program.noSyscalls.fetchMem st.mem 0x1000#64 = some iSubSp :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xd10043ff#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some iEor3 :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xca010003#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf2 : Program.noSyscalls.fetchMem st.mem 0x1008#64 = some iStr3 :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 8)
        (w := 0xf90003e3#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    -- Step 1: `SUB SP, SP, #16`
    have hfs0 : Program.noSyscalls.fetchState st = some iSubSp :=
      fetchState_of_fetchMem_synced hic hpc hf0
    refine modelStep_noSyscalls_exec hrun hfs0 (by decide) ?_
    have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls st
        (execInstPure iSubSp st) = [.pc 0x1000#64] := by
      simp [LeakageModel.stepEffects, stepEffects, hpc, hfs0, iSubSp, instEffects, instEffectsBase,
        isDitCovered, show st.dit = true from hdit]
    have hs1_eq : execInstPure iSubSp st = (st.writeReg64 .sp spCut).advancePC := by
      have h16 : BitVec.zeroExtend 64 16#12 = 16#64 := rfl
      have hsub : (AddWithCarry64 cenv.sp 18446744073709551599#64 true).1 = spCut :=
        addWithCarry64_sub cenv.sp 16#64
      have hsp_r : st.readReg64 .sp = cenv.sp := hspEq
      simp [iSubSp, execInstPure, execAddSubImm, evalAddSub, CpuState.readReg,
        CpuState.writeReg, hsp_r, h16, hsub]
    rw [heff0, hs1_eq]
    let s1 := (st.writeReg64 .sp spCut).advancePC
    have hs1_pc : s1.pc = 0x1004#64 := by simp [s1, CpuState.advancePC, CpuState.writeReg64, hpc]
    -- Step 2: `EOR X3, X0, X1`
    have hfs1 : Program.noSyscalls.fetchState s1 = some iEor3 :=
      fetchState_of_fetchMem_synced hic hs1_pc hf1
    refine modelStep_noSyscalls_exec hrun hfs1 (by decide) ?_
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s1
        (execInstPure iEor3 s1) = [.pc 0x1004#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hfs1, hs1_pc]
      simp [s1, CpuState.advancePC, CpuState.writeReg64, iEor3, instEffects, instEffectsBase,
        isDitCovered, show st.dit = true from hdit]
    have hs2_eq : execInstPure iEor3 s1 = (s1.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC := by
      have hx0_1 : s1.readReg64 (.gpr 0#5) = p := hx0
      have hx1_1 : s1.readReg64 (.gpr 1#5) = s.1 := hx1
      simp [iEor3, execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg,
        CpuState.writeReg, hx0_1, hx1_1]
    rw [heff1, hs2_eq]
    let s2 := (s1.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC
    have hs2_pc : s2.pc = 0x1008#64 := by
      simp [s2, CpuState.advancePC, CpuState.writeReg64, hs1_pc]
    -- Step 3: `STR X3, [SP]`
    have hfs2 : Program.noSyscalls.fetchState s2 = some iStr3 :=
      fetchState_of_fetchMem_synced hic hs2_pc hf2
    refine modelStep_noSyscalls_exec hrun hfs2 (by decide) ?_
    have hspAlCut : (spCut &&& 0b1111#64) = 0#64 :=
      aligned16_sub16 (by simpa [CpuState.spAligned, hspEq] using hspAl)
    have hsub8 : ∀ a, InRegion spCut 8 a → InRegion spCut 16 a := by
      intro a ha; simp only [InRegion] at ha ⊢; omega
    rcases memRegion_canRead_canWrite hreg hsub8 with ⟨_hcr8, hcw8⟩
    have hs2_sp : s2.sp = spCut := rfl
    have hs2_mem : s2.mem = st.mem := rfl
    have hs2_dit : s2.dit = true := hdit
    have hs2_spAl : s2.spAligned = true := by
      simp [CpuState.spAligned, hs2_sp, hspAlCut]
    have hs2_x3 : s2.readReg64 (.gpr 3#5) = p ^^^ s.1 := by
      simp [s2, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write]
    have hs2_untag : s2.untagDataAddr spCut = spCut := by
      have h56 : spCut.toNat < 2 ^ 56 := by
        have hlo : 0x2000 ≤ cenv.sp.toNat := hvl.1
        have hhi : cenv.sp.toNat ≤ USER_VA_LIMIT := hvl.2
        have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
        have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
        simp only [spCut, BitVec.toNat_sub, h16]
        omega
      unfold CpuState.untagDataAddr
      split
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        have hmask : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h56]
      · rfl
    have heff2 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s2
        (execInstPure iStr3 s2) = [.pc 0x1008#64, .memWrite spCut 8] := by
      rw [LeakageModel.stepEffects, stepEffects, hfs2, hs2_pc]
      simp [iStr3, instEffects, instEffectsBase, isDitCovered, hs2_dit, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, CpuState.readReg64, hs2_sp, hs2_spAl,
        hs2_untag, hs2_mem, hcw8]
    have hs3_eq : execInstPure iStr3 s2 =
        (s2.storeMem (st.mem.write64 spCut (p ^^^ s.1))).advancePC := by
      have hs2_r3 : s2.regs.read 3#5 = p ^^^ s.1 := hs2_x3
      simp [iStr3, execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        evalAddrMode, hs2_spAl, hs2_untag, hs2_mem, hs2_r3, CpuState.readReg64, hs2_sp, Mem.writeSized, hcw8]
    rw [heff2, hs3_eq]
    let st_cut := (s2.storeMem (st.mem.write64 spCut (p ^^^ s.1))).advancePC
    have hmemEq : st_cut.mem = st.mem.writeBytes spCut (bvToLeBytes (p ^^^ s.1) 8) := by
      simp [st_cut, CpuState.advancePC, CpuState.storeMem, write64_eq_writeBytes_bvToLeBytes]
    have hcodeCut : CodeBytesLoaded 0x1000#64 seedLookupBytes st_cut.mem := by
      rw [hmemEq]
      exact codeBytesLoaded_of_keepsFrozen
        (mem_writeBytes_keepsFrozen st.mem spCut _ (by simpa using hcw8)) hcode
    have hregCut : st_cut.mem ⊨ memRegion spCut 16 ∗ R := by
      rw [hmemEq]
      exact mem_writeBytes_memRegion_frame hreg (fun a ha => by
        simp only [InRegion, bvToLeBytes_length] at ha ⊢; omega)
    have hreadCut : st_cut.mem.readBytes spCut 8 = bvToLeBytes (p ^^^ s.1) 8 := by
      rw [hmemEq]
      simpa using mem_readBytes_writeBytes st.mem spCut (bvToLeBytes (p ^^^ s.1) 8) (by simp)
    have hpcCut : st_cut.pc = 0x100c#64 := by
      simp [st_cut, CpuState.advancePC, CpuState.storeMem, hs2_pc]
    refine .here ⟨⟨hOkCopy, hrun, hmov, hpcCut, rfl, hdit, htpEq, hexEq, hfpcrEq, hfpsrEq, hic, ?_, ?_, ?_, ?_, hcodeCut,
      hregCut, hreadCut⟩, hrun, hpcCut, rfl⟩
    · simpa [st_cut, s2, s1, CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64,
        CpuState.readReg64, RegFile.read, RegFile.write] using hlrEq
    · simpa [st_cut, s2, s1, CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64,
        CpuState.readReg64, RegFile.read, RegFile.write] using hx2
    · simp [s2, s1, CpuState.advancePC, CpuState.storeMem, CpuState.writeReg64,
        CpuState.readReg64, RegFile.read, RegFile.write]
    · simp [CalleeSavedPreserved, calleeSavedVRegs, s2, s1, CpuState.advancePC,
        CpuState.storeMem, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  · -- Cut step + Phase 2 for any realized 8-byte seed `bs = bvToLeBytes seed 8`
    intro bs hbs
    rcases hbs with ⟨sWit, rfl⟩
    let seed := p ^^^ sWit.1
    let idx := seed &&& 7#64
    let t₂ : List Effect :=
      if seed.getLsbD 0 then
        [.pc 0x1010#64, .pc 0x1014#64, .pc 0x1018#64, .memRead (spCut + idx) 1,
         .pc 0x101c#64, .branch false, .pc 0x1020#64, .pc 0x1024#64,
         .pc 0x102c#64, .pc 0x1030#64]
      else
        [.pc 0x1010#64, .pc 0x1014#64, .pc 0x1018#64, .memRead (spCut + idx) 1,
         .pc 0x101c#64, .branch true, .pc 0x1028#64,
         .pc 0x102c#64, .pc 0x1030#64]
    have ht₂_av : traceAvoidsSites [(0x100c#64, .value seedCopies)] t₂ := by
      dsimp only [t₂]
      cases seed.getLsbD 0 <;>
        exact traceAvoidsSites_of_bool (by simp [traceAvoidsSitesB, effectAvoidsSitesB, CutMap.lookup])
    refine ⟨[.pc 0x100c#64], t₂, ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ht₂_av,
      ⟨?_, ?_⟩, ?_⟩
    · -- Real run: `checkCopies st_cut seedCopies (bvToLeBytes seed 8) = true` & `PostSpliceInv`
      intro s R st st_cut hveq hCut _hrunCut _hpcCut
      rcases hCut with ⟨hOk, hrun, hmov, hpc, hsp, hdit, htp, hex, hfpcr, hfpsr, hic, hlr, hx2, hx3, hcs, hcode, hreg, hrb⟩
      have hseedEq : p ^^^ s.1 = seed := by
        change bvToLeBytes (p ^^^ s.1) 8 = bvToLeBytes seed 8 at hveq
        have h1 := bvWriteLeBytes_bvToLeBytes_64 0#64 (p ^^^ s.1)
        have h2 := bvWriteLeBytes_bvToLeBytes_64 0#64 seed
        rw [← h1, hveq, h2]
      have hsub8 : ∀ a, InRegion spCut 8 a → InRegion spCut 16 a := by
        intro a ha; simp only [InRegion] at ha ⊢; omega
      rcases memRegion_canRead_canWrite hreg hsub8 with ⟨hcr8, hcw8⟩
      have htakeSeed : ((bvToLeBytes seed 8).drop 0).take 8 = bvToLeBytes seed 8 := by
        rw [List.drop_zero, List.take_of_length_le (by simp)]
      have hchkMem : checkCopies st_cut [⟨0, 8, .memReg .sp 0#64⟩] (bvToLeBytes seed 8) = true :=
        checkCopies_of_single_memReg (by omega) (by simp)
          (by simpa [CpuState.readReg64, hsp] using hcr8)
          (by simpa [CpuState.readReg64, hsp] using hcw8)
          (by rw [htakeSeed]; simpa [CpuState.readReg64, hsp, hseedEq] using hrb)
      have hchkGpr : checkCopies st_cut [⟨0, 8, .gpr 3#5⟩] (bvToLeBytes seed 8) = true :=
        checkCopies_of_single_gpr (by decide) (by omega) (by omega) (by simp)
          (by rw [htakeSeed, hx3, hseedEq])
      have hx3Seed : st_cut.readReg64 (.gpr 3#5) = seed := hx3.trans hseedEq
      have hrbSeed : st_cut.mem.readBytes (cenv.sp - 16#64) 8 = bvToLeBytes seed 8 := by
        rw [hrb, hseedEq]
      refine ⟨checkCopies_of_pair hchkMem hchkGpr,
        ⟨seed, rfl, hOk, hrun, hmov, hpc, hsp, hdit, htp, hex, hfpcr, hfpsr, hic, hlr, hx2, hx3Seed, hcs, hcode,
          hreg, hrbSeed⟩⟩
    · -- Dummy run: `spliceCopies? st₀_cut seedCopies (bvToLeBytes seed 8) = some sCut` & `PostSpliceInv`
      intro s₀ R₀ st₀ st₀_cut hCut _hrunCut _hpcCut
      rcases hCut with ⟨hOk, hrun, hmov, hpc, hsp, hdit, htp, hex, hfpcr, hfpsr, hic, hlr, hx2, _hx3, hcs, hcode, hreg, _hrb⟩
      have hsub8 : ∀ a, InRegion spCut 8 a → InRegion spCut 16 a := by
        intro a ha; simp only [InRegion] at ha ⊢; omega
      rcases memRegion_canRead_canWrite hreg hsub8 with ⟨hcr8, hcw8⟩
      let bs := bvToLeBytes seed 8
      have htake : (bs.drop 0).take 8 = bs := by
        rw [List.drop_zero, List.take_of_length_le (by simp [bs])]
      let s1 := st₀_cut.setMem (st₀_cut.mem.writeBytes spCut bs)
      let sCut := s1.writeReg64 (.gpr 3#5) (bvWriteLeBytes (s1.readReg64 (.gpr 3#5)) bs)
      have hw1 : ByteLoc.writeAt? st₀_cut st₀_cut (.memReg .sp 0#64) ((bs.drop 0).take 8) = some s1 := by
        rw [htake]
        simp [s1, ByteLoc.writeAt?, CpuState.readReg64, hsp, spCut, bs, hcr8, hcw8]
      have hw2 : ByteLoc.writeAt? st₀_cut s1 (.gpr 3#5) ((bs.drop 0).take 8) = some sCut := by
        rw [htake]
        simp [sCut, ByteLoc.writeAt?, bs]
      have hsp_eq : spliceCopies? st₀_cut seedCopies bs = some sCut :=
        spliceCopies?_of_pair (c₁ := ⟨0, 8, .memReg .sp 0#64⟩) (c₂ := ⟨0, 8, .gpr 3#5⟩)
          (by decide) (by simp [bs]) hw1 (by decide) (by simp [bs]) hw2
      have hpr := spliceCopies?_preserves hsp_eq
      have hlr' := hpr.lr.trans hlr
      have hx2' : sCut.readReg64 (.gpr 2#5) = s₀.2 :=
        (spliceCopies?_preserves_other_gpr hsp_eq fun c hc idx hloc => by
          simp only [seedCopies, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · cases hloc
          · cases hloc; decide).trans hx2
      have hx3' : sCut.readReg64 (.gpr 3#5) = seed := by
        simp [sCut, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write,
          bs, bvWriteLeBytes_bvToLeBytes_64]
      have hcs' : CalleeSavedPreserved st₀ sCut := by
        have hcs1 : CalleeSavedPreserved st₀_cut sCut := by
          simp [CalleeSavedPreserved, calleeSavedVRegs, sCut, s1, CpuState.writeReg64,
            CpuState.setMem, CpuState.readReg64, RegFile.read, RegFile.write]
        rcases hcs with ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, fp, vr, fpc⟩
        rcases hcs1 with ⟨r19', r20', r21', r22', r23', r24', r25', r26', r27', r28', fp', vr', fpc'⟩
        exact ⟨r19'.trans r19, r20'.trans r20, r21'.trans r21, r22'.trans r22, r23'.trans r23,
          r24'.trans r24, r25'.trans r25, r26'.trans r26, r27'.trans r27, r28'.trans r28,
          fp'.trans fp, vr'.trans vr, fpc'.trans fpc⟩
      have hcode' := hpr.codeBytesLoaded hcode
      have hreg' : sCut.mem ⊨ memRegion spCut 16 ∗ R₀ :=
        spliceCopies?_preserves_memRegion_sepProp hsp_eq hreg fun c hc r off hloc a ha => by
          simp only [seedCopies, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · cases hloc
            apply hsub8 a
            simpa [CpuState.readReg64, hsp, spCut] using ha
          · cases hloc
      have hrb' : sCut.mem.readBytes spCut 8 = bs := by
        have hmemCut : sCut.mem = st₀_cut.mem.writeBytes spCut bs := rfl
        rw [hmemCut]
        simpa [bs] using mem_readBytes_writeBytes st₀_cut.mem spCut bs (by simp [bs])
      exact ⟨sCut, hsp_eq, ⟨seed, rfl, hOk, hpr.status.trans hrun, hmov, hpr.pc.trans hpc, hpr.sp.trans hsp,
        hpr.dit.trans hdit, hpr.tpidrEl0.trans htp, hpr.exclFails.trans hex,
        hpr.fpcr.trans hfpcr, hpr.fpsr.trans hfpsr, hic, hlr', hx2', hx3', hcs',
        hcode', hreg', hrb'⟩⟩
    · -- Unified Cut step (`0x100c`) + Phase 2 (`0x1010..0x1030`) for BOTH real `s` and spliced `s₀`!
      intro s R st sCut tr₁ hPost _hrunCut _hpcCut htr₁
      rcases hPost with ⟨seed', hseedBytes, hOk, hrun, hmov, hpc, hsp, hdit, htp, hex, hfpcr, hfpsr, hic, hlr, hx2, hx3,
        hcs, hcode, hreg, hrb⟩
      have hseedEq : seed' = seed := by
        have h1 := bvWriteLeBytes_bvToLeBytes_64 0#64 seed'
        have h2 := bvWriteLeBytes_bvToLeBytes_64 0#64 seed
        rw [← h1, ← hseedBytes, h2]
      subst hseedEq
      have hsp0Eq : st.sp = cenv.sp := congrArg CallEnv.sp hOk.2.1
      have hlr0Eq : st.readReg64 Reg.lr = cenv.lr := congrArg CallEnv.lr hOk.2.1
      have hf3 : Program.noSyscalls.fetchMem sCut.mem 0x100c#64 = some iAnd4 :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 12)
          (w := 0x92400864#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf4 : Program.noSyscalls.fetchMem sCut.mem 0x1010#64 = some iMovSp :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 16)
          (w := 0x910003e5#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf5 : Program.noSyscalls.fetchMem sCut.mem 0x1014#64 = some iAdd5 :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 20)
          (w := 0x8b0400a5#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf6 : Program.noSyscalls.fetchMem sCut.mem 0x1018#64 = some iLdrb :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 24)
          (w := 0x394000a4#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf7 : Program.noSyscalls.fetchMem sCut.mem 0x101c#64 = some iTbz :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 28)
          (w := 0x36000063#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf8 : Program.noSyscalls.fetchMem sCut.mem 0x1020#64 = some iAdd0 :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 32)
          (w := 0x8b040040#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf9 : Program.noSyscalls.fetchMem sCut.mem 0x1024#64 = some iB :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 36)
          (w := 0x14000002#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf10 : Program.noSyscalls.fetchMem sCut.mem 0x1028#64 = some iEor0 :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 40)
          (w := 0xca040040#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf11 : Program.noSyscalls.fetchMem sCut.mem 0x102c#64 = some iAddSp :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 44)
          (w := 0x910043ff#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hf12 : Program.noSyscalls.fetchMem sCut.mem 0x1030#64 = some iRet :=
        (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 48)
          (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
      have hfs3 : Program.noSyscalls.fetchState sCut = some iAnd4 :=
        fetchState_of_fetchMem_synced hic hpc hf3
      have hrel3 : (execInst iAnd4 sCut).Rel (execInstPure iAnd4 sCut) := by
        simp [execInst, hmov, show execInstCore iAnd4 sCut = .det (execInstPure iAnd4 sCut) from rfl,
          ExecResult.Rel]
      refine ⟨⟨_, .exec hrun hfs3 (by decide) hrel3⟩, fun sAfter hsAfter => ?_⟩
      have hsAfter_eq := step_det_of_fetch hfs3 (by decide) hsAfter
      subst hsAfter_eq
      have heffCut : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
          sCut (execInstPure iAnd4 sCut) = [.pc 0x100c#64] := by
        simp [LeakageModel.stepEffects, stepEffects, hpc, hfs3, iAnd4, instEffects, instEffectsBase,
          isDitCovered, hdit]
      refine ⟨by rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heffCut]; rfl, ?_⟩
      rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heffCut]
      have hs4_eq : execInstPure iAnd4 sCut = (sCut.writeReg64 (.gpr 4#5) idx).advancePC := by
        simp [iAnd4, idx, execInstPure, execLogicalImm, evalLogical, CpuState.readReg,
          CpuState.writeReg, hx3]
      rw [hs4_eq]
      let s4 := (sCut.writeReg64 (.gpr 4#5) idx).advancePC
      have hs4_pc : s4.pc = 0x1010#64 := by
        simp [s4, CpuState.advancePC, CpuState.writeReg64, hpc]
      -- `0x1010`: `ADD X5, SP, #0`
      have hfs4 : Program.noSyscalls.fetchState s4 = some iMovSp :=
        fetchState_of_fetchMem_synced hic hs4_pc hf4
      refine modelStep_noSyscalls_exec hrun hfs4 (by decide) ?_
      have heff4 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s4
          (execInstPure iMovSp s4) = [.pc 0x1010#64] := by
        rw [LeakageModel.stepEffects, stepEffects, hfs4, hs4_pc]
        simp [s4, CpuState.advancePC, CpuState.writeReg64, iMovSp, instEffects,
          instEffectsBase, isDitCovered, hdit]
      have hs5_eq : execInstPure iMovSp s4 = (s4.writeReg64 (.gpr 5#5) spCut).advancePC := by
        have h0_12 : BitVec.zeroExtend 64 0#12 = 0#64 := rfl
        have hadd0 : (AddWithCarry64 spCut 0#64 false).1 = spCut := by
          simpa using addWithCarry64_add spCut 0#64
        have hsp4 : s4.readReg64 .sp = spCut := hsp
        simp [iMovSp, execInstPure, execAddSubImm, evalAddSub, CpuState.readReg,
          CpuState.writeReg, hsp4, h0_12, hadd0]
      rw [heff4, hs5_eq]
      let s5 := (s4.writeReg64 (.gpr 5#5) spCut).advancePC
      have hs5_pc : s5.pc = 0x1014#64 := by
        simp [s5, CpuState.advancePC, CpuState.writeReg64, hs4_pc]
      -- `0x1014`: `ADD X5, X5, X4`
      have hfs5 : Program.noSyscalls.fetchState s5 = some iAdd5 :=
        fetchState_of_fetchMem_synced hic hs5_pc hf5
      refine modelStep_noSyscalls_exec hrun hfs5 (by decide) ?_
      have heff5 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s5
          (execInstPure iAdd5 s5) = [.pc 0x1014#64] := by
        rw [LeakageModel.stepEffects, stepEffects, hfs5, hs5_pc]
        simp [s5, s4, CpuState.advancePC, CpuState.writeReg64, iAdd5, instEffects,
          instEffectsBase, isDitCovered, hdit]
      have hs6_eq : execInstPure iAdd5 s5 = (s5.writeReg64 (.gpr 5#5) (spCut + idx)).advancePC := by
        have hadd : (AddWithCarry64 spCut (shift64 idx .LSL 0) false).1 = spCut + idx := by
          simp only [shift64, Nat.zero_mod, BitVec.shiftLeft_zero]
          exact addWithCarry64_add spCut idx
        have hx5_5 : s5.readReg64 (.gpr 5#5) = spCut := by
          simp [s5, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write]
        have hx4_5 : s5.readReg64 (.gpr 4#5) = idx := by
          simp [s5, s4, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write]
        simp [iAdd5, execInstPure, execAddSubShift, shiftVal, evalAddSub,
          CpuState.readReg, CpuState.writeReg, hx5_5, hx4_5, hadd]
      rw [heff5, hs6_eq]
      let s6 := (s5.writeReg64 (.gpr 5#5) (spCut + idx)).advancePC
      have hs6_pc : s6.pc = 0x1018#64 := by
        simp [s6, CpuState.advancePC, CpuState.writeReg64, hs5_pc]
      -- `0x1018`: `LDRB W4, [X5]` (secret-indexed memory read from spliced stack buffer!)
      have hfs6 : Program.noSyscalls.fetchState s6 = some iLdrb :=
        fetchState_of_fetchMem_synced hic hs6_pc hf6
      refine modelStep_noSyscalls_exec hrun hfs6 (by decide) ?_
      have hidxLt : idx.toNat < 8 := by
        simp only [idx]
        have : (seed &&& 7#64).toNat = seed.toNat % 8 := by
          rw [BitVec.toNat_and]
          exact Nat.and_two_pow_sub_one_eq_mod seed.toNat 3
        omega
      have hsub1 : ∀ a, InRegion (spCut + idx) 1 a → InRegion spCut 16 a := by
        intro a ha
        simp only [InRegion] at ha ⊢
        have ha0 : a = spCut + idx := by
          have : (a - (spCut + idx)).toNat = 0 := by omega
          have : a - (spCut + idx) = 0#64 := BitVec.eq_of_toNat_eq this
          bv_omega
        subst ha0
        have : spCut + idx - spCut = idx := by bv_omega
        rw [this]; omega
      rcases memRegion_canRead_canWrite hreg hsub1 with ⟨hcr1, _⟩
      let selByte : BitVec 64 := ((bvToLeBytes seed 8).getD idx.toNat 0#8).zeroExtend 64
      have hreadByte : sCut.mem.read8 (spCut + idx) = (bvToLeBytes seed 8).getD idx.toNat 0#8 := by
        have hrb' : sCut.mem.readBytes spCut (bvToLeBytes seed 8).length = bvToLeBytes seed 8 := by
          simpa [spCut] using hrb
        have hidxOfNat : spCut + idx = spCut + BitVec.ofNat 64 idx.toNat := by simp
        rw [hidxOfNat]
        exact read8_of_readBytes (by simpa using hidxLt) hrb'
      have hs6_mem : s6.mem = sCut.mem := rfl
      have hs6_dit : s6.dit = true := hdit
      have hs6_x5 : s6.readReg64 (.gpr 5#5) = spCut + idx := by
        simp [s6, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.read, RegFile.write]
      have hs6_untag : s6.untagDataAddr (spCut + idx) = spCut + idx := by
        have h56 : (spCut + idx).toNat < 2 ^ 56 := by
          have hlo : 0x2000 ≤ cenv.sp.toNat := hvl.1
          have hhi : cenv.sp.toNat ≤ USER_VA_LIMIT := hvl.2
          have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
          have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
          simp only [spCut, BitVec.toNat_add, BitVec.toNat_sub, h16]
          omega
        unfold CpuState.untagDataAddr
        split
        · apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and]
          have hmask : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
          rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h56]
        · rfl
      have heff6 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s6
          (execInstPure iLdrb s6) = [.pc 0x1018#64, .memRead (spCut + idx) 1] := by
        rw [LeakageModel.stepEffects, stepEffects, hfs6, hs6_pc]
        simp [iLdrb, instEffects, instEffectsBase, isDitCovered, hs6_dit,
          checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hs6_x5,
          hs6_untag, hs6_mem, hcr1]
      have hs7_eq : execInstPure iLdrb s6 = (s6.writeReg64 (.gpr 4#5) selByte).advancePC := by
        have hzero : BitVec.setWidth 64 (sCut.mem.read8 (spCut + idx)) = selByte := by
          rw [hreadByte]
        have htr32 : BitVec.setWidth 64 (BitVec.setWidth 32 selByte) = selByte := by
          dsimp only [selByte]
          bv_omega
        simp [iLdrb, execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
          evalAddrMode, hs6_untag, hs6_mem, hs6_x5, Mem.readSized, hcr1, CpuState.writeReg, hzero, htr32]
      rw [heff6, hs7_eq]
      let s7 := (s6.writeReg64 (.gpr 4#5) selByte).advancePC
      have hs7_pc : s7.pc = 0x101c#64 := by
        simp [s7, CpuState.advancePC, CpuState.writeReg64, hs6_pc]
      -- `0x101c`: `TBZ X3, #0, .+12` (branches on bit 0 of spliced GPR `X3`!)
      have hfs7 : Program.noSyscalls.fetchState s7 = some iTbz :=
        fetchState_of_fetchMem_synced hic hs7_pc hf7
      refine modelStep_noSyscalls_exec hrun hfs7 (by decide) ?_
      have hx3_7 : s7.readReg64 (.gpr 3#5) = seed := by
        simpa [s7, s6, s5, s4, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.read, RegFile.write] using hx3
      -- Shared epilogue finisher from `0x102c` (`ADD SP, SP, #16; RET`)
      have finishEpilogue :
          ∀ (sEpi : State) (trEpi : List Effect) (resVal : BitVec 64),
            sEpi.status = .Running →
            sEpi.sve.pendingMovprfx = none →
            sEpi.pc = 0x102c#64 →
            sEpi.sp = spCut →
            sEpi.dit = true →
            sEpi.tpidrEl0 = cenv.tpidrEl0 →
            sEpi.exclFails = cenv.exclFails →
            sEpi.fpcr = cenv.fpcr →
            sEpi.fpsr = cenv.fpsr →
            CodeIcacheSynced (CodeBytesLoaded 0x1000#64 seedLookupBytes) sEpi.icache →
            sEpi.mem = sCut.mem →
            sEpi.readReg64 Reg.lr = cenv.lr →
            sEpi.readReg64 (.gpr 0#5) = resVal →
            CalleeSavedPreserved st sEpi →
            (bvToLeBytes (p ^^^ s.1) 8 = bvToLeBytes seed 8 → resVal = seedLookupFn p s) →
            ctTrace? (trEpi ++ [.pc 0x102c#64, .pc 0x1030#64]) =
              some (([.pc 0x1000#64, .pc 0x1004#64, .pc 0x1008#64, .memWrite spCut 8] ++
                [.pc 0x100c#64]) ++ t₂) →
            ModelStepReaches (.armFeatDit .callerEnabled) .noSyscalls ()
              (DeclassExitPost (.armFeatDit .callerEnabled) st
                (fun sf =>
                  SubroutineStop st sf ∧
                  (bvToLeBytes (p ^^^ s.1) 8 = bvToLeBytes seed 8 →
                    SubroutineOutcomeWith .sysvPreserveTpidr (seedLookupEnc.toSpec seedLookupFn)
                      ((), ⟨p, s⟩) R st sf))
                ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩ .Running
                (([.pc 0x1000#64, .pc 0x1004#64, .pc 0x1008#64, .memWrite spCut 8] ++
                  [.pc 0x100c#64]) ++ t₂))
              sEpi trEpi := by
        intro sEpi trEpi resVal hrunE hmovE hpcE hspE hditE htpE hexE hfpcrE hfpsrE hicE hmemE hlrE hx0E hcsE hres hctE
        have hfs11 : Program.noSyscalls.fetchState sEpi = some iAddSp :=
          fetchState_of_fetchMem_synced hicE hpcE (by rw [hmemE]; exact hf11)
        refine modelStep_noSyscalls_exec hrunE hfs11 (by decide) ?_
        have heff11 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
            sEpi (execInstPure iAddSp sEpi) = [.pc 0x102c#64] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs11, hpcE]
          simp [iAddSp, instEffects, instEffectsBase, isDitCovered, hditE]
        have hsE2_eq : execInstPure iAddSp sEpi = (sEpi.writeReg64 .sp cenv.sp).advancePC := by
          have h16_12 : BitVec.zeroExtend 64 16#12 = 16#64 := rfl
          have hadd16 : (AddWithCarry64 spCut 16#64 false).1 = cenv.sp := by
            rw [addWithCarry64_add]; simp only [spCut]; bv_omega
          have hsp_e : sEpi.readReg64 .sp = spCut := hspE
          simp [iAddSp, execInstPure, execAddSubImm, evalAddSub, CpuState.readReg,
            CpuState.writeReg, hsp_e, h16_12, hadd16]
        rw [heff11, hsE2_eq]
        let sE2 := (sEpi.writeReg64 .sp cenv.sp).advancePC
        have hsE2_pc : sE2.pc = 0x1030#64 := by
          simp [sE2, CpuState.advancePC, CpuState.writeReg64, hpcE]
        have hfs12 : Program.noSyscalls.fetchState sE2 = some iRet :=
          fetchState_of_fetchMem_synced hicE hsE2_pc
            (by simpa [sE2, CpuState.advancePC, CpuState.writeReg64, hmemE] using hf12)
        refine modelStep_noSyscalls_exec hrunE hfs12 (by decide) ?_
        have heff12 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
            sE2 (execInstPure iRet sE2) = [.pc 0x1030#64] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs12, hsE2_pc]
          simp [sE2, CpuState.advancePC, CpuState.writeReg64, iRet, instEffects,
            instEffectsBase, isDitCovered, hditE]
        rw [heff12]
        have hret : Returned st (execInstPure iRet sE2) := by
          have hlrSt : sEpi.regs.read 30#5 = st.regs.read 30#5 := hlrE.trans hlr0Eq.symm
          refine ⟨?_, ?_, hrunE⟩
          · simpa [iRet, execInstPure, CpuState.setPC, sE2, CpuState.advancePC, CpuState.writeReg64,
              CpuState.readReg64] using hlrSt
          · simp [iRet, execInstPure, CpuState.setPC, sE2, CpuState.advancePC, CpuState.writeReg64,
              hsp0Eq]
        refine .here ⟨⟨.inl hret, fun hveq => ?_⟩, hrunE, fun _ => ⟨?_, ?_⟩, ?_⟩
        · refine .inl ⟨hret, ⟨⟨hret.2.1, ?_⟩, trivial, ?_⟩, ?_⟩
          · simpa [CalleeSavedPreserved, calleeSavedVRegs, iRet, execInstPure, CpuState.setPC,
              sE2, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64] using hcsE
          · have htpSt : cenv.tpidrEl0 = st.tpidrEl0 := (congrArg CallEnv.tpidrEl0 hOk.2.1).symm
            simp [TpidrPolicy.Preserved, AbiPolicy.sysvPreserveTpidr, iRet, execInstPure,
              CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, htpE, htpSt]
          · have hx0F : (execInstPure iRet sE2).readReg64 .x0 = seedLookupFn p s := by
              rw [← hres hveq]
              simpa [iRet, execInstPure, CpuState.setPC, sE2, CpuState.advancePC,
                CpuState.writeReg64, CpuState.readReg64] using hx0E
            have hmemF : (execInstPure iRet sE2).mem = sCut.mem := by
              simp [iRet, execInstPure, CpuState.setPC, sE2, CpuState.advancePC,
                CpuState.writeReg64, hmemE]
            dsimp only [FnEncoding.toSpec, seedLookupEnc]
            rw [hmemF, hsp0Eq]
            exact sat_pure_sep_left_intro hx0F hreg
        · simp [LeakageModel.Exit, DitPolicy.Exit, iRet, execInstPure, CpuState.setPC,
            CpuState.advancePC, CpuState.writeReg64, hditE]
        · have hditCenv : cenv.dit = true := by
            have := congrArg CallEnv.dit hOk.2.1
            rw [← this]; exact hOk.2.2.1.1
          simp [ExitEnv.ofState, iRet, execInstPure, CpuState.setPC,
            CpuState.advancePC, CpuState.writeReg64, htpE, hditE, hexE, hfpcrE, hfpsrE, hditCenv]
        · simpa [List.append_assoc] using hctE
      have hs7_dit : s7.dit = true := hdit
      cases hbit : seed.getLsbD 0 with
      | true =>
        have hbit0 : seed[0] = true := hbit
        -- Odd seed (`TBZ` not taken → `0x1020`: `ADD X0, X2, X4; B .+8` → `0x102c`)
        have heff7 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s7
            (execInstPure iTbz s7) = [.pc 0x101c#64, .branch false] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs7, hs7_pc]
          simp [iTbz, instEffects, instEffectsBase, isDitCovered, hs7_dit, hx3_7, hbit0]
        have hs8_eq : execInstPure iTbz s7 = s7.advancePC := by
          simp [iTbz, execInstPure, hx3_7, hbit0]
        rw [heff7, hs8_eq]
        let s8 := s7.advancePC
        have hs8_pc : s8.pc = 0x1020#64 := by simp [s8, CpuState.advancePC, hs7_pc]
        -- `0x1020`: `ADD X0, X2, X4`
        have hfs8 : Program.noSyscalls.fetchState s8 = some iAdd0 :=
          fetchState_of_fetchMem_synced hic hs8_pc hf8
        refine modelStep_noSyscalls_exec hrun hfs8 (by decide) ?_
        have heff8 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s8
            (execInstPure iAdd0 s8) = [.pc 0x1020#64] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs8, hs8_pc]
          simp [s8, s7, s6, s5, s4, CpuState.advancePC, CpuState.writeReg64, iAdd0,
            instEffects, instEffectsBase, isDitCovered, hdit]
        have hs9_eq : execInstPure iAdd0 s8 = (s8.writeReg64 (.gpr 0#5) (s.2 + selByte)).advancePC := by
          have hadd : (AddWithCarry64 s.2 (shift64 selByte .LSL 0) false).1 = s.2 + selByte := by
            simp only [shift64, Nat.zero_mod, BitVec.shiftLeft_zero]
            exact addWithCarry64_add s.2 selByte
          have hx2_8 : s8.readReg64 (.gpr 2#5) = s.2 := by
            simpa [s8, s7, s6, s5, s4, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
              RegFile.read, RegFile.write] using hx2
          have hx4_8 : s8.readReg64 (.gpr 4#5) = selByte := by
            simp [s8, s7, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
              RegFile.read, RegFile.write]
          simp [iAdd0, execInstPure, execAddSubShift, shiftVal, evalAddSub, CpuState.readReg,
            CpuState.writeReg, hx2_8, hx4_8, hadd]
        rw [heff8, hs9_eq]
        let s9 := (s8.writeReg64 (.gpr 0#5) (s.2 + selByte)).advancePC
        have hs9_pc : s9.pc = 0x1024#64 := by
          simp [s9, CpuState.advancePC, CpuState.writeReg64, hs8_pc]
        -- `0x1024`: `B .+8` → `0x102c`
        have hfs9 : Program.noSyscalls.fetchState s9 = some iB :=
          fetchState_of_fetchMem_synced hic hs9_pc hf9
        refine modelStep_noSyscalls_exec hrun hfs9 (by decide) ?_
        have heff9 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s9
            (execInstPure iB s9) = [.pc 0x1024#64] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs9, hs9_pc]
          simp [s9, s8, s7, s6, s5, s4, CpuState.advancePC, CpuState.writeReg64, iB,
            instEffects, instEffectsBase, isDitCovered, hdit]
        rw [heff9]
        refine finishEpilogue (execInstPure iB s9) _ (s.2 + selByte) hrun hmov
          (by simp [iB, execInstPure, CpuState.setPC, hs9_pc])
          (by simp [iB, execInstPure, CpuState.setPC, s9, s8, s7, s6, s5, s4, CpuState.advancePC,
            CpuState.writeReg64, hsp, spCut])
          hdit htp hex hfpcr hfpsr hic rfl
          (by simpa [iB, execInstPure, CpuState.setPC, s9, s8, s7, s6, s5, s4, CpuState.advancePC,
            CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] using hlr)
          (by simp [iB, execInstPure, CpuState.setPC, s9, CpuState.advancePC, CpuState.writeReg64,
            CpuState.readReg64, RegFile.read, RegFile.write])
          (by simpa [CalleeSavedPreserved, calleeSavedVRegs, iB, execInstPure, CpuState.setPC,
            s9, s8, s7, s6, s5, s4, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write] using hcs)
          (fun hveq => by
            have hsEq : p ^^^ s.1 = seed := by
              have h1 := bvWriteLeBytes_bvToLeBytes_64 0#64 (p ^^^ s.1)
              have h2 := bvWriteLeBytes_bvToLeBytes_64 0#64 seed
              rw [← h1, hveq, h2]
            simp [seedLookupFn, hsEq, hbit0, selByte, idx])
          (by
            simp only [t₂, hbit, ↓reduceIte, List.append_assoc]
            exact ctTrace?_append_some htr₁ rfl)
      | false =>
        have hbit0 : seed[0] = false := hbit
        -- Even seed (`TBZ` taken → `0x1028`: `EOR X0, X2, X4` → `0x102c`)
        have heff7 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s7
            (execInstPure iTbz s7) = [.pc 0x101c#64, .branch true] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs7, hs7_pc]
          simp [iTbz, instEffects, instEffectsBase, isDitCovered, hs7_dit, hx3_7, hbit0]
        have hs8_eq : execInstPure iTbz s7 = s7.setPC (0x101c#64 + 12#64) := by
          simp [iTbz, execInstPure, hx3_7, hbit0, hs7_pc]
        rw [heff7, hs8_eq]
        let s8 := s7.setPC (0x101c#64 + 12#64)
        have hs8_pc : s8.pc = 0x1028#64 := by simp [s8, CpuState.setPC]
        -- `0x1028`: `EOR X0, X2, X4`
        have hfs10 : Program.noSyscalls.fetchState s8 = some iEor0 :=
          fetchState_of_fetchMem_synced hic hs8_pc hf10
        refine modelStep_noSyscalls_exec hrun hfs10 (by decide) ?_
        have heff8 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s8
            (execInstPure iEor0 s8) = [.pc 0x1028#64] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs10, hs8_pc]
          simp [s8, s7, s6, s5, s4, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
            iEor0, instEffects, instEffectsBase, isDitCovered, hdit]
        have hs9_eq : execInstPure iEor0 s8 = (s8.writeReg64 (.gpr 0#5) (s.2 ^^^ selByte)).advancePC := by
          have hx2_8 : s8.readReg64 (.gpr 2#5) = s.2 := by
            simpa [s8, s7, s6, s5, s4, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
              CpuState.readReg64, RegFile.read, RegFile.write] using hx2
          have hx4_8 : s8.readReg64 (.gpr 4#5) = selByte := by
            simp [s8, s7, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
              CpuState.readReg64, RegFile.read, RegFile.write]
          simp [iEor0, execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
            CpuState.readReg, CpuState.writeReg, hx2_8, hx4_8]
        rw [heff8, hs9_eq]
        refine finishEpilogue ((s8.writeReg64 (.gpr 0#5) (s.2 ^^^ selByte)).advancePC) _
          (s.2 ^^^ selByte) hrun hmov
          (by simp [CpuState.advancePC, CpuState.writeReg64, hs8_pc])
          (by simp [s8, s7, s6, s5, s4, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
            hsp, spCut])
          hdit htp hex hfpcr hfpsr hic rfl
          (by simpa [s8, s7, s6, s5, s4, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
            CpuState.readReg64, RegFile.read, RegFile.write] using hlr)
          (by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write])
          (by simpa [CalleeSavedPreserved, calleeSavedVRegs, s8, s7, s6, s5, s4, CpuState.setPC,
            CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write] using hcs)
          (fun hveq => by
            have hsEq : p ^^^ s.1 = seed := by
              have h1 := bvWriteLeBytes_bvToLeBytes_64 0#64 (p ^^^ s.1)
              have h2 := bvWriteLeBytes_bvToLeBytes_64 0#64 seed
              rw [← h1, hveq, h2]
            simp [seedLookupFn, hsEq, hbit0, selByte, idx])
          (by
            simp only [t₂, hbit, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
            exact ctTrace?_append_some htr₁ rfl)

/-! ## 4. Positive Test 3: Two-Cut Composition via `subroutine_ct_declass_of_phases` -/

/-- Variable-length two-cut subroutine at `0x1000` (8 instructions):
    - `0x1000`: `EOR X3, X0, X1` (`0xca010003`) — constant-time tag difference
    - `0x1004`: `CBZ X3, .+20` (`0xb40000a3`) — **Cut 1**: `(0x1004#64, .branch false)` → `0x1018`
    - `0x1008`: `MOVZ X4, #1` (`0xd2800024`) — non-cut step between Cut 1 and Cut 2 (`bind_avoiding`)
    - `0x100c`: `TBZ X2, #0, .+8` (`0x36000042`) — **Cut 2**: `(0x100c#64, .value [⟨0, 8, .gpr 2#5⟩])`
    - `0x1010`: `EOR X0, X0, X2` (`0xca020000`) — odd-payload path
    - `0x1014`: `RET` (`0xd65f03c0`)
    - `0x1018`: `MOVZ X0, #0` (`0xd2800000`) — tag-match early-exit path (only 1 cut fires)
    - `0x101c`: `RET` (`0xd65f03c0`) -/
def twoCutBytes : List (BitVec 8) :=
  leBytes32 0xca010003#32 ++ leBytes32 0xb40000a3#32 ++
  leBytes32 0xd2800024#32 ++ leBytes32 0x36000042#32 ++
  leBytes32 0xca020000#32 ++ leBytes32 0xd65f03c0#32 ++
  leBytes32 0xd2800000#32 ++ leBytes32 0xd65f03c0#32

/-- Static two-site `CutMap`: Cut 1 `.branch` at `0x1004`, Cut 2 `.value` (`X2`) at `0x100c`. -/
def twoCutSites : CutMap :=
  [(0x1004#64, .branch false), (0x100c#64, .value [⟨0, 8, .gpr 2#5⟩])]

/-- Functional specification for `twoCutBytes`. -/
def twoCutFn (p : BitVec 64) (s : BitVec 64 × BitVec 64) : BitVec 64 :=
  if s.1 == p then 0#64 else if s.2.getLsbD 0 then p ^^^ s.2 else p

/-- Variable-length two-cut leakage specification: declassifies `[.bit true]` on tag match, and
    `[.bit false, .bytes (bvToLeBytes s.2 8)]` on tag mismatch. -/
def twoCutLeak (p : BitVec 64) (s : BitVec 64 × BitVec 64) : List Declass :=
  if s.1 == p then [.bit true] else [.bit false, .bytes (bvToLeBytes s.2 8)]

private theorem twoCutEnc_totalOnSecrets :
    tagCheckEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 twoCutBytes) 0x1000#64 := by
  let m := mkRxMem 0x1000#64 twoCutBytes
  refine ⟨⟨0#64⟩, fun _ => ⟨(0#64, 0#64)⟩, ⟨(), trivial⟩, fun _ => ⟨0x2000#64, (), by decide, trivial⟩, ?_, ?_⟩
  · intro sp () p hsp _
    let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
    have hcpu0 : (LeakageModel.armFeatDit .callerEnabled).entryCpu cpu0 := ⟨by decide, rfl⟩
    refine ⟨0#64, 0#32, cpu0, (), fun lr dit exclFails fpsr hdit s =>
      ⟨mkTripleRegState m { sp, lr, tpidrEl0 := 0#64, dit, exclFails, fpcr := 0#32, fpsr, cpu := cpu0 } p s.1 s.2, emp, ?_, rfl, ?_⟩⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkTripleRegState_cenv m _ p s.1 s.2, ⟨hdit, hcpu0⟩,
        ⟨mkRxMem_userVa _ _ (by decide), ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
        mkRxMem_loaded _ _ (by decide), fun _ _ => rfl⟩
      simp [CpuState.spAligned, mkTripleRegState, CpuState.writeReg64, hsp]
    · exact sat_pure_sep_emp _
        ⟨mkTripleRegState_x0 .., mkTripleRegState_x1 .., mkTripleRegState_x2 ..⟩
  · intro cenv () () p _ _ s0₁ _ ⟨⟨_, _, hsp, _⟩, hcenv, ⟨hdit, hcpu⟩, hwf, _, _⟩ _ _ s₂
    have hsp' : (cenv.sp &&& 0b1111#64) = 0#64 := by
      have : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv
      simpa [CpuState.spAligned, this] using hsp
    have hdit' : (LeakageModel.armFeatDit .callerEnabled).entryDit cenv.dit := by
      have : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv
      rwa [← this]
    have hcpu' : (LeakageModel.armFeatDit .callerEnabled).entryCpu cenv.cpu := by
      have : s0₁.cpu = cenv.cpu := congrArg CallEnv.cpu hcenv
      rwa [← this]
    have hfpcr' : cenv.fpcr = 0#32 := (congrArg CallEnv.fpcr hcenv).symm.trans hwf.2.2.2
    refine ⟨mkTripleRegState m cenv p s₂.1 s₂.2, emp, ?_, rfl, ?_⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkTripleRegState_cenv m cenv p s₂.1 s₂.2, ⟨hdit', hcpu'⟩,
        ⟨mkRxMem_userVa _ _ (by decide), ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, hfpcr'⟩,
        mkRxMem_loaded _ _ (by decide), fun _ _ => rfl⟩
      simp [CpuState.spAligned, mkTripleRegState, CpuState.writeReg64, hsp']
    · exact sat_pure_sep_emp _
        ⟨mkTripleRegState_x0 .., mkTripleRegState_x1 .., mkTripleRegState_x2 ..⟩

/-- Positive test 3: proves `ComputesCTDeclass` for the variable-length two-cut subroutine
    `twoCutBytes` using `subroutine_ct_declass_of_phases`, `DeclassReaches.branchCut`,
    `DeclassReaches.bind_avoiding`, and `DeclassReaches.valueCut`. -/
theorem twoCut_computesCTDeclass :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 twoCutBytes) 0x1000#64
      twoCutFn twoCutLeak tagCheckEnc := by
  let iEor3 := Instr.logicalShift .W64 .EOR (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .LSL 0
  let iCbz := Instr.cbz .W64 false (.gpr 3#5) 20#64
  let iMov4 := Instr.moveWide .W64 .MOVZ (.gpr 4#5) 1#16 0
  let iTbz := Instr.tbz .W32 false (.gpr 2#5) 0 8#64
  let iEor0 := Instr.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0
  let iMov0 := Instr.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
  let iRet := Instr.ret (.gpr 30#5)
  let MidInv : Unit → CallEnv → Unit → Unit → (p : BitVec 64) →
      (BitVec 64 × BitVec 64) → SepProp → State → State → Prop :=
    fun _ cenv _ _ p s R st st_cut =>
      st_cut = (st.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC ∧
      CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded 0x1000#64 twoCutBytes)
        0x1000#64 WellFormedEntry cenv st ∧
      (st.mem ⊨ (tagCheckEnc.toSpec twoCutFn).pre ((), ⟨p, s⟩) st ∗ R)
  refine ⟨twoCutEnc_totalOnSecrets, subroutine_ct_declass_of_phases twoCutSites MidInv ?_⟩
  intro () _ cenv () () p _
  refine ⟨[.pc 0x1000#64], traceAvoidsSites_of_bool (by decide), ?_, ?_⟩
  · -- Shared preamble (`0x1000` → `0x1004`): `EOR X3, X0, X1`
    intro s R st hOk _ hPre
    have hOkCopy := hOk
    rcases hOk with ⟨⟨hpc, hrun, _, hmov⟩, hcenv, ⟨hdit, _⟩, _, hcode, hic⟩
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1, _⟩, _⟩
    have hf0 : Program.noSyscalls.fetchMem st.mem 0x1000#64 = some iEor3 :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xca010003#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hfs0 : Program.noSyscalls.fetchState st = some iEor3 :=
      fetchState_of_fetchMem_synced hic hpc hf0
    refine modelStep_noSyscalls_exec hrun hfs0 (by decide) ?_
    have hexec : execInstPure iEor3 st = (st.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC := by
      simp [iEor3, execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg,
        CpuState.writeReg, show st.readReg64 (.gpr 0#5) = p from hx0,
        show st.readReg64 (.gpr 1#5) = s.1 from hx1]
    have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls st
        (execInstPure iEor3 st) = [.pc 0x1000#64] := by
      simp [LeakageModel.stepEffects, stepEffects, hpc, hfs0, iEor3, instEffects, instEffectsBase,
        isDitCovered, show st.dit = true from hdit]
    rw [heff0, hexec]
    exact .here ⟨⟨rfl, hOkCopy, hPre⟩, rfl⟩
  · rintro vs ⟨sWit, rfl⟩
    dsimp only [twoCutLeak]
    cases hmatch : (sWit.1 == p) with
    | true =>
      -- 1-cut branch (`vs = [.bit true]`): branch to `0x1018` (`MOVZ X0, #0; RET`)
      simp only [↓reduceIte]
      let t_tail : List Effect := [.pc 0x1004#64, .branch true, .pc 0x1018#64, .pc 0x101c#64]
      have runMatch :
          ∀ (splice : Bool) (s : BitVec 64 × BitVec 64) (R : SepProp) (st st_cut : State)
            (tr_pre : List Effect),
            (splice = false → twoCutLeak p s = [.bit true]) →
            MidInv () cenv () () p s R st st_cut →
            ctTrace? tr_pre = some [.pc 0x1000#64] →
            DeclassReaches (.armFeatDit .callerEnabled) .noSyscalls () twoCutSites splice
              (DeclassExitPost (.armFeatDit .callerEnabled) st
                (fun sf => SubroutineStop st sf ∧
                  (splice = false →
                    SubroutineOutcomeWith .sysvPreserveTpidr (tagCheckEnc.toSpec twoCutFn) ((), ⟨p, s⟩) R st sf))
                ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩ .Running ([.pc 0x1000#64] ++ t_tail))
              [.bit true] st_cut tr_pre := by
        intro splice s R st st_cut tr_pre hlk ⟨hcutEq, hOk, hPre⟩ htr₁
        rcases hOk with ⟨⟨hpc0, hrun0, _, hmov0⟩, hcenv, ⟨hdit, _⟩, _, hcode, hic0⟩
        have hmovCut : st_cut.sve.pendingMovprfx = none := by rw [hcutEq]; exact hmov0
        have hrunCut : st_cut.status = .Running := by rw [hcutEq]; exact hrun0
        have hpcCut : st_cut.pc = 0x1004#64 := by simp [hcutEq, CpuState.advancePC, CpuState.writeReg64, hpc0]
        have hditCut : st_cut.dit = true := by rw [hcutEq]; exact hdit
        have hmemCut : st_cut.mem = st.mem := by rw [hcutEq]; rfl
        have hicCut : CodeIcacheSynced (CodeBytesLoaded 0x1000#64 twoCutBytes) st_cut.icache := by
          rw [hcutEq]; exact hic0
        have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some iCbz :=
          (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
            (w := 0xb40000a3#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
        have hf6 : Program.noSyscalls.fetchMem st.mem 0x1018#64 = some iMov0 :=
          (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 24)
            (w := 0xd2800000#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
        have hf7 : Program.noSyscalls.fetchMem st.mem 0x101c#64 = some iRet :=
          (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 28)
            (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
        have hbr : condBranchInfo? st_cut iCbz = some ((p ^^^ s.1) == 0#64, 20#64) := by
          simp [condBranchInfo?, hmov0, iCbz, hcutEq, CpuState.readReg, CpuState.advancePC,
            CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
        have hchk : splice = false → ((p ^^^ s.1) == 0#64) = (true != false) := fun hsp => by
          have hl := hlk hsp
          simp only [twoCutLeak] at hl
          cases hm : (s.1 == p) <;> simp [hm] at hl
          rw [xor_eq_zero_iff_eq, hm]; rfl
        refine DeclassReaches.branchCut (invert := false) hrunCut hpcCut
          (by simp [twoCutSites, CutMap.lookup])
          (fetchState_of_fetchMem_synced hicCut hpcCut (by rw [hmemCut]; exact hf1)) hbr hchk ?_
        have hfeRaw : forcedBranchEffects (.armFeatDit .callerEnabled) st_cut
            (st_cut.setPC (0x1004#64 + 20#64)) iCbz true = [.pc 0x1004#64, .branch true] := by
          rw [forcedBranchEffects_of_dit _ _ _ _ _ hditCut, hpcCut]
        change DeclassReaches _ _ _ _ _ _ [] (st_cut.setPC (0x1004#64 + 20#64))
          (tr_pre ++ forcedBranchEffects (.armFeatDit .callerEnabled) st_cut
            (st_cut.setPC (0x1004#64 + 20#64)) iCbz true)
        rw [hfeRaw]
        refine DeclassReaches.of_modelStepReaches_ctTrace_avoiding
          (t_pfx := [.pc 0x1000#64, .pc 0x1004#64, .branch true])
          (t_suf := [.pc 0x1018#64, .pc 0x101c#64])
          (ctTrace?_append_some htr₁ rfl) (traceAvoidsSites_of_bool (by decide))
          (fun _ _ hd => hd.2.2.2) ?_
        let sA := st_cut.setPC (0x1004#64 + 20#64)
        have hpcA : sA.pc = 0x1018#64 := by simp [sA, CpuState.setPC]
        have hfs6 : Program.noSyscalls.fetchState sA = some iMov0 :=
          fetchState_of_fetchMem_synced hicCut hpcA (hmemCut ▸ hf6)
        refine modelStep_noSyscalls_exec hrunCut hfs6 (by decide) ?_
        have heff6 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls sA
            (execInstPure iMov0 sA) = [.pc 0x1018#64] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs6, hpcA]
          simp [sA, CpuState.setPC, iMov0, instEffects, instEffectsBase,
            isDitCovered, hditCut]
        have hexec6 : execInstPure iMov0 sA = (sA.writeReg64 (.gpr 0#5) 0#64).advancePC := by
          simp [iMov0, execInstPure, CpuState.writeReg]
        rw [heff6, hexec6]
        let sB := (sA.writeReg64 (.gpr 0#5) 0#64).advancePC
        have hpcB : sB.pc = 0x101c#64 := by simp [sB, CpuState.advancePC, CpuState.writeReg64, hpcA]
        have hfs7 : Program.noSyscalls.fetchState sB = some iRet :=
          fetchState_of_fetchMem_synced hicCut hpcB (hmemCut ▸ hf7)
        refine modelStep_noSyscalls_exec hrunCut hfs7 (by decide) ?_
        have heff7 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls sB
            (execInstPure iRet sB) = [.pc 0x101c#64] := by
          rw [LeakageModel.stepEffects, stepEffects, hfs7, hpcB]
          simp [sB, sA, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
            iRet, instEffects, instEffectsBase, isDitCovered, hditCut]
        rw [heff7]
        have hret : Returned st (execInstPure iRet sB) := by
          refine ⟨?_, ?_, hrunCut⟩
          · simp [iRet, execInstPure, CpuState.setPC, sB, sA, CpuState.advancePC,
              CpuState.writeReg64, hcutEq, CpuState.readReg64, RegFile.read, RegFile.write]
          · simp [iRet, execInstPure, CpuState.setPC, sB, sA, CpuState.advancePC,
              CpuState.writeReg64, hcutEq]
        refine .here ⟨⟨.inl hret, fun hsp => ?_⟩, hrunCut, fun _ => ⟨?_, ?_⟩, ?_⟩
        · have hm : (s.1 == p) = true := by
            have hl := hlk hsp; simp only [twoCutLeak] at hl
            cases h' : (s.1 == p) <;> simp [h'] at hl; rfl
          refine .inl ⟨hret, ⟨⟨hret.2.1, ?_⟩, trivial, ?_⟩, ?_⟩
          · simp [CalleeSavedPreserved, calleeSavedVRegs, iRet, execInstPure, CpuState.setPC,
              sA, CpuState.advancePC, CpuState.writeReg64, hcutEq, CpuState.readReg64,
              RegFile.read, RegFile.write]
          · simp [TpidrPolicy.Preserved, AbiPolicy.sysvPreserveTpidr, iRet, execInstPure,
              CpuState.setPC, sA, CpuState.advancePC, CpuState.writeReg64, hcutEq]
          · have hx0' : (execInstPure iRet sB).readReg64 .x0 = twoCutFn p s := by
              simp [twoCutFn, hm, iRet, execInstPure, CpuState.setPC, sB, sA, CpuState.advancePC,
                CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
            have hmemF : (execInstPure iRet sB).mem = st.mem := by
              simp [iRet, execInstPure, CpuState.setPC, sB, sA, CpuState.advancePC,
                CpuState.writeReg64, hmemCut]
            rw [hmemF]
            exact (sat_pure_sep_elim hPre hx0').2
        · simp [LeakageModel.Exit, DitPolicy.Exit, iRet, execInstPure, CpuState.setPC, sA,
            CpuState.advancePC, CpuState.writeReg64, hditCut]
        · cases hcenv
          simp [ExitEnv.ofState, CallEnv.ofState, iRet, execInstPure, CpuState.setPC, sA,
            CpuState.advancePC, CpuState.writeReg64, hcutEq]
        · simp only [t_tail, List.append_assoc]
          exact ctTrace?_append_some htr₁ rfl
      exact ⟨t_tail, ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running,
        fun s R st st_cut tr_pre hlk hMid htr₁ =>
          (runMatch false s R st st_cut tr_pre (fun _ => hlk) hMid htr₁).mono
            fun _ _ hd => ⟨hd.1.2 rfl, hd.2.1, hd.2.2.1, hd.2.2.2⟩,
        fun s₀ R₀ st₀ st₀_cut tr_pre hMid htr₁ =>
          (runMatch true s₀ R₀ st₀ st₀_cut tr_pre (fun h => by cases h) hMid htr₁).mono
            fun _ _ hd => ⟨hd.1.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩⟩
    | false =>
      -- 2-cut branch (`vs = [.bit false, .bytes (bvToLeBytes sWit.2 8)]`):
      -- Cut 1 (`0x1004`, `.branch`) → `bind_avoiding` (`0x1008`, `MOVZ X4, #1`) →
      -- Cut 2 (`0x100c`, `.value X2`) → `TBZ` + (`EOR X0, X0, X2` if odd) + `RET`!
      simp only [Bool.false_eq_true, ↓reduceIte]
      let b0 := sWit.2.getLsbD 0
      let t_after2 : List Effect :=
        if b0 then [.pc 0x1010#64, .pc 0x1014#64] else [.pc 0x1014#64]
      let t_tail : List Effect :=
        [.pc 0x1004#64, .branch false, .pc 0x1008#64, .pc 0x100c#64, .branch (!b0)] ++ t_after2
      have havAfter2 : traceAvoidsSites twoCutSites t_after2 := by
        dsimp only [t_after2]
        cases b0 <;> exact traceAvoidsSites_of_bool (by decide)
      have runMismatch :
          ∀ (splice : Bool) (s : BitVec 64 × BitVec 64) (R : SepProp) (st st_cut : State)
            (tr_pre : List Effect),
            (splice = false → twoCutLeak p s = [.bit false, .bytes (bvToLeBytes sWit.2 8)]) →
            MidInv () cenv () () p s R st st_cut →
            ctTrace? tr_pre = some [.pc 0x1000#64] →
            DeclassReaches (.armFeatDit .callerEnabled) .noSyscalls () twoCutSites splice
              (DeclassExitPost (.armFeatDit .callerEnabled) st
                (fun sf => SubroutineStop st sf ∧
                  (splice = false →
                    SubroutineOutcomeWith .sysvPreserveTpidr (tagCheckEnc.toSpec twoCutFn) ((), ⟨p, s⟩) R st sf))
                ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩ .Running ([.pc 0x1000#64] ++ t_tail))
              [.bit false, .bytes (bvToLeBytes sWit.2 8)] st_cut tr_pre := by
        intro splice s R st st_cut tr_pre hlk ⟨hcutEq, hOk, hPre⟩ htr₁
        rcases hOk with ⟨⟨hpc0, hrun0, _, hmov0⟩, hcenv, ⟨hdit, _⟩, _, hcode, hic0⟩
        rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, _hx1, hx2⟩, _⟩
        have hmovCut : st_cut.sve.pendingMovprfx = none := by rw [hcutEq]; exact hmov0
        have hrunCut : st_cut.status = .Running := by rw [hcutEq]; exact hrun0
        have hpcCut : st_cut.pc = 0x1004#64 := by simp [hcutEq, CpuState.advancePC, CpuState.writeReg64, hpc0]
        have hditCut : st_cut.dit = true := by rw [hcutEq]; exact hdit
        have hmemCut : st_cut.mem = st.mem := by rw [hcutEq]; rfl
        have hicCut : CodeIcacheSynced (CodeBytesLoaded 0x1000#64 twoCutBytes) st_cut.icache := by
          rw [hcutEq]; exact hic0
        have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some iCbz :=
          (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
            (w := 0xb40000a3#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
        have hf2 : Program.noSyscalls.fetchMem st.mem 0x1008#64 = some iMov4 :=
          (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 8)
            (w := 0xd2800024#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
        have hf3 : Program.noSyscalls.fetchMem st.mem 0x100c#64 = some iTbz :=
          (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 12)
            (w := 0x36000042#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
        have hf4 : Program.noSyscalls.fetchMem st.mem 0x1010#64 = some iEor0 :=
          (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 16)
            (w := 0xca020000#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
        have hf5 : Program.noSyscalls.fetchMem st.mem 0x1014#64 = some iRet :=
          (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 20)
            (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
        have hbr : condBranchInfo? st_cut iCbz = some ((p ^^^ s.1) == 0#64, 20#64) := by
          simp [condBranchInfo?, hmov0, iCbz, hcutEq, CpuState.readReg, CpuState.advancePC,
            CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
        have hrealInfo : splice = false → (s.1 == p) = false ∧ s.2 = sWit.2 := fun hsp => by
          have hl := hlk hsp
          simp only [twoCutLeak] at hl
          cases hm : (s.1 == p) with
          | true => simp [hm] at hl
          | false =>
            simp only [hm, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, Declass.bytes.injEq,
              true_and, and_true] at hl
            have h1 := bvWriteLeBytes_bvToLeBytes_64 0#64 s.2
            have h2 := bvWriteLeBytes_bvToLeBytes_64 0#64 sWit.2
            exact ⟨rfl, by rw [← h1, hl, h2]⟩
        -- Cut 1 (`0x1004`, `.branch false`, `taken = false`)
        refine DeclassReaches.branchCut (invert := false) hrunCut hpcCut
          (by simp [twoCutSites, CutMap.lookup])
          (fetchState_of_fetchMem_synced hicCut hpcCut (by rw [hmemCut]; exact hf1)) hbr
          (fun hsp => by rw [xor_eq_zero_iff_eq, (hrealInfo hsp).1]; rfl) ?_
        have hfeRaw : forcedBranchEffects (.armFeatDit .callerEnabled) st_cut
            st_cut.advancePC iCbz false = [.pc 0x1004#64, .branch false] := by
          rw [forcedBranchEffects_of_dit _ _ _ _ _ hditCut, hpcCut]
        change DeclassReaches _ _ _ _ _ _ [.bytes (bvToLeBytes sWit.2 8)] st_cut.advancePC
          (tr_pre ++ forcedBranchEffects (.armFeatDit .callerEnabled) st_cut
            st_cut.advancePC iCbz false)
        rw [hfeRaw]
        -- Intermediate non-cut phase (`0x1008` → `0x100c`): `MOVZ X4, #1` via `bind_avoiding`
        let sMid := (st_cut.advancePC.writeReg64 (.gpr 4#5) 1#64).advancePC
        refine DeclassReaches.bind_avoiding
          (mid := fun sm trm => sm = sMid ∧
            ctTrace? trm = some ([.pc 0x1000#64, .pc 0x1004#64, .branch false] ++ [.pc 0x1008#64]))
          (ctTrace?_append_some htr₁ rfl) (traceAvoidsSites_of_bool (by decide))
          (fun _ _ hm => hm.2) ?_ ?_
        · have hpcA : st_cut.advancePC.pc = 0x1008#64 := by simp [CpuState.advancePC, hpcCut]
          have hfs2 : Program.noSyscalls.fetchState st_cut.advancePC = some iMov4 :=
            fetchState_of_fetchMem_synced hicCut hpcA (hmemCut ▸ hf2)
          refine modelStep_noSyscalls_exec hrunCut hfs2 (by decide) ?_
          have heff2 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
              st_cut.advancePC (execInstPure iMov4 st_cut.advancePC) = [.pc 0x1008#64] := by
            rw [LeakageModel.stepEffects, stepEffects, hfs2, hpcA]
            simp [CpuState.advancePC, iMov4, instEffects, instEffectsBase,
              isDitCovered, hditCut]
          have hexec2 : execInstPure iMov4 st_cut.advancePC = sMid := by
            simp [sMid, iMov4, execInstPure, CpuState.writeReg]
          rw [heff2, hexec2]
          exact .here ⟨rfl, by
            simpa [List.append_assoc] using ctTrace?_append_some htr₁
              (show ctTrace? [.pc 0x1004#64, .branch false, .pc 0x1008#64] =
                some [.pc 0x1004#64, .branch false, .pc 0x1008#64] from rfl)⟩
        · rintro _ trMid ⟨rfl, htrMid⟩
          -- Cut 2 (`0x100c`, `.value [⟨0, 8, .gpr 2#5⟩]`): check on real, splice on dummy!
          let bs := bvToLeBytes sWit.2 8
          let sCut : State := if splice then sMid.writeReg64 (.gpr 2#5) sWit.2 else sMid
          have hrunMid : sMid.status = .Running := hrunCut
          have hpcMid : sMid.pc = 0x100c#64 := by
            simp [sMid, CpuState.advancePC, CpuState.writeReg64, hpcCut]
          have hact : if splice then spliceCopies? sMid [⟨0, 8, .gpr 2#5⟩] bs = some sCut
              else checkCopies sMid [⟨0, 8, .gpr 2#5⟩] bs = true ∧ sCut = sMid := by
            cases splice with
            | false =>
              have hx2Mid : sMid.readReg64 (.gpr 2#5) = sWit.2 := by
                have h2 : sMid.readReg64 (.gpr 2#5) = s.2 := by
                  simpa [sMid, hcutEq, CpuState.advancePC, CpuState.writeReg64,
                    CpuState.readReg64, RegFile.read, RegFile.write] using hx2
                exact h2.trans (hrealInfo rfl).2
              have htake : (bs.drop 0).take 8 = bs := by
                rw [List.drop_zero, List.take_of_length_le (by simp [bs])]
              exact ⟨checkCopies_of_single_gpr (by decide) (by omega) (by omega) (by simp [bs])
                (by rw [htake, hx2Mid]), rfl⟩
            | true =>
              have hsp0 := spliceCopies?_of_single_gpr (s := sMid) (srcOff := 0) (len := 8)
                (idx := 2#5) (bs := bs) (by decide) (by omega) (by omega) (by simp [bs])
              have htake : (bs.drop 0).take 8 = bs := by
                rw [List.drop_zero, List.take_of_length_le (by simp [bs])]
              rw [htake] at hsp0
              simpa [sCut, bs, bvWriteLeBytes_bvToLeBytes_64] using hsp0
          have hrunSCut : sCut.status = .Running := by cases splice <;> exact hrunMid
          have hmovSCut : sCut.sve.pendingMovprfx = none := by cases splice <;> exact hmovCut
          have hpcSCut : sCut.pc = 0x100c#64 := by cases splice <;> exact hpcMid
          have hditSCut : sCut.dit = true := by cases splice <;> exact hditCut
          have hmemSCut : sCut.mem = st.mem := by cases splice <;> exact hmemCut
          have hicSCut : CodeIcacheSynced (CodeBytesLoaded 0x1000#64 twoCutBytes) sCut.icache := by
            cases splice <;> exact hicCut
          have hx0SCut : sCut.readReg64 (.gpr 0#5) = p := by
            cases splice <;>
              simpa [sCut, sMid, hcutEq, CpuState.advancePC, CpuState.writeReg64,
                CpuState.readReg64, RegFile.read, RegFile.write] using hx0
          have hx2SCut : sCut.readReg64 (.gpr 2#5) = sWit.2 := by
            cases splice with
            | false =>
              have h2 : sMid.readReg64 (.gpr 2#5) = s.2 := by
                simpa [sMid, hcutEq, CpuState.advancePC, CpuState.writeReg64,
                  CpuState.readReg64, RegFile.read, RegFile.write] using hx2
              exact h2.trans (hrealInfo rfl).2
            | true =>
              simp [sCut, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
          have hfs3 : Program.noSyscalls.fetchState sCut = some iTbz :=
            fetchState_of_fetchMem_synced hicSCut hpcSCut (by rw [hmemSCut]; exact hf3)
          have hrel3 : (execInst iTbz sCut).Rel (execInstPure iTbz sCut) := by
            simp [execInst, hmovSCut, show execInstCore iTbz sCut = .det (execInstPure iTbz sCut) from rfl,
              ExecResult.Rel]
          refine DeclassReaches.valueCut (sCut := sCut) hrunMid hpcMid
            (by simp [twoCutSites, CutMap.lookup]) hact
            ⟨_, .exec hrunSCut hfs3 (by decide) hrel3⟩
            fun sAfter hsAfter => ?_
          have hsAfter_eq := step_det_of_fetch hfs3 (by decide) hsAfter
          subst hsAfter_eq
          have hEffTbz : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
              sCut (execInstPure iTbz sCut) = [.pc 0x100c#64, .branch (!b0)] := by
            rw [LeakageModel.stepEffects, stepEffects, hfs3, hpcSCut]
            simp [iTbz, instEffects, instEffectsBase, isDitCovered, hditSCut, hx2SCut, b0]
          rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, hEffTbz]
          have htrCut2 : ctTrace? (trMid ++ [.pc 0x100c#64, .branch (!b0)]) =
              some ([.pc 0x1000#64, .pc 0x1004#64, .branch false, .pc 0x1008#64,
                .pc 0x100c#64, .branch (!b0)]) := by
            simpa [List.append_assoc] using ctTrace?_append_some htrMid
              (show ctTrace? [.pc 0x100c#64, .branch (!b0)] = some [.pc 0x100c#64, .branch (!b0)] from rfl)
          refine DeclassReaches.of_modelStepReaches_ctTrace_avoiding
            (t_pfx := [.pc 0x1000#64, .pc 0x1004#64, .branch false, .pc 0x1008#64,
              .pc 0x100c#64, .branch (!b0)])
            (t_suf := t_after2) htrCut2 havAfter2
            (fun _ _ hd => by simpa [t_tail, List.append_assoc] using hd.2.2.2) ?_
          cases hb0 : b0 with
          | true =>
            have hbit : sWit.2[0] = true := hb0
            have hexecTbz : execInstPure iTbz sCut = sCut.advancePC := by
              simp [iTbz, execInstPure, hx2SCut, hbit]
            rw [hexecTbz]
            have hpcE : sCut.advancePC.pc = 0x1010#64 := by simp [CpuState.advancePC, hpcSCut]
            have hfs4 : Program.noSyscalls.fetchState sCut.advancePC = some iEor0 :=
              fetchState_of_fetchMem_synced hicSCut hpcE (by rw [CpuState.advancePC, hmemSCut]; exact hf4)
            refine modelStep_noSyscalls_exec hrunSCut hfs4 (by decide) ?_
            have heff4 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
                sCut.advancePC (execInstPure iEor0 sCut.advancePC) = [.pc 0x1010#64] := by
              rw [LeakageModel.stepEffects, stepEffects, hfs4, hpcE]
              simp [CpuState.advancePC, iEor0, instEffects, instEffectsBase,
                isDitCovered, hditSCut]
            have hexec4 : execInstPure iEor0 sCut.advancePC =
                (sCut.advancePC.writeReg64 (.gpr 0#5) (p ^^^ sWit.2)).advancePC := by
              have hx0A : sCut.advancePC.readReg64 (.gpr 0#5) = p := hx0SCut
              have hx2A : sCut.advancePC.readReg64 (.gpr 2#5) = sWit.2 := hx2SCut
              simp [iEor0, execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
                CpuState.readReg, CpuState.writeReg, hx0A, hx2A]
            rw [heff4, hexec4]
            let sR := (sCut.advancePC.writeReg64 (.gpr 0#5) (p ^^^ sWit.2)).advancePC
            have hpcR : sR.pc = 0x1014#64 := by simp [sR, CpuState.advancePC, CpuState.writeReg64, hpcSCut]
            have hfs5 : Program.noSyscalls.fetchState sR = some iRet :=
              fetchState_of_fetchMem_synced hicSCut hpcR
                (by simpa [sR, CpuState.advancePC, CpuState.writeReg64, hmemSCut] using hf5)
            refine modelStep_noSyscalls_exec hrunSCut hfs5 (by decide) ?_
            have heff5 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls sR
                (execInstPure iRet sR) = [.pc 0x1014#64] := by
              rw [LeakageModel.stepEffects, stepEffects, hfs5, hpcR]
              simp [sR, CpuState.advancePC, CpuState.writeReg64, iRet, instEffects,
                instEffectsBase, isDitCovered, hditSCut]
            rw [heff5]
            have hret : Returned st (execInstPure iRet sR) := by
              refine ⟨?_, ?_, hrunSCut⟩
              · cases splice <;>
                  simp [iRet, execInstPure, CpuState.setPC, sR, sCut, sMid, CpuState.advancePC,
                    CpuState.writeReg64, hcutEq, CpuState.readReg64, RegFile.read, RegFile.write]
              · cases splice <;>
                  simp [iRet, execInstPure, CpuState.setPC, sR, sCut, sMid, CpuState.advancePC,
                    CpuState.writeReg64, hcutEq]
            refine .here ⟨⟨.inl hret, fun hsp => ?_⟩, hrunSCut, fun _ => ⟨?_, ?_⟩, ?_⟩
            · rcases hrealInfo hsp with ⟨hm, hs2⟩
              refine .inl ⟨hret, ⟨⟨hret.2.1, ?_⟩, trivial, ?_⟩, ?_⟩
              · cases splice <;>
                  simp [CalleeSavedPreserved, calleeSavedVRegs, iRet, execInstPure, CpuState.setPC,
                    sCut, sMid, CpuState.advancePC, CpuState.writeReg64, hcutEq,
                    CpuState.readReg64, RegFile.read, RegFile.write]
              · cases splice <;>
                  simp [TpidrPolicy.Preserved, AbiPolicy.sysvPreserveTpidr, iRet, execInstPure,
                    CpuState.setPC, sCut, sMid, CpuState.advancePC, CpuState.writeReg64, hcutEq]
              · have hx0' : (execInstPure iRet sR).readReg64 .x0 = twoCutFn p s := by
                  simp [twoCutFn, hm, hs2, hbit, iRet, execInstPure, CpuState.setPC, sR,
                    CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read,
                    RegFile.write]
                have hmemF : (execInstPure iRet sR).mem = st.mem := by
                  simp [iRet, execInstPure, CpuState.setPC, sR, CpuState.advancePC,
                    CpuState.writeReg64, hmemSCut]
                rw [hmemF]
                exact (sat_pure_sep_elim hPre hx0').2
            · simp [LeakageModel.Exit, DitPolicy.Exit, iRet, execInstPure, CpuState.setPC,
                CpuState.advancePC, CpuState.writeReg64, hditSCut]
            · cases hcenv
              cases splice <;>
                simp [ExitEnv.ofState, CallEnv.ofState, iRet, execInstPure, CpuState.setPC,
                  sCut, sMid, CpuState.advancePC, CpuState.writeReg64, hcutEq]
            · simp only [t_tail, t_after2, hb0, ↓reduceIte, List.append_assoc]
              simpa [hb0, List.append_assoc] using ctTrace?_append_some htrCut2
                (show ctTrace? [.pc 0x1010#64, .pc 0x1014#64] = some [.pc 0x1010#64, .pc 0x1014#64] from rfl)
          | false =>
            have hbit : sWit.2[0] = false := hb0
            have hexecTbz : execInstPure iTbz sCut = sCut.setPC (0x100c#64 + 8#64) := by
              simp [iTbz, execInstPure, hx2SCut, hbit, hpcSCut]
            rw [hexecTbz]
            let sR := sCut.setPC (0x100c#64 + 8#64)
            have hpcR : sR.pc = 0x1014#64 := by simp [sR, CpuState.setPC]
            have hfs5 : Program.noSyscalls.fetchState sR = some iRet :=
              fetchState_of_fetchMem_synced hicSCut hpcR (hmemSCut ▸ hf5)
            refine modelStep_noSyscalls_exec hrunSCut hfs5 (by decide) ?_
            have heff5 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls sR
                (execInstPure iRet sR) = [.pc 0x1014#64] := by
              rw [LeakageModel.stepEffects, stepEffects, hfs5, hpcR]
              simp [sR, CpuState.setPC, iRet, instEffects, instEffectsBase,
                isDitCovered, hditSCut]
            rw [heff5]
            have hret : Returned st (execInstPure iRet sR) := by
              refine ⟨?_, ?_, hrunSCut⟩
              · cases splice <;>
                  simp [iRet, execInstPure, CpuState.setPC, sR, sCut, sMid, CpuState.advancePC,
                    CpuState.writeReg64, hcutEq, CpuState.readReg64, RegFile.read, RegFile.write]
              · cases splice <;>
                  simp [iRet, execInstPure, CpuState.setPC, sR, sCut, sMid, CpuState.advancePC,
                    CpuState.writeReg64, hcutEq]
            refine .here ⟨⟨.inl hret, fun hsp => ?_⟩, hrunSCut, fun _ => ⟨?_, ?_⟩, ?_⟩
            · rcases hrealInfo hsp with ⟨hm, hs2⟩
              refine .inl ⟨hret, ⟨⟨hret.2.1, ?_⟩, trivial, ?_⟩, ?_⟩
              · cases splice <;>
                  simp [CalleeSavedPreserved, calleeSavedVRegs, iRet, execInstPure, CpuState.setPC,
                    sCut, sMid, CpuState.advancePC, CpuState.writeReg64, hcutEq,
                    CpuState.readReg64, RegFile.read, RegFile.write]
              · cases splice <;>
                  simp [TpidrPolicy.Preserved, AbiPolicy.sysvPreserveTpidr, iRet, execInstPure,
                    CpuState.setPC, sCut, sMid, CpuState.advancePC, CpuState.writeReg64, hcutEq]
              · have hx0' : (execInstPure iRet sR).readReg64 .x0 = twoCutFn p s := by
                  have h0 : (execInstPure iRet sR).readReg64 .x0 = p := hx0SCut
                  simp [twoCutFn, hm, hs2, hbit, h0]
                have hmemF : (execInstPure iRet sR).mem = st.mem := by
                  simp [iRet, execInstPure, CpuState.setPC, sR, hmemSCut]
                rw [hmemF]
                exact (sat_pure_sep_elim hPre hx0').2
            · simp [LeakageModel.Exit, DitPolicy.Exit, iRet, execInstPure, CpuState.setPC, hditSCut]
            · cases hcenv
              cases splice <;>
                simp [ExitEnv.ofState, CallEnv.ofState, iRet, execInstPure, CpuState.setPC,
                  sCut, sMid, CpuState.advancePC, CpuState.writeReg64, hcutEq]
            · simp only [t_tail, t_after2, hb0, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
              simpa [hb0, List.append_assoc] using ctTrace?_append_some htrCut2
                (show ctTrace? [.pc 0x1014#64] = some [.pc 0x1014#64] from rfl)
      exact ⟨t_tail, ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running,
        fun s R st st_cut tr_pre hlk hMid htr₁ =>
          (runMismatch false s R st st_cut tr_pre (fun _ => hlk) hMid htr₁).mono
            fun _ _ hd => ⟨hd.1.2 rfl, hd.2.1, hd.2.2.1, hd.2.2.2⟩,
        fun s₀ R₀ st₀ st₀_cut tr_pre hMid htr₁ =>
          (runMismatch true s₀ R₀ st₀ st₀_cut tr_pre (fun h => by cases h) hMid htr₁).mono
            fun _ _ hd => ⟨hd.1.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩⟩

/-! ## 5. Positive Test 4: `EnvModel.linuxAlloc` Phase-2 Composition via `phase2_linuxAlloc_adapter` -/

/-- Deterministic non-SVC single-step rule for `ModelStepReaches` under `EnvModel.linuxAlloc`. -/
private theorem modelStep_linuxAlloc_exec {model : LeakageModel} {oracle : AllocOracle}
    {done : State → List Effect → Prop} {s : State} {tr : List Effect} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    (hnext : ModelStepReaches model .linuxAlloc oracle done (execInstPure inst s)
      (tr ++ model.stepEffects Program.pureMem s (execInstPure inst s)))
    (hmov : s.sve.pendingMovprfx = none := by first | rfl | assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    ModelStepReaches model .linuxAlloc oracle done s tr := by
  have hfetch_a : Program.alloc.fetchState s = some inst := hfetch
  have hnotAlloc : isAllocSvc Program.alloc s = false := by
    simp only [isAllocSvc, hfetch_a]
    cases inst with
    | system isBrk imm =>
      cases isBrk with
      | true => rfl
      | false =>
        by_cases himm : imm = 0#16
        · subst himm; exact absurd rfl hnsvc
        · simp [himm]
    | _ => rfl
  have hrel : (execInst inst s).Rel (execInstPure inst s) := by
    simp [execInst, hmov, hdet, ExecResult.Rel]
  have hstep0 : EnvModel.linuxAlloc.step oracle tr s (execInstPure inst s) := by
    simp only [EnvModel.linuxAlloc, hnotAlloc, Bool.false_eq_true]
    exact ⟨.exec hrun hfetch_a hnsvc hrel, False.elim⟩
  refine .step hrun ⟨_, hstep0⟩ fun s' hs' => ?_
  have hs'_eq := step_det_of_fetch hfetch_a hnsvc hs'.1 hmov hdet
  subst hs'_eq
  exact hnext

private theorem tagCheckEnc_totalOnSecrets_linuxAlloc :
    tagCheckEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded 0x1000#64 tagCheckBytes) 0x1000#64 := by
  let m := mkRxMem 0x1000#64 tagCheckBytes
  let sBase : State := { pc := 0x1000#64, mem := m, os := {} }
  refine ⟨⟨0#64⟩, fun _ => ⟨(0#64, 0#64)⟩, ProofLib.Testing.Effects.SubroutineCt.linuxAlloc_valid_nonempty,
    fun _ => ⟨0x2000#64, (), by decide, trivial⟩, ?_, ?_⟩
  · intro sp () p hsp _
    let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
    have hcpu0 : (LeakageModel.armFeatDit .callerEnabled).entryCpu cpu0 := ⟨by decide, rfl⟩
    refine ⟨0#64, 0#32, cpu0, LinuxVmPub.ofState sBase, fun lr dit exclFails fpsr hdit s =>
      ⟨mkTripleRegState m { sp, lr, tpidrEl0 := 0#64, dit, exclFails, fpcr := 0#32, fpsr, cpu := cpu0 } p s.1 s.2, emp, ?_, rfl, ?_⟩⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkTripleRegState_cenv m _ p s.1 s.2, ⟨hdit, hcpu0⟩,
        ⟨mkRxMem_userVa _ _ (by decide), ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
        mkRxMem_loaded _ _ (by decide), fun _ _ => rfl⟩
      simp [CpuState.spAligned, mkTripleRegState, CpuState.writeReg64, hsp]
    · exact sat_pure_sep_emp _
        ⟨mkTripleRegState_x0 .., mkTripleRegState_x1 .., mkTripleRegState_x2 ..⟩
  · intro cenv envPub () p s₁ R₁ s0₁ _ hOk hpub hPre s₂
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, _, _⟩, _⟩
    let s0₂ := (s0₁.writeReg64 .x1 s₂.1).writeReg64 .x2 s₂.2
    refine ⟨s0₂, R₁, ?_, hpub, ?_⟩
    · rcases hOk with ⟨⟨hpc, hrun, hsp, hmov⟩, hcenv, hdit, hwf, hcode, hic⟩
      refine ⟨⟨hpc, hrun, hsp, hmov⟩, ?_, hdit, hwf, hcode, hic⟩
      simpa [s0₂, CallEnv.ofState, CpuState.writeReg64, CpuState.readReg64, RegFile.read,
        RegFile.write] using hcenv
    · have hregs : s0₂.readReg64 .x0 = p ∧ s0₂.readReg64 .x1 = s₂.1 ∧ s0₂.readReg64 .x2 = s₂.2 := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [s0₂, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] using hx0
        · simp [s0₂, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
        · simp [s0₂, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
      exact (sat_pure_sep_elim hPre hregs).2

/-- Standalone `EnvModel.linuxAlloc` Phase-2 reachability for `tagCheckBytes`, quantified over an
    arbitrary valid `AllocOracle` and proved from the empty trace `[]` (before any Phase-1 raw
    trace prefix is known). -/
private theorem tagCheck_phase2_linuxAlloc
    (o' : AllocOracle) (_hval : o'.Valid) (cenv : CallEnv) (p : BitVec 64)
    (b : Bool) (s : BitVec 64 × BitVec 64) (R : SepProp) (st st_cut : State)
    (hcutEq : st_cut = (st.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC)
    (hOk : CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded 0x1000#64 tagCheckBytes)
      0x1000#64 WellFormedEntry cenv st)
    (hPre : st.mem ⊨ (tagCheckEnc.toSpec tagCheckFn).pre ((), ⟨p, s⟩) st ∗ R)
    (hrun : st_cut.status = .Running) (hpc : st_cut.pc = 0x1004#64) :
    let st_after := if b then st_cut.setPC (0x1004#64 + 12#64) else st_cut.advancePC
    let t₂ : List Effect := if b then [.pc 0x1010#64, .pc 0x1014#64] else [.pc 0x1008#64, .pc 0x100c#64]
    ModelStepReaches (.armFeatDit .callerEnabled) .linuxAlloc o'
      (fun sf tr₂ =>
        ((SubroutineStop st sf ∧
          ((s.1 == p) = b →
            SubroutineOutcomeWith .sysvPreserveTpidr (tagCheckEnc.toSpec tagCheckFn) ((), ⟨p, s⟩) R st sf)) ∧
         sf.status = .Running ∧
         (Returned st sf →
           (LeakageModel.armFeatDit .callerEnabled).Exit st sf ∧
           ExitEnv.ofState sf = ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩)) ∧
        ctTrace? tr₂ = some t₂)
      st_after [] := by
  let iMov0 := Instr.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
  let iMov2 := Instr.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 2#5) .LSL 0
  let iRet := Instr.ret (.gpr 30#5)
  rcases hOk with ⟨⟨hpc0, hrun0, _, hmov0⟩, hcenv, ⟨hdit, _⟩, _, hcode, hic0⟩
  have hmovCut : st_cut.sve.pendingMovprfx = none := by rw [hcutEq]; exact hmov0
  have hditCut : st_cut.dit = true := by rw [hcutEq]; exact hdit
  have hmemCut : st_cut.mem = st.mem := by rw [hcutEq]; rfl
  have hicCut : CodeIcacheSynced (CodeBytesLoaded 0x1000#64 tagCheckBytes) st_cut.icache := by
    rw [hcutEq]; exact hic0
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hf2 : Program.pureMem.fetchMem st.mem 0x1008#64 = some iMov0 :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.pureMem) (off := 8)
        (w := 0xd2800000#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf3 : Program.pureMem.fetchMem st.mem 0x100c#64 = some iRet :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.pureMem) (off := 12)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hpcA : st_cut.advancePC.pc = 0x1008#64 := by simp [CpuState.advancePC, hpc]
    have hfs2 : Program.pureMem.fetchState st_cut.advancePC = some iMov0 :=
      fetchState_of_fetchMem_synced hicCut hpcA (by rw [CpuState.advancePC, hmemCut]; exact hf2)
    refine modelStep_linuxAlloc_exec hrun hfs2 (by decide) ?_
    have heff2 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.pureMem
        st_cut.advancePC (execInstPure iMov0 st_cut.advancePC) = [.pc 0x1008#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hfs2, hpcA]
      simp [CpuState.advancePC, iMov0, instEffects, instEffectsBase,
        isDitCovered, hditCut]
    have hexec2 : execInstPure iMov0 st_cut.advancePC =
        (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC := by
      simp [iMov0, execInstPure, CpuState.writeReg]
    rw [heff2, hexec2]
    have hpcB : (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC.pc = 0x100c#64 := by
      simp [CpuState.advancePC, CpuState.writeReg64, hpc]
    have hfs3 : Program.pureMem.fetchState
        (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC = some iRet :=
      fetchState_of_fetchMem_synced hicCut hpcB
        (by simpa [CpuState.advancePC, CpuState.writeReg64, hmemCut] using hf3)
    refine modelStep_linuxAlloc_exec hrun hfs3 (by decide) ?_
    have heff3 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.pureMem
        (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC
        (execInstPure iRet (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC) =
        [.pc 0x100c#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hfs3, hpcB]
      simp [CpuState.advancePC, CpuState.writeReg64, iRet, instEffects,
        instEffectsBase, isDitCovered, hditCut]
    rw [heff3]
    have hret : Returned st
        (execInstPure iRet (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC) := by
      refine ⟨?_, ?_, hrun⟩
      · simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
          hcutEq, CpuState.readReg64, RegFile.read, RegFile.write]
      · simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hcutEq]
    refine .here ⟨⟨⟨.inl hret, fun hb => ?_⟩, hrun, fun _ => ⟨?_, ?_⟩⟩, rfl⟩
    · refine .inl ⟨hret, ⟨⟨hret.2.1, ?_⟩, trivial, ?_⟩, ?_⟩
      · simp [CalleeSavedPreserved, calleeSavedVRegs, iRet, execInstPure, CpuState.setPC,
          CpuState.advancePC, CpuState.writeReg64, hcutEq, CpuState.readReg64,
          RegFile.read, RegFile.write]
      · simp [TpidrPolicy.Preserved, AbiPolicy.sysvPreserveTpidr, iRet, execInstPure,
          CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hcutEq]
      · have hx0' : (execInstPure iRet
            (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC).readReg64 .x0 =
            tagCheckFn p s := by
          simp [tagCheckFn, hb, iRet, execInstPure, CpuState.setPC, CpuState.advancePC,
            CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
        have hmemF : (execInstPure iRet
            (st_cut.advancePC.writeReg64 (.gpr 0#5) 0#64).advancePC).mem = st.mem := by
          simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hmemCut]
        rw [hmemF]
        exact (sat_pure_sep_elim hPre hx0').2
    · simp [LeakageModel.Exit, DitPolicy.Exit, iRet, execInstPure, CpuState.setPC,
        CpuState.advancePC, CpuState.writeReg64, hditCut]
    · cases hcenv
      simp [ExitEnv.ofState, CallEnv.ofState, iRet, execInstPure, CpuState.setPC,
        CpuState.advancePC, CpuState.writeReg64, hcutEq]
  | true =>
    simp only [↓reduceIte]
    have hf4 : Program.pureMem.fetchMem st.mem 0x1010#64 = some iMov2 :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.pureMem) (off := 16)
        (w := 0xaa0203e0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf5 : Program.pureMem.fetchMem st.mem 0x1014#64 = some iRet :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.pureMem) (off := 20)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hpcA : (st_cut.setPC (0x1004#64 + 12#64)).pc = 0x1010#64 := by simp [CpuState.setPC]
    have hfs4 : Program.pureMem.fetchState (st_cut.setPC (0x1004#64 + 12#64)) = some iMov2 :=
      fetchState_of_fetchMem_synced hicCut hpcA (by rw [CpuState.setPC, hmemCut]; exact hf4)
    refine modelStep_linuxAlloc_exec hrun hfs4 (by decide) ?_
    have heff4 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.pureMem
        (st_cut.setPC (0x1004#64 + 12#64))
        (execInstPure iMov2 (st_cut.setPC (0x1004#64 + 12#64))) = [.pc 0x1010#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hfs4, hpcA]
      simp [CpuState.setPC, iMov2, instEffects, instEffectsBase,
        isDitCovered, hditCut]
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨_, _, hx2⟩, _⟩
    have hx2Cut : st_cut.readReg64 (.gpr 2#5) = s.2 := by
      rw [hcutEq]
      simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write] using hx2
    have hexec4 : execInstPure iMov2 (st_cut.setPC (0x1004#64 + 12#64)) =
        ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC := by
      have hxzr : (st_cut.setPC 0x1010#64).readReg64 .xzr = 0#64 := rfl
      have hx2S : (st_cut.setPC 0x1010#64).readReg64 (.gpr 2#5) = s.2 := hx2Cut
      simp [iMov2, execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg,
        CpuState.writeReg, hxzr, hx2S]
    rw [heff4, hexec4]
    have hpcB : ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC.pc =
        0x1014#64 := by
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setPC]
    have hfs5 : Program.pureMem.fetchState
        ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC = some iRet :=
      fetchState_of_fetchMem_synced hicCut hpcB
        (by simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.setPC, hmemCut] using hf5)
    refine modelStep_linuxAlloc_exec hrun hfs5 (by decide) ?_
    have heff5 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.pureMem
        ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC
        (execInstPure iRet
          ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC) =
        [.pc 0x1014#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hfs5, hpcB]
      simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setPC, iRet,
        instEffects, instEffectsBase, isDitCovered, hditCut]
    rw [heff5]
    have hret : Returned st (execInstPure iRet
        ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC) := by
      refine ⟨?_, ?_, hrun⟩
      · simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
          hcutEq, CpuState.readReg64, RegFile.read, RegFile.write]
      · simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hcutEq]
    refine .here ⟨⟨⟨.inl hret, fun hb => ?_⟩, hrun, fun _ => ⟨?_, ?_⟩⟩, rfl⟩
    · refine .inl ⟨hret, ⟨⟨hret.2.1, ?_⟩, trivial, ?_⟩, ?_⟩
      · simp [CalleeSavedPreserved, calleeSavedVRegs, iRet, execInstPure, CpuState.setPC,
          CpuState.advancePC, CpuState.writeReg64, hcutEq, CpuState.readReg64,
          RegFile.read, RegFile.write]
      · simp [TpidrPolicy.Preserved, AbiPolicy.sysvPreserveTpidr, iRet, execInstPure,
          CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, hcutEq]
      · have hx0' : (execInstPure iRet
            ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC).readReg64
            .x0 = tagCheckFn p s := by
          simp [tagCheckFn, hb, iRet, execInstPure, CpuState.setPC, CpuState.advancePC,
            CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
        have hmemF : (execInstPure iRet
            ((st_cut.setPC (0x1004#64 + 12#64)).writeReg64 (.gpr 0#5) s.2).advancePC).mem =
            st.mem := by
          simp [iRet, execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
            hmemCut]
        rw [hmemF]
        exact (sat_pure_sep_elim hPre hx0').2
    · simp [LeakageModel.Exit, DitPolicy.Exit, iRet, execInstPure, CpuState.setPC,
        CpuState.advancePC, CpuState.writeReg64, hditCut]
    · cases hcenv
      simp [ExitEnv.ofState, CallEnv.ofState, iRet, execInstPure, CpuState.setPC,
        CpuState.advancePC, CpuState.writeReg64, hcutEq]

/-- Positive test 4: `tagCheckBytes` satisfies `ComputesCTDeclass` under `EnvModel.linuxAlloc`,
    composing the standalone `tagCheck_phase2_linuxAlloc` proof via `phase2_linuxAlloc_adapter` and
    `AllocOracle.shift_valid`. -/
theorem tagCheck_computesCTDeclass_linuxAlloc :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .linuxAlloc
      (CodeBytesLoaded 0x1000#64 tagCheckBytes) 0x1000#64
      tagCheckFn (fun p s => [.bit (s.1 == p)]) tagCheckEnc := by
  let iEor := Instr.logicalShift .W64 .EOR (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .LSL 0
  let iCbz := Instr.cbz .W64 false (.gpr 3#5) 12#64
  let CutInv : AllocOracle → CallEnv → LinuxVmPub → Unit → (p : BitVec 64) →
      (BitVec 64 × BitVec 64) → SepProp → State → State → Prop :=
    fun _ cenv _ _ p s R st st_cut =>
      st_cut = (st.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC ∧
      CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded 0x1000#64 tagCheckBytes)
        0x1000#64 WellFormedEntry cenv st ∧
      (st.mem ⊨ (tagCheckEnc.toSpec tagCheckFn).pre ((), ⟨p, s⟩) st ∗ R)
  refine computesCTDeclass_of_single_branch 0x1004#64 false tagCheckEnc_totalOnSecrets_linuxAlloc
    CutInv ?_
  intro oracle hval cenv envPub () p _
  refine ⟨[.pc 0x1000#64], traceAvoidsSites_of_bool (by decide), ?_, ?_⟩
  · intro s R st hOk _ hPre
    have hOkCopy := hOk
    rcases hOk with ⟨⟨hpc, hrun, _, hmov⟩, hcenv, ⟨hdit, _⟩, _, hcode, hic⟩
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1, _⟩, _⟩
    have hf0 : Program.pureMem.fetchMem st.mem 0x1000#64 = some iEor :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.pureMem) (off := 0)
        (w := 0xca010003#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.pureMem.fetchMem st.mem 0x1004#64 = some iCbz :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.pureMem) (off := 4)
        (w := 0xb4000063#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hfs0 : Program.pureMem.fetchState st = some iEor :=
      fetchState_of_fetchMem_synced hic hpc hf0
    refine modelStep_linuxAlloc_exec hrun hfs0 (by decide) ?_
    have hexec : execInstPure iEor st = (st.writeReg64 (.gpr 3#5) (p ^^^ s.1)).advancePC := by
      simp [iEor, execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg,
        CpuState.writeReg, show st.readReg64 (.gpr 0#5) = p from hx0,
        show st.readReg64 (.gpr 1#5) = s.1 from hx1]
    have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.pureMem st
        (execInstPure iEor st) = [.pc 0x1000#64] := by
      simp [LeakageModel.stepEffects, stepEffects, hpc, hfs0, iEor, instEffects, instEffectsBase,
        isDitCovered, show st.dit = true from hdit]
    rw [heff0, hexec]
    refine .here ⟨⟨rfl, hOkCopy, hPre⟩, hrun, ?_, ⟨iCbz, (p ^^^ s.1) == 0#64, 12#64, ?_, ?_, ?_⟩, rfl⟩
    · simp [CpuState.advancePC, CpuState.writeReg64, hpc]
    · exact fetchState_of_fetchMem_synced hic (by simp [CpuState.advancePC, CpuState.writeReg64, hpc]) hf1
    · simp [condBranchInfo?, hmov, iCbz, CpuState.readReg, CpuState.advancePC, CpuState.writeReg64,
        CpuState.readReg64, RegFile.read, RegFile.write]
    · simp [xor_eq_zero_iff_eq]
  · intro b _
    let t_cut : List Effect := [.pc 0x1004#64, .branch b]
    let t₂ : List Effect := if b then [.pc 0x1010#64, .pc 0x1014#64] else [.pc 0x1008#64, .pc 0x100c#64]
    have ht₂_av : traceAvoidsSites [(0x1004#64, .branch false)] t₂ := by
      cases b <;> exact traceAvoidsSites_of_bool (by decide)
    refine ⟨t_cut, t₂, ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ht₂_av, ?_⟩
    intro s R st st_cut tr₁ inst actual offset ⟨hcutEq, hOk, hPre⟩ hrun hpc hfetch hbr _hact htr₁
    have hmovCut : st_cut.sve.pendingMovprfx = none := by rw [hcutEq]; exact hOk.1.2.2.2
    have hditCut : st_cut.dit = true := by rw [hcutEq]; exact hOk.2.2.1.1
    have hmemCut : st_cut.mem = st.mem := by rw [hcutEq]; rfl
    have hicCut : CodeIcacheSynced (CodeBytesLoaded 0x1000#64 tagCheckBytes) st_cut.icache := by
      rw [hcutEq]; exact hOk.2.2.2.2.2
    have hf1 : Program.pureMem.fetchMem st.mem 0x1004#64 = some iCbz :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.pureMem) (off := 4)
        (w := 0xb4000063#32) hOk.2.2.2.2.1 (by decide) (by decide) (by decide)).trans (by decide)
    have hinst : inst = iCbz := by
      have hfs1 : Program.pureMem.fetchState st_cut = some iCbz :=
        fetchState_of_fetchMem_synced hicCut hpc (by rw [hmemCut]; exact hf1)
      change Program.pureMem.fetchState st_cut = some inst at hfetch
      rw [hfs1] at hfetch; exact (Option.some.inj hfetch).symm
    subst hinst
    have hoff : offset = 12#64 := by
      simp [condBranchInfo?, hmovCut, iCbz] at hbr; exact hbr.2.symm
    subst hoff
    have hfe := ctTrace?_forcedBranchEffects_of_dit (.armFeatDit .callerEnabled) st_cut
      (if (b != false) then st_cut.setPC (0x1004#64 + 12#64) else st_cut.advancePC)
      iCbz (b != false) hditCut
    rw [hpc, Bool.bne_false] at hfe
    refine ⟨by simpa [Bool.bne_false] using hfe, ?_⟩
    have hreach := phase2_linuxAlloc_adapter
      (hpfx := ctTrace?_append_some htr₁ (by simpa [Bool.bne_false] using hfe))
      (tagCheck_phase2_linuxAlloc (oracle.shift ([.pc 0x1000#64] ++ t_cut))
        (oracle.shift_valid hval _) cenv p b s R st st_cut hcutEq hOk hPre hrun hpc)
    simpa [Bool.bne_false, DeclassExitPost] using hreach.mono fun _ _ ⟨⟨h1, h2, h3⟩, h4⟩ =>
      ⟨h1, h2, h3, h4⟩

/-- Non-vacuity instantiation of `tagCheck_computesCTDeclass_linuxAlloc` against a concrete valid
    `AllocOracle` (`linuxAlloc_valid_nonempty`), together with the `AllocOracle.shift_*`,
    `ctEffect?_idem`, and `ctHistory_*` algebraic laws. -/
theorem tagCheck_linuxAlloc_nonvacuous_and_shift_laws (pfx₁ pfx₂ : List Effect)
    {t₁ : List Effect} (hct : ctTrace? pfx₁ = some t₁) :
    ∃ (oracle : AllocOracle) (sites : CutMap),
      oracle.Valid ∧
      oracle.shift [] = oracle ∧
      oracle.shift (pfx₁ ++ pfx₂) = (oracle.shift pfx₁).shift pfx₂ ∧
      oracle.shift pfx₁ = oracle.shift t₁ ∧
      ctHistory pfx₁ = t₁ ∧
      ctHistory t₁ = t₁ ∧
      (∀ (e e' : Effect), ctEffect? e = some e' → ctEffect? e' = some e') ∧
      (∀ cenv envPub p b,
        ∃ trace exitEnv exitStatus,
          (∀ s R st, (s.1 == p) = b →
            CtEntryOk (.armFeatDit .callerEnabled) (CodeBytesLoaded 0x1000#64 tagCheckBytes)
              0x1000#64 WellFormedEntry cenv st →
            LinuxVmPub.ofState st = envPub →
            (st.mem ⊨ (tagCheckEnc.toSpec tagCheckFn).pre ((), ⟨p, s⟩) st ∗ R) →
            DeclassReaches (.armFeatDit .callerEnabled) .linuxAlloc oracle sites false
              (DeclassExitPost (.armFeatDit .callerEnabled) st
                (SubroutineOutcomeWith .sysvPreserveTpidr (tagCheckEnc.toSpec tagCheckFn) ((), ⟨p, s⟩) R st)
                exitEnv exitStatus trace)
              [.bit b] st [])) := by
  rcases ProofLib.Testing.Effects.SubroutineCt.linuxAlloc_valid_nonempty with ⟨oracle, hval⟩
  rcases tagCheck_computesCTDeclass_linuxAlloc.2 with ⟨sites, hdeclass⟩
  refine ⟨oracle, sites, hval, oracle.shift_nil, oracle.shift_append pfx₁ pfx₂,
    oracle.shift_eq_of_ctTrace? hct, ctHistory_of_ctTrace? hct, ctHistory_eq_self_of_ctTrace? hct,
    fun _ _ h => ctEffect?_idem h, fun cenv envPub p b => ?_⟩
  have hex : ∃ s : BitVec 64 × BitVec 64, [Declass.bit (s.1 == p)] = [.bit b] :=
    if hb : b then ⟨(p, 0#64), by simp [hb]⟩ else ⟨(p + 1#64, 0#64), by simp [hb, show p + 1#64 ≠ p by bv_omega]⟩
  rcases hdeclass oracle hval cenv envPub () p trivial [.bit b] hex with
    ⟨trace, exitEnv, exitStatus, hreal, _⟩
  exact ⟨trace, exitEnv, exitStatus, fun s R st hb hOk hpub hPre =>
    hreal s R st (by simp [hb]) hOk hpub hPre⟩

/-! ## 6. Multi-Buffer Framing & Negative / Boundary Guards -/

/-- Compositional framing across **two disjoint RW memory buffers** (`X1` and `X2`) plus GPR `X5`
    and an arbitrary caller frame `R`, derived via `spliceCopies?_cons_eq_some`,
    `ByteLoc.writeAt?_pointsToBytes_frame`, `sepProp_sepConj_{comm,assoc}`,
    `spliceCopies?_mem_eq_of_no_memReg`, `spliceCopies?_append`, and
    `spliceCopies?_pointsToBytes_update`. -/
theorem spliceCopies?_two_buffers_and_gpr_frame {s s' : State}
    {old₁ old₂ bs : List (BitVec 8)} {R : SepProp}
    (h1 : old₁.length = 4) (h2 : old₂.length = 4) (hbs : bs.length = 8)
    (hsat : s.mem ⊨ pointsToBytes (s.readReg64 (.gpr 1#5)) old₁ ∗
                    pointsToBytes (s.readReg64 (.gpr 2#5)) old₂ ∗ R)
    (hsp : spliceCopies? s
      [⟨0, 4, .memReg (.gpr 1#5) 0#64⟩, ⟨4, 4, .memReg (.gpr 2#5) 0#64⟩, ⟨0, 8, .gpr 5#5⟩] bs =
      some s') :
    s'.mem ⊨ pointsToBytes (s.readReg64 (.gpr 1#5)) ((bs.drop 0).take 4) ∗
             pointsToBytes (s.readReg64 (.gpr 2#5)) ((bs.drop 4).take 4) ∗ R := by
  have hbase1 : ∀ s₁, ByteLoc.writeAt? s s (.memReg (.gpr 1#5) 0#64) ((bs.drop 0).take 4) = some s₁ →
      ∀ c' ∈ ([⟨4, 4, .memReg (.gpr 2#5) 0#64⟩, ⟨0, 8, .gpr 5#5⟩] : List SliceCopy),
        ∀ r off, c'.loc = .memReg r off → s₁.readReg64 r = s.readReg64 r := fun _ hw _ _ r _ _ =>
    ByteLoc.writeAt?_preserves_other_gpr hw (fun _ h => by cases h)
  rcases spliceCopies?_cons_eq_some (by simp) hsp hbase1 with ⟨s₁, _, _, hw₁, hsp₁⟩
  have hlen1 : old₁.length = ((bs.drop 0).take 4).length := by simp [h1, hbs]
  have hsat₁ : s₁.mem ⊨ pointsToBytes (s.readReg64 (.gpr 1#5)) ((bs.drop 0).take 4) ∗
                        pointsToBytes (s.readReg64 (.gpr 2#5)) old₂ ∗ R := by
    simpa [BitVec.add_zero] using ByteLoc.writeAt?_pointsToBytes_frame hw₁
      (by simpa [BitVec.add_zero] using hsat) hlen1
  have hsat₁_rot : s₁.mem ⊨ pointsToBytes (s₁.readReg64 (.gpr 2#5) + 0#64) old₂ ∗
                            (pointsToBytes (s.readReg64 (.gpr 1#5)) ((bs.drop 0).take 4) ∗ R) := by
    have hr2 : s₁.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) :=
      ByteLoc.writeAt?_preserves_other_gpr hw₁ (fun _ h => by cases h)
    rw [hr2, BitVec.add_zero, ← sepProp_sepConj_assoc,
      sepProp_sepConj_comm (pointsToBytes (s.readReg64 (.gpr 2#5)) old₂), sepProp_sepConj_assoc]
    exact hsat₁
  have hsat₂ : s'.mem ⊨ pointsToBytes (s₁.readReg64 (.gpr 2#5) + 0#64) ((bs.drop 4).take 4) ∗
                        (pointsToBytes (s.readReg64 (.gpr 1#5)) ((bs.drop 0).take 4) ∗ R) :=
    spliceCopies?_pointsToBytes_update hsp₁ hsat₁_rot h2 (fun c hc r o hloc => by
      simp only [List.mem_singleton] at hc; subst hc; cases hloc)
  have hr2 : s₁.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) :=
    ByteLoc.writeAt?_preserves_other_gpr hw₁ (fun _ h => by cases h)
  rw [hr2, BitVec.add_zero, ← sepProp_sepConj_assoc,
    sepProp_sepConj_comm (pointsToBytes (s.readReg64 (.gpr 2#5)) ((bs.drop 4).take 4)),
    sepProp_sepConj_assoc] at hsat₂
  exact hsat₂

/-- `spliceCopies?` splits across `c₁ ++ c₂` via `spliceCopies?_append` whenever `c₁` preserves
    base registers referenced by `c₂`. -/
theorem spliceCopies?_append_example {s s₁ s₂ : State} {bs : List (BitVec 8)}
    (hsp₁ : spliceCopies? s [⟨0, 4, .memReg (.gpr 1#5) 0#64⟩] bs = some s₁)
    (hsp₂ : spliceCopies? s₁ [⟨4, 4, .memReg (.gpr 2#5) 0#64⟩, ⟨0, 8, .gpr 5#5⟩] bs = some s₂) :
    spliceCopies? s
      ([⟨0, 4, .memReg (.gpr 1#5) 0#64⟩] ++
        [⟨4, 4, .memReg (.gpr 2#5) 0#64⟩, ⟨0, 8, .gpr 5#5⟩]) bs = some s₂ := by
  rw [spliceCopies?_append (by simp) (by simp) hsp₁ fun _ _ _ _ _ =>
    spliceCopies?_preserves_other_gpr hsp₁ (fun c hc _ hloc => by
      simp only [List.mem_singleton] at hc; subst hc; cases hloc)]
  exact hsp₂

/-- `spliceCopies?` fails closed (`= none`) on `LR` (`gpr 30`), `SP`/`XZR` (`gpr 31`), width
    overflow (`len > 8` for GPR, `len > 16` for VReg), empty copy lists, zero-length slices, and
    out-of-bounds slices. -/
theorem spliceCopies?_fails_closed_reg_and_bounds (s : State) :
    spliceCopies? s [⟨0, 8, .gpr 30#5⟩] (bvToLeBytes 0#64 8) = none ∧
    spliceCopies? s [⟨0, 8, .gpr 31#5⟩] (bvToLeBytes 0#64 8) = none ∧
    spliceCopies? s [⟨0, 9, .gpr 0#5⟩] (bvToLeBytes 0#128 16) = none ∧
    spliceCopies? s [⟨0, 17, .vreg 0#5⟩] (List.replicate 20 0#8) = none ∧
    spliceCopies? s [] [1#8] = none ∧
    spliceCopies? s [⟨0, 0, .gpr 0#5⟩] [1#8] = none ∧
    spliceCopies? s [⟨2, 4, .gpr 0#5⟩] [1#8, 2#8, 3#8] = none := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · simp [spliceCopies?, ByteLoc.writeAt?]
  · simp [spliceCopies?, ByteLoc.writeAt?]
  · simp [spliceCopies?, ByteLoc.writeAt?]
  · simp [spliceCopies?, ByteLoc.writeAt?]

/-- Helper state with a single 16-byte page at `0x4000` mapped with permission `perm` and
    optional `lazyFree` flag. -/
def singlePageState (perm : Option Perm) (lazy : Bool := false) : State :=
  let m : Memory :=
    ⟨fun a =>
      if InRegion 0x4000#64 16 a then
        perm.map fun p => (some (p, { anon := true, lazyFree := lazy }), 0xaa#8)
      else none⟩
  ({ sp := 0x4000#64, mem := m, os := {} } : State)

/-- `spliceCopies?` fails closed (`= none`) on read-only (`Perm.ro`), executable (`Perm.rx`),
    `PROT_NONE`, unmapped, and `MADV_FREE` (`lazyFree = true`) memory ranges. -/
theorem spliceCopies?_fails_closed_non_rw_memory :
    spliceCopies? (singlePageState (some Perm.ro)) [⟨0, 4, .memReg .sp 0#64⟩] [1#8, 2#8, 3#8, 4#8] = none ∧
    spliceCopies? (singlePageState (some Perm.rx)) [⟨0, 4, .memReg .sp 0#64⟩] [1#8, 2#8, 3#8, 4#8] = none ∧
    spliceCopies? (singlePageState (some Perm.protNone)) [⟨0, 4, .memReg .sp 0#64⟩] [1#8, 2#8, 3#8, 4#8] = none ∧
    spliceCopies? (singlePageState none) [⟨0, 4, .memReg .sp 0#64⟩] [1#8, 2#8, 3#8, 4#8] = none ∧
    spliceCopies? (singlePageState (some Perm.rw) true) [⟨0, 4, .memReg .sp 0#64⟩] [1#8, 2#8, 3#8, 4#8] = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `checkCopies` fails closed (`= false`) on `LR`, `SP`/`XZR`, GPR/VReg width overflow, empty/
    zero-length/OOB slices, non-RW/unmapped/lazy-free memory, and byte-content mismatches. -/
theorem checkCopies_fails_closed (s : State) :
    checkCopies s [⟨0, 8, .gpr 30#5⟩] (bvToLeBytes 0#64 8) = false ∧
    checkCopies s [⟨0, 8, .gpr 31#5⟩] (bvToLeBytes 0#64 8) = false ∧
    checkCopies s [⟨0, 9, .gpr 0#5⟩] (bvToLeBytes 0#128 16) = false ∧
    checkCopies s [⟨0, 17, .vreg 0#5⟩] (List.replicate 20 0#8) = false ∧
    checkCopies s [] [1#8] = false ∧
    checkCopies s [⟨0, 0, .gpr 0#5⟩] [1#8] = false ∧
    checkCopies s [⟨2, 4, .gpr 0#5⟩] [1#8, 2#8, 3#8] = false ∧
    checkCopies (singlePageState (some Perm.ro)) [⟨0, 4, .memReg .sp 0#64⟩]
      [0xaa#8, 0xaa#8, 0xaa#8, 0xaa#8] = false ∧
    checkCopies (singlePageState (some Perm.rx)) [⟨0, 4, .memReg .sp 0#64⟩]
      [0xaa#8, 0xaa#8, 0xaa#8, 0xaa#8] = false ∧
    checkCopies (singlePageState (some Perm.protNone)) [⟨0, 4, .memReg .sp 0#64⟩]
      [0xaa#8, 0xaa#8, 0xaa#8, 0xaa#8] = false ∧
    checkCopies (singlePageState none) [⟨0, 4, .memReg .sp 0#64⟩]
      [0xaa#8, 0xaa#8, 0xaa#8, 0xaa#8] = false ∧
    checkCopies (singlePageState (some Perm.rw) true) [⟨0, 4, .memReg .sp 0#64⟩]
      [0xaa#8, 0xaa#8, 0xaa#8, 0xaa#8] = false ∧
    checkCopies (singlePageState (some Perm.rw)) [⟨0, 4, .memReg .sp 0#64⟩]
      [0xaa#8, 0xaa#8, 0xaa#8, 0xbb#8] = false ∧
    checkCopies (singlePageState (some Perm.rw)) [⟨0, 4, .gpr 0#5⟩]
      [1#8, 0#8, 0#8, 0#8] = false := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [checkCopies, ByteLoc.read?]
  · simp [checkCopies, ByteLoc.read?]
  · simp [checkCopies, ByteLoc.read?]
  · simp [checkCopies, ByteLoc.read?]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Multi-copy `spliceCopies?` fails closed (`= none`) when the first copy succeeds (valid GPR or
    valid RW memory) and a subsequent copy fails (`LR`, `.ro`, lazy-free, or OOB). -/
theorem spliceCopies?_fails_closed_partial_multi_copy :
    spliceCopies? (singlePageState (some Perm.rw))
      [⟨0, 4, .memReg .sp 0#64⟩, ⟨0, 4, .gpr 30#5⟩] [1#8, 2#8, 3#8, 4#8] = none ∧
    spliceCopies? (singlePageState (some Perm.ro))
      [⟨0, 4, .gpr 5#5⟩, ⟨0, 4, .memReg .sp 0#64⟩] [1#8, 2#8, 3#8, 4#8] = none ∧
    spliceCopies? (singlePageState (some Perm.rw) true)
      [⟨0, 4, .gpr 5#5⟩, ⟨0, 4, .memReg .sp 0#64⟩] [1#8, 2#8, 3#8, 4#8] = none ∧
    spliceCopies? (singlePageState (some Perm.rw))
      [⟨0, 4, .memReg .sp 0#64⟩, ⟨2, 4, .gpr 5#5⟩] [1#8, 2#8, 3#8, 4#8] = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Concrete verification of `ByteLoc.read?_write?_eq`, `SplicePreserves`, `spliceCopies?_preserves_linuxVmPub`,
    `spliceCopies?_preserves_validMmapAddr`, and `ByteLoc.writeAt?_preserves_*` on a multi-location
    RW memory + GPR + VReg splice. -/
theorem spliceCopies?_rw_preserves_linuxVmPub_and_roundtrips :
    ∃ s',
      spliceCopies? (singlePageState (some Perm.rw))
        [⟨0, 4, .memReg .sp 0#64⟩, ⟨0, 4, .gpr 5#5⟩, ⟨0, 4, .vreg 2#5⟩]
        [0x11#8, 0x22#8, 0x33#8, 0x44#8] = some s' ∧
      LinuxVmPub.ofState s' = LinuxVmPub.ofState (singlePageState (some Perm.rw)) ∧
      CallEnv.ofState s' = CallEnv.ofState (singlePageState (some Perm.rw)) ∧
      ExitEnv.ofState s' = ExitEnv.ofState (singlePageState (some Perm.rw)) ∧
      (∀ pc, Program.pureMem.fetchMem s'.mem pc =
        Program.pureMem.fetchMem (singlePageState (some Perm.rw)).mem pc) ∧
      (∀ base size,
        AsmCore.ValidMmapAddr USER_VA_LIMIT s'.mem base size ↔
          AsmCore.ValidMmapAddr USER_VA_LIMIT (singlePageState (some Perm.rw)).mem base size) ∧
      ByteLoc.read? s' (.memReg .sp 0#64) 4 = some [0x11#8, 0x22#8, 0x33#8, 0x44#8] ∧
      ByteLoc.read? s' (.gpr 5#5) 4 = some [0x11#8, 0x22#8, 0x33#8, 0x44#8] ∧
      ByteLoc.read? s' (.vreg 2#5) 4 = some [0x11#8, 0x22#8, 0x33#8, 0x44#8] := by
  let s0 := singlePageState (some Perm.rw)
  let bs : List (BitVec 8) := [0x11#8, 0x22#8, 0x33#8, 0x44#8]
  have hcr : s0.mem.canRead (s0.readReg64 .sp + 0#64) 4 = true := by decide +kernel
  have hcw : s0.mem.canWrite (s0.readReg64 .sp + 0#64) 4 = true := by decide +kernel
  let s1 := s0.setMem (s0.mem.writeBytes 0x4000#64 bs)
  let s2 := s1.writeReg64 (.gpr 5#5) (bvWriteLeBytes (s1.readReg64 (.gpr 5#5)) bs)
  let s3 := s2.writeVReg128 2#5 (bvWriteLeBytes (s2.readVReg128 2#5) bs)
  have hsp0 : s0.readReg64 .sp + 0#64 = 0x4000#64 := by decide
  have hcr1 : s0.mem.canRead 0x4000#64 4 = true := by simpa [hsp0] using hcr
  have hcw1 : s0.mem.canWrite 0x4000#64 4 = true := by simpa [hsp0] using hcw
  have hsp : spliceCopies? s0 [⟨0, 4, .memReg .sp 0#64⟩, ⟨0, 4, .gpr 5#5⟩, ⟨0, 4, .vreg 2#5⟩] bs =
      some s3 := by
    simp only [spliceCopies?, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.foldlM_cons, List.foldlM_nil, List.drop_zero, List.take_succ_cons, List.take_zero,
      bs, List.length_cons, List.length_nil, Nat.zero_add, Nat.le_refl,
      decide_true, ByteLoc.writeAt?, bind, Option.bind, pure]
    simp [s1, s2, s3, bs, hsp0, hcr1, hcw1]
  have hpr := spliceCopies?_preserves hsp
  refine ⟨s3, hsp, spliceCopies?_preserves_linuxVmPub hsp, hpr.callEnv, hpr.exitEnv,
    fun pc => hpr.fetchMem Program.pureMem pc,
    fun base size => spliceCopies?_preserves_validMmapAddr hsp USER_VA_LIMIT base size,
    ?_, ?_, ?_⟩
  · have hmem : s3.mem = s1.mem := rfl
    have hw1 : ByteLoc.write? s0 (.memReg .sp 0#64) bs = some s1 := by
      simp [ByteLoc.write?, ByteLoc.writeAt?, s1, bs, hsp0, hcr1, hcw1]
    have hread1 := ByteLoc.read?_write?_eq hw1 (by decide)
    simpa [ByteLoc.read?, s3, s2, CpuState.writeVReg128, CpuState.writeReg64, CpuState.readReg64,
      hmem, bs] using hread1
  · have hw2 : ByteLoc.write? s1 (.gpr 5#5) bs = some s2 := by
      simp [ByteLoc.write?, ByteLoc.writeAt?, s2, bs]
    have hread2 := ByteLoc.read?_write?_eq hw2 (by decide)
    simpa [ByteLoc.read?, s3, CpuState.writeVReg128, CpuState.readReg64, bs] using hread2
  · have hw3 : ByteLoc.write? s2 (.vreg 2#5) bs = some s3 := by
      simp [ByteLoc.write?, ByteLoc.writeAt?, s3, bs]
    exact ByteLoc.read?_write?_eq hw3 (by decide)

/-- Coverage of remaining public combinators (`traceAvoidsSites_{nil,cons,append,single_site}`,
    `bvWriteLeBytes_bvToLeBytes_128`, `pointsToBytes_canRead_canWrite_readBytes`,
    `checkCopies_of_single_vreg`, `spliceCopies?_of_single_{vreg,memReg}`,
    `SplicePreserves.{elfCodeLoaded,wellFormedEntry}`, `ByteLoc.writeAt?_preserves_*`, and
    `spliceCopies?_preserves_{codeLoaded,other_vreg,other_mem}`). -/
theorem api_coverage_vreg_mem_trace_and_splice_laws
    {s : State} {img : ElfImage} {a : BitVec 64} {oldBs : List (BitVec 8)} {R : SepProp}
    {v : BitVec 128}
    (hwf : WellFormedEntry s) (helf : ElfCodeLoaded img s.mem)
    (hpts : s.mem ⊨ pointsToBytes a oldBs ∗ R) (hpos : 0 < oldBs.length) :
    traceAvoidsSites [(0x1004#64, .branch false)] [] ∧
    traceAvoidsSites [(0x1004#64, .branch false)] ([.pc 0x1000#64] ++ [.pc 0x1008#64]) ∧
    bvWriteLeBytes 0#128 (bvToLeBytes v 16) = v ∧
    (∃ sV,
      spliceCopies? s [⟨0, 16, .vreg 3#5⟩] (bvToLeBytes v 16) = some sV ∧
      checkCopies sV [⟨0, 16, .vreg 3#5⟩] (bvToLeBytes v 16) = true ∧
      sV.readVReg128 4#5 = s.readVReg128 4#5 ∧
      (∀ x, sV.mem.cells x = s.mem.cells x) ∧
      ElfCodeLoaded img sV.mem ∧
      WellFormedEntry sV ∧
      (∀ {codeLoaded : Memory → Prop},
        (∀ {m m' : Memory}, m.KeepsFrozen m' → codeLoaded m → codeLoaded m') →
        codeLoaded s.mem → codeLoaded sV.mem)) ∧
    (∃ sM,
      spliceCopies? (s.writeReg64 (.gpr 1#5) a) [⟨0, oldBs.length, .memReg (.gpr 1#5) 0#64⟩] oldBs =
        some sM ∧
      (∀ x, ¬ InRegion a oldBs.length x → sM.mem.cells x = s.mem.cells x) ∧
      (∀ x, sM.mem.perm x = s.mem.perm x) ∧
      sM.pc = s.pc ∧ sM.sp = s.sp ∧ sM.status = s.status ∧
      sM.dit = s.dit ∧ sM.tpidrEl0 = s.tpidrEl0 ∧ sM.exclFails = s.exclFails) := by
  have hav1 : traceAvoidsSites [(0x1004#64, .branch false)] [.pc 0x1000#64] :=
    traceAvoidsSites_cons.mpr ⟨fun _ he => by cases he; simp [CutMap.lookup], traceAvoidsSites_nil _⟩
  have hav2 : traceAvoidsSites [(0x1004#64, .branch false)] [.pc 0x1008#64] :=
    traceAvoidsSites_single_site.mpr fun _ hm => by
      simp only [List.mem_singleton] at hm; cases hm; decide
  have hspV := spliceCopies?_of_single_vreg (s := s) (srcOff := 0) (len := 16) (idx := 3#5)
    (bs := bvToLeBytes v 16) (by omega) (by omega) (by simp)
  have htakeV : ((bvToLeBytes v 16).drop 0).take 16 = bvToLeBytes v 16 := by
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  rw [htakeV] at hspV
  let sV := s.writeVReg128 3#5 (bvWriteLeBytes (s.readVReg128 3#5) (bvToLeBytes v 16))
  have hprV := spliceCopies?_preserves hspV
  have hchkV : checkCopies sV [⟨0, 16, .vreg 3#5⟩] (bvToLeBytes v 16) = true :=
    checkCopies_of_single_vreg (by omega) (by omega) (by simp) (by
      rw [htakeV]
      simp [sV, CpuState.readVReg128, CpuState.writeVReg128, VRegFile.read, VRegFile.write,
        bvWriteLeBytes_bvToLeBytes_128])
  rcases pointsToBytes_canRead_canWrite_readBytes hpts with ⟨hcr, hcw, _, _⟩
  let sA := s.writeReg64 (.gpr 1#5) a
  have hr1 : sA.readReg64 (.gpr 1#5) + 0#64 = a := by
    simp [sA, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hmemA : sA.mem = s.mem := rfl
  have hspM := spliceCopies?_of_single_memReg (s := sA) (srcOff := 0) (len := oldBs.length)
    (base := .gpr 1#5) (off := 0#64) (bs := oldBs) hpos (by omega)
    (by rw [hmemA, hr1]; exact hcr)
    (by rw [hmemA, hr1]; exact hcw)
  have htakeM : (oldBs.drop 0).take oldBs.length = oldBs := by simp
  rw [htakeM] at hspM
  let sM := sA.setMem (sA.mem.writeBytes (sA.readReg64 (.gpr 1#5) + 0#64) oldBs)
  have hwM : ByteLoc.writeAt? sA sA (.memReg (.gpr 1#5) 0#64) oldBs = some sM := by
    rw [ByteLoc.writeAt?_eq_some_iff]
    exact ⟨by rw [hmemA, hr1]; exact hcr, by rw [hmemA, hr1]; exact hcw, rfl⟩
  have hcoreM := ByteLoc.writeAt?_preserves_pc_sp_status_dit_tpidr_exclFails hwM
  refine ⟨traceAvoidsSites_nil _, traceAvoidsSites_append.mpr ⟨hav1, hav2⟩,
    bvWriteLeBytes_bvToLeBytes_128 0#128 v,
    ⟨sV, hspV, hchkV,
      spliceCopies?_preserves_other_vreg hspV (by intro c hc; simp at hc; subst hc; decide),
      fun x => spliceCopies?_preserves_other_mem hspV (by intro c hc _ _ hloc; simp at hc; subst hc; cases hloc),
      hprV.elfCodeLoaded helf, hprV.wellFormedEntry hwf,
      fun hcl hld => spliceCopies?_preserves_codeLoaded hcl hspV hld⟩,
    ⟨sM, hspM,
      fun x hx => spliceCopies?_preserves_other_mem hspM (by
        intro c hc r o hloc
        simp only [List.mem_singleton] at hc; subst hc; cases hloc
        simpa [hr1] using hx),
      fun x => ByteLoc.writeAt?_preserves_perm hwM x,
      hcoreM.1, hcoreM.2.1, hcoreM.2.2.1, hcoreM.2.2.2.1, hcoreM.2.2.2.2.1, hcoreM.2.2.2.2.2⟩⟩

end ProofLib.Testing.Effects.SubroutineCtDeclassBridge
