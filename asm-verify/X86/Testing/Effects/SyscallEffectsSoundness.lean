/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Linux.Effects
public import X86.Trusted.Syscalls
public import X86.Testing.Effects.FootprintSoundness

/-!
# Mechanized x86-64 `linuxSvcEffects ↔ Syscall.standard` Soundness Proofs (`X86.Testing.Effects.SyscallEffectsSoundness`)

Mechanically links `X86.linuxSvcEffects` (`X86.Trusted.Linux.Effects`) directly to
`X86.Syscall.standard` (`X86.Trusted.Syscalls`) across all 38 modeled Linux x86-64 syscalls
(and all unmodeled syscall numbers):
1. **Wrapping, pre-state, & `RCX`/`R11` clobber invariance** (`linuxSvcEffects_wrapSvcState`,
   `linuxSvcEffects_syscallPreState`, `linuxSvcEffects_writeReg64_rcx_r11`): frozen-byte wrapping
   (`wrapSvcState`), architectural `SYSCALL` register saves (`RCX`/`R11`), and `evalSvcRel` return
   havoc leave `linuxSvcEffects` unchanged.
2. **Unconditional `poll` (`7`), `ppoll` (`271`), `ioctl` (`16`), and `.Signaled` `rt_sigprocmask`
   (`14`) footprint soundness** (`execPoll_write_footprint`, `execPoll_running_read_footprint`,
   `execPpollRel_write_footprint`, `execPpollRel_running_read_footprint`, `execIoctl_write_footprint`,
   `execRtSigprocmask_signaled_write_footprint`): even on transitions that emit `.varTime`, every
   modified byte (including `poll`/`ppoll` `revents`, `-EINTR` revents zeroing on `ppoll`,
   `ioctl` `FIONREAD`/`TIOCGWINSZ`/`TCGETS`, and `.Signaled 6#7` `rt_sigprocmask` `oldset`) and
   every `poll`/`ppoll` read `ufds`/`tmo_p` byte (with zero `tmo_p` reads on `poll`) is covered by
   `linuxSvcEffects`.
3. **`.varTime`-free non-VM write-footprint completeness** (`syscall_standard_nonVm_write_footprint`,
   `evalSvcRel_standard_nonVm_write_footprint`): for every `.varTime`-free transition
   (`(ctTrace? (linuxSvcEffects s s')).isSome = true`) across all 32 modeled non-VM syscalls
   (including `ioctl`, `stat`/`fstat`/`lstat`/`newfstatat`, `read`, `pread64`, `readv`,
   `rt_sigaction`, `rt_sigprocmask`, `sigaltstack`, `arch_prctl`, `sched_getaffinity`,
   `clock_gettime`, `getrandom`, and unmodeled numbers), every modified cell lies inside some
   `.memWrite ea n ∈ linuxSvcEffects s s'`.
4. **VM syscall `.svcObs` & `mprotect` byte preservation** (`syscall_standard_vm_svcObs`,
   `execMprotect_preserves_read8`): for all 6 VM syscalls (`brk`, `mmap`, `munmap`, `mprotect`,
   `mremap`, `madvise`), proves exact `.svcObs` emission (including unused `r8` masking on
   anonymous `mmap` and non-`MREMAP_FIXED` `mremap`) and `read8` preservation on `mprotect`.
5. **`.varTime`-free non-VM read-footprint completeness** (`syscall_standard_nonVm_read_footprint`,
   `evalSvcRel_standard_nonVm_read_footprint`): for every `.varTime`-free transition
   (`(ctTrace? (linuxSvcEffects s s')).isSome = true`) across all 32 modeled non-VM syscalls +
   unmodeled numbers, memories sharing `SameMemPerms` and agreeing on
   `InReadFootprint (linuxSvcEffects s s')` admit identical non-memory post-state (`SameNonMem`);
   unconditional read-footprint theorems for `poll`/`ppoll` are provided separately in §4.
6. **Payload erasure & regression witnesses**: verifies `ctEffect?` erases secret `write` payload
   bytes while preserving metadata, and checks `ioctl` (`TIOCGWINSZ` 8B, `TCGETS` 36B), `poll`
   (`7`), and `ppoll` (`271`) directly.
-/

set_option autoImplicit false

public section

namespace X86.Testing.Effects.SyscallEffectsSoundness

open X86
open AsmCore
open X86.Testing.Effects.FootprintSoundness

/-! ## 1. Predicates, `ctTrace?` Helpers, & Memory Utilities -/

/-- True when `nr` is one of the 6 x86-64 virtual-memory syscalls (`brk`, `mmap`, `munmap`,
    `mprotect`, `mremap`, `madvise`). -/
def isVmSyscall (nr : BitVec 64) : Bool :=
  nr == __NR_brk || nr == __NR_mmap || nr == __NR_munmap ||
  nr == __NR_mprotect || nr == __NR_mremap || nr == __NR_madvise

/-- `ctEffect? e = none ↔ e = .varTime`. -/
theorem ctEffect?_eq_none_iff {e : X86.Effect} :
    ctEffect? e = none ↔ e = .varTime := by
  cases e with
  | varTime => simp [ctEffect?]
  | syscall ev =>
    cases ev with
    | write _ data _ => cases data <;> simp [ctEffect?]
    | pwrite64 _ data _ _ => cases data <;> simp [ctEffect?]
    | sendto _ data _ _ _ => cases data <;> simp [ctEffect?]
    | recvfrom _ data _ _ => cases data <;> simp [ctEffect?]
    | _ => simp [ctEffect?]
  | _ => simp [ctEffect?]

/-- `(ctTrace? effs).isSome = true ↔ Effect.varTime ∉ effs`. -/
theorem ctTrace?_isSome_iff_not_mem_varTime (effs : List X86.Effect) :
    (ctTrace? effs).isSome = true ↔ X86.Effect.varTime ∉ effs := by
  induction effs with
  | nil => simp [ctTrace?]
  | cons e es ih =>
    simp only [ctTrace?, List.mapM_cons] at ih ⊢
    cases he : ctEffect? e with
    | none =>
      have hv : e = X86.Effect.varTime := ctEffect?_eq_none_iff.mp he
      subst hv; simp
    | some e' =>
      have hne : e ≠ X86.Effect.varTime := fun hv => by rw [hv] at he; simp [ctEffect?] at he
      cases hm : es.mapM ctEffect? with
      | none =>
        have hmem : X86.Effect.varTime ∈ es :=
          Classical.byContradiction fun hnot => by
            have hsome := ih.mpr hnot
            rw [hm] at hsome; cases hsome
        simp [List.mem_cons, hmem]
      | some es' =>
        have hnot : X86.Effect.varTime ∉ es := ih.mp (by rw [hm]; rfl)
        simp [List.mem_cons, hne.symm, hnot]

private theorem ite_of_pos {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_of_neg {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem eq_ite_cases {α : Sort _} {P : Prop} [Decidable P] {r a b : α}
    (h : r = if P then a else b) : (P ∧ r = a) ∨ (¬ P ∧ r = b) := by
  by_cases hp : P
  · exact Or.inl ⟨hp, by rwa [ite_of_pos hp] at h⟩
  · exact Or.inr ⟨hp, by rwa [ite_of_neg hp] at h⟩

private theorem ite_prop_cases {P : Prop} [Decidable P] {A B : Prop}
    (h : if P then A else B) : (P ∧ A) ∨ (¬ P ∧ B) := by
  by_cases hp : P
  · rw [ite_of_pos hp] at h; exact Or.inl ⟨hp, h⟩
  · rw [ite_of_neg hp] at h; exact Or.inr ⟨hp, h⟩

private theorem exists_and_ite_pos {α : Type} {P : Prop} [Decidable P] {A B C : α → Prop}
    (h : P) (hA : ∃ x, A x ∧ C x) : ∃ x, (if P then A x else B x) ∧ C x :=
  let ⟨x, ha, hc⟩ := hA; ⟨x, by rw [ite_of_pos h]; exact ha, hc⟩

private theorem exists_and_ite_neg {α : Type} {P : Prop} [Decidable P] {A B C : α → Prop}
    (h : ¬ P) (hB : ∃ x, B x ∧ C x) : ∃ x, (if P then A x else B x) ∧ C x :=
  let ⟨x, hb, hc⟩ := hB; ⟨x, by rw [ite_of_neg h]; exact hb, hc⟩

private theorem exists_and_or_inl {α : Type} {A B C : α → Prop}
    (hA : ∃ x, A x ∧ C x) : ∃ x, (A x ∨ B x) ∧ C x :=
  let ⟨x, ha, hc⟩ := hA; ⟨x, Or.inl ha, hc⟩

private theorem exists_and_or_inr {α : Type} {A B C : α → Prop}
    (hB : ∃ x, B x ∧ C x) : ∃ x, (A x ∨ B x) ∧ C x :=
  let ⟨x, hb, hc⟩ := hB; ⟨x, Or.inr hb, hc⟩

private theorem exists_and_exists {α β : Type} {A : β → α → Prop} {C : α → Prop}
    (b : β) (h : ∃ x, A b x ∧ C x) : ∃ x, (∃ y, A y x) ∧ C x :=
  let ⟨x, ha, hc⟩ := h; ⟨x, ⟨b, ha⟩, hc⟩

private theorem exists_and_and_right {α : Type} {P : Prop} {A C : α → Prop}
    (hP : P) (h : ∃ x, A x ∧ C x) : ∃ x, (P ∧ A x) ∧ C x :=
  let ⟨x, ha, hc⟩ := h; ⟨x, ⟨hP, ha⟩, hc⟩

private theorem iovTransferEvents_nil (isRead : Bool) (n : Nat) :
    iovTransferEvents (DivW := X86DivW) isRead [] n = [] := by
  cases n <;> rfl

private theorem inSpan_mono {ea a : BitVec 64} {m n : Nat} (hle : m ≤ n)
    (h : InSpan ea m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, by omega, rfl⟩

private theorem inSpan_shift {ea a : BitVec 64} {off m n : Nat} (hle : off + m ≤ n)
    (h : InSpan (ea + BitVec.ofNat 64 off) m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  refine ⟨off + i, by omega, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem write8_cells_ne (m : X86.Memory) (ea a : BitVec 64) (v : BitVec 8)
    (hne : a ≠ ea) : (m.write8 ea v).cells a = m.cells a := by
  simp [AsmCore.Mem.write8, hne]

private theorem write16_cells_diff {m : X86.Memory} {ea a : BitVec 64} {v : BitVec 16}
    (hdiff : (m.write16 ea v).cells a ≠ m.cells a) : InSpan ea 2 a := by
  apply Classical.byContradiction
  intro hnot; apply hdiff
  simp only [AsmCore.Mem.write16]
  rw [write8_cells_ne _ _ _ _ (fun h => hnot ⟨1, by omega, h⟩),
      write8_cells_ne _ _ _ _ (fun h => hnot ⟨0, by omega, h⟩)]

private theorem write64_cells_diff {m : X86.Memory} {ea a : BitVec 64} {v : BitVec 64}
    (hdiff : (m.write64 ea v).cells a ≠ m.cells a) : InSpan ea 8 a := by
  apply Classical.byContradiction
  intro hnot; apply hdiff
  simp only [AsmCore.Mem.write64]
  rw [write8_cells_ne _ _ _ _ (fun h => hnot ⟨7, by omega, h⟩),
      write8_cells_ne _ _ _ _ (fun h => hnot ⟨6, by omega, h⟩),
      write8_cells_ne _ _ _ _ (fun h => hnot ⟨5, by omega, h⟩),
      write8_cells_ne _ _ _ _ (fun h => hnot ⟨4, by omega, h⟩),
      write8_cells_ne _ _ _ _ (fun h => hnot ⟨3, by omega, h⟩),
      write8_cells_ne _ _ _ _ (fun h => hnot ⟨2, by omega, h⟩),
      write8_cells_ne _ _ _ _ (fun h => hnot ⟨1, by omega, h⟩),
      write8_cells_ne _ _ _ _ (fun h => hnot ⟨0, by omega, h⟩)]

private theorem writeBytes_cells_outside (m : X86.Memory) (ea a : BitVec 64) (bs : List (BitVec 8))
    (h : ¬ InSpan ea bs.length a) : (m.writeBytes ea bs).cells a = m.cells a := by
  induction bs generalizing m ea with
  | nil => rfl
  | cons b rest ih =>
    have hne : a ≠ ea := fun heq => h ⟨0, by simp, by simpa using heq⟩
    have hrest : ¬ InSpan (ea + 1#64) rest.length a := fun ⟨i, hi, heq⟩ => by
      apply h
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    simp only [AsmCore.Mem.writeBytes]
    rw [ih (m.write8 ea b) (ea + 1#64) hrest, write8_cells_ne m ea a b hne]

private theorem writeBytes_cells_diff_inSpan {m : X86.Memory} {ea a : BitVec 64} {bs : List (BitVec 8)}
    (hdiff : (m.writeBytes ea bs).cells a ≠ m.cells a) : InSpan ea bs.length a :=
  Classical.byContradiction fun hnot => hdiff (writeBytes_cells_outside m ea a bs hnot)

private theorem write8_samePerms {m₁ m₂ : X86.Memory} (hp : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (v : BitVec 8) : SameMemPerms (m₁.write8 ea v) (m₂.write8 ea v) := by
  constructor <;> intro a
  · by_cases heq : a = ea
    · subst heq
      have hpa := hp.1 a
      simp only [AsmCore.Mem.perm, AsmCore.Mem.write8, ↓reduceIte] at hpa ⊢
      cases h1 : m₁.cells a with
      | none =>
        cases h2 : m₂.cells a with
        | none => rfl
        | some c2 => rcases c2 with ⟨p2, _⟩; cases p2 <;> simp [h1, h2] at hpa ⊢
      | some c1 =>
        rcases c1 with ⟨p1, _⟩
        cases h2 : m₂.cells a with
        | none => cases p1 <;> simp [h1, h2] at hpa ⊢
        | some c2 =>
          rcases c2 with ⟨p2, _⟩
          cases p1 <;> cases p2 <;> simp [h1, h2] at hpa ⊢
          exact hpa
    · simp only [AsmCore.Mem.perm, AsmCore.Mem.write8, heq, ↓reduceIte]; exact hp.1 a
  · by_cases heq : a = ea
    · subst heq
      have hpa := hp.1 a
      simp only [AsmCore.Mem.metaReadable, AsmCore.Mem.perm, AsmCore.Mem.write8, ↓reduceIte] at hpa ⊢
      cases h1 : m₁.cells a with
      | none =>
        cases h2 : m₂.cells a with
        | none => rfl
        | some c2 => rcases c2 with ⟨p2, _⟩; cases p2 <;> simp [h1, h2] at hpa ⊢
      | some c1 =>
        rcases c1 with ⟨p1, _⟩
        cases h2 : m₂.cells a with
        | none => cases p1 <;> simp [h1, h2] at hpa ⊢
        | some c2 =>
          rcases c2 with ⟨p2, _⟩
          cases p1 <;> cases p2 <;>
            simp [h1, h2, AsmCore.VmMeta.onWrite, AsmCore.VmMeta.readable] at hpa ⊢
    · simp only [AsmCore.Mem.metaReadable, AsmCore.Mem.write8, heq, ↓reduceIte]; exact hp.2 a

private theorem writeBytes_samePerms {m₁ m₂ : X86.Memory} (hp : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (bs : List (BitVec 8)) :
    SameMemPerms (m₁.writeBytes ea bs) (m₂.writeBytes ea bs) := by
  induction bs generalizing m₁ m₂ ea with
  | nil => exact hp
  | cons b rest ih => exact ih (write8_samePerms hp ea b) (ea + 1#64)

private theorem readBytes_eq_of_agree {m₁ m₂ : X86.Memory} {ea : BitVec 64} {n : Nat}
    (hag : ∀ a, InSpan ea n a → m₁.read8 a = m₂.read8 a) :
    m₁.readBytes ea n = m₂.readBytes ea n := by
  induction n generalizing ea with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.readBytes]
    congr 1
    · exact hag ea ⟨0, by omega, by simp⟩
    · apply ih
      intro a ⟨i, hi, heq⟩
      apply hag a ⟨i + 1, by omega, ?_⟩
      rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

private theorem read16_eq_of_agree {m₁ m₂ : X86.Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 2 a → m₁.read8 a = m₂.read8 a) : m₁.read16 ea = m₂.read16 ea := by
  simp only [AsmCore.Mem.read16]
  rw [hag _ ⟨0, by omega, rfl⟩, hag _ ⟨1, by omega, rfl⟩]

private theorem read32_eq_of_agree {m₁ m₂ : X86.Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 4 a → m₁.read8 a = m₂.read8 a) : m₁.read32 ea = m₂.read32 ea := by
  simp only [AsmCore.Mem.read32]
  rw [hag _ ⟨0, by omega, rfl⟩, hag _ ⟨1, by omega, rfl⟩,
      hag _ ⟨2, by omega, rfl⟩, hag _ ⟨3, by omega, rfl⟩]

private theorem read64_eq_of_agree {m₁ m₂ : X86.Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 8 a → m₁.read8 a = m₂.read8 a) : m₁.read64 ea = m₂.read64 ea := by
  simp only [AsmCore.Mem.read64]
  rw [hag _ ⟨0, by omega, rfl⟩, hag _ ⟨1, by omega, rfl⟩,
      hag _ ⟨2, by omega, rfl⟩, hag _ ⟨3, by omega, rfl⟩,
      hag _ ⟨4, by omega, rfl⟩, hag _ ⟨5, by omega, rfl⟩,
      hag _ ⟨6, by omega, rfl⟩, hag _ ⟨7, by omega, rfl⟩]

private theorem allPerm_inSpan {m : X86.Memory} {p : Option Perm → Bool} {ea : BitVec 64} {n : Nat}
    (h : m.allPerm p ea n = true) : ∀ a, InSpan ea n a → p (m.perm a) = true := by
  induction n generalizing ea with
  | zero => intro a ⟨i, hi, _⟩; omega
  | succ k ih =>
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true] at h
    intro a ⟨i, hi, ha⟩
    cases i with
    | zero => simpa [ha] using h.1
    | succ j =>
      apply ih h.2 a ⟨j, by omega, ?_⟩
      rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

private theorem not_frozen_of_perm_w {p : Option Perm} (hw : p.w = true) : p.frozen = false := by
  cases p with
  | none => cases hw
  | some q => simp [AsmCore.Perm.frozen, hw]

private theorem canRead_implies_allPerm_r {m : X86.Memory} {addr : BitVec 64} {n : Nat}
    (h : m.canRead addr n = true) : m.allPerm (·.r) addr n = true := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at h; exact h.1

private theorem canRead_one_implies_perm_r {m : X86.Memory} {addr : BitVec 64}
    (h : m.canRead addr 1 = true) : (m.perm addr).r = true := by
  have hr := canRead_implies_allPerm_r h
  simp only [AsmCore.Mem.allPerm, Bool.and_true] at hr; exact hr

private theorem slt_ofNat_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).slt 0#64 = false := by
  rw [BitVec.slt]
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by rw [BitVec.toNat_ofNat]; omega
    simp [BitVec.toNat_ofNat]; omega
  simp [h1]

private theorem slt_false_of_toNat_lt {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    x.slt 0#64 = false := by
  have hx : x = BitVec.ofNat 64 x.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hx]; exact slt_ofNat_false_of_lt h

private theorem ofNat_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn

private theorem max_rw_count_lt_2_63 : MAX_RW_COUNT < 2 ^ 63 := by decide
private theorem max_rw_count_lt_2_64 : MAX_RW_COUNT < 2 ^ 64 := by decide

private theorem leBytes32_length (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
private theorem leBytes64_length (v : BitVec 64) : (leBytes64 v).length = 8 := rfl

private theorem encodeX86Stat_length (ino : InodeId) (inode : FsInode) (nlink : Nat) :
    (encodeX86Stat ino inode nlink).length = 144 := by
  simp [encodeX86Stat, leBytes64, leBytes32]

private theorem encodeX86DevStat_length (mode : BitVec 32) (rdev : BitVec 64) :
    (encodeX86DevStat mode rdev).length = 144 := by
  simp [encodeX86DevStat, leBytes64, leBytes32]

private theorem encodeTimespec_length (ts : Timespec) : (encodeTimespec ts).length = 16 := by
  simp [encodeTimespec, leBytes64]

private theorem sigAltStack_toBytes_length (sas : SigAltStack) (sp : BitVec 64) :
    (sas.toBytes sp).length = 24 := by
  simp [SigAltStack.toBytes, leBytes64, leBytes32]

private theorem sigAction_toBytes_length (sa : SigAction) : sa.toBytes.length = 32 := by
  simp [SigAction.toBytes, leBytes64]

private theorem flatMap_leBytes64_length (ws : List (BitVec 64)) :
    (ws.flatMap leBytes64).length = 8 * ws.length := by
  induction ws with
  | nil => simp
  | cons w rest ih => simp [List.flatMap_cons, leBytes64, ih]; omega

private theorem encodeSchedAffinityMask_length (nrCpuIds : Nat) (words : List (BitVec 64))
    (numWords : Nat) : (encodeSchedAffinityMask nrCpuIds words numWords).length = 8 * numWords := by
  unfold AsmCore.encodeSchedAffinityMask; dsimp only
  rw [flatMap_leBytes64_length]
  split
  · split
    · rename_i heq
      have hlen : numWords = 0 := by have := congrArg List.length heq; simpa using this
      simp [hlen]
    · rename_i w0 ws heq
      have hlen := congrArg List.length heq; simp at hlen; simp [← hlen]
  · simp

private theorem applySyscallResult_status_eq (s : X86.State) (r : SyscallResult) :
    (applySyscallResult s r).status = r.status := by
  unfold applySyscallResult
  cases r.writeRet <;> cases r.advancePc <;> rfl

private theorem applySyscallResult_readReg64_rax {s : X86.State} {r : SyscallResult}
    (hw : r.writeRet = true) : (applySyscallResult s r).readReg64 .rax = r.ret := by
  unfold applySyscallResult
  simp only [hw, ↓reduceIte]
  cases r.advancePc <;> simp [CpuState.setRip, CpuState.readReg64, CpuState.writeReg64,
    RegFile.get, RegFile.set]

private theorem applySyscallResult_retVal_rax (s : X86.State) (m : X86.Memory) (os : LinuxOsState)
    (ret : BitVec 64) :
    (applySyscallResult s (SyscallResult.retVal m os ret)).readReg64 .rax = ret :=
  applySyscallResult_readReg64_rax rfl

private theorem applySyscallResult_mem (s : X86.State) (r : SyscallResult) :
    (applySyscallResult s r).mem = r.mem := by
  unfold applySyscallResult
  cases r.writeRet <;> cases r.advancePc <;> rfl

private def SameResultNonMem (r₁ r₂ : SyscallResult) : Prop :=
  r₁.os = r₂.os ∧ r₁.status = r₂.status ∧ r₁.ret = r₂.ret ∧
  r₁.writeRet = r₂.writeRet ∧ r₁.advancePc = r₂.advancePc

private theorem sameResultNonMem_retVal {m₁ m₂ : X86.Memory} {os₁ os₂ : LinuxOsState}
    {v₁ v₂ : BitVec 64} (hos : os₁ = os₂) (hv : v₁ = v₂) :
    SameResultNonMem (SyscallResult.retVal m₁ os₁ v₁) (SyscallResult.retVal m₂ os₂ v₂) :=
  ⟨hos, rfl, hv, rfl, rfl⟩

private theorem sameResultNonMem_trap {m₁ m₂ : X86.Memory} {os₁ os₂ : LinuxOsState} {msg : String}
    (hos : os₁ = os₂) :
    SameResultNonMem (SyscallResult.trap m₁ os₁ msg) (SyscallResult.trap m₂ os₂ msg) :=
  ⟨hos, rfl, rfl, rfl, rfl⟩

private theorem sameResultNonMem_ite {P : Prop} [Decidable P] {a₁ a₂ b₁ b₂ : SyscallResult}
    (ha : SameResultNonMem a₁ a₂) (hb : SameResultNonMem b₁ b₂) :
    SameResultNonMem (if P then a₁ else b₁) (if P then a₂ else b₂) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact hb

private theorem applySyscallResult_sameNonMem {s : X86.State} {m₂ : X86.Memory}
    {r₁ r₂ : SyscallResult} (h : SameResultNonMem r₁ r₂) :
    SameNonMem (applySyscallResult s r₁) (applySyscallResult (s.setMem m₂) r₂) := by
  rcases h with ⟨hos, hst, hret, hwr, hap⟩
  unfold applySyscallResult
  rw [hos, hst, hret, hwr, hap]
  cases r₂.writeRet <;> cases r₂.advancePc <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. `wrapSvcState` & `syscallPreState` Invariance -/

/-- Wrapping `sRaw` with frozen-byte preservation (`wrapSvcState s sRaw`) leaves
    `X86.linuxSvcEffects` unchanged across every syscall (including `poll` and `ppoll`, which
    read `s'.mem.read16` only on `canWrite` `revents` slots, where bytes are never frozen). -/
theorem linuxSvcEffects_wrapSvcState (s sRaw : X86.State) :
    linuxSvcEffects s (wrapSvcState s sRaw) = linuxSvcEffects s sRaw := by
  have hmem_agree : ∀ {ea : BitVec 64} {n : Nat}, s.mem.canWrite ea n = true →
      ∀ a, InSpan ea n a → (wrapSvcState s sRaw).mem.read8 a = sRaw.mem.read8 a := by
    intro ea n hcw a ha
    have hw : (s.mem.perm a).w = true := by
      unfold AsmCore.Mem.canWrite at hcw
      exact ((Bool.and_eq_true _ _).mp (allPerm_inSpan hcw a ha)).1
    have hnf : (s.mem.perm a).frozen = false := not_frozen_of_perm_w hw
    dsimp only [wrapSvcState, AsmCore.Mem.read8]
    cases hc : s.mem.cells a with
    | none => rfl
    | some c =>
      rcases c with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some p =>
        rcases p with ⟨perm, vm⟩
        have hpf : perm.frozen = false := by simpa [AsmCore.Mem.perm, hc] using hnf
        simp [hpf]
  have hppoll_entries :
      let a0 := s.readReg64 .rdi
      let nfds := (s.readReg32 .rsi).toNat
      let ufdsReadable :=
        decide (nfds > 0) && decide (nfds ≤ 1024) && decide (a0.toNat + nfds * 8 ≤ 2 ^ 64) &&
          s.mem.canRead a0 (nfds * 8)
      let revWritable :=
        decide (nfds > 0) && decide (nfds ≤ 1024) &&
          (List.range nfds).all fun i => s.mem.canWrite (a0 + BitVec.ofNat 64 (i * 8 + 6)) 2
      (if nfds == 0 then some []
       else if ufdsReadable && revWritable then
         some ((List.range nfds).map fun i =>
           let entry := a0 + BitVec.ofNat 64 (i * 8)
           (s.mem.read32 entry, s.mem.read16 (entry + 4#64), (wrapSvcState s sRaw).mem.read16 (entry + 6#64)))
       else none) =
      (if nfds == 0 then some []
       else if ufdsReadable && revWritable then
         some ((List.range nfds).map fun i =>
           let entry := a0 + BitVec.ofNat 64 (i * 8)
           (s.mem.read32 entry, s.mem.read16 (entry + 4#64), sRaw.mem.read16 (entry + 6#64)))
       else none) := by
    dsimp only
    by_cases h0 : ((s.readReg32 .rsi).toNat == 0) = true
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hrw
        refine congrArg some (List.map_congr_left fun i hi => ?_)
        have hall : (List.range (s.readReg32 .rsi).toNat).all
            (fun i => s.mem.canWrite (s.readReg64 .rdi + BitVec.ofNat 64 (i * 8 + 6)) 2) = true := by
          simp only [Bool.and_eq_true] at hrw; exact hrw.2.2
        have hcw : s.mem.canWrite (s.readReg64 .rdi + BitVec.ofNat 64 (i * 8 + 6)) 2 = true :=
          List.all_eq_true.mp hall i hi
        have haddr : s.readReg64 .rdi + BitVec.ofNat 64 (i * 8) + 6#64 =
            s.readReg64 .rdi + BitVec.ofNat 64 (i * 8 + 6) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        rw [haddr, read16_eq_of_agree (hmem_agree hcw)]
      · rfl
  have hrecvfrom : ∀ (cond : Bool) (w : Nat) (fl : BitVec 32) (tr : Bool) (ret : BitVec 64),
      (if cond && s.mem.canWrite (s.readReg64 .rsi) w then
        AsmCore.SyscallEvent.recvfrom (s.readReg32 .rdi)
          (some ((wrapSvcState s sRaw).mem.readBytes (s.readReg64 .rsi) w)) fl tr ret
       else AsmCore.SyscallEvent.recvfrom (s.readReg32 .rdi) none fl false ret) =
      (if cond && s.mem.canWrite (s.readReg64 .rsi) w then
        AsmCore.SyscallEvent.recvfrom (s.readReg32 .rdi)
          (some (sRaw.mem.readBytes (s.readReg64 .rsi) w)) fl tr ret
       else AsmCore.SyscallEvent.recvfrom (s.readReg32 .rdi) none fl false ret) := by
    intro cond w fl tr ret
    cases hcw : s.mem.canWrite (s.readReg64 .rsi) w
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [readBytes_eq_of_agree (hmem_agree hcw)]
  have hret_eq : (wrapSvcState s sRaw).readReg64 .rax = sRaw.readReg64 .rax := rfl
  have hst_eq : (wrapSvcState s sRaw).status = sRaw.status := rfl
  unfold linuxSvcEffects
  rw [hst_eq]
  cases sRaw.status with
  | Running =>
    dsimp only
    rw [hret_eq]
    split <;> try rfl
    · -- arm 7 (`__NR_poll`)
      exact congrArg (fun ev => Effect.varTime :: _ ++ _ ++ [Effect.syscall (.ppoll ev _ _)]) hppoll_entries
    · -- arm 45 (`__NR_recvfrom`)
      exact congrArg (fun ev => Effect.varTime :: _ ++ _ ++ _ ++ [Effect.syscall ev]) (hrecvfrom _ _ _ _ _)
    · -- arm 271 (`__NR_ppoll`)
      exact congrArg (fun ev => Effect.varTime :: _ ++ _ ++ _ ++ _ ++ [Effect.syscall (.ppoll ev _ _)]) hppoll_entries
  | Exited _ | Signaled _ | Halted | Panicked | OutOfMemory | Exception _ => rfl

/-- `syscallPreState insnLen s` only overwrites `RCX` and `R11`, so `linuxSvcEffects` is identical
    whether computed on `s` or on `syscallPreState insnLen s`. -/
theorem linuxSvcEffects_syscallPreState (insnLen : Nat) (s s' : X86.State) :
    linuxSvcEffects (syscallPreState insnLen s) s' = linuxSvcEffects s s' := by
  have hrax : (syscallPreState insnLen s).readReg64 .rax = s.readReg64 .rax := by
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
  have hrdi : (syscallPreState insnLen s).readReg64 .rdi = s.readReg64 .rdi := by
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
  have hrsi : (syscallPreState insnLen s).readReg64 .rsi = s.readReg64 .rsi := by
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
  have hrdx : (syscallPreState insnLen s).readReg64 .rdx = s.readReg64 .rdx := by
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
  have hr10 : (syscallPreState insnLen s).readReg64 .r10 = s.readReg64 .r10 := by
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
  have hr8 : (syscallPreState insnLen s).readReg64 .r8 = s.readReg64 .r8 := by
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
  have hr9 : (syscallPreState insnLen s).readReg64 .r9 = s.readReg64 .r9 := by
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
  have hrsp : (syscallPreState insnLen s).readReg64 .rsp = s.readReg64 .rsp := by
    simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
  have hw0 : (syscallPreState insnLen s).readReg32 .rdi = s.readReg32 .rdi := by
    simp [CpuState.readReg32, CpuState.readReg64] at hrdi ⊢; rw [hrdi]
  have hw1 : (syscallPreState insnLen s).readReg32 .rsi = s.readReg32 .rsi := by
    simp [CpuState.readReg32, CpuState.readReg64] at hrsi ⊢; rw [hrsi]
  have hw2 : (syscallPreState insnLen s).readReg32 .rdx = s.readReg32 .rdx := by
    simp [CpuState.readReg32, CpuState.readReg64] at hrdx ⊢; rw [hrdx]
  have hw3 : (syscallPreState insnLen s).readReg32 .r10 = s.readReg32 .r10 := by
    simp [CpuState.readReg32, CpuState.readReg64] at hr10 ⊢; rw [hr10]
  have hw4 : (syscallPreState insnLen s).readReg32 .r8 = s.readReg32 .r8 := by
    simp [CpuState.readReg32, CpuState.readReg64] at hr8 ⊢; rw [hr8]
  have hmem : (syscallPreState insnLen s).mem = s.mem := rfl
  have hos : (syscallPreState insnLen s).os = s.os := rfl
  unfold linuxSvcEffects
  simp only [hrax, hrdi, hrsi, hrdx, hr10, hr8, hr9, hrsp, hw0, hw1, hw2, hw3, hw4, hmem, hos]

/-! ## 3. Logical Reader & Poll Helper Alignment -/

private theorem readLogicalCStringAux_length_ge (m : X86.Memory) (ptr : BitVec 64) (fuel : Nat)
    (acc : List Char) (path : String) (h : readLogicalCStringAux m ptr fuel acc = some path) :
    acc.length ≤ path.length := by
  induction fuel generalizing ptr acc with
  | zero => simp [readLogicalCStringAux] at h
  | succ k ih =>
    simp only [readLogicalCStringAux] at h
    split at h
    · cases h
    · split at h
      · cases h; simp
      · have hle := ih (ptr + 1#64) (Char.ofNat (m.read8 ptr).toNat :: acc) h
        simp at hle; omega

private theorem readLogicalCStringAux_to_readCStringAux (m : X86.Memory) (ptr : BitVec 64)
    (fuel : Nat) (acc : List Char) (path : String)
    (h : readLogicalCStringAux m ptr fuel acc = some path) :
    readCStringAux m ptr fuel acc = .ok path := by
  induction fuel generalizing ptr acc with
  | zero => simp [readLogicalCStringAux] at h
  | succ k ih =>
    simp only [readLogicalCStringAux] at h
    split at h
    · cases h
    · rename_i hcr
      have hcr' : m.canRead ptr 1 = true := by simpa using hcr
      have hpr : (m.perm ptr).r = true := canRead_one_implies_perm_r hcr'
      simp only [readCStringAux, hpr, hcr', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hb; simp only [hb, ↓reduceIte]; cases h; rfl
      · rename_i hb; simp only [hb]
        exact ih (ptr + 1#64) (Char.ofNat (m.read8 ptr).toNat :: acc) h

private theorem readLogicalCStringAux_eq_of_agree {m₁ m₂ : X86.Memory} (hp : SameMemPerms m₁ m₂)
    (ptr : BitVec 64) (fuel : Nat) (acc : List Char) (path : String)
    (h : readLogicalCStringAux m₁ ptr fuel acc = some path)
    (hag : ∀ a, InSpan ptr (path.length - acc.length + 1) a → m₁.read8 a = m₂.read8 a) :
    readLogicalCStringAux m₂ ptr fuel acc = some path := by
  induction fuel generalizing ptr acc with
  | zero => simp [readLogicalCStringAux] at h
  | succ k ih =>
    simp only [readLogicalCStringAux] at h ⊢
    rw [← canRead_eq_of_samePerms hp]
    split at h
    · cases h
    · rename_i hcr
      simp only [hcr]
      have h0 : m₁.read8 ptr = m₂.read8 ptr := hag ptr ⟨0, by omega, by simp⟩
      rw [← h0]
      split at h
      · rename_i hb; simp only [hb, ↓reduceIte]; exact h
      · rename_i hb
        simp only [hb]
        have hge := readLogicalCStringAux_length_ge m₁ (ptr + 1#64) k
          (Char.ofNat (m₁.read8 ptr).toNat :: acc) path h
        simp only [List.length_cons] at hge
        apply ih (ptr + 1#64) (Char.ofNat (m₁.read8 ptr).toNat :: acc) h
        intro a ⟨i, hi, heq⟩
        apply hag a ⟨i + 1, by simp only [List.length_cons] at hi; omega, ?_⟩
        rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

private theorem readLogicalIovecsAux_to_readIovecs (m : X86.Memory) (os : LinuxOsState)
    (vec : BitVec 64) (n : Nat) (iovs : List (BitVec 64 × BitVec 64))
    (h : readLogicalIovecsAux m vec n = some iovs) :
    readIovecs m os vec n = .ok iovs := by
  induction n generalizing vec iovs with
  | zero => simp [readLogicalIovecsAux] at h; subst h; rfl
  | succ k ih =>
    simp only [readLogicalIovecsAux] at h
    split at h
    · cases h
    · rename_i hcr
      have hcr' : m.canRead vec 16 = true := by simpa using hcr
      have hpr : m.allPerm (·.r) vec 16 = true := canRead_implies_allPerm_r hcr'
      split at h
      · cases h
      · rename_i hslt
        simp only [readIovecs, hpr, hcr', hslt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hrest : readLogicalIovecsAux m (vec + 16#64) k with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          subst h; rw [ih (vec + 16#64) rest hrest]; rfl

private theorem readLogicalIovecsAux_eq_of_agree {m₁ m₂ : X86.Memory} (hp : SameMemPerms m₁ m₂)
    (vec : BitVec 64) (n : Nat) (iovs : List (BitVec 64 × BitVec 64))
    (h : readLogicalIovecsAux m₁ vec n = some iovs)
    (hag : ∀ a, InSpan vec (16 * n) a → m₁.read8 a = m₂.read8 a) :
    readLogicalIovecsAux m₂ vec n = some iovs := by
  induction n generalizing vec iovs with
  | zero => simp [readLogicalIovecsAux] at h ⊢; exact h
  | succ k ih =>
    simp only [readLogicalIovecsAux] at h ⊢
    rw [← canRead_eq_of_samePerms hp]
    split at h
    · cases h
    · rename_i hcr
      simp only [hcr]
      have hbase : m₁.read64 vec = m₂.read64 vec :=
        read64_eq_of_agree (fun a ha => hag a (inSpan_mono (by omega) ha))
      have hlen : m₁.read64 (vec + 8#64) = m₂.read64 (vec + 8#64) :=
        read64_eq_of_agree (fun a ha => hag a (inSpan_shift (off := 8) (by omega) ha))
      rw [← hbase, ← hlen]
      split at h
      · cases h
      · rename_i hslt
        simp only [hslt]
        cases hrest : readLogicalIovecsAux m₁ (vec + 16#64) k with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          subst h
          have hrest2 := ih (vec + 16#64) rest hrest
            (fun a ha => hag a (inSpan_shift (off := 16) (by omega) ha))
          simp [hrest2]

private theorem evalPpollEntries_props (fs : FsState) (m : X86.Memory) (ufds : BitVec 64)
    (rem idx count : Nat) (m' : X86.Memory) (count' : Nat)
    (h : evalPpollEntries fs m ufds rem idx count = some (m', count')) :
    count' ≤ count + rem ∧
    ∀ a, m'.cells a ≠ m.cells a →
      ∃ i, idx ≤ i ∧ i < idx + rem ∧ InSpan (ufds + BitVec.ofNat 64 (i * 8 + 6)) 2 a := by
  induction rem generalizing m idx count with
  | zero =>
    simp only [evalPpollEntries, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun _ hd => absurd rfl hd⟩
  | succ k ih =>
    have hstep : ∀ (v : BitVec 16) (dc : Nat), dc ≤ 1 →
        evalPpollEntries fs (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) v) ufds k (idx + 1) (count + dc) =
          some (m', count') →
        count' ≤ count + (k + 1) ∧
        ∀ a, m'.cells a ≠ m.cells a →
          ∃ i, idx ≤ i ∧ i < idx + (k + 1) ∧ InSpan (ufds + BitVec.ofNat 64 (i * 8 + 6)) 2 a := by
      intro v dc hdc hnext
      rcases ih (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) v) (idx + 1) (count + dc) hnext with
        ⟨hcnt, hcells⟩
      refine ⟨by omega, fun a hdiff => ?_⟩
      by_cases hmid : m'.cells a = (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) v).cells a
      · rw [hmid] at hdiff
        have hsp := write16_cells_diff hdiff
        have haddr : ufds + BitVec.ofNat 64 (idx * 8) + 6#64 = ufds + BitVec.ofNat 64 (idx * 8 + 6) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        rw [haddr] at hsp
        exact ⟨idx, Nat.le_refl _, by omega, hsp⟩
      · rcases hcells a hmid with ⟨i, hge, hlt, hsp⟩
        exact ⟨i, by omega, by omega, hsp⟩
    simp only [evalPpollEntries] at h
    split at h
    · exact hstep 0#16 0 (by omega) h
    · split at h
      · cases h
      · cases hfd : fs.fds ((m.read32 (ufds + BitVec.ofNat 64 (idx * 8))).zeroExtend 64) with
        | none =>
          rw [hfd] at h; dsimp only at h
          split at h
          · exact hstep POLLNVAL 1 (by omega) h
          · cases h
        | some desc =>
          rw [hfd] at h; dsimp only at h
          split at h
          · exact hstep 0#16 0 (by omega) h
          · cases h

private theorem writePollRevents_cells_diff (m : X86.Memory) (ufds : BitVec 64)
    (revs : List (BitVec 16)) (a : BitVec 64)
    (hdiff : (writePollRevents m ufds revs).cells a ≠ m.cells a) :
    ∃ i, i < revs.length ∧ InSpan (ufds + BitVec.ofNat 64 (i * 8 + 6)) 2 a := by
  induction revs generalizing m ufds with
  | nil => exact absurd rfl hdiff
  | cons rev rest ih =>
    simp only [writePollRevents] at hdiff
    by_cases hmid : (writePollRevents (m.write16 (ufds + 6#64) rev) (ufds + 8#64) rest).cells a =
        (m.write16 (ufds + 6#64) rev).cells a
    · rw [hmid] at hdiff
      refine ⟨0, by simp, ?_⟩
      simpa using write16_cells_diff hdiff
    · rcases ih (m.write16 (ufds + 6#64) rev) (ufds + 8#64) hmid with ⟨j, hj, hsp⟩
      refine ⟨j + 1, by simp; omega, ?_⟩
      have haddr : ufds + 8#64 + BitVec.ofNat 64 (j * 8 + 6) =
          ufds + BitVec.ofNat 64 ((j + 1) * 8 + 6) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_comm, Nat.add_left_comm]
      rwa [haddr] at hsp

private theorem evalPpollEntries_count_eq_of_agree (fs : FsState) (ufds : BitVec 64)
    (rem idx count : Nat) (hnoWrap : ufds.toNat + (idx + rem) * 8 ≤ 2 ^ 64)
    {m₁ m₂ : X86.Memory}
    (hag : ∀ j, idx ≤ j → j < idx + rem → ∀ k, k < 6 →
      m₁.read8 (ufds + BitVec.ofNat 64 (j * 8 + k)) =
      m₂.read8 (ufds + BitVec.ofNat 64 (j * 8 + k))) :
    (evalPpollEntries fs m₁ ufds rem idx count).map Prod.snd =
    (evalPpollEntries fs m₂ ufds rem idx count).map Prod.snd := by
  induction rem generalizing idx count m₁ m₂ with
  | zero => rfl
  | succ k ih =>
    have hfd : m₁.read32 (ufds + BitVec.ofNat 64 (idx * 8)) =
        m₂.read32 (ufds + BitVec.ofNat 64 (idx * 8)) := by
      apply read32_eq_of_agree
      rintro a ⟨o, ho, rfl⟩
      have haddr : ufds + BitVec.ofNat 64 (idx * 8) + BitVec.ofNat 64 o =
          ufds + BitVec.ofNat 64 (idx * 8 + o) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [haddr]; exact hag idx (Nat.le_refl _) (by omega) o (by omega)
    have hev : m₁.read16 (ufds + BitVec.ofNat 64 (idx * 8) + 4#64) =
        m₂.read16 (ufds + BitVec.ofNat 64 (idx * 8) + 4#64) := by
      apply read16_eq_of_agree
      rintro a ⟨o, ho, rfl⟩
      have haddr : ufds + BitVec.ofNat 64 (idx * 8) + 4#64 + BitVec.ofNat 64 o =
          ufds + BitVec.ofNat 64 (idx * 8 + (4 + o)) := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp
      rw [haddr]; exact hag idx (Nat.le_refl _) (by omega) (4 + o) (by omega)
    have hstep_hag : ∀ (v : BitVec 16) (j : Nat), idx + 1 ≤ j → j < idx + 1 + k →
        ∀ o, o < 6 →
          (m₁.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) v).read8 (ufds + BitVec.ofNat 64 (j * 8 + o)) =
          (m₂.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) v).read8 (ufds + BitVec.ofNat 64 (j * 8 + o)) := by
      intro v j hge hlt o ho
      have hnot : ¬ InSpan (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) 2 (ufds + BitVec.ofNat 64 (j * 8 + o)) := by
        rintro ⟨t, ht, heq⟩
        have haddr1 : ufds + BitVec.ofNat 64 (idx * 8) + 6#64 + BitVec.ofNat 64 t =
            ufds + BitVec.ofNat 64 (idx * 8 + 6 + t) := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [Nat.add_assoc]
        rw [haddr1] at heq
        have hsub := congrArg (fun x => (x - ufds).toNat) heq
        have hcancel : ∀ (y : BitVec 64), (ufds + y) - ufds = y := fun y => by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]
        rw [hcancel, hcancel] at hsub
        simp only [BitVec.toNat_ofNat] at hsub
        have hb1 : j * 8 + o < 2 ^ 64 := by omega
        have hb2 : idx * 8 + 6 + t < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hsub
        omega
      have hc1 : (m₁.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) v).cells (ufds + BitVec.ofNat 64 (j * 8 + o)) =
          m₁.cells (ufds + BitVec.ofNat 64 (j * 8 + o)) :=
        Classical.byContradiction fun hd => hnot (write16_cells_diff hd)
      have hc2 : (m₂.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) v).cells (ufds + BitVec.ofNat 64 (j * 8 + o)) =
          m₂.cells (ufds + BitVec.ofNat 64 (j * 8 + o)) :=
        Classical.byContradiction fun hd => hnot (write16_cells_diff hd)
      simp only [AsmCore.Mem.read8, hc1, hc2]
      exact hag j (by omega) (by omega) o ho
    simp only [evalPpollEntries, ← hfd, ← hev]
    split
    · exact ih (idx + 1) count (by omega) (hstep_hag 0#16)
    · split
      · rfl
      · cases fs.fds ((m₁.read32 (ufds + BitVec.ofNat 64 (idx * 8))).zeroExtend 64) with
        | none =>
          dsimp only
          split
          · exact ih (idx + 1) (count + 1) (by omega) (hstep_hag POLLNVAL)
          · rfl
        | some desc =>
          dsimp only
          split
          · exact ih (idx + 1) count (by omega) (hstep_hag 0#16)
          · rfl

private theorem validPollRevents_iff_of_agree (fs : FsState) (ufds : BitVec 64)
    {m₁ m₂ : X86.Memory} (revs : List (BitVec 16))
    (hag : ∀ a, InSpan ufds (revs.length * 8) a → m₁.read8 a = m₂.read8 a) :
    ValidPollRevents fs ufds m₁ revs ↔ ValidPollRevents fs ufds m₂ revs := by
  induction revs generalizing ufds with
  | nil => simp [ValidPollRevents]
  | cons rev rest ih =>
    have hfd : m₁.read32 ufds = m₂.read32 ufds :=
      read32_eq_of_agree (fun a ha => hag a (inSpan_mono (by simp; omega) ha))
    have hev : m₁.read16 (ufds + 4#64) = m₂.read16 (ufds + 4#64) :=
      read16_eq_of_agree (fun a ha => hag a (inSpan_shift (off := 4) (by simp; omega) ha))
    have hrest := ih (ufds + 8#64) (fun a ha => hag a (inSpan_shift (off := 8) (by simp; omega) ha))
    simp only [ValidPollRevents, hfd, hev, hrest]

private theorem readTimespec_eq_of_agree {m₁ m₂ : X86.Memory} (hp : SameMemPerms m₁ m₂)
    (ptr : BitVec 64)
    (hag : decide (ptr.toNat + 16 ≤ 2 ^ 64) = true → m₁.canRead ptr 16 = true →
      ∀ a, InSpan ptr 16 a → m₁.read8 a = m₂.read8 a) :
    readTimespec m₁ ptr = readTimespec m₂ ptr := by
  unfold readTimespec
  rw [allPerm_eq_of_samePerms hp, canRead_eq_of_samePerms hp]
  by_cases h1 : (!decide (ptr.toNat + TIMESPEC_SIZE ≤ 2 ^ 64) || !m₂.allPerm (·.r) ptr TIMESPEC_SIZE) = true
  · rw [ite_of_pos h1, ite_of_pos h1]
  · rw [ite_of_neg h1, ite_of_neg h1]
    by_cases h2 : (!m₂.canRead ptr TIMESPEC_SIZE) = true
    · rw [ite_of_pos h2, ite_of_pos h2]
    · rw [ite_of_neg h2, ite_of_neg h2]
      have hf1 := Bool.eq_false_iff.mpr h1
      have hf2 := Bool.eq_false_iff.mpr h2
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', TIMESPEC_SIZE] at hf1 hf2
      have hcr1 : m₁.canRead ptr 16 = true := by rw [canRead_eq_of_samePerms hp]; exact hf2
      have hbytes := hag hf1.1 hcr1
      have hr0 := read64_eq_of_agree (fun a ha => hbytes a (inSpan_mono (by omega) ha))
      have hr1 := read64_eq_of_agree (fun a ha => hbytes a (inSpan_shift (off := 8) (by omega) ha))
      simp only [TIMESPEC_NSEC_OFF, hr0, hr1]

/-! ## 4. Unconditional `poll` (`7`) & `ppoll` (`271`) Footprint Soundness -/

/-- **Unconditional `poll` (`7`) write-footprint completeness:** even though `__NR_poll` emits
    `.varTime`, every memory cell modified by `execPoll` lies inside some `.memWrite` emitted by
    `X86.linuxSvcEffects`. -/
theorem execPoll_write_footprint (s : X86.State) (hnr : s.readReg64 .rax = __NR_poll) :
    let s' := liftHandler execPoll s
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro s' a hdiff
  have haux : ∀ r0, r0 = execPoll x86Abi (x86Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.status = .Running ∧ r0.writeRet = true ∧ r0.ret.slt 0#64 = false ∧
      let nfds := (s.readReg32 .rsi).toNat
      nfds > 0 ∧ nfds ≤ 1024 ∧ (s.readReg64 .rdi).toNat + nfds * 8 ≤ 2 ^ 64 ∧
      s.mem.canRead (s.readReg64 .rdi) (nfds * 8) = true ∧
      allPpollReventsWritable s.mem (s.readReg64 .rdi) nfds = true ∧
      ∃ i, i < nfds ∧ InSpan (s.readReg64 .rdi + BitVec.ofNat 64 (i * 8 + 6)) 2 a := by
    intro r0 hr0 hd
    unfold execPoll at hr0; dsimp only [x86Args] at hr0
    by_cases h1 : ((s.readReg64 .rdx).truncate 32 != 0#32) = true
    · rw [ite_of_pos h1] at hr0; subst hr0; exact absurd rfl hd
    · rw [ite_of_neg h1] at hr0
      by_cases h2 : ((s.readReg64 .rsi).truncate 32).toNat > FsState.maxOpenFds
      · rw [ite_of_pos h2] at hr0; subst hr0; exact absurd rfl hd
      · rw [ite_of_neg h2] at hr0
        by_cases h3 : (((s.readReg64 .rsi).truncate 32).toNat == 0) = true
        · rw [ite_of_pos h3] at hr0; split at hr0 <;> (subst hr0; exact absurd rfl hd)
        · rw [ite_of_neg h3] at hr0
          by_cases h4 : (!decide ((s.readReg64 .rdi).toNat + ((s.readReg64 .rsi).truncate 32).toNat * 8 ≤ 2 ^ 64) ||
              !s.mem.allPerm (·.r) (s.readReg64 .rdi) (((s.readReg64 .rsi).truncate 32).toNat * 8)) = true
          · rw [ite_of_pos h4] at hr0; subst hr0; exact absurd rfl hd
          · rw [ite_of_neg h4] at hr0
            by_cases h5 : (!s.mem.canRead (s.readReg64 .rdi) (((s.readReg64 .rsi).truncate 32).toNat * 8)) = true
            · rw [ite_of_pos h5] at hr0; subst hr0; exact absurd rfl hd
            · rw [ite_of_neg h5] at hr0
              cases hev : evalPpollEntries s.os.fs s.mem (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat 0 0 with
              | none => rw [hev] at hr0; subst hr0; exact absurd rfl hd
              | some p =>
                rcases p with ⟨m', count⟩
                rw [hev] at hr0; dsimp only at hr0
                by_cases h6 : allPpollReventsWritable s.mem (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat = true
                · rw [ite_of_pos h6] at hr0; subst hr0
                  rcases evalPpollEntries_props s.os.fs s.mem (s.readReg64 .rdi) _ 0 0 m' count hev with ⟨hcnt, hcells⟩
                  rcases hcells a hd with ⟨i, _, hi, hsp⟩
                  have hpos : ((s.readReg32 .rsi).toNat) > 0 := by
                    have hne0 : ((s.readReg64 .rsi).truncate 32).toNat ≠ 0 := fun hz => h3 (by simp [hz])
                    simpa [CpuState.readReg32, CpuState.readReg64] using Nat.pos_of_ne_zero hne0
                  have hle : (s.readReg32 .rsi).toNat ≤ 1024 := by
                    simpa [CpuState.readReg32, CpuState.readReg64, FsState.maxOpenFds] using (Nat.not_lt.mp h2)
                  have hnw : (s.readReg64 .rdi).toNat + (s.readReg32 .rsi).toNat * 8 ≤ 2 ^ 64 := by
                    have hf := Bool.eq_false_iff.mpr h4
                    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hf
                    exact hf.1
                  have hcr : s.mem.canRead (s.readReg64 .rdi) ((s.readReg32 .rsi).toNat * 8) = true := by
                    have hf := Bool.eq_false_iff.mpr h5
                    simp only [Bool.not_eq_false'] at hf; exact hf
                  have hslt : (BitVec.ofNat 64 count).slt 0#64 = false :=
                    slt_ofNat_false_of_lt (by omega)
                  have h32 : ((s.readReg64 .rsi).truncate 32).toNat = (s.readReg32 .rsi).toNat := rfl
                  exact ⟨rfl, rfl, hslt, hpos, hle, hnw, hcr, h6, i, by omega, hsp⟩
                · rw [ite_of_neg h6] at hr0; split at hr0 <;> (subst hr0; exact absurd rfl hd)
  have hmem : s'.mem = (execPoll x86Abi (x86Args s) s.mem s.os).mem := applySyscallResult_mem _ _
  rw [hmem] at hdiff
  rcases haux _ rfl hdiff with ⟨hrst, hwr, hslt, hpos, hle, hnw, hcr, hrev, i, hi, hsp⟩
  have hst' : s'.status = .Running := by
    rw [show s' = liftHandler execPoll s from rfl, liftHandler, applySyscallResult_status_eq, hrst]
  have hrax' : s'.readReg64 .rax = (execPoll x86Abi (x86Args s) s.mem s.os).ret :=
    applySyscallResult_readReg64_rax hwr
  refine ⟨s.readReg64 .rdi + BitVec.ofNat 64 (i * 8 + 6), 2, ?_, hsp⟩
  unfold linuxSvcEffects
  rw [hst', hnr, hrax']
  have hrw_true : (decide ((s.readReg32 .rsi).toNat > 0) && decide ((s.readReg32 .rsi).toNat ≤ 1024) &&
      decide ((s.readReg64 .rdi).toNat + (s.readReg32 .rsi).toNat * 8 ≤ 2 ^ 64) &&
      s.mem.canRead (s.readReg64 .rdi) ((s.readReg32 .rsi).toNat * 8)) = true := by
    simp [hpos, hle, hnw, hcr]
  have hwr_true : (decide ((s.readReg32 .rsi).toNat > 0) && decide ((s.readReg32 .rsi).toNat ≤ 1024) &&
      (List.range (s.readReg32 .rsi).toNat).all fun j =>
        s.mem.canWrite (s.readReg64 .rdi + BitVec.ofNat 64 (j * 8 + 6)) 2) = true := by
    simpa [allPpollReventsWritable, hpos, hle] using hrev
  simp [__NR_poll, hrw_true, hwr_true, hslt]
  exact ⟨i, hi, rfl⟩

/-- **Unconditional `poll` (`7`) read-footprint completeness (normal `.Running` return):**
    whenever `execPoll` returns `.Running`, memories sharing `SameMemPerms` and agreeing on
    `InReadFootprint (linuxSvcEffects s s')` yield identical non-memory post-state. -/
theorem execPoll_running_read_footprint {s : X86.State} {m₂ : X86.Memory}
    (hnr : s.readReg64 .rax = __NR_poll)
    (hrun' : (liftHandler execPoll s).status = .Running)
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (liftHandler execPoll s)) a →
      s.mem.read8 a = m₂.read8 a) :
    SameNonMem (liftHandler execPoll s) (liftHandler execPoll (s.setMem m₂)) := by
  apply applySyscallResult_sameNonMem
  have haux : ∀ (r₁ r₂ : SyscallResult),
      r₁ = execPoll x86Abi (x86Args s) s.mem s.os →
      r₂ = execPoll x86Abi (x86Args s) m₂ s.os →
      r₁.status = .Running →
      SameResultNonMem r₁ r₂ := by
    intro r₁ r₂ hr₁ hr₂ hr1run
    unfold execPoll at hr₁ hr₂; dsimp only [x86Args] at hr₁ hr₂
    by_cases h1 : ((s.readReg64 .rdx).truncate 32 != 0#32) = true
    · rw [ite_of_pos h1] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
    · rw [ite_of_neg h1] at hr₁ hr₂
      by_cases h2 : ((s.readReg64 .rsi).truncate 32).toNat > FsState.maxOpenFds
      · rw [ite_of_pos h2] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
      · rw [ite_of_neg h2] at hr₁ hr₂
        by_cases h3 : (((s.readReg64 .rsi).truncate 32).toNat == 0) = true
        · rw [ite_of_pos h3] at hr₁ hr₂
          by_cases hlim : (s.readReg64 .rdi).toNat > x86Abi.userVaLimit.toNat
          · rw [ite_of_pos hlim] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg hlim] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
        · rw [ite_of_neg h3] at hr₁ hr₂
          rw [allPerm_eq_of_samePerms hp, canRead_eq_of_samePerms hp] at hr₁
          by_cases h4 : (!decide ((s.readReg64 .rdi).toNat + ((s.readReg64 .rsi).truncate 32).toNat * 8 ≤ 2 ^ 64) ||
              !m₂.allPerm (·.r) (s.readReg64 .rdi) (((s.readReg64 .rsi).truncate 32).toNat * 8)) = true
          · rw [ite_of_pos h4] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg h4] at hr₁ hr₂
            by_cases h5 : (!m₂.canRead (s.readReg64 .rdi) (((s.readReg64 .rsi).truncate 32).toNat * 8)) = true
            · rw [ite_of_pos h5] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
            · rw [ite_of_neg h5] at hr₁ hr₂
              have hpos : (s.readReg32 .rsi).toNat > 0 := by
                have hne0 : ((s.readReg64 .rsi).truncate 32).toNat ≠ 0 := fun hz => h3 (by simp [hz])
                simpa [CpuState.readReg32, CpuState.readReg64] using Nat.pos_of_ne_zero hne0
              have hle : (s.readReg32 .rsi).toNat ≤ 1024 := by
                simpa [CpuState.readReg32, CpuState.readReg64, FsState.maxOpenFds] using (Nat.not_lt.mp h2)
              have hnw : (s.readReg64 .rdi).toNat + (s.readReg32 .rsi).toNat * 8 ≤ 2 ^ 64 := by
                have hf := Bool.eq_false_iff.mpr h4
                simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hf
                exact hf.1
              have hcr1 : s.mem.canRead (s.readReg64 .rdi) ((s.readReg32 .rsi).toNat * 8) = true := by
                rw [canRead_eq_of_samePerms hp]
                have hf := Bool.eq_false_iff.mpr h5; simp only [Bool.not_eq_false'] at hf; exact hf
              have hbytes : ∀ a, InSpan (s.readReg64 .rdi) ((s.readReg32 .rsi).toNat * 8) a →
                  s.mem.read8 a = m₂.read8 a := by
                intro a hsp
                apply hag a
                refine ⟨s.readReg64 .rdi, (s.readReg32 .rsi).toNat * 8, ?_, hsp⟩
                unfold linuxSvcEffects
                rw [hrun', hnr]
                simp [__NR_poll, hpos, hle, hnw, hcr1]
              have hcnt := evalPpollEntries_count_eq_of_agree s.os.fs (s.readReg64 .rdi)
                (s.readReg32 .rsi).toNat 0 0 (by simpa using hnw)
                (fun j _ hj k hk => hbytes _ ⟨j * 8 + k, by omega, rfl⟩)
              have hrevEq : allPpollReventsWritable s.mem (s.readReg64 .rdi) (s.readReg32 .rsi).toNat =
                  allPpollReventsWritable m₂ (s.readReg64 .rdi) (s.readReg32 .rsi).toNat := by
                unfold allPpollReventsWritable
                exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true, canWrite_eq_of_samePerms hp])
              have hanyEq : anyPpollReventsWritable s.mem (s.readReg64 .rdi) (s.readReg32 .rsi).toNat =
                  anyPpollReventsWritable m₂ (s.readReg64 .rdi) (s.readReg32 .rsi).toNat := by
                unfold anyPpollReventsWritable
                exact Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, canWrite_eq_of_samePerms hp])
              cases hev1 : evalPpollEntries s.os.fs s.mem (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat 0 0 with
              | none =>
                rw [hev1] at hr₁; rw [hr₁] at hr1run; cases hr1run
              | some p1 =>
                rcases p1 with ⟨m1', c1⟩
                change Option.map Prod.snd (evalPpollEntries s.os.fs s.mem (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat 0 0) =
                  Option.map Prod.snd (evalPpollEntries s.os.fs m₂ (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat 0 0) at hcnt
                rw [hev1] at hcnt
                cases hev2 : evalPpollEntries s.os.fs m₂ (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat 0 0 with
                | none => rw [hev2] at hcnt; cases hcnt
                | some p2 =>
                  rcases p2 with ⟨m2', c2⟩
                  rw [hev2] at hcnt; simp only [Option.map_some, Option.some.injEq] at hcnt
                  subst hcnt
                  rw [hev1] at hr₁; rw [hev2] at hr₂; dsimp only at hr₁ hr₂
                  change allPpollReventsWritable s.mem (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat =
                    allPpollReventsWritable m₂ (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat at hrevEq
                  change anyPpollReventsWritable s.mem (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat =
                    anyPpollReventsWritable m₂ (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat at hanyEq
                  rw [hrevEq, hanyEq] at hr₁
                  by_cases ha : allPpollReventsWritable m₂ (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat = true
                  · rw [ite_of_pos ha] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                  · rw [ite_of_neg ha] at hr₁ hr₂
                    by_cases hb : (!anyPpollReventsWritable m₂ (s.readReg64 .rdi) ((s.readReg64 .rsi).truncate 32).toNat) = true
                    · rw [ite_of_pos hb] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg hb] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
  exact haux _ _ rfl rfl (by simpa [liftHandler, applySyscallResult_status_eq] using hrun')

private theorem readTimespec_ok_props {m : X86.Memory} {ptr tvSec tvNsec : BitVec 64}
    (h : readTimespec m ptr = .ok (tvSec, tvNsec)) :
    ptr.toNat + 16 ≤ 2 ^ 64 ∧ m.canRead ptr 16 = true ∧
    m.read64 ptr = tvSec ∧ m.read64 (ptr + 8#64) = tvNsec := by
  unfold readTimespec at h
  by_cases h1 : (!decide (ptr.toNat + TIMESPEC_SIZE ≤ 2 ^ 64) || !m.allPerm (·.r) ptr TIMESPEC_SIZE) = true
  · rw [ite_of_pos h1] at h; cases h
  · rw [ite_of_neg h1] at h
    by_cases h2 : (!m.canRead ptr TIMESPEC_SIZE) = true
    · rw [ite_of_pos h2] at h; cases h
    · rw [ite_of_neg h2] at h
      have hf1 := Bool.eq_false_iff.mpr h1
      have hf2 := Bool.eq_false_iff.mpr h2
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', TIMESPEC_SIZE] at hf1 hf2
      simp only [TIMESPEC_NSEC_OFF] at h
      cases h
      exact ⟨of_decide_eq_true hf1.1, hf2, rfl, rfl⟩

/-- **Unconditional `ppoll` (`271`) write-footprint completeness:** covers normal non-negative
    returns (`count ≥ 0`), `-EINTR` revents zeroing on the relational socket-polling path, and
    positive-timeout remaining-timespec writeback (`finishTsp`). -/
theorem execPpollRel_write_footprint {s s' : X86.State} (hnr : s.readReg64 .rax = __NR_ppoll)
    (hrel : liftRel AsmCore.execPpollRel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  have hnoop : ∀ {r : SyscallResult}, r.mem = s.mem → s' = applySyscallResult s r →
      InWriteFootprint (linuxSvcEffects s s') a := fun hmem hs' => by
    subst hs'; rw [applySyscallResult_mem] at hdiff
    exact absurd (congrArg (fun m => m.cells a) hmem) hdiff
  have hfinish : ∀ (m' : X86.Memory) (ret : BitVec 64),
      s' = applySyscallResult s (SyscallResult.retVal m' s.os ret) →
      (!ret.slt 0#64 || ret == -AsmCore.EINTR) = true →
      let nfds := (s.readReg32 .rsi).toNat
      nfds > 0 → nfds ≤ 1024 → (s.readReg64 .rdi).toNat + nfds * 8 ≤ 2 ^ 64 →
      s.mem.canRead (s.readReg64 .rdi) (nfds * 8) = true →
      allPpollReventsWritable s.mem (s.readReg64 .rdi) nfds = true →
      (∃ i, i < nfds ∧ InSpan (s.readReg64 .rdi + BitVec.ofNat 64 (i * 8 + 6)) 2 a) →
      InWriteFootprint (linuxSvcEffects s s') a := by
    dsimp only
    intro m' ret hs' hretCond hpos hle hnw hcr hrev ⟨i, hi, hsp⟩
    subst hs'
    have hst' : (applySyscallResult s (SyscallResult.retVal m' s.os ret)).status = .Running :=
      applySyscallResult_status_eq _ _
    have hrax' : (applySyscallResult s (SyscallResult.retVal m' s.os ret)).readReg64 .rax = ret :=
      applySyscallResult_retVal_rax _ _ _ _
    refine ⟨s.readReg64 .rdi + BitVec.ofNat 64 (i * 8 + 6), 2, ?_, hsp⟩
    unfold linuxSvcEffects
    rw [hst', hnr, hrax']
    have hrw_true : (decide ((s.readReg32 .rsi).toNat > 0) && decide ((s.readReg32 .rsi).toNat ≤ 1024) &&
        decide ((s.readReg64 .rdi).toNat + (s.readReg32 .rsi).toNat * 8 ≤ 2 ^ 64) &&
        s.mem.canRead (s.readReg64 .rdi) ((s.readReg32 .rsi).toNat * 8)) = true := by
      simp [hpos, hle, hnw, hcr]
    have hwr_true : (decide ((s.readReg32 .rsi).toNat > 0) && decide ((s.readReg32 .rsi).toNat ≤ 1024) &&
        (List.range (s.readReg32 .rsi).toNat).all fun j =>
          s.mem.canWrite (s.readReg64 .rdi + BitVec.ofNat 64 (j * 8 + 6)) 2) = true := by
      simpa [allPpollReventsWritable, hpos, hle] using hrev
    simp [__NR_ppoll, hrw_true, hwr_true, hretCond]
    exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  have hfinishTspWrite : ∀ (m' : X86.Memory) (ret : BitVec 64),
      s' = applySyscallResult s (SyscallResult.retVal m' s.os ret) →
      (s.readReg64 .rdx != 0#64) = true →
      (s.readReg64 .rdx).toNat + 16 ≤ 2 ^ 64 →
      s.mem.canRead (s.readReg64 .rdx) 16 = true →
      let sec := s.mem.read64 (s.readReg64 .rdx)
      let nsec := s.mem.read64 (s.readReg64 .rdx + 8#64)
      (sec ≠ 0#64 ∨ nsec ≠ 0#64) →
      sec.slt 0#64 = false → nsec.slt 0#64 = false → nsec.toNat < 1000000000 →
      s.readReg64 .r10 = 0#64 →
      s.mem.canWrite (s.readReg64 .rdx) 16 = true →
      InSpan (s.readReg64 .rdx) 16 a →
      InWriteFootprint (linuxSvcEffects s s') a := by
    dsimp only
    intro m' ret hs' hne hnw hcr hnz hsecGe hnsecGe hnsecLt hsig0 hcw hsp
    subst hs'
    have hst' : (applySyscallResult s (SyscallResult.retVal m' s.os ret)).status = .Running :=
      applySyscallResult_status_eq _ _
    refine ⟨s.readReg64 .rdx, 16, ?_, hsp⟩
    unfold linuxSvcEffects
    rw [hst', hnr]
    simp [__NR_ppoll, hne, hnw, hcr, hnz, hsecGe, hnsecGe, hnsecLt, hsig0, hcw]
  let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
      (m1 : X86.Memory) (ret : BitVec 64) : Prop :=
    let tsp := (x86Args s).a2
    if tsp == 0#64 || isZeroTimeout then
      s' = applySyscallResult s (SyscallResult.retVal m1 s.os ret)
    else if !s.mem.canWrite tsp 16 then
      if !s.mem.canWrite tsp 1 then
        s' = applySyscallResult s (SyscallResult.retVal m1 s.os ret)
      else
        s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
    else
      ∃ remSec remNsec : BitVec 64,
        !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
        s' = applySyscallResult s (SyscallResult.retVal
          (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret)
  have hpost : ∀ (tvSec tvNsec : BitVec 64) (isZero : Bool),
      (((x86Args s).a2 == 0#64 || isZero) = false →
        (s.readReg64 .rdx != 0#64) = true ∧
        (s.readReg64 .rdx).toNat + 16 ≤ 2 ^ 64 ∧
        s.mem.canRead (s.readReg64 .rdx) 16 = true ∧
        s.mem.read64 (s.readReg64 .rdx) = tvSec ∧
        s.mem.read64 (s.readReg64 .rdx + 8#64) = tvNsec ∧
        (tvSec ≠ 0#64 ∨ tvNsec ≠ 0#64) ∧
        tvSec.slt 0#64 = false ∧ tvNsec.slt 0#64 = false ∧ tvNsec.toNat < 1000000000) →
      (if (x86Args s).a3 != 0#64 && (x86Args s).a4 != 8#64 then
         s' = applySyscallResult s (SyscallResult.retVal s.mem s.os (-EINVAL))
       else if (x86Args s).a3 != 0#64 then
         if !decide ((x86Args s).a3.toNat + 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) (x86Args s).a3 8 then
           s' = applySyscallResult s (SyscallResult.retVal s.mem s.os EFAULT_RET)
         else s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll (non-null sigmask)")
       else if ((x86Args s).a1.truncate 32).toNat > FsState.maxOpenFds then
         finishTsp tvSec tvNsec isZero s.mem (-EINVAL)
       else if ((x86Args s).a1.truncate 32).toNat == 0 then
         if !decide ((x86Args s).a0.toNat ≤ x86Abi.userVaLimit.toNat) then
           finishTsp tvSec tvNsec isZero s.mem EFAULT_RET
         else if isZero then s' = applySyscallResult s (SyscallResult.retVal s.mem s.os 0#64)
         else if (x86Args s).a2 == 0#64 then
           s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
         else finishTsp tvSec tvNsec false s.mem 0#64 ∨
              finishTsp tvSec tvNsec false s.mem (-EINTR)
       else if !decide ((x86Args s).a0.toNat + ((x86Args s).a1.truncate 32).toNat * 8 ≤ 2 ^ 64) ||
           !s.mem.allPerm (·.r) (x86Args s).a0 (((x86Args s).a1.truncate 32).toNat * 8) then
         finishTsp tvSec tvNsec isZero s.mem EFAULT_RET
       else if !s.mem.canRead (x86Args s).a0 (((x86Args s).a1.truncate 32).toNat * 8) then
         s' = applySyscallResult s (SyscallResult.trap s.mem s.os "ppoll ufds in lazy-free memory")
       else
         let ufds := (x86Args s).a0
         let nfds := ((x86Args s).a1.truncate 32).toNat
         let tsp := (x86Args s).a2
         let runRel : Prop :=
           let allRelOk := (List.range nfds).all fun i =>
             let entry := ufds + BitVec.ofNat 64 (i * 8)
             let fd := s.mem.read32 entry
             let events := s.mem.read16 (entry + 4#64)
             if fd.slt 0#32 then true
             else match s.os.fs.fds (fd.zeroExtend 64) with
               | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
               | some desc => match desc.kind with
                 | .oPath => true
                 | .socket sock => sock.isPollable &&
                     (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                 | _ => false
           let hasPollableSock := (List.range nfds).any fun i =>
             let fd := s.mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
             if fd.slt 0#32 then false
             else match s.os.fs.fds (fd.zeroExtend 64) with
               | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
               | none => false
           if allRelOk && hasPollableSock then
             if !allPpollReventsWritable s.mem ufds nfds then
               if !anyPpollReventsWritable s.mem ufds nfds then
                 finishTsp tvSec tvNsec isZero s.mem EFAULT_RET
               else s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
             else if isZero then
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds s.mem revs ∧
                 s' = applySyscallResult s (SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                   (BitVec.ofNat 64 (revs.countP (· != 0#16))))
             else if tsp == 0#64 then
               s' = applySyscallResult s (SyscallResult.retVal (writePollRevents s.mem ufds (List.replicate nfds 0#16)) s.os (-EINTR)) ∨
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds s.mem revs ∧
                 revs.countP (· != 0#16) > 0 ∧
                 s' = applySyscallResult s (SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                   (BitVec.ofNat 64 (revs.countP (· != 0#16))))
             else
               finishTsp tvSec tvNsec false (writePollRevents s.mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds s.mem revs ∧
                 finishTsp tvSec tvNsec false (writePollRevents s.mem ufds revs)
                   (BitVec.ofNat 64 (revs.countP (· != 0#16)))
           else if tsp == 0#64 then
             s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
           else if !isZero then
             s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll (non-zero timeout)")
           else s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll")
         if isZero then
           match evalPpollEntries s.os.fs s.mem ufds nfds 0 0 with
           | some (m', count) =>
             if !allPpollReventsWritable s.mem ufds nfds then
               if !anyPpollReventsWritable s.mem ufds nfds then
                 s' = applySyscallResult s (SyscallResult.retVal s.mem s.os EFAULT_RET)
               else s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
             else s' = applySyscallResult s (SyscallResult.retVal m' s.os (BitVec.ofNat 64 count))
           | none => runRel
         else runRel) →
      InWriteFootprint (linuxSvcEffects s s') a := by
    intro tvSec tvNsec isZero htspOk hp
    rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩; · exact hnoop rfl hp
    rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨hsig', hp⟩
    · rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;> exact hnoop rfl hp
    have hsig0 : s.readReg64 .r10 = 0#64 := by
      have hf : (s.readReg64 .r10 != 0#64) = false := Bool.eq_false_iff.mpr hsig'
      simpa [bne_eq_false_iff_eq] using hf
    have hftHandle : ∀ (iz : Bool) (m1 : X86.Memory) (ret : BitVec 64),
        (iz = false → isZero = false) →
        (∀ mFinal, s' = applySyscallResult s (SyscallResult.retVal mFinal s.os ret) →
          m1.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a) →
        finishTsp tvSec tvNsec iz m1 ret →
        InWriteFootprint (linuxSvcEffects s s') a := by
      intro iz m1 ret hiz hm1 hft
      dsimp only [finishTsp] at hft
      rcases ite_prop_cases hft with ⟨_, hft⟩ | ⟨hnz_ft, hft⟩
      · have hdiff1 : m1.cells a ≠ s.mem.cells a := by rw [hft, applySyscallResult_mem] at hdiff; exact hdiff
        exact hm1 m1 hft hdiff1
      · have hft_false : ((x86Args s).a2 == 0#64 || iz) = false := Bool.eq_false_iff.mpr hnz_ft
        simp only [Bool.or_eq_false_iff] at hft_false
        have hiz0 : isZero = false := hiz hft_false.2
        have htsp0 : ((x86Args s).a2 == 0#64 || isZero) = false := by simp [hft_false.1, hiz0]
        rcases htspOk htsp0 with ⟨hne, htmoNw, htmoCr, hsec, hnsec, hposTmo, hsecGe, hnsecGe, hnsecLt⟩
        rcases ite_prop_cases hft with ⟨_, hft⟩ | ⟨hcw', hft⟩
        · rcases ite_prop_cases hft with ⟨_, hft⟩ | ⟨_, hft⟩
          · have hdiff1 : m1.cells a ≠ s.mem.cells a := by rw [hft, applySyscallResult_mem] at hdiff; exact hdiff
            exact hm1 m1 hft hdiff1
          · exact hnoop rfl hft
        · have hcw : s.mem.canWrite (s.readReg64 .rdx) 16 = true := by
            have hf := Bool.eq_false_iff.mpr hcw'
            simp only [x86Args, Bool.not_eq_false'] at hf; exact hf
          rcases hft with ⟨remSec, remNsec, _, _, _, _, hs'⟩
          by_cases hwb : (m1.writeBytes (x86Args s).a2 (leBytes64 remSec ++ leBytes64 remNsec)).cells a = m1.cells a
          · have hdiff1 : m1.cells a ≠ s.mem.cells a := by
              rw [hs', applySyscallResult_mem] at hdiff
              exact fun h => hdiff (hwb.trans h)
            exact hm1 _ hs' hdiff1
          · have hsp : InSpan (s.readReg64 .rdx) 16 a := by
              have h := writeBytes_cells_diff_inSpan hwb
              simpa [x86Args, List.length_append, leBytes64_length] using h
            exact hfinishTspWrite _ ret hs' hne htmoNw htmoCr
              (by simpa [hsec, hnsec] using hposTmo)
              (by simpa [hsec] using hsecGe)
              (by simpa [hnsec] using hnsecGe)
              (by simpa [hnsec] using hnsecLt)
              hsig0 hcw hsp
    have hftNoop : ∀ (iz : Bool) (ret : BitVec 64),
        (iz = false → isZero = false) →
        finishTsp tvSec tvNsec iz s.mem ret →
        InWriteFootprint (linuxSvcEffects s s') a := fun iz ret hiz hft =>
      hftHandle iz s.mem ret hiz (fun _ _ h => absurd rfl h) hft
    rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨hle', hp⟩; · exact hftNoop isZero (-EINVAL) id hp
    rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨hnz', hp⟩
    · rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩; · exact hftNoop isZero EFAULT_RET id hp
      rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨hiz', hp⟩; · exact hnoop rfl hp
      rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩; · exact hnoop rfl hp
      have hiz0 : isZero = false := Bool.eq_false_iff.mpr hiz'
      rcases hp with h | h <;> exact hftNoop false _ (fun _ => hiz0) h
    rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨hnw', hp⟩; · exact hftNoop isZero EFAULT_RET id hp
    rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨hcr', hp⟩; · exact hnoop rfl hp
    have hpos : (s.readReg32 .rsi).toNat > 0 := by
      have hne0 : ((s.readReg64 .rsi).truncate 32).toNat ≠ 0 := fun hz => hnz' (by simp [x86Args, hz])
      simpa [CpuState.readReg32, CpuState.readReg64] using Nat.pos_of_ne_zero hne0
    have hle : (s.readReg32 .rsi).toNat ≤ 1024 := by
      simpa [x86Args, CpuState.readReg32, CpuState.readReg64, FsState.maxOpenFds] using (Nat.not_lt.mp hle')
    have hnw : (s.readReg64 .rdi).toNat + (s.readReg32 .rsi).toNat * 8 ≤ 2 ^ 64 := by
      have hf := Bool.eq_false_iff.mpr hnw'
      simp only [x86Args, Bool.or_eq_false_iff, Bool.not_eq_false'] at hf
      exact of_decide_eq_true hf.1
    have hcr : s.mem.canRead (s.readReg64 .rdi) ((s.readReg32 .rsi).toNat * 8) = true := by
      have hf := Bool.eq_false_iff.mpr hcr'
      simp only [x86Args, Bool.not_eq_false'] at hf; exact hf
    have hrunRel : (
        let ufds := (x86Args s).a0
        let nfds := ((x86Args s).a1.truncate 32).toNat
        let tsp := (x86Args s).a2
        let allRelOk := (List.range nfds).all fun i =>
          let entry := ufds + BitVec.ofNat 64 (i * 8)
          let fd := s.mem.read32 entry
          let events := s.mem.read16 (entry + 4#64)
          if fd.slt 0#32 then true
          else match s.os.fs.fds (fd.zeroExtend 64) with
            | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
            | some desc => match desc.kind with
              | .oPath => true
              | .socket sock => sock.isPollable &&
                  (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
              | _ => false
        let hasPollableSock := (List.range nfds).any fun i =>
          let fd := s.mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
          if fd.slt 0#32 then false
          else match s.os.fs.fds (fd.zeroExtend 64) with
            | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
            | none => false
        if allRelOk && hasPollableSock then
          if !allPpollReventsWritable s.mem ufds nfds then
            if !anyPpollReventsWritable s.mem ufds nfds then
              finishTsp tvSec tvNsec isZero s.mem EFAULT_RET
            else s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
          else if isZero then
            ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds s.mem revs ∧
              s' = applySyscallResult s (SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else if tsp == 0#64 then
            s' = applySyscallResult s (SyscallResult.retVal (writePollRevents s.mem ufds (List.replicate nfds 0#16)) s.os (-EINTR)) ∨
            ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds s.mem revs ∧
              revs.countP (· != 0#16) > 0 ∧
              s' = applySyscallResult s (SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else
            finishTsp tvSec tvNsec false (writePollRevents s.mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
            ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds s.mem revs ∧
              finishTsp tvSec tvNsec false (writePollRevents s.mem ufds revs)
                (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else if tsp == 0#64 then
          s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
        else if !isZero then
          s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll (non-zero timeout)")
        else s' = applySyscallResult s (SyscallResult.trap s.mem s.os "unmodeled ppoll")) →
        InWriteFootprint (linuxSvcEffects s s') a := by
      intro hrr
      dsimp only at hrr
      rcases ite_prop_cases hrr with ⟨_, hrr⟩ | ⟨_, hrr⟩
      · rcases ite_prop_cases hrr with ⟨_, hrr⟩ | ⟨hrev', hrr⟩
        · rcases ite_prop_cases hrr with ⟨_, hrr⟩ | ⟨_, hrr⟩
          · exact hftNoop isZero EFAULT_RET id hrr
          · exact hnoop rfl hrr
        · have hrev : allPpollReventsWritable s.mem (s.readReg64 .rdi) (s.readReg32 .rsi).toNat = true := by
            have hf := Bool.eq_false_iff.mpr hrev'
            simp only [x86Args, Bool.not_eq_false'] at hf; exact hf
          have hrevsCase : ∀ (revs : List (BitVec 16)) (mFinal : X86.Memory),
              revs.length = (s.readReg32 .rsi).toNat →
              s' = applySyscallResult s (SyscallResult.retVal mFinal s.os
                (BitVec.ofNat 64 (revs.countP (· != 0#16)))) →
              (writePollRevents s.mem (s.readReg64 .rdi) revs).cells a ≠ s.mem.cells a →
              InWriteFootprint (linuxSvcEffects s s') a := by
            intro revs mFinal hrlen hs' hdiff'
            have hcnt_le : revs.countP (· != 0#16) ≤ revs.length := List.countP_le_length
            have hslt : (BitVec.ofNat 64 (revs.countP (· != 0#16))).slt 0#64 = false :=
              slt_ofNat_false_of_lt (by omega)
            rcases writePollRevents_cells_diff s.mem (s.readReg64 .rdi) revs a hdiff' with ⟨i, hi, hsp⟩
            exact hfinish mFinal _ hs' (by simp [hslt]) hpos hle hnw hcr hrev ⟨i, by omega, hsp⟩
          have heintrCase : ∀ (mFinal : X86.Memory),
              s' = applySyscallResult s (SyscallResult.retVal mFinal s.os (-EINTR)) →
              (writePollRevents s.mem (s.readReg64 .rdi) (List.replicate (s.readReg32 .rsi).toNat 0#16)).cells a ≠ s.mem.cells a →
              InWriteFootprint (linuxSvcEffects s s') a := by
            intro mFinal hs' hdiff'
            rcases writePollRevents_cells_diff s.mem (s.readReg64 .rdi) _ a hdiff' with ⟨i, hi, hsp⟩
            simp only [List.length_replicate] at hi
            exact hfinish mFinal _ hs' (by simp) hpos hle hnw hcr hrev ⟨i, hi, hsp⟩
          rcases ite_prop_cases hrr with ⟨_, hrr⟩ | ⟨hiz', hrr⟩
          · rcases hrr with ⟨revs, hrlen, _, hs'⟩
            exact hrevsCase revs _ hrlen hs' (by rw [hs', applySyscallResult_mem] at hdiff; exact hdiff)
          · rcases ite_prop_cases hrr with ⟨_, hrr⟩ | ⟨_, hrr⟩
            · rcases hrr with he | ⟨revs, hrlen, _, _, hs'⟩
              · exact heintrCase _ he (by rw [he, applySyscallResult_mem] at hdiff; exact hdiff)
              · exact hrevsCase revs _ hrlen hs' (by rw [hs', applySyscallResult_mem] at hdiff; exact hdiff)
            · have hiz0 : isZero = false := Bool.eq_false_iff.mpr hiz'
              rcases hrr with he | ⟨revs, hrlen, _, hft⟩
              · exact hftHandle false _ (-EINTR) (fun _ => hiz0) heintrCase he
              · exact hftHandle false _ _ (fun _ => hiz0) (fun mFinal hs' hd => hrevsCase revs mFinal hrlen hs' hd) hft
      · rcases ite_prop_cases hrr with ⟨_, hrr⟩ | ⟨_, hrr⟩; · exact hnoop rfl hrr
        rcases ite_prop_cases hrr with ⟨_, hrr⟩ | ⟨_, hrr⟩ <;> exact hnoop rfl hrr
    rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
    · cases hev : evalPpollEntries s.os.fs s.mem (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat 0 0 with
      | none => rw [hev] at hp; exact hrunRel hp
      | some p =>
        rcases p with ⟨m', count⟩
        rw [hev] at hp; dsimp only at hp
        rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨hrev', hp⟩
        · rcases ite_prop_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;> exact hnoop rfl hp
        · have hrev : allPpollReventsWritable s.mem (s.readReg64 .rdi) (s.readReg32 .rsi).toNat = true := by
            have hf := Bool.eq_false_iff.mpr hrev'
            simp only [x86Args, Bool.not_eq_false'] at hf; exact hf
          have hdiff' : m'.cells a ≠ s.mem.cells a := by rw [hp, applySyscallResult_mem] at hdiff; exact hdiff
          rcases evalPpollEntries_props s.os.fs s.mem (s.readReg64 .rdi) _ 0 0 m' count hev with ⟨hcnt, hcells⟩
          rcases hcells a hdiff' with ⟨i, _, hi, hsp⟩
          have hslt : (BitVec.ofNat 64 count).slt 0#64 = false := slt_ofNat_false_of_lt (by omega)
          have h32 : ((x86Args s).a1.truncate 32).toNat = (s.readReg32 .rsi).toNat := rfl
          exact hfinish m' (BitVec.ofNat 64 count) hp (by simp [hslt]) hpos hle hnw hcr hrev ⟨i, by omega, hsp⟩
    · exact hrunRel hp
  unfold liftRel AsmCore.execPpollRel at hrel
  dsimp only at hrel
  rcases ite_prop_cases hrel with ⟨htsp0, hrel⟩ | ⟨htspNe, hrel⟩
  · exact hpost 0#64 0#64 false (fun h => by simp [htsp0] at h) hrel
  · cases hts : readTimespec s.mem (x86Args s).a2 with
    | errno _ => rw [hts] at hrel; exact hnoop rfl hrel
    | trap _ => rw [hts] at hrel; exact hnoop rfl hrel
    | ok tv =>
      rcases tv with ⟨tvSec, tvNsec⟩
      rw [hts] at hrel; dsimp only at hrel
      rcases ite_prop_cases hrel with ⟨_, hrel⟩ | ⟨hvalid, hrel⟩
      · exact hnoop rfl hrel
      · exact hpost tvSec tvNsec (tvSec == 0#64 && tvNsec == 0#64) (fun hnz => by
          rcases readTimespec_ok_props hts with ⟨htmoNw, htmoCr, hsec, hnsec⟩
          have hne : (s.readReg64 .rdx != 0#64) = true := by
            have hf : (s.readReg64 .rdx == 0#64) = false := Bool.eq_false_iff.mpr htspNe
            simpa [bne_iff_ne] using hf
          have hv := Bool.eq_false_iff.mpr hvalid
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false', NSEC_PER_SEC] at hv
          simp only [Bool.or_eq_false_iff] at hnz
          have hposTmo : tvSec ≠ 0#64 ∨ tvNsec ≠ 0#64 := by
            by_cases h1 : tvSec = 0#64
            · right; intro h2; rw [h1, h2] at hnz; simp at hnz
            · exact Or.inl h1
          exact ⟨hne, htmoNw, htmoCr, hsec, hnsec, hposTmo, hv.1.1, hv.1.2, of_decide_eq_true hv.2⟩) hrel

/-- **Unconditional `ppoll` (`271`) read-footprint completeness (normal `.Running` return):**
    whenever `liftRel AsmCore.execPpollRel s s'` yields `s'.status = .Running`, memories sharing
    `SameMemPerms` and agreeing on `InReadFootprint (linuxSvcEffects s s')` (covering both the
    16-byte `tmo_p` struct and the `nfds * 8`-byte `ufds` array) admit a post-state `s₂'` from
    `s.setMem m₂` with identical non-memory state (`SameNonMem s' s₂'`). -/
theorem execPpollRel_running_read_footprint {s s' : X86.State} {m₂ : X86.Memory}
    (hnr : s.readReg64 .rax = __NR_ppoll)
    (hrel : liftRel AsmCore.execPpollRel s s')
    (hrun' : s'.status = .Running)
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s s') a → s.mem.read8 a = m₂.read8 a) :
    ∃ s₂', liftRel AsmCore.execPpollRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
  have hmem2 : (s.setMem m₂).mem = m₂ := rfl
  have hos2 : (s.setMem m₂).os = s.os := rfl
  have hsame : ∀ (r₁ r₂ : SyscallResult), SameResultNonMem r₁ r₂ → s' = applySyscallResult s r₁ →
      ∃ s₂', s₂' = applySyscallResult (s.setMem m₂) r₂ ∧ SameNonMem s' s₂' := fun r₁ r₂ hsr hs' =>
    ⟨applySyscallResult (s.setMem m₂) r₂, rfl, hs' ▸ applySyscallResult_sameNonMem hsr⟩
  let mkFinishTsp (m : X86.Memory) (st st' : X86.State) (tvSec tvNsec : BitVec 64)
      (iz : Bool) (m1 : X86.Memory) (ret : BitVec 64) : Prop :=
    let tsp := (x86Args s).a2
    if tsp == 0#64 || iz then
      st' = applySyscallResult st (SyscallResult.retVal m1 s.os ret)
    else if !m.canWrite tsp 16 then
      if !m.canWrite tsp 1 then
        st' = applySyscallResult st (SyscallResult.retVal m1 s.os ret)
      else
        st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll partial tsp writeback fault")
    else
      ∃ remSec remNsec : BitVec 64,
        !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
        st' = applySyscallResult st (SyscallResult.retVal
          (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret)
  have hfinishTspRead : ∀ (tvSec tvNsec : BitVec 64) (iz : Bool)
      (m1 m1' : X86.Memory) (ret : BitVec 64),
      mkFinishTsp s.mem s s' tvSec tvNsec iz m1 ret →
      ∃ s₂', mkFinishTsp m₂ (s.setMem m₂) s₂' tvSec tvNsec iz m1' ret ∧ SameNonMem s' s₂' := by
    intro tvSec tvNsec iz m1 m1' ret hft
    dsimp only [mkFinishTsp] at hft ⊢
    simp only [canWrite_eq_of_samePerms hp] at hft
    rcases ite_prop_cases hft with ⟨c, hft⟩ | ⟨c, hft⟩
    · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) hft)
    · apply exists_and_ite_neg c
      rcases ite_prop_cases hft with ⟨c', hft⟩ | ⟨c', hft⟩
      · apply exists_and_ite_pos c'
        rcases ite_prop_cases hft with ⟨c'', hft⟩ | ⟨c'', hft⟩
        · exact exists_and_ite_pos c'' (hsame _ _ (sameResultNonMem_retVal rfl rfl) hft)
        · exact exists_and_ite_neg c'' (hsame _ _ (sameResultNonMem_trap rfl) hft)
      · apply exists_and_ite_neg c'
        rcases hft with ⟨remSec, remNsec, h1, h2, h3, h4, hs'⟩
        exact exists_and_exists remSec (exists_and_exists remNsec
          (exists_and_and_right h1 (exists_and_and_right h2 (exists_and_and_right h3
            (exists_and_and_right h4 (hsame _ _ (sameResultNonMem_retVal rfl rfl) hs'))))))
  have hpost : ∀ (tvSec tvNsec : BitVec 64) (isZero : Bool),
      (let ufds := (x86Args s).a0
       let nfds := ((x86Args s).a1.truncate 32).toNat
       let tsp := (x86Args s).a2
       let sigmask := (x86Args s).a3
       let sigsetsize := (x86Args s).a4
       let vaLim := x86Abi.userVaLimit.toNat
       let mkBody (m : X86.Memory) (st : X86.State) (st' : X86.State) : Prop :=
         if sigmask != 0#64 && sigsetsize != 8#64 then
           st' = applySyscallResult st (SyscallResult.retVal m s.os (-EINVAL))
         else if sigmask != 0#64 then
           if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !m.allPerm (·.r) sigmask 8 then
             st' = applySyscallResult st (SyscallResult.retVal m s.os EFAULT_RET)
           else st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll (non-null sigmask)")
         else if nfds > FsState.maxOpenFds then
           mkFinishTsp m st st' tvSec tvNsec isZero m (-EINVAL)
         else if nfds == 0 then
           if !decide (ufds.toNat ≤ vaLim) then
             mkFinishTsp m st st' tvSec tvNsec isZero m EFAULT_RET
           else if isZero then st' = applySyscallResult st (SyscallResult.retVal m s.os 0#64)
           else if tsp == 0#64 then
             st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll (null timeout)")
           else mkFinishTsp m st st' tvSec tvNsec false m 0#64 ∨
                mkFinishTsp m st st' tvSec tvNsec false m (-EINTR)
         else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !m.allPerm (·.r) ufds (nfds * 8) then
           mkFinishTsp m st st' tvSec tvNsec isZero m EFAULT_RET
         else if !m.canRead ufds (nfds * 8) then
           st' = applySyscallResult st (SyscallResult.trap m s.os "ppoll ufds in lazy-free memory")
         else
           let runRel : Prop :=
             let allRelOk := (List.range nfds).all fun i =>
               let entry := ufds + BitVec.ofNat 64 (i * 8)
               let fd := m.read32 entry
               let events := m.read16 (entry + 4#64)
               if fd.slt 0#32 then true
               else match s.os.fs.fds (fd.zeroExtend 64) with
                 | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
                 | some desc => match desc.kind with
                   | .oPath => true
                   | .socket sock => sock.isPollable &&
                       (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                   | _ => false
             let hasPollableSock := (List.range nfds).any fun i =>
               let fd := m.read32 (ufds + BitVec.ofNat 64 (i * 8))
               if fd.slt 0#32 then false
               else match s.os.fs.fds (fd.zeroExtend 64) with
                 | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
                 | none => false
             if allRelOk && hasPollableSock then
               if !allPpollReventsWritable m ufds nfds then
                 if !anyPpollReventsWritable m ufds nfds then
                   mkFinishTsp m st st' tvSec tvNsec isZero m EFAULT_RET
                 else st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll partial revents fault")
               else if isZero then
                 ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds m revs ∧
                   st' = applySyscallResult st (SyscallResult.retVal (writePollRevents m ufds revs) s.os
                     (BitVec.ofNat 64 (revs.countP (· != 0#16))))
               else if tsp == 0#64 then
                 st' = applySyscallResult st (SyscallResult.retVal (writePollRevents m ufds (List.replicate nfds 0#16)) s.os (-EINTR)) ∨
                 ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds m revs ∧
                   revs.countP (· != 0#16) > 0 ∧
                   st' = applySyscallResult st (SyscallResult.retVal (writePollRevents m ufds revs) s.os
                     (BitVec.ofNat 64 (revs.countP (· != 0#16))))
               else
                 mkFinishTsp m st st' tvSec tvNsec false (writePollRevents m ufds (List.replicate nfds 0#16)) (-EINTR) ∨
                 ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds m revs ∧
                   mkFinishTsp m st st' tvSec tvNsec false (writePollRevents m ufds revs)
                     (BitVec.ofNat 64 (revs.countP (· != 0#16)))
             else if tsp == 0#64 then
               st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll (null timeout)")
             else if !isZero then
               st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll (non-zero timeout)")
             else st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll")
           if isZero then
             match evalPpollEntries s.os.fs m ufds nfds 0 0 with
             | some (m', count) =>
               if !allPpollReventsWritable m ufds nfds then
                 if !anyPpollReventsWritable m ufds nfds then
                   st' = applySyscallResult st (SyscallResult.retVal m s.os EFAULT_RET)
                 else st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll partial revents fault")
               else st' = applySyscallResult st (SyscallResult.retVal m' s.os (BitVec.ofNat 64 count))
             | none => runRel
           else runRel
       mkBody s.mem s s' → ∃ s₂', mkBody m₂ (s.setMem m₂) s₂' ∧ SameNonMem s' s₂') := by
    intro tvSec tvNsec isZero
    dsimp only
    intro h
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
    apply exists_and_ite_neg c
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
    · apply exists_and_ite_pos c
      rw [allPerm_eq_of_samePerms hp] at h
      rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
      · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
      · exact exists_and_ite_neg c' (hsame _ _ (sameResultNonMem_trap rfl) h)
    apply exists_and_ite_neg c
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨hle', h⟩; · exact exists_and_ite_pos c (hfinishTspRead tvSec tvNsec isZero s.mem m₂ (-EINVAL) h)
    apply exists_and_ite_neg hle'
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨hnz', h⟩
    · apply exists_and_ite_pos c
      rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩; · exact exists_and_ite_pos c' (hfinishTspRead tvSec tvNsec isZero s.mem m₂ EFAULT_RET h)
      apply exists_and_ite_neg c'
      rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩; · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
      apply exists_and_ite_neg c'
      rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩; · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_trap rfl) h)
      apply exists_and_ite_neg c'
      rcases h with h | h
      · exact exists_and_or_inl (hfinishTspRead tvSec tvNsec false s.mem m₂ 0#64 h)
      · exact exists_and_or_inr (hfinishTspRead tvSec tvNsec false s.mem m₂ (-EINTR) h)
    apply exists_and_ite_neg hnz'
    rw [allPerm_eq_of_samePerms hp, canRead_eq_of_samePerms hp] at h
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨hnw', h⟩; · exact exists_and_ite_pos c (hfinishTspRead tvSec tvNsec isZero s.mem m₂ EFAULT_RET h)
    apply exists_and_ite_neg hnw'
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨hcr', h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_trap rfl) h)
    apply exists_and_ite_neg hcr'
    have hpos : (s.readReg32 .rsi).toNat > 0 := by
      have hne0 : ((x86Args s).a1.truncate 32).toNat ≠ 0 := fun hz => hnz' (by simp [hz])
      simpa [x86Args, CpuState.readReg32, CpuState.readReg64] using Nat.pos_of_ne_zero hne0
    have hle : (s.readReg32 .rsi).toNat ≤ 1024 := by
      simpa [x86Args, CpuState.readReg32, CpuState.readReg64, FsState.maxOpenFds] using (Nat.not_lt.mp hle')
    have hnw : (s.readReg64 .rdi).toNat + (s.readReg32 .rsi).toNat * 8 ≤ 2 ^ 64 := by
      have hf := Bool.eq_false_iff.mpr hnw'
      simp only [x86Args, Bool.or_eq_false_iff, Bool.not_eq_false'] at hf
      exact of_decide_eq_true hf.1
    have hcr1 : s.mem.canRead (s.readReg64 .rdi) ((s.readReg32 .rsi).toNat * 8) = true := by
      rw [canRead_eq_of_samePerms hp]
      have hf := Bool.eq_false_iff.mpr hcr'
      simp only [x86Args, Bool.not_eq_false'] at hf; exact hf
    have hbytes : ∀ a, InSpan (s.readReg64 .rdi) ((s.readReg32 .rsi).toNat * 8) a →
        s.mem.read8 a = m₂.read8 a := by
      intro a hsp; apply hag a
      refine ⟨s.readReg64 .rdi, (s.readReg32 .rsi).toNat * 8, ?_, hsp⟩
      unfold linuxSvcEffects; rw [hrun', hnr]
      simp [__NR_ppoll, hpos, hle, hnw, hcr1]
    have hallRelEq :
        ((List.range ((x86Args s).a1.truncate 32).toNat).all fun i =>
          let entry := (x86Args s).a0 + BitVec.ofNat 64 (i * 8)
          let fd := s.mem.read32 entry
          let events := s.mem.read16 (entry + 4#64)
          if fd.slt 0#32 then true
          else match s.os.fs.fds (fd.zeroExtend 64) with
            | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
            | some desc => match desc.kind with
              | .oPath => true
              | .socket sock => sock.isPollable &&
                  (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
              | _ => false) =
        ((List.range ((x86Args s).a1.truncate 32).toNat).all fun i =>
          let entry := (x86Args s).a0 + BitVec.ofNat 64 (i * 8)
          let fd := m₂.read32 entry
          let events := m₂.read16 (entry + 4#64)
          if fd.slt 0#32 then true
          else match s.os.fs.fds (fd.zeroExtend 64) with
            | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
            | some desc => match desc.kind with
              | .oPath => true
              | .socket sock => sock.isPollable &&
                  (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
              | _ => false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      constructor <;> intro hall i hi <;> have h32 : ((x86Args s).a1.truncate 32).toNat = (s.readReg32 .rsi).toNat := rfl
      · have hfd : s.mem.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8)) =
            m₂.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8)) :=
          read32_eq_of_agree (fun a ha => hbytes a (inSpan_shift (off := i * 8) (by omega) ha))
        have hev : s.mem.read16 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8) + 4#64) =
            m₂.read16 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8) + 4#64) :=
          read16_eq_of_agree (fun a ha => hbytes a (by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add] at ha
            exact inSpan_shift (off := i * 8 + 4) (by omega) ha))
        have := hall i hi; simpa only [hfd, hev] using this
      · have hfd : s.mem.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8)) =
            m₂.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8)) :=
          read32_eq_of_agree (fun a ha => hbytes a (inSpan_shift (off := i * 8) (by omega) ha))
        have hev : s.mem.read16 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8) + 4#64) =
            m₂.read16 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8) + 4#64) :=
          read16_eq_of_agree (fun a ha => hbytes a (by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add] at ha
            exact inSpan_shift (off := i * 8 + 4) (by omega) ha))
        have := hall i hi; simpa only [hfd, hev] using this
    have hhasSockEq :
        ((List.range ((x86Args s).a1.truncate 32).toNat).any fun i =>
          let fd := s.mem.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8))
          if fd.slt 0#32 then false
          else match s.os.fs.fds (fd.zeroExtend 64) with
            | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
            | none => false) =
        ((List.range ((x86Args s).a1.truncate 32).toNat).any fun i =>
          let fd := m₂.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8))
          if fd.slt 0#32 then false
          else match s.os.fs.fds (fd.zeroExtend 64) with
            | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
            | none => false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      have h32 : ((x86Args s).a1.truncate 32).toNat = (s.readReg32 .rsi).toNat := rfl
      constructor <;> rintro ⟨i, hi, hmatch⟩
      · have hfd : s.mem.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8)) =
            m₂.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8)) :=
          read32_eq_of_agree (fun a ha => hbytes a (inSpan_shift (off := i * 8) (by omega) ha))
        exact ⟨i, hi, by simpa only [hfd] using hmatch⟩
      · have hfd : s.mem.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8)) =
            m₂.read32 ((x86Args s).a0 + BitVec.ofNat 64 (i * 8)) :=
          read32_eq_of_agree (fun a ha => hbytes a (inSpan_shift (off := i * 8) (by omega) ha))
        exact ⟨i, hi, by simpa only [hfd] using hmatch⟩
    have hrevEq : allPpollReventsWritable s.mem (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat =
        allPpollReventsWritable m₂ (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat := by
      unfold allPpollReventsWritable
      exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true, canWrite_eq_of_samePerms hp])
    have hanyEq : anyPpollReventsWritable s.mem (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat =
        anyPpollReventsWritable m₂ (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat := by
      unfold anyPpollReventsWritable
      exact Bool.eq_iff_iff.mpr (by simp [List.any_eq_true, canWrite_eq_of_samePerms hp])
    have hrunRel :
        (let ufds := (x86Args s).a0
         let nfds := ((x86Args s).a1.truncate 32).toNat
         let tsp := (x86Args s).a2
         let mkRunRel (m : X86.Memory) (st : X86.State) (st' : X86.State) : Prop :=
           let allRelOk := (List.range nfds).all fun i =>
             let entry := ufds + BitVec.ofNat 64 (i * 8)
             let fd := m.read32 entry
             let events := m.read16 (entry + 4#64)
             if fd.slt 0#32 then true
             else match s.os.fs.fds (fd.zeroExtend 64) with
               | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
               | some desc => match desc.kind with
                 | .oPath => true
                 | .socket sock => sock.isPollable &&
                     (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                 | _ => false
           let hasPollableSock := (List.range nfds).any fun i =>
             let fd := m.read32 (ufds + BitVec.ofNat 64 (i * 8))
             if fd.slt 0#32 then false
             else match s.os.fs.fds (fd.zeroExtend 64) with
               | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
               | none => false
           if allRelOk && hasPollableSock then
             if !allPpollReventsWritable m ufds nfds then
               if !anyPpollReventsWritable m ufds nfds then
                 mkFinishTsp m st st' tvSec tvNsec isZero m EFAULT_RET
               else st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll partial revents fault")
             else if isZero then
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds m revs ∧
                 st' = applySyscallResult st (SyscallResult.retVal (writePollRevents m ufds revs) s.os
                   (BitVec.ofNat 64 (revs.countP (· != 0#16))))
             else if tsp == 0#64 then
               st' = applySyscallResult st (SyscallResult.retVal (writePollRevents m ufds (List.replicate nfds 0#16)) s.os (-EINTR)) ∨
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds m revs ∧
                 revs.countP (· != 0#16) > 0 ∧
                 st' = applySyscallResult st (SyscallResult.retVal (writePollRevents m ufds revs) s.os
                   (BitVec.ofNat 64 (revs.countP (· != 0#16))))
             else
               mkFinishTsp m st st' tvSec tvNsec false (writePollRevents m ufds (List.replicate nfds 0#16)) (-EINTR) ∨
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents s.os.fs ufds m revs ∧
                 mkFinishTsp m st st' tvSec tvNsec false (writePollRevents m ufds revs)
                   (BitVec.ofNat 64 (revs.countP (· != 0#16)))
           else if tsp == 0#64 then
             st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll (null timeout)")
           else if !isZero then
             st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll (non-zero timeout)")
           else st' = applySyscallResult st (SyscallResult.trap m s.os "unmodeled ppoll")
         mkRunRel s.mem s s' → ∃ s₂', mkRunRel m₂ (s.setMem m₂) s₂' ∧ SameNonMem s' s₂') := by
      dsimp only
      intro hrr
      rw [hallRelEq, hhasSockEq, hrevEq, hanyEq] at hrr
      rcases ite_prop_cases hrr with ⟨c, hrr⟩ | ⟨c, hrr⟩
      · apply exists_and_ite_pos c
        rcases ite_prop_cases hrr with ⟨c', hrr⟩ | ⟨c', hrr⟩
        · apply exists_and_ite_pos c'
          rcases ite_prop_cases hrr with ⟨c'', hrr⟩ | ⟨c'', hrr⟩
          · exact exists_and_ite_pos c'' (hfinishTspRead tvSec tvNsec isZero s.mem m₂ EFAULT_RET hrr)
          · exact exists_and_ite_neg c'' (hsame _ _ (sameResultNonMem_trap rfl) hrr)
        · apply exists_and_ite_neg c'
          rcases ite_prop_cases hrr with ⟨c'', hrr⟩ | ⟨c'', hrr⟩
          · apply exists_and_ite_pos c''
            rcases hrr with ⟨revs, hrlen, hval, hs'⟩
            have hval2 : ValidPollRevents s.os.fs (x86Args s).a0 m₂ revs :=
              (validPollRevents_iff_of_agree s.os.fs (x86Args s).a0 revs
                (fun a ha => hbytes a (by rw [hrlen] at ha; exact ha))).mp hval
            exact ⟨applySyscallResult (s.setMem m₂) (SyscallResult.retVal (writePollRevents m₂ (x86Args s).a0 revs) s.os
                (BitVec.ofNat 64 (revs.countP (· != 0#16)))),
              ⟨revs, hrlen, hval2, rfl⟩,
              hs' ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
          · apply exists_and_ite_neg c''
            rcases ite_prop_cases hrr with ⟨c3, hrr⟩ | ⟨c3, hrr⟩
            · apply exists_and_ite_pos c3
              rcases hrr with he | ⟨revs, hrlen, hval, hcntpos, hs'⟩
              · exact exists_and_or_inl (hsame _ _ (sameResultNonMem_retVal rfl rfl) he)
              · apply exists_and_or_inr
                have hval2 : ValidPollRevents s.os.fs (x86Args s).a0 m₂ revs :=
                  (validPollRevents_iff_of_agree s.os.fs (x86Args s).a0 revs
                    (fun a ha => hbytes a (by rw [hrlen] at ha; exact ha))).mp hval
                exact ⟨applySyscallResult (s.setMem m₂) (SyscallResult.retVal (writePollRevents m₂ (x86Args s).a0 revs) s.os
                    (BitVec.ofNat 64 (revs.countP (· != 0#16)))),
                  ⟨revs, hrlen, hval2, hcntpos, rfl⟩,
                  hs' ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
            · apply exists_and_ite_neg c3
              rcases hrr with he | ⟨revs, hrlen, hval, hft⟩
              · exact exists_and_or_inl (hfinishTspRead tvSec tvNsec false _ _ (-EINTR) he)
              · apply exists_and_or_inr
                have hval2 : ValidPollRevents s.os.fs (x86Args s).a0 m₂ revs :=
                  (validPollRevents_iff_of_agree s.os.fs (x86Args s).a0 revs
                    (fun a ha => hbytes a (by rw [hrlen] at ha; exact ha))).mp hval
                exact exists_and_exists revs (exists_and_and_right hrlen (exists_and_and_right hval2
                  (hfinishTspRead tvSec tvNsec false _ _ _ hft)))
      · apply exists_and_ite_neg c
        rcases ite_prop_cases hrr with ⟨c', hrr⟩ | ⟨c', hrr⟩
        · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_trap rfl) hrr)
        · apply exists_and_ite_neg c'
          rcases ite_prop_cases hrr with ⟨c'', hrr⟩ | ⟨c'', hrr⟩
          · exact exists_and_ite_pos c'' (hsame _ _ (sameResultNonMem_trap rfl) hrr)
          · exact exists_and_ite_neg c'' (hsame _ _ (sameResultNonMem_trap rfl) hrr)
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
    · apply exists_and_ite_pos c
      have hcnt := evalPpollEntries_count_eq_of_agree s.os.fs (s.readReg64 .rdi)
        (s.readReg32 .rsi).toNat 0 0 (by simpa using hnw)
        (fun j _ hj k hk => hbytes _ ⟨j * 8 + k, by omega, rfl⟩)
      change Option.map Prod.snd (evalPpollEntries s.os.fs s.mem (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat 0 0) =
        Option.map Prod.snd (evalPpollEntries s.os.fs m₂ (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat 0 0) at hcnt
      cases hev1 : evalPpollEntries s.os.fs s.mem (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat 0 0 with
      | none =>
        rw [hev1] at h hcnt
        cases hev2 : evalPpollEntries s.os.fs m₂ (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat 0 0 with
        | some _ => rw [hev2] at hcnt; cases hcnt
        | none => exact hrunRel h
      | some p1 =>
        rcases p1 with ⟨m1', cnt1⟩
        rw [hev1] at h hcnt; dsimp only at h
        cases hev2 : evalPpollEntries s.os.fs m₂ (x86Args s).a0 ((x86Args s).a1.truncate 32).toNat 0 0 with
        | none => rw [hev2] at hcnt; cases hcnt
        | some p2 =>
          rcases p2 with ⟨m2', cnt2⟩
          rw [hev2] at hcnt; simp only [Option.map_some, Option.some.injEq] at hcnt
          subst hcnt; dsimp only
          rw [hrevEq, hanyEq] at h
          rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
          · apply exists_and_ite_pos c'
            rcases ite_prop_cases h with ⟨c'', h⟩ | ⟨c'', h⟩
            · exact exists_and_ite_pos c'' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
            · exact exists_and_ite_neg c'' (hsame _ _ (sameResultNonMem_trap rfl) h)
          · exact exists_and_ite_neg c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
    · apply exists_and_ite_neg c
      exact hrunRel h
  unfold liftRel at hrel ⊢; rw [hargs, hmem2, hos2]
  unfold AsmCore.execPpollRel at hrel ⊢; dsimp only at hrel ⊢
  rcases ite_prop_cases hrel with ⟨c, hrel⟩ | ⟨c, hrel⟩
  · exact exists_and_ite_pos c (hpost 0#64 0#64 false hrel)
  · apply exists_and_ite_neg c
    have htsp : readTimespec s.mem (x86Args s).a2 = readTimespec m₂ (x86Args s).a2 := by
      apply readTimespec_eq_of_agree hp
      intro hnw hcr a hsp; apply hag a
      refine ⟨(x86Args s).a2, 16, ?_, hsp⟩
      unfold linuxSvcEffects; rw [hrun', hnr]
      have hne : (s.readReg64 .rdx != 0#64) = true := by
        have hf : (s.readReg64 .rdx == 0#64) = false := Bool.eq_false_iff.mpr c
        simpa [bne_iff_ne] using hf
      have hnw' : (s.readReg64 .rdx).toNat + 16 ≤ 2 ^ 64 := of_decide_eq_true hnw
      simp [__NR_ppoll, hne, hnw', show s.mem.canRead (s.readReg64 .rdx) 16 = true from hcr]
      exact Or.inl rfl
    rw [htsp] at hrel
    cases hts : readTimespec m₂ (x86Args s).a2 with
    | errno _ => rw [hts] at hrel; exact hsame _ _ (sameResultNonMem_retVal rfl rfl) hrel
    | trap _ => rw [hts] at hrel; exact hsame _ _ (sameResultNonMem_trap rfl) hrel
    | ok tv =>
      rw [hts] at hrel; rcases tv with ⟨tvSec, tvNsec⟩; dsimp only at hrel ⊢
      rcases ite_prop_cases hrel with ⟨c', hrel⟩ | ⟨c', hrel⟩
      · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) hrel)
      · exact exists_and_ite_neg c' (hpost tvSec tvNsec (tvSec == 0#64 && tvNsec == 0#64) hrel)

/-! ## 5. Per-Syscall Non-VM Write-Footprint & Memory-Preservation Lemmas -/

private theorem lookupFdSlot_errno_eq {fs : FsState} {rawFd : BitVec 32} {err : BitVec 64}
    (h : fs.lookupFdSlot rawFd = .errno err) : err = 9#64 := by
  unfold AsmCore.FsState.lookupFdSlot at h
  split at h
  · injection h with herr; exact herr.symm
  · dsimp only at h
    cases hfd : fs.proc.fds (rawFd.zeroExtend 64) with
    | none =>
      rw [hfd] at h; dsimp only at h; split at h
      · cases h
      · injection h with herr; exact herr.symm
    | some slot =>
      rw [hfd] at h; dsimp only at h
      cases hofd : fs.kernel.ofds slot.ofd with
      | none => rw [hofd] at h; cases h
      | some _ => rw [hofd] at h; cases h

private theorem lookupFd_errno_eq {fs : FsState} {rawFd : BitVec 32} {err : BitVec 64}
    (h : fs.lookupFd rawFd = .errno err) : err = 9#64 := by
  unfold AsmCore.FsState.lookupFd at h
  cases hsl : fs.lookupFdSlot rawFd with
  | errno e => rw [hsl] at h; injection h with he; subst he; exact lookupFdSlot_errno_eq hsl
  | trap _ => rw [hsl] at h; cases h
  | ok _ => rw [hsl] at h; cases h

private theorem execRead_props_aux (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState)
    (r : SyscallResult) (hr : r = AsmCore.execRead x86Abi args mem os) (hrun : r.status = .Running) :
    (r.ret.slt 0#64 = true → r.mem = mem) ∧
    (r.ret.slt 0#64 = false →
      r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
      ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) := by
  have hneg_branch : ∀ err : BitVec 64, err.slt 0#64 = true →
      r = SyscallResult.retVal mem os err →
      (r.ret.slt 0#64 = true → r.mem = mem) ∧
      (r.ret.slt 0#64 = false →
        r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
        ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) := by
    intro err herr hreq; subst hreq
    exact ⟨fun _ => rfl, fun hf => by simp [SyscallResult.retVal, herr] at hf⟩
  have htrap_branch : ∀ msg : String, r = SyscallResult.trap mem os msg →
      (r.ret.slt 0#64 = true → r.mem = mem) ∧
      (r.ret.slt 0#64 = false →
        r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
        ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) := by
    intro msg hreq; subst hreq; simp [SyscallResult.trap] at hrun
  unfold AsmCore.execRead at hr; dsimp only at hr
  cases hlk : os.fs.lookupFd (args.a0.truncate 32) with
  | errno err =>
    rw [hlk] at hr; dsimp only at hr
    have herr := lookupFd_errno_eq hlk; subst herr; exact hneg_branch _ (by decide) hr
  | trap msg => rw [hlk] at hr; exact htrap_branch _ hr
  | ok p =>
    rcases p with ⟨fd, desc⟩
    rw [hlk] at hr; dsimp only at hr
    by_cases hopath : (desc.kind == .oPath) = true
    · rw [ite_of_pos hopath] at hr; exact hneg_branch _ (by decide) hr
    · rw [ite_of_neg hopath] at hr
      by_cases hdir : (desc.kind == .localDir) = true
      · rw [ite_of_pos hdir] at hr
        by_cases hcr : (!desc.accMode.canRead) = true
        · rw [ite_of_pos hcr] at hr; exact hneg_branch _ (by decide) hr
        · rw [ite_of_neg hcr] at hr
          by_cases hv : decide (args.a1.toNat + args.a2.toNat > x86Abi.userVaLimit.toNat) = true
          · rw [ite_of_pos hv] at hr; exact hneg_branch _ (by decide) hr
          · rw [ite_of_neg hv] at hr
            by_cases hl : decide (desc.offset + args.a2.toNat > MAX_LFS_FILESIZE) = true
            · rw [ite_of_pos hl] at hr; exact hneg_branch _ (by decide) hr
            · rw [ite_of_neg hl] at hr; exact hneg_branch _ (by decide) hr
      · rw [ite_of_neg hdir] at hr
        by_cases hk : (!(desc.kind == .localFile || desc.kind == .memfd || desc.kind == .stdio)) = true
        · rw [ite_of_pos hk] at hr
          cases hdk : desc.kind with
          | eventfd efd =>
            rw [hdk] at hr
            unfold AsmCore.execEventfdRead at hr; dsimp only at hr
            by_cases hcr : (!desc.accMode.canRead) = true
            · rw [ite_of_pos hcr] at hr; exact hneg_branch _ (by decide) hr
            · rw [ite_of_neg hcr] at hr
              by_cases hv : decide (args.a1.toNat + args.a2.toNat > x86Abi.userVaLimit.toNat) = true
              · rw [ite_of_pos hv] at hr; exact hneg_branch _ (by decide) hr
              · rw [ite_of_neg hv] at hr
                by_cases hlt8 : decide (args.a2.toNat < 8) = true
                · rw [ite_of_pos hlt8] at hr; exact hneg_branch _ (by decide) hr
                · rw [ite_of_neg hlt8] at hr
                  by_cases hz : (efd.count == 0#64) = true
                  · rw [ite_of_pos hz] at hr
                    by_cases hnb : desc.nonblock = true
                    · rw [ite_of_pos hnb] at hr; exact hneg_branch _ (by decide) hr
                    · rw [ite_of_neg hnb] at hr; exact htrap_branch _ hr
                  · rw [ite_of_neg hz] at hr
                    by_cases hcw8 : mem.canWrite args.a1 8 = true
                    · rw [ite_of_pos hcw8] at hr; subst hr
                      have hge8 : 8 ≤ args.a2.toNat := by
                        simp only [decide_eq_true_eq, Nat.not_lt] at hlt8; exact hlt8
                      refine ⟨fun h => by simp [SyscallResult.retVal] at h, fun _ => ?_⟩
                      refine ⟨hge8, by simp [SyscallResult.retVal, MAX_RW_COUNT], fun a hdiff => ?_⟩
                      have hsp := writeBytes_cells_diff_inSpan hdiff
                      simp only [SyscallResult.retVal, leBytes64, List.length_cons, List.length_nil] at hsp ⊢
                      exact ⟨by decide, by simpa using hsp⟩
                    · rw [ite_of_neg hcw8] at hr; exact htrap_branch _ hr
          | epoll _ => rw [hdk] at hr; exact hneg_branch _ (by decide) hr
          | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | pipeEnd _ _ | custom _ =>
            rw [hdk] at hr; exact htrap_branch _ hr
        · rw [ite_of_neg hk] at hr
          by_cases hcr : (!desc.accMode.canRead) = true
          · rw [ite_of_pos hcr] at hr; exact hneg_branch _ (by decide) hr
          · rw [ite_of_neg hcr] at hr
            by_cases hv : decide (args.a1.toNat + args.a2.toNat > x86Abi.userVaLimit.toNat) = true
            · rw [ite_of_pos hv] at hr; exact hneg_branch _ (by decide) hr
            · rw [ite_of_neg hv] at hr
              have hcopy_branch : ∀ (chunk : List (BitVec 8)) (os1 : LinuxOsState),
                  chunk.length ≤ min args.a2.toNat MAX_RW_COUNT →
                  r = (if mem.canWrite args.a1 chunk.length = true then
                    SyscallResult.retVal (mem.writeBytes args.a1 chunk) os1 (BitVec.ofNat 64 chunk.length)
                  else if (!mem.canWrite args.a1 1) = true then
                    SyscallResult.retVal mem os EFAULT_RET
                  else SyscallResult.trap mem os "unmodeled partial-fault short read") →
                  (r.ret.slt 0#64 = true → r.mem = mem) ∧
                  (r.ret.slt 0#64 = false →
                    r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
                    ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) := by
                intro chunk os1 hclen hrc
                by_cases hcw1 : mem.canWrite args.a1 chunk.length = true
                · rw [ite_of_pos hcw1] at hrc; subst hrc
                  have hle_a2 : chunk.length ≤ args.a2.toNat := Nat.le_trans hclen (Nat.min_le_left _ _)
                  have hle_max : chunk.length ≤ MAX_RW_COUNT := Nat.le_trans hclen (Nat.min_le_right _ _)
                  have hslt : (BitVec.ofNat 64 chunk.length).slt 0#64 = false :=
                    slt_ofNat_false_of_lt (Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_63)
                  have htn : (BitVec.ofNat 64 chunk.length).toNat = chunk.length :=
                    ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_64)
                  refine ⟨fun h => by simp [SyscallResult.retVal, hslt] at h, fun _ => ?_⟩
                  simp only [SyscallResult.retVal, htn]
                  refine ⟨hle_a2, hle_max, fun a hdiff => ?_⟩
                  have hsp := writeBytes_cells_diff_inSpan hdiff
                  exact ⟨by rcases hsp with ⟨i, hi, _⟩; omega, hsp⟩
                · rw [ite_of_neg hcw1] at hrc
                  by_cases hcw2 : (!mem.canWrite args.a1 1) = true
                  · rw [ite_of_pos hcw2] at hrc; exact hneg_branch _ (by decide) hrc
                  · rw [ite_of_neg hcw2] at hrc; exact htrap_branch _ hrc
              by_cases hstd : (desc.kind == .stdio) = true
              · rw [ite_of_pos hstd] at hr
                by_cases hemp : ((os.fs.stdin.drop os.fs.stdinPos).isEmpty &&
                    decide (min args.a2.toNat MAX_RW_COUNT > 0)) = true
                · rw [ite_of_pos hemp] at hr
                  cases hq : os.fs.stdinQueue with
                  | cons nextChunk rest =>
                    rw [hq] at hr; dsimp only at hr; exact hcopy_branch _ _ (List.length_take_le _ _) hr
                  | nil =>
                    rw [hq] at hr; dsimp only at hr
                    by_cases hcw0 : mem.canWrite args.a1 0 = true
                    · rw [ite_of_pos hcw0] at hr; subst hr
                      exact ⟨fun h => by simp [SyscallResult.retVal] at h,
                        fun _ => ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => absurd rfl h⟩⟩
                    · rw [ite_of_neg hcw0] at hr; exact hneg_branch _ (by decide) hr
                · rw [ite_of_neg hemp] at hr; exact hcopy_branch _ _ (List.length_take_le _ _) hr
              · rw [ite_of_neg hstd] at hr
                by_cases hl : decide (desc.offset + args.a2.toNat > MAX_LFS_FILESIZE) = true
                · rw [ite_of_pos hl] at hr; exact hneg_branch _ (by decide) hr
                · rw [ite_of_neg hl] at hr
                  rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
                  · exact htrap_branch _ hr
                  · exact hcopy_branch _ _ (List.length_take_le _ _) hr

private theorem execRead_writeRet_of_running (args : SyscallArgs) (mem : X86.Memory)
    (os : LinuxOsState) (hrun : (AsmCore.execRead x86Abi args mem os).status = .Running) :
    (AsmCore.execRead x86Abi args mem os).writeRet = true := by
  have hite : ∀ {P : Prop} [Decidable P] {a b : SyscallResult},
      (a.status = .Running → a.writeRet = true) → (b.status = .Running → b.writeRet = true) →
      (if P then a else b).status = .Running → (if P then a else b).writeRet = true := by
    intro P _ a b ha hb; by_cases h : P
    · simp only [h, ↓reduceIte]; exact ha
    · simp only [h, ↓reduceIte]; exact hb
  revert hrun
  unfold AsmCore.execRead; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => intro _; rfl
  | trap _ => intro h; cases h
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    apply hite; · intro _; rfl
    apply hite
    · repeat (first | (intro _; rfl) | apply hite)
    · apply hite
      · cases desc.kind with
        | eventfd efd =>
          dsimp only; unfold AsmCore.execEventfdRead; dsimp only
          repeat (first | (intro _; rfl) | (intro h; cases h) | apply hite)
        | epoll _ => intro _; rfl
        | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | pipeEnd _ _ | custom _ =>
          intro h; cases h
      apply hite; · intro _; rfl
      apply hite; · intro _; rfl
      apply hite
      · apply hite
        · cases os.fs.stdinQueue with
          | cons _ _ =>
            dsimp only; apply hite; · intro _; rfl
            apply hite; · intro _; rfl
            intro h; cases h
          | nil => dsimp only; apply hite <;> (intro _; rfl)
        · apply hite; · intro _; rfl
          apply hite; · intro _; rfl
          intro h; cases h
      · apply hite; · intro _; rfl
        apply hite; · intro h; cases h
        apply hite; · intro _; rfl
        apply hite; · intro _; rfl
        intro h; cases h

private theorem execRead_write_footprint (s : X86.State) (hnr : s.readReg64 .rax = __NR_read)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execRead s)) :
    ∀ a, (liftHandler AsmCore.execRead s).mem.cells a ≠ s.mem.cells a →
      InWriteFootprint (linuxSvcEffects s (liftHandler AsmCore.execRead s)) a := by
  intro a hdiff
  unfold liftHandler at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execRead x86Abi (x86Args s) s.mem s.os = r at hdiff hnovt ⊢
  rw [applySyscallResult_mem] at hdiff
  cases hrst : r.status with
  | Running =>
    have hprops := execRead_props_aux (x86Args s) s.mem s.os r hr_eq.symm hrst
    by_cases hslt : r.ret.slt 0#64 = true
    · exact absurd (congrArg (fun m => m.cells a) (hprops.1 hslt)) hdiff
    · have hsltf : r.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hslt
      have ⟨_, _, hwf⟩ := hprops.2 hsltf
      have ⟨hpos, hsp⟩ := hwf a hdiff
      have hwr : r.writeRet = true := hr_eq ▸ execRead_writeRet_of_running _ _ _ (hr_eq.symm ▸ hrst)
      have hst' : (applySyscallResult s r).status = .Running := by rw [applySyscallResult_status_eq, hrst]
      have hrax' : (applySyscallResult s r).readReg64 .rax = r.ret := applySyscallResult_readReg64_rax hwr
      refine ⟨s.readReg64 .rsi, r.ret.toNat, ?_, hsp⟩
      unfold linuxSvcEffects; rw [hst', hnr, hrax']; simp [__NR_read, hsltf, hpos]
  | _ =>
    have hst' : (applySyscallResult s r).status = r.status := applySyscallResult_status_eq _ _
    rw [hrst] at hst'
    unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_read] at hnovt

private theorem execWrite_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execWrite x86Abi args mem os).mem = mem := by
  have hite : ∀ {P : Prop} [Decidable P] {a b : SyscallResult},
      a.mem = mem → b.mem = mem → (if P then a else b).mem = mem := by
    intro P _ a b ha hb; by_cases h : P
    · simp only [h, ↓reduceIte]; exact ha
    · simp only [h, ↓reduceIte]; exact hb
  unfold AsmCore.execWrite AsmCore.execWriteCommon
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ | trap _ => rfl
  | ok p =>
    rcases p with ⟨fd, slot, ofd⟩; dsimp only
    let desc := AsmCore.FdEntry.ofSlotOfd slot ofd
    have hefd : ∀ (efd : AsmCore.EventfdDesc),
        (AsmCore.execEventfdWrite x86Abi args.a1 args.a2 fd desc efd mem os).mem = mem := by
      intro efd; unfold AsmCore.execEventfdWrite; dsimp only; repeat (first | rfl | apply hite)
    have hnonfile : (match desc.kind with
        | .eventfd efd => AsmCore.execEventfdWrite x86Abi args.a1 args.a2 fd desc efd mem os
        | .epoll _ => SyscallResult.retVal mem os (-EINVAL)
        | _ => SyscallResult.trap mem os "unmodeled non-file fd").mem = mem := by
      cases desc.kind with
      | eventfd efd => exact hefd efd
      | epoll _ | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | pipeEnd _ _ | custom _ => rfl
    apply hite; · rfl
    apply hite
    · apply hite; · rfl
      cases os.fs.stdioOutputStream? fd slot <;>
        (dsimp only; repeat (first | rfl | apply hite))
    · repeat (first | rfl | exact hnonfile | apply hite)
      cases os.rlimits.rlimFsize with
      | none => dsimp only; repeat (first | rfl | apply hite)
      | some lim =>
        dsimp only
        split
        · next res heq =>
          rcases eq_ite_cases heq.symm with ⟨_, h⟩ | ⟨_, h⟩
          · cases h; unfold AsmCore.fsizeExceededResult; dsimp only; repeat (first | rfl | apply hite)
          · cases h
        · next count'' heq =>
          rcases eq_ite_cases heq.symm with ⟨_, h⟩ | ⟨_, h⟩
          · cases h
          · cases h; repeat (first | rfl | apply hite)

private theorem execFcntl_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execFcntl x86Abi args mem os).mem = mem := by
  unfold AsmCore.execFcntl; dsimp only
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ | trap _ => rfl
  | ok p => rcases p with ⟨_, _, _⟩; dsimp only; repeat (first | rfl | split)

private theorem execClose_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execClose x86Abi args mem os).mem = mem := by
  unfold AsmCore.execClose; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => rfl
  | ok p => rcases p with ⟨_, _⟩; dsimp only; repeat (first | rfl | split)

private theorem execLseek_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execLseek x86Abi args mem os).mem = mem := by
  have hite : ∀ {P : Prop} [Decidable P] {a b : SyscallResult},
      a.mem = mem → b.mem = mem → (if P then a else b).mem = mem := by
    intro P _ a b ha hb; by_cases h : P <;> simp [h, ha, hb]
  have hopt : ∀ {o : Option Int} {a : SyscallResult} {f : Int → SyscallResult},
      a.mem = mem → (∀ x, (f x).mem = mem) → (match o with | none => a | some x => f x).mem = mem := by
    intro o a f ha hf; cases o with | none => exact ha | some x => exact hf x
  unfold AsmCore.execLseek; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    apply hite
    · cases os.fs.stdioKindOf fd desc with
      | pipe | tty => rfl
      | regFile => exact hite (hite rfl rfl) (hopt rfl fun _ => hite rfl (hite rfl rfl))
    · exact hite rfl (hite rfl (hite (hite rfl rfl)
        (hite (hite (hite rfl rfl) (hite rfl rfl))
          (hite rfl (hite (hite rfl rfl) (hopt rfl fun _ => hite rfl (hite rfl rfl)))))))

private theorem execOpenat_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execOpenat x86Abi args mem os).mem = mem := by
  have happly : ∀ v, (AsmCore.applyOpenVerdict mem os v).mem = mem := fun v => by
    cases v with
    | opened _ _ p => cases p <;> rfl
    | errno _ | trap _ => rfl
  unfold AsmCore.execOpenat; dsimp only
  cases AsmCore.checkOpenFlags x86Abi (args.a2.truncate 32) with
  | some v => exact happly v
  | none =>
    cases AsmCore.readCString mem args.a1 with
    | trap _ => rfl
    | errno _ => cases os.fs.allocFdFrom 0 <;> rfl
    | ok _ => exact happly _

private theorem execTkill_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execTkill x86Abi args mem os).mem = mem := by
  unfold AsmCore.execTkill; dsimp only; repeat (first | rfl | split)

private theorem execTgkill_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execTgkill x86Abi args mem os).mem = mem := by
  unfold AsmCore.execTgkill; dsimp only; repeat (first | rfl | split)

private theorem execFutex_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execFutex x86Abi args mem os).mem = mem := by
  unfold AsmCore.execFutex; dsimp only; repeat (first | rfl | split)

private theorem readIovecs_error_mem_eq (mem : X86.Memory) (os : LinuxOsState)
    (vec : BitVec 64) (n : Nat) (r : SyscallResult)
    (h : readIovecs mem os vec n = .error r) : r.mem = mem := by
  induction n generalizing vec with
  | zero => simp [readIovecs] at h
  | succ k ih =>
    unfold readIovecs at h; dsimp only at h
    split at h; · injection h with h; subst h; rfl
    split at h; · injection h with h; subst h; rfl
    split at h; · injection h with h; subst h; rfl
    cases hrest : readIovecs mem os (vec + 16#64) k with
    | error r' => rw [hrest] at h; injection h with heq; subst heq; exact ih _ hrest
    | ok _ => rw [hrest] at h; cases h

private theorem execIovLoop_write_mem_eq (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) (mem : X86.Memory) (os : LinuxOsState) (acc : Nat) :
    (execIovLoop AsmCore.execWrite x86Abi args mem os acc segs).mem = mem := by
  induction segs generalizing os acc with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    dsimp only [execIovLoop]
    have hm : (AsmCore.execWrite x86Abi { args with a1 := base, a2 := len } mem os).mem = mem :=
      execWrite_mem_eq _ mem os
    split
    · split
      · split <;> simp [SyscallResult.retVal, SyscallResult.trap, hm]
      · split
        · simp [SyscallResult.retVal, hm]
        · rw [hm]; exact ih _ _
    · exact hm

private theorem execWritev_mem_eq (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState) :
    (AsmCore.execWritev x86Abi args mem os).mem = mem := by
  suffices ∀ r, r = AsmCore.execWritev x86Abi args mem os → r.mem = mem from this _ rfl
  intro r hr
  unfold AsmCore.execWritev AsmCore.execRwvCommon at hr; dsimp only at hr
  rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
  · subst hr
    split; · rfl
    split; · rfl
    split; · rfl
    cases hri : readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
    | error r => exact readIovecs_error_mem_eq mem os _ _ r hri
    | ok segs =>
      dsimp only
      split; · rfl
      split; · rfl
      split <;> rfl
  · subst hr
    cases (AsmCore.execWrite x86Abi { args with a1 := 0#64, a2 := 0#64 } mem os).status with
    | Running =>
      dsimp only
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      cases hri : readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
      | error r => exact readIovecs_error_mem_eq mem os _ _ r hri
      | ok iovs =>
        dsimp only
        split; · rfl
        split; · rfl
        split; · rfl
        cases os.fs.lookupFd (args.a0.truncate 32) with
        | errno _ | trap _ => rfl
        | ok p =>
          rcases p with ⟨_, _⟩; dsimp only
          split; · rfl
          split
          · cases os.rlimits.rlimFsize with
            | none => exact execIovLoop_write_mem_eq args iovs mem os 0
            | some lim =>
              dsimp only
              split
              · unfold AsmCore.fsizeExceededResult; dsimp only; repeat (first | rfl | split)
              · exact execIovLoop_write_mem_eq args _ mem os 0
          · exact execIovLoop_write_mem_eq args iovs mem os 0
    | _ => rfl

private theorem execIovLoop_read_write_footprint (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) (mem : X86.Memory) (os : LinuxOsState) (acc : Nat)
    (hbound : acc + (segs.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT) :
    let r := execIovLoop AsmCore.execRead x86Abi args mem os acc segs
    r.status = .Running →
    (r.ret.slt 0#64 = true → acc = 0 ∧ r.mem = mem) ∧
    (r.ret.slt 0#64 = false →
      acc ≤ r.ret.toNat ∧ r.ret.toNat ≤ acc + (segs.map fun p => p.2.toNat).sum ∧
      ∀ a, r.mem.cells a ≠ mem.cells a →
        InWriteFootprint (iovTransferEvents (DivW := X86DivW) true segs (r.ret.toNat - acc)) a) := by
  induction segs generalizing mem os acc with
  | nil =>
    intro r _
    have hlt63 : acc < 2 ^ 63 := Nat.lt_of_le_of_lt (by simpa using hbound) max_rw_count_lt_2_63
    have hlt64 : acc < 2 ^ 64 := Nat.lt_of_le_of_lt (by simpa using hbound) max_rw_count_lt_2_64
    refine ⟨fun h => by simp [r, execIovLoop, SyscallResult.retVal, slt_ofNat_false_of_lt hlt63] at h,
      fun _ => ?_⟩
    simp only [r, execIovLoop, SyscallResult.retVal, ofNat_toNat_of_lt hlt64, List.map_nil, List.sum_nil]
    exact ⟨Nat.le_refl _, by omega, fun _ hdiff => absurd rfl hdiff⟩
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    intro r hrun
    dsimp only [r, execIovLoop] at hrun ⊢
    generalize hr0_eq : AsmCore.execRead x86Abi { args with a1 := base, a2 := len } mem os = r0 at hrun ⊢
    cases hr0st : r0.status with
    | Running =>
      simp only [hr0st] at hrun ⊢
      have hprops0 := execRead_props_aux { args with a1 := base, a2 := len } mem os r0 hr0_eq.symm hr0st
      by_cases hneg0 : r0.ret.slt 0#64 = true
      · simp only [hneg0, ↓reduceIte] at hrun ⊢
        by_cases hacc0 : acc = 0
        · simp only [hacc0, ↓reduceIte] at hrun ⊢
          exact ⟨fun _ => ⟨trivial, hprops0.1 hneg0⟩, fun hf => by simp [SyscallResult.retVal, hneg0] at hf⟩
        · simp [hacc0, SyscallResult.trap] at hrun
      · have hneg0f : r0.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hneg0
        simp only [hneg0f, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        have ⟨hle_len, _, hwf0⟩ := hprops0.2 hneg0f
        dsimp only at hle_len hwf0
        by_cases hshort : r0.ret.toNat < len.toNat
        · simp only [hshort, ↓reduceIte] at hrun ⊢
          have htot_le : acc + r0.ret.toNat ≤ MAX_RW_COUNT := by
            simp only [List.map_cons, List.sum_cons] at hbound; omega
          have hslt : (BitVec.ofNat 64 (acc + r0.ret.toNat)).slt 0#64 = false :=
            slt_ofNat_false_of_lt (Nat.lt_of_le_of_lt htot_le max_rw_count_lt_2_63)
          have htn : (BitVec.ofNat 64 (acc + r0.ret.toNat)).toNat = acc + r0.ret.toNat :=
            ofNat_toNat_of_lt (Nat.lt_of_le_of_lt htot_le max_rw_count_lt_2_64)
          refine ⟨fun hf => by simp [SyscallResult.retVal, hslt] at hf, fun _ => ?_⟩
          simp only [SyscallResult.retVal, htn, List.map_cons, List.sum_cons]
          refine ⟨by omega, by omega, fun a hdiff => ?_⟩
          have ⟨hpos, hsp⟩ := hwf0 a hdiff
          rw [show acc + r0.ret.toNat - acc = r0.ret.toNat by omega]
          cases hret0 : r0.ret.toNat with
          | zero => omega
          | succ k =>
            have hmin : min len.toNat (k + 1) = k + 1 := Nat.min_eq_right (by omega)
            refine ⟨base, k + 1, ?_, by simpa [hret0] using hsp⟩
            simp [iovTransferEvents, hmin]
        · simp only [hshort, ↓reduceIte] at hrun ⊢
          have heq_len : r0.ret.toNat = len.toNat := by omega
          have hbound' : acc + r0.ret.toNat + (rest.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT := by
            simp only [List.map_cons, List.sum_cons] at hbound; omega
          have hih := ih r0.mem r0.os (acc + r0.ret.toNat) hbound' hrun
          constructor
          · intro hneg
            have ⟨hacc', hmem'⟩ := hih.1 hneg
            have hr0mem : r0.mem = mem := AsmCore.Mem.ext (funext fun a =>
              Classical.byContradiction fun hdiff => by have ⟨hpos, _⟩ := hwf0 a hdiff; omega)
            exact ⟨by omega, hmem'.trans hr0mem⟩
          · intro hpos_ret
            have ⟨hge, hle_sum, hwf_rest⟩ := hih.2 hpos_ret
            refine ⟨by omega, by simp only [List.map_cons, List.sum_cons]; omega, fun a hdiff => ?_⟩
            generalize hrf_eq : execIovLoop AsmCore.execRead x86Abi args r0.mem r0.os (acc + r0.ret.toNat) rest = rFinal
            rw [hrf_eq] at hge hle_sum hwf_rest hdiff
            have hrem_pos : rFinal.ret.toNat - acc > 0 :=
              Classical.byContradiction fun h0 => by
                have hdiff_rest : rFinal.mem.cells a = r0.mem.cells a :=
                  Classical.byContradiction fun hne => by
                    have hwf := hwf_rest a hne
                    rw [show rFinal.ret.toNat - (acc + r0.ret.toNat) = 0 by omega] at hwf
                    rcases hwf with ⟨_, _, hm, _⟩; simp [iovTransferEvents] at hm
                have hdiff0 : r0.mem.cells a = mem.cells a :=
                  Classical.byContradiction fun hne => by have ⟨hp0, _⟩ := hwf0 a hne; omega
                exact hdiff (hdiff_rest.trans hdiff0)
            cases hrem : rFinal.ret.toNat - acc with
            | zero => omega
            | succ k =>
              have hmin : min len.toNat (k + 1) = len.toNat := Nat.min_eq_left (by omega)
              have hrem_next : k + 1 - len.toNat = rFinal.ret.toNat - (acc + r0.ret.toNat) := by omega
              by_cases hchg0 : r0.mem.cells a ≠ mem.cells a
              · have ⟨hpos0, hsp0⟩ := hwf0 a hchg0
                refine ⟨base, len.toNat, ?_, by simpa [heq_len] using hsp0⟩
                simp only [iovTransferEvents, hmin]
                have hlen_pos : len.toNat > 0 := by omega
                simp [hlen_pos]
              · have hchg_rest : rFinal.mem.cells a ≠ r0.mem.cells a :=
                  fun heq => hdiff (heq.trans (Classical.not_not.mp hchg0))
                rcases hwf_rest a hchg_rest with ⟨ea, n, hmem_ev, hsp⟩
                refine ⟨ea, n, ?_, hsp⟩
                simp only [iovTransferEvents, hmin, hrem_next]
                exact List.mem_append_right _ hmem_ev
    | _ => simp [hr0st] at hrun

private theorem execIovLoop_writeRet_of_running (step : SyscallHandler) (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) (mem : X86.Memory) (os : LinuxOsState) (acc : Nat)
    (hrun : (execIovLoop step x86Abi args mem os acc segs).status = .Running) :
    (execIovLoop step x86Abi args mem os acc segs).writeRet = true := by
  induction segs generalizing mem os acc with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    dsimp only [execIovLoop] at hrun ⊢
    generalize hr0_eq : step x86Abi { args with a1 := base, a2 := len } mem os = r0 at hrun ⊢
    cases hr0st : r0.status with
    | Running =>
      simp only [hr0st] at hrun ⊢
      by_cases hneg : r0.ret.slt 0#64 = true
      · rw [ite_of_pos hneg] at hrun ⊢
        by_cases hacc : acc = 0
        · rw [ite_of_pos hacc]; rfl
        · rw [ite_of_neg hacc] at hrun; cases hrun
      · rw [ite_of_neg hneg] at hrun ⊢
        by_cases hshort : r0.ret.toNat < len.toNat
        · rw [ite_of_pos hshort]; rfl
        · rw [ite_of_neg hshort] at hrun ⊢; exact ih r0.mem r0.os (acc + r0.ret.toNat) hrun
    | _ => simp [hr0st] at hrun

private theorem execReadv_write_footprint (s : X86.State) (hnr : s.readReg64 .rax = __NR_readv)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execReadv s)) :
    ∀ a, (liftHandler AsmCore.execReadv s).mem.cells a ≠ s.mem.cells a →
      InWriteFootprint (linuxSvcEffects s (liftHandler AsmCore.execReadv s)) a := by
  intro a hdiff
  unfold liftHandler at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execReadv x86Abi (x86Args s) s.mem s.os = r at hdiff hnovt ⊢
  rw [applySyscallResult_mem] at hdiff
  cases hrst : r.status with
  | Running =>
    have hst' : (applySyscallResult s r).status = .Running := by rw [applySyscallResult_status_eq, hrst]
    have hle1024 : ¬ (s.readReg32 .rdx).toNat > 1024 := by
      intro hgt; unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_readv, hgt] at hnovt
    cases hiov : readLogicalIovecsAux s.mem (s.readReg64 .rsi) (s.readReg32 .rdx).toNat with
    | none =>
      unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_readv, hle1024, hiov] at hnovt
    | some iovs =>
      have hri := readLogicalIovecsAux_to_readIovecs s.mem s.os _ _ iovs hiov
      have hloop : r = execIovLoop AsmCore.execRead x86Abi (x86Args s) s.mem s.os 0 iovs ∧
          (iovs.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT := by
        have hr0 := hr_eq.symm
        unfold AsmCore.execReadv AsmCore.execRwvCommon at hr0; dsimp only at hr0
        rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩
        · split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
          split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
          split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
          have hri' : readIovecs s.mem s.os (x86Args s).a1 ((x86Args s).a2.truncate 32).toNat = .ok iovs := hri
          rw [hri'] at hr0; dsimp only at hr0
          split at hr0; · rw [hr0] at hrst; cases hrst
          split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
          split at hr0 <;> (rw [hr0] at hdiff; exact absurd rfl hdiff)
        · cases hps : (AsmCore.execRead x86Abi { x86Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).status with
          | Running =>
            rw [hps] at hr0; dsimp only at hr0
            split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
            split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
            split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
            split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
            have hri' : readIovecs s.mem s.os (x86Args s).a1 ((x86Args s).a2.truncate 32).toNat = .ok iovs := hri
            rw [hri'] at hr0; dsimp only at hr0
            split at hr0; · rw [hr0] at hrst; cases hrst
            rename_i hmax
            split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
            split at hr0; · rw [hr0] at hdiff; exact absurd rfl hdiff
            cases hlk : s.os.fs.lookupFd ((x86Args s).a0.truncate 32) with
            | errno _ | trap _ => rw [hlk] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
            | ok p =>
              rcases p with ⟨_, _⟩; rw [hlk] at hr0; dsimp only at hr0
              split at hr0
              · rw [hr0] at hdiff; exact absurd rfl hdiff
              · exact ⟨hr0, by omega⟩
          | _ => rw [hps] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
      rcases hloop with ⟨hr_loop, hbound⟩
      have hprops := execIovLoop_read_write_footprint (x86Args s) iovs s.mem s.os 0 (by omega)
      dsimp only at hprops; rw [← hr_loop] at hprops
      have hprops' := hprops hrst
      by_cases hslt : r.ret.slt 0#64 = true
      · exact absurd (congrArg (fun m => m.cells a) (hprops'.1 hslt).2) hdiff
      · have hsltf : r.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hslt
        have ⟨_, _, hwf⟩ := hprops'.2 hsltf
        rcases (by simpa using hwf a hdiff) with ⟨ea, n, hmem_ev, hsp⟩
        have hwr : r.writeRet = true :=
          hr_loop ▸ execIovLoop_writeRet_of_running AsmCore.execRead (x86Args s) iovs s.mem s.os 0 (hr_loop ▸ hrst)
        have hrax' : (applySyscallResult s r).readReg64 .rax = r.ret := applySyscallResult_readReg64_rax hwr
        refine ⟨ea, n, ?_, hsp⟩
        unfold linuxSvcEffects; rw [hst', hnr, hrax']
        simp only [__NR_readv, hle1024, ↓reduceIte, hiov, hsltf, Bool.not_false]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hmem_ev))
  | _ =>
    have hst' : (applySyscallResult s r).status = r.status := applySyscallResult_status_eq _ _
    rw [hrst] at hst'
    unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_readv] at hnovt

/-- **Unconditional `ioctl` (`16`) write-footprint completeness:** every memory cell modified by
    `execIoctl` (`FIONREAD` 4B, `TIOCGWINSZ` 8B, `TCGETS` 36B) lies inside some `.memWrite`
    emitted by `X86.linuxSvcEffects`. -/
theorem execIoctl_write_footprint (s : X86.State) (hnr : s.readReg64 .rax = __NR_ioctl) :
    ∀ a, (liftHandler AsmCore.execIoctl s).mem.cells a ≠ s.mem.cells a →
      InWriteFootprint (linuxSvcEffects s (liftHandler AsmCore.execIoctl s)) a := by
  intro a hdiff
  unfold liftHandler at hdiff ⊢
  generalize hr_eq : AsmCore.execIoctl x86Abi (x86Args s) s.mem s.os = r at hdiff ⊢
  rw [applySyscallResult_mem] at hdiff
  have haux : ∀ r0, r0 = AsmCore.execIoctl x86Abi (x86Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.status = .Running ∧ r0.ret = 0#64 ∧ r0.writeRet = true ∧
      ∃ n,
        (((x86Args s).a1.truncate 32 = FIONREAD_W32 ∧ n = 4) ∨
         ((x86Args s).a1.truncate 32 = TIOCGWINSZ_W32 ∧ n = 8) ∨
         ((x86Args s).a1.truncate 32 = TCGETS_W32 ∧ n = 36)) ∧
        InSpan (x86Args s).a2 n a := by
    intro r0 hr0 hd
    have hwriteOut : ∀ (bs : List (BitVec 8)),
        r0 = (if !decide ((x86Args s).a2.toNat + bs.length ≤ x86Abi.userVaLimit.toNat) then
                SyscallResult.retVal s.mem s.os EFAULT_RET
              else if !s.mem.canWrite (x86Args s).a2 bs.length then
                if s.mem.canWrite (x86Args s).a2 1 then
                  SyscallResult.trap s.mem s.os "unmodeled ioctl partial-fault arg"
                else SyscallResult.retVal s.mem s.os EFAULT_RET
              else SyscallResult.retVal (s.mem.writeBytes (x86Args s).a2 bs) s.os 0#64) →
        r0.status = .Running ∧ r0.ret = 0#64 ∧ r0.writeRet = true ∧ InSpan (x86Args s).a2 bs.length a := by
      intro bs hwo
      rcases eq_ite_cases hwo with ⟨_, hwo⟩ | ⟨_, hwo⟩; · subst hwo; exact absurd rfl hd
      rcases eq_ite_cases hwo with ⟨_, hwo⟩ | ⟨_, hwo⟩
      · rcases eq_ite_cases hwo with ⟨_, hwo⟩ | ⟨_, hwo⟩ <;> (subst hwo; exact absurd rfl hd)
      · subst hwo; exact ⟨rfl, rfl, rfl, writeBytes_cells_diff_inSpan hd⟩
    unfold AsmCore.execIoctl at hr0; dsimp only at hr0
    cases hlk : s.os.fs.lookupFd ((x86Args s).a0.truncate 32) with
    | errno _ | trap _ => rw [hlk] at hr0; subst hr0; exact absurd rfl hd
    | ok p =>
      rcases p with ⟨fd, desc⟩; rw [hlk] at hr0; dsimp only at hr0
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩
      · rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩
        · cases hsk : s.os.fs.stdioKindOf fd desc with
          | pipe | regFile => rw [hsk] at hr0; subst hr0; exact absurd rfl hd
          | tty =>
            rw [hsk] at hr0; dsimp only at hr0
            by_cases hws : ((x86Args s).a1.truncate 32 == TIOCGWINSZ_W32) = true
            · rw [ite_of_pos hws] at hr0
              rcases hwriteOut _ hr0 with ⟨h1, h2, h3, hsp⟩
              exact ⟨h1, h2, h3, 8, Or.inr (Or.inl ⟨by simpa using hws, rfl⟩), hsp⟩
            · rw [ite_of_neg hws] at hr0
              by_cases htc : ((x86Args s).a1.truncate 32 == TCGETS_W32) = true
              · rw [ite_of_pos htc] at hr0
                rcases hwriteOut _ hr0 with ⟨h1, h2, h3, hsp⟩
                have hlen36 : s.os.fs.ttyTermios.toBytes.length = 36 := by
                  simp only [TtyTermios.toBytes, List.length_append, List.length_cons,
                    List.length_nil, Vector.length_toList]
                rw [hlen36] at hsp
                exact ⟨h1, h2, h3, 36, Or.inr (Or.inr ⟨by simpa using htc, rfl⟩), hsp⟩
              · rw [ite_of_neg htc] at hr0; subst hr0; exact absurd rfl hd
        · subst hr0; exact absurd rfl hd
      · rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
        by_cases hfr : ((x86Args s).a1.truncate 32 == FIONREAD_W32) = true
        · rw [ite_of_pos hfr] at hr0
          rcases hwriteOut _ hr0 with ⟨h1, h2, h3, hsp⟩
          rw [leBytes32_length] at hsp
          exact ⟨h1, h2, h3, 4, Or.inl ⟨by simpa using hfr, rfl⟩, hsp⟩
        · rw [ite_of_neg hfr] at hr0
          rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩ <;> (subst hr0; exact absurd rfl hd)
  rcases haux r hr_eq.symm hdiff with ⟨hrst, hret, hwr, n, hcmdn, hsp⟩
  have hst' : (applySyscallResult s r).status = .Running := by rw [applySyscallResult_status_eq, hrst]
  have hrax' : (applySyscallResult s r).readReg64 .rax = 0#64 := by rw [applySyscallResult_readReg64_rax hwr, hret]
  rcases hcmdn with ⟨hcmd, rfl⟩ | ⟨hcmd, rfl⟩ | ⟨hcmd, rfl⟩
  · have hw1 : s.readReg32 .rsi = 0x541B#32 := by simpa [x86Args, CpuState.readReg32, CpuState.readReg64, FIONREAD_W32] using hcmd
    refine ⟨s.readReg64 .rdx, 4, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hrax', hw1]; simp [__NR_ioctl]
  · have hw1 : s.readReg32 .rsi = 0x5413#32 := by simpa [x86Args, CpuState.readReg32, CpuState.readReg64, TIOCGWINSZ_W32] using hcmd
    refine ⟨s.readReg64 .rdx, 8, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hrax', hw1]; simp [__NR_ioctl]
  · have hw1 : s.readReg32 .rsi = 0x5401#32 := by simpa [x86Args, CpuState.readReg32, CpuState.readReg64, TCGETS_W32] using hcmd
    refine ⟨s.readReg64 .rdx, 36, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hrax', hw1]; simp [__NR_ioctl]

private theorem execFstat_write_props (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState)
    (a : BitVec 64) (r : SyscallResult) (hr : r = AsmCore.execFstat x86Abi args mem os)
    (hdiff : r.mem.cells a ≠ mem.cells a) :
    r.status = .Running ∧ r.ret = 0#64 ∧ r.writeRet = true ∧ InSpan args.a1 144 a := by
  have hwriteStat : ∀ (bs : List (BitVec 8)), bs.length = 144 →
      r = (if !decide (args.a1.toNat + bs.length ≤ x86Abi.userVaLimit.toNat) then
              SyscallResult.retVal mem os EFAULT_RET
            else if !mem.canWrite args.a1 bs.length then
              if mem.canWrite args.a1 1 then
                SyscallResult.trap mem os "unmodeled fstat partial-fault statbuf"
              else SyscallResult.retVal mem os EFAULT_RET
            else SyscallResult.retVal (mem.writeBytes args.a1 bs) os 0#64) →
      r.status = .Running ∧ r.ret = 0#64 ∧ r.writeRet = true ∧ InSpan args.a1 144 a := by
    intro bs hlen hws
    rcases eq_ite_cases hws with ⟨_, hws⟩ | ⟨_, hws⟩; · subst hws; exact absurd rfl hdiff
    rcases eq_ite_cases hws with ⟨_, hws⟩ | ⟨_, hws⟩
    · rcases eq_ite_cases hws with ⟨_, hws⟩ | ⟨_, hws⟩ <;> (subst hws; exact absurd rfl hdiff)
    · subst hws
      have hsp := writeBytes_cells_diff_inSpan hdiff
      rw [hlen] at hsp; exact ⟨rfl, rfl, rfl, hsp⟩
  unfold AsmCore.execFstat at hr; dsimp only at hr
  cases hlk : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => rw [hlk] at hr; subst hr; exact absurd rfl hdiff
  | ok p =>
    rcases p with ⟨fd, desc⟩; rw [hlk] at hr; dsimp only at hr
    rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
    · cases hsk : os.fs.stdioKindOf fd desc with
      | regFile =>
        rw [hsk] at hr; dsimp only at hr
        exact hwriteStat _ (by rw [show x86Abi.encodeStat = encodeX86Stat from rfl]; exact encodeX86Stat_length ..) hr
      | pipe =>
        rw [hsk] at hr; dsimp only at hr
        exact hwriteStat _ (by rw [show x86Abi.encodeDevStat = encodeX86DevStat from rfl]; exact encodeX86DevStat_length ..) hr
      | tty =>
        rw [hsk] at hr; dsimp only at hr
        exact hwriteStat _ (by rw [show x86Abi.encodeDevStat = encodeX86DevStat from rfl]; exact encodeX86DevStat_length ..) hr
    · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
      · exact hwriteStat _ (by rw [show x86Abi.encodeDevStat = encodeX86DevStat from rfl]; exact encodeX86DevStat_length ..) hr
      · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact absurd rfl hdiff
        exact hwriteStat _ (by rw [show x86Abi.encodeStat = encodeX86Stat from rfl]; exact encodeX86Stat_length ..) hr

private theorem execNewfstatat_write_props (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState)
    (a : BitVec 64) (r : SyscallResult) (hr : r = execNewfstatat x86Abi args mem os)
    (hdiff : r.mem.cells a ≠ mem.cells a) :
    r.status = .Running ∧ r.ret = 0#64 ∧ r.writeRet = true ∧ InSpan args.a2 144 a := by
  have hpath : ∀ (rawPath : String),
      r = (if rawPath.isEmpty && ((args.a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) &&
              !(args.a0.truncate 32).slt 0#32 then
            AsmCore.execFstat x86Abi { args with a0 := args.a0, a1 := args.a2 } mem os
          else
            match resolveAtPath os.fs (args.a0.truncate 32) rawPath
                (followLast := (args.a3.truncate 32 &&& AsmCore.AT_SYMLINK_NOFOLLOW_W32) == 0#32)
                (allowEmpty := (args.a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) with
            | .trap msg => SyscallResult.trap mem os msg
            | .errno err => SyscallResult.retVal mem os (-err)
            | .ok (_, _, none) => SyscallResult.retVal mem os (-ENOENT)
            | .ok (_, _, some targetIno) =>
              match os.fs.tree.inodes targetIno with
              | none => SyscallResult.retVal mem os (-ENOENT)
              | some inode =>
                let statBytes := x86Abi.encodeStat targetIno inode (os.fs.tree.linkCount targetIno)
                if !decide (args.a2.toNat + statBytes.length ≤ x86Abi.userVaLimit.toNat) then
                  SyscallResult.retVal mem os EFAULT_RET
                else if !mem.canWrite args.a2 statBytes.length then
                  if mem.canWrite args.a2 1 then
                    SyscallResult.trap mem os "unmodeled newfstatat partial-fault statbuf"
                  else SyscallResult.retVal mem os EFAULT_RET
                else SyscallResult.retVal (mem.writeBytes args.a2 statBytes) os 0#64) →
      r.status = .Running ∧ r.ret = 0#64 ∧ r.writeRet = true ∧ InSpan args.a2 144 a := by
    intro rawPath hr
    rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
    · exact execFstat_write_props _ mem os a r hr hdiff
    · cases hres : resolveAtPath os.fs (args.a0.truncate 32) rawPath _ false false false false _ with
      | trap _ | errno _ => rw [hres] at hr; subst hr; exact absurd rfl hdiff
      | ok p =>
        rcases p with ⟨_, _, target?⟩
        rw [hres] at hr
        cases target? with
        | none => subst hr; exact absurd rfl hdiff
        | some ino =>
          dsimp only at hr
          cases hino : os.fs.tree.inodes ino with
          | none => rw [hino] at hr; subst hr; exact absurd rfl hdiff
          | some inode =>
            rw [hino] at hr; dsimp only at hr
            rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact absurd rfl hdiff
            rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
            · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> (subst hr; exact absurd rfl hdiff)
            · subst hr
              have hsp := writeBytes_cells_diff_inSpan hdiff
              rw [show x86Abi.encodeStat = encodeX86Stat from rfl, encodeX86Stat_length] at hsp
              exact ⟨rfl, rfl, rfl, hsp⟩
  unfold execNewfstatat at hr; dsimp only at hr
  rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact absurd rfl hdiff
  by_cases hnull : (args.a1 == 0#64 && (args.a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) = true
  · rw [ite_of_pos hnull] at hr; dsimp only at hr; exact hpath "" hr
  · rw [ite_of_neg hnull] at hr
    cases hcs : readCString mem args.a1 with
    | trap _ | errno _ => rw [hcs] at hr; subst hr; exact absurd rfl hdiff
    | ok rawPath => rw [hcs] at hr; dsimp only at hr; exact hpath rawPath hr

private theorem execDevUrandomReadRel_write_footprint {s s' : X86.State} {pos : Nat}
    {acc : FdAccessMode} {a : BitVec 64}
    (h : AsmCore.execDevUrandomReadRel x86Abi (s.readReg64 .rsi) (s.readReg64 .rdx) pos acc s.mem s.os
      (fun r => s' = applySyscallResult s r))
    (hnoop : ∀ {r : SyscallResult}, r.mem = s.mem → s' = applySyscallResult s r →
      InWriteFootprint (linuxSvcEffects s s') a)
    (hwb : ∀ (bs : List (BitVec 8)) (os' : LinuxOsState), bs.length ≤ MAX_RW_COUNT →
      s' = applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes (s.readReg64 .rsi) bs) os'
        (BitVec.ofNat 64 bs.length)) →
      InWriteFootprint (linuxSvcEffects s s') a) :
    InWriteFootprint (linuxSvcEffects s s') a := by
  unfold AsmCore.execDevUrandomReadRel at h; dsimp only at h
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hnoop rfl h
  · rcases h with ⟨bytes, hlen, hs'⟩
    rw [← hlen] at hs'
    exact hwb bytes _ (by omega) hs'

private theorem execReadRel_write_footprint {s s' : X86.State}
    (hnr : s.readReg64 .rax = __NR_read)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s s')
    (h : execReadRel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  unfold execReadRel liftRel AsmCore.execReadRel at h; dsimp only [x86Args] at h
  cases hlk : s.os.fs.lookupFd ((s.readReg64 .rdi).truncate 32) with
  | errno _ | trap _ =>
    rw [hlk] at h
    have heq : s' = liftHandler AsmCore.execRead s := h
    subst heq; exact execRead_write_footprint s hnr hnovt
  | ok p =>
    rcases p with ⟨_, desc⟩; rw [hlk] at h; dsimp only at h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
    · intro a hdiff
      have hnoop : ∀ {r : SyscallResult}, r.mem = s.mem → s' = applySyscallResult s r →
          InWriteFootprint (linuxSvcEffects s s') a := fun hmem hs' => by
        subst hs'; rw [applySyscallResult_mem] at hdiff
        exact absurd (congrArg (fun m => m.cells a) hmem) hdiff
      have hwb : ∀ (bs : List (BitVec 8)) (os' : LinuxOsState), bs.length ≤ MAX_RW_COUNT →
          s' = applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes (s.readReg64 .rsi) bs) os'
            (BitVec.ofNat 64 bs.length)) →
          InWriteFootprint (linuxSvcEffects s s') a := by
        intro bs os' hlen hs'; subst hs'; rw [applySyscallResult_mem] at hdiff
        have hsp := writeBytes_cells_diff_inSpan hdiff
        have hslt : (BitVec.ofNat 64 bs.length).slt 0#64 = false :=
          slt_ofNat_false_of_lt (Nat.lt_of_le_of_lt hlen max_rw_count_lt_2_63)
        have htn : (BitVec.ofNat 64 bs.length).toNat = bs.length :=
          ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hlen max_rw_count_lt_2_64)
        have hpos : bs.length > 0 := by rcases hsp with ⟨i, hi, _⟩; omega
        have hst' : (applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes (s.readReg64 .rsi) bs) os' (BitVec.ofNat 64 bs.length))).status = .Running :=
          applySyscallResult_status_eq _ _
        have hrax' := applySyscallResult_retVal_rax s (s.mem.writeBytes (s.readReg64 .rsi) bs) os' (BitVec.ofNat 64 bs.length)
        refine ⟨s.readReg64 .rsi, bs.length, ?_, hsp⟩
        unfold linuxSvcEffects; rw [hst', hnr, hrax']; simp [__NR_read, hslt, htn, hpos]
      exact execDevUrandomReadRel_write_footprint h hnoop hwb
    · have heq : s' = liftHandler AsmCore.execRead s := h
      subst heq; exact execRead_write_footprint s hnr hnovt

private theorem execPread64Rel_write_footprint {s s' : X86.State}
    (hnr : s.readReg64 .rax = __NR_pread64)
    (h : liftRel AsmCore.execPread64Rel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  have hnoop : ∀ {r : SyscallResult}, r.mem = s.mem → s' = applySyscallResult s r →
      InWriteFootprint (linuxSvcEffects s s') a := fun hmem hs' => by
    subst hs'; rw [applySyscallResult_mem] at hdiff
    exact absurd (congrArg (fun m => m.cells a) hmem) hdiff
  have hwb : ∀ (bs : List (BitVec 8)) (os' : LinuxOsState), bs.length ≤ MAX_RW_COUNT →
      s' = applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes (s.readReg64 .rsi) bs) os'
        (BitVec.ofNat 64 bs.length)) →
      InWriteFootprint (linuxSvcEffects s s') a := by
    intro bs os' hlen hs'; subst hs'; rw [applySyscallResult_mem] at hdiff
    have hsp := writeBytes_cells_diff_inSpan hdiff
    have hslt : (BitVec.ofNat 64 bs.length).slt 0#64 = false :=
      slt_ofNat_false_of_lt (Nat.lt_of_le_of_lt hlen max_rw_count_lt_2_63)
    have htn : (BitVec.ofNat 64 bs.length).toNat = bs.length :=
      ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hlen max_rw_count_lt_2_64)
    have hpos : bs.length > 0 := by rcases hsp with ⟨i, hi, _⟩; omega
    have hst' : (applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes (s.readReg64 .rsi) bs) os' (BitVec.ofNat 64 bs.length))).status = .Running :=
      applySyscallResult_status_eq _ _
    have hrax' := applySyscallResult_retVal_rax s (s.mem.writeBytes (s.readReg64 .rsi) bs) os' (BitVec.ofNat 64 bs.length)
    refine ⟨s.readReg64 .rsi, bs.length, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hrax']; simp [__NR_pread64, hslt, htn, hpos]
  unfold liftRel AsmCore.execPread64Rel at h; dsimp only [x86Args] at h
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
  cases hlk : s.os.fs.lookupFd ((s.readReg64 .rdi).truncate 32) with
  | errno _ | trap _ => rw [hlk] at h; exact hnoop rfl h
  | ok p =>
    rcases p with ⟨fd, desc⟩; rw [hlk] at h; dsimp only at h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases hsk : s.os.fs.stdioKindOf fd desc with
      | pipe | tty => rw [hsk] at h; exact hnoop rfl h
      | regFile => rw [hsk] at h; rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hnoop rfl h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
      rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
      rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hnoop rfl h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact execDevUrandomReadRel_write_footprint h hnoop hwb
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · exact hnoop rfl h
    cases hino : s.os.fs.tree.inodes desc.ino with
    | some inode =>
      rw [hino] at h; rcases inode with ⟨_, content⟩
      cases content with
      | opaqueFile sz =>
        dsimp only at h
        rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases h with ⟨outBytes, hlen, hs'⟩
          exact hwb outBytes _ (by omega) hs'
        · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hnoop rfl h
      | _ =>
        dsimp only at h
        rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
        · exact hwb _ _ (by simp only [List.length_take]; omega) h
        · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hnoop rfl h
    | none =>
      rw [hino] at h; dsimp only at h
      rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact hwb _ _ (by simp only [List.length_take]; omega) h
      · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hnoop rfl h

private theorem execArchPrctl_write_footprint (s : X86.State) (hrun : s.status = .Running)
    (hnr : s.readReg64 .rax = __NR_arch_prctl) :
    ∀ a, (execArchPrctl s).mem.cells a ≠ s.mem.cells a →
      InWriteFootprint (linuxSvcEffects s (execArchPrctl s)) a := by
  intro a hdiff
  unfold execArchPrctl at hdiff ⊢; dsimp only at hdiff ⊢
  by_cases h1 : (((s.readReg64 .rdi).truncate 32).zeroExtend 64 == ARCH_SET_FS) = true
  · rw [ite_of_pos h1] at hdiff
    split at hdiff <;> simp [CpuState.writeReg64, CpuState.setRip, CpuState.setFsBase] at hdiff
  · rw [ite_of_neg h1] at hdiff ⊢
    by_cases h2 : (((s.readReg64 .rdi).truncate 32).zeroExtend 64 == ARCH_SET_GS) = true
    · rw [ite_of_pos h2] at hdiff
      split at hdiff <;> simp [CpuState.writeReg64, CpuState.setRip, CpuState.setGsBase] at hdiff
    · rw [ite_of_neg h2] at hdiff ⊢
      by_cases h3 : (((s.readReg64 .rdi).truncate 32).zeroExtend 64 == ARCH_GET_FS) = true
      · rw [ite_of_pos h3] at hdiff ⊢
        by_cases hcw : (!s.mem.canWrite (s.readReg64 .rsi) 8) = true
        · rw [ite_of_pos hcw] at hdiff; simp [CpuState.writeReg64, CpuState.setRip] at hdiff
        · rw [ite_of_neg hcw] at hdiff ⊢
          have hsp := write64_cells_diff (by simpa [CpuState.setMem, CpuState.writeReg64, CpuState.setRip] using hdiff)
          have hst' : (((s.setMem (s.mem.write64 (s.readReg64 .rsi) s.fsBase)).writeReg64 .rax 0#64).setRip (s.readReg64 .rcx)).status = .Running := hrun
          have hrax' : (((s.setMem (s.mem.write64 (s.readReg64 .rsi) s.fsBase)).writeReg64 .rax 0#64).setRip (s.readReg64 .rcx)).readReg64 .rax = 0#64 := by
            simp [CpuState.setRip, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
          have hcode : (s.readReg32 .rdi).zeroExtend 64 = ARCH_GET_FS := by
            simpa [CpuState.readReg32, CpuState.readReg64] using h3
          refine ⟨s.readReg64 .rsi, 8, ?_, hsp⟩
          unfold linuxSvcEffects; rw [hst', hnr, hrax']
          simp [__NR_arch_prctl, hcode, ARCH_SET_FS, ARCH_SET_GS, ARCH_GET_FS, ARCH_GET_GS]
      · rw [ite_of_neg h3] at hdiff ⊢
        by_cases h4 : (((s.readReg64 .rdi).truncate 32).zeroExtend 64 == ARCH_GET_GS) = true
        · rw [ite_of_pos h4] at hdiff ⊢
          by_cases hcw : (!s.mem.canWrite (s.readReg64 .rsi) 8) = true
          · rw [ite_of_pos hcw] at hdiff; simp [CpuState.writeReg64, CpuState.setRip] at hdiff
          · rw [ite_of_neg hcw] at hdiff ⊢
            have hsp := write64_cells_diff (by simpa [CpuState.setMem, CpuState.writeReg64, CpuState.setRip] using hdiff)
            have hst' : (((s.setMem (s.mem.write64 (s.readReg64 .rsi) s.gsBase)).writeReg64 .rax 0#64).setRip (s.readReg64 .rcx)).status = .Running := hrun
            have hrax' : (((s.setMem (s.mem.write64 (s.readReg64 .rsi) s.gsBase)).writeReg64 .rax 0#64).setRip (s.readReg64 .rcx)).readReg64 .rax = 0#64 := by
              simp [CpuState.setRip, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
            have hcode : (s.readReg32 .rdi).zeroExtend 64 = ARCH_GET_GS := by
              simpa [CpuState.readReg32, CpuState.readReg64] using h4
            refine ⟨s.readReg64 .rsi, 8, ?_, hsp⟩
            unfold linuxSvcEffects; rw [hst', hnr, hrax']
            simp [__NR_arch_prctl, hcode, ARCH_SET_FS, ARCH_SET_GS, ARCH_GET_FS, ARCH_GET_GS]
        · rw [ite_of_neg h4] at hdiff; simp [CpuState.setStatus] at hdiff

private theorem execClockGettimeRel_write_footprint {s s' : X86.State}
    (hnr : s.readReg64 .rax = __NR_clock_gettime) (h : execClockGettimeRel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  unfold execClockGettimeRel liftRel AsmCore.execClockGettimeRel at h; dsimp only [x86Args] at h
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff)
  rcases h with ⟨ts, hs'⟩
  subst hs'
  rw [applySyscallResult_mem] at hdiff
  have hsp := writeBytes_cells_diff_inSpan hdiff
  rw [encodeTimespec_length] at hsp
  have hst' : (applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes (s.readReg64 .rsi) (encodeTimespec ts)) s.os 0#64)).status = .Running :=
    applySyscallResult_status_eq _ _
  have hrax' := applySyscallResult_retVal_rax s (s.mem.writeBytes (s.readReg64 .rsi) (encodeTimespec ts)) s.os 0#64
  refine ⟨s.readReg64 .rsi, 16, ?_, hsp⟩
  unfold linuxSvcEffects; rw [hst', hnr, hrax']; simp [__NR_clock_gettime]

private theorem execSchedGetaffinityRel_write_footprint {s s' : X86.State}
    (hnr : s.readReg64 .rax = __NR_sched_getaffinity) (h : execSchedGetaffinityRel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  unfold execSchedGetaffinityRel liftRel AsmCore.execSchedGetaffinityRel at h; dsimp only [x86Args] at h
  by_cases h1 : (((s.readReg64 .rsi).truncate 32 * 8#32) == 0#32 || ((s.readReg64 .rsi).truncate 32 &&& 7#32) != 0#32) = true
  · rw [ite_of_pos h1] at h; rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
  · rw [ite_of_neg h1] at h
    have hand0 : ((s.readReg64 .rsi).truncate 32 &&& 7#32) = 0#32 := by
      have hf := Bool.eq_false_iff.mpr h1
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf; exact hf.2
    have hlen_mod8 : ((s.readReg64 .rsi).truncate 32).toNat % 8 = 0 := by
      have htn := congrArg BitVec.toNat hand0
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at htn
      rw [← Nat.and_two_pow_sub_one_eq_mod _ 3]; simpa using htn
    rcases h with ⟨nrCpuIds, hge1, hle8192, h⟩
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
    rcases h with h | h; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
    rcases h with h | h; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
    rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff)
    rcases h with ⟨words, hs'⟩
    subst hs'
    rw [applySyscallResult_mem] at hdiff
    have hsp := writeBytes_cells_diff_inSpan hdiff
    rw [encodeSchedAffinityMask_length] at hsp
    let retlen := min ((s.readReg64 .rsi).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8)
    have hretlen_mod8 : retlen % 8 = 0 := by
      dsimp only [retlen]
      by_cases hle : ((s.readReg64 .rsi).truncate 32).toNat ≤ ((nrCpuIds + 63) / 64) * 8
      · rw [Nat.min_eq_left hle]; exact hlen_mod8
      · rw [Nat.min_eq_right (by omega)]; omega
    have h8eq : 8 * (retlen / 8) = retlen := by omega
    have hretlen_le : retlen ≤ 1024 := by dsimp only [retlen]; omega
    have hslt : (BitVec.ofNat 64 retlen).slt 0#64 = false := slt_ofNat_false_of_lt (by omega)
    have htn : (BitVec.ofNat 64 retlen).toNat = retlen := ofNat_toNat_of_lt (by omega)
    rw [h8eq] at hsp
    have hpos : retlen > 0 := by rcases hsp with ⟨i, hi, _⟩; omega
    have hst' : (applySyscallResult s (SyscallResult.retVal
      (s.mem.writeBytes (s.readReg64 .rdx) (encodeSchedAffinityMask nrCpuIds words (retlen / 8)))
      s.os (BitVec.ofNat 64 retlen))).status = .Running := applySyscallResult_status_eq _ _
    have hrax' := applySyscallResult_retVal_rax s
      (s.mem.writeBytes (s.readReg64 .rdx) (encodeSchedAffinityMask nrCpuIds words (retlen / 8)))
      s.os (BitVec.ofNat 64 retlen)
    refine ⟨s.readReg64 .rdx, retlen, ?_, hsp⟩
    unfold linuxSvcEffects
    change Effect.memWrite (s.readReg64 .rdx) _ ∈ _
    rw [hst', hnr, hrax']
    simp [__NR_sched_getaffinity, hslt, htn, hpos]

private theorem execGetrandomRel_write_footprint {s s' : X86.State}
    (hnr : s.readReg64 .rax = __NR_getrandom) (h : execGetrandomRel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  unfold execGetrandomRel liftRel AsmCore.execGetrandomRel at h; dsimp only [x86Args] at h
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨hle, h⟩; · rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff)
  rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_prop_cases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h, applySyscallResult_mem] at hdiff; exact absurd rfl hdiff)
  rcases h with ⟨bytes, hlen, hs'⟩
  subst hs'
  rw [applySyscallResult_mem] at hdiff
  have hsp := writeBytes_cells_diff_inSpan hdiff
  rw [hlen] at hsp
  have hslt : (s.readReg64 .rsi).slt 0#64 = false :=
    slt_false_of_toNat_lt (Nat.lt_of_le_of_lt (by omega) max_rw_count_lt_2_63)
  have hpos : (s.readReg64 .rsi).toNat > 0 := by rcases hsp with ⟨i, hi, _⟩; omega
  have hst' : (applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes (s.readReg64 .rdi) bytes) s.os (s.readReg64 .rsi))).status = .Running :=
    applySyscallResult_status_eq _ _
  have hrax' := applySyscallResult_retVal_rax s (s.mem.writeBytes (s.readReg64 .rdi) bytes) s.os (s.readReg64 .rsi)
  refine ⟨s.readReg64 .rdi, (s.readReg64 .rsi).toNat, ?_, hsp⟩
  unfold linuxSvcEffects; rw [hst', hnr, hrax']; simp [__NR_getrandom, hslt, hpos]

private theorem execSigaltstack_write_footprint (s : X86.State)
    (hnr : s.readReg64 .rax = __NR_sigaltstack)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execSigaltstack s)) :
    ∀ a, (liftHandler AsmCore.execSigaltstack s).mem.cells a ≠ s.mem.cells a →
      InWriteFootprint (linuxSvcEffects s (liftHandler AsmCore.execSigaltstack s)) a := by
  intro a hdiff
  unfold liftHandler at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execSigaltstack x86Abi (x86Args s) s.mem s.os = r at hdiff hnovt ⊢
  rw [applySyscallResult_mem] at hdiff
  have haux : ∀ r0, r0 = AsmCore.execSigaltstack x86Abi (x86Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.status = .Running ∧ r0.ret = 0#64 ∧ r0.writeRet = true ∧
      s.readReg64 .rsi ≠ 0#64 ∧ InSpan (s.readReg64 .rsi) 24 a := by
    intro r0 hr0 hd
    unfold AsmCore.execSigaltstack at hr0; dsimp only [x86Args] at hr0
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    by_cases huoss0 : (s.readReg64 .rsi == 0#64) = true
    · rw [ite_of_pos huoss0] at hr0; subst hr0; exact absurd rfl hd
    · rw [ite_of_neg huoss0] at hr0
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩
      · rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩ <;> (subst hr0; exact absurd rfl hd)
      subst hr0
      have hsp := writeBytes_cells_diff_inSpan hd
      rw [sigAltStack_toBytes_length] at hsp
      exact ⟨rfl, rfl, rfl, fun heq => huoss0 (by simp [heq]), hsp⟩
  rcases haux r hr_eq.symm hdiff with ⟨hrst, hret, hwr, hne, hsp⟩
  have hst' : (applySyscallResult s r).status = .Running := by rw [applySyscallResult_status_eq, hrst]
  have hrax' : (applySyscallResult s r).readReg64 .rax = 0#64 := by rw [applySyscallResult_readReg64_rax hwr, hret]
  have hbne : (s.readReg64 .rsi != 0#64) = true := bne_iff_ne.mpr hne
  refine ⟨s.readReg64 .rsi, 24, ?_, hsp⟩
  unfold linuxSvcEffects at hnovt ⊢
  rw [hst', hnr, hrax'] at hnovt ⊢
  simp only [__NR_sigaltstack, BitVec.toNat_ofNat, hbne, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hnovt ⊢
  by_cases ha0 : (s.readReg64 .rdi == 0#64) = true
  · rw [ite_of_pos ha0]; simp
  · rw [ite_of_neg ha0] at hnovt ⊢
    by_cases hcr : s.mem.canRead (s.readReg64 .rdi) 24 = true
    · rw [ite_of_pos hcr]; simp
    · rw [ite_of_neg hcr] at hnovt; simp at hnovt

private theorem execRtSigaction_write_footprint (s : X86.State)
    (hnr : s.readReg64 .rax = __NR_rt_sigaction)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execRtSigaction s)) :
    ∀ a, (liftHandler AsmCore.execRtSigaction s).mem.cells a ≠ s.mem.cells a →
      InWriteFootprint (linuxSvcEffects s (liftHandler AsmCore.execRtSigaction s)) a := by
  intro a hdiff
  unfold liftHandler at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execRtSigaction x86Abi (x86Args s) s.mem s.os = r at hdiff hnovt ⊢
  rw [applySyscallResult_mem] at hdiff
  have haux : ∀ r0, r0 = AsmCore.execRtSigaction x86Abi (x86Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.status = .Running ∧ r0.ret = 0#64 ∧ r0.writeRet = true ∧
      s.readReg64 .rdx ≠ 0#64 ∧ InSpan (s.readReg64 .rdx) 32 a := by
    intro r0 hr0 hd
    unfold AsmCore.execRtSigaction at hr0; dsimp only [x86Args] at hr0
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
    by_cases hold0 : (s.readReg64 .rdx == 0#64) = true
    · rw [ite_of_pos hold0] at hr0; subst hr0; exact absurd rfl hd
    · rw [ite_of_neg hold0] at hr0
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩
      · rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩ <;> (subst hr0; exact absurd rfl hd)
      subst hr0
      have hsp := writeBytes_cells_diff_inSpan hd
      rw [sigAction_toBytes_length] at hsp
      exact ⟨rfl, rfl, rfl, fun heq => hold0 (by simp [heq]), hsp⟩
  rcases haux r hr_eq.symm hdiff with ⟨hrst, hret, hwr, hne, hsp⟩
  have hst' : (applySyscallResult s r).status = .Running := by rw [applySyscallResult_status_eq, hrst]
  have hrax' : (applySyscallResult s r).readReg64 .rax = 0#64 := by rw [applySyscallResult_readReg64_rax hwr, hret]
  have hbne : (s.readReg64 .rdx != 0#64) = true := bne_iff_ne.mpr hne
  refine ⟨s.readReg64 .rdx, 32, ?_, hsp⟩
  unfold linuxSvcEffects at hnovt ⊢
  rw [hst', hnr, hrax'] at hnovt ⊢
  simp only [__NR_rt_sigaction, BitVec.toNat_ofNat, hbne, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hnovt ⊢
  by_cases ha1 : (s.readReg64 .rsi == 0#64) = true
  · rw [ite_of_pos ha1]; simp
  · rw [ite_of_neg ha1] at hnovt ⊢
    by_cases hcr : s.mem.canRead (s.readReg64 .rsi) 32 = true
    · rw [ite_of_pos hcr]; simp
    · rw [ite_of_neg hcr] at hnovt; simp at hnovt

private theorem execRtSigprocmask_write_footprint (s : X86.State)
    (hnr : s.readReg64 .rax = __NR_rt_sigprocmask)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execRtSigprocmask s)) :
    ∀ a, (liftHandler AsmCore.execRtSigprocmask s).mem.cells a ≠ s.mem.cells a →
      InWriteFootprint (linuxSvcEffects s (liftHandler AsmCore.execRtSigprocmask s)) a := by
  intro a hdiff
  unfold liftHandler at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execRtSigprocmask x86Abi (x86Args s) s.mem s.os = r at hdiff hnovt ⊢
  rw [applySyscallResult_mem] at hdiff
  cases hrst : r.status with
  | Running =>
    have haux : ∀ r0, r0 = AsmCore.execRtSigprocmask x86Abi (x86Args s) s.mem s.os →
        r0.status = .Running → r0.mem.cells a ≠ s.mem.cells a →
        r0.ret = 0#64 ∧ r0.writeRet = true ∧ s.readReg64 .rdx ≠ 0#64 ∧ InSpan (s.readReg64 .rdx) 8 a := by
      intro r0 hr0 hr0st hd
      unfold AsmCore.execRtSigprocmask at hr0; dsimp only [x86Args] at hr0
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      have hpair :
          let p :=
            if s.readReg64 .rdx == 0#64 then (s.mem, 0#64)
            else if !decide ((s.readReg64 .rdx).toNat + 8 ≤ x86Abi.userVaLimit.toNat) || !s.mem.canWrite (s.readReg64 .rdx) 8 then
              (s.mem, EFAULT_RET)
            else (s.mem.writeBytes (s.readReg64 .rdx) (leBytes64 s.os.sigMask), 0#64)
          p.1.cells a ≠ s.mem.cells a →
          p.2 = 0#64 ∧ s.readReg64 .rdx ≠ 0#64 ∧ InSpan (s.readReg64 .rdx) 8 a := by
        dsimp only
        by_cases hold0 : (s.readReg64 .rdx == 0#64) = true
        · rw [ite_of_pos hold0]; intro hne; exact absurd rfl hne
        · rw [ite_of_neg hold0]
          by_cases hbad : (!decide ((s.readReg64 .rdx).toNat + 8 ≤ x86Abi.userVaLimit.toNat) || !s.mem.canWrite (s.readReg64 .rdx) 8) = true
          · rw [ite_of_pos hbad]; intro hne; exact absurd rfl hne
          · rw [ite_of_neg hbad]; intro hne
            have hsp := writeBytes_cells_diff_inSpan hne
            rw [leBytes64_length] at hsp
            exact ⟨rfl, fun heq => hold0 (by simp [heq]), hsp⟩
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; exact absurd rfl hd
      rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩
      · subst hr0; rcases hpair hd with ⟨hret, hne, hsp⟩; exact ⟨hret, rfl, hne, hsp⟩
      · rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩
        · rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩; · subst hr0; cases hr0st
          rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩
          · subst hr0; rcases hpair hd with ⟨hret, hne, hsp⟩; exact ⟨hret, rfl, hne, hsp⟩
          · subst hr0; cases hr0st
        · subst hr0; cases hr0st
    rcases haux r hr_eq.symm hrst hdiff with ⟨hret, hwr, hne, hsp⟩
    have hst' : (applySyscallResult s r).status = .Running := by rw [applySyscallResult_status_eq, hrst]
    have hrax' : (applySyscallResult s r).readReg64 .rax = 0#64 := by rw [applySyscallResult_readReg64_rax hwr, hret]
    have hbne : (s.readReg64 .rdx != 0#64) = true := bne_iff_ne.mpr hne
    refine ⟨s.readReg64 .rdx, 8, ?_, hsp⟩
    unfold linuxSvcEffects at hnovt ⊢
    rw [hst', hnr, hrax'] at hnovt ⊢
    simp only [__NR_rt_sigprocmask, BitVec.toNat_ofNat, hbne, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hnovt ⊢
    by_cases ha1 : (s.readReg64 .rsi == 0#64) = true
    · rw [ite_of_pos ha1]; simp
    · rw [ite_of_neg ha1] at hnovt ⊢
      by_cases hcr : s.mem.canRead (s.readReg64 .rsi) 8 = true
      · rw [ite_of_pos hcr]; simp
      · rw [ite_of_neg hcr] at hnovt; simp at hnovt
  | _ =>
    have hst' : (applySyscallResult s r).status = r.status := applySyscallResult_status_eq _ _
    rw [hrst] at hst'
    unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_rt_sigprocmask] at hnovt

/-! ## 6. `Syscall.standard` Case Dispatch & Universal Non-VM Write-Footprint Completeness -/

/-- Inductive view of every entry in `X86.Syscall.standardTable` (69 modeled syscalls + unmodeled).
    Syscalls hitting the sound wildcard fallback in `linuxSvcEffects` are grouped under
    `.varTimeOnly`. -/
private inductive StdCase (s s' : X86.State) : Prop
  | read             (hnr : s.readReg64 .rax = __NR_read)             (h : execReadRel s s')
  | write            (hnr : s.readReg64 .rax = __NR_write)            (h : s' = liftHandler AsmCore.execWrite s)
  | exit             (hnr : s.readReg64 .rax = __NR_exit)             (h : s' = liftHandler AsmCore.execExit s)
  | exitGroup        (hnr : s.readReg64 .rax = __NR_exit_group)       (h : s' = liftHandler AsmCore.execExit s)
  | open_            (hnr : s.readReg64 .rax = __NR_open)             (h : s' = liftHandler execOpen s)
  | openat           (hnr : s.readReg64 .rax = __NR_openat)           (h : s' = liftHandler AsmCore.execOpenat s)
  | close            (hnr : s.readReg64 .rax = __NR_close)            (h : s' = liftHandler AsmCore.execClose s)
  | stat             (hnr : s.readReg64 .rax = __NR_stat)             (h : s' = liftHandler execStat s)
  | fstat            (hnr : s.readReg64 .rax = __NR_fstat)            (h : s' = liftHandler AsmCore.execFstat s)
  | lstat            (hnr : s.readReg64 .rax = __NR_lstat)            (h : s' = liftHandler execLstat s)
  | newfstatat       (hnr : s.readReg64 .rax = __NR_newfstatat)       (h : s' = liftHandler execNewfstatat s)
  | lseek            (hnr : s.readReg64 .rax = __NR_lseek)            (h : s' = liftHandler AsmCore.execLseek s)
  | pread64          (hnr : s.readReg64 .rax = __NR_pread64)          (h : liftRel AsmCore.execPread64Rel s s')
  | readv            (hnr : s.readReg64 .rax = __NR_readv)            (h : s' = liftHandler AsmCore.execReadv s)
  | writev           (hnr : s.readReg64 .rax = __NR_writev)           (h : s' = liftHandler AsmCore.execWritev s)
  | fcntl            (hnr : s.readReg64 .rax = __NR_fcntl)            (h : s' = liftHandler AsmCore.execFcntl s)
  | ioctl            (hnr : s.readReg64 .rax = __NR_ioctl)            (h : s' = liftHandler AsmCore.execIoctl s)
  | poll             (hnr : s.readReg64 .rax = __NR_poll)             (h : s' = liftHandler execPoll s)
  | ppoll            (hnr : s.readReg64 .rax = __NR_ppoll)            (h : liftRel AsmCore.execPpollRel s s')
  | brk              (hnr : s.readReg64 .rax = __NR_brk)              (h : s' = liftHandler AsmCore.execBrk s)
  | mmap             (hnr : s.readReg64 .rax = __NR_mmap)             (h : execMmapRel s s')
  | munmap           (hnr : s.readReg64 .rax = __NR_munmap)           (h : s' = liftHandler AsmCore.execMunmap s)
  | mprotect         (hnr : s.readReg64 .rax = __NR_mprotect)         (h : s' = liftHandler AsmCore.execMprotect s)
  | mremap           (hnr : s.readReg64 .rax = __NR_mremap)           (h : execMremapRel s s')
  | madvise          (hnr : s.readReg64 .rax = __NR_madvise)          (h : execMadviseRel s s')
  | rtSigaction      (hnr : s.readReg64 .rax = __NR_rt_sigaction)     (h : s' = liftHandler AsmCore.execRtSigaction s)
  | rtSigprocmask    (hnr : s.readReg64 .rax = __NR_rt_sigprocmask)   (h : s' = liftHandler AsmCore.execRtSigprocmask s)
  | sigaltstack      (hnr : s.readReg64 .rax = __NR_sigaltstack)      (h : s' = liftHandler AsmCore.execSigaltstack s)
  | tkill            (hnr : s.readReg64 .rax = __NR_tkill)            (h : s' = liftHandler AsmCore.execTkill s)
  | tgkill           (hnr : s.readReg64 .rax = __NR_tgkill)           (h : s' = liftHandler AsmCore.execTgkill s)
  | clockGettime     (hnr : s.readReg64 .rax = __NR_clock_gettime)    (h : execClockGettimeRel s s')
  | getrandom        (hnr : s.readReg64 .rax = __NR_getrandom)        (h : execGetrandomRel s s')
  | archPrctl        (hnr : s.readReg64 .rax = __NR_arch_prctl)       (h : s' = execArchPrctl s)
  | getpid           (hnr : s.readReg64 .rax = __NR_getpid)           (h : s' = liftHandler AsmCore.execGetpid s)
  | gettid           (hnr : s.readReg64 .rax = __NR_gettid)           (h : s' = liftHandler AsmCore.execGetpid s)
  | setTidAddress    (hnr : s.readReg64 .rax = __NR_set_tid_address)  (h : s' = liftHandler AsmCore.execSetTidAddress s)
  | futex            (hnr : s.readReg64 .rax = __NR_futex)            (h : s' = liftHandler AsmCore.execFutex s)
  | schedGetaffinity (hnr : s.readReg64 .rax = __NR_sched_getaffinity) (h : execSchedGetaffinityRel s s')
  | schedYield       (hnr : s.readReg64 .rax = __NR_sched_yield)      (h : s' = liftHandler AsmCore.execSchedYield s)
  | varTimeOnly      (hvt : X86.Effect.varTime ∈ linuxSvcEffects s s')
  | unmodeled        (hfind : Syscall.standardTable.find? (·.1 == s.readReg64 .rax) = none)
                     (h : s' = s.setStatus (.Exception "unmodeled syscall"))

private theorem varTime_mem_of_wildcard {s s' : X86.State} {nr : BitVec 64}
    (hnr : s.readReg64 .rax = nr)
    (hother : nr.toNat ∉ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 24,
      25, 28, 39, 60, 72, 131, 158, 186, 200, 202, 204, 218, 228, 231, 234, 257, 262, 271, 318] : List Nat)) :
    X86.Effect.varTime ∈ linuxSvcEffects s s' := by
  unfold linuxSvcEffects
  rw [hnr]
  cases s'.status with
  | Running =>
    dsimp only
    split <;> (
      try dsimp only
      first
      | exact List.mem_cons_self
      | (split <;> (try dsimp only) <;> exact List.mem_cons_self)
      | (exfalso; apply hother; simp_all))
  | Exited _ | Signaled _ =>
    dsimp only
    split <;> (
      try dsimp only
      first
      | exact List.mem_cons_self
      | (exfalso; apply hother; simp_all))
  | _ => simp

private theorem standard_to_case {s s' : X86.State} (hstd : Syscall.standard s s') :
    StdCase s s' := by
  unfold Syscall.standard Syscall.dispatch at hstd
  cases hfind : Syscall.standardTable.find? (·.1 == s.readReg64 .rax) with
  | none => rw [hfind] at hstd; exact .unmodeled hfind hstd
  | some p =>
    rcases p with ⟨nr, rel⟩
    rw [hfind] at hstd
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    dsimp only at hbeq
    have hnr : s.readReg64 .rax = nr := (beq_iff_eq.mp hbeq).symm
    simp only [Syscall.standardTable, List.mem_append] at hmem
    rcases hmem with
      ((((((((hmem | hmem) | hmem) | hmem) | hmem) | hmem) | hmem) | hmem) | hmem) | hmem
    · -- stdioTable
      simp only [Syscall.stdioTable, liftTable, AsmCore.Syscall.stdioTable, x86StdioNrs,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .read hnr hstd
      · exact .write hnr hstd
      · exact .readv hnr hstd
      · exact .writev hnr hstd
      · exact .exit hnr hstd
      · exact .exitGroup hnr hstd
    · -- fileIoOnlyTable
      simp only [Syscall.fileIoOnlyTable, liftTable, AsmCore.Syscall.fileIoOnlyTable, x86FileIoNrs,
        List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with hmem | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases hmem with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .fcntl hnr hstd
        · exact .ioctl hnr hstd
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .openat hnr hstd
        · exact .close hnr hstd
        · exact .lseek hnr hstd
        · exact .pread64 hnr hstd
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .newfstatat hnr hstd
        · exact .fstat hnr hstd
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
        · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
      · exact .open_ hnr hstd
      · exact .stat hnr hstd
      · exact .lstat hnr hstd
    · -- pollTable
      simp only [Syscall.pollTable, liftTable, AsmCore.Syscall.pollTable, x86PollNrs,
        List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .ppoll hnr hstd
      · exact .poll hnr hstd
    · -- eventpollTable
      simp only [Syscall.eventpollTable, liftTable, AsmCore.Syscall.eventpollTable, x86EventpollNrs,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
    · -- allocTable
      simp only [Syscall.allocTable, liftTable, AsmCore.Syscall.allocTable, x86AllocNrs,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .brk hnr hstd
      · exact .munmap hnr hstd
      · exact .mremap hnr hstd
      · exact .mmap hnr hstd
      · exact .mprotect hnr hstd
      · exact .madvise hnr hstd
    · -- signalsTable
      simp only [Syscall.signalsTable, liftTable, AsmCore.Syscall.signalsTable, x86SignalsNrs,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .tkill hnr hstd
      · exact .tgkill hnr hstd
      · exact .sigaltstack hnr hstd
      · exact .rtSigaction hnr hstd
      · exact .rtSigprocmask hnr hstd
    · -- timeTable
      simp only [Syscall.timeTable, liftTable, AsmCore.Syscall.timeTable, x86TimeNrs,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact .clockGettime hnr hstd
    · -- randomTable
      simp only [Syscall.randomTable, liftTable, AsmCore.Syscall.randomTable, x86RandomNrs,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact .getrandom hnr hstd
    · -- miscTable
      simp only [Syscall.miscTable, liftTable, AsmCore.Syscall.miscTable, x86MiscNrs,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .archPrctl hnr hstd
      · exact .setTidAddress hnr hstd
      · exact .futex hnr hstd
      · exact .schedGetaffinity hnr hstd
      · exact .schedYield hnr hstd
      · exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))
      · exact .getpid hnr hstd
      · exact .gettid hnr hstd
    · -- netTable
      simp only [Syscall.netTable, liftTable, AsmCore.Syscall.netTable, x86NetNrs,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact .varTimeOnly (varTime_mem_of_wildcard hnr (by decide))

private theorem standard_of_find? {s s' : X86.State} {nr : BitVec 64} {rel : Syscall.SyscallRel}
    (hnr : s.readReg64 .rax = nr)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, rel))
    (hrel : rel s s') : Syscall.standard s s' := by
  unfold Syscall.standard Syscall.dispatch
  rw [hnr, hfind]; exact hrel

/-- **Non-VM Write-Footprint Completeness** for `X86.linuxSvcEffects` vs `X86.Syscall.standard`:
    across ALL 32 non-VM modeled syscalls plus all unmodeled numbers, whenever `linuxSvcEffects`
    is `.varTime`-free (`(ctTrace? _).isSome = true`), every modified memory cell lies inside some
    `Effect.memWrite ea n ∈ linuxSvcEffects s s'`. -/
theorem syscall_standard_nonVm_write_footprint {s s' : X86.State}
    (hrun : s.status = .Running)
    (hstd : Syscall.standard s s')
    (hnonVm : isVmSyscall (s.readReg64 .rax) = false)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true) :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  have hnovt : X86.Effect.varTime ∉ linuxSvcEffects s s' :=
    (ctTrace?_isSome_iff_not_mem_varTime _).mp hct
  cases standard_to_case hstd with
  | read hnr h => exact execReadRel_write_footprint hnr hnovt h
  | write _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execWrite_mem_eq _ _ _)) hd
  | exit _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd rfl hd
  | exitGroup _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd rfl hd
  | open_ _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execOpenat_mem_eq _ _ _)) hd
  | openat _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execOpenat_mem_eq _ _ _)) hd
  | close _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execClose_mem_eq _ _ _)) hd
  | stat hnr h =>
    subst h; intro a hd
    have hmem := applySyscallResult_mem s (execStat x86Abi (x86Args s) s.mem s.os)
    rw [liftHandler, hmem] at hd
    rcases execNewfstatat_write_props _ s.mem s.os a _ rfl hd with ⟨hrst, hret, hwr, hsp⟩
    have hst' : (liftHandler execStat s).status = .Running := by
      unfold liftHandler execStat; rw [applySyscallResult_status_eq, hrst]
    have hrax' : (liftHandler execStat s).readReg64 .rax = 0#64 := by
      unfold liftHandler execStat; rw [applySyscallResult_readReg64_rax hwr, hret]
    refine ⟨s.readReg64 .rsi, 144, ?_, hsp⟩
    unfold linuxSvcEffects at hnovt ⊢; rw [hst', hnr, hrax'] at hnovt ⊢
    cases hcs : readLogicalCStringAux s.mem (s.readReg64 .rdi) 4096 [] with
    | none => simp [__NR_stat, hcs] at hnovt
    | some path => simp [__NR_stat, hcs]
  | fstat hnr h =>
    subst h; intro a hd
    rw [liftHandler, applySyscallResult_mem] at hd
    rcases execFstat_write_props (x86Args s) s.mem s.os a _ rfl hd with ⟨hrst, hret, hwr, hsp⟩
    have hst' : (liftHandler AsmCore.execFstat s).status = .Running := by rw [liftHandler, applySyscallResult_status_eq, hrst]
    have hrax' : (liftHandler AsmCore.execFstat s).readReg64 .rax = 0#64 := by rw [liftHandler, applySyscallResult_readReg64_rax hwr, hret]
    refine ⟨s.readReg64 .rsi, 144, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hrax']; simp [__NR_fstat]
  | lstat hnr h =>
    subst h; intro a hd
    rw [liftHandler, applySyscallResult_mem] at hd
    rcases execNewfstatat_write_props _ s.mem s.os a _ rfl hd with ⟨hrst, hret, hwr, hsp⟩
    have hst' : (liftHandler execLstat s).status = .Running := by
      unfold liftHandler execLstat; rw [applySyscallResult_status_eq, hrst]
    have hrax' : (liftHandler execLstat s).readReg64 .rax = 0#64 := by
      unfold liftHandler execLstat; rw [applySyscallResult_readReg64_rax hwr, hret]
    refine ⟨s.readReg64 .rsi, 144, ?_, hsp⟩
    unfold linuxSvcEffects at hnovt ⊢; rw [hst', hnr, hrax'] at hnovt ⊢
    cases hcs : readLogicalCStringAux s.mem (s.readReg64 .rdi) 4096 [] with
    | none => simp [__NR_lstat, hcs] at hnovt
    | some path => simp [__NR_lstat, hcs]
  | newfstatat hnr h =>
    subst h; intro a hd
    rw [liftHandler, applySyscallResult_mem] at hd
    rcases execNewfstatat_write_props (x86Args s) s.mem s.os a _ rfl hd with ⟨hrst, hret, hwr, hsp⟩
    have hst' : (liftHandler execNewfstatat s).status = .Running := by rw [liftHandler, applySyscallResult_status_eq, hrst]
    have hrax' : (liftHandler execNewfstatat s).readReg64 .rax = 0#64 := by rw [liftHandler, applySyscallResult_readReg64_rax hwr, hret]
    refine ⟨s.readReg64 .rdx, 144, ?_, hsp⟩
    unfold linuxSvcEffects at hnovt ⊢; rw [hst', hnr, hrax'] at hnovt ⊢
    by_cases hnull : (s.readReg64 .rsi == 0#64 && (s.readReg32 .r10 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) = true
    · simp [__NR_newfstatat, hnull]
    · have hnullf := Bool.eq_false_iff.mpr hnull
      cases hcs : readLogicalCStringAux s.mem (s.readReg64 .rsi) 4096 [] with
      | none => simp [__NR_newfstatat, hnullf, hcs] at hnovt
      | some path => simp [__NR_newfstatat, hnullf, hcs]
  | lseek _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execLseek_mem_eq _ _ _)) hd
  | pread64 hnr h => exact execPread64Rel_write_footprint hnr h
  | readv hnr h => subst h; exact execReadv_write_footprint s hnr hnovt
  | writev _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execWritev_mem_eq _ _ _)) hd
  | fcntl _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execFcntl_mem_eq _ _ _)) hd
  | ioctl hnr h => subst h; exact execIoctl_write_footprint s hnr
  | poll hnr h => subst h; exact execPoll_write_footprint s hnr
  | ppoll hnr h => exact execPpollRel_write_footprint hnr h
  | brk hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_brk] at hnonVm
  | mmap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_mmap] at hnonVm
  | munmap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_munmap] at hnonVm
  | mprotect hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_mprotect] at hnonVm
  | mremap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_mremap] at hnonVm
  | madvise hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_madvise] at hnonVm
  | rtSigaction hnr h => subst h; exact execRtSigaction_write_footprint s hnr hnovt
  | rtSigprocmask hnr h => subst h; exact execRtSigprocmask_write_footprint s hnr hnovt
  | sigaltstack hnr h => subst h; exact execSigaltstack_write_footprint s hnr hnovt
  | tkill _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execTkill_mem_eq _ _ _)) hd
  | tgkill _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execTgkill_mem_eq _ _ _)) hd
  | clockGettime hnr h => exact execClockGettimeRel_write_footprint hnr h
  | getrandom hnr h => exact execGetrandomRel_write_footprint hnr h
  | archPrctl hnr h => subst h; exact execArchPrctl_write_footprint s hrun hnr
  | getpid _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd rfl hd
  | gettid _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd rfl hd
  | setTidAddress _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd rfl hd
  | futex _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd (congrArg (fun m => m.cells a) (execFutex_mem_eq _ _ _)) hd
  | schedGetaffinity hnr h => exact execSchedGetaffinityRel_write_footprint hnr h
  | schedYield _ h => subst h; intro a hd; rw [liftHandler, applySyscallResult_mem] at hd; exact absurd rfl hd
  | varTimeOnly hvt => exact absurd hvt hnovt
  | unmodeled _ h => subst h; intro a hd; exact absurd rfl hd

/-- Clobbering `RCX` and `R11` on `SYSCALL` return (`evalSvcRel`) leaves `X86.linuxSvcEffects`
    unchanged, because `linuxSvcEffects` inspects only `s'.status`, `s'.readReg64 .rax`, and
    `s'.mem`. -/
theorem linuxSvcEffects_writeReg64_rcx_r11 (s s' : X86.State) (rcx' r11' : BitVec 64) :
    linuxSvcEffects s ((s'.writeReg64 .rcx rcx').writeReg64 .r11 r11') =
      linuxSvcEffects s s' := by
  unfold linuxSvcEffects
  simp [CpuState.writeReg64, CpuState.readReg64, RegFile.get, RegFile.set]

/-- `evalSvcRel` / `wrapSvcState` corollary lifting non-VM write-footprint completeness to
    `Step.exec_svc` under `X86.Syscall.standard` (including Linux x86-64 `RCX`/`R11` havoc). -/
theorem evalSvcRel_standard_nonVm_write_footprint {s s' : X86.State}
    (hrun : s.status = .Running)
    (heval : evalSvcRel Syscall.standard s s')
    (hnonVm : isVmSyscall (s.readReg64 .rax) = false)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true) :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  rcases heval with ⟨sRaw, rcx', r11', hstd, rfl⟩
  rw [linuxSvcEffects_writeReg64_rcx_r11, linuxSvcEffects_wrapSvcState] at hct ⊢
  intro a hdiff
  apply syscall_standard_nonVm_write_footprint hrun hstd hnonVm hct a
  intro hcell; apply hdiff
  dsimp only [CpuState.writeReg64, wrapSvcState]
  cases hc : s.mem.cells a with
  | none => simp [hc, hcell]
  | some c =>
    rcases c with ⟨pv, b⟩
    cases pv with
    | none => simp [hc, hcell]
    | some p =>
      rcases p with ⟨perm, vm⟩
      by_cases hf : perm.frozen = true
      · simp [hf]
      · simp [hf, ← hc, hcell]

/-- Unconditional write-footprint witness for `rt_sigprocmask` (`14`) on the `.Signaled` path
    (where `linuxSvcEffects` emits `.varTime` + optional `.memWrite oldset 8` when `oldset ≠ 0`
    and `ret == 0#64`). -/
theorem execRtSigprocmask_signaled_write_footprint (s : X86.State)
    (hnr : s.readReg64 .rax = __NR_rt_sigprocmask)
    (hsig : (liftHandler AsmCore.execRtSigprocmask s).status = .Signaled 6#7) :
    ∀ a, (liftHandler AsmCore.execRtSigprocmask s).mem.cells a ≠ s.mem.cells a →
      InWriteFootprint (linuxSvcEffects s (liftHandler AsmCore.execRtSigprocmask s)) a := by
  intro a hdiff
  have haux : ∀ r0, r0 = AsmCore.execRtSigprocmask x86Abi (x86Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.writeRet = true ∧ r0.ret = 0#64 ∧
      (x86Args s).a2 ≠ 0#64 ∧ InSpan (x86Args s).a2 8 a := by
    intro r0 hr0 hcell
    unfold AsmCore.execRtSigprocmask at hr0; dsimp only at hr0
    by_cases h1 : ((x86Args s).a2 == 0#64) = true
    · simp only [h1, ↓reduceIte] at hr0
      repeat (first | (subst hr0; exact absurd rfl hcell) |
        (rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩))
    · have h1f := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hr0
      by_cases h2 : (!decide ((x86Args s).a2.toNat + 8 ≤ x86Abi.userVaLimit.toNat) || !s.mem.canWrite (x86Args s).a2 8) = true
      · simp only [h2, ↓reduceIte] at hr0
        repeat (first | (subst hr0; exact absurd rfl hcell) |
          (rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩))
      · have h2f := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hr0
        have hne : (x86Args s).a2 ≠ 0#64 := fun hz => h1 (by simp [hz])
        repeat (first
          | (subst hr0; exact absurd rfl hcell)
          | (subst hr0; exact ⟨rfl, rfl, hne, by simpa [leBytes64] using writeBytes_cells_diff_inSpan hcell⟩)
          | (rcases eq_ite_cases hr0 with ⟨_, hr0⟩ | ⟨_, hr0⟩))
  have hcell : (AsmCore.execRtSigprocmask x86Abi (x86Args s) s.mem s.os).mem.cells a ≠ s.mem.cells a := by
    simpa [liftHandler, applySyscallResult_mem] using hdiff
  rcases haux _ rfl hcell with ⟨hwr, hret, hne, hsp⟩
  have hrax' : (liftHandler AsmCore.execRtSigprocmask s).readReg64 .rax = 0#64 := by
    rw [liftHandler, applySyscallResult_readReg64_rax hwr, hret]
  refine ⟨s.readReg64 .rdx, 8, ?_, hsp⟩
  unfold linuxSvcEffects; rw [hsig, hnr, hrax']
  have hneb : (s.readReg64 .rdx != 0#64) = true := bne_iff_ne.mpr hne
  simp [__NR_rt_sigprocmask, hneb]

/-! ## 7. VM Syscall `.svcObs` Completeness & `mprotect` `read8` Preservation -/

/-- Exact `.svcObs` event emitted for each of the 6 x86-64 VM syscalls (with unused `r8` masked
    on anonymous `mmap` and non-`MREMAP_FIXED` `mremap`). -/
def VmSvcObsExact (s s' : X86.State) : Prop :=
  let nr := s.readReg64 .rax
  let a0 := s.readReg64 .rdi
  let a1 := s.readReg64 .rsi
  let a2 := s.readReg64 .rdx
  let a3 := s.readReg64 .r10
  let a4 := s.readReg64 .r8
  let a5 := s.readReg64 .r9
  let ret := s'.readReg64 .rax
  (nr = __NR_brk      → linuxSvcEffects s s' = [.svcObs __NR_brk [a0, ret]]) ∧
  (nr = __NR_munmap   → linuxSvcEffects s s' = [.svcObs __NR_munmap [a0, a1, ret]]) ∧
  (nr = __NR_mremap   → linuxSvcEffects s s' =
      [.svcObs __NR_mremap [a0, a1, a2, a3, if (a3 &&& 2#64) != 0#64 then a4 else 0#64, ret]]) ∧
  (nr = __NR_mmap     → linuxSvcEffects s s' =
      [.svcObs __NR_mmap [a0, a1, a2, a3, if (a3 &&& 0x20#64) == 0#64 then a4 else 0#64, a5, ret]]) ∧
  (nr = __NR_mprotect → linuxSvcEffects s s' = [.svcObs __NR_mprotect [a0, a1, a2, ret]]) ∧
  (nr = __NR_madvise  → linuxSvcEffects s s' = [.svcObs __NR_madvise [a0, a1, a2, ret]])

private theorem setPermNonFrozen_read8 (m : X86.Memory) (base : BitVec 64) (len : Nat)
    (p : Perm) (a : BitVec 64) : (m.setPermNonFrozen base len p).read8 a = m.read8 a := by
  unfold AsmCore.Mem.setPermNonFrozen AsmCore.Mem.read8; dsimp only
  by_cases h : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · rw [ite_of_pos h]
  · rw [ite_of_neg h]

/-- `mprotect` (`__NR_mprotect = 10`) preserves every byte value (`read8`) across memory. -/
theorem execMprotect_preserves_read8 (s : X86.State) (a : BitVec 64) :
    (liftHandler AsmCore.execMprotect s).mem.read8 a = s.mem.read8 a := by
  rw [liftHandler, applySyscallResult_mem]
  have haux : ∀ r, r = AsmCore.execMprotect x86Abi (x86Args s) s.mem s.os → r.mem.read8 a = s.mem.read8 a := by
    intro r hr
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped at hr; dsimp only at hr
    repeat (first | (subst hr; rfl) | (subst hr; exact setPermNonFrozen_read8 _ _ _ _ _) |
      (rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩))
  exact haux _ rfl

/-- **VM Syscall `.svcObs` Completeness:** for all 6 modeled x86-64 VM syscalls (`brk`, `mmap`,
    `munmap`, `mprotect`, `mremap`, `madvise`), whenever `linuxSvcEffects` is `.varTime`-free,
    `s'` is `.Running` and `linuxSvcEffects s s'` equals the exact `.svcObs` event. -/
theorem syscall_standard_vm_svcObs {s s' : X86.State}
    (hvm : isVmSyscall (s.readReg64 .rax) = true)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true) :
    s'.status = .Running ∧ VmSvcObsExact s s' := by
  have hnovt : X86.Effect.varTime ∉ linuxSvcEffects s s' :=
    (ctTrace?_isSome_iff_not_mem_varTime _).mp hct
  have hnot_exit : s.readReg64 .rax ≠ 60#64 ∧ s.readReg64 .rax ≠ 231#64 := by
    simp only [isVmSyscall, __NR_brk, __NR_mmap, __NR_munmap, __NR_mprotect, __NR_mremap,
      __NR_madvise, Bool.or_eq_true, beq_iff_eq] at hvm
    rcases hvm with (((((h | h) | h) | h) | h) | h) <;> rw [h] <;> decide
  have hnot_sig : s.readReg64 .rax ≠ 200#64 ∧ s.readReg64 .rax ≠ 234#64 := by
    simp only [isVmSyscall, __NR_brk, __NR_mmap, __NR_munmap, __NR_mprotect, __NR_mremap,
      __NR_madvise, Bool.or_eq_true, beq_iff_eq] at hvm
    rcases hvm with (((((h | h) | h) | h) | h) | h) <;> rw [h] <;> decide
  have hst' : s'.status = .Running := by
    unfold linuxSvcEffects at hnovt
    cases hst : s'.status with
    | Running => rfl
    | Exited _ =>
      rw [hst] at hnovt; dsimp only at hnovt
      split at hnovt
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using ‹_›)) hnot_exit.1
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using ‹_›)) hnot_exit.2
      · simp at hnovt
    | Signaled _ =>
      rw [hst] at hnovt; dsimp only at hnovt
      split at hnovt
      · simp at hnovt
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using ‹_›)) hnot_sig.1
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using ‹_›)) hnot_sig.2
      · simp at hnovt
    | Halted | Panicked | OutOfMemory | Exception _ => rw [hst] at hnovt; simp at hnovt
  refine ⟨hst', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hnr; unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_brk]
  · intro hnr; unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_munmap]
  · intro hnr; unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_mremap]
  · intro hnr; unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_mmap]
  · intro hnr; unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_mprotect]
  · intro hnr; unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_madvise]

/-! ## 8. Non-VM Read-Footprint Completeness -/

private theorem execRead_read_indep (args : SyscallArgs) {m₁ m₂ : X86.Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState) :
    let r₁ := AsmCore.execRead x86Abi args m₁ os
    let r₂ := AsmCore.execRead x86Abi args m₂ os
    SameResultNonMem r₁ r₂ ∧ SameMemPerms r₁.mem r₂.mem := by
  have haux : ∀ r₁ r₂,
      r₁ = AsmCore.execRead x86Abi args m₁ os → r₂ = AsmCore.execRead x86Abi args m₂ os →
      SameResultNonMem r₁ r₂ ∧ SameMemPerms r₁.mem r₂.mem := by
    intro r₁ r₂ hr₁ hr₂
    unfold AsmCore.execRead at hr₁ hr₂; dsimp only at hr₁ hr₂
    have hcw : ∀ a n, m₁.canWrite a n = m₂.canWrite a n := fun a n => canWrite_eq_of_samePerms hp a n
    cases hlk : os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ => rw [hlk] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
    | trap _ => rw [hlk] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_trap rfl, hp⟩
    | ok p =>
      rcases p with ⟨fd, desc⟩; rw [hlk] at hr₁ hr₂; dsimp only at hr₁ hr₂
      by_cases hopath : (desc.kind == .oPath) = true
      · rw [ite_of_pos hopath] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
      · rw [ite_of_neg hopath] at hr₁ hr₂
        by_cases hdir : (desc.kind == .localDir) = true
        · rw [ite_of_pos hdir] at hr₁ hr₂
          by_cases hcr : (!desc.accMode.canRead) = true
          · rw [ite_of_pos hcr] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
          · rw [ite_of_neg hcr] at hr₁ hr₂
            by_cases hv : decide (args.a1.toNat + args.a2.toNat > x86Abi.userVaLimit.toNat) = true
            · rw [ite_of_pos hv] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
            · rw [ite_of_neg hv] at hr₁ hr₂
              by_cases hl : decide (desc.offset + args.a2.toNat > MAX_LFS_FILESIZE) = true
              · rw [ite_of_pos hl] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
              · rw [ite_of_neg hl] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
        · rw [ite_of_neg hdir] at hr₁ hr₂
          by_cases hk : (!(desc.kind == .localFile || desc.kind == .memfd || desc.kind == .stdio)) = true
          · rw [ite_of_pos hk] at hr₁ hr₂
            cases hdk : desc.kind with
            | eventfd efd =>
              rw [hdk] at hr₁ hr₂
              unfold AsmCore.execEventfdRead at hr₁ hr₂; dsimp only at hr₁ hr₂
              rw [hcw args.a1 8] at hr₁
              by_cases hcr : (!desc.accMode.canRead) = true
              · rw [ite_of_pos hcr] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
              · rw [ite_of_neg hcr] at hr₁ hr₂
                by_cases hv : decide (args.a1.toNat + args.a2.toNat > x86Abi.userVaLimit.toNat) = true
                · rw [ite_of_pos hv] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                · rw [ite_of_neg hv] at hr₁ hr₂
                  by_cases hlt8 : decide (args.a2.toNat < 8) = true
                  · rw [ite_of_pos hlt8] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                  · rw [ite_of_neg hlt8] at hr₁ hr₂
                    by_cases hz : (efd.count == 0#64) = true
                    · rw [ite_of_pos hz] at hr₁ hr₂
                      by_cases hnb : desc.nonblock = true
                      · rw [ite_of_pos hnb] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                      · rw [ite_of_neg hnb] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_trap rfl, hp⟩
                    · rw [ite_of_neg hz] at hr₁ hr₂
                      by_cases hcw8 : m₂.canWrite args.a1 8 = true
                      · rw [ite_of_pos hcw8] at hr₁ hr₂; subst hr₁ hr₂
                        exact ⟨sameResultNonMem_retVal rfl rfl, writeBytes_samePerms hp _ _⟩
                      · rw [ite_of_neg hcw8] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_trap rfl, hp⟩
            | epoll _ => rw [hdk] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
            | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | pipeEnd _ _ | custom _ =>
              rw [hdk] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_trap rfl, hp⟩
          · rw [ite_of_neg hk] at hr₁ hr₂
            by_cases hcr : (!desc.accMode.canRead) = true
            · rw [ite_of_pos hcr] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
            · rw [ite_of_neg hcr] at hr₁ hr₂
              by_cases hv : decide (args.a1.toNat + args.a2.toNat > x86Abi.userVaLimit.toNat) = true
              · rw [ite_of_pos hv] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
              · rw [ite_of_neg hv] at hr₁ hr₂
                have hcopy : ∀ (chunk : List (BitVec 8)) (os1 : LinuxOsState),
                    r₁ = (if m₁.canWrite args.a1 chunk.length = true then
                      SyscallResult.retVal (m₁.writeBytes args.a1 chunk) os1 (BitVec.ofNat 64 chunk.length)
                    else if (!m₁.canWrite args.a1 1) = true then SyscallResult.retVal m₁ os EFAULT_RET
                    else SyscallResult.trap m₁ os "unmodeled partial-fault short read") →
                    r₂ = (if m₂.canWrite args.a1 chunk.length = true then
                      SyscallResult.retVal (m₂.writeBytes args.a1 chunk) os1 (BitVec.ofNat 64 chunk.length)
                    else if (!m₂.canWrite args.a1 1) = true then SyscallResult.retVal m₂ os EFAULT_RET
                    else SyscallResult.trap m₂ os "unmodeled partial-fault short read") →
                    SameResultNonMem r₁ r₂ ∧ SameMemPerms r₁.mem r₂.mem := by
                  intro chunk os1 h1 h2
                  rw [hcw args.a1 chunk.length, hcw args.a1 1] at h1
                  by_cases hcw1 : m₂.canWrite args.a1 chunk.length = true
                  · rw [ite_of_pos hcw1] at h1 h2; subst h1 h2
                    exact ⟨sameResultNonMem_retVal rfl rfl, writeBytes_samePerms hp _ _⟩
                  · rw [ite_of_neg hcw1] at h1 h2
                    by_cases hcw2 : (!m₂.canWrite args.a1 1) = true
                    · rw [ite_of_pos hcw2] at h1 h2; subst h1 h2; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                    · rw [ite_of_neg hcw2] at h1 h2; subst h1 h2; exact ⟨sameResultNonMem_trap rfl, hp⟩
                by_cases hstd : (desc.kind == .stdio) = true
                · rw [ite_of_pos hstd] at hr₁ hr₂
                  by_cases hemp : ((os.fs.stdin.drop os.fs.stdinPos).isEmpty &&
                      decide (min args.a2.toNat MAX_RW_COUNT > 0)) = true
                  · rw [ite_of_pos hemp] at hr₁ hr₂
                    cases hq : os.fs.stdinQueue with
                    | cons _ _ => rw [hq] at hr₁ hr₂; exact hcopy _ _ hr₁ hr₂
                    | nil =>
                      rw [hq] at hr₁ hr₂; dsimp only at hr₁ hr₂; rw [hcw args.a1 0] at hr₁
                      by_cases hcw0 : m₂.canWrite args.a1 0 = true
                      · rw [ite_of_pos hcw0] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                      · rw [ite_of_neg hcw0] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                  · rw [ite_of_neg hemp] at hr₁ hr₂; exact hcopy _ _ hr₁ hr₂
                · rw [ite_of_neg hstd] at hr₁ hr₂
                  by_cases hl : decide (desc.offset + args.a2.toNat > MAX_LFS_FILESIZE) = true
                  · rw [ite_of_pos hl] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                  · rw [ite_of_neg hl] at hr₁ hr₂
                    rcases eq_ite_cases hr₁ with ⟨hop, hr₁⟩ | ⟨hop, hr₁⟩
                    · rw [ite_of_pos hop] at hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_trap rfl, hp⟩
                    · rw [ite_of_neg hop] at hr₂; exact hcopy _ _ hr₁ hr₂
  exact haux _ _ rfl rfl

private theorem execIovLoop_read_indep (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) {m₁ m₂ : X86.Memory} (hp : SameMemPerms m₁ m₂)
    (os : LinuxOsState) (acc : Nat) :
    SameResultNonMem (execIovLoop AsmCore.execRead x86Abi args m₁ os acc segs)
                     (execIovLoop AsmCore.execRead x86Abi args m₂ os acc segs) := by
  induction segs generalizing m₁ m₂ os acc with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    dsimp only [execIovLoop]
    rcases execRead_read_indep { args with a1 := base, a2 := len } hp os with
      ⟨⟨hos0, hst0, hret0, hwr0, hap0⟩, hpm0⟩
    change (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₁ os).status =
      (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₂ os).status at hst0
    change (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₁ os).os =
      (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₂ os).os at hos0
    change (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₁ os).ret =
      (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₂ os).ret at hret0
    change (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₁ os).writeRet =
      (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₂ os).writeRet at hwr0
    change (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₁ os).advancePc =
      (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₂ os).advancePc at hap0
    rw [← hst0]
    cases (AsmCore.execRead x86Abi { args with a1 := base, a2 := len } m₁ os).status with
    | Running =>
      simp only [← hret0]
      split
      · split <;> exact ⟨hos0, rfl, rfl, rfl, rfl⟩
      · split
        · exact ⟨hos0, rfl, rfl, rfl, rfl⟩
        · rw [← hos0]; exact ih hpm0 _ _
    | _ => exact ⟨hos0, hst0, hret0, hwr0, hap0⟩

private theorem execWrite_props_aux (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState)
    (r : SyscallResult) (hr : r = AsmCore.execWrite x86Abi args mem os) (hrun : r.status = .Running) :
    r.ret.slt 0#64 = false → r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT := by
  have hneg : ∀ err : BitVec 64, err.slt 0#64 = true →
      r = SyscallResult.retVal mem os err → r.ret.slt 0#64 = false → r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT := by
    intro err herr hreq hf; subst hreq; simp [SyscallResult.retVal, herr] at hf
  have htrap : ∀ msg : String, r = SyscallResult.trap mem os msg →
      r.ret.slt 0#64 = false → r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT := by
    intro msg hreq; subst hreq; simp [SyscallResult.trap] at hrun
  unfold AsmCore.execWrite AsmCore.execWriteCommon at hr
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
  cases hlk : os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno err =>
    rw [hlk] at hr; dsimp only at hr
    have herr := lookupFdSlot_errno_eq hlk; subst herr; exact hneg _ (by decide) hr
  | trap msg => rw [hlk] at hr; exact htrap _ hr
  | ok p =>
    rcases p with ⟨fd, slot, ofd⟩; rw [hlk] at hr; dsimp only at hr
    let desc := AsmCore.FdEntry.ofSlotOfd slot ofd
    rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
    rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
    · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
      cases hst : os.fs.stdioOutputStream? fd slot with
      | none =>
        rw [hst] at hr; dsimp only at hr
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact htrap _ hr
      | some outStream =>
        rw [hst] at hr; dsimp only at hr
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
        by_cases hnz : (args.a2 == 0#64) = true
        · rw [ite_of_pos hnz] at hr; subst hr; intro _; simp [SyscallResult.retVal]
        · rw [ite_of_neg hnz] at hr
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
          · subst hr; intro _
            have hle : min args.a2.toNat MAX_RW_COUNT ≤ MAX_RW_COUNT := Nat.min_le_right _ _
            simp [SyscallResult.retVal, ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hle max_rw_count_lt_2_64)]
          · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
            rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact htrap _ hr
    · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
      · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
        · exact hneg _ (by decide) hr
        · exact htrap _ hr
      rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
      rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
      · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
        · exact hneg _ (by decide) hr
        · exact htrap _ hr
      rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
      · cases hdk : desc.kind with
        | eventfd efd =>
          rw [hdk] at hr
          unfold AsmCore.execEventfdWrite at hr; dsimp only at hr
          by_cases hwr : (!desc.accMode.canWrite) = true
          · rw [ite_of_pos hwr] at hr; exact hneg _ (by decide) hr
          · rw [ite_of_neg hwr] at hr
            by_cases hvalim : decide (args.a1.toNat + args.a2.toNat > x86Abi.userVaLimit.toNat) = true
            · rw [ite_of_pos hvalim] at hr; exact hneg _ (by decide) hr
            · rw [ite_of_neg hvalim] at hr
              by_cases hcnt8 : (args.a2 != 8#64) = true
              · rw [ite_of_pos hcnt8] at hr; exact hneg _ (by decide) hr
              · rw [ite_of_neg hcnt8] at hr
                by_cases hnw : (!decide (args.a1.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) args.a1 8) = true
                · rw [ite_of_pos hnw] at hr; exact hneg _ (by decide) hr
                · rw [ite_of_neg hnw] at hr
                  by_cases hcr8 : (!mem.canRead args.a1 8) = true
                  · rw [ite_of_pos hcr8] at hr; exact htrap _ hr
                  · rw [ite_of_neg hcr8] at hr
                    by_cases hmax : (mem.read64 args.a1 == 0xffffffffffffffff#64) = true
                    · rw [ite_of_pos hmax] at hr; exact hneg _ (by decide) hr
                    · rw [ite_of_neg hmax] at hr
                      by_cases hfit : decide (0xffffffffffffffff - efd.count.toNat > (mem.read64 args.a1).toNat) = true
                      · rw [ite_of_pos hfit] at hr; subst hr
                        have ha2 : args.a2 = 8#64 := by simpa using hcnt8
                        intro _; simp [ha2, SyscallResult.retVal, MAX_RW_COUNT]
                      · rw [ite_of_neg hfit] at hr
                        by_cases hnb : desc.nonblock = true
                        · rw [ite_of_pos hnb] at hr; exact hneg _ (by decide) hr
                        · rw [ite_of_neg hnb] at hr; exact htrap _ hr
        | epoll _ => rw [hdk] at hr; exact hneg _ (by decide) hr
        | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | pipeEnd _ _ | custom _ =>
          rw [hdk] at hr; exact htrap _ hr
      rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
      rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
      rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
      by_cases hnz : (args.a2 == 0#64) = true
      · rw [ite_of_pos hnz] at hr; subst hr; intro _; simp [SyscallResult.retVal]
      · rw [ite_of_neg hnz] at hr
        have hclose : ∀ (c : Nat) (m' : X86.Memory) (os' : LinuxOsState),
            c ≤ min args.a2.toNat MAX_RW_COUNT →
            r = SyscallResult.retVal m' os' (BitVec.ofNat 64 c) →
            r.ret.slt 0#64 = false → r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT := by
          intro c m' os' hc hreq _; rw [hreq]
          have hle : c ≤ MAX_RW_COUNT := Nat.le_trans hc (Nat.min_le_right _ _)
          simpa [SyscallResult.retVal, ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hle max_rw_count_lt_2_64)] using hc
        have hfsize : r = fsizeExceededResult mem os →
            r.ret.slt 0#64 = false → r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT := by
          intro hreq; unfold fsizeExceededResult at hreq; dsimp only at hreq
          rcases eq_ite_cases hreq with ⟨_, hreq⟩ | ⟨_, hreq⟩; · exact hneg _ (by decide) hreq
          rcases eq_ite_cases hreq with ⟨_, hreq⟩ | ⟨_, hreq⟩; · rw [hreq] at hrun; cases hrun
          exact htrap _ hreq
        cases hrl : os.rlimits.rlimFsize with
        | none =>
          rw [hrl] at hr; dsimp only at hr
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact htrap _ hr
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact htrap _ hr
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hclose _ _ _ (Nat.le_refl _) hr
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact htrap _ hr
        | some lim =>
          rw [hrl] at hr; dsimp only at hr
          split at hr
          · next res heq =>
            rcases eq_ite_cases heq.symm with ⟨_, h⟩ | ⟨_, h⟩
            · cases h; exact hfsize hr
            · cases h
          · next count'' heq =>
            rcases eq_ite_cases heq.symm with ⟨_, h⟩ | ⟨_, h⟩
            · cases h
            · cases h
              rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact htrap _ hr
              rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact htrap _ hr
              rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hclose _ _ _ (Nat.min_le_left _ _) hr
              rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · exact hneg _ (by decide) hr
              rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact htrap _ hr

private theorem lookupFdSlot_eq_ok {fs : FsState} {rawFd : BitVec 32} {fd : BitVec 64}
    {slot : AsmCore.FdSlot} {ofd : AsmCore.OpenFileDesc}
    (h : fs.lookupFdSlot rawFd = .ok (fd, slot, ofd)) :
    rawFd.slt 0#32 = false ∧ fd = rawFd.zeroExtend 64 ∧
      fs.proc.fds fd = some slot ∧ fs.kernel.ofds slot.ofd = some ofd := by
  unfold AsmCore.FsState.lookupFdSlot at h
  cases hneg : rawFd.slt 0#32
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at h
    cases hfd : fs.proc.fds (rawFd.zeroExtend 64) with
    | none => rw [hfd] at h; dsimp only at h; split at h <;> cases h
    | some s =>
      rw [hfd] at h; dsimp only at h
      cases hofd : fs.kernel.ofds s.ofd with
      | none => rw [hofd] at h; cases h
      | some o =>
        rw [hofd] at h; dsimp only at h
        injection h with hp; injection hp with h1 h2; injection h2 with h2 h3
        subst h1 h2 h3; exact ⟨rfl, rfl, hfd, hofd⟩
  · simp [hneg] at h

private theorem execWrite_preserves_notEventfdTarget (args : SyscallArgs) (mem : X86.Memory) (os : LinuxOsState)
    (h : isEventfdTarget os (args.a0.truncate 32) = false) :
    isEventfdTarget (AsmCore.execWrite x86Abi args mem os).os (args.a0.truncate 32) = false := by
  have haux : ∀ r, r = AsmCore.execWrite x86Abi args mem os →
      isEventfdTarget r.os (args.a0.truncate 32) = false := by
    intro r hr
    unfold AsmCore.execWrite AsmCore.execWriteCommon at hr
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
    have hfsize : (AsmCore.fsizeExceededResult mem os).os = os := by
      unfold AsmCore.fsizeExceededResult; dsimp only; split
      · rfl
      · split <;> rfl
    have happ : ∀ (os1 : LinuxOsState) (ev : List TraceEvent),
        isEventfdTarget (os1.appendTrace ev) (args.a0.truncate 32) =
          isEventfdTarget os1 (args.a0.truncate 32) := fun _ _ => rfl
    cases hlk : os.fs.lookupFdSlot (args.a0.truncate 32) with
    | errno _ => rw [hlk] at hr; subst hr; exact h
    | trap _ => rw [hlk] at hr; subst hr; exact h
    | ok p =>
      rcases p with ⟨fd32, slot, ofd⟩
      let desc := AsmCore.FdEntry.ofSlotOfd slot ofd
      have hfd_eq := lookupFdSlot_eq_ok hlk
      have hlk' : os.fs.lookupFd (args.a0.truncate 32) = .ok (fd32, desc) := by
        unfold FsState.lookupFd; rw [hlk]
      have hnotEfd : ∀ efd, desc.kind ≠ .eventfd efd := by
        intro efd heq
        unfold isEventfdTarget at h
        rw [hlk'] at h
        simp only [desc, FdEntry.ofSlotOfd] at heq h
        rw [heq] at h; cases h
      have hupd_same : ∀ (fs1 : FsState) (off' : Nat),
          isEventfdTarget (os.setFs (fs1.setFd fd32 (some { desc with offset := off' })))
            (args.a0.truncate 32) = false := by
        intro fs1 off'
        unfold isEventfdTarget FsState.lookupFd FsState.lookupFdSlot FsState.setFd
        rw [LinuxOsState.setFs, hfd_eq.1]
        simp only [Bool.false_eq_true, ↓reduceIte, ← hfd_eq.2.1]
        cases fs1.proc.fds fd32 with
        | some s' =>
          simp only [ProcFsState.setSlot, KernelFsState.setOfd, beq_self_eq_true, ↓reduceIte,
            FdEntry.ofSlotOfd, FdEntry.toOfd]
          cases hdk : desc.kind with
          | eventfd efd => exact absurd hdk (hnotEfd efd)
          | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | epoll _ | pipeEnd _ _ | custom _ => rfl
        | none =>
          simp only [FsState.openNewFd, KernelFsState.allocOfd, ProcFsState.setSlot,
            beq_self_eq_true, ↓reduceIte, FdEntry.ofSlotOfd, FdEntry.toOfd]
          cases hdk : desc.kind with
          | eventfd efd => exact absurd hdk (hnotEfd efd)
          | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | epoll _ | pipeEnd _ _ | custom _ => rfl
      rw [hlk] at hr; dsimp only at hr
      rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
      rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
      · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
        cases hst : os.fs.stdioOutputStream? fd32 slot with
        | none =>
          rw [hst] at hr; dsimp only at hr
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> (subst hr; exact h)
        | some outStream =>
          rw [hst] at hr; dsimp only at hr
          repeat (first | (subst hr; exact h) | (subst hr; rw [happ]; exact h) | split at hr)
      · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
        · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> (subst hr; exact h)
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
        · split at hr <;> (subst hr; exact h)
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
        · cases hdk : desc.kind with
          | eventfd efd => exact absurd hdk (hnotEfd efd)
          | epoll _ | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | pipeEnd _ _ | custom _ =>
            rw [hdk] at hr; subst hr; exact h
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
        rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
        cases hrl : os.rlimits.rlimFsize with
        | none =>
          rw [hrl] at hr; dsimp only at hr
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
          rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
          · subst hr; dsimp only [SyscallResult.retVal]; rw [happ]; exact hupd_same _ _
          · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
            rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> (subst hr; exact h)
        | some _ =>
          rw [hrl] at hr; dsimp only at hr
          split at hr
          · next res heq =>
            rcases eq_ite_cases heq.symm with ⟨_, hfe⟩ | ⟨_, hfe⟩
            · cases hfe; subst hr; rw [hfsize]; exact h
            · cases hfe
          · next count'' heq =>
            rcases eq_ite_cases heq.symm with ⟨_, hfe⟩ | ⟨_, hfe⟩
            · cases hfe
            · cases hfe
              rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
              rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
              rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩
              · subst hr; dsimp only [SyscallResult.retVal]; rw [happ]; exact hupd_same _ _
              · rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩; · subst hr; exact h
                rcases eq_ite_cases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> (subst hr; exact h)
  exact haux _ rfl

private theorem execWrite_read_indep (args : SyscallArgs) {m₁ m₂ : X86.Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState)
    (hnefd : isEventfdTarget os (args.a0.truncate 32) = false)
    (hag :
      (AsmCore.execWrite x86Abi args m₁ os).status = .Running →
      !(AsmCore.execWrite x86Abi args m₁ os).ret.slt 0#64 = true →
      (AsmCore.execWrite x86Abi args m₁ os).ret.toNat > 0 →
      ∀ a, InSpan args.a1 (AsmCore.execWrite x86Abi args m₁ os).ret.toNat a → m₁.read8 a = m₂.read8 a) :
    SameResultNonMem (AsmCore.execWrite x86Abi args m₁ os) (AsmCore.execWrite x86Abi args m₂ os) := by
  have haux : ∀ r₁ r₂,
      r₁ = AsmCore.execWrite x86Abi args m₁ os → r₂ = AsmCore.execWrite x86Abi args m₂ os →
      (r₁.status = .Running → !r₁.ret.slt 0#64 = true → r₁.ret.toNat > 0 →
        ∀ a, InSpan args.a1 r₁.ret.toNat a → m₁.read8 a = m₂.read8 a) →
      SameResultNonMem r₁ r₂ := by
    intro r₁ r₂ hr₁ hr₂ hag'
    unfold AsmCore.execWrite AsmCore.execWriteCommon at hr₁ hr₂
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr₁ hr₂
    have hcr : ∀ a n, m₁.canRead a n = m₂.canRead a n := fun a n => canRead_eq_of_samePerms hp a n
    have hap : ∀ p a n, m₁.allPerm p a n = m₂.allPerm p a n := fun p a n => allPerm_eq_of_samePerms hp p a n
    have hbytes_of_ret : ∀ (c : Nat) (m₁' : X86.Memory) (os₁' : LinuxOsState),
        c ≤ min args.a2.toNat MAX_RW_COUNT →
        r₁ = SyscallResult.retVal m₁' os₁' (BitVec.ofNat 64 c) →
        m₁.readBytes args.a1 c = m₂.readBytes args.a1 c := by
      intro c m₁' os₁' hcle hreq
      by_cases hc0 : c = 0
      · subst hc0; rfl
      · have hle : c ≤ MAX_RW_COUNT := Nat.le_trans hcle (Nat.min_le_right _ _)
        have hslt := slt_ofNat_false_of_lt (Nat.lt_of_le_of_lt hle max_rw_count_lt_2_63)
        have htn := ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hle max_rw_count_lt_2_64)
        apply readBytes_eq_of_agree
        intro a ha
        exact hag' (by rw [hreq]; rfl) (by rw [hreq]; simp [SyscallResult.retVal, hslt])
          (by rw [hreq]; simp [SyscallResult.retVal, htn]; omega) a
          (by rw [hreq]; simpa [SyscallResult.retVal, htn] using ha)
    cases hlk : os.fs.lookupFdSlot (args.a0.truncate 32) with
    | errno _ => rw [hlk] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
    | trap _ => rw [hlk] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
    | ok p =>
      rcases p with ⟨fd, slot, ofd⟩; rw [hlk] at hr₁ hr₂; dsimp only at hr₁ hr₂
      let desc := AsmCore.FdEntry.ofSlotOfd slot ofd
      by_cases hopath : (desc.kind == .oPath) = true
      · rw [ite_of_pos hopath] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
      · rw [ite_of_neg hopath] at hr₁ hr₂
        by_cases hstd : (desc.kind == .stdio) = true
        · rw [ite_of_pos hstd] at hr₁ hr₂
          rcases eq_ite_cases hr₁ with ⟨hwr, hr₁⟩ | ⟨hwr, hr₁⟩
          · rw [ite_of_pos hwr] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg hwr] at hr₂
            cases hst : os.fs.stdioOutputStream? fd slot with
            | none =>
              rw [hst] at hr₁ hr₂; dsimp only at hr₁ hr₂
              rcases eq_ite_cases hr₁ with ⟨hcl, hr₁⟩ | ⟨hcl, hr₁⟩
              · rw [ite_of_pos hcl] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
              · rw [ite_of_neg hcl] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
            | some outStream =>
              rw [hst] at hr₁ hr₂; dsimp only at hr₁ hr₂
              rcases eq_ite_cases hr₁ with ⟨hva, hr₁⟩ | ⟨hva, hr₁⟩
              · rw [ite_of_pos hva] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
              · rw [ite_of_neg hva] at hr₂
                rcases eq_ite_cases hr₁ with ⟨hnz, hr₁⟩ | ⟨hnz, hr₁⟩
                · rw [ite_of_pos hnz] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                · rw [ite_of_neg hnz] at hr₂
                  simp only [hcr args.a1 _, hap (·.r) args.a1 1, hap (·.r) args.a1 _] at hr₁
                  rcases eq_ite_cases hr₁ with ⟨hcanr, hr₁⟩ | ⟨hcanr, hr₁⟩
                  · rw [ite_of_pos hcanr] at hr₂
                    have hb := hbytes_of_ret _ _ _ (Nat.le_refl _) hr₁
                    rw [hr₁, hr₂]; exact sameResultNonMem_retVal (by rw [hb]) rfl
                  · rw [ite_of_neg hcanr] at hr₂
                    rcases eq_ite_cases hr₁ with ⟨hp1, hr₁⟩ | ⟨hp1, hr₁⟩
                    · rw [ite_of_pos hp1] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg hp1] at hr₂
                      rcases eq_ite_cases hr₁ with ⟨hpc, hr₁⟩ | ⟨hpc, hr₁⟩
                      · rw [ite_of_pos hpc] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
                      · rw [ite_of_neg hpc] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
        · rw [ite_of_neg hstd] at hr₁ hr₂
          rcases eq_ite_cases hr₁ with ⟨h1, hr₁⟩ | ⟨h1, hr₁⟩
          · rw [ite_of_pos h1] at hr₂
            rcases eq_ite_cases hr₁ with ⟨hcw, hr₁⟩ | ⟨hcw, hr₁⟩
            · rw [ite_of_pos hcw] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
            · rw [ite_of_neg hcw] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
          · rw [ite_of_neg h1] at hr₂
            rcases eq_ite_cases hr₁ with ⟨h2, hr₁⟩ | ⟨h2, hr₁⟩
            · rw [ite_of_pos h2] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
            · rw [ite_of_neg h2] at hr₂
              rcases eq_ite_cases hr₁ with ⟨hdu, hr₁⟩ | ⟨hdu, hr₁⟩
              · rw [ite_of_pos hdu] at hr₂
                rcases eq_ite_cases hr₁ with ⟨hcw, hr₁⟩ | ⟨hcw, hr₁⟩
                · rw [ite_of_pos hcw] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                · rw [ite_of_neg hcw] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
              rw [ite_of_neg hdu] at hr₂
              rcases eq_ite_cases hr₁ with ⟨h3, hr₁⟩ | ⟨h3, hr₁⟩
              · rw [ite_of_pos h3] at hr₂
                cases hdk : desc.kind with
                | eventfd efd =>
                  have hlk' : os.fs.lookupFd (args.a0.truncate 32) = .ok (fd, desc) := by
                    unfold FsState.lookupFd; rw [hlk]
                  unfold isEventfdTarget at hnefd; rw [hlk'] at hnefd
                  simp only [desc, FdEntry.ofSlotOfd] at hdk hnefd
                  rw [hdk] at hnefd; cases hnefd
                | epoll _ => rw [hdk] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | pipeEnd _ _ | custom _ =>
                  rw [hdk] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
              · rw [ite_of_neg h3] at hr₂
                rcases eq_ite_cases hr₁ with ⟨h4, hr₁⟩ | ⟨h4, hr₁⟩
                · rw [ite_of_pos h4] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                · rw [ite_of_neg h4] at hr₂
                  rcases eq_ite_cases hr₁ with ⟨h5, hr₁⟩ | ⟨h5, hr₁⟩
                  · rw [ite_of_pos h5] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                  · rw [ite_of_neg h5] at hr₂
                    rcases eq_ite_cases hr₁ with ⟨h6, hr₁⟩ | ⟨h6, hr₁⟩
                    · rw [ite_of_pos h6] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg h6] at hr₂
                      rcases eq_ite_cases hr₁ with ⟨h7, hr₁⟩ | ⟨h7, hr₁⟩
                      · rw [ite_of_pos h7] at hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                      · rw [ite_of_neg h7] at hr₂
                        have hfsize_same : SameResultNonMem (fsizeExceededResult m₁ os) (fsizeExceededResult m₂ os) := by
                          unfold fsizeExceededResult; dsimp only
                          split; · exact sameResultNonMem_retVal rfl rfl
                          split; · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                          exact sameResultNonMem_trap rfl
                        cases hrl : os.rlimits.rlimFsize with
                        | none =>
                          rw [hrl] at hr₁ hr₂; dsimp only at hr₁ hr₂
                          rcases eq_ite_cases hr₁ with ⟨ha, hr₁⟩ | ⟨ha, hr₁⟩
                          · rw [ite_of_pos ha] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_trap rfl
                          · rw [ite_of_neg ha] at hr₂
                            rcases eq_ite_cases hr₁ with ⟨hb, hr₁⟩ | ⟨hb, hr₁⟩
                            · rw [ite_of_pos hb] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_trap rfl
                            · rw [ite_of_neg hb] at hr₂
                              simp only [hcr args.a1 _, hap (·.r) args.a1 1, hap (·.r) args.a1 _] at hr₁
                              rcases eq_ite_cases hr₁ with ⟨hc, hr₁⟩ | ⟨hc, hr₁⟩
                              · rw [ite_of_pos hc] at hr₂
                                have hby := hbytes_of_ret _ _ _ (Nat.le_refl _) hr₁
                                rw [hr₁, hr₂]; exact sameResultNonMem_retVal (by rw [hby]) rfl
                              · rw [ite_of_neg hc] at hr₂
                                rcases eq_ite_cases hr₁ with ⟨hd, hr₁⟩ | ⟨hd, hr₁⟩
                                · rw [ite_of_pos hd] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_retVal rfl rfl
                                · rw [ite_of_neg hd] at hr₂
                                  rcases eq_ite_cases hr₁ with ⟨he, hr₁⟩ | ⟨he, hr₁⟩
                                  · rw [ite_of_pos he] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_trap rfl
                                  · rw [ite_of_neg he] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_trap rfl
                        | some lim =>
                          rw [hrl] at hr₁ hr₂; dsimp only at hr₁ hr₂
                          split at hr₁
                          · next res heq =>
                            rcases eq_ite_cases heq.symm with ⟨hge, h⟩ | ⟨_, h⟩
                            · cases h; rw [ite_of_pos hge] at hr₂; dsimp only at hr₂; rw [hr₁, hr₂]; exact hfsize_same
                            · cases h
                          · next count'' heq =>
                            rcases eq_ite_cases heq.symm with ⟨_, h⟩ | ⟨hge, h⟩
                            · cases h
                            · cases h; rw [ite_of_neg hge] at hr₂; dsimp only at hr₂
                              rcases eq_ite_cases hr₁ with ⟨ha, hr₁⟩ | ⟨ha, hr₁⟩
                              · rw [ite_of_pos ha] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_trap rfl
                              · rw [ite_of_neg ha] at hr₂
                                rcases eq_ite_cases hr₁ with ⟨hb, hr₁⟩ | ⟨hb, hr₁⟩
                                · rw [ite_of_pos hb] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_trap rfl
                                · rw [ite_of_neg hb] at hr₂
                                  simp only [hcr args.a1 _, hap (·.r) args.a1 1, hap (·.r) args.a1 _] at hr₁
                                  rcases eq_ite_cases hr₁ with ⟨hc, hr₁⟩ | ⟨hc, hr₁⟩
                                  · rw [ite_of_pos hc] at hr₂
                                    have hby := hbytes_of_ret _ _ _ (Nat.min_le_left _ _) hr₁
                                    rw [hr₁, hr₂]; exact sameResultNonMem_retVal (by rw [hby]) rfl
                                  · rw [ite_of_neg hc] at hr₂
                                    rcases eq_ite_cases hr₁ with ⟨hd, hr₁⟩ | ⟨hd, hr₁⟩
                                    · rw [ite_of_pos hd] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_retVal rfl rfl
                                    · rw [ite_of_neg hd] at hr₂
                                      rcases eq_ite_cases hr₁ with ⟨he, hr₁⟩ | ⟨he, hr₁⟩
                                      · rw [ite_of_pos he] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_trap rfl
                                      · rw [ite_of_neg he] at hr₂; rw [hr₁, hr₂]; exact sameResultNonMem_trap rfl
  exact haux _ _ rfl rfl hag

private theorem execIovLoop_write_bounds (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) (mem : X86.Memory) (os : LinuxOsState) (acc : Nat)
    (hbound : acc + (segs.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT) :
    let r := execIovLoop AsmCore.execWrite x86Abi args mem os acc segs
    r.status = .Running →
    (r.ret.slt 0#64 = true → acc = 0) ∧
    (r.ret.slt 0#64 = false → acc ≤ r.ret.toNat ∧ r.ret.toNat ≤ acc + (segs.map fun p => p.2.toNat).sum) := by
  induction segs generalizing os acc with
  | nil =>
    intro r _
    have hlt63 := Nat.lt_of_le_of_lt (by simpa using hbound) max_rw_count_lt_2_63
    have hlt64 := Nat.lt_of_le_of_lt (by simpa using hbound) max_rw_count_lt_2_64
    exact ⟨fun hf => by simp [r, execIovLoop, SyscallResult.retVal, slt_ofNat_false_of_lt hlt63] at hf,
      fun _ => by simp [r, execIovLoop, SyscallResult.retVal, ofNat_toNat_of_lt hlt64]⟩
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    intro r hrun
    dsimp only [r, execIovLoop] at hrun ⊢
    generalize hw0_eq : AsmCore.execWrite x86Abi { args with a1 := base, a2 := len } mem os = w0 at hrun ⊢
    have hm0 : w0.mem = mem := hw0_eq ▸ execWrite_mem_eq _ mem os
    cases hw0st : w0.status with
    | Running =>
      simp only [hw0st] at hrun ⊢
      by_cases hneg0 : w0.ret.slt 0#64 = true
      · simp only [hneg0, ↓reduceIte] at hrun ⊢
        by_cases hacc0 : acc = 0
        · simp only [hacc0, ↓reduceIte]; exact ⟨fun _ => trivial, fun hf => by simp [SyscallResult.retVal, hneg0] at hf⟩
        · simp [hacc0, SyscallResult.trap] at hrun
      · have hneg0f : w0.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hneg0
        simp only [hneg0f, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        have hlen_le : len.toNat ≤ MAX_RW_COUNT := by simp only [List.map_cons, List.sum_cons] at hbound; omega
        have hret0_le : w0.ret.toNat ≤ len.toNat := by
          have := execWrite_props_aux { args with a1 := base, a2 := len } mem os w0 hw0_eq.symm hw0st hneg0f
          simpa [Nat.min_eq_left hlen_le] using this
        by_cases hshort : w0.ret.toNat < len.toNat
        · simp only [hshort, ↓reduceIte]
          have hle_max : acc + w0.ret.toNat ≤ MAX_RW_COUNT := by simp only [List.map_cons, List.sum_cons] at hbound; omega
          refine ⟨fun hf => by simp [SyscallResult.retVal, slt_ofNat_false_of_lt (Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_63)] at hf,
            fun _ => ?_⟩
          simp only [SyscallResult.retVal, ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_64),
            List.map_cons, List.sum_cons]; omega
        · simp only [hshort, ↓reduceIte, hm0] at hrun ⊢
          have hbound' : acc + w0.ret.toNat + (rest.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT := by
            simp only [List.map_cons, List.sum_cons] at hbound; omega
          have hih := ih w0.os (acc + w0.ret.toNat) hbound' hrun
          exact ⟨fun hneg => by have := hih.1 hneg; omega,
            fun hpos => by have := hih.2 hpos; simp only [List.map_cons, List.sum_cons]; omega⟩
    | _ => simp [hw0st] at hrun

private theorem execIovLoop_write_read_indep (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) {m₁ m₂ : X86.Memory} (hp : SameMemPerms m₁ m₂)
    (os : LinuxOsState) (acc : Nat)
    (hnefd : isEventfdTarget os (args.a0.truncate 32) = false)
    (hbound : acc + (segs.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT) :
    let r₁ := execIovLoop AsmCore.execWrite x86Abi args m₁ os acc segs
    let r₂ := execIovLoop AsmCore.execWrite x86Abi args m₂ os acc segs
    r₁.status = .Running →
    (∀ a, InReadFootprint
      (iovTransferEvents (DivW := X86DivW) false segs
        (if !r₁.ret.slt 0#64 then r₁.ret.toNat - acc else 0)) a →
      m₁.read8 a = m₂.read8 a) →
    SameResultNonMem r₁ r₂ := by
  induction segs generalizing os acc hnefd with
  | nil => intro _ _ _ _; exact sameResultNonMem_retVal rfl rfl
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    intro r₁ r₂ hrun hag
    have hstep : ∀ w₁ w₂,
        w₁ = AsmCore.execWrite x86Abi { args with a1 := base, a2 := len } m₁ os →
        w₂ = AsmCore.execWrite x86Abi { args with a1 := base, a2 := len } m₂ os →
        SameResultNonMem r₁ r₂ := by
      intro w₁ w₂ hw1_eq hw2_eq
      have hr1_def : r₁ = match w₁.status with
          | .Running =>
            if w₁.ret.slt 0#64 then
              if acc = 0 then SyscallResult.retVal w₁.mem w₁.os w₁.ret
              else SyscallResult.trap w₁.mem w₁.os "vectored transfer failed after partial progress"
            else if w₁.ret.toNat < len.toNat then
              SyscallResult.retVal w₁.mem w₁.os (BitVec.ofNat 64 (acc + w₁.ret.toNat))
            else execIovLoop AsmCore.execWrite x86Abi args w₁.mem w₁.os (acc + w₁.ret.toNat) rest
          | _ => w₁ := by rw [hw1_eq]; rfl
      have hr2_def : r₂ = match w₂.status with
          | .Running =>
            if w₂.ret.slt 0#64 then
              if acc = 0 then SyscallResult.retVal w₂.mem w₂.os w₂.ret
              else SyscallResult.trap w₂.mem w₂.os "vectored transfer failed after partial progress"
            else if w₂.ret.toNat < len.toNat then
              SyscallResult.retVal w₂.mem w₂.os (BitVec.ofNat 64 (acc + w₂.ret.toNat))
            else execIovLoop AsmCore.execWrite x86Abi args w₂.mem w₂.os (acc + w₂.ret.toNat) rest
          | _ => w₂ := by rw [hw2_eq]; rfl
      have hm1 : w₁.mem = m₁ := hw1_eq ▸ execWrite_mem_eq _ m₁ os
      have hm2 : w₂.mem = m₂ := hw2_eq ▸ execWrite_mem_eq _ m₂ os
      cases hw1st : w₁.status with
      | Running =>
        have hlen_le_max : len.toNat ≤ MAX_RW_COUNT := by simp only [List.map_cons, List.sum_cons] at hbound; omega
        by_cases hneg1 : w₁.ret.slt 0#64 = true
        · have hr1_neg : r₁ = if acc = 0 then SyscallResult.retVal w₁.mem w₁.os w₁.ret
              else SyscallResult.trap w₁.mem w₁.os "vectored transfer failed after partial progress" := by
            rw [hr1_def, hw1st]; simp only [hneg1, ↓reduceIte]
          have hacc0 : acc = 0 := Classical.byContradiction fun hne => by
            rw [hr1_neg] at hrun; simp [hne, SyscallResult.trap] at hrun
          have hw0 : SameResultNonMem w₁ w₂ := by
            rw [hw1_eq, hw2_eq]; apply execWrite_read_indep { args with a1 := base, a2 := len } hp os hnefd
            intro _ hnslt _; rw [← hw1_eq, hneg1] at hnslt; cases hnslt
          rcases hw0 with ⟨hos0, hst0, hret0, _, _⟩
          have hr1_val : r₁ = SyscallResult.retVal w₁.mem w₁.os w₁.ret := by rw [hr1_neg]; simp only [hacc0, ↓reduceIte]
          have hr2_val : r₂ = SyscallResult.retVal w₂.mem w₂.os w₂.ret := by
            rw [hr2_def, hst0.symm.trans hw1st]; simp only [← hret0, hneg1, hacc0, ↓reduceIte]
          rw [hr1_val, hr2_val]; exact sameResultNonMem_retVal hos0 hret0
        · have hneg1f : w₁.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hneg1
          have hret1_le : w₁.ret.toNat ≤ len.toNat := by
            have := execWrite_props_aux { args with a1 := base, a2 := len } m₁ os w₁ hw1_eq hw1st hneg1f
            simpa [Nat.min_eq_left hlen_le_max] using this
          by_cases hshort : w₁.ret.toNat < len.toNat
          · have hr1_eq : r₁ = SyscallResult.retVal w₁.mem w₁.os (BitVec.ofNat 64 (acc + w₁.ret.toNat)) := by
              rw [hr1_def, hw1st]; simp only [hneg1f, Bool.false_eq_true, ↓reduceIte, hshort]
            have hle_max : acc + w₁.ret.toNat ≤ MAX_RW_COUNT := by simp only [List.map_cons, List.sum_cons] at hbound; omega
            have hslt_r1 := slt_ofNat_false_of_lt (Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_63)
            have htn_r1 := ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_64)
            have hw0 : SameResultNonMem w₁ w₂ := by
              rw [hw1_eq, hw2_eq]; apply execWrite_read_indep { args with a1 := base, a2 := len } hp os hnefd
              intro _ _ hpos1 a hsp1; rw [← hw1_eq] at hpos1 hsp1
              apply hag a; rw [hr1_eq]
              simp only [SyscallResult.retVal, hslt_r1, Bool.not_false, ↓reduceIte, htn_r1, Nat.add_sub_cancel_left]
              cases hwn : w₁.ret.toNat with
              | zero => omega
              | succ k =>
                have hmin : min len.toNat (k + 1) = k + 1 := Nat.min_eq_right (by omega)
                exact ⟨base, k + 1, by simp [iovTransferEvents, hmin], by simpa [hwn] using hsp1⟩
            rcases hw0 with ⟨hos0, hst0, hret0, _, _⟩
            have hr2_eq : r₂ = SyscallResult.retVal w₂.mem w₂.os (BitVec.ofNat 64 (acc + w₁.ret.toNat)) := by
              rw [hr2_def, hst0.symm.trans hw1st]; simp only [← hret0, hneg1f, Bool.false_eq_true, ↓reduceIte, hshort]
            rw [hr1_eq, hr2_eq]; exact sameResultNonMem_retVal hos0 rfl
          · have hret1_eq : w₁.ret.toNat = len.toNat := by omega
            have hr1_eq : r₁ = execIovLoop AsmCore.execWrite x86Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest := by
              rw [hr1_def, hw1st]; simp only [hneg1f, Bool.false_eq_true, ↓reduceIte, hshort, hm1]
            have hrun' := hr1_eq ▸ hrun
            have hbound' : acc + w₁.ret.toNat + (rest.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT := by
              simp only [List.map_cons, List.sum_cons] at hbound; omega
            have hrf_b := execIovLoop_write_bounds args rest m₁ w₁.os (acc + w₁.ret.toNat) hbound' hrun'
            have hw0 : SameResultNonMem w₁ w₂ := by
              rw [hw1_eq, hw2_eq]; apply execWrite_read_indep { args with a1 := base, a2 := len } hp os hnefd
              intro _ _ hpos1 a hsp1; rw [← hw1_eq] at hpos1 hsp1
              by_cases hnegf : (execIovLoop AsmCore.execWrite x86Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.slt 0#64 = true
              · have := hrf_b.1 hnegf; omega
              · have hnegff := Bool.eq_false_iff.mpr hnegf
                have hrf_eq := hrf_b.2 hnegff
                apply hag a; rw [hr1_eq]; simp only [hnegff, Bool.not_false, ↓reduceIte]
                cases hrem : (execIovLoop AsmCore.execWrite x86Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.toNat - acc with
                | zero => omega
                | succ k =>
                  have hmin : min len.toNat (k + 1) = len.toNat := Nat.min_eq_left (by omega)
                  have hlen_pos : len.toNat > 0 := by omega
                  exact ⟨base, len.toNat, by simp [iovTransferEvents, hmin, hlen_pos], by simpa [hret1_eq] using hsp1⟩
            rcases hw0 with ⟨hos0, hst0, hret0, _, _⟩
            have hr2_eq : r₂ = execIovLoop AsmCore.execWrite x86Abi args m₂ w₁.os (acc + w₁.ret.toNat) rest := by
              rw [hr2_def, hst0.symm.trans hw1st]; simp only [← hret0, hneg1f, Bool.false_eq_true, ↓reduceIte, hshort, hm2, ← hos0]
            rw [hr1_eq, hr2_eq]
            have hnefd' : isEventfdTarget w₁.os (args.a0.truncate 32) = false :=
              hw1_eq ▸ execWrite_preserves_notEventfdTarget { args with a1 := base, a2 := len } m₁ os hnefd
            apply ih w₁.os (acc + w₁.ret.toNat) hnefd' hbound' hrun'
            intro a ha; apply hag a; rw [hr1_eq]
            by_cases hnegf : (execIovLoop AsmCore.execWrite x86Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.slt 0#64 = true
            · simp only [hnegf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, iovTransferEvents] at ha
              rcases ha with ⟨_, _, hm, _⟩; cases hm
            · have hnegff := Bool.eq_false_iff.mpr hnegf
              have hrf_eq := hrf_b.2 hnegff
              simp only [hnegff, Bool.not_false, ↓reduceIte] at ha ⊢
              rcases ha with ⟨ea, n, hmem_ev, hsp⟩
              cases hrem : (execIovLoop AsmCore.execWrite x86Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.toNat - acc with
              | zero =>
                rw [show (execIovLoop AsmCore.execWrite x86Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.toNat - (acc + w₁.ret.toNat) = 0 by omega] at hmem_ev
                simp [iovTransferEvents] at hmem_ev
              | succ k =>
                have hmin : min len.toNat (k + 1) = len.toNat := Nat.min_eq_left (by omega)
                have hrem_next : k + 1 - len.toNat = (execIovLoop AsmCore.execWrite x86Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.toNat - (acc + w₁.ret.toNat) := by omega
                exact ⟨ea, n, by simp only [iovTransferEvents, hmin, hrem_next]; exact List.mem_append_right _ hmem_ev, hsp⟩
      | _ =>
        have hr1_eq : r₁ = w₁ := by rw [hr1_def, hw1st]
        rw [hr1_eq, hw1st] at hrun; cases hrun
    exact hstep _ _ rfl rfl

private theorem truncateIovecs_sum_le (segs : List (BitVec 64 × BitVec 64)) (rem : Nat) :
    ((AsmCore.truncateIovecs segs rem).map fun p => p.2.toNat).sum ≤
      (segs.map fun p => p.2.toNat).sum := by
  induction segs generalizing rem with
  | nil => simp [AsmCore.truncateIovecs]
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    cases rem with
    | zero => simp [AsmCore.truncateIovecs]
    | succ r =>
      unfold AsmCore.truncateIovecs
      by_cases hle : len.toNat ≤ r + 1
      · simp only [hle, ↓reduceIte, List.map_cons, List.sum_cons]
        have := ih (r + 1 - len.toNat); omega
      · simp only [hle, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have hlt : (BitVec.ofNat 64 (r + 1)).toNat ≤ r + 1 := by
          simp only [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
        omega

private theorem inReadFootprint_iovTransferEvents_truncate
    (segs : List (BitVec 64 × BitVec 64)) (rem n : Nat) (a : BitVec 64)
    (h : InReadFootprint (iovTransferEvents (DivW := X86DivW) false (AsmCore.truncateIovecs segs rem) n) a) :
    InReadFootprint (iovTransferEvents (DivW := X86DivW) false segs n) a := by
  induction segs generalizing rem n with
  | nil => simpa [AsmCore.truncateIovecs] using h
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    cases rem with
    | zero =>
      rcases h with ⟨_, _, hm, _⟩
      cases n <;> simp [AsmCore.truncateIovecs, iovTransferEvents] at hm
    | succ r =>
      cases n with
      | zero =>
        simp only [iovTransferEvents, InReadFootprint, List.not_mem_nil, false_and, exists_false] at h
      | succ k =>
        unfold AsmCore.truncateIovecs at h
        by_cases hle : len.toNat ≤ r + 1
        · simp only [hle, ↓reduceIte] at h
          rcases h with ⟨ea, m, hmem, hsp⟩
          simp only [iovTransferEvents, List.mem_append] at hmem
          rcases hmem with hhead | htail
          · exact ⟨ea, m, by simp only [iovTransferEvents, List.mem_append]; exact Or.inl hhead, hsp⟩
          · have hrec := ih (r + 1 - len.toNat) (k + 1 - min len.toNat (k + 1)) ⟨ea, m, htail, hsp⟩
            rcases hrec with ⟨ea', m', hmem', hsp'⟩
            exact ⟨ea', m', by simp only [iovTransferEvents, List.mem_append]; exact Or.inr hmem', hsp'⟩
        · simp only [hle, ↓reduceIte] at h
          have hlt64 : r + 1 < 2 ^ 64 := Nat.lt_trans (by omega) len.isLt
          have htoNat : (BitVec.ofNat 64 (r + 1)).toNat = r + 1 := ofNat_toNat_of_lt hlt64
          rcases h with ⟨ea, m, hmem, hsp⟩
          simp only [iovTransferEvents, htoNat, List.mem_append] at hmem
          rcases hmem with hhead | htail
          · have hpos : min (r + 1) (k + 1) > 0 := by omega
            simp only [hpos, ↓reduceIte, List.mem_singleton] at hhead
            rcases hhead with ⟨rfl, rfl⟩
            have hle_min : min (r + 1) (k + 1) ≤ min len.toNat (k + 1) := by omega
            have hpos' : min len.toNat (k + 1) > 0 := by omega
            exact ⟨base, min len.toNat (k + 1), by simp only [iovTransferEvents, hpos', ↓reduceIte, List.mem_append, List.mem_singleton]; exact Or.inl rfl,
              inSpan_mono hle_min hsp⟩
          · rw [iovTransferEvents_nil] at htail; cases htail

private theorem execFstat_read_indep (args : SyscallArgs) {m₁ m₂ : X86.Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execFstat x86Abi args m₁ os) (AsmCore.execFstat x86Abi args m₂ os) := by
  have hcw := canWrite_eq_of_samePerms hp
  have hws : ∀ (bs : List (BitVec 8)),
      SameResultNonMem
        (if !decide (args.a1.toNat + bs.length ≤ x86Abi.userVaLimit.toNat) then
           SyscallResult.retVal m₁ os EFAULT_RET
         else if !m₁.canWrite args.a1 bs.length then
           if m₁.canWrite args.a1 1 then
             SyscallResult.trap m₁ os "unmodeled fstat partial-fault statbuf"
           else SyscallResult.retVal m₁ os EFAULT_RET
         else SyscallResult.retVal (m₁.writeBytes args.a1 bs) os 0#64)
        (if !decide (args.a1.toNat + bs.length ≤ x86Abi.userVaLimit.toNat) then
           SyscallResult.retVal m₂ os EFAULT_RET
         else if !m₂.canWrite args.a1 bs.length then
           if m₂.canWrite args.a1 1 then
             SyscallResult.trap m₂ os "unmodeled fstat partial-fault statbuf"
           else SyscallResult.retVal m₂ os EFAULT_RET
         else SyscallResult.retVal (m₂.writeBytes args.a1 bs) os 0#64) := fun bs => by
    rw [hcw, hcw]
    exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl)
      (sameResultNonMem_ite (sameResultNonMem_ite (sameResultNonMem_trap rfl) (sameResultNonMem_retVal rfl rfl))
        (sameResultNonMem_retVal rfl rfl))
  unfold AsmCore.execFstat; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => exact sameResultNonMem_retVal rfl rfl
  | trap _ => exact sameResultNonMem_trap rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    apply sameResultNonMem_ite
    · exact hws _
    · apply sameResultNonMem_ite
      · exact hws _
      · apply sameResultNonMem_ite
        · exact sameResultNonMem_trap rfl
        · exact hws _

private theorem execNewfstatat_read_indep_gen (args : SyscallArgs) {m₁ m₂ : X86.Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState) (path : String)
    (h1 : (if args.a1 == 0#64 && (args.a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32 then .ok "" else readCString m₁ args.a1) = .ok path)
    (h2 : (if args.a1 == 0#64 && (args.a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32 then .ok "" else readCString m₂ args.a1) = .ok path) :
    SameResultNonMem (execNewfstatat x86Abi args m₁ os) (execNewfstatat x86Abi args m₂ os) := by
  have hcw := canWrite_eq_of_samePerms hp
  unfold execNewfstatat; dsimp only
  apply sameResultNonMem_ite
  · exact sameResultNonMem_trap rfl
  · rw [h1, h2]; dsimp only
    apply sameResultNonMem_ite
    · exact execFstat_read_indep _ hp os
    · cases resolveAtPath os.fs (args.a0.truncate 32) path _ false false false false _ with
      | trap _ => exact sameResultNonMem_trap rfl
      | errno _ => exact sameResultNonMem_retVal rfl rfl
      | ok p =>
        rcases p with ⟨_, _, target?⟩
        cases target? with
        | none => exact sameResultNonMem_retVal rfl rfl
        | some ino =>
          dsimp only
          cases os.fs.tree.inodes ino with
          | none => exact sameResultNonMem_retVal rfl rfl
          | some _ =>
            dsimp only
            rw [hcw, hcw]
            exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl)
              (sameResultNonMem_ite (sameResultNonMem_ite (sameResultNonMem_trap rfl) (sameResultNonMem_retVal rfl rfl))
                (sameResultNonMem_retVal rfl rfl))

private theorem execNewfstatat_read_indep (args : SyscallArgs) {m₁ m₂ : X86.Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState) (path : String)
    (h1 : readCString m₁ args.a1 = .ok path) (h2 : readCString m₂ args.a1 = .ok path) :
    SameResultNonMem (execNewfstatat x86Abi args m₁ os) (execNewfstatat x86Abi args m₂ os) := by
  by_cases hnull : (args.a1 == 0#64 && (args.a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) = true
  · exact execNewfstatat_read_indep_gen args hp os "" (by simp [hnull]) (by simp [hnull])
  · have hnf := Bool.eq_false_iff.mpr hnull
    exact execNewfstatat_read_indep_gen args hp os path (by simp [hnf, h1]) (by simp [hnf, h2])

private theorem execIoctl_read_indep (args : SyscallArgs) {m₁ m₂ : X86.Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execIoctl x86Abi args m₁ os) (AsmCore.execIoctl x86Abi args m₂ os) := by
  have hcw : ∀ a n, m₁.canWrite a n = m₂.canWrite a n := fun a n => canWrite_eq_of_samePerms hp a n
  have hwo : ∀ (bs : List (BitVec 8)),
      SameResultNonMem
        (if !decide (args.a2.toNat + bs.length ≤ x86Abi.userVaLimit.toNat) then
           SyscallResult.retVal m₁ os EFAULT_RET
         else if !m₁.canWrite args.a2 bs.length then
           if m₁.canWrite args.a2 1 then
             SyscallResult.trap m₁ os "unmodeled ioctl partial-fault arg"
           else SyscallResult.retVal m₁ os EFAULT_RET
         else SyscallResult.retVal (m₁.writeBytes args.a2 bs) os 0#64)
        (if !decide (args.a2.toNat + bs.length ≤ x86Abi.userVaLimit.toNat) then
           SyscallResult.retVal m₂ os EFAULT_RET
         else if !m₂.canWrite args.a2 bs.length then
           if m₂.canWrite args.a2 1 then
             SyscallResult.trap m₂ os "unmodeled ioctl partial-fault arg"
           else SyscallResult.retVal m₂ os EFAULT_RET
         else SyscallResult.retVal (m₂.writeBytes args.a2 bs) os 0#64) := fun bs => by
    rw [hcw, hcw]
    exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl)
      (sameResultNonMem_ite (sameResultNonMem_ite (sameResultNonMem_trap rfl) (sameResultNonMem_retVal rfl rfl))
        (sameResultNonMem_retVal rfl rfl))
  unfold AsmCore.execIoctl; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => exact sameResultNonMem_retVal rfl rfl
  | trap _ => exact sameResultNonMem_trap rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
    apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
    apply sameResultNonMem_ite
    · apply sameResultNonMem_ite
      · cases os.fs.stdioKindOf fd desc with
        | pipe | regFile => exact sameResultNonMem_retVal rfl rfl
        | tty =>
          apply sameResultNonMem_ite
          · exact hwo _
          · apply sameResultNonMem_ite
            · exact hwo _
            · exact sameResultNonMem_trap rfl
      · exact sameResultNonMem_trap rfl
    · apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
      apply sameResultNonMem_ite
      · exact hwo _
      · exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl) (sameResultNonMem_trap rfl)

private theorem execArchPrctl_read_indep {s : X86.State} {m₂ : X86.Memory}
    (hp : SameMemPerms s.mem m₂) :
    SameNonMem (execArchPrctl s) (execArchPrctl (s.setMem m₂)) := by
  have hite : ∀ {P : Prop} [Decidable P] {a₁ a₂ b₁ b₂ : X86.State},
      SameNonMem a₁ a₂ → SameNonMem b₁ b₂ → SameNonMem (if P then a₁ else b₁) (if P then a₂ else b₂) := by
    intro P _ a₁ a₂ b₁ b₂ ha hb; by_cases h : P
    · simp only [h, ↓reduceIte]; exact ha
    · simp only [h, ↓reduceIte]; exact hb
  have hr64 : ∀ r, (s.setMem m₂).readReg64 r = s.readReg64 r := fun _ => rfl
  have hmem2 : (s.setMem m₂).mem = m₂ := rfl
  have hfs2 : (s.setMem m₂).fsBase = s.fsBase := rfl
  have hgs2 : (s.setMem m₂).gsBase = s.gsBase := rfl
  have hcw : s.mem.canWrite (s.readReg64 .rsi) 8 = m₂.canWrite (s.readReg64 .rsi) 8 :=
    canWrite_eq_of_samePerms hp _ _
  unfold execArchPrctl; simp only [hr64, hmem2, hfs2, hgs2]
  apply hite
  · exact hite
      (by simp [SameNonMem, CpuState.setMem, CpuState.setRip, CpuState.writeReg64])
      (by simp [SameNonMem, CpuState.setMem, CpuState.setRip, CpuState.writeReg64, CpuState.setFsBase])
  apply hite
  · exact hite
      (by simp [SameNonMem, CpuState.setMem, CpuState.setRip, CpuState.writeReg64])
      (by simp [SameNonMem, CpuState.setMem, CpuState.setRip, CpuState.writeReg64, CpuState.setGsBase])
  apply hite
  · rw [hcw]; exact hite
      (by simp [SameNonMem, CpuState.setMem, CpuState.setRip, CpuState.writeReg64])
      (by simp [SameNonMem, CpuState.setMem, CpuState.setRip, CpuState.writeReg64])
  apply hite
  · rw [hcw]; exact hite
      (by simp [SameNonMem, CpuState.setMem, CpuState.setRip, CpuState.writeReg64])
      (by simp [SameNonMem, CpuState.setMem, CpuState.setRip, CpuState.writeReg64])
  simp [SameNonMem, CpuState.setMem, CpuState.setStatus]

private theorem execDevUrandomReadRel_read_indep {s s' : X86.State} {m₂ : X86.Memory}
    {buf count : BitVec 64} {pos : Nat} {acc : FdAccessMode}
    (hp : SameMemPerms s.mem m₂)
    (h : AsmCore.execDevUrandomReadRel x86Abi buf count pos acc s.mem s.os
      (fun r => s' = applySyscallResult s r)) :
    ∃ s₂', AsmCore.execDevUrandomReadRel x86Abi buf count pos acc m₂ s.os
      (fun r => s₂' = applySyscallResult (s.setMem m₂) r) ∧ SameNonMem s' s₂' := by
  have hcw : ∀ a n, s.mem.canWrite a n = m₂.canWrite a n := fun a n => canWrite_eq_of_samePerms hp a n
  have hsame : ∀ (r₁ r₂ : SyscallResult), SameResultNonMem r₁ r₂ → s' = applySyscallResult s r₁ →
      ∃ s₂', s₂' = applySyscallResult (s.setMem m₂) r₂ ∧ SameNonMem s' s₂' := fun _ r₂ hsr hs' =>
    ⟨applySyscallResult (s.setMem m₂) r₂, rfl, hs' ▸ applySyscallResult_sameNonMem hsr⟩
  unfold AsmCore.execDevUrandomReadRel at h ⊢; dsimp only at h ⊢
  rw [hcw, hcw] at h
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
  apply exists_and_ite_neg c
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
  apply exists_and_ite_neg c
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
  apply exists_and_ite_neg c
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
  apply exists_and_ite_neg c
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
  · apply exists_and_ite_pos c
    rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
    · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
    · exact exists_and_ite_neg c' (hsame _ _ (sameResultNonMem_trap rfl) h)
  · apply exists_and_ite_neg c
    rcases h with ⟨bytes, hlen, hs'⟩
    exact ⟨applySyscallResult (s.setMem m₂) (SyscallResult.retVal (m₂.writeBytes buf bytes) s.os _),
      ⟨bytes, hlen, rfl⟩, hs' ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩

private theorem execReadRel_read_indep {s s' : X86.State} {m₂ : X86.Memory}
    (hp : SameMemPerms s.mem m₂) (h : execReadRel s s') :
    ∃ s₂', execReadRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
  have hmem2 : (s.setMem m₂).mem = m₂ := rfl
  have hos2 : (s.setMem m₂).os = s.os := rfl
  unfold execReadRel liftRel at h ⊢; rw [hargs, hmem2, hos2]
  unfold AsmCore.execReadRel at h ⊢; dsimp only at h ⊢
  cases hlk : s.os.fs.lookupFd ((x86Args s).a0.truncate 32) with
  | errno _ | trap _ =>
    rw [hlk] at h
    exact ⟨applySyscallResult (s.setMem m₂) (AsmCore.execRead x86Abi (x86Args s) m₂ s.os), rfl,
      h ▸ applySyscallResult_sameNonMem (execRead_read_indep _ hp s.os).1⟩
  | ok p =>
    rcases p with ⟨_, desc⟩; rw [hlk] at h; dsimp only at h ⊢
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
    · exact exists_and_ite_pos c (execDevUrandomReadRel_read_indep hp h)
    · exact exists_and_ite_neg c
        ⟨applySyscallResult (s.setMem m₂) (AsmCore.execRead x86Abi (x86Args s) m₂ s.os), rfl,
          h ▸ applySyscallResult_sameNonMem (execRead_read_indep _ hp s.os).1⟩

private theorem execPread64Rel_read_indep {s s' : X86.State} {m₂ : X86.Memory}
    (hp : SameMemPerms s.mem m₂) (h : liftRel AsmCore.execPread64Rel s s') :
    ∃ s₂', liftRel AsmCore.execPread64Rel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  have hcw : ∀ a n, s.mem.canWrite a n = m₂.canWrite a n := fun a n => canWrite_eq_of_samePerms hp a n
  have hsame : ∀ (r₁ r₂ : SyscallResult), SameResultNonMem r₁ r₂ → s' = applySyscallResult s r₁ →
      ∃ s₂', s₂' = applySyscallResult (s.setMem m₂) r₂ ∧ SameNonMem s' s₂' := fun r₁ r₂ hsr hs' =>
    ⟨applySyscallResult (s.setMem m₂) r₂, rfl, hs' ▸ applySyscallResult_sameNonMem hsr⟩
  have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
  have hmem2 : (s.setMem m₂).mem = m₂ := rfl
  have hos2 : (s.setMem m₂).os = s.os := rfl
  unfold liftRel at h ⊢; rw [hargs, hmem2, hos2]
  unfold AsmCore.execPread64Rel at h ⊢; dsimp only at h ⊢
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
  · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
  · apply exists_and_ite_neg c
    cases hlk : s.os.fs.lookupFd ((x86Args s).a0.truncate 32) with
    | errno _ => rw [hlk] at h; exact hsame _ _ (sameResultNonMem_retVal rfl rfl) h
    | trap _ => rw [hlk] at h; exact hsame _ _ (sameResultNonMem_trap rfl) h
    | ok p =>
      rcases p with ⟨fd, desc⟩; rw [hlk] at h; dsimp only at h ⊢
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
      apply exists_and_ite_neg c
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
      apply exists_and_ite_neg c
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
      · apply exists_and_ite_pos c
        cases hsk : s.os.fs.stdioKindOf fd desc with
        | pipe | tty => rw [hsk] at h; exact hsame _ _ (sameResultNonMem_retVal rfl rfl) h
        | regFile =>
          rw [hsk] at h; dsimp only at h ⊢
          rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
          · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
          · exact exists_and_ite_neg c' (hsame _ _ (sameResultNonMem_trap rfl) h)
      apply exists_and_ite_neg c
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
      · apply exists_and_ite_pos c
        rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩; · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
        apply exists_and_ite_neg c'
        rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩; · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
        apply exists_and_ite_neg c'
        rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
        · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
        · exact exists_and_ite_neg c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
      apply exists_and_ite_neg c
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
      · exact exists_and_ite_pos c (execDevUrandomReadRel_read_indep hp h)
      apply exists_and_ite_neg c
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_trap rfl) h)
      apply exists_and_ite_neg c
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
      apply exists_and_ite_neg c
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
      apply exists_and_ite_neg c
      rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
      apply exists_and_ite_neg c
      cases hino : s.os.fs.tree.inodes desc.ino with
      | some inode =>
        rw [hino] at h; rcases inode with ⟨_, content⟩
        cases content with
        | opaqueFile sz =>
          dsimp only at h ⊢; rw [hcw, hcw] at h
          rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
          · apply exists_and_ite_pos c
            rcases h with ⟨bs, hlen, hs'⟩
            exact ⟨applySyscallResult (s.setMem m₂) (SyscallResult.retVal (m₂.writeBytes _ bs) s.os _),
              ⟨bs, hlen, rfl⟩, hs' ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
          · apply exists_and_ite_neg c
            rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
            · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
            · exact exists_and_ite_neg c' (hsame _ _ (sameResultNonMem_trap rfl) h)
        | _ =>
          dsimp only at h ⊢; rw [hcw, hcw] at h
          rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
          · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
          · apply exists_and_ite_neg c
            rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
            · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
            · exact exists_and_ite_neg c' (hsame _ _ (sameResultNonMem_trap rfl) h)
      | none =>
        rw [hino] at h; dsimp only at h ⊢; rw [hcw, hcw] at h
        rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
        · exact exists_and_ite_pos c (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
        · apply exists_and_ite_neg c
          rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
          · exact exists_and_ite_pos c' (hsame _ _ (sameResultNonMem_retVal rfl rfl) h)
          · exact exists_and_ite_neg c' (hsame _ _ (sameResultNonMem_trap rfl) h)

private theorem execClockGettimeRel_read_indep {s s' : X86.State} {m₂ : X86.Memory}
    (hp : SameMemPerms s.mem m₂) (h : execClockGettimeRel s s') :
    ∃ s₂', execClockGettimeRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
  have hmem2 : (s.setMem m₂).mem = m₂ := rfl
  have hos2 : (s.setMem m₂).os = s.os := rfl
  unfold execClockGettimeRel liftRel at h ⊢; rw [hargs, hmem2, hos2]
  unfold AsmCore.execClockGettimeRel at h ⊢; dsimp only at h ⊢
  have hcw := canWrite_eq_of_samePerms hp
  rw [hcw, hcw] at h
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
  · exact exists_and_ite_pos c ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_trap rfl)⟩
  · apply exists_and_ite_neg c
    rcases ite_prop_cases h with ⟨c1, h⟩ | ⟨c1, h⟩
    · exact exists_and_ite_pos c1 ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
    · apply exists_and_ite_neg c1
      rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
      · apply exists_and_ite_pos c'
        rcases ite_prop_cases h with ⟨c'', h⟩ | ⟨c'', h⟩
        · exact exists_and_ite_pos c'' ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_trap rfl)⟩
        · exact exists_and_ite_neg c'' ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
      · apply exists_and_ite_neg c'
        rcases h with ⟨ts, hs'⟩
        refine ⟨applySyscallResult (s.setMem m₂) (SyscallResult.retVal (m₂.writeBytes (x86Args s).a1 (encodeTimespec ts)) s.os 0#64),
          ⟨ts, rfl⟩, ?_⟩
        subst hs'; exact applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)

private theorem execSchedGetaffinityRel_read_indep {s s' : X86.State} {m₂ : X86.Memory}
    (hp : SameMemPerms s.mem m₂) (h : execSchedGetaffinityRel s s') :
    ∃ s₂', execSchedGetaffinityRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  have hcw : ∀ a n, s.mem.canWrite a n = m₂.canWrite a n := fun a n => canWrite_eq_of_samePerms hp a n
  have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
  have hmem2 : (s.setMem m₂).mem = m₂ := rfl
  have hos2 : (s.setMem m₂).os = s.os := rfl
  unfold execSchedGetaffinityRel liftRel at h ⊢; rw [hargs, hmem2, hos2]
  unfold AsmCore.execSchedGetaffinityRel at h ⊢; dsimp only at h ⊢
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
  · exact exists_and_ite_pos c ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
  · apply exists_and_ite_neg c
    rcases h with ⟨nrCpuIds, hge1, hle, h⟩
    apply exists_and_exists nrCpuIds
    apply exists_and_and_right hge1
    apply exists_and_and_right hle
    rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
    · exact exists_and_ite_pos c ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
    · apply exists_and_ite_neg c
      rcases h with h | h
      · exact exists_and_or_inl ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
      · apply exists_and_or_inr
        rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
        · exact exists_and_ite_pos c ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
        · apply exists_and_ite_neg c
          rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
          · exact exists_and_ite_pos c ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_trap rfl)⟩
          · apply exists_and_ite_neg c
            rcases h with h | h
            · exact exists_and_or_inl ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
            · apply exists_and_or_inr
              rw [hcw, hcw] at h
              rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
              · apply exists_and_ite_pos c
                rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
                · exact exists_and_ite_pos c' ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
                · exact exists_and_ite_neg c' ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_trap rfl)⟩
              · apply exists_and_ite_neg c
                rcases h with ⟨words, hs'⟩
                exact ⟨_, ⟨words, rfl⟩, hs' ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩

private theorem execGetrandomRel_read_indep {s s' : X86.State} {m₂ : X86.Memory}
    (hp : SameMemPerms s.mem m₂) (h : execGetrandomRel s s') :
    ∃ s₂', execGetrandomRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  have hcw : ∀ a n, s.mem.canWrite a n = m₂.canWrite a n := fun a n => canWrite_eq_of_samePerms hp a n
  have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
  have hmem2 : (s.setMem m₂).mem = m₂ := rfl
  have hos2 : (s.setMem m₂).os = s.os := rfl
  unfold execGetrandomRel liftRel at h ⊢; rw [hargs, hmem2, hos2]
  unfold AsmCore.execGetrandomRel at h ⊢; dsimp only at h ⊢
  rw [hcw, hcw] at h
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
  apply exists_and_ite_neg c
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩; · exact exists_and_ite_pos c ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_trap rfl)⟩
  apply exists_and_ite_neg c
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
  · apply exists_and_ite_pos c
    rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
    · exact exists_and_ite_pos c' ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
    · exact exists_and_ite_neg c' ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
  apply exists_and_ite_neg c
  rcases ite_prop_cases h with ⟨c, h⟩ | ⟨c, h⟩
  · apply exists_and_ite_pos c
    rcases ite_prop_cases h with ⟨c', h⟩ | ⟨c', h⟩
    · exact exists_and_ite_pos c' ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩
    · exact exists_and_ite_neg c' ⟨_, rfl, h ▸ applySyscallResult_sameNonMem (sameResultNonMem_trap rfl)⟩
  apply exists_and_ite_neg c
  rcases h with ⟨bytes, hlen, hs'⟩
  exact ⟨_, ⟨bytes, hlen, rfl⟩, hs' ▸ applySyscallResult_sameNonMem (sameResultNonMem_retVal rfl rfl)⟩

private theorem execWrite_writeRet_of_running (args : SyscallArgs) (mem : X86.Memory)
    (os : LinuxOsState) (hrun : (AsmCore.execWrite x86Abi args mem os).status = .Running) :
    (AsmCore.execWrite x86Abi args mem os).writeRet = true := by
  have hite : ∀ {P : Prop} [Decidable P] {a b : SyscallResult},
      (a.status = .Running → a.writeRet = true) → (b.status = .Running → b.writeRet = true) →
      (if P then a else b).status = .Running → (if P then a else b).writeRet = true := by
    intro P _ a b ha hb; by_cases h : P
    · simp only [h, ↓reduceIte]; exact ha
    · simp only [h, ↓reduceIte]; exact hb
  revert hrun; unfold AsmCore.execWrite AsmCore.execWriteCommon
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ => intro _; rfl
  | trap _ => intro hc; cases hc
  | ok p =>
    rcases p with ⟨fd, slot, ofd⟩; dsimp only
    let desc := AsmCore.FdEntry.ofSlotOfd slot ofd
    have hnonfile : (match desc.kind with
        | .eventfd efd => AsmCore.execEventfdWrite x86Abi args.a1 args.a2 fd desc efd mem os
        | .epoll _ => SyscallResult.retVal mem os (-EINVAL)
        | _ => SyscallResult.trap mem os "unmodeled non-file fd").status = .Running →
        (match desc.kind with
        | .eventfd efd => AsmCore.execEventfdWrite x86Abi args.a1 args.a2 fd desc efd mem os
        | .epoll _ => SyscallResult.retVal mem os (-EINVAL)
        | _ => SyscallResult.trap mem os "unmodeled non-file fd").writeRet = true := by
      cases desc.kind with
      | eventfd efd =>
        dsimp only; unfold AsmCore.execEventfdWrite; dsimp only
        repeat (first | (intro _; rfl) | (intro hc; cases hc) | apply hite)
      | epoll _ => intro _; rfl
      | stdio | localFile | localDir | memfd | oPath | socket _ | devUrandom | pipeEnd _ _ | custom _ =>
        intro hc; cases hc
    apply hite; · intro _; rfl
    apply hite
    · apply hite; · intro _; rfl
      cases os.fs.stdioOutputStream? fd slot <;>
        (dsimp only; repeat (first | (intro _; rfl) | (intro hc; cases hc) | apply hite))
    · repeat (first | (intro _; rfl) | (intro hc; cases hc) | exact hnonfile | apply hite)
      cases os.rlimits.rlimFsize with
      | none => dsimp only; repeat (first | (intro _; rfl) | (intro hc; cases hc) | apply hite)
      | some lim =>
        dsimp only
        split
        · next res heq =>
          rcases eq_ite_cases heq.symm with ⟨_, h⟩ | ⟨_, h⟩
          · cases h; unfold fsizeExceededResult; dsimp only; repeat (first | (intro _; rfl) | (intro hc; cases hc) | apply hite)
          · cases h
        · next count'' heq =>
          rcases eq_ite_cases heq.symm with ⟨_, h⟩ | ⟨_, h⟩
          · cases h
          · cases h; repeat (first | (intro _; rfl) | (intro hc; cases hc) | apply hite)

private theorem execRtSigaction_read_indep {s : X86.State} {m₂ : X86.Memory}
    (hnr : s.readReg64 .rax = __NR_rt_sigaction)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execRtSigaction s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (liftHandler AsmCore.execRtSigaction s)) a → s.mem.read8 a = m₂.read8 a) :
    SameResultNonMem (AsmCore.execRtSigaction x86Abi (x86Args s) s.mem s.os)
      (AsmCore.execRtSigaction x86Abi (x86Args (s.setMem m₂)) (s.setMem m₂).mem (s.setMem m₂).os) := by
  have hst' : (liftHandler AsmCore.execRtSigaction s).status = .Running := by
    cases hs : (liftHandler AsmCore.execRtSigaction s).status with
    | Running => rfl
    | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_rt_sigaction] at hnovt
  unfold AsmCore.execRtSigaction; dsimp only [x86Args, CpuState.setMem, CpuState.readReg64]
  have hap := allPerm_eq_of_samePerms hp
  have hcr := canRead_eq_of_samePerms hp
  have hcw := canWrite_eq_of_samePerms hp
  simp only [hap, hcr, hcw]
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  by_cases ha1 : (s.regs.get .rsi == 0#64) = true
  · simp only [ha1, ↓reduceIte]
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
    exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl)
      (sameResultNonMem_ite (sameResultNonMem_ite (sameResultNonMem_trap rfl) (sameResultNonMem_retVal rfl rfl))
        (sameResultNonMem_retVal rfl rfl))
  · have hcr1 : s.mem.canRead (s.readReg64 .rsi) 32 = true := by
      unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt
      simp only [__NR_rt_sigaction, BitVec.toNat_ofNat, CpuState.readReg64, ha1, Bool.false_eq_true, ↓reduceIte] at hnovt
      cases hc : s.mem.canRead (s.regs.get .rsi) 32 with
      | true => exact hc
      | false => simp [hc] at hnovt
    have hbytes : ∀ a, InSpan (s.regs.get .rsi) 32 a → s.mem.read8 a = m₂.read8 a := fun a hsp =>
      hag a ⟨s.readReg64 .rsi, 32, by unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_rt_sigaction, CpuState.readReg64, ha1, show s.mem.canRead (s.regs.get .rsi) 32 = true from hcr1], hsp⟩
    have hr0 : s.mem.read64 (s.regs.get .rsi) = m₂.read64 (s.regs.get .rsi) :=
      read64_eq_of_agree (fun a h => hbytes a (inSpan_mono (by omega) h))
    have hr1 : s.mem.read64 (s.regs.get .rsi + 8#64) = m₂.read64 (s.regs.get .rsi + 8#64) :=
      read64_eq_of_agree (fun a h => hbytes a (inSpan_shift (off := 8) (by omega) h))
    have hr2 : s.mem.read64 (s.regs.get .rsi + 16#64) = m₂.read64 (s.regs.get .rsi + 16#64) :=
      read64_eq_of_agree (fun a h => hbytes a (inSpan_shift (off := 16) (by omega) h))
    have hr3 : s.mem.read64 (s.regs.get .rsi + 24#64) = m₂.read64 (s.regs.get .rsi + 24#64) :=
      read64_eq_of_agree (fun a h => hbytes a (inSpan_shift (off := 24) (by omega) h))
    simp only [hr0, hr1, hr2, hr3]
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
    exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl)
      (sameResultNonMem_ite (sameResultNonMem_ite (sameResultNonMem_trap rfl) (sameResultNonMem_retVal rfl rfl))
        (sameResultNonMem_retVal rfl rfl))

private theorem execRtSigprocmask_read_indep {s : X86.State} {m₂ : X86.Memory}
    (hnr : s.readReg64 .rax = __NR_rt_sigprocmask)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execRtSigprocmask s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (liftHandler AsmCore.execRtSigprocmask s)) a → s.mem.read8 a = m₂.read8 a) :
    SameResultNonMem (AsmCore.execRtSigprocmask x86Abi (x86Args s) s.mem s.os)
      (AsmCore.execRtSigprocmask x86Abi (x86Args (s.setMem m₂)) (s.setMem m₂).mem (s.setMem m₂).os) := by
  have hst' : (liftHandler AsmCore.execRtSigprocmask s).status = .Running := by
    cases hs : (liftHandler AsmCore.execRtSigprocmask s).status with
    | Running => rfl
    | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_rt_sigprocmask] at hnovt
  unfold AsmCore.execRtSigprocmask; dsimp only [x86Args, CpuState.setMem, CpuState.readReg64]
  have hap := allPerm_eq_of_samePerms hp
  have hcr := canRead_eq_of_samePerms hp
  have hcw := canWrite_eq_of_samePerms hp
  simp only [hap, hcr, hcw]
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  have hret_eq :
      (if s.regs.get .rdx == 0#64 then (s.mem, 0#64)
       else if !decide ((s.regs.get .rdx).toNat + 8 ≤ x86Abi.userVaLimit.toNat) || !m₂.canWrite (s.regs.get .rdx) 8 then (s.mem, EFAULT_RET)
       else (s.mem.writeBytes (s.regs.get .rdx) (leBytes64 s.os.sigMask), 0#64)).2 =
      (if s.regs.get .rdx == 0#64 then (m₂, 0#64)
       else if !decide ((s.regs.get .rdx).toNat + 8 ≤ x86Abi.userVaLimit.toNat) || !m₂.canWrite (s.regs.get .rdx) 8 then (m₂, EFAULT_RET)
       else (m₂.writeBytes (s.regs.get .rdx) (leBytes64 s.os.sigMask), 0#64)).2 := by
    by_cases h1 : (s.regs.get .rdx == 0#64) = true
    · rw [ite_of_pos h1, ite_of_pos h1]
    · rw [ite_of_neg h1, ite_of_neg h1]
      by_cases h2 : (!decide ((s.regs.get .rdx).toNat + 8 ≤ x86Abi.userVaLimit.toNat) || !m₂.canWrite (s.regs.get .rdx) 8) = true
      · rw [ite_of_pos h2, ite_of_pos h2]
      · rw [ite_of_neg h2, ite_of_neg h2]
  by_cases ha1 : (s.regs.get .rsi == 0#64) = true
  · simp only [ha1, ↓reduceIte]
    apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl hret_eq
    apply sameResultNonMem_ite
    · apply sameResultNonMem_ite; · exact ⟨rfl, rfl, hret_eq, rfl, rfl⟩
      apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl hret_eq
      exact ⟨rfl, rfl, hret_eq, rfl, rfl⟩
    · exact ⟨rfl, rfl, hret_eq, rfl, rfl⟩
  · have hcr1 : s.mem.canRead (s.readReg64 .rsi) 8 = true := by
      unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt
      simp only [__NR_rt_sigprocmask, BitVec.toNat_ofNat, CpuState.readReg64, ha1, Bool.false_eq_true, ↓reduceIte] at hnovt
      cases hc : s.mem.canRead (s.regs.get .rsi) 8 with
      | true => exact hc
      | false => simp [hc] at hnovt
    have hr0 : s.mem.read64 (s.regs.get .rsi) = m₂.read64 (s.regs.get .rsi) :=
      read64_eq_of_agree (fun a hsp => hag a ⟨s.readReg64 .rsi, 8, by
        unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_rt_sigprocmask, CpuState.readReg64, ha1, show s.mem.canRead (s.regs.get .rsi) 8 = true from hcr1], hsp⟩)
    rw [ite_of_neg ha1, ite_of_neg ha1]; simp only [hr0]
    apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl hret_eq
    apply sameResultNonMem_ite
    · apply sameResultNonMem_ite; · exact ⟨rfl, rfl, hret_eq, rfl, rfl⟩
      apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl hret_eq
      exact ⟨rfl, rfl, hret_eq, rfl, rfl⟩
    · exact ⟨rfl, rfl, hret_eq, rfl, rfl⟩

private theorem execSigaltstack_read_indep {s : X86.State} {m₂ : X86.Memory}
    (hnr : s.readReg64 .rax = __NR_sigaltstack)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execSigaltstack s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (liftHandler AsmCore.execSigaltstack s)) a → s.mem.read8 a = m₂.read8 a) :
    SameResultNonMem (AsmCore.execSigaltstack x86Abi (x86Args s) s.mem s.os)
      (AsmCore.execSigaltstack x86Abi (x86Args (s.setMem m₂)) (s.setMem m₂).mem (s.setMem m₂).os) := by
  have hst' : (liftHandler AsmCore.execSigaltstack s).status = .Running := by
    cases hs : (liftHandler AsmCore.execSigaltstack s).status with
    | Running => rfl
    | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_sigaltstack] at hnovt
  unfold AsmCore.execSigaltstack; dsimp only [x86Args, CpuState.setMem, CpuState.readReg64]
  have hap := allPerm_eq_of_samePerms hp
  have hcr := canRead_eq_of_samePerms hp
  have hcw := canWrite_eq_of_samePerms hp
  simp only [hap, hcr, hcw]
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
  apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
  by_cases ha0 : (s.regs.get .rdi == 0#64) = true
  · have ha0' : (s.regs.get .rdi != 0#64) = false := by simpa using ha0
    simp only [ha0, ha0', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
    exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl)
      (sameResultNonMem_ite (sameResultNonMem_ite (sameResultNonMem_trap rfl) (sameResultNonMem_retVal rfl rfl))
        (sameResultNonMem_retVal rfl rfl))
  · have hcr1 : s.mem.canRead (s.readReg64 .rdi) 24 = true := by
      unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt
      simp only [__NR_sigaltstack, BitVec.toNat_ofNat, CpuState.readReg64, ha0, Bool.false_eq_true, ↓reduceIte] at hnovt
      cases hc : s.mem.canRead (s.regs.get .rdi) 24 with
      | true => exact hc
      | false => simp [hc] at hnovt
    have hbytes : ∀ a, InSpan (s.regs.get .rdi) 24 a → s.mem.read8 a = m₂.read8 a := fun a hsp =>
      hag a ⟨s.readReg64 .rdi, 24, by unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_sigaltstack, CpuState.readReg64, ha0, show s.mem.canRead (s.regs.get .rdi) 24 = true from hcr1], hsp⟩
    have hr0 : s.mem.read64 (s.regs.get .rdi) = m₂.read64 (s.regs.get .rdi) :=
      read64_eq_of_agree (fun a h => hbytes a (inSpan_mono (by omega) h))
    have hr1 : s.mem.read32 (s.regs.get .rdi + 8#64) = m₂.read32 (s.regs.get .rdi + 8#64) :=
      read32_eq_of_agree (fun a h => hbytes a (inSpan_shift (off := 8) (by omega) h))
    have hr2 : s.mem.read64 (s.regs.get .rdi + 16#64) = m₂.read64 (s.regs.get .rdi + 16#64) :=
      read64_eq_of_agree (fun a h => hbytes a (inSpan_shift (off := 16) (by omega) h))
    simp only [hr0, hr1, hr2]
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
    apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
    exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl)
      (sameResultNonMem_ite (sameResultNonMem_ite (sameResultNonMem_trap rfl) (sameResultNonMem_retVal rfl rfl))
        (sameResultNonMem_retVal rfl rfl))

private theorem execReadv_read_indep {s : X86.State} {m₂ : X86.Memory}
    (hnr : s.readReg64 .rax = __NR_readv)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execReadv s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (liftHandler AsmCore.execReadv s)) a → s.mem.read8 a = m₂.read8 a) :
    SameResultNonMem (AsmCore.execReadv x86Abi (x86Args s) s.mem s.os)
      (AsmCore.execReadv x86Abi (x86Args (s.setMem m₂)) (s.setMem m₂).mem (s.setMem m₂).os) := by
  have hst' : (liftHandler AsmCore.execReadv s).status = .Running := by
    cases hs : (liftHandler AsmCore.execReadv s).status with
    | Running => rfl
    | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_readv] at hnovt
  have hle1024 : ¬ (s.readReg32 .rdx).toNat > 1024 := by
    intro hgt; unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_readv, hgt] at hnovt
  cases hiov : readLogicalIovecsAux s.mem (s.readReg64 .rsi) (s.readReg32 .rdx).toNat with
  | none => unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_readv, hle1024, hiov] at hnovt
  | some iovs =>
    have hiov2 : readLogicalIovecsAux m₂ (s.readReg64 .rsi) (s.readReg32 .rdx).toNat = some iovs := by
      apply readLogicalIovecsAux_eq_of_agree hp _ _ iovs hiov
      intro a hsp
      have hpos : (s.readReg32 .rdx).toNat > 0 := by rcases hsp with ⟨i, hi, _⟩; omega
      apply hag a
      refine ⟨s.readReg64 .rsi, 16 * (s.readReg32 .rdx).toNat, ?_, hsp⟩
      unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_readv, hle1024, hiov, hpos]
    have hri1 := readLogicalIovecsAux_to_readIovecs s.mem s.os _ _ iovs hiov
    have hri2 := readLogicalIovecsAux_to_readIovecs m₂ s.os _ _ iovs hiov2
    have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
    have hmem2 : (s.setMem m₂).mem = m₂ := rfl
    have hos2 : (s.setMem m₂).os = s.os := rfl
    rw [hargs, hmem2, hos2]
    unfold AsmCore.execReadv AsmCore.execRwvCommon; dsimp only
    apply sameResultNonMem_ite
    · apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
      apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
      apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
      have hri1' : readIovecs s.mem s.os (x86Args s).a1 ((x86Args s).a2.truncate 32).toNat = .ok iovs := hri1
      have hri2' : readIovecs m₂ s.os (x86Args s).a1 ((x86Args s).a2.truncate 32).toNat = .ok iovs := hri2
      rw [hri1', hri2']; dsimp only
      apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
      apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
      exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl) (sameResultNonMem_trap rfl)
    · rcases (execRead_read_indep { x86Args s with a1 := 0#64, a2 := 0#64 } hp s.os).1 with ⟨hos0, hst0, hret0, hwr0, hap0⟩
      rw [← hst0]
      cases (AsmCore.execRead x86Abi { x86Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).status with
      | Running =>
        simp only [← hret0]
        apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
        apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
        apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
        apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
        have hri1' : readIovecs s.mem s.os (x86Args s).a1 ((x86Args s).a2.truncate 32).toNat = .ok iovs := hri1
        have hri2' : readIovecs m₂ s.os (x86Args s).a1 ((x86Args s).a2.truncate 32).toNat = .ok iovs := hri2
        rw [hri1', hri2']; dsimp only
        apply sameResultNonMem_ite; · exact sameResultNonMem_trap rfl
        apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
        apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
        cases s.os.fs.lookupFd _ with
        | errno _ => exact sameResultNonMem_retVal rfl rfl
        | trap _ => exact sameResultNonMem_trap rfl
        | ok p =>
          rcases p with ⟨_, _⟩; dsimp only
          apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact execIovLoop_read_indep (x86Args s) iovs hp s.os 0
      | _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem execWritev_read_indep {s : X86.State} {m₂ : X86.Memory}
    (hnr : s.readReg64 .rax = __NR_writev)
    (hnovt : X86.Effect.varTime ∉ linuxSvcEffects s (liftHandler AsmCore.execWritev s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (liftHandler AsmCore.execWritev s)) a → s.mem.read8 a = m₂.read8 a) :
    SameResultNonMem (AsmCore.execWritev x86Abi (x86Args s) s.mem s.os)
      (AsmCore.execWritev x86Abi (x86Args (s.setMem m₂)) (s.setMem m₂).mem (s.setMem m₂).os) := by
  have hst' : (liftHandler AsmCore.execWritev s).status = .Running := by
    cases hs : (liftHandler AsmCore.execWritev s).status with
    | Running => rfl
    | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_writev] at hnovt
  have hnefd : isEventfdTarget s.os (s.readReg32 .rdi) = false := by
    cases hefd : isEventfdTarget s.os (s.readReg32 .rdi) with
    | false => rfl
    | true => unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_writev, hefd] at hnovt
  have hle1024 : ¬ (s.readReg32 .rdx).toNat > 1024 := by
    intro hgt; unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_writev, hnefd, hgt] at hnovt
  cases hiov : readLogicalIovecsAux s.mem (s.readReg64 .rsi) (s.readReg32 .rdx).toNat with
  | none => unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_writev, hnefd, hle1024, hiov] at hnovt
  | some iovs =>
    have hiov2 : readLogicalIovecsAux m₂ (s.readReg64 .rsi) (s.readReg32 .rdx).toNat = some iovs := by
      apply readLogicalIovecsAux_eq_of_agree hp _ _ iovs hiov
      intro a hsp
      have hpos : (s.readReg32 .rdx).toNat > 0 := by rcases hsp with ⟨i, hi, _⟩; omega
      apply hag a
      refine ⟨s.readReg64 .rsi, 16 * (s.readReg32 .rdx).toNat, ?_, hsp⟩
      unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_writev, hnefd, hle1024, hiov, hpos]
    have hri1 := readLogicalIovecsAux_to_readIovecs s.mem s.os _ _ iovs hiov
    have hri2 := readLogicalIovecsAux_to_readIovecs m₂ s.os _ _ iovs hiov2
    have hrun_r : (AsmCore.execWritev x86Abi (x86Args s) s.mem s.os).status = .Running := by
      simpa [liftHandler, applySyscallResult_status_eq] using hst'
    have hprobe : SameResultNonMem
        (AsmCore.execWrite x86Abi { x86Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os)
        (AsmCore.execWrite x86Abi { x86Args s with a1 := 0#64, a2 := 0#64 } m₂ s.os) :=
      execWrite_read_indep _ hp s.os hnefd (fun hrun0 hnslt0 hpos0 => by
        have hle0 := execWrite_props_aux _ s.mem s.os _ rfl hrun0 (by simpa using hnslt0)
        have hmin0 : min (0#64).toNat MAX_RW_COUNT = 0 := by decide
        rw [hmin0] at hle0; omega)
    rcases hprobe with ⟨hos0, hst0, hret0, hwr0, hap0⟩
    have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
    have hmem2 : (s.setMem m₂).mem = m₂ := rfl
    have hos2 : (s.setMem m₂).os = s.os := rfl
    rw [hargs, hmem2, hos2]
    have haux : ∀ r1 r2,
        r1 = AsmCore.execWritev x86Abi (x86Args s) s.mem s.os →
        r2 = AsmCore.execWritev x86Abi (x86Args s) m₂ s.os →
        r1.status = .Running → SameResultNonMem r1 r2 := by
      intro r1 r2 hr1 hr2 hr1run
      have hr1_orig := hr1
      unfold AsmCore.execWritev AsmCore.execRwvCommon at hr1 hr2; dsimp only at hr1 hr2
      rcases eq_ite_cases hr1 with ⟨hefd, _⟩ | ⟨hefd, hr1⟩
      · exfalso
        have h := hnefd
        unfold isEventfdTarget at h
        dsimp only [x86Args, CpuState.readReg32, CpuState.readReg64] at hefd h
        cases hlk : s.os.fs.lookupFd ((s.regs.get .rdi).truncate 32) with
        | ok p =>
          rcases p with ⟨_, desc⟩
          rw [hlk] at hefd h
          cases desc
          dsimp only at hefd h
          split at hefd
          · simp_all
          · simp at hefd
        | errno _ | trap _ => rw [hlk] at hefd; simp at hefd
      rw [ite_of_neg hefd] at hr2
      rw [← hst0] at hr2
      cases hps : (AsmCore.execWrite x86Abi { x86Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).status with
      | Running =>
        rw [hps] at hr1 hr2; simp only [← hret0] at hr2; dsimp only at hr1 hr2
        rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨c, hr1⟩
        · rw [ite_of_pos c] at hr2; subst hr1 hr2; exact sameResultNonMem_retVal rfl rfl
        rw [ite_of_neg c] at hr2
        rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨c, hr1⟩; · rw [ite_of_pos c] at hr2; subst hr1 hr2; exact sameResultNonMem_retVal rfl rfl
        rw [ite_of_neg c] at hr2
        rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨c, hr1⟩; · rw [ite_of_pos c] at hr2; subst hr1 hr2; exact sameResultNonMem_retVal rfl rfl
        rw [ite_of_neg c] at hr2
        rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨c, hr1⟩; · rw [ite_of_pos c] at hr2; subst hr1 hr2; exact sameResultNonMem_retVal rfl rfl
        rw [ite_of_neg c] at hr2
        have hri1' : readIovecs s.mem s.os (x86Args s).a1 ((x86Args s).a2.truncate 32).toNat = .ok iovs := hri1
        have hri2' : readIovecs m₂ s.os (x86Args s).a1 ((x86Args s).a2.truncate 32).toNat = .ok iovs := hri2
        rw [hri1'] at hr1; rw [hri2'] at hr2; dsimp only at hr1 hr2
        rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨hmax, hr1⟩; · rw [ite_of_pos c] at hr2; subst hr1 hr2; exact sameResultNonMem_trap rfl
        rw [ite_of_neg hmax] at hr2
        rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨c, hr1⟩; · rw [ite_of_pos c] at hr2; subst hr1 hr2; exact sameResultNonMem_retVal rfl rfl
        rw [ite_of_neg c] at hr2
        rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨c, hr1⟩; · rw [ite_of_pos c] at hr2; subst hr1 hr2; exact sameResultNonMem_retVal rfl rfl
        rw [ite_of_neg c] at hr2
        cases hlk : s.os.fs.lookupFd ((x86Args s).a0.truncate 32) with
        | errno _ => rw [hlk] at hr1 hr2; subst hr1 hr2; exact sameResultNonMem_retVal rfl rfl
        | trap _ => rw [hlk] at hr1 hr2; subst hr1 hr2; exact sameResultNonMem_trap rfl
        | ok p =>
          rcases p with ⟨_, desc⟩; rw [hlk] at hr1 hr2; dsimp only at hr1 hr2
          rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨c, hr1⟩; · rw [ite_of_pos c] at hr2; subst hr1 hr2; exact sameResultNonMem_retVal rfl rfl
          rw [ite_of_neg c] at hr2
          have hloop_case : ∀ (segs' : List (BitVec 64 × BitVec 64)),
              (segs'.map fun q => q.2.toNat).sum ≤ MAX_RW_COUNT →
              (∀ n a, InReadFootprint (iovTransferEvents (DivW := X86DivW) false segs' n) a →
                InReadFootprint (iovTransferEvents (DivW := X86DivW) false iovs n) a) →
              r1 = execIovLoop AsmCore.execWrite x86Abi (x86Args s) s.mem s.os 0 segs' →
              r2 = execIovLoop AsmCore.execWrite x86Abi (x86Args s) m₂ s.os 0 segs' →
              SameResultNonMem r1 r2 := by
            intro segs' hsb hsub hr1' hr2'
            have hr1_eq_wv : AsmCore.execWritev x86Abi (x86Args s) s.mem s.os =
                execIovLoop AsmCore.execWrite x86Abi (x86Args s) s.mem s.os 0 segs' :=
              hr1_orig.symm.trans hr1'
            subst hr1' hr2'
            apply execIovLoop_write_read_indep (x86Args s) segs' hp s.os 0 hnefd (by omega) hr1run
            intro a ha
            have ha' := hsub _ a ha
            apply hag a
            have hwr := execIovLoop_writeRet_of_running AsmCore.execWrite (x86Args s) segs' s.mem s.os 0 hr1run
            have hrax' : (liftHandler AsmCore.execWritev s).readReg64 .rax =
                (execIovLoop AsmCore.execWrite x86Abi (x86Args s) s.mem s.os 0 segs').ret := by
              unfold liftHandler; rw [hr1_eq_wv]; exact applySyscallResult_readReg64_rax hwr
            rcases ha' with ⟨ea, n, hmem_ev, hsp⟩
            refine ⟨ea, n, ?_, hsp⟩
            unfold linuxSvcEffects; rw [hst', hnr, hrax']
            simp only [__NR_writev, hnefd, Bool.false_eq_true, ↓reduceIte, hle1024, hiov, Nat.sub_zero] at hmem_ev ⊢
            exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hmem_ev))
          rcases eq_ite_cases hr1 with ⟨c, hr1⟩ | ⟨c, hr1⟩
          · rw [ite_of_pos c] at hr2
            cases hrl : s.os.rlimits.rlimFsize with
            | none =>
              rw [hrl] at hr1 hr2; exact hloop_case iovs (by omega) (fun _ _ h => h) hr1 hr2
            | some lim =>
              rw [hrl] at hr1 hr2; dsimp only at hr1 hr2
              rcases eq_ite_cases hr1 with ⟨hge, hr1⟩ | ⟨hge, hr1⟩
              · rw [ite_of_pos hge] at hr2; subst hr1 hr2
                unfold AsmCore.fsizeExceededResult; dsimp only
                apply sameResultNonMem_ite; · exact sameResultNonMem_retVal rfl rfl
                apply sameResultNonMem_ite; · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                exact sameResultNonMem_trap rfl
              · rw [ite_of_neg hge] at hr2
                exact hloop_case (AsmCore.truncateIovecs iovs (lim - s.os.fs.writePos desc))
                  (Nat.le_trans (truncateIovecs_sum_le _ _) (by omega))
                  (fun n a h => inReadFootprint_iovTransferEvents_truncate iovs _ n a h) hr1 hr2
          · rw [ite_of_neg c] at hr2
            exact hloop_case iovs (by omega) (fun _ _ h => h) hr1 hr2
      | _ => rw [hps] at hr1 hr2; subst hr1 hr2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact haux _ _ rfl rfl hrun_r

/-- **Non-VM Memory Read-Footprint Completeness** for `X86.linuxSvcEffects` vs
    `X86.Syscall.standard`: across ALL 32 non-VM modeled syscalls + unmodeled numbers whose
    `linuxSvcEffects` is `.varTime`-free, if `m₂` shares `SameMemPerms s.mem m₂` and agrees on
    every byte in `InReadFootprint (linuxSvcEffects s s')`, then `Syscall.standard` admits a
    post-state `s₂'` from `s.setMem m₂` with identical non-memory state (`SameNonMem s' s₂'`). -/
theorem syscall_standard_nonVm_read_footprint {s s' : X86.State} {m₂ : X86.Memory}
    (hstd : Syscall.standard s s')
    (hnonVm : isVmSyscall (s.readReg64 .rax) = false)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true)
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s s') a → s.mem.read8 a = m₂.read8 a) :
    ∃ s₂', Syscall.standard (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  have hnovt : X86.Effect.varTime ∉ linuxSvcEffects s s' :=
    (ctTrace?_isSome_iff_not_mem_varTime _).mp hct
  have hrax_eq : (s.setMem m₂).readReg64 .rax = s.readReg64 .rax := rfl
  cases standard_to_case hstd with
  | read hnr h =>
    rcases execReadRel_read_indep hp h with ⟨s₂', hrel, hsnm⟩
    exact ⟨s₂', standard_of_find? (by rw [hrax_eq, hnr]) rfl hrel, hsnm⟩
  | write hnr h =>
    subst h
    have hst'_w : (liftHandler AsmCore.execWrite s).status = .Running := by
      cases hs : (liftHandler AsmCore.execWrite s).status with
      | Running => rfl
      | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_write] at hnovt
    have hnefd : isEventfdTarget s.os (s.readReg32 .rdi) = false := by
      cases hefd : isEventfdTarget s.os (s.readReg32 .rdi) with
      | false => rfl
      | true => unfold linuxSvcEffects at hnovt; rw [hst'_w, hnr] at hnovt; simp [__NR_write, hefd] at hnovt
    refine ⟨liftHandler AsmCore.execWrite (s.setMem m₂),
      standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem (execWrite_read_indep _ hp s.os hnefd fun hrun hnslt hpos a hsp => ?_)⟩
    apply hag a
    have hst' : (liftHandler AsmCore.execWrite s).status = .Running := hst'_w
    have hwr : (AsmCore.execWrite x86Abi (x86Args s) s.mem s.os).writeRet = true :=
      execWrite_writeRet_of_running (x86Args s) s.mem s.os hrun
    have hrax' : (liftHandler AsmCore.execWrite s).readReg64 .rax = (AsmCore.execWrite x86Abi (x86Args s) s.mem s.os).ret :=
      applySyscallResult_readReg64_rax hwr
    refine ⟨s.readReg64 .rsi, (AsmCore.execWrite x86Abi (x86Args s) s.mem s.os).ret.toNat, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hrax']
    simp [__NR_write, hnefd, hpos, show (AsmCore.execWrite x86Abi (x86Args s) s.mem s.os).ret.slt 0#64 = false by simpa using hnslt]
  | exit hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execExit (s.setMem m₂),
      standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | exitGroup hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execExit (s.setMem m₂),
      standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | open_ hnr h =>
    subst h
    have hst' : (liftHandler execOpen s).status = .Running := by
      cases hs : (liftHandler execOpen s).status with
      | Running => rfl
      | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_open] at hnovt
    cases hcs : readLogicalCStringAux s.mem (s.readReg64 .rdi) 4096 [] with
    | none => unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_open, hcs] at hnovt
    | some path =>
      have hcs2 : readLogicalCStringAux m₂ (s.readReg64 .rdi) 4096 [] = some path := by
        apply readLogicalCStringAux_eq_of_agree hp _ 4096 [] path hcs
        intro a hsp; apply hag a
        refine ⟨s.readReg64 .rdi, path.length + 1, ?_, by simpa using hsp⟩
        unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_open, hcs]
      have h1 : readCString s.mem (s.readReg64 .rdi) = .ok path :=
        readLogicalCStringAux_to_readCStringAux s.mem _ 4096 [] path hcs
      have h2 : readCString m₂ (s.readReg64 .rdi) = .ok path :=
        readLogicalCStringAux_to_readCStringAux m₂ _ 4096 [] path hcs2
      refine ⟨liftHandler execOpen (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
        applySyscallResult_sameNonMem ?_⟩
      have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
      have hmem2 : (s.setMem m₂).mem = m₂ := rfl
      have hos2 : (s.setMem m₂).os = s.os := rfl
      rw [hargs, hmem2, hos2]
      unfold execOpen AsmCore.execOpenat; dsimp only [x86Args]
      cases AsmCore.checkOpenFlags x86Abi _ with
      | some v =>
        cases v with
        | opened _ _ p => cases p <;> exact sameResultNonMem_retVal rfl rfl
        | errno _ => exact sameResultNonMem_retVal rfl rfl
        | trap _ => exact sameResultNonMem_trap rfl
      | none =>
        rw [h1, h2]; dsimp only
        cases AsmCore.openatPure x86Abi s.os.fs _ path _ _ 0#64 with
        | opened _ _ p => cases p <;> exact sameResultNonMem_retVal rfl rfl
        | errno _ => exact sameResultNonMem_retVal rfl rfl
        | trap _ => exact sameResultNonMem_trap rfl
  | openat hnr h =>
    subst h
    have hst' : (liftHandler AsmCore.execOpenat s).status = .Running := by
      cases hs : (liftHandler AsmCore.execOpenat s).status with
      | Running => rfl
      | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_openat] at hnovt
    cases hcs : readLogicalCStringAux s.mem (s.readReg64 .rsi) 4096 [] with
    | none => unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_openat, hcs] at hnovt
    | some path =>
      have hcs2 : readLogicalCStringAux m₂ (s.readReg64 .rsi) 4096 [] = some path := by
        apply readLogicalCStringAux_eq_of_agree hp _ 4096 [] path hcs
        intro a hsp; apply hag a
        refine ⟨s.readReg64 .rsi, path.length + 1, ?_, by simpa using hsp⟩
        unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_openat, hcs]
      have h1 := readLogicalCStringAux_to_readCStringAux s.mem _ 4096 [] path hcs
      have h2 := readLogicalCStringAux_to_readCStringAux m₂ _ 4096 [] path hcs2
      refine ⟨liftHandler AsmCore.execOpenat (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
        applySyscallResult_sameNonMem ?_⟩
      have hargs : x86Args (s.setMem m₂) = x86Args s := rfl
      have hmem2 : (s.setMem m₂).mem = m₂ := rfl
      have hos2 : (s.setMem m₂).os = s.os := rfl
      rw [hargs, hmem2, hos2]
      unfold AsmCore.execOpenat; dsimp only [x86Args]
      cases AsmCore.checkOpenFlags x86Abi _ with
      | some v =>
        cases v with
        | opened _ _ p => cases p <;> exact sameResultNonMem_retVal rfl rfl
        | errno _ => exact sameResultNonMem_retVal rfl rfl
        | trap _ => exact sameResultNonMem_trap rfl
      | none =>
        have h1' : readCString s.mem (s.readReg64 .rsi) = .ok path := h1
        have h2' : readCString m₂ (s.readReg64 .rsi) = .ok path := h2
        dsimp only; rw [h1', h2']; dsimp only
        cases AsmCore.openatPure x86Abi s.os.fs _ path _ _ 0#64 with
        | opened _ _ p => cases p <;> exact sameResultNonMem_retVal rfl rfl
        | errno _ => exact sameResultNonMem_retVal rfl rfl
        | trap _ => exact sameResultNonMem_trap rfl
  | close hnr h =>
    subst h
    refine ⟨liftHandler AsmCore.execClose (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ?_⟩
    unfold AsmCore.execClose; dsimp only [x86Args, CpuState.setMem, CpuState.readReg64]
    cases s.os.fs.lookupFd _ with
    | errno _ => exact sameResultNonMem_retVal rfl rfl
    | trap _ => exact sameResultNonMem_trap rfl
    | ok p =>
      rcases p with ⟨_, desc⟩; dsimp only
      cases desc.kind <;> first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl
  | stat hnr h =>
    subst h
    have hst' : (liftHandler execStat s).status = .Running := by
      cases hs : (liftHandler execStat s).status with
      | Running => rfl
      | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_stat] at hnovt
    cases hcs : readLogicalCStringAux s.mem (s.readReg64 .rdi) 4096 [] with
    | none => unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_stat, hcs] at hnovt
    | some path =>
      have hcs2 : readLogicalCStringAux m₂ (s.readReg64 .rdi) 4096 [] = some path := by
        apply readLogicalCStringAux_eq_of_agree hp _ 4096 [] path hcs
        intro a hsp; apply hag a
        refine ⟨s.readReg64 .rdi, path.length + 1, ?_, by simpa using hsp⟩
        unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_stat, hcs]
      exact ⟨liftHandler execStat (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
        applySyscallResult_sameNonMem (execNewfstatat_read_indep _ hp s.os path
          (readLogicalCStringAux_to_readCStringAux s.mem _ 4096 [] path hcs)
          (readLogicalCStringAux_to_readCStringAux m₂ _ 4096 [] path hcs2))⟩
  | fstat hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execFstat (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem (execFstat_read_indep _ hp s.os)⟩
  | lstat hnr h =>
    subst h
    have hst' : (liftHandler execLstat s).status = .Running := by
      cases hs : (liftHandler execLstat s).status with
      | Running => rfl
      | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_lstat] at hnovt
    cases hcs : readLogicalCStringAux s.mem (s.readReg64 .rdi) 4096 [] with
    | none => unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_lstat, hcs] at hnovt
    | some path =>
      have hcs2 : readLogicalCStringAux m₂ (s.readReg64 .rdi) 4096 [] = some path := by
        apply readLogicalCStringAux_eq_of_agree hp _ 4096 [] path hcs
        intro a hsp; apply hag a
        refine ⟨s.readReg64 .rdi, path.length + 1, ?_, by simpa using hsp⟩
        unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_lstat, hcs]
      exact ⟨liftHandler execLstat (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
        applySyscallResult_sameNonMem (execNewfstatat_read_indep _ hp s.os path
          (readLogicalCStringAux_to_readCStringAux s.mem _ 4096 [] path hcs)
          (readLogicalCStringAux_to_readCStringAux m₂ _ 4096 [] path hcs2))⟩
  | newfstatat hnr h =>
    subst h
    have hst' : (liftHandler execNewfstatat s).status = .Running := by
      cases hs : (liftHandler execNewfstatat s).status with
      | Running => rfl
      | _ => unfold linuxSvcEffects at hnovt; rw [hs, hnr] at hnovt; simp [__NR_newfstatat] at hnovt
    by_cases hnull : (s.readReg64 .rsi == 0#64 && (s.readReg32 .r10 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) = true
    · have hnull' : ((x86Args s).a1 == 0#64 && ((x86Args s).a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) = true := hnull
      exact ⟨liftHandler execNewfstatat (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
        applySyscallResult_sameNonMem (execNewfstatat_read_indep_gen _ hp s.os "" (by simp [hnull']) (by simp [hnull']))⟩
    · have hnullf := Bool.eq_false_iff.mpr hnull
      cases hcs : readLogicalCStringAux s.mem (s.readReg64 .rsi) 4096 [] with
      | none => unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [__NR_newfstatat, hnullf, hcs] at hnovt
      | some path =>
        have hcs2 : readLogicalCStringAux m₂ (s.readReg64 .rsi) 4096 [] = some path := by
          apply readLogicalCStringAux_eq_of_agree hp _ 4096 [] path hcs
          intro a hsp; apply hag a
          refine ⟨s.readReg64 .rsi, path.length + 1, ?_, by simpa using hsp⟩
          unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_newfstatat, hnullf, hcs]
        exact ⟨liftHandler execNewfstatat (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
          applySyscallResult_sameNonMem (execNewfstatat_read_indep _ hp s.os path
            (readLogicalCStringAux_to_readCStringAux s.mem _ 4096 [] path hcs)
            (readLogicalCStringAux_to_readCStringAux m₂ _ 4096 [] path hcs2))⟩
  | lseek hnr h =>
    subst h
    refine ⟨liftHandler AsmCore.execLseek (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ?_⟩
    unfold AsmCore.execLseek; dsimp only [x86Args, CpuState.setMem, CpuState.readReg64]
    cases s.os.fs.lookupFd _ with
    | errno _ => exact sameResultNonMem_retVal rfl rfl
    | trap _ => exact sameResultNonMem_trap rfl
    | ok p =>
      rcases p with ⟨fd, desc⟩; dsimp only
      apply sameResultNonMem_ite
      · cases s.os.fs.stdioKindOf fd desc with
        | pipe | tty => exact sameResultNonMem_retVal rfl rfl
        | regFile =>
          dsimp only
          apply sameResultNonMem_ite
          · exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl) (sameResultNonMem_trap rfl)
          · by_cases hw1 : ((s.regs.get .rdx).truncate 32 == SEEK_SET) = true
            · rw [ite_of_pos hw1]; dsimp only
              repeat (first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl | apply sameResultNonMem_ite)
            · rw [ite_of_neg hw1]
              by_cases hw2 : ((s.regs.get .rdx).truncate 32 == SEEK_CUR) = true
              · rw [ite_of_pos hw2]; dsimp only
                repeat (first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl | apply sameResultNonMem_ite)
              · rw [ite_of_neg hw2]
                by_cases hw3 : ((s.regs.get .rdx).truncate 32 == SEEK_END) = true
                · rw [ite_of_pos hw3]; dsimp only
                  repeat (first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl | apply sameResultNonMem_ite)
                · rw [ite_of_neg hw3]; dsimp only; exact sameResultNonMem_retVal rfl rfl
      · repeat (first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl | apply sameResultNonMem_ite)
        by_cases hw1 : ((s.regs.get .rdx).truncate 32 == SEEK_SET) = true
        · rw [ite_of_pos hw1]; dsimp only
          repeat (first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl | apply sameResultNonMem_ite)
        · rw [ite_of_neg hw1]
          by_cases hw2 : ((s.regs.get .rdx).truncate 32 == SEEK_CUR) = true
          · rw [ite_of_pos hw2]; dsimp only
            repeat (first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl | apply sameResultNonMem_ite)
          · rw [ite_of_neg hw2]
            by_cases hw3 : ((s.regs.get .rdx).truncate 32 == SEEK_END) = true
            · rw [ite_of_pos hw3]; dsimp only
              repeat (first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl | apply sameResultNonMem_ite)
            · rw [ite_of_neg hw3]; dsimp only; exact sameResultNonMem_retVal rfl rfl
  | pread64 hnr h =>
    rcases execPread64Rel_read_indep hp h with ⟨s₂', hrel, hsame⟩
    exact ⟨s₂', standard_of_find? (by rw [hrax_eq, hnr]) rfl hrel, hsame⟩
  | readv hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execReadv (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem (execReadv_read_indep hnr hnovt hp hag)⟩
  | writev hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execWritev (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem (execWritev_read_indep hnr hnovt hp hag)⟩
  | fcntl hnr h =>
    subst h
    refine ⟨liftHandler AsmCore.execFcntl (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ?_⟩
    unfold AsmCore.execFcntl; dsimp only [x86Args, CpuState.setMem, CpuState.readReg64]
    cases s.os.fs.lookupFdSlot _ with
    | errno _ => exact sameResultNonMem_retVal rfl rfl
    | trap _ => exact sameResultNonMem_trap rfl
    | ok p =>
      rcases p with ⟨_, _, _⟩; dsimp only
      repeat (first | exact sameResultNonMem_retVal rfl rfl | exact sameResultNonMem_trap rfl | apply sameResultNonMem_ite)
      · cases s.os.fs.allocFdFrom _ <;> exact sameResultNonMem_retVal rfl rfl
      · exact sameResultNonMem_ite (sameResultNonMem_retVal rfl rfl) (sameResultNonMem_trap rfl)
  | ioctl hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execIoctl (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem (execIoctl_read_indep _ hp s.os)⟩
  | poll hnr _ =>
    exfalso; unfold linuxSvcEffects at hnovt; rw [hnr] at hnovt
    cases hst : s'.status <;> simp [hst, __NR_poll] at hnovt
  | ppoll hnr _ =>
    exfalso; unfold linuxSvcEffects at hnovt; rw [hnr] at hnovt
    cases hst : s'.status <;> simp [hst, __NR_ppoll] at hnovt
  | brk hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_brk] at hnonVm
  | mmap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_mmap] at hnonVm
  | munmap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_munmap] at hnonVm
  | mprotect hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_mprotect] at hnonVm
  | mremap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_mremap] at hnonVm
  | madvise hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, __NR_madvise] at hnonVm
  | rtSigaction hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execRtSigaction (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem (execRtSigaction_read_indep hnr hnovt hp hag)⟩
  | rtSigprocmask hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execRtSigprocmask (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem (execRtSigprocmask_read_indep hnr hnovt hp hag)⟩
  | sigaltstack hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execSigaltstack (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem (execSigaltstack_read_indep hnr hnovt hp hag)⟩
  | tkill hnr h =>
    subst h
    refine ⟨liftHandler AsmCore.execTkill (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ?_⟩
    unfold AsmCore.execTkill; dsimp only [x86Args, CpuState.setMem, CpuState.readReg64]
    repeat (first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | apply sameResultNonMem_ite)
  | tgkill hnr h =>
    subst h
    refine ⟨liftHandler AsmCore.execTgkill (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ?_⟩
    unfold AsmCore.execTgkill; dsimp only [x86Args, CpuState.setMem, CpuState.readReg64]
    repeat (first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | apply sameResultNonMem_ite)
  | clockGettime hnr h =>
    rcases execClockGettimeRel_read_indep hp h with ⟨s₂', hrel, hsame⟩
    exact ⟨s₂', standard_of_find? (by rw [hrax_eq, hnr]) rfl hrel, hsame⟩
  | getrandom hnr h =>
    rcases execGetrandomRel_read_indep hp h with ⟨s₂', hrel, hsame⟩
    exact ⟨s₂', standard_of_find? (by rw [hrax_eq, hnr]) rfl hrel, hsame⟩
  | archPrctl hnr h =>
    subst h
    exact ⟨execArchPrctl (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      execArchPrctl_read_indep hp⟩
  | getpid hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execGetpid (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | gettid hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execGetpid (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | setTidAddress hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execSetTidAddress (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | futex hnr _ =>
    exfalso; unfold linuxSvcEffects at hnovt; rw [hnr] at hnovt
    cases hst : s'.status <;> simp [hst, __NR_futex] at hnovt
  | schedGetaffinity hnr h =>
    rcases execSchedGetaffinityRel_read_indep hp h with ⟨s₂', hrel, hsame⟩
    exact ⟨s₂', standard_of_find? (by rw [hrax_eq, hnr]) rfl hrel, hsame⟩
  | schedYield hnr h =>
    subst h
    exact ⟨liftHandler AsmCore.execSchedYield (s.setMem m₂), standard_of_find? (by rw [hrax_eq, hnr]) rfl rfl,
      applySyscallResult_sameNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | varTimeOnly hvt => exact absurd hvt hnovt
  | unmodeled hfind h =>
    subst h
    refine ⟨(s.setMem m₂).setStatus (.Exception "unmodeled syscall"), ?_,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    unfold Syscall.standard Syscall.dispatch; rw [hrax_eq, hfind]

/-- `evalSvcRel` / `wrapSvcState` corollary lifting non-VM read-footprint completeness to
    `Step.exec_svc` under `X86.Syscall.standard` (including Linux x86-64 `RCX`/`R11` havoc). -/
theorem evalSvcRel_standard_nonVm_read_footprint {s s' : X86.State} {m₂ : X86.Memory}
    (heval : evalSvcRel Syscall.standard s s')
    (hnonVm : isVmSyscall (s.readReg64 .rax) = false)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true)
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s s') a → s.mem.read8 a = m₂.read8 a) :
    ∃ s₂', evalSvcRel Syscall.standard (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  rcases heval with ⟨sRaw, rcx', r11', hstd, rfl⟩
  rw [linuxSvcEffects_writeReg64_rcx_r11, linuxSvcEffects_wrapSvcState] at hct hag
  rcases syscall_standard_nonVm_read_footprint hstd hnonVm hct hp hag with ⟨sRaw₂, hstd₂, hsame⟩
  refine ⟨((wrapSvcState (s.setMem m₂) sRaw₂).writeReg64 .rcx rcx').writeReg64 .r11 r11',
    ⟨sRaw₂, rcx', r11', hstd₂, rfl⟩, ?_⟩
  rcases hsame with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨by simp [wrapSvcState, CpuState.writeReg64, h1], h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-! ## 9. Payload Erasure & Syscall Fix Regression Witnesses -/

/-- `ctEffect?` erases secret byte contents on `.syscall (.write ...)` while preserving fd,
    byte-count length, and return value. -/
theorem ctEffect?_write_erases_secret_bytes (fd : BitVec 32) (bs₁ bs₂ : List (BitVec 8))
    (hlen : bs₁.length = bs₂.length) (ret : BitVec 64) :
    ctEffect? (DivW := X86DivW) (.syscall (.write fd (some bs₁) ret)) =
    ctEffect? (DivW := X86DivW) (.syscall (.write fd (some bs₂) ret)) := by
  simp [ctEffect?, hlen]

/-- Regression witness for `__NR_ioctl` (`16`): `TIOCGWINSZ` (`0x5413`) emits `.memWrite a2 8`,
    `TCGETS` (`0x5401`) emits `.memWrite a2 36`, and `FIONREAD` (`0x541B`) emits `.memWrite a2 4`
    when `ret = 0`. -/
theorem ioctl_tiocgwinsz_tcgets_fionread_exact (s s' : X86.State)
    (hst' : s'.status = .Running) (hnr : s.readReg64 .rax = __NR_ioctl)
    (hret : s'.readReg64 .rax = 0#64) :
    (s.readReg32 .rsi = 0x5413#32 →
      linuxSvcEffects s s' =
        [.svcObs __NR_ioctl [s.readReg64 .rdi, s.readReg64 .rsi, s.readReg64 .rdx],
         .memWrite (s.readReg64 .rdx) 8, .syscall (.other __NR_ioctl 0#64)]) ∧
    (s.readReg32 .rsi = 0x5401#32 →
      linuxSvcEffects s s' =
        [.svcObs __NR_ioctl [s.readReg64 .rdi, s.readReg64 .rsi, s.readReg64 .rdx],
         .memWrite (s.readReg64 .rdx) 36, .syscall (.other __NR_ioctl 0#64)]) ∧
    (s.readReg32 .rsi = 0x541B#32 →
      linuxSvcEffects s s' =
        [.svcObs __NR_ioctl [s.readReg64 .rdi, s.readReg64 .rsi, s.readReg64 .rdx],
         .memWrite (s.readReg64 .rdx) 4, .syscall (.other __NR_ioctl 0#64)]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (unfold linuxSvcEffects; rw [hst', hnr, hret, h]; simp [__NR_ioctl])

/-- Regression witness distinguishing `__NR_poll` (`7`, no `tmo_p` read/write) from `__NR_ppoll`
    (`271`, 16-byte `tmo_p` read, plus 16-byte `tmo_p` write on positive finite writable timeout
    with null `sigmask` vs no `tmo_p` write on zero timeout) and verifying both emit
    `.syscall (.ppoll ...)`. -/
theorem poll_no_tmo_vs_ppoll_with_tmo (s s' : X86.State)
    (hst' : s'.status = .Running) (hnfds : (s.readReg32 .rsi).toNat = 0)
    (htmo : s.readReg64 .rdx ≠ 0#64)
    (htmoNw : (s.readReg64 .rdx).toNat + 16 ≤ 2 ^ 64)
    (htmoR : s.mem.canRead (s.readReg64 .rdx) 16 = true) :
    let pollTmo? : Option (BitVec 64 × BitVec 64) :=
      if (s.readReg32 .rdx).slt 0#32 then none
      else some (BitVec.ofNat 64 ((s.readReg32 .rdx).toNat / 1000),
                 BitVec.ofNat 64 (((s.readReg32 .rdx).toNat % 1000) * 1000000))
    let sec := s.mem.read64 (s.readReg64 .rdx)
    let nsec := s.mem.read64 (s.readReg64 .rdx + 8#64)
    (s.readReg64 .rax = __NR_poll →
      linuxSvcEffects s s' =
        [.varTime, .syscall (.ppoll (some []) pollTmo? (s'.readReg64 .rax))]) ∧
    (s.readReg64 .rax = __NR_ppoll → sec = 0#64 → nsec = 0#64 →
      linuxSvcEffects s s' =
        [.varTime, .memRead (s.readReg64 .rdx) 16,
         .syscall (.ppoll (some []) (some (0#64, 0#64)) (s'.readReg64 .rax))]) ∧
    (s.readReg64 .rax = __NR_ppoll →
      (sec ≠ 0#64 ∨ nsec ≠ 0#64) → sec.slt 0#64 = false → nsec.slt 0#64 = false →
      nsec.toNat < 1000000000 → s.readReg64 .r10 = 0#64 →
      s.mem.canWrite (s.readReg64 .rdx) 16 = true →
      linuxSvcEffects s s' =
        [.varTime, .memRead (s.readReg64 .rdx) 16, .memWrite (s.readReg64 .rdx) 16,
         .syscall (.ppoll (some []) (some (sec, nsec)) (s'.readReg64 .rax))]) := by
  have hbne : (s.readReg64 .rdx != 0#64) = true := bne_iff_ne.mpr htmo
  refine ⟨fun hnr => ?_, fun hnr hsec hnsec => ?_,
    fun hnr hnz hsecGe hnsecGe hnsecLt hsig0 htmoW => ?_⟩
  · unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_poll, hnfds]
  · unfold linuxSvcEffects; rw [hst', hnr]; simp [__NR_ppoll, hnfds, hbne, htmoNw, htmoR, hsec, hnsec]
  · unfold linuxSvcEffects; rw [hst', hnr]
    simp [__NR_ppoll, hnfds, hbne, htmoNw, htmoR, hnz, hsecGe, hnsecGe, hnsecLt, hsig0, htmoW]

/-- Failed (`ret < 0`) and short (`0 ≤ ret < count`) `write` (`1`) and `writev` (`20`) transitions
    never log unwritten bytes in `syscallTrace`: negative returns log `none`, and short writes log
    at most the `ret` written bytes (`readLogicalWriteBuf` / `readLogicalIovWriteBytesN`). -/
theorem write_writev_failed_short_no_unwritten_bytes :
    let bufAddr : BitVec 64 := 0x20000#64
    let iovAddr : BitVec 64 := 0x21000#64
    let payload : List (BitVec 8) := [0x11#8, 0x22#8, 0x33#8, 0x44#8, 0x55#8, 0x66#8, 0x77#8, 0x88#8]
    let m0 : X86.Memory :=
      ((Mem.mapZero Mem.empty bufAddr 4096).writeBytes bufAddr payload)
    let m1 : X86.Memory :=
      ((Mem.mapZero m0 iovAddr 4096).writeBytes iovAddr (leBytes64 bufAddr ++ leBytes64 8#64))
    let sW : X86.State :=
      { mem := m1, os := {}, status := .Running
        regs := (((RegFile.empty.set .rax __NR_write).set .rdi 1#64).set .rsi bufAddr).set .rdx 8#64 }
    let sWv : X86.State :=
      { mem := m1, os := {}, status := .Running
        regs := (((RegFile.empty.set .rax __NR_writev).set .rdi 1#64).set .rsi iovAddr).set .rdx 1#64 }
    let sFail (s : X86.State) : X86.State := { s with regs := s.regs.set .rax (-EFAULT) }
    let sShort (s : X86.State) : X86.State := { s with regs := s.regs.set .rax 2#64 }
    syscallTrace (linuxSvcEffects sW (sFail sW)) = [.write 1#32 none (-EFAULT)] ∧
    syscallTrace (linuxSvcEffects sW (sShort sW)) = [.write 1#32 (some [0x11#8, 0x22#8]) 2#64] ∧
    syscallTrace (linuxSvcEffects sWv (sFail sWv)) = [.write 1#32 none (-EFAULT)] ∧
    syscallTrace (linuxSvcEffects sWv (sShort sWv)) = [.write 1#32 (some [0x11#8, 0x22#8]) 2#64] := by
  decide +kernel

/-- Unknown `arch_prctl` (`158`) sub-codes outside `{ARCH_SET_FS, ARCH_SET_GS, ARCH_GET_FS,
    ARCH_GET_GS}` fail closed with `[.varTime]`, yielding `ctTrace? = none` and failing
    `ctTraceEquiv` even reflexively. -/
theorem arch_prctl_unknown_code_fails_closed (s s' : X86.State)
    (hst' : s'.status = .Running)
    (hnr : s.readReg64 .rax = __NR_arch_prctl)
    (hcode : s.readReg32 .rdi = 0x1005#32) :
    linuxSvcEffects s s' = [.varTime] ∧
    ctTrace? (linuxSvcEffects s s') = none ∧
    ¬ ctTraceEquiv (linuxSvcEffects s s') (linuxSvcEffects s s') := by
  have heq : linuxSvcEffects s s' = [.varTime] := by
    unfold linuxSvcEffects
    rw [hst', hnr, hcode]
    simp [__NR_arch_prctl, ARCH_SET_FS, ARCH_SET_GS, ARCH_GET_FS, ARCH_GET_GS]
  refine ⟨heq, by rw [heq]; rfl, ?_⟩
  rw [heq]; intro h; rcases h with ⟨t, ht, _⟩; cases ht

/-- Negative CT soundness regressions (`¬ ctTraceEquiv`) for `newfstatat` (`262`), `writev` (`20`),
    and `eventfd` (`write` / `writev` on an eventfd descriptor):
    1. `newfstatat` with `pathname = NULL` and `flags = 0` (without `AT_EMPTY_PATH`) fails closed
       with `.varTime` (`¬ ctTraceEquiv`), while two distinct readable paths (`"/a"` vs `"/b"`)
       also break `ctTraceEquiv`;
    2. `writev` on an unreadable iovec array fails closed with `.varTime` (`¬ ctTraceEquiv`);
    3. `write` and `writev` targeting an `eventfd` emit `.varTime` (`¬ ctTraceEquiv`), and a failed
       8-byte `eventfd` `write` on readable memory still records `.memRead buf 8`. -/
theorem newfstatat_writev_eventfd_negative_ct_soundness :
    let bufAddr : BitVec 64 := 0x20000#64
    let mA : X86.Memory :=
      (Mem.mapZero Mem.empty bufAddr 4096).writeBytes bufAddr [0x2f#8, 0x61#8, 0#8]
    let mB : X86.Memory :=
      (Mem.mapZero Mem.empty bufAddr 4096).writeBytes bufAddr [0x2f#8, 0x62#8, 0#8]
    let sNullNoFlag : X86.State :=
      { mem := mA, os := {}, status := .Running
        regs := ((((RegFile.empty.set .rax __NR_newfstatat).set .rdi 3#64).set .rsi 0#64).set .rdx bufAddr).set .r10 0#64 }
    let sPathA : X86.State :=
      { mem := mA, os := {}, status := .Running
        regs := ((((RegFile.empty.set .rax __NR_newfstatat).set .rdi 3#64).set .rsi bufAddr).set .rdx (bufAddr + 64#64)).set .r10 0#64 }
    let sPathB : X86.State := { sPathA with mem := mB }
    let sWvUnreadable : X86.State :=
      { mem := Mem.empty, os := {}, status := .Running
        regs := (((RegFile.empty.set .rax __NR_writev).set .rdi 1#64).set .rsi bufAddr).set .rdx 1#64 }
    let osEfd : LinuxOsState :=
      { fs := ({} : FsState).setFd 3#64 (some { accMode := .rdwr, kind := .eventfd {} }) }
    let sEfdWrite : X86.State :=
      { mem := mA, os := osEfd, status := .Running
        regs := (((RegFile.empty.set .rax __NR_write).set .rdi 3#64).set .rsi bufAddr).set .rdx 8#64 }
    let sEfdWriteFail : X86.State := { sEfdWrite with regs := sEfdWrite.regs.set .rax (-EINVAL) }
    let sEfdWritev : X86.State :=
      { mem := mA, os := osEfd, status := .Running
        regs := (((RegFile.empty.set .rax __NR_writev).set .rdi 3#64).set .rsi bufAddr).set .rdx 1#64 }
    ¬ ctTraceEquiv (linuxSvcEffects sNullNoFlag sNullNoFlag) (linuxSvcEffects sNullNoFlag sNullNoFlag) ∧
    ¬ ctTraceEquiv (linuxSvcEffects sPathA sPathA) (linuxSvcEffects sPathB sPathB) ∧
    ¬ ctTraceEquiv (linuxSvcEffects sWvUnreadable sWvUnreadable) (linuxSvcEffects sWvUnreadable sWvUnreadable) ∧
    ¬ ctTraceEquiv (linuxSvcEffects sEfdWrite sEfdWriteFail) (linuxSvcEffects sEfdWrite sEfdWriteFail) ∧
    Effect.memRead bufAddr 8 ∈ linuxSvcEffects sEfdWrite sEfdWriteFail ∧
    ¬ ctTraceEquiv (linuxSvcEffects sEfdWritev sEfdWritev) (linuxSvcEffects sEfdWritev sEfdWritev) := by
  intro bufAddr mA mB sNullNoFlag sPathA sPathB sWvUnreadable osEfd sEfdWrite sEfdWriteFail sEfdWritev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ctTrace? (linuxSvcEffects sNullNoFlag sNullNoFlag) = none := by decide +kernel
    rintro ⟨t, ht, _⟩; rw [h] at ht; cases ht
  · have hne : ctTrace? (linuxSvcEffects sPathA sPathA) ≠ ctTrace? (linuxSvcEffects sPathB sPathB) := by
      decide +kernel
    rintro ⟨t, ht1, ht2⟩; exact hne (ht1.trans ht2.symm)
  · have h : ctTrace? (linuxSvcEffects sWvUnreadable sWvUnreadable) = none := by decide +kernel
    rintro ⟨t, ht, _⟩; rw [h] at ht; cases ht
  · have h : ctTrace? (linuxSvcEffects sEfdWrite sEfdWriteFail) = none := by decide +kernel
    rintro ⟨t, ht, _⟩; rw [h] at ht; cases ht
  · have h : (linuxSvcEffects sEfdWrite sEfdWriteFail).any
        (fun | .memRead a n => a == bufAddr && n == 8 | _ => false) = true := by decide +kernel
    rcases List.any_eq_true.mp h with ⟨e, he, hp⟩
    cases e <;> simp at hp
    rcases hp with ⟨rfl, rfl⟩
    exact he
  · have h : ctTrace? (linuxSvcEffects sEfdWritev sEfdWritev) = none := by decide +kernel
    rintro ⟨t, ht, _⟩; rw [h] at ht; cases ht

/-- Regression witness for `recvfrom` (`45`) `-EFAULT` guard-based `payEv`/`srcWriteEv` handling:
    1. When `execRecvfromRel` models `move_addr_to_user` updating `*addrlenPtr` (`r9`) from `32`
       to `klen = 16` before faulting with `-EFAULT` on unmapped `srcAddr` (`r8`), the transition
       is admitted by `Syscall.standard` (`execRecvfromRel`) and `linuxSvcEffects` records
       `.memWrite bufAddr 8` and `.memWrite addrlenAddr 4` (plus payload snapshot);
    2. When `execRecvfromRel` returns `-EFAULT` because `buf` faults before `move_addr_to_user`
       (with `srcAddr` writable), `linuxSvcEffects` emits neither `payEv` nor `srcWriteEv`;
    3. Even when `*addrlenPtr` already held `klen = 16` and the payload bytes are unchanged
       (same-value overwrite), `linuxSvcEffects` still records `.memWrite bufAddr 8` and
       `.memWrite addrlenAddr 4` purely from the guard conditions (no byte-diff dependency). -/
theorem recvfrom_efault_addrlen_srcWriteEv_regression :
    let bufAddr : BitVec 64 := 0x20000#64
    let addrlenAddr : BitVec 64 := 0x21000#64
    let srcAddr : BitVec 64 := 0x22000#64
    let unmappedBuf : BitVec 64 := 0x23000#64
    let peer : SockaddrIn := { addr := 0x7f000001#32, port := 80#16 }
    let osSock : LinuxOsState :=
      { fs := ({} : FsState).setFd 3#64
          (some { accMode := .rdwr, kind := .socket (.inet .dgram (.connected peer)) }) }
    let mBase : X86.Memory :=
      Mem.mapZero (Mem.mapZero Mem.empty bufAddr 4096) addrlenAddr 4096
    let m32 : X86.Memory := mBase.writeBytes addrlenAddr (leBytes32 32#32)
    let m16 : X86.Memory := mBase.writeBytes addrlenAddr (leBytes32 16#32)
    let mBufFault : X86.Memory := Mem.mapZero m32 srcAddr 4096
    let mkState (m : X86.Memory) (buf : BitVec 64) : X86.State :=
      { mem := m, os := osSock, status := .Running
        regs := ((((((RegFile.empty.set .rax __NR_recvfrom).set .rdi 3#64).set .rsi buf).set .rdx 8#64).set .r10 0#64).set .r8 srcAddr).set .r9 addrlenAddr }
    let sSrcFault : X86.State := mkState m32 bufAddr
    let sSrcFault' : X86.State :=
      applySyscallResult sSrcFault
        (SyscallResult.retVal ((m32.writeBytes addrlenAddr (leBytes32 16#32)).writeBytes bufAddr []) osSock EFAULT_RET)
    let sBufFault : X86.State := mkState mBufFault unmappedBuf
    let sBufFault' : X86.State :=
      applySyscallResult sBufFault (SyscallResult.retVal mBufFault osSock EFAULT_RET)
    let sSameLen : X86.State := mkState m16 bufAddr
    let sSameLen' : X86.State :=
      applySyscallResult sSameLen
        (SyscallResult.retVal ((m16.writeBytes addrlenAddr (leBytes32 16#32)).writeBytes bufAddr []) osSock EFAULT_RET)
    Syscall.standard sSrcFault sSrcFault' ∧
    linuxSvcEffects sSrcFault sSrcFault' =
      [.varTime, .memRead addrlenAddr 4, .memWrite bufAddr 8, .memWrite addrlenAddr 4,
       .syscall (.recvfrom 3#32 (some (List.replicate 8 0#8)) 0#32 false (-EFAULT))] ∧
    Syscall.standard sBufFault sBufFault' ∧
    linuxSvcEffects sBufFault sBufFault' =
      [.varTime, .memRead addrlenAddr 4,
       .syscall (.recvfrom 3#32 none 0#32 false (-EFAULT))] ∧
    Syscall.standard sSameLen sSameLen' ∧
    linuxSvcEffects sSameLen sSameLen' =
      [.varTime, .memRead addrlenAddr 4, .memWrite bufAddr 8, .memWrite addrlenAddr 4,
       .syscall (.recvfrom 3#32 (some (List.replicate 8 0#8)) 0#32 false (-EFAULT))] := by
  intro bufAddr addrlenAddr srcAddr unmappedBuf peer osSock mBase m32 m16 mBufFault mkState
    sSrcFault sSrcFault' sBufFault sBufFault' sSameLen sSameLen'
  have hfind : Syscall.standardTable.find? (·.1 == __NR_recvfrom) =
      some (__NR_recvfrom, liftRel AsmCore.execRecvfromRel) := rfl
  have hargs (m : X86.Memory) (buf : BitVec 64) :
      x86Args (mkState m buf) =
        { a0 := 3#64, a1 := buf, a2 := 8#64, a3 := 0#64, a4 := srcAddr, a5 := addrlenAddr, sp := 0#64 } := rfl
  have hfd : osSock.fs.lookupFd ((3#64).truncate 32) =
      .ok (3#64, { accMode := .rdwr, kind := .socket (.inet .dgram (.connected peer)) }) := by
    decide +kernel
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel⟩
  · refine standard_of_find? rfl hfind ?_
    change AsmCore.execRecvfromRel x86Abi (x86Args (mkState m32 bufAddr)) m32 osSock
      (fun r => sSrcFault' = applySyscallResult sSrcFault r)
    rw [hargs]
    unfold AsmCore.execRecvfromRel
    dsimp only [x86Abi]
    rw [ite_of_neg (by decide +kernel), hfd]
    dsimp only
    rw [ite_of_neg (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_pos (by decide +kernel),
      ite_of_pos (by decide +kernel), ite_of_pos rfl]
    exact Or.inl ⟨[], by decide, rfl⟩
  · refine standard_of_find? rfl hfind ?_
    change AsmCore.execRecvfromRel x86Abi (x86Args (mkState mBufFault unmappedBuf)) mBufFault osSock
      (fun r => sBufFault' = applySyscallResult sBufFault r)
    rw [hargs]
    unfold AsmCore.execRecvfromRel
    dsimp only [x86Abi]
    rw [ite_of_neg (by decide +kernel), hfd]
    dsimp only
    rw [ite_of_neg (by decide +kernel), ite_of_pos (by decide +kernel),
      ite_of_pos (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_neg (by decide)]
    exact Or.inl rfl
  · refine standard_of_find? rfl hfind ?_
    change AsmCore.execRecvfromRel x86Abi (x86Args (mkState m16 bufAddr)) m16 osSock
      (fun r => sSameLen' = applySyscallResult sSameLen r)
    rw [hargs]
    unfold AsmCore.execRecvfromRel
    dsimp only [x86Abi]
    rw [ite_of_neg (by decide +kernel), hfd]
    dsimp only
    rw [ite_of_neg (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_neg (by decide +kernel),
      ite_of_neg (by decide +kernel), ite_of_pos (by decide +kernel),
      ite_of_pos (by decide +kernel), ite_of_pos rfl]
    exact Or.inl ⟨[], by decide, rfl⟩

end X86.Testing.Effects.SyscallEffectsSoundness

end
