/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.MtSignal
public import Arm64.Trusted.Process.MtSemantics
public import ProofLib.Arm64.Concurrent.Lib.SignalPreempt

/-!
# Symbolic Linux 7.3 AArch64 `rt_sigframe` Round-Trip & Call-Injection (`ProofLib.Arm64.Concurrent.SignalPreempt`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Fully symbolic (universally quantified over arbitrary `CpuProfile`, `ThreadState`,
  `Memory`, POSIX `sig : BitVec 32`, `fromShared : Bool`, `SigAction`, `frameAddr`, `newSp`,
  `resumePc`, and `targetPc`) kernel round-trip theorems connecting `writeRtSigFrame`
  (`setup_rt_frame` / `setup_sigframe`) and `MtSigReturnStep` (`SYS_rt_sigreturn` /
  `restore_sigframe` / `parse_user_sigframe` / `restore_altstack`):
  1. Memory & permission framing of `writeRtSigFrame` and `patchUContextCall`.
  2. Symbolic read-back of `PSTATE`, `regs[0..30]`, `fpsimd_context` (`parseReservedRecs`,
     including `FPSR` and `FPCR` under arbitrary `cpu : CpuProfile`), `sp`/`pc`/`uc_sigmask`/
     `uc_stack`, and `restoreAltStack`.
  3. Exact `rt_sigreturn` round-trip (`rtSigReturn_after_deliver_exact`,
     `exists_rtSigReturn_after_deliver_exact`, plus direct-`SVC` variants with
     `fromTrampoline = false`) for `BlockedSigUrgPath`.
  4. Call-injection (`pushCall`) `rt_sigreturn` round-trip (`patchUContextCall`,
     `rtSigReturn_after_deliver_pushCall`, `exists_rtSigReturn_after_deliver_pushCall`) for
     `PreemptSigUrgPath`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Concurrent.SignalPreempt

open _root_.Arm64 _root_.Arm64.Process AsmCore

/-! ## Private Byte, BitVector, List-Slice, & `Mem.writeBytes` Helpers -/

private theorem bv_add_ofNat64_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv_add_one_add_ofNat64 (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  simpa [Nat.add_comm] using bv_add_ofNat64_assoc a 1 n

private theorem bv_add_toNat_noWrap {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem getElem_append_l {α : Type} {l₁ l₂ : List α} {i : Nat}
    {h : i < (l₁ ++ l₂).length} (h1 : i < l₁.length) :
    (l₁ ++ l₂)[i]'h = l₁[i]'h1 := List.getElem_append_left h1

private theorem getElem_append_r {α : Type} {l₁ l₂ : List α} {i k : Nat}
    {h : i < (l₁ ++ l₂).length} (hlen : l₁.length = k) (hge : k ≤ i) :
    (l₁ ++ l₂)[i]'h = l₂[i - k]'(by rw [List.length_append, hlen] at h; omega) := by
  rw [List.getElem_append_right (by omega)]; congr 1; rw [hlen]

private theorem leBytes32_length (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
private theorem leBytes64_length (v : BitVec 64) : (leBytes64 v).length = 8 := rfl

private theorem regFile_eq_of_read {rf₁ rf₂ : RegFile} (h : ∀ r, rf₁.read r = rf₂.read r) :
    rf₁ = rf₂ := by cases rf₁; cases rf₂; congr; funext r; exact h r

private theorem vregFile_eq_of_read {vf₁ vf₂ : VRegFile} (h : ∀ r, vf₁.read r = vf₂.read r) :
    vf₁ = vf₂ := by cases vf₁; cases vf₂; congr; funext r; exact h r

private theorem write8_cells_ne (m : Memory) {addr a : BitVec 64} (b : BitVec 8) (hne : a ≠ addr) :
    (m.write8 addr b).cells a = m.cells a := by simp only [Mem.write8, hne, ↓reduceIte]

private theorem write8_read8_self (m : Memory) (addr : BitVec 64) (b : BitVec 8) :
    (m.write8 addr b).read8 addr = b := by simp only [Mem.read8, Mem.write8, ↓reduceIte]

private theorem write8_perm (m : Memory) (addr : BitVec 64) (b : BitVec 8) (a : BitVec 64) :
    (m.write8 addr b).perm a = m.perm a := by
  by_cases h : a = addr
  · subst h; simp only [Mem.perm, Mem.write8, ↓reduceIte]
    cases m.cells a with | none => rfl | some c => rcases c with ⟨pv, _⟩; cases pv <;> rfl
  · simp only [Mem.perm, Mem.write8, h, ↓reduceIte]

private theorem write8_metaReadable {m : Memory} {addr a : BitVec 64} (b : BitVec 8)
    (h : m.metaReadable a = true) : (m.write8 addr b).metaReadable a = true := by
  by_cases ha : a = addr
  · subst ha; simp only [Mem.metaReadable, Mem.write8, ↓reduceIte]
    cases m.cells a with | none => rfl | some c => rcases c with ⟨pv, _⟩; cases pv <;> rfl
  · simp only [Mem.metaReadable, Mem.write8, ha, ↓reduceIte] at h ⊢; exact h

private theorem writeBytes_perm (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) : (m.writeBytes base bs).perm a = m.perm a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih => simp only [Mem.writeBytes]; rw [ih, write8_perm]

private theorem writeBytes_allPerm (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (p : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    (m.writeBytes base bs).allPerm p addr n = m.allPerm p addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ _ ih => simp only [Mem.allPerm, writeBytes_perm, ih]

private theorem writeBytes_metaReadable {m : Memory} {base a : BitVec 64} {bs : List (BitVec 8)}
    (h : m.metaReadable a = true) : (m.writeBytes base bs).metaReadable a = true := by
  induction bs generalizing m base with
  | nil => exact h
  | cons b _ ih => exact ih (write8_metaReadable b h)

private theorem writeBytes_allMetaReadable {m : Memory} {base addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} (h : m.allMetaReadable addr n = true) :
    (m.writeBytes base bs).allMetaReadable addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ _ ih =>
    simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
    exact ⟨writeBytes_metaReadable h.1, ih h.2⟩

private theorem writeBytes_canRead {m : Memory} {base addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} (h : m.canRead addr n = true) :
    (m.writeBytes base bs).canRead addr n = true := by
  simp only [Mem.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨by rw [writeBytes_allPerm]; exact h.1, writeBytes_allMetaReadable h.2⟩

private theorem writeBytes_cells_outside (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    {a : BitVec 64} (hnowrap : base.toNat + bs.length ≤ 2 ^ 64)
    (hout : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length)) :
    (m.writeBytes base bs).cells a = m.cells a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes, List.length_cons] at hnowrap hout ⊢
    have hne : a ≠ base := by intro heq; subst heq; exact hout ⟨Nat.le_refl _, by omega⟩
    cases rest with
    | nil => exact write8_cells_ne m b hne
    | cons b' rest' =>
      simp only [List.length_cons] at hnowrap hout
      have hb1 : (base + 1#64).toNat = base.toNat + 1 :=
        by simpa using bv_add_toNat_noWrap (a := base) (n := 1) (by omega)
      rw [ih (m.write8 base b) (base + 1#64) (by simp only [List.length_cons]; omega)
            (by intro ⟨_, h2⟩; simp only [List.length_cons] at h2; exact hout ⟨by omega, by omega⟩),
          write8_cells_ne m b hne]

private theorem writeBytes_read8_inside (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hnowrap : base.toNat + bs.length ≤ 2 ^ 64) :
    ∀ (i : Nat) (hi : i < bs.length),
      (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 i) = bs[i]'hi := by
  induction bs generalizing m base with
  | nil => intro _ hi; cases hi
  | cons b rest ih =>
    intro i hi
    simp only [Mem.writeBytes, List.length_cons] at hnowrap hi ⊢
    cases i with
    | zero =>
      simp only [BitVec.add_zero, List.getElem_cons_zero]
      cases rest with
      | nil => exact write8_read8_self m base b
      | cons b' rest' =>
        simp only [List.length_cons] at hnowrap
        have hb1 : (base + 1#64).toNat = base.toNat + 1 :=
          by simpa using bv_add_toNat_noWrap (a := base) (n := 1) (by omega)
        have hc := writeBytes_cells_outside (m.write8 base b) (base + 1#64) (b' :: rest')
          (a := base) (by simp only [List.length_cons]; omega) (by intro ⟨_, _⟩; omega)
        simp only [Mem.read8, hc]; exact write8_read8_self m base b
    | succ k =>
      have hb1 : (base + 1#64).toNat = base.toNat + 1 :=
        by simpa using bv_add_toNat_noWrap (a := base) (n := 1) (by omega)
      rw [← bv_add_one_add_ofNat64 base k]
      exact ih (m.write8 base b) (base + 1#64) (by omega) k (by omega)

private theorem bv32_of_leBytes (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8; · simp [h1]
  by_cases h2 : i < 16; · simp [h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h3 : i < 24
  · simp [h1, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem bv64_of_leBytes (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8; · simp [h1]
  by_cases h2 : i < 16; · simp [h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h3 : i < 24; · simp [h1, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  by_cases h4 : i < 32
  · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases h5 : i < 40
  · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
          show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases h6 : i < 48
  · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases h7 : i < 56
  · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
          show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega,
          show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
          show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem bv128_of_halves (v : BitVec 128) :
    v.extractLsb' 64 64 ++ v.extractLsb' 0 64 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

private theorem read32_of_leBytes32_bytes {m : Memory} {addr : BitVec 64} {v : BitVec 32}
    (hb : ∀ j : Nat, (hj : j < 4) → m.read8 (addr + BitVec.ofNat 64 j) = (leBytes32 v)[j]'hj) :
    m.read32 addr = v := by
  simp only [Mem.read32, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
  exact bv32_of_leBytes v

private theorem read64_of_leBytes64_bytes {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (hb : ∀ j : Nat, (hj : j < 8) → m.read8 (addr + BitVec.ofNat 64 j) = (leBytes64 v)[j]'hj) :
    m.read64 addr = v := by
  simp only [Mem.read64, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  exact bv64_of_leBytes v

private theorem read64_writeBytes_leBytes64 (m : Memory) (base : BitVec 64) (v : BitVec 64)
    (hnowrap : base.toNat + 8 ≤ 2 ^ 64) : (m.writeBytes base (leBytes64 v)).read64 base = v :=
  read64_of_leBytes64_bytes fun j hj =>
    writeBytes_read8_inside m base (leBytes64 v) (by simpa [leBytes64] using hnowrap) j hj

private theorem read128_of_leBytes128_bytes {m : Memory} {addr : BitVec 64} {v : BitVec 128}
    (hb : ∀ j : Nat, (hj : j < 16) → m.read8 (addr + BitVec.ofNat 64 j) = (leBytes128 v)[j]'hj) :
    m.read128 addr = v := by
  simp only [Mem.read128]
  have hlo : m.read64 addr = v.extractLsb' 0 64 := by
    apply read64_of_leBytes64_bytes; intro j hj
    rw [hb j (by omega)]; unfold leBytes128
    exact getElem_append_l (by rw [leBytes64_length]; exact hj)
  have hhi : m.read64 (addr + 8#64) = v.extractLsb' 64 64 := by
    apply read64_of_leBytes64_bytes; intro j hj
    rw [bv_add_ofNat64_assoc, hb (8 + j) (by omega)]; simp only [leBytes128]
    rw [getElem_append_r (leBytes64_length _) (by omega)]; simp only [Nat.add_sub_cancel_left]; rfl
  rw [hhi, hlo]; exact bv128_of_halves v

private theorem flatMap_range_length {α : Type} (n k : Nat) (f : Nat → List α)
    (hlen : ∀ i, (f i).length = k) : ((List.range n).flatMap f).length = n * k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      hlen, Nat.succ_mul]

private theorem mul_add_lt_mul {idx n j k : Nat} (hidx : idx < n) (hj : j < k) :
    idx * k + j < n * k := by
  have h1 : (idx + 1) * k ≤ n * k := Nat.mul_le_mul_right k hidx; rw [Nat.succ_mul] at h1; omega

private theorem flatMap_range_getElem {α : Type} (n k : Nat) (f : Nat → List α)
    (hlen : ∀ i, (f i).length = k) :
    ∀ (idx j : Nat) (hidx : idx < n) (hj : j < k),
      ((List.range n).flatMap f)[idx * k + j]'(by
        rw [flatMap_range_length n k f hlen]; exact mul_add_lt_mul hidx hj) =
        (f idx)[j]'(by rw [hlen]; exact hj) := by
  induction n with
  | zero => intro _ _ hidx _; cases hidx
  | succ m ih =>
    intro idx j hidx hj
    have hL : ((List.range m).flatMap f).length = m * k := flatMap_range_length m k f hlen
    have hsplit : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [hsplit]
    by_cases hlt : idx < m
    · rw [List.getElem_append_left (by rw [hL]; exact mul_add_lt_mul hlt hj)]; exact ih idx j hlt hj
    · have heq : idx = m := by omega
      subst heq; rw [getElem_append_r hL (by omega)]; congr 1; omega

private theorem foldl_regWrite_read (n : Nat) (hn : n ≤ 32) (f : Nat → BitVec 64)
    (rf0 : RegFile) (r : BitVec 5) :
    ((List.range n).foldl (fun rf i => rf.write (BitVec.ofNat 5 i) (f i)) rf0).read r =
      if r.toNat < n then f r.toNat else rf0.read r := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hm : (BitVec.ofNat 5 m).toNat = m := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (if r = BitVec.ofNat 5 m then f m
      else ((List.range m).foldl (fun rf i => rf.write (BitVec.ofNat 5 i) (f i)) rf0).read r) = _
    by_cases hr : r = BitVec.ofNat 5 m
    · subst hr; simp [hm]
    · have hne : r.toNat ≠ m := fun h => hr (BitVec.eq_of_toNat_eq (by rw [hm]; exact h))
      simp only [hr, ↓reduceIte, ih (by omega)]
      by_cases hlt : r.toNat < m
      · simp [hlt, show r.toNat < m + 1 by omega]
      · simp [hlt, show ¬ (r.toNat < m + 1) by omega]

private theorem foldl_vregWrite_read (n : Nat) (hn : n ≤ 32) (f : Nat → BitVec 128)
    (vf0 : VRegFile) (r : BitVec 5) :
    ((List.range n).foldl (fun vf i => vf.write (BitVec.ofNat 5 i) (f i)) vf0).read r =
      if r.toNat < n then f r.toNat else vf0.read r := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hm : (BitVec.ofNat 5 m).toNat = m := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (if r = BitVec.ofNat 5 m then f m
      else ((List.range m).foldl (fun vf i => vf.write (BitVec.ofNat 5 i) (f i)) vf0).read r) = _
    by_cases hr : r = BitVec.ofNat 5 m
    · subst hr; simp [hm]
    · have hne : r.toNat ≠ m := fun h => hr (BitVec.eq_of_toNat_eq (by rw [hm]; exact h))
      simp only [hr, ↓reduceIte, ih (by omega)]
      by_cases hlt : r.toNat < m
      · simp [hlt, show r.toNat < m + 1 by omega]
      · simp [hlt, show ¬ (r.toNat < m + 1) by omega]

private theorem encodeRegs31_length (regs : RegFile) : (encodeRegs31 regs).length = 248 := by
  simpa [encodeRegs31] using flatMap_range_length 31 8
    (fun i => leBytes64 (regs.read (BitVec.ofNat 5 i))) (fun _ => rfl)

private theorem encodeVRegs32_length (vregs : VRegFile) : (encodeVRegs32 vregs).length = 512 := by
  simpa [encodeVRegs32] using flatMap_range_length 32 16
    (fun i => leBytes128 (vregs.read (BitVec.ofNat 5 i))) (fun _ => rfl)

private theorem encodeSiginfo_length (sig siCode siPid : BitVec 32) (siUid : BitVec 32 := 0#32) :
    (encodeSiginfo sig siCode siPid siUid).length = 128 := by
  simp [encodeSiginfo, leBytes32]

private theorem encodeTkSiginfo_length (sig : BitVec 32) : (encodeTkSiginfo sig).length = 128 :=
  encodeSiginfo_length sig SI_TKILL (BitVec.ofNat 32 mainTid)

private theorem sigAltStack_toBytes_length (sas : SigAltStack) (sp : BitVec 64) :
    (sas.toBytes sp).length = 24 := by simp [SigAltStack.toBytes, leBytes64, leBytes32]

private theorem encodeFpsimdContext_length (ts : ThreadState) :
    (encodeFpsimdContext ts).length = 528 := by
  simp [encodeFpsimdContext, leBytes32, encodeVRegs32_length]

private theorem sigMask_and_not_unblockable {mask : BitVec 64}
    (h : (mask &&& SIG_UNBLOCKABLE_MASK) = 0#64) : mask &&& ~~~SIG_UNBLOCKABLE_MASK = mask := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at hi0 ⊢
  cases hm : mask.getLsbD i <;> cases hu : SIG_UNBLOCKABLE_MASK.getLsbD i <;> simp_all

/-! ## Public Predicates & Framing Combinators -/

public section

/-- Byte-level memory agreement on `[base, base + n)`. -/
@[expose] def MemBytesEqOn (base : BitVec 64) (n : Nat) (m₁ m₂ : Memory) : Prop :=
  ∀ i : Nat, i < n → m₂.read8 (base + BitVec.ofNat 64 i) = m₁.read8 (base + BitVec.ofNat 64 i)

theorem memBytesEqOn_refl (base : BitVec 64) (n : Nat) (m : Memory) :
    MemBytesEqOn base n m m := fun _ _ => rfl

theorem memBytesEqOn_symm {base : BitVec 64} {n : Nat} {m₁ m₂ : Memory}
    (h : MemBytesEqOn base n m₁ m₂) : MemBytesEqOn base n m₂ m₁ := fun i hi => (h i hi).symm

theorem memBytesEqOn_trans {base : BitVec 64} {n : Nat} {m₁ m₂ m₃ : Memory}
    (h12 : MemBytesEqOn base n m₁ m₂) (h23 : MemBytesEqOn base n m₂ m₃) :
    MemBytesEqOn base n m₁ m₃ := fun i hi => (h23 i hi).trans (h12 i hi)

theorem memBytesEqOn_sub {base : BitVec 64} {off n mLen : Nat} {m₁ m₂ : Memory}
    (h : MemBytesEqOn base mLen m₁ m₂) (hsub : off + n ≤ mLen) :
    MemBytesEqOn (base + BitVec.ofNat 64 off) n m₁ m₂ := by
  intro i hi; rw [bv_add_ofNat64_assoc]; exact h (off + i) (by omega)

theorem memBytesEqOn_of_memPreservedOutside {lo hi base : BitVec 64} {n : Nat} {m₁ m₂ : Memory}
    (hmem : MemPreservedOutside lo hi m₁ m₂)
    (hdisj : ∀ i : Nat, i < n →
      ¬ (BitVec.ule lo (base + BitVec.ofNat 64 i) = true ∧
         BitVec.ult (base + BitVec.ofNat 64 i) hi = true)) :
    MemBytesEqOn base n m₁ m₂ := fun i hi => memPreservedOutside_read8 hmem (hdisj i hi)

theorem memBytesEqOn_read32 {base : BitVec 64} {m₁ m₂ : Memory}
    (h : MemBytesEqOn base 4 m₁ m₂) : m₂.read32 base = m₁.read32 base := by
  simp only [Mem.read32, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem memBytesEqOn_read64 {base : BitVec 64} {m₁ m₂ : Memory}
    (h : MemBytesEqOn base 8 m₁ m₂) : m₂.read64 base = m₁.read64 base := by
  simp only [Mem.read64, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem memBytesEqOn_read128 {base : BitVec 64} {m₁ m₂ : Memory}
    (h : MemBytesEqOn base 16 m₁ m₂) : m₂.read128 base = m₁.read128 base := by
  have hlo : MemBytesEqOn base 8 m₁ m₂ := fun i hi => h i (by omega)
  have hhi : MemBytesEqOn (base + 8#64) 8 m₁ m₂ := memBytesEqOn_sub h (off := 8) (n := 8) (by omega)
  simp only [Mem.read128, memBytesEqOn_read64 hlo, memBytesEqOn_read64 hhi]

theorem memBytesEqOn_readBytes {base : BitVec 64} {n : Nat} {m₁ m₂ : Memory}
    (h : MemBytesEqOn base n m₁ m₂) : m₂.readBytes base n = m₁.readBytes base n := by
  induction n generalizing base with
  | zero => rfl
  | succ _ ih =>
    simp only [Mem.readBytes]; congr 1
    · simpa using h 0 (by omega)
    · exact ih (fun i hi => by rw [bv_add_one_add_ofNat64]; exact h (i + 1) (by omega))

/-- Byte-level agreement on every `rt_sigframe` field at `frameAddr` read by `MtSigReturnStep`:
    `uc_stack` + `uc_sigmask` (`+0x090..+0x0b0`), `regs[0..30]` + `sp` + `pc` + `pstate`
    (`+0x138..+0x248`), and `fpsimd_context` + `{0, 0}` terminator (`+0x250..+0x468`). -/
@[expose] def SigFrameDataEq (frameAddr : BitVec 64) (m₁ m₂ : Memory) : Prop :=
  MemBytesEqOn (frameAddr + OFF_SF_UC_STACK) 32 m₁ m₂ ∧
  MemBytesEqOn (frameAddr + OFF_SF_MC_REGS) 272 m₁ m₂ ∧
  MemBytesEqOn (frameAddr + OFF_SF_FPSIMD) 536 m₁ m₂

theorem sigFrameDataEq_refl (frameAddr : BitVec 64) (m : Memory) : SigFrameDataEq frameAddr m m :=
  ⟨memBytesEqOn_refl _ _ _, memBytesEqOn_refl _ _ _, memBytesEqOn_refl _ _ _⟩

theorem sigFrameDataEq_symm {frameAddr : BitVec 64} {m₁ m₂ : Memory}
    (h : SigFrameDataEq frameAddr m₁ m₂) : SigFrameDataEq frameAddr m₂ m₁ :=
  ⟨memBytesEqOn_symm h.1, memBytesEqOn_symm h.2.1, memBytesEqOn_symm h.2.2⟩

theorem sigFrameDataEq_trans {frameAddr : BitVec 64} {m₁ m₂ m₃ : Memory}
    (h12 : SigFrameDataEq frameAddr m₁ m₂) (h23 : SigFrameDataEq frameAddr m₂ m₃) :
    SigFrameDataEq frameAddr m₁ m₃ :=
  ⟨memBytesEqOn_trans h12.1 h23.1, memBytesEqOn_trans h12.2.1 h23.2.1,
   memBytesEqOn_trans h12.2.2 h23.2.2⟩

theorem sigFrameDataEq_of_memBytesEqOn {frameAddr : BitVec 64} {m₁ m₂ : Memory}
    (h : MemBytesEqOn frameAddr RT_SIGFRAME_SIZE m₁ m₂) : SigFrameDataEq frameAddr m₁ m₂ :=
  ⟨memBytesEqOn_sub h (off := 0x090) (n := 32) (by decide),
   memBytesEqOn_sub h (off := 0x138) (n := 272) (by decide),
   memBytesEqOn_sub h (off := 0x250) (n := 536) (by decide)⟩

/-- Any write window strictly below `frameAddr` preserves all `rt_sigframe` fields. -/
theorem sigFrameDataEq_of_memPreservedOutside_below {lo hi frameAddr : BitVec 64} {m₁ m₂ : Memory}
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hbelow : BitVec.ule hi frameAddr = true)
    (hmem : MemPreservedOutside lo hi m₁ m₂) : SigFrameDataEq frameAddr m₁ m₂ := by
  apply sigFrameDataEq_of_memBytesEqOn; apply memBytesEqOn_of_memPreservedOutside hmem
  intro i hi_lt ⟨_, hult⟩
  simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq] at hbelow hult
  simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva hi_lt
  have hadd := bv_add_toNat_noWrap (a := frameAddr) (n := i) (by omega); omega

/-- Any write window at or above `frameAddr + RT_SIGFRAME_SIZE` preserves all `rt_sigframe` fields. -/
theorem sigFrameDataEq_of_memPreservedOutside_above {lo hi frameAddr : BitVec 64} {m₁ m₂ : Memory}
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (habove : BitVec.ule (frameAddr + BitVec.ofNat 64 RT_SIGFRAME_SIZE) lo = true)
    (hmem : MemPreservedOutside lo hi m₁ m₂) : SigFrameDataEq frameAddr m₁ m₂ := by
  apply sigFrameDataEq_of_memBytesEqOn; apply memBytesEqOn_of_memPreservedOutside hmem
  intro i hi_lt ⟨hule, _⟩
  simp only [BitVec.ule_eq_decide, decide_eq_true_eq] at habove hule
  simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva hi_lt habove
  have htop := bv_add_toNat_noWrap (a := frameAddr) (n := 0x1250) (by omega)
  have hadd := bv_add_toNat_noWrap (a := frameAddr) (n := i) (by omega); omega

/-- Canonical `SigAltStack` invariant preserved verbatim by `writeRtSigFrame` and `restoreAltStack`. -/
@[expose] def CanonicalSigAltStack (sas : SigAltStack) (sp : BitVec 64) : Prop :=
  (sas.size = 0#64 ∧ sas.sp = 0#64 ∨ MINSIGSTKSZ ≤ sas.size.toNat) ∧ sas.ssFlags = sas.flags sp

theorem canonicalSigAltStack_enabled {sas : SigAltStack} {sp : BitVec 64}
    (hsz : MINSIGSTKSZ ≤ sas.size.toNat) (hoff : sas.onSigStack sp = false)
    (hflags : sas.ssFlags = 0#32 ∨ sas.ssFlags = SS_AUTODISARM) :
    CanonicalSigAltStack sas sp := by
  refine ⟨Or.inr hsz, ?_⟩
  have hnz : (sas.size == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h0; rw [h0] at hsz; simp [MINSIGSTKSZ] at hsz
  rcases hflags with h0 | ha
  · simp [SigAltStack.flags, SigAltStack.autodisarm, hnz, hoff, h0, SS_AUTODISARM]
  · simp [SigAltStack.flags, SigAltStack.autodisarm, hnz, hoff, ha, SS_AUTODISARM]

theorem canonicalSigAltStack_disabled {sas : SigAltStack} {sp : BitVec 64}
    (hsp : sas.sp = 0#64) (hsz : sas.size = 0#64)
    (hflags : sas.ssFlags = SS_DISABLE ∨ sas.ssFlags = (SS_DISABLE ||| SS_AUTODISARM)) :
    CanonicalSigAltStack sas sp := by
  refine ⟨Or.inl ⟨hsz, hsp⟩, ?_⟩
  rcases hflags with hd | hda
  · simp [SigAltStack.flags, SigAltStack.autodisarm, hsz, hd, SS_DISABLE, SS_AUTODISARM]
  · simp [SigAltStack.flags, SigAltStack.autodisarm, hsz, hda, SS_DISABLE, SS_AUTODISARM]

/-- Patch `ucontext_t` inside an `rt_sigframe` at `frameAddr` to inject a call upon `rt_sigreturn`:
    writes `newSp` to `uc_mcontext.sp`, `resumePc` to `uc_mcontext.regs[30]` (`LR`), and
    `targetPc` to `uc_mcontext.pc`. -/
@[expose] def patchUContextCall (mem : Memory)
    (frameAddr newSp resumePc targetPc : BitVec 64) : Memory :=
  let m1 := mem.writeBytes (frameAddr + OFF_SF_MC_SP) (leBytes64 newSp)
  let m2 := m1.writeBytes (frameAddr + OFF_SF_MC_REGS + 240#64) (leBytes64 resumePc)
  m2.writeBytes (frameAddr + OFF_SF_MC_PC) (leBytes64 targetPc)

/-! ## 1. Framing & Permission Preservation of `writeRtSigFrame` and `patchUContextCall` -/

/-- `writeRtSigFrame` modifies only bytes inside `[frameAddr, frameAddr + RT_SIGFRAME_TOTAL_BYTES)`,
    for both thread-directed (`fromShared = false`) and process-directed (`fromShared = true`)
    signals. -/
theorem writeRtSigFrame_memPreservedOutside (mem : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false)
    (hva : frameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT)
    (siPid : BitVec 32 := 0#32) (siUid : BitVec 32 := 0#32) :
    MemPreservedOutside frameAddr (frameAddr + BitVec.ofNat 64 RT_SIGFRAME_TOTAL_BYTES)
      mem (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) := by
  intro a hout
  have hhi := bv_add_toNat_noWrap (a := frameAddr) (n := RT_SIGFRAME_TOTAL_BYTES)
    (by simp only [RT_SIGFRAME_TOTAL_BYTES, USER_VA_LIMIT] at hva ⊢; omega)
  have houtside : a.toNat < frameAddr.toNat ∨ frameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ a.toNat := by
    simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, hhi] at hout; omega
  have hstep : ∀ (m : Memory) (off : BitVec 64) (bs : List (BitVec 8)),
      off.toNat + bs.length ≤ RT_SIGFRAME_TOTAL_BYTES →
      (m.writeBytes (frameAddr + off) bs).cells a = m.cells a := by
    intro m off bs hbound
    simp only [RT_SIGFRAME_TOTAL_BYTES, USER_VA_LIMIT] at hva hbound
    have hoff : (frameAddr + off).toNat = frameAddr.toNat + off.toNat := by
      simpa [BitVec.ofNat_toNat] using bv_add_toNat_noWrap (a := frameAddr) (n := off.toNat) (by omega)
    exact writeBytes_cells_outside m (frameAddr + off) bs (by omega)
      (by intro ⟨_, _⟩; simp only [RT_SIGFRAME_TOTAL_BYTES] at houtside; omega)
  dsimp only [writeRtSigFrame]
  rw [hstep _ OFF_SF_NEXT_FRAME _ (by simp [OFF_SF_NEXT_FRAME, leBytes64, RT_SIGFRAME_TOTAL_BYTES]),
      hstep _ OFF_SF_FPSIMD _ (by
        simp [OFF_SF_FPSIMD, encodeFpsimdContext_length, leBytes32, RT_SIGFRAME_TOTAL_BYTES]),
      hstep _ OFF_SF_MC_FAULT_ADDR _ (by
        simp [OFF_SF_MC_FAULT_ADDR, leBytes64, encodeRegs31_length, RT_SIGFRAME_TOTAL_BYTES]),
      hstep _ OFF_SF_UC _ (by
        simp [OFF_SF_UC, leBytes64, sigAltStack_toBytes_length, RT_SIGFRAME_TOTAL_BYTES])]
  split
  · apply hstep _ OFF_SF_INFO _
    cases fromShared
    · simp [OFF_SF_INFO, encodeTkSiginfo_length, RT_SIGFRAME_TOTAL_BYTES]
    · simp [OFF_SF_INFO, encodeSiginfo_length, RT_SIGFRAME_TOTAL_BYTES]
  · rfl

theorem writeRtSigFrame_perm_eq (mem : Memory) (frameAddr : BitVec 64) (sig : BitVec 32)
    (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false) (a : BitVec 64)
    (siPid : BitVec 32 := 0#32) (siUid : BitVec 32 := 0#32) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).perm a = mem.perm a := by
  dsimp only [writeRtSigFrame]; simp only [writeBytes_perm]
  split; · exact writeBytes_perm mem _ _ a
  · rfl

theorem writeRtSigFrame_allPerm (mem : Memory) (frameAddr : BitVec 64) (sig : BitVec 32)
    (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false)
    (p : Option Perm → Bool) (addr : BitVec 64) (n : Nat)
    (siPid : BitVec 32 := 0#32) (siUid : BitVec 32 := 0#32) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).allPerm p addr n = mem.allPerm p addr n := by
  dsimp only [writeRtSigFrame]; simp only [writeBytes_allPerm]
  split; · exact writeBytes_allPerm mem _ _ p addr n
  · rfl

theorem writeRtSigFrame_allMetaReadable {mem : Memory} {frameAddr addr : BitVec 64}
    {sig : BitVec 32} {sa : SigAction} {ts : ThreadState} {fromShared : Bool}
    {siPid siUid : BitVec 32} {n : Nat}
    (hm : mem.allMetaReadable addr n = true) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).allMetaReadable addr n = true := by
  dsimp only [writeRtSigFrame]
  apply writeBytes_allMetaReadable; apply writeBytes_allMetaReadable
  apply writeBytes_allMetaReadable; apply writeBytes_allMetaReadable
  split; · exact writeBytes_allMetaReadable hm
  · exact hm

theorem writeRtSigFrame_canRead {mem : Memory} {frameAddr addr : BitVec 64}
    {sig : BitVec 32} {sa : SigAction} {ts : ThreadState} {fromShared : Bool}
    {siPid siUid : BitVec 32} {n : Nat}
    (hr : mem.canRead addr n = true) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).canRead addr n = true := by
  simp only [Mem.canRead, Bool.and_eq_true] at hr ⊢
  exact ⟨by rw [writeRtSigFrame_allPerm (fromShared := fromShared) (siPid := siPid) (siUid := siUid)]; exact hr.1,
    writeRtSigFrame_allMetaReadable hr.2⟩

theorem writeRtSigFrame_canWrite (mem : Memory) (frameAddr : BitVec 64) (sig : BitVec 32)
    (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false) (addr : BitVec 64) (n : Nat)
    (siPid : BitVec 32 := 0#32) (siUid : BitVec 32 := 0#32) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).canWrite addr n = mem.canWrite addr n :=
  writeRtSigFrame_allPerm mem frameAddr sig sa ts fromShared (fun p => p.w && !p.x) addr n siPid siUid

theorem writeRtSigFrame_frame_canRead {mem : Memory} {frameAddr : BitVec 64}
    {sig : BitVec 32} {sa : SigAction} {ts : ThreadState} {fromShared : Bool}
    {siPid siUid : BitVec 32}
    (hperm : mem.allPerm (·.r) frameAddr RT_SIGFRAME_SIZE = true)
    (hmeta : mem.allMetaReadable frameAddr RT_SIGFRAME_SIZE = true) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).canRead frameAddr RT_SIGFRAME_SIZE = true :=
  writeRtSigFrame_canRead (by simp [Mem.canRead, hperm, hmeta])

theorem patchUContextCall_memPreservedOutside (mem : Memory)
    (frameAddr newSp resumePc targetPc : BitVec 64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) :
    MemPreservedOutside (frameAddr + OFF_SF_MC_REGS + 240#64) (frameAddr + OFF_SF_MC_PSTATE)
      mem (patchUContextCall mem frameAddr newSp resumePc targetPc) := by
  intro a hout; simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva
  have hlo : (frameAddr + OFF_SF_MC_REGS + 240#64).toNat = frameAddr.toNat + 0x228 := by
    rw [show frameAddr + OFF_SF_MC_REGS + 240#64 = frameAddr + BitVec.ofNat 64 0x228 from by
      simpa [OFF_SF_MC_REGS] using bv_add_ofNat64_assoc frameAddr 0x138 240]
    exact bv_add_toNat_noWrap (by omega)
  have hhi : (frameAddr + OFF_SF_MC_PSTATE).toNat = frameAddr.toNat + 0x240 := by
    simpa [OFF_SF_MC_PSTATE] using bv_add_toNat_noWrap (a := frameAddr) (n := 0x240) (by omega)
  have houtside : a.toNat < frameAddr.toNat + 0x228 ∨ frameAddr.toNat + 0x240 ≤ a.toNat := by
    simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, hlo, hhi] at hout; omega
  have hpc : (frameAddr + OFF_SF_MC_PC).toNat = frameAddr.toNat + 0x238 := by
    simpa [OFF_SF_MC_PC] using bv_add_toNat_noWrap (a := frameAddr) (n := 0x238) (by omega)
  have hsp : (frameAddr + OFF_SF_MC_SP).toNat = frameAddr.toNat + 0x230 := by
    simpa [OFF_SF_MC_SP] using bv_add_toNat_noWrap (a := frameAddr) (n := 0x230) (by omega)
  dsimp only [patchUContextCall]
  have h8 := leBytes64_length
  rw [writeBytes_cells_outside _ _ _ (by rw [h8]; omega) (by rw [h8]; intro ⟨_, _⟩; omega),
      writeBytes_cells_outside _ _ _ (by rw [h8]; omega) (by rw [h8]; intro ⟨_, _⟩; omega),
      writeBytes_cells_outside _ _ _ (by rw [h8]; omega) (by rw [h8]; intro ⟨_, _⟩; omega)]

theorem patchUContextCall_perm_eq (mem : Memory)
    (frameAddr newSp resumePc targetPc a : BitVec 64) :
    (patchUContextCall mem frameAddr newSp resumePc targetPc).perm a = mem.perm a := by
  simp [patchUContextCall, writeBytes_perm]

theorem patchUContextCall_canRead {mem : Memory} {frameAddr newSp resumePc targetPc addr : BitVec 64}
    {n : Nat} (hr : mem.canRead addr n = true) :
    (patchUContextCall mem frameAddr newSp resumePc targetPc).canRead addr n = true :=
  writeBytes_canRead (writeBytes_canRead (writeBytes_canRead hr))

/-! ## 2. Symbolic Read-Back Lemmas for `writeRtSigFrame` -/

/-- Exact round-trip for Linux AArch64 `sigcontext.pstate` encoding and `valid_native_regs`. -/
theorem encode_decode_pstate (ps : PState) (dit : Bool) :
    decodePstate? (encodePstate ps dit) = some (ps, dit) := by
  rcases ps with ⟨n, z, c, v⟩; cases n <;> cases z <;> cases c <;> cases v <;> cases dit <;> rfl

private theorem writeBytes_read8_disjoint_frame (m : Memory) (frameAddr : BitVec 64)
    {off₁ off₂ : Nat} (bs : List (BitVec 8))
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hb1 : off₁ < RT_SIGFRAME_TOTAL_BYTES) (hb2 : off₂ + bs.length ≤ RT_SIGFRAME_TOTAL_BYTES)
    (hdisj : off₁ < off₂ ∨ off₂ + bs.length ≤ off₁) :
    (m.writeBytes (frameAddr + BitVec.ofNat 64 off₂) bs).read8 (frameAddr + BitVec.ofNat 64 off₁) =
      m.read8 (frameAddr + BitVec.ofNat 64 off₁) := by
  simp only [RT_SIGFRAME_SIZE, RT_SIGFRAME_TOTAL_BYTES, USER_VA_LIMIT] at hva hb1 hb2
  have ht1 := bv_add_toNat_noWrap (a := frameAddr) (n := off₁) (by omega)
  have ht2 := bv_add_toNat_noWrap (a := frameAddr) (n := off₂) (by omega)
  have hc := writeBytes_cells_outside m (frameAddr + BitVec.ofNat 64 off₂) bs
    (a := frameAddr + BitVec.ofNat 64 off₁) (by omega) (by intro ⟨_, _⟩; omega)
  simp only [Mem.read8, hc]

private theorem writeBytes_read64_disjoint_frame (m : Memory) (frameAddr : BitVec 64)
    {off₁ off₂ : Nat} (bs : List (BitVec 8))
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hb1 : off₁ + 8 ≤ RT_SIGFRAME_TOTAL_BYTES) (hb2 : off₂ + bs.length ≤ RT_SIGFRAME_TOTAL_BYTES)
    (hdisj : off₁ + 8 ≤ off₂ ∨ off₂ + bs.length ≤ off₁) :
    (m.writeBytes (frameAddr + BitVec.ofNat 64 off₂) bs).read64 (frameAddr + BitVec.ofNat 64 off₁) =
      m.read64 (frameAddr + BitVec.ofNat 64 off₁) := by
  have hb : ∀ j : Nat, j < 8 →
      (m.writeBytes (frameAddr + BitVec.ofNat 64 off₂) bs).read8
        (frameAddr + BitVec.ofNat 64 off₁ + BitVec.ofNat 64 j) =
      m.read8 (frameAddr + BitVec.ofNat 64 off₁ + BitVec.ofNat 64 j) := by
    intro j hj; rw [bv_add_ofNat64_assoc]
    exact writeBytes_read8_disjoint_frame m frameAddr bs hva (by omega) hb2 (by omega)
  simp only [Mem.read64, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

private theorem writeRtSigFrame_read8_ucHeader (mem : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool)
    (siPid siUid : BitVec 32)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) (i : Nat) (hi : i < 48) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).read8 (frameAddr + OFF_SF_UC + BitVec.ofNat 64 i) =
      (leBytes64 0#64 ++ leBytes64 0#64 ++ ts.sigAltStack.toBytes ts.sp ++ leBytes64 ts.sigMask)[i]'(by
        simp [leBytes64, sigAltStack_toBytes_length]; omega) := by
  dsimp only [writeRtSigFrame, OFF_SF_UC, OFF_SF_MC_FAULT_ADDR, OFF_SF_FPSIMD, OFF_SF_NEXT_FRAME]
  rw [bv_add_ofNat64_assoc,
      writeBytes_read8_disjoint_frame _ frameAddr (off₁ := 0x080 + i) (off₂ := 0x1250) _ hva
        (by simp [RT_SIGFRAME_TOTAL_BYTES]; omega) (by simp [leBytes64, RT_SIGFRAME_TOTAL_BYTES]) (Or.inl (by omega)),
      writeBytes_read8_disjoint_frame _ frameAddr (off₁ := 0x080 + i) (off₂ := 0x250) _ hva
        (by simp [RT_SIGFRAME_TOTAL_BYTES]; omega)
        (by simp [encodeFpsimdContext_length, leBytes32, RT_SIGFRAME_TOTAL_BYTES]) (Or.inl (by omega)),
      writeBytes_read8_disjoint_frame _ frameAddr (off₁ := 0x080 + i) (off₂ := 0x130) _ hva
        (by simp [RT_SIGFRAME_TOTAL_BYTES]; omega)
        (by simp [leBytes64, encodeRegs31_length, RT_SIGFRAME_TOTAL_BYTES]) (Or.inl (by omega)),
      ← bv_add_ofNat64_assoc]
  have h0 := bv_add_toNat_noWrap (a := frameAddr) (n := 0x080)
    (by simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva; omega)
  exact writeBytes_read8_inside _ _ _
    (by simp only [List.length_append, leBytes64_length, sigAltStack_toBytes_length,
          RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva ⊢; omega)
    i (by simp [leBytes64_length, sigAltStack_toBytes_length]; omega)

private theorem writeRtSigFrame_read8_scCore (mem : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool)
    (siPid siUid : BitVec 32)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) (i : Nat) (hi : i < 280) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).read8
        (frameAddr + OFF_SF_MC_FAULT_ADDR + BitVec.ofNat 64 i) =
      (leBytes64 0#64 ++ encodeRegs31 ts.regs ++ leBytes64 ts.sp ++ leBytes64 ts.pc ++
        leBytes64 (encodePstate ts.pstate ts.dit))[i]'(by simp [leBytes64_length, encodeRegs31_length]; omega) := by
  dsimp only [writeRtSigFrame, OFF_SF_MC_FAULT_ADDR, OFF_SF_FPSIMD, OFF_SF_NEXT_FRAME]
  rw [bv_add_ofNat64_assoc,
      writeBytes_read8_disjoint_frame _ frameAddr (off₁ := 0x130 + i) (off₂ := 0x1250) _ hva
        (by simp [RT_SIGFRAME_TOTAL_BYTES]; omega) (by simp [leBytes64, RT_SIGFRAME_TOTAL_BYTES]) (Or.inl (by omega)),
      writeBytes_read8_disjoint_frame _ frameAddr (off₁ := 0x130 + i) (off₂ := 0x250) _ hva
        (by simp [RT_SIGFRAME_TOTAL_BYTES]; omega)
        (by simp [encodeFpsimdContext_length, leBytes32, RT_SIGFRAME_TOTAL_BYTES]) (Or.inl (by omega)),
      ← bv_add_ofNat64_assoc]
  have h0 := bv_add_toNat_noWrap (a := frameAddr) (n := 0x130)
    (by simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva; omega)
  exact writeBytes_read8_inside _ _ _
    (by simp only [List.length_append, leBytes64_length, encodeRegs31_length,
          RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva ⊢; omega)
    i (by simp [leBytes64_length, encodeRegs31_length]; omega)

private theorem writeRtSigFrame_read8_fpsimd (mem : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool)
    (siPid siUid : BitVec 32)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) (i : Nat) (hi : i < 536) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).read8
        (frameAddr + OFF_SF_FPSIMD + BitVec.ofNat 64 i) =
      (encodeFpsimdContext ts ++ leBytes32 0#32 ++ leBytes32 0#32)[i]'(by
        simp [encodeFpsimdContext_length, leBytes32_length]; omega) := by
  dsimp only [writeRtSigFrame, OFF_SF_FPSIMD, OFF_SF_NEXT_FRAME]
  rw [bv_add_ofNat64_assoc,
      writeBytes_read8_disjoint_frame _ frameAddr (off₁ := 0x250 + i) (off₂ := 0x1250) _ hva
        (by simp [RT_SIGFRAME_TOTAL_BYTES]; omega) (by simp [leBytes64, RT_SIGFRAME_TOTAL_BYTES]) (Or.inl (by omega)),
      ← bv_add_ofNat64_assoc]
  have h0 := bv_add_toNat_noWrap (a := frameAddr) (n := 0x250)
    (by simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva; omega)
  exact writeBytes_read8_inside _ _ _
    (by simp only [List.length_append, encodeFpsimdContext_length, leBytes32_length,
          RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva ⊢; omega)
    i (by simp [encodeFpsimdContext_length, leBytes32_length]; omega)

private theorem writeRtSigFrame_readReg64 (mem : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool)
    (siPid siUid : BitVec 32)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) {k : Nat} (hk : k < 31) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).read64
      (frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * k)) = ts.regs.read (BitVec.ofNat 5 k) := by
  apply read64_of_leBytes64_bytes; intro j hj
  have haddr : frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j =
      frameAddr + OFF_SF_MC_FAULT_ADDR + BitVec.ofNat 64 (8 + (8 * k + j)) := by
    rw [bv_add_ofNat64_assoc, show frameAddr + OFF_SF_MC_REGS = frameAddr + OFF_SF_MC_FAULT_ADDR + 8#64 from by
      simpa [OFF_SF_MC_REGS, OFF_SF_MC_FAULT_ADDR] using (bv_add_ofNat64_assoc frameAddr 0x130 8).symm]
    exact bv_add_ofNat64_assoc _ 8 (8 * k + j)
  rw [haddr, writeRtSigFrame_read8_scCore mem frameAddr sig sa ts fromShared siPid siUid hva (8 + (8 * k + j)) (by omega)]
  have hL1 : (leBytes64 0#64 ++ encodeRegs31 ts.regs).length = 256 := by
    rw [List.length_append, encodeRegs31_length]; rfl
  have hL2 : (leBytes64 0#64 ++ encodeRegs31 ts.regs ++ leBytes64 ts.sp).length = 264 := by
    rw [List.length_append, hL1]; rfl
  have hL3 : (leBytes64 0#64 ++ encodeRegs31 ts.regs ++ leBytes64 ts.sp ++ leBytes64 ts.pc).length = 272 := by
    rw [List.length_append, hL2]; rfl
  rw [getElem_append_l (by rw [hL3]; omega), getElem_append_l (by rw [hL2]; omega),
      getElem_append_l (by rw [hL1]; omega), getElem_append_r (leBytes64_length 0#64) (by omega)]
  have hget := flatMap_range_getElem 31 8
    (fun i => leBytes64 (ts.regs.read (BitVec.ofNat 5 i))) (fun _ => leBytes64_length _) k j hk hj
  have hidx : 8 + (8 * k + j) - 8 = k * 8 + j := by omega
  rw [show (encodeRegs31 ts.regs)[8 + (8 * k + j) - 8]'(by rw [encodeRegs31_length]; omega) =
      ((List.range 31).flatMap fun i => leBytes64 (ts.regs.read (BitVec.ofNat 5 i)))[k * 8 + j]'(by
        rw [flatMap_range_length 31 8 _ (fun _ => leBytes64_length _)]; exact mul_add_lt_mul hk hj) from by
    unfold encodeRegs31; congr 1]
  exact hget

/-- Reading `uc_mcontext.regs` at `frameAddr + OFF_SF_MC_REGS` recovers `ts.regs.read r` for every
    architectural GPR `r ≠ 31#5`. -/
theorem readRegs31_writeRtSigFrame (mem mem' : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false)
    {siPid siUid : BitVec 32}
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (heq : MemBytesEqOn (frameAddr + OFF_SF_MC_REGS) 248
      (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) mem')
    (r : BitVec 5) (hr : r ≠ 31#5) :
    (readRegs31 mem' (frameAddr + OFF_SF_MC_REGS)).read r = ts.regs.read r := by
  have hlt : r.toNat < 31 := by
    have h32 := r.isLt; have hne : r.toNat ≠ 31 := fun h => hr (BitVec.eq_of_toNat_eq h); omega
  unfold readRegs31; rw [foldl_regWrite_read 31 (by omega)]; simp only [hlt, ↓reduceIte]
  rw [memBytesEqOn_read64 (memBytesEqOn_sub heq (by omega)),
      writeRtSigFrame_readReg64 mem frameAddr sig sa ts fromShared siPid siUid hva hlt]
  simp [BitVec.ofNat_toNat]

/-- Exact `RegFile` recovery when `ts.regs.read 31#5 = 0#64`. -/
theorem readRegs31_writeRtSigFrame_eq (mem mem' : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false)
    {siPid siUid : BitVec 32}
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (heq : MemBytesEqOn (frameAddr + OFF_SF_MC_REGS) 248
      (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) mem')
    (hxzr : ts.regs.read 31#5 = 0#64) :
    readRegs31 mem' (frameAddr + OFF_SF_MC_REGS) = ts.regs := by
  apply regFile_eq_of_read; intro r
  by_cases hr : r = 31#5
  · subst hr
    have h0 : (readRegs31 mem' (frameAddr + OFF_SF_MC_REGS)).read 31#5 = 0#64 := by
      unfold readRegs31; rw [foldl_regWrite_read 31 (by omega)]
      simp only [show ¬ ((31#5 : BitVec 5).toNat < 31) by decide, ↓reduceIte]; rfl
    exact h0.trans hxzr.symm
  · exact readRegs31_writeRtSigFrame mem mem' frameAddr sig sa ts fromShared hva heq r hr

private theorem readVRegs32_writeRtSigFrame (mem mem' : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool)
    (siPid siUid : BitVec 32)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (heq : MemBytesEqOn (frameAddr + OFF_SF_FPSIMD) 536
      (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) mem') :
    readVRegs32 mem' (frameAddr + OFF_SF_FPSIMD + 16#64) = ts.vregs := by
  apply vregFile_eq_of_read; intro r
  have hlt := r.isLt
  unfold readVRegs32; rw [foldl_vregWrite_read 32 (by omega)]; simp only [hlt, ↓reduceIte]
  have hsub : MemBytesEqOn (frameAddr + OFF_SF_FPSIMD + 16#64 + BitVec.ofNat 64 (16 * r.toNat)) 16
      (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) mem' := by
    rw [bv_add_ofNat64_assoc]; exact memBytesEqOn_sub heq (by omega)
  rw [memBytesEqOn_read128 hsub]; apply read128_of_leBytes128_bytes; intro j hj
  rw [bv_add_ofNat64_assoc, bv_add_ofNat64_assoc,
      writeRtSigFrame_read8_fpsimd mem frameAddr sig sa ts fromShared siPid siUid hva (16 + (16 * r.toNat + j)) (by omega)]
  have hfp : (encodeFpsimdContext ts ++ leBytes32 0#32).length = 532 := by
    rw [List.length_append, encodeFpsimdContext_length]; rfl
  rw [getElem_append_l (by rw [hfp]; omega), getElem_append_l (by rw [encodeFpsimdContext_length]; omega)]
  unfold encodeFpsimdContext; simp only [List.append_assoc]
  rw [getElem_append_r (leBytes32_length _) (by omega), getElem_append_r (leBytes32_length _) (by omega),
      getElem_append_r (leBytes32_length _) (by omega), getElem_append_r (leBytes32_length _) (by omega)]
  have hidx : 16 + (16 * r.toNat + j) - 4 - 4 - 4 - 4 = r.toNat * 16 + j := by omega
  have hget := flatMap_range_getElem 32 16
    (fun i => leBytes128 (ts.vregs.read (BitVec.ofNat 5 i))) (fun _ => rfl) r.toNat j hlt hj
  rw [show (encodeVRegs32 ts.vregs)[16 + (16 * r.toNat + j) - 4 - 4 - 4 - 4]'(by
        rw [encodeVRegs32_length]; omega) =
      ((List.range 32).flatMap fun i => leBytes128 (ts.vregs.read (BitVec.ofNat 5 i)))[r.toNat * 16 + j]'(by
        rw [flatMap_range_length 32 16 _ (fun _ => rfl)]; exact mul_add_lt_mul hlt hj) from by
    unfold encodeVRegs32; congr 1]
  rw [BitVec.ofNat_toNat] at hget; exact hget

/-- Parsing `uc_mcontext.__reserved[4096]` through any memory agreeing with `writeRtSigFrame` on
    `[frameAddr + OFF_SF_FPSIMD, frameAddr + OFF_SF_END_REC + 8)` recovers
    `(ts.fpsr &&& fpsrMask, ts.fpcr &&& cpu.fpcrWriteMask, ts.vregs)` for any `cpu : CpuProfile`
    whenever `ts.fpcr` has no unsupported extension bits (`fpcrUnsupportedExtMask`). -/
theorem parseReservedRecs_writeRtSigFrame (mem mem' : Memory) (cpu : CpuProfile)
    (frameAddr : BitVec 64) (sig : BitVec 32) (sa : SigAction) (ts : ThreadState)
    (fromShared : Bool := false) {siPid siUid : BitVec 32}
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (heq : MemBytesEqOn (frameAddr + OFF_SF_FPSIMD) 536
      (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) mem') :
    parseReservedRecs mem' cpu (frameAddr + OFF_SF_MC_RESERVED) 256 0 none =
      .ok (ts.fpsr &&& Arm64.fpsrMask) (ts.fpcr &&& cpu.fpcrWriteMask) ts.vregs := by
  have hL532 : (encodeFpsimdContext ts ++ leBytes32 0#32).length = 532 := by
    rw [List.length_append, encodeFpsimdContext_length, leBytes32_length]
  have hread32 : ∀ (off : Nat) (v : BitVec 32) (hle : off + 4 ≤ 536),
      (∀ j : Nat, (hj : j < 4) →
        (encodeFpsimdContext ts ++ leBytes32 0#32 ++ leBytes32 0#32)[off + j]'(by
          rw [List.length_append, hL532, leBytes32_length]; omega) = (leBytes32 v)[j]'hj) →
      mem'.read32 (frameAddr + OFF_SF_FPSIMD + BitVec.ofNat 64 off) = v := by
    intro off v hle hbytes
    rw [memBytesEqOn_read32 (memBytesEqOn_sub heq hle)]
    apply read32_of_leBytes32_bytes; intro j hj
    rw [bv_add_ofNat64_assoc, writeRtSigFrame_read8_fpsimd mem frameAddr sig sa ts fromShared siPid siUid hva (off + j) (by omega)]
    exact hbytes j hj
  have hmagic : mem'.read32 (frameAddr + OFF_SF_FPSIMD) = FPSIMD_MAGIC := by
    simpa using hread32 0 FPSIMD_MAGIC (by omega) fun j hj => by
      rw [getElem_append_l (by rw [hL532]; omega), getElem_append_l (by rw [encodeFpsimdContext_length]; omega)]
      unfold encodeFpsimdContext; simp only [List.append_assoc]
      rw [getElem_append_l (by rw [leBytes32_length]; omega)]; simp only [Nat.zero_add]; rfl
  have hsize : mem'.read32 (frameAddr + OFF_SF_FPSIMD + 4#64) = FPSIMD_CONTEXT_SIZE :=
    hread32 4 FPSIMD_CONTEXT_SIZE (by omega) fun j hj => by
      rw [getElem_append_l (by rw [hL532]; omega), getElem_append_l (by rw [encodeFpsimdContext_length]; omega)]
      unfold encodeFpsimdContext; simp only [List.append_assoc]
      rw [getElem_append_r (leBytes32_length _) (by omega), getElem_append_l (by rw [leBytes32_length]; omega)]
      simp only [Nat.add_sub_cancel_left]; rfl
  have hfpsr : mem'.read32 (frameAddr + OFF_SF_FPSIMD + 8#64) = ts.fpsr :=
    hread32 8 ts.fpsr (by omega) fun j hj => by
      rw [getElem_append_l (by rw [hL532]; omega), getElem_append_l (by rw [encodeFpsimdContext_length]; omega)]
      unfold encodeFpsimdContext; simp only [List.append_assoc]
      rw [getElem_append_r (leBytes32_length _) (by omega), getElem_append_r (leBytes32_length _) (by omega),
          getElem_append_l (by rw [leBytes32_length]; omega)]; congr 1; omega
  have hfpcr : mem'.read32 (frameAddr + OFF_SF_FPSIMD + 12#64) = ts.fpcr :=
    hread32 12 ts.fpcr (by omega) fun j hj => by
      rw [getElem_append_l (by rw [hL532]; omega), getElem_append_l (by rw [encodeFpsimdContext_length]; omega)]
      unfold encodeFpsimdContext; simp only [List.append_assoc]
      rw [getElem_append_r (leBytes32_length _) (by omega), getElem_append_r (leBytes32_length _) (by omega),
          getElem_append_r (leBytes32_length _) (by omega), getElem_append_l (by rw [leBytes32_length]; omega)]
      congr 1; omega
  have hend0 : mem'.read32 (frameAddr + OFF_SF_FPSIMD + BitVec.ofNat 64 528) = 0#32 :=
    hread32 528 0#32 (by omega) fun j hj => by
      rw [getElem_append_l (by rw [hL532]; omega), getElem_append_r (encodeFpsimdContext_length ts) (by omega)]
      simp only [Nat.add_sub_cancel_left]; rfl
  have hend4 : mem'.read32 (frameAddr + OFF_SF_FPSIMD + BitVec.ofNat 64 528 + 4#64) = 0#32 := by
    rw [bv_add_ofNat64_assoc]
    exact hread32 532 0#32 (by omega) fun j hj => by
      rw [getElem_append_r hL532 (by omega)]; simp only [Nat.add_sub_cancel_left]; rfl
  have hvregs := readVRegs32_writeRtSigFrame mem mem' frameAddr sig sa ts fromShared siPid siUid hva heq
  change parseReservedRecs mem' cpu (frameAddr + OFF_SF_FPSIMD) 256 0 none = _
  unfold parseReservedRecs
  simp only [BitVec.add_zero, hmagic, hsize, hfpsr, hfpcr, hfpcrExt, hvregs,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    FPSIMD_MAGIC, FPSIMD_CONTEXT_SIZE, SIGCONTEXT_RESERVED_SIZE]
  unfold parseReservedRecs
  simp only [show (0x210#32 : BitVec 32).toNat = 528 from rfl, Nat.zero_add,
    hend0, hend4, SIGCONTEXT_RESERVED_SIZE]
  rfl

private theorem writeRtSigFrame_read_ucStack_byte (mem : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool)
    (siPid siUid : BitVec 32)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) (j : Nat) (hj : j < 24) :
    (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid).read8 (frameAddr + OFF_SF_UC_STACK + BitVec.ofNat 64 j) =
      (ts.sigAltStack.toBytes ts.sp)[j]'(by rw [sigAltStack_toBytes_length]; exact hj) := by
  rw [show frameAddr + OFF_SF_UC_STACK + BitVec.ofNat 64 j = frameAddr + OFF_SF_UC + BitVec.ofNat 64 (16 + j) from by
    rw [show frameAddr + OFF_SF_UC_STACK = frameAddr + OFF_SF_UC + 16#64 from by
      simpa [OFF_SF_UC_STACK, OFF_SF_UC] using (bv_add_ofNat64_assoc frameAddr 0x080 16).symm]
    exact bv_add_ofNat64_assoc _ 16 j]
  rw [writeRtSigFrame_read8_ucHeader mem frameAddr sig sa ts fromShared siPid siUid hva (16 + j) (by omega)]
  have hL40 : (leBytes64 0#64 ++ leBytes64 0#64 ++ ts.sigAltStack.toBytes ts.sp).length = 40 := by
    rw [List.length_append, List.length_append, sigAltStack_toBytes_length]; rfl
  rw [getElem_append_l (by rw [hL40]; omega), getElem_append_r (k := 16) rfl (by omega)]; congr 1; omega

/-- Reading `sp`, `pc`, `pstate`, `uc_sigmask`, and `uc_stack` through any memory agreeing with
    `writeRtSigFrame` on the populated `rt_sigframe` fields recovers the saved thread fields. -/
theorem read_sp_pc_pstate_sigmask_writeRtSigFrame (mem mem' : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false)
    {siPid siUid : BitVec 32}
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (heq : SigFrameDataEq frameAddr (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) mem') :
    mem'.read64 (frameAddr + OFF_SF_MC_SP) = ts.sp ∧
    mem'.read64 (frameAddr + OFF_SF_MC_PC) = ts.pc ∧
    mem'.read64 (frameAddr + OFF_SF_MC_PSTATE) = encodePstate ts.pstate ts.dit ∧
    mem'.read64 (frameAddr + OFF_SF_UC_SIGMASK) = ts.sigMask ∧
    mem'.readBytes (frameAddr + OFF_SF_UC_STACK) 24 = ts.sigAltStack.toBytes ts.sp := by
  have hL1 : (leBytes64 0#64 ++ encodeRegs31 ts.regs).length = 256 := by
    rw [List.length_append, encodeRegs31_length]; rfl
  have hL2 : (leBytes64 0#64 ++ encodeRegs31 ts.regs ++ leBytes64 ts.sp).length = 264 := by
    rw [List.length_append, hL1]; rfl
  have hL3 : (leBytes64 0#64 ++ encodeRegs31 ts.regs ++ leBytes64 ts.sp ++ leBytes64 ts.pc).length = 272 := by
    rw [List.length_append, hL2]; rfl
  have hsc : ∀ (off : Nat) (v : BitVec 64) (hge : 8 ≤ off) (hle : off + 8 ≤ 280),
      (∀ j : Nat, (hj : j < 8) →
        (leBytes64 0#64 ++ encodeRegs31 ts.regs ++ leBytes64 ts.sp ++ leBytes64 ts.pc ++
          leBytes64 (encodePstate ts.pstate ts.dit))[off + j]'(by
            rw [List.length_append, hL3, leBytes64_length]; omega) = (leBytes64 v)[j]'hj) →
      mem'.read64 (frameAddr + OFF_SF_MC_FAULT_ADDR + BitVec.ofNat 64 off) = v := by
    intro off v hge hle hbytes
    have haddr : frameAddr + OFF_SF_MC_FAULT_ADDR + BitVec.ofNat 64 off =
        frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (off - 8) := by
      rw [show frameAddr + OFF_SF_MC_REGS = frameAddr + OFF_SF_MC_FAULT_ADDR + 8#64 from by
        simpa [OFF_SF_MC_REGS, OFF_SF_MC_FAULT_ADDR] using (bv_add_ofNat64_assoc frameAddr 0x130 8).symm,
        bv_add_ofNat64_assoc]; congr 2; omega
    rw [haddr, memBytesEqOn_read64 (memBytesEqOn_sub heq.2.1 (by omega)), ← haddr]
    apply read64_of_leBytes64_bytes; intro j hj
    rw [bv_add_ofNat64_assoc, writeRtSigFrame_read8_scCore mem frameAddr sig sa ts fromShared siPid siUid hva (off + j) (by omega)]
    exact hbytes j hj
  have hsp : mem'.read64 (frameAddr + OFF_SF_MC_SP) = ts.sp := by
    rw [show frameAddr + OFF_SF_MC_SP = frameAddr + OFF_SF_MC_FAULT_ADDR + BitVec.ofNat 64 256 from by
      simpa [OFF_SF_MC_SP, OFF_SF_MC_FAULT_ADDR] using (bv_add_ofNat64_assoc frameAddr 0x130 256).symm]
    exact hsc 256 ts.sp (by omega) (by omega) fun j hj => by
      rw [getElem_append_l (by rw [hL3]; omega), getElem_append_l (by rw [hL2]; omega),
          getElem_append_r hL1 (by omega)]; simp only [Nat.add_sub_cancel_left]; rfl
  have hpc : mem'.read64 (frameAddr + OFF_SF_MC_PC) = ts.pc := by
    rw [show frameAddr + OFF_SF_MC_PC = frameAddr + OFF_SF_MC_FAULT_ADDR + BitVec.ofNat 64 264 from by
      simpa [OFF_SF_MC_PC, OFF_SF_MC_FAULT_ADDR] using (bv_add_ofNat64_assoc frameAddr 0x130 264).symm]
    exact hsc 264 ts.pc (by omega) (by omega) fun j hj => by
      rw [getElem_append_l (by rw [hL3]; omega), getElem_append_r hL2 (by omega)]
      simp only [Nat.add_sub_cancel_left]; rfl
  have hpstate : mem'.read64 (frameAddr + OFF_SF_MC_PSTATE) = encodePstate ts.pstate ts.dit := by
    rw [show frameAddr + OFF_SF_MC_PSTATE = frameAddr + OFF_SF_MC_FAULT_ADDR + BitVec.ofNat 64 272 from by
      simpa [OFF_SF_MC_PSTATE, OFF_SF_MC_FAULT_ADDR] using (bv_add_ofNat64_assoc frameAddr 0x130 272).symm]
    exact hsc 272 (encodePstate ts.pstate ts.dit) (by omega) (by omega) fun j hj => by
      rw [getElem_append_r hL3 (by omega)]; simp only [Nat.add_sub_cancel_left]; rfl
  have hmask : mem'.read64 (frameAddr + OFF_SF_UC_SIGMASK) = ts.sigMask := by
    have hsub : MemBytesEqOn (frameAddr + OFF_SF_UC_SIGMASK) 8
        (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) mem' := by
      simpa [OFF_SF_UC_SIGMASK, OFF_SF_UC_STACK, bv_add_ofNat64_assoc] using
        memBytesEqOn_sub heq.1 (off := 24) (n := 8) (by omega)
    rw [memBytesEqOn_read64 hsub]; apply read64_of_leBytes64_bytes; intro j hj
    rw [show frameAddr + OFF_SF_UC_SIGMASK + BitVec.ofNat 64 j = frameAddr + OFF_SF_UC + BitVec.ofNat 64 (40 + j) from by
      rw [show frameAddr + OFF_SF_UC_SIGMASK = frameAddr + OFF_SF_UC + 40#64 from by
        simpa [OFF_SF_UC_SIGMASK, OFF_SF_UC] using (bv_add_ofNat64_assoc frameAddr 0x080 40).symm]
      exact bv_add_ofNat64_assoc _ 40 j]
    rw [writeRtSigFrame_read8_ucHeader mem frameAddr sig sa ts fromShared siPid siUid hva (40 + j) (by omega)]
    have hL40 : (leBytes64 0#64 ++ leBytes64 0#64 ++ ts.sigAltStack.toBytes ts.sp).length = 40 := by
      rw [List.length_append, List.length_append, sigAltStack_toBytes_length]; rfl
    rw [getElem_append_r hL40 (by omega)]; simp only [Nat.add_sub_cancel_left]; rfl
  have hstack : mem'.readBytes (frameAddr + OFF_SF_UC_STACK) 24 = ts.sigAltStack.toBytes ts.sp := by
    rw [memBytesEqOn_readBytes (fun i hi => heq.1 i (by omega))]
    have hlen : ∀ (m : Memory) (b : BitVec 64) (n : Nat), (m.readBytes b n).length = n := by
      intro m b n; induction n generalizing b with | zero => rfl | succ _ ih => simp [Mem.readBytes, ih]
    have hget : ∀ (m : Memory) (b : BitVec 64) (n i : Nat) (hi : i < n),
        (m.readBytes b n)[i]'(by rw [hlen]; exact hi) = m.read8 (b + BitVec.ofNat 64 i) := by
      intro m b n; induction n generalizing b with
      | zero => intro _ hi; cases hi
      | succ _ ih =>
        intro i hi; cases i with
        | zero => simp [Mem.readBytes]
        | succ j => simp only [Mem.readBytes, List.getElem_cons_succ]; rw [ih (b + 1#64) j (by omega), bv_add_one_add_ofNat64]
    apply List.ext_getElem (by rw [hlen, sigAltStack_toBytes_length]); intro i hi1 _
    have hi24 : i < 24 := by rw [hlen] at hi1; exact hi1
    rw [hget _ _ 24 i hi24]; exact writeRtSigFrame_read_ucStack_byte mem frameAddr sig sa ts fromShared siPid siUid hva i hi24
  exact ⟨hsp, hpc, hpstate, hmask, hstack⟩

/-- `restoreAltStack` recovers `ts.sigAltStack` verbatim under `CanonicalSigAltStack`. -/
theorem restoreAltStack_writeRtSigFrame (mem mem' : Memory) (frameAddr sp' : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (cur : SigAltStack)
    (fromShared : Bool := false) {siPid siUid : BitVec 32}
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (heq : MemBytesEqOn (frameAddr + OFF_SF_UC_STACK) 24
      (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) mem')
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : cur.onSigStack sp' = false ∨ cur = ts.sigAltStack) :
    restoreAltStack mem' (frameAddr + OFF_SF_UC_STACK) sp' cur = ts.sigAltStack := by
  have hbyte : ∀ j : Nat, (hj : j < 24) →
      mem'.read8 (frameAddr + OFF_SF_UC_STACK + BitVec.ofNat 64 j) =
        (ts.sigAltStack.toBytes ts.sp)[j]'(by rw [sigAltStack_toBytes_length]; exact hj) :=
    fun j hj => (heq j hj).trans (writeRtSigFrame_read_ucStack_byte mem frameAddr sig sa ts fromShared siPid siUid hva j hj)
  have hssSp : mem'.read64 (frameAddr + OFF_SF_UC_STACK) = ts.sigAltStack.sp := by
    apply read64_of_leBytes64_bytes; intro j hj
    rw [hbyte j (by omega)]; simp only [SigAltStack.toBytes, List.append_assoc]
    exact getElem_append_l (by rw [leBytes64_length]; exact hj)
  have hssFlags : mem'.read32 (frameAddr + OFF_SF_UC_STACK + 8#64) = ts.sigAltStack.flags ts.sp := by
    apply read32_of_leBytes32_bytes; intro j hj
    rw [bv_add_ofNat64_assoc, hbyte (8 + j) (by omega)]; simp only [SigAltStack.toBytes, List.append_assoc]
    rw [getElem_append_r (leBytes64_length _) (by omega), getElem_append_l (by rw [leBytes32_length]; omega)]
    simp only [Nat.add_sub_cancel_left]; rfl
  have hssSize : mem'.read64 (frameAddr + OFF_SF_UC_STACK + 16#64) = ts.sigAltStack.size := by
    apply read64_of_leBytes64_bytes; intro j hj
    rw [bv_add_ofNat64_assoc, hbyte (16 + j) (by omega)]; simp only [SigAltStack.toBytes, List.append_assoc]
    rw [getElem_append_r (leBytes64_length _) (by omega), getElem_append_r (leBytes32_length _) (by omega),
        getElem_append_r (k := 4) rfl (by omega)]; congr 1; omega
  unfold restoreAltStack; simp only [hssSp, hssFlags, hssSize]
  by_cases hon : cur.onSigStack sp' = true
  · rcases hoff with hfalse | heqCur
    · rw [hon] at hfalse; cases hfalse
    · subst heqCur; simp only [hon, ↓reduceIte]
  · have honF : cur.onSigStack sp' = false := Bool.eq_false_iff.mpr hon
    rcases hcan with ⟨hsz, hfl⟩
    have hmode : (ts.sigAltStack.flags ts.sp &&& ~~~SS_AUTODISARM) = SS_DISABLE ∨
        (ts.sigAltStack.flags ts.sp &&& ~~~SS_AUTODISARM) = SS_ONSTACK ∨
        (ts.sigAltStack.flags ts.sp &&& ~~~SS_AUTODISARM) = 0#32 := by
      dsimp only [SigAltStack.flags]
      by_cases h1 : (ts.sigAltStack.size == 0#64) = true
      · simp only [h1, ↓reduceIte]; cases ts.sigAltStack.autodisarm <;> exact Or.inl (by decide)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : ts.sigAltStack.onSigStack ts.sp = true
        · simp only [h2, ↓reduceIte]; cases ts.sigAltStack.autodisarm <;> exact Or.inr (Or.inl (by decide))
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; cases ts.sigAltStack.autodisarm <;> exact Or.inr (Or.inr (by decide))
    have hbadMode :
        ((ts.sigAltStack.flags ts.sp &&& ~~~SS_AUTODISARM) != SS_DISABLE &&
         (ts.sigAltStack.flags ts.sp &&& ~~~SS_AUTODISARM) != SS_ONSTACK &&
         (ts.sigAltStack.flags ts.sp &&& ~~~SS_AUTODISARM) != 0#32) = false := by
      rcases hmode with hm | hm | hm <;> simp [hm]
    simp only [honF, Bool.false_eq_true, ↓reduceIte, hbadMode]
    rcases hsz with ⟨hsz0, hsp0⟩ | hszMin
    · have hdis : (ts.sigAltStack.flags ts.sp &&& ~~~SS_AUTODISARM) = SS_DISABLE := by
        simp only [SigAltStack.flags, hsz0, beq_self_eq_true, ↓reduceIte]
        cases ts.sigAltStack.autodisarm <;> decide
      simp only [hdis, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      ext <;> simp [hsp0, hsz0, hfl]
    · have hnotlt : ¬ ts.sigAltStack.size.toNat < MINSIGSTKSZ := by omega
      have hnz : (ts.sigAltStack.size == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h0; rw [h0] at hszMin; simp [MINSIGSTKSZ] at hszMin
      have hndis : ((ts.sigAltStack.flags ts.sp &&& ~~~SS_AUTODISARM) == SS_DISABLE) = false := by
        simp only [SigAltStack.flags, hnz, Bool.false_eq_true, ↓reduceIte]
        cases ts.sigAltStack.onSigStack ts.sp <;> cases ts.sigAltStack.autodisarm <;> decide
      simp only [decide_eq_false hnotlt, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hndis]
      ext <;> simp [hfl]

/-! ## 3. Full Symbolic Exact `rt_sigreturn` Round-Trip (`BlockedSigUrgPath` Discharge) -/

private theorem mtSigReturnStep_exact_iff
    {msRet msFinal : MtState} {tid : Tid} {ts ts_ret : ThreadState}
    {mem : Memory} {frameAddr : BitVec 64} {sig : BitVec 32} {sa : SigAction}
    {fromShared fromTrampoline : Bool} {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr) (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (hxzr : ts.regs.read 31#5 = 0#64)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack ts.sp = false ∨ ts_ret.sigAltStack = ts.sigAltStack) :
    MtSigReturnStep msRet tid ts_ret msFinal fromTrampoline ↔
      ∃ sve' : SveState, sve'.vlLen = ts_ret.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        msFinal = msRet.setThread tid
          { ts_ret with
            regs := ts.regs, vregs := ts.vregs, sp := ts.sp, pc := ts.pc,
            pstate := ts.pstate, fpsr := ts.fpsr, fpcr := ts.fpcr, dit := ts.dit,
            sigAltStack := ts.sigAltStack, sigMask := ts.sigMask,
            sigTrampolineDepth :=
              if fromTrampoline then ts_ret.sigTrampolineDepth - 1 else ts_ret.sigTrampolineDepth,
            exclMon := none, sve := sve' } := by
  have hallPerm : msRet.shared.mem.allPerm (·.r) frameAddr RT_SIGFRAME_SIZE = true :=
    (Bool.and_eq_true _ _ |>.mp hread).1
  have hregs := readRegs31_writeRtSigFrame_eq mem msRet.shared.mem frameAddr sig sa ts fromShared hva
    (fun i hi => hframe.2.1 i (by omega)) hxzr
  have hparse := parseReservedRecs_writeRtSigFrame mem msRet.shared.mem msRet.shared.cpu frameAddr
    sig sa ts fromShared hva hfpcrExt hframe.2.2
  obtain ⟨hspRead, hpcRead, hpstateRead, hmaskRead, _⟩ :=
    read_sp_pc_pstate_sigmask_writeRtSigFrame mem msRet.shared.mem frameAddr sig sa ts fromShared hva hframe
  have halt := restoreAltStack_writeRtSigFrame mem msRet.shared.mem frameAddr ts.sp sig sa ts
    ts_ret.sigAltStack fromShared hva (fun i hi => hframe.1 i (by omega)) hcan hoff
  unfold MtSigReturnStep
  simp only [hsp, halign, bne_self_eq_false, decide_eq_true hva, Bool.not_true, Bool.or_self,
    hallPerm, hread, Bool.false_eq_true, ↓reduceIte, hpstateRead, encode_decode_pstate, hparse,
    hfpsr, hfpcrMask, hregs, hspRead, hpcRead, hmaskRead, sigMask_and_not_unblockable hmask, halt]

/-- **Full symbolic exact `rt_sigreturn` round-trip** (elimination form, vDSO trampoline).
    Universally quantified over `msRet.shared.cpu : CpuProfile`, POSIX signal `sig`, and
    `fromShared : Bool`. -/
theorem rtSigReturn_after_deliver_exact
    {msRet msFinal : MtState} {tid : Tid} {ts ts_ret : ThreadState}
    {mem : Memory} {frameAddr : BitVec 64} {sig : BitVec 32} {sa : SigAction}
    {fromShared : Bool} {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr) (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (hxzr : ts.regs.read 31#5 = 0#64) (htpidr : ts_ret.tpidrEl0 = ts.tpidrEl0)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack ts.sp = false ∨ ts_ret.sigAltStack = ts.sigAltStack)
    (hdepth : ts_ret.sigTrampolineDepth = ts.sigTrampolineDepth + 1)
    (hstep : MtSigReturnStep msRet tid ts_ret msFinal true) :
    ∃ ts₂ : ThreadState,
      msFinal = msRet.setThread tid ts₂ ∧ msFinal.threads tid = some ts₂ ∧
      msFinal.shared = msRet.shared ∧ ExactUserRegs ts ts₂ ∧
      ts₂.sigTrampolineDepth = ts.sigTrampolineDepth := by
  obtain ⟨sve', _, _, rfl⟩ :=
    (mtSigReturnStep_exact_iff hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask hxzr hcan hoff).mp hstep
  exact ⟨_, rfl, by simp [MtState.setThread], rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htpidr.symm, rfl, rfl, rfl⟩,
    by simp only [↓reduceIte]; omega⟩

/-- **Full symbolic exact `rt_sigreturn` round-trip** (construction form for `BlockedSigUrgPath`,
    vDSO trampoline). -/
theorem exists_rtSigReturn_after_deliver_exact
    {msRet : MtState} {tid : Tid} {ts ts_ret : ThreadState}
    {mem : Memory} {frameAddr : BitVec 64} {sig : BitVec 32} {sa : SigAction}
    {fromShared : Bool} {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr) (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (hxzr : ts.regs.read 31#5 = 0#64) (htpidr : ts_ret.tpidrEl0 = ts.tpidrEl0)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack ts.sp = false ∨ ts_ret.sigAltStack = ts.sigAltStack)
    (hdepth : ts_ret.sigTrampolineDepth = ts.sigTrampolineDepth + 1) :
    ∃ msFinal ts₂,
      MtSigReturnStep msRet tid ts_ret msFinal true ∧
      msFinal = msRet.setThread tid ts₂ ∧ msFinal.threads tid = some ts₂ ∧
      msFinal.shared = msRet.shared ∧ ExactUserRegs ts ts₂ ∧
      ts₂.sigTrampolineDepth = ts.sigTrampolineDepth := by
  let sve₀ : SveState := { ts_ret.sve with pendingMovprfx := none }
  let ts₂ : ThreadState :=
    { ts_ret with
      regs := ts.regs, vregs := ts.vregs, sp := ts.sp, pc := ts.pc,
      pstate := ts.pstate, fpsr := ts.fpsr, fpcr := ts.fpcr, dit := ts.dit,
      sigAltStack := ts.sigAltStack, sigMask := ts.sigMask,
      sigTrampolineDepth := ts_ret.sigTrampolineDepth - 1, exclMon := none, sve := sve₀ }
  have hstep : MtSigReturnStep msRet tid ts_ret (msRet.setThread tid ts₂) true :=
    (mtSigReturnStep_exact_iff hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask hxzr hcan hoff).mpr
      ⟨sve₀, rfl, rfl, rfl⟩
  exact ⟨msRet.setThread tid ts₂, ts₂, hstep, rfl, by simp [MtState.setThread], rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htpidr.symm, rfl, rfl, rfl⟩, by dsimp only [ts₂]; omega⟩

/-- **Full symbolic exact `rt_sigreturn` round-trip** for direct `SVC #0` `SYS_rt_sigreturn`
    (`fromTrampoline = false`, e.g., when `SA_RESTORER ≠ 0`). -/
theorem rtSigReturn_after_deliver_exact_svc
    {msRet msFinal : MtState} {tid : Tid} {ts ts_ret : ThreadState}
    {mem : Memory} {frameAddr : BitVec 64} {sig : BitVec 32} {sa : SigAction}
    {fromShared : Bool} {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr) (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (hxzr : ts.regs.read 31#5 = 0#64) (htpidr : ts_ret.tpidrEl0 = ts.tpidrEl0)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack ts.sp = false ∨ ts_ret.sigAltStack = ts.sigAltStack)
    (hstep : MtSigReturnStep msRet tid ts_ret msFinal false) :
    ∃ ts₂ : ThreadState,
      msFinal = msRet.setThread tid ts₂ ∧ msFinal.threads tid = some ts₂ ∧
      msFinal.shared = msRet.shared ∧ ExactUserRegs ts ts₂ ∧
      ts₂.sigTrampolineDepth = ts_ret.sigTrampolineDepth := by
  obtain ⟨sve', _, _, rfl⟩ :=
    (mtSigReturnStep_exact_iff hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask hxzr hcan hoff).mp hstep
  exact ⟨_, rfl, by simp [MtState.setThread], rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htpidr.symm, rfl, rfl, rfl⟩, rfl⟩

/-! ## 4. Full Symbolic Call-Injection (`pushCall`) Round-Trip (`PreemptSigUrgPath` Discharge) -/

private theorem patchUContextCall_read_fields (mem : Memory)
    (frameAddr newSp resumePc targetPc : BitVec 64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) :
    let mP := patchUContextCall mem frameAddr newSp resumePc targetPc
    mP.read64 (frameAddr + OFF_SF_MC_SP) = newSp ∧
    mP.read64 (frameAddr + OFF_SF_MC_REGS + 240#64) = resumePc ∧
    mP.read64 (frameAddr + OFF_SF_MC_PC) = targetPc := by
  have hlr_eq : frameAddr + OFF_SF_MC_REGS + 240#64 = frameAddr + BitVec.ofNat 64 0x228 := by
    simpa [OFF_SF_MC_REGS] using bv_add_ofNat64_assoc frameAddr 0x138 240
  dsimp only [patchUContextCall]; rw [hlr_eq]
  have hno : ∀ k : Nat, k + 8 ≤ RT_SIGFRAME_SIZE → (frameAddr + BitVec.ofNat 64 k).toNat + 8 ≤ 2 ^ 64 := by
    intro k hk; simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva hk
    have := bv_add_toNat_noWrap (a := frameAddr) (n := k) (by omega); omega
  refine ⟨?_, ?_, read64_writeBytes_leBytes64 _ _ targetPc (hno 0x238 (by decide))⟩
  · change (((mem.writeBytes (frameAddr + BitVec.ofNat 64 0x230) (leBytes64 newSp)).writeBytes
      (frameAddr + BitVec.ofNat 64 0x228) (leBytes64 resumePc)).writeBytes
      (frameAddr + BitVec.ofNat 64 0x238) (leBytes64 targetPc)).read64
      (frameAddr + BitVec.ofNat 64 0x230) = newSp
    rw [writeBytes_read64_disjoint_frame _ frameAddr (off₁ := 0x230) (off₂ := 0x238) _ hva
          (by decide) (by simp [leBytes64_length, RT_SIGFRAME_TOTAL_BYTES]) (Or.inl (by decide)),
        writeBytes_read64_disjoint_frame _ frameAddr (off₁ := 0x230) (off₂ := 0x228) _ hva
          (by decide) (by simp [leBytes64_length, RT_SIGFRAME_TOTAL_BYTES]) (Or.inr (by simp [leBytes64_length]))]
    exact read64_writeBytes_leBytes64 _ _ newSp (hno 0x230 (by decide))
  · change (((mem.writeBytes (frameAddr + BitVec.ofNat 64 0x230) (leBytes64 newSp)).writeBytes
      (frameAddr + BitVec.ofNat 64 0x228) (leBytes64 resumePc)).writeBytes
      (frameAddr + BitVec.ofNat 64 0x238) (leBytes64 targetPc)).read64
      (frameAddr + BitVec.ofNat 64 0x228) = resumePc
    rw [writeBytes_read64_disjoint_frame _ frameAddr (off₁ := 0x228) (off₂ := 0x238) _ hva
          (by decide) (by simp [leBytes64_length, RT_SIGFRAME_TOTAL_BYTES]) (Or.inl (by decide))]
    exact read64_writeBytes_leBytes64 _ _ resumePc (hno 0x228 (by decide))

private theorem patchUContextCall_eq_outside (mem : Memory)
    (frameAddr newSp resumePc targetPc : BitVec 64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    {off len : Nat} (hbound : off + len ≤ RT_SIGFRAME_SIZE) (hdisj : off + len ≤ 0x228 ∨ 0x240 ≤ off) :
    MemBytesEqOn (frameAddr + BitVec.ofNat 64 off) len mem
      (patchUContextCall mem frameAddr newSp resumePc targetPc) := by
  have hPout := patchUContextCall_memPreservedOutside mem frameAddr newSp resumePc targetPc hva
  have hloP : (frameAddr + OFF_SF_MC_REGS + 240#64).toNat = frameAddr.toNat + 0x228 := by
    rw [show frameAddr + OFF_SF_MC_REGS + 240#64 = frameAddr + BitVec.ofNat 64 0x228 from by
      simpa [OFF_SF_MC_REGS] using bv_add_ofNat64_assoc frameAddr 0x138 240]
    exact bv_add_toNat_noWrap (by simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva; omega)
  have hhiP : (frameAddr + OFF_SF_MC_PSTATE).toNat = frameAddr.toNat + 0x240 := by
    simpa [OFF_SF_MC_PSTATE] using bv_add_toNat_noWrap (a := frameAddr) (n := 0x240)
      (by simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva; omega)
  apply memBytesEqOn_of_memPreservedOutside hPout; intro i hi ⟨h1, h2⟩
  simp only [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, hloP, hhiP] at h1 h2
  rw [bv_add_ofNat64_assoc] at h1 h2
  have hadd := bv_add_toNat_noWrap (a := frameAddr) (n := off + i)
    (by simp only [RT_SIGFRAME_SIZE, USER_VA_LIMIT] at hva hbound; omega)
  omega

private theorem mtSigReturnStep_pushCall_iff
    {msRet msFinal : MtState} {tid : Tid} {ts ts_ret : ThreadState}
    {mem : Memory} {frameAddr newSp resumePc targetPc : BitVec 64}
    {sig : BitVec 32} {sa : SigAction} {fromShared fromTrampoline : Bool}
    {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr) (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr
      (patchUContextCall (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) frameAddr newSp resumePc targetPc)
      msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack newSp = false ∨ ts_ret.sigAltStack = ts.sigAltStack) :
    MtSigReturnStep msRet tid ts_ret msFinal fromTrampoline ↔
      ∃ sve' : SveState, sve'.vlLen = ts_ret.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        msFinal = msRet.setThread tid
          { ts_ret with
            regs := readRegs31 msRet.shared.mem (frameAddr + OFF_SF_MC_REGS),
            vregs := ts.vregs, sp := newSp, pc := targetPc,
            pstate := ts.pstate, fpsr := ts.fpsr, fpcr := ts.fpcr, dit := ts.dit,
            sigAltStack := ts.sigAltStack, sigMask := ts.sigMask,
            sigTrampolineDepth :=
              if fromTrampoline then ts_ret.sigTrampolineDepth - 1 else ts_ret.sigTrampolineDepth,
            exclMon := none, sve := sve' } := by
  let mW := writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid
  let mP := patchUContextCall mW frameAddr newSp resumePc targetPc
  have huc : MemBytesEqOn (frameAddr + OFF_SF_UC_STACK) 32 mW msRet.shared.mem :=
    memBytesEqOn_trans (patchUContextCall_eq_outside mW frameAddr newSp resumePc targetPc hva
      (off := 0x090) (len := 32) (by decide) (Or.inl (by decide))) hframe.1
  have hps_sub : MemBytesEqOn (frameAddr + OFF_SF_MC_PSTATE) 8 mP msRet.shared.mem := by
    simpa [OFF_SF_MC_PSTATE, OFF_SF_MC_REGS, bv_add_ofNat64_assoc] using
      memBytesEqOn_sub hframe.2.1 (off := 264) (n := 8) (by omega)
  have hps_eq : MemBytesEqOn (frameAddr + OFF_SF_MC_PSTATE) 8 mW msRet.shared.mem :=
    memBytesEqOn_trans (patchUContextCall_eq_outside mW frameAddr newSp resumePc targetPc hva
      (off := 0x240) (len := 8) (by decide) (Or.inr (by decide))) hps_sub
  have hfp_eq : MemBytesEqOn (frameAddr + OFF_SF_FPSIMD) 536 mW msRet.shared.mem :=
    memBytesEqOn_trans (patchUContextCall_eq_outside mW frameAddr newSp resumePc targetPc hva
      (off := 0x250) (len := 536) (by decide) (Or.inr (by decide))) hframe.2.2
  have hallPerm : msRet.shared.mem.allPerm (·.r) frameAddr RT_SIGFRAME_SIZE = true :=
    (Bool.and_eq_true _ _ |>.mp hread).1
  obtain ⟨hspP, _, hpcP⟩ := patchUContextCall_read_fields mW frameAddr newSp resumePc targetPc hva
  have hsp_sub : MemBytesEqOn (frameAddr + OFF_SF_MC_SP) 8 mP msRet.shared.mem := by
    simpa [OFF_SF_MC_SP, OFF_SF_MC_REGS, bv_add_ofNat64_assoc] using
      memBytesEqOn_sub hframe.2.1 (off := 248) (n := 8) (by omega)
  have hpc_sub : MemBytesEqOn (frameAddr + OFF_SF_MC_PC) 8 mP msRet.shared.mem := by
    simpa [OFF_SF_MC_PC, OFF_SF_MC_REGS, bv_add_ofNat64_assoc] using
      memBytesEqOn_sub hframe.2.1 (off := 256) (n := 8) (by omega)
  have hmask_sub : MemBytesEqOn (frameAddr + OFF_SF_UC_SIGMASK) 8 mW msRet.shared.mem := by
    simpa [OFF_SF_UC_SIGMASK, OFF_SF_UC_STACK, bv_add_ofNat64_assoc] using
      memBytesEqOn_sub huc (off := 24) (n := 8) (by omega)
  have hbase := read_sp_pc_pstate_sigmask_writeRtSigFrame mem mW frameAddr sig sa ts fromShared hva
    (sigFrameDataEq_refl frameAddr mW)
  have hspRead : msRet.shared.mem.read64 (frameAddr + OFF_SF_MC_SP) = newSp := by
    rw [memBytesEqOn_read64 hsp_sub, hspP]
  have hpcRead : msRet.shared.mem.read64 (frameAddr + OFF_SF_MC_PC) = targetPc := by
    rw [memBytesEqOn_read64 hpc_sub, hpcP]
  have hpstateRead : msRet.shared.mem.read64 (frameAddr + OFF_SF_MC_PSTATE) =
      encodePstate ts.pstate ts.dit := by rw [memBytesEqOn_read64 hps_eq]; exact hbase.2.2.1
  have hmaskRead : msRet.shared.mem.read64 (frameAddr + OFF_SF_UC_SIGMASK) = ts.sigMask := by
    rw [memBytesEqOn_read64 hmask_sub]; exact hbase.2.2.2.1
  have hparse := parseReservedRecs_writeRtSigFrame mem msRet.shared.mem msRet.shared.cpu frameAddr
    sig sa ts fromShared hva hfpcrExt hfp_eq
  have halt := restoreAltStack_writeRtSigFrame mem msRet.shared.mem frameAddr newSp sig sa ts
    ts_ret.sigAltStack fromShared hva (fun i hi => huc i (by omega)) hcan hoff
  unfold MtSigReturnStep
  simp only [hsp, halign, bne_self_eq_false, decide_eq_true hva, Bool.not_true, Bool.or_self,
    hallPerm, hread, Bool.false_eq_true, ↓reduceIte, hpstateRead, encode_decode_pstate, hparse,
    hfpsr, hfpcrMask, hspRead, hpcRead, hmaskRead, sigMask_and_not_unblockable hmask, halt]

private theorem readRegs31_patchUContextCall
    {mem mem' : Memory} {frameAddr newSp resumePc targetPc : BitVec 64}
    {sig : BitVec 32} {sa : SigAction} {ts : ThreadState} {fromShared : Bool}
    {siPid siUid : BitVec 32}
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (heq : MemBytesEqOn (frameAddr + OFF_SF_MC_REGS) 248
      (patchUContextCall (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) frameAddr newSp resumePc targetPc)
      mem') :
    (readRegs31 mem' (frameAddr + OFF_SF_MC_REGS)).read 30#5 = resumePc ∧
    (∀ r : BitVec 5, r ≠ 30#5 → r ≠ 31#5 →
      (readRegs31 mem' (frameAddr + OFF_SF_MC_REGS)).read r = ts.regs.read r) ∧
    (readRegs31 mem' (frameAddr + OFF_SF_MC_REGS)).read 31#5 = 0#64 := by
  let mW := writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid
  refine ⟨?_, ?_, ?_⟩
  · unfold readRegs31; rw [foldl_regWrite_read 31 (by omega)]
    simp only [show (30#5 : BitVec 5).toNat < 31 by decide, ↓reduceIte]
    rw [show BitVec.ofNat 64 (8 * (30#5 : BitVec 5).toNat) = 240#64 from rfl,
        memBytesEqOn_read64 (memBytesEqOn_sub heq (off := 240) (n := 8) (by omega))]
    exact (patchUContextCall_read_fields mW frameAddr newSp resumePc targetPc hva).2.1
  · intro r hr30 hr31
    have hlt30 : r.toNat < 30 := by
      have h32 := r.isLt
      have h30 : r.toNat ≠ 30 := fun h => hr30 (BitVec.eq_of_toNat_eq h)
      have h31 : r.toNat ≠ 31 := fun h => hr31 (BitVec.eq_of_toNat_eq h); omega
    unfold readRegs31; rw [foldl_regWrite_read 31 (by omega)]
    simp only [show r.toNat < 31 by omega, ↓reduceIte]
    have hsub1 := memBytesEqOn_sub heq (off := 8 * r.toNat) (n := 8) (by omega)
    have hsub2 : MemBytesEqOn (frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * r.toNat)) 8
        mW (patchUContextCall mW frameAddr newSp resumePc targetPc) := by
      rw [show frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * r.toNat) =
            frameAddr + BitVec.ofNat 64 (0x138 + 8 * r.toNat) from by
        simpa [OFF_SF_MC_REGS] using bv_add_ofNat64_assoc frameAddr 0x138 (8 * r.toNat)]
      exact patchUContextCall_eq_outside mW frameAddr newSp resumePc targetPc hva
        (by simp [RT_SIGFRAME_SIZE]; omega) (Or.inl (by omega))
    rw [memBytesEqOn_read64 (memBytesEqOn_trans hsub2 hsub1),
        writeRtSigFrame_readReg64 mem frameAddr sig sa ts fromShared siPid siUid hva (by omega)]
    simp [BitVec.ofNat_toNat]
  · unfold readRegs31; rw [foldl_regWrite_read 31 (by omega)]
    simp only [show ¬ ((31#5 : BitVec 5).toNat < 31) by decide, ↓reduceIte]; rfl

/-- **Full symbolic call-injection (`pushCall`) `rt_sigreturn` round-trip** (elimination form).
    Universally quantified over `msRet.shared.cpu : CpuProfile`, POSIX signal `sig`, and
    `fromShared : Bool`. -/
theorem rtSigReturn_after_deliver_pushCall
    {msRet msFinal : MtState} {tid : Tid} {ts ts_ret : ThreadState}
    {mem : Memory} {frameAddr newSp resumePc targetPc : BitVec 64}
    {sig : BitVec 32} {sa : SigAction} {fromShared : Bool} {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr) (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr
      (patchUContextCall (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) frameAddr newSp resumePc targetPc)
      msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (htpidr : ts_ret.tpidrEl0 = ts.tpidrEl0)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack newSp = false ∨ ts_ret.sigAltStack = ts.sigAltStack)
    (hdepth : ts_ret.sigTrampolineDepth = ts.sigTrampolineDepth + 1)
    (hstep : MtSigReturnStep msRet tid ts_ret msFinal true) :
    ∃ ts₂ : ThreadState,
      msFinal = msRet.setThread tid ts₂ ∧ msFinal.threads tid = some ts₂ ∧
      msFinal.shared = msRet.shared ∧
      ts₂.pc = targetPc ∧ ts₂.sp = newSp ∧ ts₂.regs.read 30#5 = resumePc ∧
      (∀ r : BitVec 5, r ≠ 30#5 → r ≠ 31#5 → ts₂.regs.read r = ts.regs.read r) ∧
      ts₂.regs.read 31#5 = 0#64 ∧
      ts₂.vregs = ts.vregs ∧ ts₂.pstate = ts.pstate ∧ ts₂.fpsr = ts.fpsr ∧
      ts₂.fpcr = ts.fpcr ∧ ts₂.dit = ts.dit ∧ ts₂.tpidrEl0 = ts.tpidrEl0 ∧
      ts₂.sigMask = ts.sigMask ∧ ts₂.sigAltStack = ts.sigAltStack ∧
      ts₂.sigTrampolineDepth = ts.sigTrampolineDepth := by
  obtain ⟨sve', _, _, rfl⟩ :=
    (mtSigReturnStep_pushCall_iff hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask hcan hoff).mp hstep
  obtain ⟨hlr, hrest, hxzr⟩ := readRegs31_patchUContextCall hva (fun i hi => hframe.2.1 i (by omega))
  exact ⟨_, rfl, by simp [MtState.setThread], rfl, rfl, rfl, hlr, hrest, hxzr,
    rfl, rfl, rfl, rfl, rfl, htpidr, rfl, rfl, by simp only [↓reduceIte]; omega⟩

/-- **Full symbolic call-injection (`pushCall`) `rt_sigreturn` round-trip** (construction form
    for `PreemptSigUrgPath`). -/
theorem exists_rtSigReturn_after_deliver_pushCall
    {msRet : MtState} {tid : Tid} {ts ts_ret : ThreadState}
    {mem : Memory} {frameAddr newSp resumePc targetPc : BitVec 64}
    {sig : BitVec 32} {sa : SigAction} {fromShared : Bool} {siPid siUid : BitVec 32}
    (hsp : ts_ret.sp = frameAddr) (halign : (frameAddr &&& 15#64) = 0#64)
    (hva : frameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT)
    (hread : msRet.shared.mem.canRead frameAddr RT_SIGFRAME_SIZE = true)
    (hframe : SigFrameDataEq frameAddr
      (patchUContextCall (writeRtSigFrame mem frameAddr sig sa ts fromShared siPid siUid) frameAddr newSp resumePc targetPc)
      msRet.shared.mem)
    (hmask : (ts.sigMask &&& SIG_UNBLOCKABLE_MASK) = 0#64)
    (hfpsr : (ts.fpsr &&& Arm64.fpsrMask) = ts.fpsr)
    (hfpcrExt : (ts.fpcr &&& Arm64.fpcrUnsupportedExtMask) = 0#32)
    (hfpcrMask : (ts.fpcr &&& msRet.shared.cpu.fpcrWriteMask) = ts.fpcr)
    (htpidr : ts_ret.tpidrEl0 = ts.tpidrEl0)
    (hcan : CanonicalSigAltStack ts.sigAltStack ts.sp)
    (hoff : ts_ret.sigAltStack.onSigStack newSp = false ∨ ts_ret.sigAltStack = ts.sigAltStack)
    (hdepth : ts_ret.sigTrampolineDepth = ts.sigTrampolineDepth + 1) :
    ∃ msFinal ts₂,
      MtSigReturnStep msRet tid ts_ret msFinal true ∧
      msFinal = msRet.setThread tid ts₂ ∧ msFinal.threads tid = some ts₂ ∧
      msFinal.shared = msRet.shared ∧
      ts₂.pc = targetPc ∧ ts₂.sp = newSp ∧ ts₂.regs.read 30#5 = resumePc ∧
      (∀ r : BitVec 5, r ≠ 30#5 → r ≠ 31#5 → ts₂.regs.read r = ts.regs.read r) ∧
      ts₂.regs.read 31#5 = 0#64 ∧
      ts₂.vregs = ts.vregs ∧ ts₂.pstate = ts.pstate ∧ ts₂.fpsr = ts.fpsr ∧
      ts₂.fpcr = ts.fpcr ∧ ts₂.dit = ts.dit ∧ ts₂.tpidrEl0 = ts.tpidrEl0 ∧
      ts₂.sigMask = ts.sigMask ∧ ts₂.sigAltStack = ts.sigAltStack ∧
      ts₂.sigTrampolineDepth = ts.sigTrampolineDepth := by
  let sve₀ : SveState := { ts_ret.sve with pendingMovprfx := none }
  let ts₂ : ThreadState :=
    { ts_ret with
      regs := readRegs31 msRet.shared.mem (frameAddr + OFF_SF_MC_REGS),
      vregs := ts.vregs, sp := newSp, pc := targetPc,
      pstate := ts.pstate, fpsr := ts.fpsr, fpcr := ts.fpcr, dit := ts.dit,
      sigAltStack := ts.sigAltStack, sigMask := ts.sigMask,
      sigTrampolineDepth := ts_ret.sigTrampolineDepth - 1, exclMon := none, sve := sve₀ }
  have hstep : MtSigReturnStep msRet tid ts_ret (msRet.setThread tid ts₂) true :=
    (mtSigReturnStep_pushCall_iff hsp halign hva hread hframe hmask hfpsr hfpcrExt hfpcrMask hcan hoff).mpr
      ⟨sve₀, rfl, rfl, rfl⟩
  obtain ⟨hlr, hrest, hxzr⟩ := readRegs31_patchUContextCall hva (fun i hi => hframe.2.1 i (by omega))
  exact ⟨msRet.setThread tid ts₂, ts₂, hstep, rfl, by simp [MtState.setThread], rfl, rfl, rfl,
    hlr, hrest, hxzr, rfl, rfl, rfl, rfl, rfl, htpidr, rfl, rfl, by dsimp only [ts₂]; omega⟩

end

end ProofLib.Arm64.Concurrent.SignalPreempt
