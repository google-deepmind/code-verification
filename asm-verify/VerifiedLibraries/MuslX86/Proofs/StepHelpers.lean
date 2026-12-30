/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Hoare
public import ProofLib.X86.Logic.StackFrame
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# Placement-Generic x86-64 Stepping Helpers for `VerifiedLibraries.MuslX86`

Provides compact, reusable single-step rules and `CodeAtomLoaded` slice/relocation extractors
over `ProofLib.X86` (`X86.Reaches`, `X86.ObjLink.CodeAtomLoaded`, `ProofLib.X86.ABI.FnSpecAt`)
for the small CRT, exit, and syscall wrapper atoms in `VerifiedLibraries/MuslX86`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.X86.Lowering ProofLib.X86.ABI
open scoped X86.SepNotation

private theorem bv64_and_mask64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

private theorem bv64_and_mask32_getLsbD (x : BitVec 64) (i : Nat) :
    (x &&& 0xffffffff#64).getLsbD i = (decide (i < 32) && x.getLsbD i) := by
  have hmask : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  rw [hmask, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  have hall : (BitVec.allOnes 32).getLsbD i = decide (i < 32) := BitVec.getLsbD_allOnes
  rw [hall]
  by_cases hi : i < 32
  · simp [hi, show i < 64 by omega]
  · simp [hi]

private theorem bv32_truncate_zeroExtend (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

private theorem bv64_and_mask32_truncate (x : BitVec 64) :
    (x &&& 0xffffffff#64).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (x &&& 0xffffffff#64)).getLsbD i = (BitVec.setWidth 32 x).getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, bv64_and_mask32_getLsbD]
  simp [hi]

/-! ## 1. Little-Endian Word & `CodeAtomLoaded` Slice Helpers -/

theorem bv32_append_eq_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
  unfold X86.Obj.word32OfBytesLE
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

theorem word32_take4_eq {xs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    (h : (xs.drop off).take 4 = X86.Obj.leBytes32 v) :
    ∃ b0 b1 b2 b3,
      (xs.drop off).take 4 = [b0, b1, b2, b3] ∧
      X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = v := by
  have hlen : ((xs.drop off).take 4).length = 4 := by
    rw [h]; unfold X86.Obj.leBytes32; rfl
  rcases htake : (xs.drop off).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [htake] at hlen
  · simp [htake] at hlen
  · simp [htake] at hlen
  · simp [htake] at hlen
  · cases rest with
    | cons _ _ => simp [htake] at hlen
    | nil =>
      refine ⟨b0, b1, b2, b3, rfl, ?_⟩
      rw [← htake, h]
      exact word32OfBytesLE_leBytes32 v

theorem zeroExtend64_relocWord32_abs32 {pc target : BitVec 64} {addend : Int}
    (hrange : X86.Obj.relocInRange .abs32 pc target addend = true) :
    (X86.Obj.relocWord32 .abs32 pc target addend).zeroExtend 64 =
      target + BitVec.ofInt 64 addend := by
  unfold X86.Obj.relocInRange X86.Obj.inUnsigned32Range at hrange
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
  have hlow : (0 : Int) ≤ (target.toNat : Int) + addend := hrange.1
  have hhi : (target.toNat : Int) + addend < (2 ^ 32 : Int) := hrange.2
  have hsumLt : (target + BitVec.ofInt 64 addend).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofInt]
    have hpow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
    have hnn : (0 : Int) ≤ addend % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    have hcast : ((target.toNat + (addend % (2 ^ 64 : Int)).toNat : Nat) : Int) =
        (target.toNat : Int) + addend % (2 ^ 64 : Int) := by
      rw [Int.natCast_add, Int.toNat_of_nonneg hnn]
    have heq : (((target.toNat + (addend % (2 ^ 64 : Int)).toNat) % 2 ^ 64 : Nat) : Int) =
        (((target.toNat : Int) + addend) % (2 ^ 64 : Int)) := by
      rw [Int.natCast_emod, hpow, hcast]
      conv => lhs; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hsmall : ((target.toNat : Int) + addend) % (2 ^ 64 : Int) = (target.toNat : Int) + addend :=
      Int.emod_eq_of_lt hlow (by omega)
    rw [hpow]
    omega
  change ((target + BitVec.ofInt 64 addend).setWidth 32).setWidth 64 =
    target + BitVec.ofInt 64 addend
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt hsumLt, Nat.mod_eq_of_lt (Nat.lt_trans hsumLt (by decide))]

private theorem matchVerbatimGap_drop {n : Nat} {a s a' s' : List (BitVec 8)}
    (h : matchVerbatimGap n a s = some (a', s')) :
    a' = a.drop n ∧ s' = s.drop n := by
  induction n generalizing a s with
  | zero => simp [matchVerbatimGap] at h; exact ⟨h.1.symm, h.2.symm⟩
  | succ k ih =>
    cases a with
    | nil => simp [matchVerbatimGap] at h
    | cons ah at_ =>
      cases s with
      | nil => simp [matchVerbatimGap] at h
      | cons sh st =>
        simp only [matchVerbatimGap] at h
        split at h
        · exact ih h
        · cases h

/-- Extract the exact 4-byte patched immediate of an `abs32` or `abs32s` relocation from
    `codeAtomRealizesBytes` when all relocations in `rs` are non-GOT / non-TLS. -/
theorem codeAtomRealizesBytes_direct4 {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hsimple : ∀ r' ∈ rs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    {r : RelocSite} (hr : r ∈ rs) (hw : relocWidth r.kind = 4) :
    pos ≤ r.offset ∧
    X86.Obj.relocInRange r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend = true ∧
    (s.drop (r.offset - pos)).take 4 =
      patchCodeRelocBytes r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend := by
  induction rs generalizing pos a s with
  | nil => cases hr
  | cons r0 rs ih =>
    have hs0 := hsimple r0 (List.mem_cons_self ..)
    have hnotg : r0.kind.isGotPcRel = false := hs0.1
    have hnotgd : (r0.kind == .tlsgd) = false := beq_false_of_ne hs0.2.1
    have hnotld : (r0.kind == .tlsld) = false := beq_false_of_ne hs0.2.2
    unfold codeAtomRealizesBytes at h
    simp only [hnotg, hnotgd, hnotld, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hpos
      have hposLe : pos ≤ r0.offset := of_decide_eq_true hpos
      split at h
      · rename_i aAt sAt hgap
        obtain ⟨haAt, hsAt⟩ := matchVerbatimGap_drop hgap
        split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases List.mem_cons.mp hr with rfl | hrTail
          · refine ⟨hposLe, h.1.1, ?_⟩
            rw [hw] at h
            simpa [hsAt] using h.1.2
          · have hrec := ih h.2 (fun r' hr' => hsimple r' (List.mem_cons_of_mem _ hr')) hrTail
            have hle' : pos ≤ r.offset := by omega
            refine ⟨hle', hrec.2.1, ?_⟩
            have hdrop : (sAt.drop (relocWidth r0.kind)).drop (r.offset - (r0.offset + relocWidth r0.kind)) =
                s.drop (r.offset - pos) := by
              rw [hsAt, List.drop_drop, List.drop_drop]
              congr 1; omega
            rw [← hdrop]
            exact hrec.2.2
        · cases h
      · cases h
    · cases h

theorem codeAtomRealizesSlice_abs32_val {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hsimple : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hkind : r.kind = .abs32)
    (hdef : pl.isUndefWeakTarget r.target = false) (hadd : r.addend = 0) :
    ∃ b0 b1 b2 b3,
      (linkedBytes.drop r.offset).take 4 = [b0, b1, b2, b3] ∧
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64 = pl.targetBase r.target := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hsimple' : ∀ r' ∈ sortRelocsByOffset atom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
    fun r' hr' => hsimple r' ((ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs r').mp hr')
  have hr' : r ∈ sortRelocsByOffset atom.relocs :=
    (ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs r).mpr hr
  have hw : relocWidth r.kind = 4 := by rw [hkind]; rfl
  obtain ⟨_, hrange, htake⟩ := codeAtomRealizesBytes_direct4 h.2 hsimple' hr' hw
  have hcode : pl.codeTargetBase r.target = pl.targetBase r.target := by
    unfold LinkPlacement.codeTargetBase; simp [hdef]
  rw [hkind, hcode, hadd] at hrange htake
  simp only [Nat.sub_zero, patchCodeRelocBytes] at htake
  obtain ⟨b0, b1, b2, b3, hbytes, hw32⟩ := word32_take4_eq htake
  refine ⟨b0, b1, b2, b3, hbytes, ?_⟩
  rw [hw32]
  have hz := zeroExtend64_relocWord32_abs32 hrange
  simpa using hz

theorem codeAtomRealizesSlice_abs32s_val {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hsimple : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hkind : r.kind = .abs32s)
    (hdef : pl.isUndefWeakTarget r.target = false) (hadd : r.addend = 0) :
    ∃ b0 b1 b2 b3,
      (linkedBytes.drop r.offset).take 4 = [b0, b1, b2, b3] ∧
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.targetBase r.target := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hsimple' : ∀ r' ∈ sortRelocsByOffset atom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld :=
    fun r' hr' => hsimple r' ((ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs r').mp hr')
  have hr' : r ∈ sortRelocsByOffset atom.relocs :=
    (ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs r).mpr hr
  have hw : relocWidth r.kind = 4 := by rw [hkind]; rfl
  obtain ⟨_, hrange, htake⟩ := codeAtomRealizesBytes_direct4 h.2 hsimple' hr' hw
  have hcode : pl.codeTargetBase r.target = pl.targetBase r.target := by
    unfold LinkPlacement.codeTargetBase; simp [hdef]
  rw [hkind, hcode, hadd] at hrange htake
  simp only [Nat.sub_zero, patchCodeRelocBytes] at htake
  obtain ⟨b0, b1, b2, b3, hbytes, hw32⟩ := word32_take4_eq htake
  refine ⟨b0, b1, b2, b3, hbytes, ?_⟩
  rw [hw32]
  have hs := signExtend64_relocWord32_abs32s hrange
  simpa using hs

theorem list_take_split {α : Type _} (xs : List α) (off m n : Nat) :
    (xs.drop off).take (m + n) = (xs.drop off).take m ++ (xs.drop (off + m)).take n := by
  rw [List.take_add, List.drop_drop, Nat.add_comm]

theorem codeAt_atom_subslice {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hsub : off + len ≤ atom.bytes.length) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ((slice.drop off).take len) := by
  have hb := codeAtomRealizesSlice_bounds h
  have hlen : slice.length = atom.bytes.length := hb.1
  have h264 : slice.length ≤ 2 ^ 64 := by
    have : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 48 := hb.2.2
    omega
  exact ProofLib.X86.Lowering.codeAt_subslice (by omega) h264

/-! ## 2. Parametric Decode Lemmas for Relocated Instructions -/

theorem decode_callRel_5 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xE8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_jmpRel_5 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xE9#8, b0, b1, b2, b3] =
      some (.jmpRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_eax_imm32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xB8#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rax) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_ecx_imm32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xB9#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rcx) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_ebx_imm32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xBB#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rbx) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_edi_imm32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xBF#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rdi) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_mov_r8d_imm32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x41#8, 0xB8#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .r8) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_cmp_rcx_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x81#8, 0xF9#8, b0, b1, b2, b3] =
      some (.alu .cmp .Q64 (.reg .rcx) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_cmp_rbx_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x81#8, 0xFB#8, b0, b1, b2, b3] =
      some (.alu .cmp .Q64 (.reg .rbx) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

theorem decode_lea_rsi_rip (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8D#8, 0x35#8, b0, b1, b2, b3] =
      some (.lea .Q64 .rsi { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

/-! ## 3. Core Single-Step `X86.Reaches` Rules for Musl Instructions -/

private theorem le_pow64_of_le16 {n : Nat} (h : n ≤ 16) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (by decide)

private theorem read32_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have hlen : (AsmCore.leBytes32 v).length = 4 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  unfold AsmCore.Mem.read32
  rw [h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
              show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem read64_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · by_cases c3 : i < 32
        · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases c4 : i < 40
          · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
                  show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases c5 : i < 48
            · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                    show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                    show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                    show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c6 : i < 56
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem elim_agreeExcept_zero {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF⌝ ∗ regsOwn rbF) ∗ Q) ⊢
      (P ∗ regsOwn rb ∗ Q) :=
  sepConj_mono_right _ (sepConj_mono_left _ (sepExists_elim fun _ =>
    pure_sepConj_elim_left fun hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact Entails.rfl))

theorem step_mov_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 src))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg32_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).zeroExtend 64))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv32_truncate_zeroExtend]; rfl

theorem step_mov_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst ((imm.truncate 32).zeroExtend 64))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize, opSizeMask]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv64_and_mask32_truncate]; rfl

theorem step_mov_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm imm), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst imm)) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize, opSizeMask]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv64_and_mask64]; rfl

theorem step_movsxd_reg64_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 32).signExtend 64))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, CpuState.writeRegSize]
  have hcond : (OpSize.Q64 == OpSize.W16) = false := rfl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, sext64]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [bv32_truncate_zeroExtend]; rfl

theorem step_xor_reg32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .D32 0#64 rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r 0#64).setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hxor : ((s.readReg32 r).zeroExtend 64 ^^^ (s.readReg32 r).zeroExtend 64) &&& opSizeMask .D32 = 0#64 := by
    rw [BitVec.xor_self]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  rw [hxor]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_xor_reg64_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .Q64 (.reg r) (.reg r), bs.length)) :
    let rf := (computeLogicFlags .Q64 0#64 rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r 0#64).setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hxor : (s.readReg64 r ^^^ s.readReg64 r) &&& opSizeMask .Q64 = 0#64 := by
    rw [BitVec.xor_self]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  rw [hxor]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_and_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := rb.readReg64 r &&& imm
    let rf := (computeLogicFlags .Q64 res rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r res).setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro res rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64, bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_add_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := rb.readReg64 r + imm
    let rf := (computeAdd .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeAdd .Q64 (s.readReg64 r) imm false s.rflags.df).1 = res := by
    unfold computeAdd opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64]
    apply BitVec.eq_of_toNat_eq
    simp [res, BitVec.toNat_add]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 r (computeAdd .Q64 (s.readReg64 r) imm false s.rflags.df).1).setRFlags
    (computeAdd .Q64 (s.readReg64 r) imm false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres]; rfl

theorem step_sub_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg r) (.imm imm), bs.length)) :
    let res := rb.readReg64 r - imm
    let rf := (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).1 = res := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64, res]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [bv64_and_mask64]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 r (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).1).setRFlags
    (computeSub .Q64 (s.readReg64 r) imm false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres]; rfl

theorem step_cmp_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r) (.imm imm), bs.length)) :
    let rf := (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  rw [bv64_and_mask64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_neg_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .neg .D32 (.reg r), bs.length)) :
    let a := ((rb.readReg64 r).truncate 32).zeroExtend 64
    let res := (0#32 - (rb.readReg64 r).truncate 32).zeroExtend 64
    let rf := (computeSub .D32 0#64 a false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro a res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have haM : a &&& 0xffffffff#64 = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [bv64_and_mask32_getLsbD]
    change (decide (i < 32) && (BitVec.setWidth 64 ((X86Regs.ofState s).readReg64 r |>.truncate 32)).getLsbD i) =
      (BitVec.setWidth 64 ((X86Regs.ofState s).readReg64 r |>.truncate 32)).getLsbD i
    rw [BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32 <;> simp [h32, hi]
  have hres32 : ((computeSub .D32 0#64 a false s.rflags.df).1).truncate 32 =
      0#32 - ((X86Regs.ofState s).readReg64 r).truncate 32 := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, haM]
    have h0 : (0#64 &&& 0xffffffff#64 : BitVec 64) = 0#64 := rfl
    rw [h0, bv64_and_mask32_truncate]
    apply BitVec.eq_of_toNat_eq
    change ((0#64 - BitVec.setWidth 64 (((X86Regs.ofState s).readReg64 r).truncate 32)).toNat % 2 ^ 32) =
      (0#32 - ((X86Regs.ofState s).readReg64 r).truncate 32).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg32 r (((computeSub .D32 0#64 a false s.rflags.df).1).truncate 32)).setRFlags
    (computeSub .D32 0#64 a false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres32]; rfl

theorem step_lea_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst (baseDispAddr base disp), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 base + disp))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, baseDispAddr,
    CpuState.writeRegSize]
  simp only [BitVec.add_zero]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lea_sib8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.lea .Q64 dst { base := some base, index := some (idx, .s8), disp := disp }, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 base + (rb.readReg64 idx <<< 3) + disp))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, Scale.shift,
    CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lea_rip {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { ripRel := true, disp := disp }, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (pc + BitVec.ofNat 64 bs.length + disp))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jmp_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length + disp⌝ ∗ regsOwn rb) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jmp_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.reg r), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = rb.readReg64 r⌝ ∗ regsOwn rb) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_jcc_rel {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length)) :
    let nextPc :=
      if evalCond cc rb.rflags then pc + BitVec.ofNat 64 bs.length + disp
      else pc + BitVec.ofNat 64 bs.length
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb) := by
  intro nextPc
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_call_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.reg r), bs.length)) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let newRsp := rb.readReg64 .rsp - 8#64
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = rb.readReg64 r⌝ ∗
        regsOwn (rb.writeReg64 .rsp newRsp) ∗ ptsToU64 newRsp .full nextRip) := by
  intro nextRip newRsp
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := rb.readReg64 r)
      (addr := newRsp) (rb' := rb.writeReg64 .rsp newRsp) (bsNew := AsmCore.leBytes64 nextRip)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite newRsp 8 = true := hcw
  have hres : X86.execInstPure (.callInd (.reg r)) bs.length s =
      EvalResult.pure (((s.setMem (s.mem.writeBytes newRsp (AsmCore.leBytes64 nextRip))).writeReg64
        .rsp newRsp).setRip (s.readReg64 r)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, writeOpSize, OpSize.bytes]
    have hcw8' : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg64_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst v) ∗ ptsToU64 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr64 : s.mem.read64 addr = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead addr 8 = true := hcr
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    change (match (match (if !(s.mem.canRead addr 8) then none else some (s.mem.read64 addr)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    rw [hcr8, hr64]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg32_mem32 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ ptsToU32 addr q v) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst (v.zeroExtend 64)) (q := q)
      (memBs := AsmCore.leBytes32 v) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrb; subst hrip
  have hr32 : s.mem.read32 addr = v := read32_of_leBytes hbytes
  have hcr4 : s.mem.canRead addr 4 = true := hcr
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.writeReg32 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcr4' : s.mem.canRead (s.readReg64 base + disp) 4 = true := hcr4
    have hr32' : s.mem.read32 (s.readReg64 base + disp) = v := hr32
    rw [hcr4', hr32']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bv32_truncate_zeroExtend]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full imm) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, opSizeMask, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_and_mask64]
    have hcw8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem32_reg32_ptsTo {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs} {vOld : BitVec 32}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let vNew := (rb.readReg64 src).truncate 32
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToU32 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU32 addr .full vNew) := by
  intro addr vNew
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := AsmCore.leBytes32 vOld)
      (bsNew := AsmCore.leBytes32 vNew) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec (by simp [AtomSep.Pure.leBytes32_length])
      fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrb; subst hrip
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vNew))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcw4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hcw4
    rw [hcw4', bv32_truncate_zeroExtend, mem_write32_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vNew).length ≤ 2 ^ 64 :=
    le_pow64_of_le16 (by rw [AtomSep.Pure.leBytes32_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Single-step rule for `movq %fs:0x0, %rax` (`64 48 8b 04 25 00 00 00 00`). -/
theorem step_mov_rax_fs0 {cfg : RunCfg} {pc fsVal v : BitVec 64} {rb : X86Regs}
    {dqFs q : Dfrac} (hext : cfg.prog.externAt? pc = none) :
    let bs : List (BitVec 8) := [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ fsBaseOwnAt dqFs fsVal ∗ ptsToU64 fsVal q v)
      (fun pc' => ⌜pc' = pc + 9#64⌝ ∗
        regsOwn (rb.writeReg64 .rax v) ∗ fsBaseOwnAt dqFs fsVal ∗ ptsToU64 fsVal q v) := by
  intro bs
  have hdec : X86.decode bs = some (.mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 }), 9) := by
    decide
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (Reaches.step_fs_read (nextPc := pc + 9#64) (addr := fsVal) (fsVal := fsVal)
      (rb' := rb.writeReg64 .rax v) (dqFs := dqFs) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext (by decide) (by decide) hdec fun s hrun hrip hrb hfs hcr hbytes => ?_)
  subst hrb; subst hrip; subst hfs
  have hr64 : s.mem.read64 s.fsBase = v := read64_of_leBytes hbytes
  have hcr8 : s.mem.canRead s.fsBase 8 = true := hcr
  have hres : X86.execInstPure (.mov .Q64 (.reg .rax) (.mem { seg := .fs, disp := 0#64 })) bs.length s =
      EvalResult.pure ((s.writeReg64 .rax v).setRip (s.rip + 9#64)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    change (match (match (if !(s.mem.canRead s.fsBase 8) then none else some (s.mem.read64 s.fsBase)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 .rax v).setRip (s.rip + 9#64))) = _
    rw [hcr8, hr64]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Flag & `SysvPreserved` Algebraic Lemmas -/

theorem agreeExcept_af_df {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.rflags.df = rb.rflags.df := h.2.2.1.2.2.2.2.2.2.symm

theorem agreeExcept_af_regs {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') (r : Reg64) :
    rb'.readReg64 r = rb.readReg64 r :=
  (h.1 r (by cases r <;> decide)).symm

theorem agreeExcept_af_xmms {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.xmms = rb.xmms := h.2.1

theorem agreeExcept_af_mxcsr {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.mxcsr = rb.mxcsr := h.2.2.2.1

theorem evalCond_jb_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .b (computeSub .Q64 a b false df).2 = decide (a < b) := by
  unfold evalCond computeSub opSizeMask
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64, BitVec.lt_def]

theorem evalCond_jbe_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .be (computeSub .Q64 a b false df).2 = decide (a ≤ b) := by
  unfold evalCond computeSub opSizeMask
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.sub_zero, bv64_and_mask64,
    BitVec.le_def]
  by_cases hlt : a.toNat < b.toNat
  · have hle : a.toNat ≤ b.toNat := Nat.le_of_lt hlt
    simp [hlt, hle]
  · by_cases heq : a.toNat = b.toNat
    · have hsub : a - b = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp; omega
      simp [heq, hsub]
    · have hne : a - b ≠ 0#64 := by
        intro h0
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_sub] at this; simp at this; omega
      have hgt : ¬ a.toNat ≤ b.toNat := by omega
      simp [hlt, hgt, hne]

theorem evalCond_jae_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .ae (computeSub .Q64 a b false df).2 = decide (b ≤ a) := by
  unfold evalCond computeSub opSizeMask
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_mask64, BitVec.le_def]
  by_cases h : a.toNat < b.toNat
  · have hnot : ¬ b.toNat ≤ a.toNat := by omega
    simp [h, hnot]
  · have hle : b.toNat ≤ a.toNat := by omega
    simp [h, hle]

end VerifiedLibraries.MuslX86.Helpers

end
