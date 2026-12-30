/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.Spec
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Leaves
import VerifiedLibraries.MuslX86.Proofs.CrtInit
import ProofLib.X86.Sep.Tactics

/-!
# Verified Stock Musl x86-64 Memory Routines (`VerifiedLibraries.MuslX86.Proofs.MemOps`)

Proves canonical `ProofLib.X86.ABI.FnSpecAt` contracts for the zero-relocation Zig/compiler-rt
x86-64 memory atoms extracted in `MuslX86Atoms`:
1. `memset` (`memsetAtom`, `compiler_rt.fastMemset`, 355 B): scalar 1/2/4/8-byte overlapping
   stores (`0..16`), SSE2 16-byte overlapping stores (`17..32`), and SSE2 16-byte-aligned
   128-byte (8× unrolled) + 16-byte tail `movdqa` loops (`n > 32`);
2. `memcpy` (`memcpyAtom`, `compiler_rt.memcpy.memcpyFast`, 351 B): overlapping 1/4/16-byte
   small-size paths (`0..3`, `4..15`, `16..63`) and SSE2 16-byte-aligned 64-byte (4× unrolled)
   + 16-byte tail `movaps`/`movups` loops (`n ≥ 64`);
3. Uninitialized-destination variants (`memset_uninit_fnSpecAt`, `memcpy_uninit_fnSpecAt`) and
   disjoint `memmove` transport (`memmove_of_memcpy_fnSpecAt`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Pure Byte-List Overwrite, Alignment, & BitVec Helpers -/

private abbrev listOverwrite (bs : List (BitVec 8)) (off : Nat) (rep : List (BitVec 8)) :
    List (BitVec 8) :=
  bs.take off ++ rep ++ bs.drop (off + rep.length)

private theorem listOverwrite_length {bs rep : List (BitVec 8)} {off : Nat}
    (h : off + rep.length ≤ bs.length) :
    (listOverwrite bs off rep).length = bs.length := by
  simp only [listOverwrite, List.length_append, List.length_take, List.length_drop]; omega

private theorem listOverwrite_getElem {bs rep : List (BitVec 8)} {off i : Nat}
    (h : off + rep.length ≤ bs.length) (hi : i < (listOverwrite bs off rep).length) :
    (listOverwrite bs off rep)[i]'hi =
      if h1 : i < off then bs[i]'(by rw [listOverwrite_length h] at hi; omega)
      else if h2 : i < off + rep.length then rep[i - off]'(by omega)
      else bs[i]'(by rw [listOverwrite_length h] at hi; omega) := by
  have hiB : i < bs.length := by rw [listOverwrite_length h] at hi; exact hi
  have h1len : (bs.take off).length = off := by simp [Nat.min_eq_left (by omega : off ≤ bs.length)]
  have h2len : (bs.take off ++ rep).length = off + rep.length := by rw [List.length_append, h1len]
  by_cases h1 : i < off
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [h2len]; omega), List.getElem_append_left (by rw [h1len]; omega),
      List.getElem_take]
  · by_cases h2 : i < off + rep.length
    · simp only [h1, h2, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [h2len]; omega), List.getElem_append_right (by rw [h1len]; omega)]
      simp [h1len]
    · simp only [h1, h2, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [h2len]; omega), List.getElem_drop]
      congr 1; omega

/-- Overwriting `[off, off + k)` with `replicate k c` when `off ≤ p` extends the `c`-prefix to `max p (off + k)`. -/
private theorem overwrite_replicate_prefix {bs : List (BitVec 8)} {c : BitVec 8} {p off k : Nat}
    (hp : bs.take p = List.replicate p c) (hoff : off ≤ p) (hbnd : off + k ≤ bs.length) :
    (listOverwrite bs off (List.replicate k c)).take (Nat.max p (off + k)) =
      List.replicate (Nat.max p (off + k)) c := by
  have hlen : (listOverwrite bs off (List.replicate k c)).length = bs.length :=
    listOverwrite_length (by simp [hbnd])
  have hpLe : p ≤ bs.length := by
    have := congrArg List.length hp; simp only [List.length_take, List.length_replicate] at this; omega
  have hmaxLe : Nat.max p (off + k) ≤ bs.length := Nat.max_le.mpr ⟨hpLe, hbnd⟩
  apply List.ext_getElem
  · simp only [List.length_take, List.length_replicate, hlen, Nat.min_eq_left hmaxLe]
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_replicate]
    rw [listOverwrite_getElem (by simp [hbnd])]
    have hiMax : i < Nat.max p (off + k) := by simpa using hi2
    split
    · next h1 =>
      have hip : i < (bs.take p).length := by simp [Nat.min_eq_left hpLe]; omega
      have hget := congrArg (fun l => l[i]?) hp
      simp only [List.getElem?_eq_getElem hip, List.getElem_take, List.getElem?_replicate,
        show i < p by omega, ↓reduceIte, Option.some.injEq] at hget
      exact hget
    · split
      · simp
      · next h1 h2 =>
        simp only [List.length_replicate] at h2
        have hip : i < p := by simp only [Nat.max_def] at hiMax; split at hiMax <;> omega
        have hip' : i < (bs.take p).length := by simp [Nat.min_eq_left hpLe]; omega
        have hget := congrArg (fun l => l[i]?) hp
        simp only [List.getElem?_eq_getElem hip', List.getElem_take, List.getElem?_replicate,
          hip, ↓reduceIte, Option.some.injEq] at hget
        exact hget

/-- Copying `[off, off + k)` from `src` into `dst` when `off ≤ p` extends `dst.take p = src.take p` to `max p (off + k)`. -/
private theorem overwrite_copy_prefix {dst src : List (BitVec 8)} {p off k : Nat}
    (hlenEq : dst.length = src.length) (hp : dst.take p = src.take p)
    (hoff : off ≤ p) (hbnd : off + k ≤ src.length) :
    (listOverwrite dst off ((src.drop off).take k)).take (Nat.max p (off + k)) =
      src.take (Nat.max p (off + k)) := by
  have hrepLen : ((src.drop off).take k).length = k := by simp; omega
  have hlen : (listOverwrite dst off ((src.drop off).take k)).length = src.length := by
    rw [listOverwrite_length (by omega), hlenEq]
  apply List.ext_getElem
  · simp only [List.length_take, hlen]
  · intro i hi1 hi2
    simp only [List.getElem_take]
    rw [listOverwrite_getElem (by omega)]
    have hiMax : i < Nat.max p (off + k) := by
      simp only [List.length_take] at hi2; exact Nat.lt_of_lt_of_le hi2 (Nat.min_le_left _ _)
    have hiSrc : i < src.length := by
      simp only [List.length_take] at hi2; exact Nat.lt_of_lt_of_le hi2 (Nat.min_le_right _ _)
    split
    · next h1 =>
      have hip : i < (dst.take p).length := by simp [hlenEq]; omega
      have hipS : i < (src.take p).length := by simp; omega
      have hget := congrArg (fun l => l[i]?) hp
      simp only [List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hipS,
        List.getElem_take, Option.some.injEq] at hget
      exact hget
    · split
      · simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
      · next h1 h2 =>
        have hip : i < p := by simp only [Nat.max_def] at hiMax; split at hiMax <;> omega
        have hipD : i < (dst.take p).length := by simp [hlenEq]; omega
        have hipS : i < (src.take p).length := by simp; omega
        have hget := congrArg (fun l => l[i]?) hp
        simp only [List.getElem?_eq_getElem hipD, List.getElem?_eq_getElem hipS,
          List.getElem_take, Option.some.injEq] at hget
        exact hget

private theorem ptsTo_window_split {base : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)}
    {off k : Nat} (hbnd : off + k ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo base q bs =
      (X86.ptsTo base q (bs.take off) ∗
       X86.ptsTo (base + BitVec.ofNat 64 off) q ((bs.drop off).take k) ∗
       X86.ptsTo (base + BitVec.ofNat 64 (off + k)) q (bs.drop (off + k))) := by
  rw [X86.ptsTo_split (k := off) (by omega) h264]
  have hdropLen : (bs.drop off).length ≤ 2 ^ 64 := by simp; omega
  rw [X86.ptsTo_split (k := k) (by simp; omega) hdropLen, List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_window_join {base : BitVec 64} {bs rep : List (BitVec 8)}
    {off k : Nat} (hbnd : off + k ≤ bs.length) (hrep : rep.length = k) (h264 : bs.length ≤ 2 ^ 64) :
    (X86.ptsTo base .full (bs.take off) ∗
     X86.ptsTo (base + BitVec.ofNat 64 off) .full rep ∗
     X86.ptsTo (base + BitVec.ofNat 64 (off + k)) .full (bs.drop (off + k))) =
    X86.ptsTo base .full (listOverwrite bs off rep) := by
  have hlen : (listOverwrite bs off rep).length = bs.length := listOverwrite_length (by omega)
  have h1 : (listOverwrite bs off rep).take off = bs.take off := by
    rw [listOverwrite, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
  have h2 : ((listOverwrite bs off rep).drop off).take k = rep := by
    rw [listOverwrite, List.append_assoc, List.drop_append_of_le_length (by simp; omega),
      List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
      List.take_append_of_le_length (by omega), ← hrep, List.take_length]
  have h3 : (listOverwrite bs off rep).drop (off + k) = bs.drop (off + k) := by
    have hpreLen : (bs.take off ++ rep).length = off + k := by
      simp [Nat.min_eq_left (by omega : off ≤ bs.length), hrep]
    rw [listOverwrite, List.drop_append, hpreLen, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append, hrep]
  symm
  rw [ptsTo_window_split (off := off) (k := k) (by omega) (by omega), h1, h2, h3]

private def bcast4 (c : BitVec 8) : BitVec 32 := c ++ c ++ c ++ c
private def bcast8 (c : BitVec 8) : BitVec 64 := bcast4 c ++ bcast4 c
private def bcast16 (c : BitVec 8) : BitVec 128 := bcast8 c ++ bcast8 c

private theorem bv_append_toNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem bcast4_eq_mul (c : BitVec 8) :
    c.zeroExtend 32 * 0x01010101#32 = bcast4 c := by
  apply BitVec.eq_of_toNat_eq; have hc := c.isLt
  unfold bcast4
  rw [BitVec.toNat_mul, bv_append_toNat, bv_append_toNat, bv_append_toNat]
  have h1 : (c.zeroExtend 32).toNat = c.toNat := by
    change (BitVec.setWidth 32 c).toNat = c.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h2 : (0x01010101#32).toNat = 0x01010101 := rfl
  rw [h1, h2]; omega

private theorem bcast8_eq_mul (c : BitVec 8) :
    0x0101010101010101#64 * c.zeroExtend 64 = bcast8 c := by
  apply BitVec.eq_of_toNat_eq; have hc := c.isLt
  unfold bcast8 bcast4
  rw [BitVec.toNat_mul, bv_append_toNat, bv_append_toNat, bv_append_toNat, bv_append_toNat]
  have h1 : (c.zeroExtend 64).toNat = c.toNat := by
    change (BitVec.setWidth 64 c).toNat = c.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h2 : (0x0101010101010101#64).toNat = 0x0101010101010101 := rfl
  rw [h1, h2]; omega

private theorem bcast4_getLsbD (c : BitVec 8) {i : Nat} (hi : i < 32) :
    (bcast4 c).getLsbD i = c.getLsbD (i % 8) := by
  unfold bcast4; simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8, Nat.mod_eq_of_lt h8]
  · by_cases h16 : i - 8 < 8
    · simp [h8, h16, show i % 8 = i - 8 by omega]
    · by_cases h24 : i - 8 - 8 < 8
      · simp [h8, h16, h24, show i % 8 = i - 8 - 8 by omega]
      · simp [h8, h16, h24, show i % 8 = i - 8 - 8 - 8 by omega]

private theorem bcast8_getLsbD (c : BitVec 8) {i : Nat} (hi : i < 64) :
    (bcast8 c).getLsbD i = c.getLsbD (i % 8) := by
  unfold bcast8; rw [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [h32, ↓reduceIte]; exact bcast4_getLsbD c h32
  · simp only [h32, ↓reduceIte]
    rw [bcast4_getLsbD c (show i - 32 < 32 by omega), show (i - 32) % 8 = i % 8 by omega]

private theorem bcast16_getLsbD (c : BitVec 8) {i : Nat} (hi : i < 128) :
    (bcast16 c).getLsbD i = c.getLsbD (i % 8) := by
  unfold bcast16; rw [BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte]; exact bcast8_getLsbD c h64
  · simp only [h64, ↓reduceIte]
    rw [bcast8_getLsbD c (show i - 64 < 64 by omega), show (i - 64) % 8 = i % 8 by omega]

private theorem leBytes32_bcast4 (c : BitVec 8) :
    AsmCore.leBytes32 (bcast4 c) = List.replicate 4 c := by
  have hext : ∀ k < 4, BitVec.extractLsb' (8 * k) 8 (bcast4 c) = c := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    rw [bcast4_getLsbD c (by omega), show (8 * k + i) % 8 = i by omega]
  unfold AsmCore.leBytes32
  simp only [List.replicate_succ, List.replicate_zero, List.cons.injEq, and_true]
  exact ⟨hext 0 (by omega), hext 1 (by omega), hext 2 (by omega), hext 3 (by omega)⟩

private theorem leBytes64_bcast8 (c : BitVec 8) :
    AsmCore.leBytes64 (bcast8 c) = List.replicate 8 c := by
  have hext : ∀ k < 8, BitVec.extractLsb' (8 * k) 8 (bcast8 c) = c := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    rw [bcast8_getLsbD c (by omega), show (8 * k + i) % 8 = i by omega]
  unfold AsmCore.leBytes64
  simp only [List.replicate_succ, List.replicate_zero, List.cons.injEq, and_true]
  exact ⟨hext 0 (by omega), hext 1 (by omega), hext 2 (by omega), hext 3 (by omega),
    hext 4 (by omega), hext 5 (by omega), hext 6 (by omega), hext 7 (by omega)⟩

private theorem leBytes128_bcast16 (c : BitVec 8) :
    AsmCore.leBytes128 (bcast16 c) = List.replicate 16 c := by
  unfold AsmCore.leBytes128
  have hlo : (bcast16 c).extractLsb' 0 64 = bcast8 c := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [bcast16_getLsbD c (by omega), bcast8_getLsbD c hi]
  have hhi : (bcast16 c).extractLsb' 64 64 = bcast8 c := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    rw [bcast16_getLsbD c (by omega), bcast8_getLsbD c hi, show (64 + i) % 8 = i % 8 by omega]
  rw [hlo, hhi, leBytes64_bcast8 c]
  rfl

private theorem packLanes_getLsbD {w : Nat} (hw : 0 < w) (f : Nat → BitVec w) :
    ∀ (n : Nat) (acc : BitVec 128) (i : Nat), i < 128 →
      (X86.packLanes w f n acc).getLsbD i =
        (acc.getLsbD i || (decide (i / w < n) && (f (i / w)).getLsbD (i % w)))
  | 0, acc, i, _ => by simp [X86.packLanes]
  | n + 1, acc, i, hi => by
    rw [X86.packLanes, packLanes_getLsbD hw f n _ i hi, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp only [hi, decide_true, Bool.true_and]
    have hbit : ((!decide (i < n * w)) && ((f n).zeroExtend 128).getLsbD (i - n * w)) =
        (decide (i / w = n) && (f n).getLsbD (i % w)) := by
      change ((!decide (i < n * w)) && (BitVec.setWidth 128 (f n)).getLsbD (i - n * w)) = _
      rw [BitVec.getLsbD_setWidth]
      by_cases h1 : i < n * w
      · have hne : i / w ≠ n := by
          intro hq; have := Nat.div_add_mod i w; rw [hq, Nat.mul_comm] at this; omega
        simp [h1, hne]
      · by_cases h2 : i - n * w < w
        · have hq : i / w = n := by
            have hle : n ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (Nat.le_of_not_lt h1)
            have hlt : i / w < n + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
            omega
          have hr : i % w = i - n * w := by have := Nat.div_add_mod i w; rw [hq, Nat.mul_comm] at this; omega
          simp [h1, hq, hr, show i - n * w < 128 by omega]
        · have hne : i / w ≠ n := by
            intro hq; have := Nat.div_add_mod i w; have hm := Nat.mod_lt i hw
            rw [hq, Nat.mul_comm] at this; omega
          have hf : (f n).getLsbD (i - n * w) = false := BitVec.getLsbD_of_ge (f n) (i - n * w) (by omega)
          simp [h1, hne, hf]
    rw [hbit]
    by_cases hlt : i / w < n
    · have hne : i / w ≠ n := by omega
      simp [hlt, hne, show i / w < n + 1 by omega]
    · by_cases heq : i / w = n
      · simp [heq]
      · simp [hlt, heq, show ¬ (i / w < n + 1) by omega]

private theorem bcast16_eq_sse_chain (c : BitVec 8) :
    let v0 : BitVec 128 := (c.zeroExtend 64).zeroExtend 128
    let v1 := X86.computePackedInt (.punpckl .b8) v0 v0
    let v2 := X86.computeSseShuffle .pshuflw v1 0#8
    X86.computeSseShuffle .pshufd v2 0x44#8 = bcast16 c := by
  intro v0 v1 v2
  have hv0 : ∀ i < 128, v0.getLsbD i = (decide (i < 8) && c.getLsbD i) := by
    intro i hi
    change (BitVec.setWidth 128 (BitVec.setWidth 64 c)).getLsbD i = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · simp [h8, show i < 64 by omega, hi]
    · have hf : c.getLsbD i = false := BitVec.getLsbD_of_ge c i (by omega)
      simp [h8, hf]
  have hv1 : ∀ i < 128, v1.getLsbD i = (decide (i < 16) && c.getLsbD (i % 8)) := by
    intro i hi
    dsimp only [v1, X86.computePackedInt, X86.SseElemSize.bits, X86.SseElemSize.lanes]
    rw [packLanes_getLsbD (by decide) _ 16 0#128 i hi]
    simp only [BitVec.getLsbD_zero, Bool.false_or, show i / 8 < 16 by omega, decide_true, Bool.true_and]
    have hlane : ∀ k, (X86.xmmLane v0 8 k).getLsbD (i % 8) = (decide (k = 0) && c.getLsbD (i % 8)) := by
      intro k
      have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
      simp only [X86.xmmLane, BitVec.getLsbD_extractLsb', hm, decide_true, Bool.true_and]
      by_cases hk : k = 0
      · subst hk; rw [Nat.zero_mul, Nat.zero_add, hv0 (i % 8) (by omega)]; simp [hm]
      · by_cases hlt : k * 8 + i % 8 < 128
        · rw [hv0 _ hlt]; simp [hk, show ¬ (k * 8 + i % 8 < 8) by omega]
        · have hf : v0.getLsbD (k * 8 + i % 8) = false := BitVec.getLsbD_of_ge v0 _ (by omega)
          simp [hk, hf]
    split <;> (rw [hlane]; by_cases h16 : i < 16 <;> simp [h16, show i / 8 / 2 = 0 ↔ i < 16 by omega])
  have hv2 : ∀ i < 128, v2.getLsbD i = (decide (i < 64) && c.getLsbD (i % 8)) := by
    intro i hi
    dsimp only [v2, X86.computeSseShuffle]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
      packLanes_getLsbD (by decide) _ 4 0#128 i hi]
    simp only [BitVec.getLsbD_zero, Bool.false_or]
    have hmask : (0xffffffffffffffff#128).getLsbD i = decide (i < 64) := by
      have heq : (0xffffffffffffffff#128 : BitVec 128) = BitVec.setWidth 128 (BitVec.allOnes 64) := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi]
    rw [hmask]
    by_cases h64 : i < 64
    · have h0 : (((0#8 : BitVec 8) >>> (2 * (i / 16))) &&& 3#8).toNat = 0 := by
        simp [BitVec.zero_ushiftRight]
      have hm16 : i % 16 < 16 := Nat.mod_lt i (by decide)
      simp only [h64, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true,
        show i / 16 < 4 by omega, Bool.true_and, h0, X86.xmmLane, BitVec.getLsbD_extractLsb',
        hm16, Nat.zero_mul, Nat.zero_add]
      rw [hv1 (i % 16) (by omega)]
      simp [hm16, show (i % 16) % 8 = i % 8 by omega]
    · simp only [h64, decide_false, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false]
      rw [hv1 i hi]; simp [show ¬ (i < 16) by omega]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bcast16_getLsbD c hi]
  dsimp only [X86.computeSseShuffle]
  rw [packLanes_getLsbD (by decide) _ 4 0#128 i hi]
  simp only [BitVec.getLsbD_zero, Bool.false_or, show i / 32 < 4 by omega, decide_true, Bool.true_and,
    X86.xmmLane, BitVec.getLsbD_extractLsb', show i % 32 < 32 by omega]
  have hsel : (((0x44#8 : BitVec 8) >>> (2 * (i / 32))) &&& 3#8).toNat < 2 := by
    have hq : i / 32 = 0 ∨ i / 32 = 1 ∨ i / 32 = 2 ∨ i / 32 = 3 := by omega
    rcases hq with h | h | h | h <;> rw [h] <;> decide
  rw [hv2 _ (by omega)]
  have h1 : (((0x44#8 : BitVec 8) >>> (2 * (i / 32))) &&& 3#8).toNat * 32 + i % 32 < 64 := by omega
  have h2 : ((((0x44#8 : BitVec 8) >>> (2 * (i / 32))) &&& 3#8).toNat * 32 + i % 32) % 8 = i % 8 := by omega
  simp only [h1, h2, decide_true, Bool.true_and]

private theorem leBytes16_bcast2 (c : BitVec 8) :
    AsmCore.leBytes16 (c ++ c) = [c, c] := by
  unfold AsmCore.leBytes16; simp only [List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi, show ¬ (8 + i < 8) by omega]

private theorem bv_and_pow2_sub_one {w : Nat} (x : BitVec w) {k : Nat} (hk : k ≤ w) :
    (x &&& BitVec.ofNat w (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have h : x &&& BitVec.ofNat w (2 ^ k - 1) = BitVec.ofNat w (x.toNat % 2 ^ k) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    have hpow : 2 ^ k - 1 < 2 ^ w := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) (by decide))
      (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.testBit_mod_two_pow]
    have hmask : (2 ^ k - 1).testBit i = decide (i < k) := by
      simp [Nat.testBit_two_pow_sub_one]
    rw [hmask, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
      Bool.and_comm (x.toNat.testBit i), Bool.and_assoc]
  rw [h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
    (Nat.pow_le_pow_right (by decide) hk))

private theorem bv64_and_neg_pow2 (x : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k)).toNat = x.toNat - x.toNat % 2 ^ k := by
  have h : x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k) = BitVec.ofNat 64 (x.toNat - x.toNat % 2 ^ k) := by
    have hcompl : BitVec.ofNat 64 (2 ^ 64 - 2 ^ k) = ~~~ (BitVec.ofNat 64 (2 ^ k - 1)) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
      have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
      simp [BitVec.toNat_not, Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 2 ^ 64 - 2 ^ k < 2 ^ 64 by omega)]
      omega
    rw [hcompl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    have hdiv : x.toNat - x.toNat % 2 ^ k = (x.toNat / 2 ^ k) * 2 ^ k := by
      have := Nat.div_add_mod x.toNat (2 ^ k)
      rw [Nat.mul_comm] at this; omega
    rw [hdiv]
    by_cases hik : i < k
    · simp only [hi, decide_true, hik, Bool.not_true, Bool.and_false, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hev : 2 ∣ 2 ^ (k - i) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k - i by omega)
        rw [hm, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 2 _
      obtain ⟨q, hq⟩ := hev
      have hmod0 : ((x.toNat / 2 ^ k) * 2 ^ k) / 2 ^ i % 2 = 0 := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (x.toNat / (2 ^ i * 2 ^ (k - i))) (2 ^ i), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos i), hq, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
        exact Nat.mul_mod_right 2 _
      rw [hmod0]; rfl
    · simp only [hi, decide_true, hik, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, Nat.mul_comm (x.toNat / 2 ^ k) (2 ^ k), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k),
        ← Nat.div_div_eq_div_mul]; simp
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_align16_iff (x : BitVec 64) : (x &&& 0xf#64) = 0#64 ↔ x.toNat % 16 = 0 := by
  have h := bv_and_pow2_sub_one x (k := 4) (by decide)
  constructor
  · intro heq; rw [heq] at h; exact h.symm
  · intro hmod; apply BitVec.eq_of_toNat_eq; exact h.trans hmod

private theorem bv64_toNat_shr (x : BitVec 64) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## 2. Compact Instruction-Stepping & Memory-Window Combinators -/

private theorem state_readReg64_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb)
    (r : Reg64) : s.readReg64 r = rb.readReg64 r := by
  change (X86Regs.ofState s).regs.get r = rb.regs.get r; rw [hrb]

private theorem state_readXmm_eq {s : X86.State} {rb : X86Regs} (hrb : X86Regs.ofState s = rb)
    (r : XmmReg) : s.readXmm r = rb.readXmm r := by
  change (X86Regs.ofState s).xmms.get r = rb.xmms.get r; rw [hrb]

private theorem agreeExcept_regs {rb rb' : X86Regs} {uf : RFlagsMask}
    (hag : X86Regs.agreeExcept 0#16 uf rb rb') (r : Reg64) :
    rb'.readReg64 r = rb.readReg64 r := (hag.1 r (by simp [BitVec.getLsbD_zero])).symm

private theorem agreeExcept_xmms {rb rb' : X86Regs} {uf : RFlagsMask}
    (hag : X86Regs.agreeExcept 0#16 uf rb rb') (x : XmmReg) :
    rb'.readXmm x = rb.readXmm x := by
  simpa [X86Regs.readXmm] using congrArg (fun f => f.get x) hag.2.1

private theorem agreeExcept_df {rb rb' : X86Regs} {uf : RFlagsMask}
    (hag : X86Regs.agreeExcept 0#16 uf rb rb') :
    rb'.rflags.df = rb.rflags.df := hag.2.2.1.2.2.2.2.2.2.symm

private theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (computeAdd sz a b cin df).2.df = df := rfl

private theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (computeSub sz a b bin df).2.df = df := rfl

private theorem computeLogicFlags_df (sz : OpSize) (res : BitVec 64) (df : Bool) :
    (computeLogicFlags sz res df).1.df = df := rfl

private theorem setRFlags_rflags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem writeReg64_rflags (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := by cases r <;> rfl

private theorem readXmm_setRFlags (rb : X86Regs) (rf : RFlags) (x : XmmReg) :
    (rb.setRFlags rf).readXmm x = rb.readXmm x := rfl

private theorem readXmm_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) (x : XmmReg) :
    (rb.writeReg64 r v).readXmm x = rb.readXmm x := by cases r <;> rfl

private theorem readXmm_writeXmm_self (rb : X86Regs) (x : XmmReg) (v : BitVec 128) :
    (rb.writeXmm x v).readXmm x = v := by cases x <;> rfl

private theorem writeXmm_rflags (rb : X86Regs) (x : XmmReg) (v : BitVec 128) :
    (rb.writeXmm x v).rflags = rb.rflags := by cases x <;> rfl

private theorem codeAt_noReloc_sub {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)}
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt base atom.bytes ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact ProofLib.X86.Lowering.codeAt_subslice hoff h264

private theorem step_det {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {nextPc : BitVec 64} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (inst, sub.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = base + BitVec.ofNat 64 off → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst sub.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hk : X86.Reaches cfg nextPc (X86.codeAt base atom.bytes ∗ X86.regsOwn rb' ∗ F) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  X86.Reaches.step_pure_det_in_ctx (hext _) (codeAt_noReloc_sub hoff h264 hsub) hpos hle15 hdec heval hk hdet hnoHi32

private theorem step_uf {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {uf : RFlagsMask} {nextPc : BitVec 64} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (inst, sub.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = base + BitVec.ofNat 64 off → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst sub.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = uf)
    (hk : ∀ rbF : X86Regs, X86Regs.agreeExcept 0#16 uf rb' rbF →
      X86.Reaches cfg nextPc (X86.codeAt base atom.bytes ∗ X86.regsOwn rbF ∗ F) post)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  X86.Reaches.step_pure_in_ctx (hext _) (codeAt_noReloc_sub hoff h264 hsub) hpos hle15 hdec heval hk hdet hnoHi32

private theorem step_nop_atom {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {rb : X86Regs} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.nop, sub.length))
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_det hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
    dsimp only [X86.execInstPure, X86.execInstWithSvc, EvalResult.pure]
    rw [hrip, bv64_add_ofNat]; exact ⟨hrun, rfl, hrb, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk

private theorem step_lea_any {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {dst : Reg64} {addr : MemAddr} {val : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.lea .Q64 dst addr, sub.length))
    (hval : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalEffectiveOffset s addr sub.length = val)
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeReg64 dst val) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_det hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
    have hv := hval s hrb
    dsimp only [X86.execInstPure, X86.execInstWithSvc, EvalResult.pure, X86.CpuState.writeRegSize]
    rw [hv, hrip, bv64_add_ofNat]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hrb]; rfl) hk

private theorem step_movzx_r32_r8 {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {dst : Reg64} {src : Reg8} {v : BitVec 8}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.movzx .D32 .B8 dst (.reg8 src), sub.length))
    (hv : rb.readReg8 src = v)
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeReg64 dst (v.zeroExtend 64)) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_det hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
    have hs : s.readReg8 src = v := (show s.readReg8 src = rb.readReg8 src by rw [← hrb]; rfl).trans hv
    dsimp only [X86.execInstPure, X86.execInstWithSvc, EvalResult.pure, X86.readRmOperand,
      X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.opSizeMask]
    rw [hs, hrip, bv64_add_ofNat]
    have htr : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 v))).getLsbD i =
        (BitVec.setWidth 64 v).getLsbD i
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      by_cases h8 : i < 8
      · simp [h8, show i < 32 by omega, hi]
      · have hf : v.getLsbD i = false := BitVec.getLsbD_of_ge v i (by omega)
        simp [hf]
    rw [htr]; refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hrb]; rfl) hk

private theorem step_memset_bcast16 {cfg : RunCfg} {base : BitVec 64}
    {off : Nat} {rb : X86Regs} {c : BitVec 8} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + 22 ≤ memsetAtom.bytes.length)
    (h0 : (memsetAtom.bytes.drop off).take 4 = [0x40#8, 0x0f#8, 0xb6#8, 0xce#8])
    (h1 : (memsetAtom.bytes.drop (off + 4)).take 4 = [0x66#8, 0x0f#8, 0x6e#8, 0xc1#8])
    (h2 : (memsetAtom.bytes.drop (off + 8)).take 4 = [0x66#8, 0x0f#8, 0x60#8, 0xc0#8])
    (h3 : (memsetAtom.bytes.drop (off + 12)).take 5 = [0xf2#8, 0x0f#8, 0x70#8, 0xc0#8, 0x00#8])
    (h4 : (memsetAtom.bytes.drop (off + 17)).take 5 = [0x66#8, 0x0f#8, 0x70#8, 0xc0#8, 0x44#8])
    (hc : (rb.readReg64 .rsi).truncate 8 = c)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + 22))
      (X86.codeAt base memsetAtom.bytes ∗
       X86.regsOwn ((rb.writeReg64 .rcx (c.zeroExtend 64)).writeXmm .xmm0 (bcast16 c)) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ F) post := by
  refine step_movzx_r32_r8 (dst := .rcx) (src := .sil) hext (by omega) h264 h0 (by decide) (by decide) (by decide) hc ?_
  let rb1 := rb.writeReg64 .rcx (c.zeroExtend 64)
  let v0 : BitVec 128 := (c.zeroExtend 64).zeroExtend 128
  let rb2 := rb1.writeXmm .xmm0 v0
  refine step_det (inst := .movdToXmm .xmm0 (.reg .rcx)) (rb' := rb2) hext (off := off + 4) (len := 4)
    (by omega) h264 h1 (by decide) (by decide) (by decide) (fun s hrun hrip hrb => by
      have hrcx : s.readRegSize .D32 .rcx = c.zeroExtend 64 := by
        have h' : s.regs.get .rcx = c.zeroExtend 64 := (state_readReg64_eq hrb .rcx).trans rfl
        dsimp only [X86.CpuState.readRegSize, X86.CpuState.readReg32]; rw [h']
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 c))).getLsbD i =
          (BitVec.setWidth 64 c).getLsbD i
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
        by_cases h8 : i < 8
        · simp [h8, show i < 32 by omega, hi]
        · have hf : c.getLsbD i = false := BitVec.getLsbD_of_ge c i (by omega)
          simp [hf]
      dsimp only [X86.execInstPure, X86.execInstWithSvc, EvalResult.pure, X86.readRmOperand]
      rw [hrcx, hrip, bv64_add_ofNat]; refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only [rb2, rb1, v0]; rw [← hrb]; rfl) ?_
  let v1 := X86.computePackedInt (.punpckl .b8) v0 v0
  let rb3 := rb2.writeXmm .xmm0 v1
  refine step_det (inst := .ssePackedInt (.punpckl .b8) .xmm0 (.xmm .xmm0)) (rb' := rb3) hext (off := off + 8) (len := 4)
    (by omega) h264 h2 (by decide) (by decide) (by decide) (fun s hrun hrip hrb => by
      have hx : s.readXmm .xmm0 = v0 := (state_readXmm_eq hrb .xmm0).trans rfl
      dsimp only [X86.execInstPure, X86.execInstWithSvc, X86.evalSsePackedInt, X86.readXmmRm128, EvalResult.pure]
      rw [hx, hrip, bv64_add_ofNat]; refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only [rb3, v1]; rw [← hrb]; rfl) ?_
  let v2 := X86.computeSseShuffle .pshuflw v1 0#8
  let rb4 := rb3.writeXmm .xmm0 v2
  refine step_det (inst := .sseShuffle .pshuflw .xmm0 (.xmm .xmm0) 0#8) (rb' := rb4) hext (off := off + 12) (len := 5)
    (by omega) h264 h3 (by decide) (by decide) (by decide) (fun s hrun hrip hrb => by
      have hx : s.readXmm .xmm0 = v1 := (state_readXmm_eq hrb .xmm0).trans rfl
      dsimp only [X86.execInstPure, X86.execInstWithSvc, X86.readXmmRm128, EvalResult.pure]
      rw [hx, hrip, bv64_add_ofNat]; refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only [rb4, v2]; rw [← hrb]; rfl) ?_
  refine step_det (inst := .sseShuffle .pshufd .xmm0 (.xmm .xmm0) 0x44#8) (rb' := rb1.writeXmm .xmm0 (bcast16 c))
    (nextPc := base + BitVec.ofNat 64 (off + 22))
    hext (off := off + 17) (len := 5) (by omega) h264 h4 (by decide) (by decide) (by decide) (fun s hrun hrip hrb => by
      have hx : s.readXmm .xmm0 = v2 := (state_readXmm_eq hrb .xmm0).trans rfl
      dsimp only [X86.execInstPure, X86.execInstWithSvc, X86.readXmmRm128, EvalResult.pure]
      rw [hx, hrip, bv64_add_ofNat, bcast16_eq_sse_chain c]
      have hpc : base + BitVec.ofNat 64 (off + 17 + [0x66#8, 0x0f#8, 0x70#8, 0xc0#8, 0x44#8].length) =
          base + BitVec.ofNat 64 (off + 22) := by simp only [List.length_cons, List.length_nil, Nat.add_assoc]
      refine ⟨hrun, hpc, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hrbEq : X86Regs.ofState ((s.writeXmm .xmm0 (bcast16 c)).setRip
          (base + BitVec.ofNat 64 (off + 17 + [0x66#8, 0x0f#8, 0x70#8, 0xc0#8, 0x44#8].length))) =
          rb4.writeXmm .xmm0 (bcast16 c) := by rw [← hrb]; rfl
      rw [hrbEq]; rfl) hk

private theorem mem_write8_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (b : BitVec 8) :
    m.write8 addr b = m.writeBytes addr [b] := by
  simp [AsmCore.Mem.writeBytes]

private theorem mem_write16_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (v : BitVec 16) :
    m.write16 addr v = m.writeBytes addr (AsmCore.leBytes16 v) := by
  simp [AsmCore.Mem.write16, AsmCore.Mem.writeBytes, AsmCore.leBytes16, BitVec.add_zero]

private theorem mem_write32_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (AsmCore.leBytes32 v) := by
  simp only [AsmCore.Mem.write32, AsmCore.Mem.writeBytes, AsmCore.leBytes32, BitVec.add_zero, BitVec.add_assoc]
  rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide, show (1#64 : BitVec 64) + 2#64 = 3#64 by decide]

private theorem mem_write64_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (v : BitVec 64) :
    m.write64 addr v = m.writeBytes addr (AsmCore.leBytes64 v) := by
  simp only [AsmCore.Mem.write64, AsmCore.Mem.writeBytes, AsmCore.leBytes64, BitVec.add_zero, BitVec.add_assoc]
  rw [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide, show (1#64 : BitVec 64) + 2#64 = 3#64 by decide,
      show (1#64 : BitVec 64) + 3#64 = 4#64 by decide, show (1#64 : BitVec 64) + 4#64 = 5#64 by decide,
      show (1#64 : BitVec 64) + 5#64 = 6#64 by decide, show (1#64 : BitVec 64) + 6#64 = 7#64 by decide]

/-- Generic 1/2/4/8-byte scalar store `mov [addr], src` updating `[wOff, wOff + sz.bytes)` of `ptsTo dst .full curBs`. -/
private theorem step_store_scalar {cfg : RunCfg} {base dst : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {sz : OpSize} {addr : MemAddr} {src : Operand}
    {rb : X86Regs} {curBs rep : List (BitVec 8)} {wOff : Nat} {val : BitVec 64} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.mov sz (.mem addr) src, sub.length))
    (hszBytes : rep.length = sz.bytes)
    (hcurBnd : wOff + sz.bytes ≤ curBs.length) (hcur264 : curBs.length ≤ 2 ^ 64)
    (haddr : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s addr sub.length = dst + BitVec.ofNat 64 wOff)
    (hread : ∀ s : X86.State, X86Regs.ofState s = rb → X86.readOperand s sz src sub.length = .ok val)
    (hwrite : ∀ m : X86.Memory, m.canWrite (dst + BitVec.ofNat 64 wOff) sz.bytes = true →
      X86.writeOpSize m sz (dst + BitVec.ofNat 64 wOff) val =
        some (m.writeBytes (dst + BitVec.ofNat 64 wOff) rep))
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗
       X86.ptsTo dst .full (listOverwrite curBs wOff rep) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ F) post := by
  rw [ptsTo_window_split (off := wOff) (k := sz.bytes) hcurBnd hcur264]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (dst + BitVec.ofNat 64 wOff) .full ((curBs.drop wOff).take sz.bytes) ∗
        (X86.ptsTo dst .full (curBs.take wOff) ∗
         X86.ptsTo (dst + BitVec.ofNat 64 (wOff + sz.bytes)) .full (curBs.drop (wOff + sz.bytes)) ∗ F))) ?_
  have htakeLen : ((curBs.drop wOff).take sz.bytes).length = sz.bytes := by
    simp only [List.length_take, List.length_drop]; omega
  refine X86.Reaches.step_mem_write_ptsTo_in_ctx (nextPc := base + BitVec.ofNat 64 (off + sub.length))
    (hext _) (codeAt_noReloc_sub hoff h264 hsub)
    hpos hle15 hdec (bsNew := rep) (by rw [hszBytes, htakeLen]) (rb' := rb) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcw _ _ => by
      have ha := haddr s hrb; have hr := hread s hrb
      rw [hszBytes] at hcw
      have hw := hwrite s.mem hcw
      have hres : X86.execInstPure (.mov sz (.mem addr) src) sub.length s =
          EvalResult.pure ((s.setMem (s.mem.writeBytes (dst + BitVec.ofNat 64 wOff) rep)).setRip
            (base + BitVec.ofNat 64 (off + sub.length))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc, X86.writeRmOperand]
        rw [hr]; dsimp only; rw [ha, hw]; dsimp only; rw [hrip, bv64_add_ofNat]
      dsimp only; rw [hres]
      have hrep264 : rep.length ≤ 2 ^ 64 := by omega
      exact ⟨hrun, rfl, hrb, fun a => X86.mem_writeBytes_perm _ _ _ a,
        fun a => X86.mem_writeBytes_anon _ _ _ a,
        X86.mem_writeBytes_in _ _ _ hrep264,
        fun _ hout => X86.mem_writeBytes_cells_out _ _ _ hrep264 hout,
        rfl, rfl, rfl, rfl, rfl⟩) (fun rbF hag => ?_)
  rw [X86Regs.agreeExcept_zero_iff.mp hag]
  refine X86.Reaches.mono_pre ?_ hk
  rw [← ptsTo_window_join hcurBnd hszBytes hcur264]; sep_perm

private theorem step_store_sse16 {cfg : RunCfg} {base dst : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {kind : SseMoveKind} {addr : MemAddr}
    {rb : X86Regs} {curBs : List (BitVec 8)} {wOff : Nat} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.sseMove128 kind (.mem addr) (.xmm .xmm0), sub.length))
    (hcurBnd : wOff + 16 ≤ curBs.length) (hcur264 : curBs.length ≤ 2 ^ 64)
    (haddr : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s addr sub.length = dst + BitVec.ofNat 64 wOff)
    (halign : (kind == .movaps || kind == .movdqa) = true → ((dst + BitVec.ofNat 64 wOff) &&& 0xf#64) = 0#64)
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗
       X86.ptsTo dst .full (listOverwrite curBs wOff (AsmCore.leBytes128 (rb.readXmm .xmm0))) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ F) post := by
  generalize hvDef : rb.readXmm .xmm0 = v at hk ⊢
  generalize hrepDef : AsmCore.leBytes128 v = rep at hk ⊢
  have hrepLen : rep.length = 16 := by rw [← hrepDef]; simp [AsmCore.leBytes128, AsmCore.leBytes64]
  rw [ptsTo_window_split (off := wOff) (k := 16) hcurBnd hcur264]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (dst + BitVec.ofNat 64 wOff) .full ((curBs.drop wOff).take 16) ∗
        (X86.ptsTo dst .full (curBs.take wOff) ∗
         X86.ptsTo (dst + BitVec.ofNat 64 (wOff + 16)) .full (curBs.drop (wOff + 16)) ∗ F))) ?_
  have htakeLen : ((curBs.drop wOff).take 16).length = 16 := by simp; omega
  have hrep264 : rep.length ≤ 2 ^ 64 := by rw [hrepLen]; omega
  refine X86.Reaches.step_mem_write_ptsTo_in_ctx (nextPc := base + BitVec.ofNat 64 (off + sub.length))
    (addr := dst + BitVec.ofNat 64 wOff)
    (hext _) (codeAt_noReloc_sub hoff h264 hsub)
    hpos hle15 hdec (bsNew := rep) (by rw [hrepLen, htakeLen]) (rb' := rb) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcw _ _ => by
      have ha := haddr s hrb; have hx : s.readXmm .xmm0 = v := (state_readXmm_eq hrb .xmm0).trans hvDef
      rw [hrepLen] at hcw
      have halignChk : ((kind == .movaps || kind == .movdqa) &&
          (((dst + BitVec.ofNat 64 wOff) &&& 0xf#64) != 0#64)) = false := by
        cases hreq : (kind == .movaps || kind == .movdqa)
        · rfl
        · simp [halign hreq]
      have hres : X86.execInstPure (.sseMove128 kind (.mem addr) (.xmm .xmm0)) sub.length s =
          EvalResult.pure ((s.setMem (s.mem.writeBytes (dst + BitVec.ofNat 64 wOff) rep)).setRip
            (base + BitVec.ofNat 64 (off + sub.length))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc, X86.evalSseMove128, X86.readXmmRm128,
          X86.writeMem128]
        rw [hx, ha, halignChk, hcw, X86.mem_write128_eq_writeBytes, hrepDef, hrip, bv64_add_ofNat]
        simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      dsimp only; rw [hres]
      exact ⟨hrun, rfl, hrb, fun a => X86.mem_writeBytes_perm _ _ _ a,
        fun a => X86.mem_writeBytes_anon _ _ _ a,
        X86.mem_writeBytes_in _ _ _ hrep264,
        fun _ hout => X86.mem_writeBytes_cells_out _ _ _ hrep264 hout,
        rfl, rfl, rfl, rfl, rfl⟩) (fun rbF hag => ?_)
  rw [X86Regs.agreeExcept_zero_iff.mp hag]
  refine X86.Reaches.mono_pre ?_ hk
  rw [← ptsTo_window_join hcurBnd hrepLen hcur264]; sep_perm

private theorem read64_of_leBytes64 {m : X86.Memory} {addr v : BitVec 64}
    (hb : ∀ (i : Nat) (hi : i < 8),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'(by simp [AsmCore.leBytes64]; exact hi)) :
    m.read64 addr = v := by
  have g0 := hb 0 (by omega); have g1 := hb 1 (by omega); have g2 := hb 2 (by omega)
  have g3 := hb 3 (by omega); have g4 := hb 4 (by omega); have g5 := hb 5 (by omega)
  have g6 := hb 6 (by omega); have g7 := hb 7 (by omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2 g3 g4 g5 g6 g7
  unfold AsmCore.Mem.read64
  dsimp only
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c8 : i < 8
  · simp [c8]
  · by_cases c16 : i - 8 < 8
    · simp [c8, c16, show 8 + (i - 8) = i by omega]
    · by_cases c24 : i - 8 - 8 < 8
      · simp [c8, c16, c24, show 16 + (i - 8 - 8) = i by omega]
      · by_cases c32 : i - 8 - 8 - 8 < 8
        · simp [c8, c16, c24, c32, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases c40 : i - 8 - 8 - 8 - 8 < 8
          · simp [c8, c16, c24, c32, c40, show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases c48 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [c8, c16, c24, c32, c40, c48, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c56 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [c8, c16, c24, c32, c40, c48, c56, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c8, c16, c24, c32, c40, c48, c56,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem leBytes64_of_8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AsmCore.leBytes64 ((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0)) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have he : ∀ (a b c d : BitVec 8),
      let w : BitVec 32 := d ++ c ++ b ++ a
      w.extractLsb' 0 8 = a ∧ w.extractLsb' 8 8 = b ∧ w.extractLsb' 16 8 = c ∧ w.extractLsb' 24 8 = d := by
    intro a b c d
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append]
      simp [hi, show ¬ (8 + i < 8) by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
      simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 = i by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
      simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega,
        show ¬ (24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
  let lo : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
  let hi : BitVec 32 := b7 ++ b6 ++ b5 ++ b4
  have hlo := he b0 b1 b2 b3
  have hhi := he b4 b5 b6 b7
  have h1 : ∀ k < 4, (hi ++ lo).extractLsb' (8 * k) 8 = lo.extractLsb' (8 * k) 8 := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp only [hi', decide_true, Bool.true_and, show 8 * k + i < 32 by omega, ↓reduceIte]
  have h2 : ∀ k < 4, (hi ++ lo).extractLsb' (32 + 8 * k) 8 = hi.extractLsb' (8 * k) 8 := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp only [hi', decide_true, Bool.true_and, show ¬ (32 + 8 * k + i < 32) by omega, ↓reduceIte,
      show 32 + 8 * k + i - 32 = 8 * k + i by omega]
  unfold AsmCore.leBytes64
  change [(hi ++ lo).extractLsb' 0 8, (hi ++ lo).extractLsb' 8 8, (hi ++ lo).extractLsb' 16 8,
    (hi ++ lo).extractLsb' 24 8, (hi ++ lo).extractLsb' 32 8, (hi ++ lo).extractLsb' 40 8,
    (hi ++ lo).extractLsb' 48 8, (hi ++ lo).extractLsb' 56 8] = _
  rw [h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), h1 3 (by omega),
    h2 0 (by omega), h2 1 (by omega), h2 2 (by omega), h2 3 (by omega)]
  change [lo.extractLsb' 0 8, lo.extractLsb' 8 8, lo.extractLsb' 16 8, lo.extractLsb' 24 8,
    hi.extractLsb' 0 8, hi.extractLsb' 8 8, hi.extractLsb' 16 8, hi.extractLsb' 24 8] = _
  rw [hlo.1, hlo.2.1, hlo.2.2.1, hlo.2.2.2, hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2]

private theorem leBytes128_of_len16 {win : List (BitVec 8)} (hwin : win.length = 16) :
    ∃ v : BitVec 128, AsmCore.leBytes128 v = win := by
  rcases h : win with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp [h] at hwin) | skip
  cases rest with
  | cons _ _ => simp [] at hwin
  | nil =>
    let lo : BitVec 64 := (b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0)
    let hi : BitVec 64 := (b15 ++ b14 ++ b13 ++ b12) ++ (b11 ++ b10 ++ b9 ++ b8)
    refine ⟨hi ++ lo, ?_⟩
    have e0 : (hi ++ lo).extractLsb' 0 64 = lo := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi']
    have e1 : (hi ++ lo).extractLsb' 64 64 = hi := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi', show ¬ (64 + i < 64) by omega]
    unfold AsmCore.leBytes128
    rw [e0, e1, leBytes64_of_8, leBytes64_of_8]; rfl

private theorem step_load_sse16 {cfg : RunCfg} {base src : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {kind : SseMoveKind} {addr : MemAddr}
    {rb : X86Regs} {qSrc : Dfrac} {srcBs : List (BitVec 8)} {wOff : Nat} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.sseMove128 kind (.xmm .xmm0) (.mem addr), sub.length))
    (hsrcBnd : wOff + 16 ≤ srcBs.length) (hsrc264 : srcBs.length ≤ 2 ^ 64)
    (haddr : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s addr sub.length = src + BitVec.ofNat 64 wOff)
    (halign : (kind == .movaps || kind == .movdqa) = true → ((src + BitVec.ofNat 64 wOff) &&& 0xf#64) = 0#64)
    (hk : ∀ v : BitVec 128, AsmCore.leBytes128 v = (srcBs.drop wOff).take 16 →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeXmm .xmm0 v) ∗
         X86.ptsTo src qSrc srcBs ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo src qSrc srcBs ∗ F) post := by
  let win := (srcBs.drop wOff).take 16
  have hwinLen : win.length = 16 := by simp [win]; omega
  obtain ⟨v, hle⟩ := leBytes128_of_len16 hwinLen
  rw [ptsTo_window_split (off := wOff) (k := 16) hsrcBnd hsrc264]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗
        X86.ptsTo (src + BitVec.ofNat 64 wOff) qSrc win ∗
        (X86.ptsTo src qSrc (srcBs.take wOff) ∗
         X86.ptsTo (src + BitVec.ofNat 64 (wOff + 16)) qSrc (srcBs.drop (wOff + 16)) ∗ F))) ?_
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := base + BitVec.ofNat 64 (off + sub.length))
    (hext _) (codeAt_noReloc_sub hoff h264 hsub)
    hpos hle15 hdec (rb' := rb.writeXmm .xmm0 v) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      have ha := haddr s hrb; rw [hwinLen] at hcr
      have halignChk : ((kind == .movaps || kind == .movdqa) &&
          (((src + BitVec.ofNat 64 wOff) &&& 0xf#64) != 0#64)) = false := by
        cases hreq : (kind == .movaps || kind == .movdqa)
        · rfl
        · simp [halign hreq]
      have hr128 : s.mem.read128 (src + BitVec.ofNat 64 wOff) = v := by
        have hlo8 : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := by simp [AsmCore.leBytes64]
        have hhi8 : (AsmCore.leBytes64 (v.extractLsb' 64 64)).length = 8 := by simp [AsmCore.leBytes64]
        have hlo : s.mem.read64 (src + BitVec.ofNat 64 wOff) = v.extractLsb' 0 64 :=
          read64_of_leBytes64 fun i hi => by
            have hb := hbytes i (by rw [hwinLen]; omega)
            rw [hb]; have hget := congrArg (fun l => l[i]?) hle
            have hi2 : i < win.length := by rw [hwinLen]; omega
            unfold AsmCore.leBytes128 at hget
            rw [List.getElem?_append_left (by omega : i < (AsmCore.leBytes64 (v.extractLsb' 0 64)).length),
              List.getElem?_eq_getElem (by omega : i < (AsmCore.leBytes64 (v.extractLsb' 0 64)).length),
              List.getElem?_eq_getElem hi2] at hget
            exact (Option.some.inj hget).symm
        have hhi : s.mem.read64 (src + BitVec.ofNat 64 wOff + 8#64) = v.extractLsb' 64 64 :=
          read64_of_leBytes64 fun i hi => by
            have hb := hbytes (8 + i) (by rw [hwinLen]; omega)
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb]
            have hget := congrArg (fun l => l[8 + i]?) hle
            have hi2 : 8 + i < win.length := by rw [hwinLen]; omega
            unfold AsmCore.leBytes128 at hget
            rw [List.getElem?_append_right (by omega : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length ≤ 8 + i),
              hlo8, Nat.add_sub_cancel_left,
              List.getElem?_eq_getElem (by omega : i < (AsmCore.leBytes64 (v.extractLsb' 64 64)).length),
              List.getElem?_eq_getElem hi2] at hget
            exact (Option.some.inj hget).symm
        unfold AsmCore.Mem.read128; rw [hlo, hhi]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        by_cases c64 : i < 64 <;> simp [c64, show ¬ (i < 64) → i - 64 < 64 by omega,
          show ¬ (i < 64) → 64 + (i - 64) = i by omega]
      have hres : X86.execInstPure (.sseMove128 kind (.xmm .xmm0) (.mem addr)) sub.length s =
          EvalResult.pure ((s.writeXmm .xmm0 v).setRip (base + BitVec.ofNat 64 (off + sub.length))) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc, X86.evalSseMove128, X86.readXmmRm128, X86.readMem128]
        rw [ha, halignChk, hcr, hr128, hrip, bv64_add_ofNat]
        simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      dsimp only; rw [hres]
      refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [← hrb]; rfl) (fun rbF hag => ?_)
  rw [X86Regs.agreeExcept_zero_iff.mp hag]
  refine X86.Reaches.mono_pre ?_ (hk v hle)
  rw [ptsTo_window_split (off := wOff) (k := 16) hsrcBnd hsrc264]; sep_perm

/-! ## 3. Compact ALU, Branch, Shift, & Return Combinators -/

private theorem bv64_and_allOnes (v : BitVec 64) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

/-- Non-`rbp` callee-saved GPRs preserved across `memset`/`memcpy` loops. -/
private abbrev SavedRegs (rb0 rb : X86Regs) : Prop :=
  rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .r12 = rb0.readReg64 .r12 ∧
  rb.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb.readReg64 .r14 = rb0.readReg64 .r14 ∧
  rb.readReg64 .r15 = rb0.readReg64 .r15

private theorem evalAddr_sib1 (s : X86.State) (b idx : Reg64) (d : BitVec 64) (n : Nat) :
    X86.evalAddr s { base := some b, index := some (idx, .s1), disp := d } n =
      s.readReg64 b + s.readReg64 idx + d := by
  simp [X86.evalAddr, X86.evalEffectiveOffset, X86.Scale.shift]

private theorem evalAddr_baseDisp (s : X86.State) (b : Reg64) (d : BitVec 64) (n : Nat) :
    X86.evalAddr s (baseDispAddr b d) n = s.readReg64 b + d := by
  simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr]

private theorem agreeExcept_readReg64 {uf : RFlagsMask} {rb rbF : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb rbF) (r : Reg64) : rbF.readReg64 r = rb.readReg64 r :=
  (h.1 r (by cases r <;> decide)).symm

private theorem agreeExcept_readXmm {uf : RFlagsMask} {rb rbF : X86Regs}
    (h : X86Regs.agreeExcept 0#16 uf rb rbF) (x : XmmReg) : rbF.readXmm x = rb.readXmm x := by
  change rbF.xmms.get x = rb.xmms.get x; rw [h.2.1]

private theorem agreeExcept_allFlags {uf : RFlagsMask} {rb rbF : X86Regs} {rf : RFlags}
    (hdf : rf.df = rb.rflags.df) (hag : X86Regs.agreeExcept 0#16 uf (rb.setRFlags rf) rbF) :
    X86Regs.agreeExcept 0#16 RFlagsMask.all rb rbF :=
  ⟨hag.1, hag.2.1, ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    hdf.symm.trans hag.2.2.1.2.2.2.2.2.2⟩, hag.2.2.2⟩

private theorem step_xor32_self {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {r : Reg64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.alu .xor .D32 (.reg r) (.reg r), sub.length))
    (hk : ∀ rbF : X86Regs, X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 r 0#64) rbF →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn rbF ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_uf (uf := { af := true })
    (rb' := (rb.writeReg64 r 0#64).setRFlags (computeLogicFlags .D32 0#64 rb.rflags.df).1)
    hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
      subst hrb
      dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
        CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, opSizeMask]
      rw [BitVec.xor_self, show (0#64 : BitVec 64) &&& 0xffffffff#64 = 0#64 by decide,
        show ((0#64 : BitVec 64).truncate 32).zeroExtend 64 = 0#64 by decide, hrip, bv64_add_ofNat]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun rbF hag => hk rbF (agreeExcept_allFlags (rf := (computeLogicFlags .D32 0#64 rb.rflags.df).1) rfl hag))

private theorem step_addsub64_reg {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {op : AluOp} {dst src : Reg64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hop : op = .add ∨ op = .sub)
    (hdec : X86.decode sub = some (.alu op .Q64 (.reg dst) (.reg src), sub.length))
    (hk :
      let a := rb.readReg64 dst
      let b := rb.readReg64 src
      let res := if op == .add then a + b else a - b
      let rf := if op == .add then (computeAdd .Q64 a b false rb.rflags.df).2
                else (computeSub .Q64 a b false rb.rflags.df).2
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn ((rb.writeReg64 dst res).setRFlags rf) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post := by
  rcases hop with rfl | rfl
  · refine step_det hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => ?_) hk
    subst hrb
    have h1 : (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1 =
        s.readReg64 dst + s.readReg64 src := by
      unfold computeAdd opSizeMask; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bv64_and_allOnes]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize]
    rw [hrip, bv64_add_ofNat]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change X86Regs.ofState (((s.writeReg64 dst (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1).setRFlags _).setRip _) = _
    rw [h1]; rfl
  · refine step_det hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => ?_) hk
    subst hrb
    have h1 : (computeSub .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1 =
        s.readReg64 dst - s.readReg64 src := by
      unfold computeSub opSizeMask; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_allOnes]
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize]
    rw [hrip, bv64_add_ofNat]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change X86Regs.ofState (((s.writeReg64 dst (computeSub .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1).setRFlags _).setRip _) = _
    rw [h1]; rfl

private theorem step_cmp64_reg {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {lhs rhs : Reg64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.alu .cmp .Q64 (.reg lhs) (.reg rhs), sub.length))
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
      (X86.codeAt base atom.bytes ∗
       X86.regsOwn (rb.setRFlags (computeSub .Q64 (rb.readReg64 lhs) (rb.readReg64 rhs) false rb.rflags.df).2) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_det hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
    subst hrb
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
    rw [hrip, bv64_add_ofNat]
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk

private theorem step_test64_self {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {r : Reg64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.test .Q64 (.reg r) (.reg r), sub.length))
    (hk : ∀ rbF : X86Regs,
      X86Regs.agreeExcept 0#16 { af := true }
        (rb.setRFlags (computeLogicFlags .Q64 (rb.readReg64 r) rb.rflags.df).1) rbF →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn rbF ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_uf hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
    subst hrb
    dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize, opSizeMask]
    rw [BitVec.and_self, bv64_and_allOnes, hrip, bv64_add_ofNat]
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk

private theorem step_and32_imm {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {r : Reg64} {imm : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.alu .and .D32 (.reg r) (.imm imm), sub.length))
    (hk : ∀ rbF : X86Regs,
      let v32 : BitVec 32 := (rb.readReg64 r).truncate 32 &&& imm.truncate 32
      X86Regs.agreeExcept 0#16 { af := true }
        ((rb.writeReg64 r (v32.zeroExtend 64)).setRFlags (computeLogicFlags .D32 (v32.zeroExtend 64) rb.rflags.df).1) rbF →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn rbF ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_uf hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
    subst hrb
    have hv : (((s.readReg32 r).zeroExtend 64 &&& (imm &&& 0xffffffff#64)) &&& 0xffffffff#64) =
        ((s.readReg64 r).truncate 32 &&& imm.truncate 32).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change ((BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 r)) &&& (imm &&& 0xffffffff#64)) &&& 0xffffffff#64).getLsbD i =
        (BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 r) &&& BitVec.setWidth 32 imm)).getLsbD i
      have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
      rw [hm]; simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
      by_cases h32 : i < 32 <;> simp [h32]
    have htr : ((((s.readReg64 r).truncate 32 &&& imm.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
        ((s.readReg64 r).truncate 32 &&& imm.truncate 32).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 _))).getLsbD i = _
      by_cases h32 : i < 32 <;> simp [h32, hi]
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, opSizeMask]
    rw [hv, htr, hrip, bv64_add_ofNat]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk

private theorem step_or32_reg {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {dst src : Reg64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.alu .or .D32 (.reg dst) (.reg src), sub.length))
    (hk : ∀ rbF : X86Regs,
      let v32 : BitVec 32 := (rb.readReg64 dst).truncate 32 ||| (rb.readReg64 src).truncate 32
      X86Regs.agreeExcept 0#16 { af := true }
        ((rb.writeReg64 dst (v32.zeroExtend 64)).setRFlags (computeLogicFlags .D32 (v32.zeroExtend 64) rb.rflags.df).1) rbF →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn rbF ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_uf hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
    subst hrb
    have hv : (((s.readReg32 dst).zeroExtend 64 ||| (s.readReg32 src).zeroExtend 64) &&& 0xffffffff#64) =
        ((s.readReg64 dst).truncate 32 ||| (s.readReg64 src).truncate 32).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change ((BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 dst)) |||
          BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 src))) &&& 0xffffffff#64).getLsbD i =
        (BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 dst) ||| BitVec.setWidth 32 (s.readReg64 src))).getLsbD i
      have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
      rw [hm]; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
      by_cases h32 : i < 32 <;> simp [h32]
    have htr : ((((s.readReg64 dst).truncate 32 ||| (s.readReg64 src).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
        ((s.readReg64 dst).truncate 32 ||| (s.readReg64 src).truncate 32).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 _))).getLsbD i = _
      by_cases h32 : i < 32 <;> simp [h32, hi]
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, opSizeMask]
    rw [hv, htr, hrip, bv64_add_ofNat]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk

private def shiftVal (sz : OpSize) (op : ShiftOp) (v : BitVec 64) (k : Nat) : BitVec 64 :=
  match sz, op with
  | .Q64, .shl => v <<< k
  | .Q64, .shr => v >>> k
  | .D32, .shl => (v.truncate 32 <<< k).zeroExtend 64
  | .D32, .shr => (v.truncate 32 >>> k).zeroExtend 64
  | _, _ => 0#64

private theorem step_shift_imm {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {op : ShiftOp} {sz : OpSize} {r : Reg64}
    {sc : ShiftCount} {k : Nat}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hop : op = .shl ∨ op = .shr) (hsz : sz = .D32 ∨ sz = .Q64)
    (hsc : (sc = .one ∧ k = 1) ∨ (∃ cnt : BitVec 8, sc = .imm cnt ∧ k = (cnt.toNat &&& (if sz == .Q64 then 63 else 31))))
    (hcntPos : 0 < k) (hcntLt : k < sz.bits)
    (hdec : X86.decode sub = some (.shift op sz (.reg r) sc, sub.length))
    (hk : ∀ rbF : X86Regs,
      X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 r (shiftVal sz op (rb.readReg64 r) k)) rbF →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn rbF ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post := by
  have hkNe : (k == 0) = false := beq_false_of_ne (Nat.ne_of_gt hcntPos)
  have hkGe : ¬ (k ≥ sz.bits) := Nat.not_le.mpr hcntLt
  have hkLe : k ≤ sz.bits := Nat.le_of_lt hcntLt
  let a := rb.readRegSize sz r
  let res64 : BitVec 64 := if op == .shl then (a <<< k) &&& opSizeMask sz else a >>> k
  let val : BitVec 64 := shiftVal sz op (rb.readReg64 r) k
  let cf := if op == .shl then a.getLsbD (sz.bits - k) else a.getLsbD (k - 1)
  let of := if k == 1 then (if op == .shl then (res64.getLsbD (sz.bits - 1) != cf) else a.getLsbD (sz.bits - 1)) else false
  let rf' : RFlags := { cf, pf := parity8 (res64.truncate 8), af := false, zf := res64 == 0#64, sf := res64.getLsbD (sz.bits - 1), of, df := rb.rflags.df }
  let uf' : RFlagsMask := { cf := false, af := true, of := k != 1 }
  refine step_uf (rb' := (rb.writeReg64 r val).setRFlags rf') (uf := uf')
    (nextPc := base + BitVec.ofNat 64 (off + sub.length))
    hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => ?_) (fun rbF hag => ?_)
  · subst hrb
    have hscEq : (readShiftCount s sc &&& if sz == .Q64 then 63 else 31) = k := by
      unfold readShiftCount
      rcases hsc with ⟨rfl, rfl⟩ | ⟨cnt, rfl, rfl⟩
      · rcases hsz with rfl | rfl <;> (dsimp only; decide)
      · rfl
    have hvalEq : (if sz == .Q64 then res64 else (res64.truncate 32).zeroExtend 64) = val := by
      rcases hsz with rfl | rfl <;> rcases hop with rfl | rfl
      · dsimp only [val, shiftVal, res64, a, X86Regs.readRegSize, X86Regs.readReg32, opSizeMask]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
        rw [hm]
        change (BitVec.setWidth 64 (BitVec.setWidth 32 ((BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 r)) <<< k) &&& BitVec.setWidth 64 (BitVec.allOnes 32)))).getLsbD i =
          (BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 r) <<< k)).getLsbD i
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
        by_cases h32 : i < 32 <;> simp [h32, show i < 32 → i - k < 32 by omega, show i < 32 → i - k < 64 by omega]
      · dsimp only [val, shiftVal, res64, a, X86Regs.readRegSize, X86Regs.readReg32, opSizeMask]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 r)) >>> k))).getLsbD i =
          (BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 r) >>> k)).getLsbD i
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
        by_cases h32 : i < 32
        · by_cases hlt : k + i < 32 <;> simp [h32, hlt, show k + i < 32 → k + i < 64 by omega]
        · simp [h32, show ¬ (k + i < 32) by omega]
      · dsimp only [val, shiftVal, res64, a, X86Regs.readRegSize, opSizeMask]; exact bv64_and_allOnes _
      · rfl
    have hD : (OpSize.D32 == OpSize.Q64) = false := rfl
    have hQ : (OpSize.Q64 == OpSize.Q64) = true := rfl
    have hS : (ShiftOp.shl == ShiftOp.shl) = true := rfl
    have hR : (ShiftOp.shr == ShiftOp.shl) = false := rfl
    rcases hsz with rfl | rfl <;> rcases hop with rfl | rfl <;> (
      dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
        CpuState.writeRegSize, CpuState.writeReg32, val, res64, a, rf', uf', cf, of] at hvalEq ⊢
      rw [hscEq]
      simp only [hD, hQ, hS, hR, Bool.false_eq_true, ↓reduceIte] at hkNe hkGe hkLe hvalEq ⊢
      simp only [hkNe, hkGe, hkLe, Bool.false_eq_true, ↓reduceIte] at hvalEq ⊢
      rw [hrip, bv64_add_ofNat]
      refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, trivial, rfl⟩
      exact congrArg (fun v => ((X86Regs.ofState s).writeReg64 r v).setRFlags _) hvalEq)
  · exact hk rbF (agreeExcept_allFlags (rf := rf') rfl hag)

private theorem sInt_D32_eq (x : BitVec 64) : X86.sInt .D32 x = (x.truncate 32).toInt := by
  have hm : (x &&& 0xffffffff#64).toNat = (x.truncate 32).toNat := by
    have h1 : (x &&& 0xffffffff#64) = (x.truncate 32).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hmask : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
      rw [hmask]; change (x &&& BitVec.setWidth 64 (BitVec.allOnes 32)).getLsbD i = (BitVec.setWidth 64 (BitVec.setWidth 32 x)).getLsbD i
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
      by_cases h32 : i < 32 <;> simp [h32]
    rw [h1]; change (BitVec.setWidth 64 (x.truncate 32)).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.truncate 32).isLt; omega)]
  have hlt := (x.truncate 32).isLt
  unfold X86.sInt opSizeMask OpSize.bits
  dsimp only
  rw [hm, BitVec.toInt_eq_toNat_cond]
  have hs1 : (1 <<< (32 - 1) : Nat) = 2 ^ 31 := rfl
  have hs2 : (1 <<< 32 : Nat) = 2 ^ 32 := rfl
  simp only [Int.ofNat_eq_natCast, hs1, hs2]; split <;> split <;> omega

private theorem sInt_Q64_eq (x : BitVec 64) : X86.sInt .Q64 x = x.toInt := by
  have hlt := x.isLt
  unfold X86.sInt opSizeMask OpSize.bits
  dsimp only
  rw [bv64_and_allOnes, BitVec.toInt_eq_toNat_cond]
  have hs1 : (1 <<< (64 - 1) : Nat) = 2 ^ 63 := rfl
  have hs2 : (1 <<< 64 : Nat) = 2 ^ 64 := rfl
  simp only [Int.ofNat_eq_natCast, hs1, hs2]; split <;> split <;> omega

private theorem bv_truncate32_ofInt64 (z : Int) :
    (BitVec.ofInt 64 z).truncate 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 64 z).toNat % 2 ^ 32 = (BitVec.ofInt 32 z).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

private theorem step_imul3_d32 {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {dst src : Reg64} {imm : BitVec 64} {v32 : BitVec 32}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.imul3 .D32 dst (.reg src) imm, sub.length))
    (hv32 : (rb.readReg64 src).truncate 32 * imm.truncate 32 = v32)
    (hk : ∀ rbF : X86Regs,
      X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 dst (v32.zeroExtend 64)) rbF →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn rbF ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post := by
  let a := (rb.readReg64 src).truncate 32
  let b := imm.truncate 32
  let prod : Int := X86.sInt .D32 ((rb.readReg32 src).zeroExtend 64) * X86.sInt .D32 (imm &&& 0xffffffff#64)
  let res : BitVec 64 := BitVec.ofInt 64 prod &&& 0xffffffff#64
  let ovf : Bool := prod != X86.sInt .D32 res
  let rf' : RFlags := { rb.rflags with cf := ovf, of := ovf }
  refine step_uf (uf := mulUndefFlags)
    (nextPc := base + BitVec.ofNat 64 (off + sub.length))
    (rb' := (rb.writeReg64 dst (v32.zeroExtend 64)).setRFlags rf')
    hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => ?_) (fun rbF hag => ?_)
  · subst hrb
    have hmul : (res.truncate 32).zeroExtend 64 = v32.zeroExtend 64 := by
      rw [← hv32]; congr 1
      have htrA : ((s.readReg32 src).zeroExtend 64).truncate 32 = (s.readReg64 src).truncate 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        change (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (s.readReg64 src)))).getLsbD i = _
        simp only [BitVec.getLsbD_setWidth, hi, Nat.lt_trans hi (by decide : 32 < 64), decide_true, Bool.true_and]
      have htrB : (imm &&& 0xffffffff#64).truncate 32 = imm.truncate 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
        rw [hm]; change (BitVec.setWidth 32 (imm &&& BitVec.setWidth 64 (BitVec.allOnes 32))).getLsbD i = _
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi,
          Nat.lt_trans hi (by decide : 32 < 64), decide_true, Bool.true_and, Bool.and_true]
      have hprod : prod = a.toInt * b.toInt := by
        dsimp only [prod, a, b]; rw [sInt_D32_eq, sInt_D32_eq]
        change (BitVec.truncate 32 (BitVec.zeroExtend 64 (s.readReg32 src))).toInt *
            (BitVec.truncate 32 (imm &&& 0xffffffff#64)).toInt = _
        rw [htrA, htrB]; rfl
      have hresTr : res.truncate 32 = (BitVec.ofInt 64 prod).truncate 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
        dsimp only [res]; rw [hm]; change (BitVec.setWidth 32 (_ &&& BitVec.setWidth 64 (BitVec.allOnes 32))).getLsbD i = _
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi,
          Nat.lt_trans hi (by decide : 32 < 64), decide_true, Bool.true_and, Bool.and_true]
      rw [hresTr, hprod, bv_truncate32_ofInt64, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    dsimp only [execInstPure, execInstWithSvc, evalImul3, evalImulBin, readRmOperand, CpuState.readRegSize,
      CpuState.writeRegSize, CpuState.writeReg32, opSizeMask]
    rw [hrip, bv64_add_ofNat]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change X86Regs.ofState (((s.writeReg64 dst (res.truncate 32 |>.zeroExtend 64)).setRFlags rf').setRip _) = _
    rw [hmul]; rfl
  · exact hk rbF (agreeExcept_allFlags (rf := rf') rfl hag)

private theorem step_imul2_q64 {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {dst src : Reg64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.imul2 .Q64 dst (.reg src), sub.length))
    (hk : ∀ rbF : X86Regs,
      X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 dst (rb.readReg64 dst * rb.readReg64 src)) rbF →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn rbF ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post := by
  let a := rb.readReg64 dst
  let b := rb.readReg64 src
  let prod : Int := X86.sInt .Q64 a * X86.sInt .Q64 b
  let res : BitVec 64 := BitVec.ofInt 64 prod &&& 0xffffffffffffffff#64
  let ovf : Bool := prod != X86.sInt .Q64 res
  let rf' : RFlags := { rb.rflags with cf := ovf, of := ovf }
  refine step_uf (uf := mulUndefFlags)
    (nextPc := base + BitVec.ofNat 64 (off + sub.length))
    (rb' := (rb.writeReg64 dst (a * b)).setRFlags rf')
    hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => ?_) (fun rbF hag => ?_)
  · subst hrb
    have hmul : res = a * b := by
      dsimp only [res, prod, a, b]
      rw [bv64_and_allOnes, sInt_Q64_eq, sInt_Q64_eq, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    dsimp only [execInstPure, execInstWithSvc, evalImul2, evalImulBin, readRmOperand, CpuState.readRegSize,
      CpuState.writeRegSize, opSizeMask]
    rw [hrip, bv64_add_ofNat]
    refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change X86Regs.ofState (((s.writeReg64 dst res).setRFlags rf').setRip _) = _
    rw [hmul]; rfl
  · exact hk rbF (agreeExcept_allFlags (rf := rf') rfl hag)

/-- Finish a SysV `FnSpecAt` leaf at a `ret` (`0xc3`) instruction. -/
private theorem step_ret_finish {cfg : RunCfg} {base retAddr dst : BitVec 64} {atom : CodeAtom}
    {off : Nat} {rb0 rb : X86Regs} {cap : Nat} {PostRes : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + 1 ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take 1 = [0xc3#8])
    (hrax : rb.readReg64 .rax = dst)
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ PostRes)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ PostRes)) := by
  unfold X86.retSlot
  have hret := X86.step_ret (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (rb := rb) (retAddr := retAddr) (q := .full) (hext _)
  dsimp only at hret; rw [hrsp] at hret
  refine step_bind (codeAt_noReloc_sub hoff h264 hsub) hret (by sep_perm) ?_
  refine X86.Reaches.mono_pre ?_ (X86.reaches_refl cfg retAddr _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ PostRes) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  have hpres : SysvPreserved sysv6Cc rb0 (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) :=
    sysvPreserved_of_same_calleeSaved rfl hdf hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hcs.2.2.2.2.2
  have hrets : readCallConvRets sysv6Cc (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) = [.int .w64 dst] := by
    simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, readReg64_writeReg64_of_ne, hrax]
  let rb' := rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)
  exact X86.Entails.trans
    (X86.pure_sepConj_intro_left hpres
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.pure_sepConj_intro_left hrets (X86.Entails.refl _))))))
    (X86.sepExists_intro
      (fun r => ⌜SysvPreserved sysv6Cc rb0 r⌝ ∗ X86.regsOwn r ∗ X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗ (⌜readCallConvRets sysv6Cc r = [.int .w64 dst]⌝ ∗ PostRes))
      rb')

/-! ## 4. `memset` (`memsetAtom`, `compiler_rt.fastMemset`, 355 B) -/

private theorem memset_slice_eq {off len : Nat} {bs : List (BitVec 8)}
    (h : (memsetAtom.bytes.drop off).take len = bs) : (memsetAtom.bytes.drop off).take len = bs := h

private theorem bv64_add_sub_disp (dst : BitVec 64) {n k : Nat} (hk : k ≤ n) (hn : n < 2 ^ 64)
    (d : BitVec 64) (hd : BitVec.ofNat 64 k + d = 0#64) :
    dst + BitVec.ofNat 64 n + d = dst + BitVec.ofNat 64 (n - k) := by
  have hnk : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - k) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hnk, BitVec.add_assoc dst, BitVec.add_assoc, hd, BitVec.add_zero]

private theorem ms_sub_10e : (memsetAtom.bytes.drop 0x10e).take 6 = [0xf3#8, 0x0f#8, 0x7f#8, 0x44#8, 0x10#8, 0xf0#8] := by decide
private theorem ms_dec_10e : X86.decode [0xf3#8, 0x0f#8, 0x7f#8, 0x44#8, 0x10#8, 0xf0#8] =
    some (.sseMove128 .movdqu (.mem { base := some .rax, index := some (.rdx, .s1), disp := 0xfffffffffffffff0#64 }) (.xmm .xmm0), 6) := by decide
private theorem ms_sub_114 : (memsetAtom.bytes.drop 0x114).take 1 = [0x5d#8] := by decide
private theorem ms_sub_115 : (memsetAtom.bytes.drop 0x115).take 1 = [0xc3#8] := by decide

/-- Shared tail of `memset` (`n > 32`): 16-byte aligned `movdqa` tail loop (`0x100..0x10e`),
    final unaligned `movdqu [rax + n - 16], xmm0` (`0x10e`), `pop rbp` (`0x114`), `ret` (`0x115`). -/
private theorem memset_large_tail {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n done rem : Nat} {curBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64) (h355 : memsetAtom.bytes.length = 355)
    (hn33 : 33 ≤ n) (hn264 : n ≤ 2 ^ 64) (hlen : curBs.length = n)
    (hdoneBnd : done + 16 * rem ≤ n) (hcover : n - 16 ≤ done + 16 * rem)
    (hpre : curBs.take done = List.replicate done c)
    (halign : (dst.toNat + done) % 16 = 0)
    (hrax : rb.readReg64 .rax = dst) (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n)
    (hrcx : rem ≠ 0 → rb.readReg64 .rcx = dst + BitVec.ofNat 64 done)
    (hrsi : rem ≠ 0 → rb.readReg64 .rsi = BitVec.ofNat 64 (16 * rem))
    (hrdi : rem ≠ 0 → rb.readReg64 .rdi = 0#64) (hremLt : 16 * rem < 2 ^ 32)
    (hxmm : rb.readXmm .xmm0 = bcast16 c)
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .r12 = rb0.readReg64 .r12 ∧
      rb.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb.readReg64 .r14 = rb0.readReg64 .r14 ∧
      rb.readReg64 .r15 = rb0.readReg64 .r15)
    (hva : dst.toNat + n ≤ X86_USER_VA_LIMIT.toNat) :
    let post := fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb0.readReg64 .rsp) cap ∗
      (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))
    X86.Reaches cfg (base + BitVec.ofNat 64 (if rem = 0 then 0x10e else 0x100))
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8))
      post := by
  intro post
  -- Prove the 0x10e exit helper once, then prove the 0x100 loop by induction on `rem`!
  have hExit : ∀ (rbE : X86Regs) (bsE : List (BitVec 8)) (pE : Nat),
      bsE.length = n → n - 16 ≤ pE → bsE.take pE = List.replicate pE c →
      rbE.readReg64 .rax = dst → rbE.readReg64 .rdx = BitVec.ofNat 64 n →
      rbE.readXmm .xmm0 = bcast16 c → rbE.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 →
      rbE.rflags.df = rb0.rflags.df →
      (rbE.readReg64 .rbx = rb0.readReg64 .rbx ∧ rbE.readReg64 .r12 = rb0.readReg64 .r12 ∧
       rbE.readReg64 .r13 = rb0.readReg64 .r13 ∧ rbE.readReg64 .r14 = rb0.readReg64 .r14 ∧
       rbE.readReg64 .r15 = rb0.readReg64 .r15) →
      X86.Reaches cfg (base + BitVec.ofNat 64 0x10e)
        (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rbE ∗ X86.ptsTo dst .full bsE ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8))
        post := by
    intro rbE bsE pE hlenE hcovE hpreE hraxE hrdxE hxmmE hrspE hdfE hcsE
    -- 0x10e: movdqu [rax + rdx - 16], xmm0
    refine step_store_sse16 (off := 0x10e) (len := 6) (sub := [0xf3#8, 0x0f#8, 0x7f#8, 0x44#8, 0x10#8, 0xf0#8])
      (kind := .movdqu) (addr := { base := some .rax, index := some (.rdx, .s1), disp := 0xfffffffffffffff0#64 })
      (wOff := n - 16) hext (by rw [h355]; omega) h264
      ms_sub_10e (by decide) (by decide) ms_dec_10e (by omega) (by omega)
      (fun s hrb => by
        rw [evalAddr_sib1, (state_readReg64_eq hrb .rax).trans hraxE, (state_readReg64_eq hrb .rdx).trans hrdxE]
        exact bv64_add_sub_disp dst (by omega) (by have := X86_USER_VA_LIMIT.isLt; omega) _ (by decide))
      (fun h => by cases h) ?_
    rw [hxmmE, leBytes128_bcast16]
    have hdone : listOverwrite bsE (n - 16) (List.replicate 16 c) = List.replicate n c := by
      have hlen' : (listOverwrite bsE (n - 16) (List.replicate 16 c)).length = n := by
        rw [listOverwrite_length (by simp; omega), hlenE]
      have h1 := overwrite_replicate_prefix hpreE hcovE (by omega : (n - 16) + 16 ≤ bsE.length)
      have hmax : Nat.max pE (n - 16 + 16) = n := by
        have hpLe : pE ≤ n := by have := congrArg List.length hpreE; simp [hlenE] at this; omega
        simp only [Nat.max_def]; split <;> omega
      rw [hmax] at h1
      have h2 := List.take_length (l := listOverwrite bsE (n - 16) (List.replicate 16 c))
      rw [hlen'] at h2; exact h2.symm.trans h1
    rw [hdone]
    -- 0x114: pop rbp
    let rbP := (rbE.writeReg64 .rsp (rb0.readReg64 .rsp)).writeReg64 .rbp (rb0.readReg64 .rbp)
    have hpop : X86.Reaches cfg (base + BitVec.ofNat 64 0x114)
        (X86.codeAt (base + BitVec.ofNat 64 0x114) [0x5d#8] ∗
          (X86.regsOwn rbE ∗ X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp)))
        (fun pc' => ⌜pc' = base + BitVec.ofNat 64 0x115⌝ ∗
          (X86.regsOwn rbP ∗ X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp))) := by
      have h := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x114) (bs := [0x5d#8])
        (dst := .rbp) (rb := rbE) (q := .full) (v := rb0.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      dsimp only at h; rw [hrspE, BitVec.sub_add_cancel] at h
      have hpc : base + BitVec.ofNat 64 0x114 + BitVec.ofNat 64 [0x5d#8].length = base + BitVec.ofNat 64 0x115 := bv64_add_ofNat _ _ _
      rw [hpc] at h
      exact X86.Reaches.conseq (by sep_perm) (fun _ => by dsimp only [rbP]; sep_perm) h
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base memsetAtom.bytes ∗
        (X86.regsOwn rbE ∗ X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x114) (len := 1) (by rw [h355]; omega) h264 ms_sub_114)
      hpop ?_
    refine reclaim_pushed_slot (rsp := rb0.readReg64 .rsp) (v := rb0.readReg64 .rbp) hcap8 hcap264 (by sep_perm) ?_
    refine X86.Reaches.mono_pre (by sep_perm)
      (step_ret_finish (off := 0x115) (rb0 := rb0) (rb := rbP) hext (by rw [h355]; omega) h264 ms_sub_115
        (by simpa [rbP, readReg64_writeReg64_of_ne] using hraxE)
        (by simp [rbP, readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
        (by simpa [rbP, X86Regs.writeReg64] using hdfE)
        ⟨by simpa [rbP, readReg64_writeReg64_of_ne] using hcsE.1,
         by simp [rbP, readReg64_writeReg64_self],
         by simpa [rbP, readReg64_writeReg64_of_ne] using hcsE.2.1,
         by simpa [rbP, readReg64_writeReg64_of_ne] using hcsE.2.2.1,
         by simpa [rbP, readReg64_writeReg64_of_ne] using hcsE.2.2.2.1,
         by simpa [rbP, readReg64_writeReg64_of_ne] using hcsE.2.2.2.2⟩)
  by_cases hrem0 : rem = 0
  · subst hrem0; simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at hcover ⊢
    exact hExit rb curBs done hlen hcover hpre hrax hrdx hxmm hrsp hdf hcs
  · simp only [hrem0, ↓reduceIte]
    suffices hLoop : ∀ (k : Nat) (rbL : X86Regs) (bsL : List (BitVec 8)),
        1 ≤ k → k ≤ rem → bsL.length = n →
        bsL.take (done + 16 * (rem - k)) = List.replicate (done + 16 * (rem - k)) c →
        rbL.readReg64 .rax = dst → rbL.readReg64 .rdx = BitVec.ofNat 64 n →
        rbL.readReg64 .rcx = dst + BitVec.ofNat 64 done →
        rbL.readReg64 .rsi = BitVec.ofNat 64 (16 * rem) →
        rbL.readReg64 .rdi = BitVec.ofNat 64 (16 * (rem - k)) →
        rbL.readXmm .xmm0 = bcast16 c → rbL.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 →
        rbL.rflags.df = rb0.rflags.df → SavedRegs rb0 rbL →
        X86.Reaches cfg (base + BitVec.ofNat 64 0x100)
          (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rbL ∗ X86.ptsTo dst .full bsL ∗
            X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
            X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8))
          post by
      exact hLoop rem rb curBs (Nat.pos_of_ne_zero hrem0) (Nat.le_refl _) hlen
        (by simpa [Nat.sub_self] using hpre) hrax hrdx (hrcx hrem0) (hrsi hrem0) (by simpa [Nat.sub_self] using hrdi hrem0)
        hxmm hrsp hdf hcs
    intro k
    induction k with
    | zero => intro _ _ h1; omega
    | succ k ih =>
      intro rbL bsL _ hkLe hlenL hpreL hraxL hrdxL hrcxL hrsiL hrdiL hxmmL hrspL hdfL hcsL
      let offW := done + 16 * (rem - (k + 1))
      -- 0x100: movdqa [rcx + rdi], xmm0
      refine step_store_sse16 (off := 0x100) (len := 5) (sub := [0x66#8, 0x0f#8, 0x7f#8, 0x04#8, 0x39#8])
        (kind := .movdqa) (addr := { base := some .rcx, index := some (.rdi, .s1), disp := 0#64 })
        (wOff := offW) hext (by rw [h355]; omega) h264
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        (fun s hrb => by
          rw [evalAddr_sib1, (state_readReg64_eq hrb .rcx).trans hrcxL, (state_readReg64_eq hrb .rdi).trans hrdiL,
            BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add])
        (fun _ => by
          rw [bv64_align16_iff]
          have hsum : (dst + BitVec.ofNat 64 offW).toNat = dst.toNat + offW := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by have := X86_USER_VA_LIMIT.isLt; omega)]
          rw [hsum]; dsimp only [offW]; omega) ?_
      rw [hxmmL, leBytes128_bcast16]
      let bsNext := listOverwrite bsL offW (List.replicate 16 c)
      have hlenN : bsNext.length = n := by rw [listOverwrite_length (by simp; omega), hlenL]
      have hpreN : bsNext.take (done + 16 * (rem - k)) = List.replicate (done + 16 * (rem - k)) c := by
        have h1 := overwrite_replicate_prefix hpreL (Nat.le_refl _) (by omega : offW + 16 ≤ bsL.length)
        have hmax : Nat.max offW (offW + 16) = done + 16 * (rem - k) := by
          dsimp only [offW]; simp only [Nat.max_def]; split <;> omega
        rwa [hmax] at h1
      -- 0x105: add rdi, 16
      let rbA := (rbL.writeReg64 .rdi (BitVec.ofNat 64 (16 * (rem - k)))).setRFlags
        (computeAdd .Q64 (BitVec.ofNat 64 (16 * (rem - (k + 1)))) 16#64 false rbL.rflags.df).2
      have hAdd : X86.Reaches cfg (base + BitVec.ofNat 64 0x105)
          (X86.codeAt (base + BitVec.ofNat 64 0x105) [0x48#8, 0x83#8, 0xc7#8, 0x10#8] ∗ X86.regsOwn rbL)
          (fun pc' => ⌜pc' = base + BitVec.ofNat 64 0x109⌝ ∗ X86.regsOwn rbA) := by
        have h := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x105)
          (bs := [0x48#8, 0x83#8, 0xc7#8, 0x10#8]) (imm := 16#64) (r := .rdi) (rb := rbL)
          (hext _) (by decide) (by decide) (by decide)
        rw [hrdiL] at h
        have hsum : BitVec.ofNat 64 (16 * (rem - (k + 1))) + 16#64 = BitVec.ofNat 64 (16 * (rem - k)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1; omega
        rw [hsum] at h; simpa only [rbA, List.length_cons, List.length_nil, bv64_add_ofNat] using h
      refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x105) (len := 4) (by rw [h355]; omega) h264 (by decide))
        hAdd ?_
      -- 0x109: cmp rsi, rdi
      refine step_cmp64_reg (off := 0x109) (len := 3) (sub := [0x48#8, 0x39#8, 0xfe#8]) (lhs := .rsi) (rhs := .rdi)
        hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
      let rbC := rbA.setRFlags (computeSub .Q64 (rbA.readReg64 .rsi) (rbA.readReg64 .rdi) false rbA.rflags.df).2
      have hrsiA : rbA.readReg64 .rsi = BitVec.ofNat 64 (16 * rem) := by simpa [rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hrsiL
      have hrdiA : rbA.readReg64 .rdi = BitVec.ofNat 64 (16 * (rem - k)) := rfl
      have hneEq : (rbA.readReg64 .rsi == rbA.readReg64 .rdi) = decide (k = 0) := by
        rw [hrsiA, hrdiA]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [hk0, decide_false, beq_eq_false_iff_ne]
          intro heq
          have hnat := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at hnat
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
          omega
      have hzf : rbC.rflags.zf = decide (k = 0) := by
        dsimp only [rbC, computeSub, opSizeMask]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_allOnes]
        have hsub0 : (rbA.readReg64 .rsi - rbA.readReg64 .rdi == 0#64) = (rbA.readReg64 .rsi == rbA.readReg64 .rdi) := by
          cases h : (rbA.readReg64 .rsi == rbA.readReg64 .rdi)
          · simp only [beq_eq_false_iff_ne] at h ⊢
            intro heq; apply h
            rw [← BitVec.sub_add_cancel (rbA.readReg64 .rsi) (rbA.readReg64 .rdi), heq, BitVec.zero_add]
          · simp only [beq_iff_eq] at h ⊢; rw [h, BitVec.sub_self]
        simpa [X86Regs.setRFlags, hsub0] using hneEq
      have hJne := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x10c) (bs := [0x75#8, 0xf2#8])
        (cc := .ne) (disp := 0xfffffffffffffff2#64) (rb := rbC) (hext _) (by decide) (by decide) (by decide)
      refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x10c) (len := 2) (by rw [h355]; omega) h264 (by decide))
        hJne ?_
      have hcond : X86.evalCond .ne rbC.rflags = !decide (k = 0) := by simp [X86.evalCond, hzf]
      simp only [hcond]
      have hdfC : rbC.rflags.df = rb0.rflags.df := by
        dsimp only [rbC]; rw [setRFlags_rflags, computeSub_df]
        dsimp only [rbA]; rw [setRFlags_rflags, computeAdd_df]
        exact hdfL
      have hxmmC : rbC.readXmm .xmm0 = bcast16 c := by
        dsimp only [rbC]; rw [readXmm_setRFlags]
        dsimp only [rbA]; rw [readXmm_setRFlags, readXmm_writeReg64]
        exact hxmmL
      by_cases hk0 : k = 0
      · subst hk0
        have hpc : base + BitVec.ofNat 64 0x10c + BitVec.ofNat 64 2 = base + BitVec.ofNat 64 0x10e := bv64_add_ofNat _ _ _
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        rw [hpc]
        exact hExit rbC bsNext (done + 16 * rem) hlenN hcover
          (by simpa using hpreN)
          (by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hraxL)
          (by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hrdxL)
          hxmmC
          (by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hrspL) hdfC
          ⟨by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.1,
           by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.2.1,
           by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.2.2.1,
           by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.2.2.2.1,
           by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.2.2.2.2⟩
      · have hpc : base + BitVec.ofNat 64 0x10c + BitVec.ofNat 64 2 + 0xfffffffffffffff2#64 =
            base + BitVec.ofNat 64 0x100 := by
          rw [bv64_add_ofNat base 0x10c 2]
          exact bv64_add_sub_disp base (n := 0x10e) (k := 14) (by decide) (by decide) 0xfffffffffffffff2#64 (by decide)
        simp only [hk0, decide_false, Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil]
        rw [hpc]
        exact ih rbC bsNext (by omega) (by omega) hlenN hpreN
          (by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hraxL)
          (by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hrdxL)
          (by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hrcxL)
          (by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hrsiL)
          (by dsimp only [rbC]; rw [readReg64_setRFlags]; exact hrdiA)
          hxmmC
          (by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hrspL) hdfC
          ⟨by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.1,
           by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.2.1,
           by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.2.2.1,
           by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.2.2.2.1,
           by simpa [rbC, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hcsL.2.2.2.2⟩

private theorem overwrite_ends_replicate {bs : List (BitVec 8)} {n k : Nat} {c : BitVec 8}
    (hlen : bs.length = n) (hk1 : k ≤ n) (hk2 : n ≤ 2 * k) :
    listOverwrite (listOverwrite bs 0 (List.replicate k c)) (n - k) (List.replicate k c) =
      List.replicate n c := by
  have h1 : (listOverwrite bs 0 (List.replicate k c)).length = n := by
    rw [listOverwrite_length (by simp; omega), hlen]
  have hp1 : (listOverwrite bs 0 (List.replicate k c)).take k = List.replicate k c := by
    have h0 : bs.take 0 = List.replicate 0 c := rfl
    have := overwrite_replicate_prefix h0 (Nat.le_refl 0) (by omega : 0 + k ≤ bs.length)
    simp at this ⊢
  have h2 := overwrite_replicate_prefix hp1 (by omega : n - k ≤ k) (by rw [h1]; omega : (n - k) + k ≤ _)
  have hmax : Nat.max k (n - k + k) = n := by simp only [Nat.max_def]; split <;> omega
  rw [hmax] at h2
  have hlen2 : (listOverwrite (listOverwrite bs 0 (List.replicate k c)) (n - k) (List.replicate k c)).length = n := by
    rw [listOverwrite_length (by simp []; omega), h1]
  have htk := List.take_length (l := listOverwrite (listOverwrite bs 0 (List.replicate k c)) (n - k) (List.replicate k c))
  rw [hlen2] at htk; exact htk.symm.trans h2

/-- Entry at `0xf1` (`shl r8, 4; add rcx, r8; shl esi, 4; xor edi, edi; nop`) into `memset_large_tail`. -/
private theorem memset_at_0xf1 {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n lead done8 rem : Nat} {curBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64) (h355 : memsetAtom.bytes.length = 355)
    (hn33 : 33 ≤ n) (hn264 : n ≤ 2 ^ 64) (hlen : curBs.length = n)
    (hremPos : 1 ≤ rem) (hremLt8 : rem < 8)
    (hdoneBnd : lead + 16 * done8 + 16 * rem ≤ n) (hcover : n - 16 ≤ lead + 16 * done8 + 16 * rem)
    (hpre : curBs.take (lead + 16 * done8) = List.replicate (lead + 16 * done8) c)
    (halign : (dst.toNat + lead) % 16 = 0)
    (hrax : rb.readReg64 .rax = dst) (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n)
    (hrcx : rb.readReg64 .rcx = dst + BitVec.ofNat 64 lead)
    (hr8 : rb.readReg64 .r8 = BitVec.ofNat 64 done8)
    (hrsi : rb.readReg64 .rsi = BitVec.ofNat 64 rem)
    (hxmm : rb.readXmm .xmm0 = bcast16 c)
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : SavedRegs rb0 rb)
    (hva : dst.toNat + n ≤ X86_USER_VA_LIMIT.toNat) :
    let post := fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb0.readReg64 .rsp) cap ∗
      (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))
    X86.Reaches cfg (base + BitVec.ofNat 64 0xf1)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8))
      post := by
  intro post
  -- 0xf1: shl r8, 4
  refine step_shift_imm (off := 0xf1) (len := 4) (sub := [0x49#8, 0xc1#8, 0xe0#8, 0x04#8])
    (op := .shl) (sz := .Q64) (r := .r8) (sc := .imm 4#8) (k := 4) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr rfl) (Or.inr ⟨4#8, rfl, by decide⟩) (by decide) (by decide) (by decide)
    fun rb1 hag1 => ?_
  have hr8_1 : rb1.readReg64 .r8 = BitVec.ofNat 64 (16 * done8) := by
    rw [agreeExcept_readReg64 hag1 .r8]
    dsimp only [shiftVal]; rw [readReg64_writeReg64_self, hr8]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hlt : 16 * done8 < 2 ^ 64 := by have := X86_USER_VA_LIMIT.isLt; omega
    have hlt1 : done8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
  -- 0xf5: add rcx, r8
  refine step_addsub64_reg (off := 0xf5) (len := 3) (sub := [0x4c#8, 0x01#8, 0xc1#8])
    (op := .add) (dst := .rcx) (src := .r8) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) ?_
  dsimp only
  -- 0xf8: shl esi, 4
  refine step_shift_imm (off := 0xf8) (len := 3) (sub := [0xc1#8, 0xe6#8, 0x04#8])
    (op := .shl) (sz := .D32) (r := .rsi) (sc := .imm 4#8) (k := 4) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨4#8, rfl, by decide⟩) (by decide) (by decide) (by decide)
    fun rb3 hag3 => ?_
  -- 0xfb: xor edi, edi
  refine step_xor32_self (off := 0xfb) (len := 2) (sub := [0x31#8, 0xff#8]) (r := .rdi)
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb4 hag4 => ?_
  -- 0xfd: nop [rax]
  refine step_nop_atom (off := 0xfd) (len := 3) (sub := [0x0f#8, 0x1f#8, 0x00#8])
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
  have hrcx2 : rb4.readReg64 .rcx = dst + BitVec.ofNat 64 (lead + 16 * done8) := by
    rw [agreeExcept_readReg64 hag4 .rcx, readReg64_writeReg64_of_ne _ _ (by decide),
      agreeExcept_readReg64 hag3 .rcx, readReg64_writeReg64_of_ne _ _ (by decide),
      readReg64_setRFlags, readReg64_writeReg64_self]
    simp only [show (AluOp.add == AluOp.add) = true from rfl, ↓reduceIte]
    have hrcx1 : rb1.readReg64 .rcx = dst + BitVec.ofNat 64 lead := by
      rw [agreeExcept_readReg64 hag1 .rcx, readReg64_writeReg64_of_ne _ _ (by decide), hrcx]
    rw [hrcx1, hr8_1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrsi4 : rb4.readReg64 .rsi = BitVec.ofNat 64 (16 * rem) := by
    rw [agreeExcept_readReg64 hag4 .rsi, readReg64_writeReg64_of_ne _ _ (by decide),
      agreeExcept_readReg64 hag3 .rsi, readReg64_writeReg64_self]
    dsimp only [shiftVal]
    rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), agreeExcept_readReg64 hag1 .rsi,
      readReg64_writeReg64_of_ne _ _ (by decide), hrsi]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 rem) <<< 4)).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hrdi4 : rb4.readReg64 .rdi = 0#64 := by
    rw [agreeExcept_readReg64 hag4 .rdi, readReg64_writeReg64_self]
  have hkeep : ∀ r : Reg64, r ≠ .r8 → r ≠ .rcx → r ≠ .rsi → r ≠ .rdi → rb4.readReg64 r = rb.readReg64 r := by
    intro r h1 h2 h3 h4
    rw [agreeExcept_readReg64 hag4 r, readReg64_writeReg64_of_ne _ _ h4.symm,
      agreeExcept_readReg64 hag3 r, readReg64_writeReg64_of_ne _ _ h3.symm,
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm,
      agreeExcept_readReg64 hag1 r, readReg64_writeReg64_of_ne _ _ h1.symm]
  have hxmm4 : rb4.readXmm .xmm0 = bcast16 c := by
    rw [agreeExcept_readXmm hag4]
    change rb3.readXmm .xmm0 = _
    rw [agreeExcept_readXmm hag3]
    change rb1.readXmm .xmm0 = _
    rw [agreeExcept_readXmm hag1]; exact hxmm
  have hdf4 : rb4.rflags.df = rb0.rflags.df := by
    rw [agreeExcept_df hag4, writeReg64_rflags, agreeExcept_df hag3, writeReg64_rflags, setRFlags_rflags]
    simp only [show (AluOp.add == AluOp.add) = true from rfl, ↓reduceIte]
    rw [computeAdd_df, agreeExcept_df hag1, writeReg64_rflags]
    exact hdf
  have hne0 : rem ≠ 0 := by omega
  have htail := memset_large_tail (cfg := cfg) (base := base) (dst := dst) (retAddr := retAddr) (c := c)
    (rb0 := rb0) (rb := rb4) (cap := cap) (n := n) (done := lead + 16 * done8) (rem := rem) (curBs := curBs)
    hext h264 hcap8 hcap264 h355 hn33 hn264 hlen hdoneBnd hcover hpre (by omega)
    ((hkeep .rax (by decide) (by decide) (by decide) (by decide)).trans hrax)
    ((hkeep .rdx (by decide) (by decide) (by decide) (by decide)).trans hrdx)
    (fun _ => hrcx2) (fun _ => hrsi4) (fun _ => hrdi4) (by omega) hxmm4
    ((hkeep .rsp (by decide) (by decide) (by decide) (by decide)).trans hrsp) hdf4
    ⟨(hkeep .rbx (by decide) (by decide) (by decide) (by decide)).trans hcs.1,
     (hkeep .r12 (by decide) (by decide) (by decide) (by decide)).trans hcs.2.1,
     (hkeep .r13 (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.1,
     (hkeep .r14 (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.2.1,
     (hkeep .r15 (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.2.2⟩ hva
  simpa only [hne0, ↓reduceIte, List.length_cons, List.length_nil] using htail

/-- One aligned 16B `movdqa [r9 + disp], xmm0` step inside the 8x `memset` loop. -/
private theorem memset_8x_store {cfg : RunCfg} {base dst : BitVec 64} {c : BitVec 8}
    {rb : X86Regs} {off len wOff n : Nat} {sub : List (BitVec 8)} {disp : BitVec 64}
    {curBs : List (BitVec 8)} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ memsetAtom.bytes.length) (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (hsub : (memsetAtom.bytes.drop off).take len = sub)
    (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.sseMove128 .movdqa (.mem (baseDispAddr .r9 disp)) (.xmm .xmm0), sub.length))
    (hlen : curBs.length = n) (hn264 : n ≤ 2 ^ 64) (hbnd : wOff + 16 ≤ n)
    (hpre : curBs.take wOff = List.replicate wOff c)
    (hva : dst.toNat + n ≤ X86_USER_VA_LIMIT.toNat) (halign : (dst.toNat + wOff) % 16 = 0)
    (hr9 : rb.readReg64 .r9 + disp = dst + BitVec.ofNat 64 wOff)
    (hxmm : rb.readXmm .xmm0 = bcast16 c)
    (hk : ∀ bs' : List (BitVec 8), bs'.length = n → bs'.take (wOff + 16) = List.replicate (wOff + 16) c →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
        (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full bs' ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ F) post := by
  refine step_store_sse16 (kind := .movdqa) (addr := baseDispAddr .r9 disp) (wOff := wOff)
    hext hoff h264 hsub hpos hle15 hdec (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .r9, hr9])
    (fun _ => by
      rw [bv64_align16_iff]
      have hsum : (dst + BitVec.ofNat 64 wOff).toNat = dst.toNat + wOff := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by have := X86_USER_VA_LIMIT.isLt; omega)]
      rw [hsum]; exact halign) ?_
  rw [hxmm, leBytes128_bcast16]
  refine hk _ (by rw [listOverwrite_length (by simp; omega), hlen]) ?_
  have h1 := overwrite_replicate_prefix hpre (Nat.le_refl _) (by omega : wOff + 16 ≤ curBs.length)
  simpa [Nat.max_eq_right (Nat.le_add_right wOff 16)] using h1

/-- 8 consecutive aligned 16B `movdqa [r9 + disp], xmm0` stores (`0xb0..0xdf`) for 128 bytes. -/
private theorem memset_8x_body {cfg : RunCfg} {base dst : BitVec 64} {c : BitVec 8}
    {rb : X86Regs} {p n : Nat} {bsL : List (BitVec 8)} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h355 : memsetAtom.bytes.length = 355)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64) (hlenL : bsL.length = n) (hn264 : n ≤ 2 ^ 64)
    (hpBnd : p + 128 ≤ n) (hpreL : bsL.take p = List.replicate p c)
    (hva : dst.toNat + n ≤ X86_USER_VA_LIMIT.toNat) (halign : (dst.toNat + p) % 16 = 0)
    (hr9L : rb.readReg64 .r9 = dst + BitVec.ofNat 64 (p + 0x70)) (hxmmL : rb.readXmm .xmm0 = bcast16 c)
    (hk : ∀ bs8 : List (BitVec 8), bs8.length = n → bs8.take (p + 128) = List.replicate (p + 128) c →
      X86.Reaches cfg (base + BitVec.ofNat 64 0xdf)
        (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full bs8 ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0xb0)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full bsL ∗ F) post := by
  have hpLt : p + 0x70 < 2 ^ 64 := by have := X86_USER_VA_LIMIT.isLt; omega
  have hr9Disp : ∀ (d : Nat) (disp : BitVec 64), d ≤ 0x70 → BitVec.ofNat 64 (0x70 - d) + disp = 0#64 →
      rb.readReg64 .r9 + disp = dst + BitVec.ofNat 64 (p + d) := by
    intro d disp hd hdisp
    rw [hr9L]; have := bv64_add_sub_disp dst (n := p + 0x70) (k := 0x70 - d) (by omega) hpLt disp hdisp
    simpa [show p + 0x70 - (0x70 - d) = p + d by omega] using this
  refine memset_8x_store (off := 0xb0) (len := 6) (sub := [0x66#8, 0x41#8, 0x0f#8, 0x7f#8, 0x41#8, 0x90#8])
    (disp := 0xffffffffffffff90#64) (wOff := p) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) hlenL hn264 (by omega) hpreL hva halign
    (by simpa using hr9Disp 0 0xffffffffffffff90#64 (by omega) (by decide)) hxmmL fun bs1 hlen1 hpre1 => ?_
  refine memset_8x_store (off := 0xb6) (len := 6) (sub := [0x66#8, 0x41#8, 0x0f#8, 0x7f#8, 0x41#8, 0xa0#8])
    (disp := 0xffffffffffffffa0#64) (wOff := p + 16) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) hlen1 hn264 (by omega) hpre1 hva (by omega)
    (hr9Disp 16 0xffffffffffffffa0#64 (by omega) (by decide)) hxmmL fun bs2 hlen2 hpre2 => ?_
  refine memset_8x_store (off := 0xbc) (len := 6) (sub := [0x66#8, 0x41#8, 0x0f#8, 0x7f#8, 0x41#8, 0xb0#8])
    (disp := 0xffffffffffffffb0#64) (wOff := p + 32) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) hlen2 hn264 (by omega) hpre2 hva (by omega)
    (hr9Disp 32 0xffffffffffffffb0#64 (by omega) (by decide)) hxmmL fun bs3 hlen3 hpre3 => ?_
  refine memset_8x_store (off := 0xc2) (len := 6) (sub := [0x66#8, 0x41#8, 0x0f#8, 0x7f#8, 0x41#8, 0xc0#8])
    (disp := 0xffffffffffffffc0#64) (wOff := p + 48) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) hlen3 hn264 (by omega) hpre3 hva (by omega)
    (hr9Disp 48 0xffffffffffffffc0#64 (by omega) (by decide)) hxmmL fun bs4 hlen4 hpre4 => ?_
  refine memset_8x_store (off := 0xc8) (len := 6) (sub := [0x66#8, 0x41#8, 0x0f#8, 0x7f#8, 0x41#8, 0xd0#8])
    (disp := 0xffffffffffffffd0#64) (wOff := p + 64) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) hlen4 hn264 (by omega) hpre4 hva (by omega)
    (hr9Disp 64 0xffffffffffffffd0#64 (by omega) (by decide)) hxmmL fun bs5 hlen5 hpre5 => ?_
  refine memset_8x_store (off := 0xce) (len := 6) (sub := [0x66#8, 0x41#8, 0x0f#8, 0x7f#8, 0x41#8, 0xe0#8])
    (disp := 0xffffffffffffffe0#64) (wOff := p + 80) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) hlen5 hn264 (by omega) hpre5 hva (by omega)
    (hr9Disp 80 0xffffffffffffffe0#64 (by omega) (by decide)) hxmmL fun bs6 hlen6 hpre6 => ?_
  refine memset_8x_store (off := 0xd4) (len := 6) (sub := [0x66#8, 0x41#8, 0x0f#8, 0x7f#8, 0x41#8, 0xf0#8])
    (disp := 0xfffffffffffffff0#64) (wOff := p + 96) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) hlen6 hn264 (by omega) hpre6 hva (by omega)
    (hr9Disp 96 0xfffffffffffffff0#64 (by omega) (by decide)) hxmmL fun bs7 hlen7 hpre7 => ?_
  refine memset_8x_store (off := 0xda) (len := 5) (sub := [0x66#8, 0x41#8, 0x0f#8, 0x7f#8, 0x01#8])
    (disp := 0#64) (wOff := p + 112) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) hlen7 hn264 (by omega) hpre7 hva (by omega)
    (by rw [BitVec.add_zero, hr9L]) hxmmL fun bs8 hlen8 hpre8 => ?_
  exact hk bs8 hlen8 (by simpa [Nat.add_assoc] using hpre8)

/-- 8-way unrolled 128-byte aligned `movdqa` loop (`0xb0..0xef`) feeding into `0xf1` / `0x10e`. -/
private theorem memset_8x_loop {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n lead q8 rem : Nat} {curBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64) (h355 : memsetAtom.bytes.length = 355)
    (hn33 : 33 ≤ n) (hn264 : n ≤ 2 ^ 64) (hlen : curBs.length = n)
    (hq8Pos : 1 ≤ q8) (hremLt8 : rem < 8)
    (hdoneBnd : lead + 128 * q8 + 16 * rem ≤ n) (hcover : n - 16 ≤ lead + 128 * q8 + 16 * rem)
    (hpre : curBs.take lead = List.replicate lead c) (halign : (dst.toNat + lead) % 16 = 0)
    (hrax : rb.readReg64 .rax = dst) (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n)
    (hrcx : rb.readReg64 .rcx = dst + BitVec.ofNat 64 lead)
    (hrdi : rb.readReg64 .rdi = BitVec.ofNat 64 (8 * q8))
    (hrsi : rb.readReg64 .rsi = BitVec.ofNat 64 rem)
    (hr8 : rb.readReg64 .r8 = 0#64) (hr9 : rb.readReg64 .r9 = dst + BitVec.ofNat 64 (lead + 0x70))
    (hxmm : rb.readXmm .xmm0 = bcast16 c)
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : SavedRegs rb0 rb)
    (hva : dst.toNat + n ≤ X86_USER_VA_LIMIT.toNat) :
    let post := fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb0.readReg64 .rsp) cap ∗
      (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))
    X86.Reaches cfg (base + BitVec.ofNat 64 0xb0)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8))
      post := by
  intro post
  suffices hLoop : ∀ (k : Nat) (rbL : X86Regs) (bsL : List (BitVec 8)),
      1 ≤ k → k ≤ q8 → bsL.length = n →
      bsL.take (lead + 128 * (q8 - k)) = List.replicate (lead + 128 * (q8 - k)) c →
      rbL.readReg64 .rax = dst → rbL.readReg64 .rdx = BitVec.ofNat 64 n →
      rbL.readReg64 .rcx = dst + BitVec.ofNat 64 lead →
      rbL.readReg64 .rdi = BitVec.ofNat 64 (8 * q8) →
      rbL.readReg64 .rsi = BitVec.ofNat 64 rem →
      rbL.readReg64 .r8 = BitVec.ofNat 64 (8 * (q8 - k)) →
      rbL.readReg64 .r9 = dst + BitVec.ofNat 64 (lead + 128 * (q8 - k) + 0x70) →
      rbL.readXmm .xmm0 = bcast16 c → rbL.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 →
      rbL.rflags.df = rb0.rflags.df → SavedRegs rb0 rbL →
      X86.Reaches cfg (base + BitVec.ofNat 64 0xb0)
        (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rbL ∗ X86.ptsTo dst .full bsL ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8))
        post by
    exact hLoop q8 rb curBs hq8Pos (Nat.le_refl _) hlen (by simpa [Nat.sub_self] using hpre)
      hrax hrdx hrcx hrdi hrsi (by simpa [Nat.sub_self] using hr8) (by simpa [Nat.sub_self] using hr9)
      hxmm hrsp hdf hcs
  intro k
  induction k with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro rbL bsL _ hkLe hlenL hpreL hraxL hrdxL hrcxL hrdiL hrsiL hr8L hr9L hxmmL hrspL hdfL hcsL
    let p := lead + 128 * (q8 - (k + 1))
    refine memset_8x_body (p := p) hext h355 h264 hlenL hn264 (by dsimp [p]; omega) hpreL hva (by dsimp [p]; omega)
      hr9L hxmmL fun bs8 hlen8 hpre8 => ?_
    -- 0xdf: add r8, 8
    let rbA := (rbL.writeReg64 .r8 (BitVec.ofNat 64 (8 * (q8 - k)))).setRFlags
      (computeAdd .Q64 (BitVec.ofNat 64 (8 * (q8 - (k + 1)))) 8#64 false rbL.rflags.df).2
    have hAdd : X86.Reaches cfg (base + BitVec.ofNat 64 0xdf)
        (X86.codeAt (base + BitVec.ofNat 64 0xdf) [0x49#8, 0x83#8, 0xc0#8, 0x08#8] ∗ X86.regsOwn rbL)
        (fun pc' => ⌜pc' = base + BitVec.ofNat 64 0xe3⌝ ∗ X86.regsOwn rbA) := by
      have h := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0xdf)
        (bs := [0x49#8, 0x83#8, 0xc0#8, 0x08#8]) (imm := 8#64) (r := .r8) (rb := rbL)
        (hext _) (by decide) (by decide) (by decide)
      rw [hr8L, show BitVec.ofNat 64 (8 * (q8 - (k + 1))) + 8#64 = BitVec.ofNat 64 (8 * (q8 - k)) by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega] at h
      simpa only [rbA, List.length_cons, List.length_nil, bv64_add_ofNat] using h
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0xdf) (len := 4) (by rw [h355]; omega) h264 (by decide))
      hAdd ?_
    -- 0xe3: sub r9, -128 (= add r9, 128)
    let rbB := (rbA.writeReg64 .r9 (dst + BitVec.ofNat 64 (lead + 128 * (q8 - k) + 0x70))).setRFlags
      (computeSub .Q64 (rbA.readReg64 .r9) 0xffffffffffffff80#64 false rbA.rflags.df).2
    have hSub : X86.Reaches cfg (base + BitVec.ofNat 64 0xe3)
        (X86.codeAt (base + BitVec.ofNat 64 0xe3) [0x49#8, 0x83#8, 0xe9#8, 0x80#8] ∗ X86.regsOwn rbA)
        (fun pc' => ⌜pc' = base + BitVec.ofNat 64 0xe7⌝ ∗ X86.regsOwn rbB) := by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0xe3)
        (bs := [0x49#8, 0x83#8, 0xe9#8, 0x80#8]) (imm := 0xffffffffffffff80#64) (r := .r9) (rb := rbA)
        (hext _) (by decide) (by decide) (by decide)
      have hr9A : rbA.readReg64 .r9 = dst + BitVec.ofNat 64 (p + 0x70) := by
        simpa [rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hr9L
      have hr9Next : rbA.readReg64 .r9 - 0xffffffffffffff80#64 =
          dst + BitVec.ofNat 64 (lead + 128 * (q8 - k) + 0x70) := by
        rw [hr9A, BitVec.sub_eq_add_neg, show -(0xffffffffffffff80#64 : BitVec 64) = BitVec.ofNat 64 128 by decide,
          BitVec.add_assoc, ← BitVec.ofNat_add,
          show p + 0x70 + 128 = lead + 128 * (q8 - k) + 0x70 by dsimp [p]; omega]
      have hpcSub : base + BitVec.ofNat 64 0xe3 + BitVec.ofNat 64 [0x49#8, 0x83#8, 0xe9#8, 0x80#8].length =
          base + BitVec.ofNat 64 0xe7 := by
        change base + BitVec.ofNat 64 0xe3 + BitVec.ofNat 64 4 = _; exact bv64_add_ofNat base 0xe3 4
      rw [hr9Next, hpcSub] at h
      exact h
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0xe3) (len := 4) (by rw [h355]; omega) h264 (by decide))
      hSub ?_
    -- 0xe7: cmp rdi, r8
    refine step_cmp64_reg (off := 0xe7) (len := 3) (sub := [0x4c#8, 0x39#8, 0xc7#8]) (lhs := .rdi) (rhs := .r8)
      hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
    let rbC := rbB.setRFlags (computeSub .Q64 (rbB.readReg64 .rdi) (rbB.readReg64 .r8) false rbB.rflags.df).2
    have hrdiB : rbB.readReg64 .rdi = BitVec.ofNat 64 (8 * q8) := by
      simpa [rbB, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne] using hrdiL
    have hr8B : rbB.readReg64 .r8 = BitVec.ofNat 64 (8 * (q8 - k)) := by
      simp [rbB, rbA, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hzf : rbC.rflags.zf = decide (k = 0) := by
      have hneEq : (rbB.readReg64 .rdi == rbB.readReg64 .r8) = decide (k = 0) := by
        rw [hrdiB, hr8B]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [hk0, decide_false, beq_eq_false_iff_ne]
          intro heq; have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hnat
          have hlt1 : 8 * q8 < 2 ^ 64 := by have := X86_USER_VA_LIMIT.isLt; omega
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)] at hnat; omega
      dsimp only [rbC, computeSub, opSizeMask]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_allOnes]
      have hsub0 : (rbB.readReg64 .rdi - rbB.readReg64 .r8 == 0#64) = (rbB.readReg64 .rdi == rbB.readReg64 .r8) := by
        cases h : (rbB.readReg64 .rdi == rbB.readReg64 .r8)
        · simp only [beq_eq_false_iff_ne] at h ⊢; intro heq; apply h
          rw [← BitVec.sub_add_cancel (rbB.readReg64 .rdi) (rbB.readReg64 .r8), heq, BitVec.zero_add]
        · simp only [beq_iff_eq] at h ⊢; rw [h, BitVec.sub_self]
      simpa [X86Regs.setRFlags, hsub0] using hneEq
    -- 0xea: jne 0xb0 (-60 = 0xffffffffffffffc4)
    have hJne := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0xea) (bs := [0x75#8, 0xc4#8])
      (cc := .ne) (disp := 0xffffffffffffffc4#64) (rb := rbC) (hext _) (by decide) (by decide) (by decide)
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0xea) (len := 2) (by rw [h355]; omega) h264 (by decide))
      hJne ?_
    have hcond : X86.evalCond .ne rbC.rflags = !decide (k = 0) := by simp [X86.evalCond, hzf]
    simp only [hcond]
    have hkeepC : ∀ r : Reg64, r ≠ .r8 → r ≠ .r9 → rbC.readReg64 r = rbL.readReg64 r := by
      intro r h1 h2
      dsimp only [rbC, rbB, rbA]
      rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm,
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm]
    have hdfC : rbC.rflags.df = rb0.rflags.df := by
      dsimp only [rbC]; rw [setRFlags_rflags, computeSub_df]
      dsimp only [rbB]; rw [setRFlags_rflags, computeSub_df]
      dsimp only [rbA]; rw [setRFlags_rflags, computeAdd_df]
      exact hdfL
    have hxmmC : rbC.readXmm .xmm0 = bcast16 c := by
      dsimp only [rbC]; rw [readXmm_setRFlags]
      dsimp only [rbB]; rw [readXmm_setRFlags, readXmm_writeReg64]
      dsimp only [rbA]; rw [readXmm_setRFlags, readXmm_writeReg64]
      exact hxmmL
    by_cases hk0 : k = 0
    · subst hk0
      have hpc : base + BitVec.ofNat 64 0xea + BitVec.ofNat 64 2 = base + BitVec.ofNat 64 0xec := bv64_add_ofNat _ _ _
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      rw [hpc]
      -- 0xec: test rsi, rsi
      refine step_test64_self (off := 0xec) (len := 3) (sub := [0x48#8, 0x85#8, 0xf6#8]) (r := .rsi)
        hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rbT hagT => ?_
      have hrsiC : rbC.readReg64 .rsi = BitVec.ofNat 64 rem := (hkeepC .rsi (by decide) (by decide)).trans hrsiL
      have hzfT : rbT.rflags.zf = decide (rem = 0) := by
        have h1 := (hagT.2.2.1.2.2.2.1 rfl).symm
        rw [h1]; dsimp only [computeLogicFlags, X86Regs.setRFlags]; rw [hrsiC]
        by_cases hr0 : rem = 0
        · subst hr0; simp
        · simp only [hr0, decide_false, beq_eq_false_iff_ne]
          intro heq; unfold opSizeMask at heq; rw [bv64_and_allOnes] at heq
          have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)] at this; omega
      -- 0xef: je 0x10e (+0x1d)
      have hJe := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0xef) (bs := [0x74#8, 0x1d#8])
        (cc := .e) (disp := 0x1d#64) (rb := rbT) (hext _) (by decide) (by decide) (by decide)
      refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0xef) (len := 2) (by rw [h355]; omega) h264 (by decide))
        hJe ?_
      have hcondT : X86.evalCond .e rbT.rflags = decide (rem = 0) := by simp [X86.evalCond, hzfT]
      simp only [hcondT]
      have hkeepT : ∀ r : Reg64, r ≠ .r8 → r ≠ .r9 → rbT.readReg64 r = rbL.readReg64 r := by
        intro r h1 h2; rw [agreeExcept_readReg64 hagT r, readReg64_setRFlags]; exact hkeepC r h1 h2
      have hdfT : rbT.rflags.df = rb0.rflags.df := by
        rw [agreeExcept_df hagT, setRFlags_rflags, computeLogicFlags_df]; exact hdfC
      have hxmmT : rbT.readXmm .xmm0 = bcast16 c := by
        rw [agreeExcept_readXmm hagT, readXmm_setRFlags]; exact hxmmC
      have hpreDone : bs8.take (lead + 16 * (8 * q8)) = List.replicate (lead + 16 * (8 * q8)) c := by
        have hEq : p + 128 = lead + 16 * (8 * q8) := by dsimp [p]; omega
        rwa [hEq] at hpre8
      by_cases hr0 : rem = 0
      · subst hr0
        have hpcE : base + BitVec.ofNat 64 0xef + BitVec.ofNat 64 [0x74#8, 0x1d#8].length + 0x1d#64 =
            base + BitVec.ofNat 64 0x10e := by
          simp only [List.length_cons, List.length_nil]
          rw [bv64_add_ofNat base 0xef 2, bv64_add_ofNat]
        simp only [decide_true, ↓reduceIte]; rw [hpcE]
        have htail := memset_large_tail (cfg := cfg) (base := base) (dst := dst) (retAddr := retAddr) (c := c)
          (rb0 := rb0) (rb := rbT) (cap := cap) (n := n) (done := lead + 16 * (8 * q8)) (rem := 0) (curBs := bs8)
          hext h264 hcap8 hcap264 h355 hn33 hn264 hlen8 (by omega) (by omega) hpreDone (by omega)
          ((hkeepT .rax (by decide) (by decide)).trans hraxL)
          ((hkeepT .rdx (by decide) (by decide)).trans hrdxL)
          (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
          (by decide) hxmmT
          ((hkeepT .rsp (by decide) (by decide)).trans hrspL) hdfT
          ⟨(hkeepT .rbx (by decide) (by decide)).trans hcsL.1,
           (hkeepT .r12 (by decide) (by decide)).trans hcsL.2.1,
           (hkeepT .r13 (by decide) (by decide)).trans hcsL.2.2.1,
           (hkeepT .r14 (by decide) (by decide)).trans hcsL.2.2.2.1,
           (hkeepT .r15 (by decide) (by decide)).trans hcsL.2.2.2.2⟩ hva
        simpa only [↓reduceIte] using htail
      · have hpcF : base + BitVec.ofNat 64 0xef + BitVec.ofNat 64 [0x74#8, 0x1d#8].length =
            base + BitVec.ofNat 64 0xf1 := bv64_add_ofNat _ _ _
        simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hpcF]
        exact memset_at_0xf1 hext h264 hcap8 hcap264 h355 hn33 hn264 hlen8 (by omega) hremLt8
          (by omega) (by omega) hpreDone halign
          ((hkeepT .rax (by decide) (by decide)).trans hraxL)
          ((hkeepT .rdx (by decide) (by decide)).trans hrdxL)
          ((hkeepT .rcx (by decide) (by decide)).trans hrcxL)
          (by rw [agreeExcept_readReg64 hagT .r8, readReg64_setRFlags]; dsimp only [rbC]; rw [readReg64_setRFlags]; exact hr8B)
          ((hkeepT .rsi (by decide) (by decide)).trans hrsiL) hxmmT
          ((hkeepT .rsp (by decide) (by decide)).trans hrspL) hdfT
          ⟨(hkeepT .rbx (by decide) (by decide)).trans hcsL.1,
           (hkeepT .r12 (by decide) (by decide)).trans hcsL.2.1,
           (hkeepT .r13 (by decide) (by decide)).trans hcsL.2.2.1,
           (hkeepT .r14 (by decide) (by decide)).trans hcsL.2.2.2.1,
           (hkeepT .r15 (by decide) (by decide)).trans hcsL.2.2.2.2⟩ hva
    · have hpc : base + BitVec.ofNat 64 0xea + BitVec.ofNat 64 2 + 0xffffffffffffffc4#64 =
          base + BitVec.ofNat 64 0xb0 := by
        rw [bv64_add_ofNat base 0xea 2]
        exact bv64_add_sub_disp base (n := 0xec) (k := 0x3c) (by decide) (by decide) 0xffffffffffffffc4#64 (by decide)
      simp only [hk0, decide_false, Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil]; rw [hpc]
      have hpreNext : bs8.take (lead + 128 * (q8 - k)) = List.replicate (lead + 128 * (q8 - k)) c := by
        have hEq : p + 128 = lead + 128 * (q8 - k) := by dsimp [p]; omega
        rwa [hEq] at hpre8
      exact ih rbC bs8 (by omega) (by omega) hlen8 hpreNext
        ((hkeepC .rax (by decide) (by decide)).trans hraxL)
        ((hkeepC .rdx (by decide) (by decide)).trans hrdxL)
        ((hkeepC .rcx (by decide) (by decide)).trans hrcxL)
        ((hkeepC .rdi (by decide) (by decide)).trans hrdiL)
        ((hkeepC .rsi (by decide) (by decide)).trans hrsiL)
        (by dsimp only [rbC]; rw [readReg64_setRFlags]; exact hr8B)
        (by dsimp only [rbC, rbB]; rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_self])
        hxmmC ((hkeepC .rsp (by decide) (by decide)).trans hrspL) hdfC
        ⟨(hkeepC .rbx (by decide) (by decide)).trans hcsL.1,
         (hkeepC .r12 (by decide) (by decide)).trans hcsL.2.1,
         (hkeepC .r13 (by decide) (by decide)).trans hcsL.2.2.1,
         (hkeepC .r14 (by decide) (by decide)).trans hcsL.2.2.2.1,
         (hkeepC .r15 (by decide) (by decide)).trans hcsL.2.2.2.2⟩

private theorem step_movabs {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {dst : Reg64} {imm : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub) (hpos : 1 ≤ sub.length) (hle15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.movabs dst imm, sub.length))
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + sub.length))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeReg64 dst imm) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post :=
  step_det hext hoff h264 hsub hpos hle15 hdec (fun s hrun hrip hrb => by
    subst hrb; dsimp only [execInstPure, execInstWithSvc, EvalResult.pure]
    rw [hrip, bv64_add_ofNat]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk

/-- Two overlapping scalar stores at `[rax]` and `[rax + rdx - k]` followed by `ret` (`1..16` bytes). -/
private theorem memset_two_scalar_ret {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n k off0 len0 off1 len1 offR : Nat} {sub0 sub1 : List (BitVec 8)}
    {sz : OpSize} {src : Operand} {disp : BitVec 64} {val : BitVec 64} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64) (h355 : memsetAtom.bytes.length = 355)
    (hlen : oldBs.length = n) (hk1 : k ≤ n) (hk2 : n ≤ 2 * k) (hnLt : n < 2 ^ 64)
    (hszBytes : sz.bytes = k) (hdisp : BitVec.ofNat 64 k + disp = 0#64)
    (ho0 : off0 + len0 = off1) (ho1 : off1 + len1 = offR) (hoR : offR + 1 ≤ 355)
    (hs0 : (memsetAtom.bytes.drop off0).take len0 = sub0) (hl0 : sub0.length = len0) (hp0 : 1 ≤ sub0.length) (h15_0 : sub0.length ≤ 15)
    (hd0 : X86.decode sub0 = some (.mov sz (.mem (baseDispAddr .rax 0#64)) src, sub0.length))
    (hs1 : (memsetAtom.bytes.drop off1).take len1 = sub1) (hl1 : sub1.length = len1) (hp1 : 1 ≤ sub1.length) (h15_1 : sub1.length ≤ 15)
    (hd1 : X86.decode sub1 = some (.mov sz (.mem { base := some .rax, index := some (.rdx, .s1), disp := disp }) src, sub1.length))
    (hsR : (memsetAtom.bytes.drop offR).take 1 = [0xc3#8])
    (hrax : rb.readReg64 .rax = dst) (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n)
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp) (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15)
    (hval : ∀ s : X86.State, X86Regs.ofState s = rb → X86.readOperand s sz src sub0.length = .ok val)
    (hval1 : ∀ s : X86.State, X86Regs.ofState s = rb → X86.readOperand s sz src sub1.length = .ok val)
    (hmem : ∀ (m : X86.Memory) (a : BitVec 64), m.canWrite a sz.bytes = true →
      X86.writeOpSize m sz a val = some (m.writeBytes a (List.replicate k c))) :
    let post := fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb0.readReg64 .rsp) cap ∗
      (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))
    X86.Reaches cfg (base + BitVec.ofNat 64 off0)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      post := by
  intro post
  refine step_store_scalar (off := off0) (len := len0) (sub := sub0) (sz := sz)
    (addr := baseDispAddr .rax 0#64) (src := src) (wOff := 0) (rep := List.replicate k c) (val := val)
    hext (by rw [h355]; omega) h264 hs0 hp0 h15_0 hd0 (by simp [hszBytes])
    (by rw [hlen, hszBytes]; omega) (by rw [hlen]; omega)
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rax, hrax]) hval (fun m h => hmem m _ h) ?_
  rw [hl0, ho0]
  refine step_store_scalar (off := off1) (len := len1) (sub := sub1) (sz := sz)
    (addr := { base := some .rax, index := some (.rdx, .s1), disp := disp }) (src := src)
    (wOff := n - k) (rep := List.replicate k c) (val := val)
    hext (by rw [h355]; omega) h264 hs1 hp1 h15_1 hd1 (by simp [hszBytes])
    (by rw [listOverwrite_length (by simp [hlen]; omega), hlen, hszBytes]; omega)
    (by rw [listOverwrite_length (by simp [hlen]; omega), hlen]; omega)
    (fun s hrb => by
      rw [evalAddr_sib1, state_readReg64_eq hrb .rax, state_readReg64_eq hrb .rdx, hrax, hrdx]
      exact bv64_add_sub_disp dst hk1 hnLt disp hdisp) hval1 (fun m h => hmem m _ h) ?_
  rw [hl1, ho1, overwrite_ends_replicate hlen hk1 hk2]
  exact X86.Reaches.mono_pre (by sep_perm) (step_ret_finish (off := offR) (rb0 := rb0) (rb := rb) hext
    (by rw [h355]; omega) h264 hsR hrax hrsp hdf hcs)

private theorem memset_cmp_jb {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rbIn : X86Regs} {cap n k offC offJ offNext : Nat} {subC subJ : List (BitVec 8)}
    {disp : BitVec 64} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64) (h355 : memsetAtom.bytes.length = 355)
    (hnLt : n < 2 ^ 64) (hkLt : k < 2 ^ 64)
    (hCJ : offC + subC.length = offJ) (hJN : offJ + subJ.length = offNext) (hN355 : offNext ≤ 355)
    (hsubC : (memsetAtom.bytes.drop offC).take subC.length = subC) (hposC : 1 ≤ subC.length) (hleC : subC.length ≤ 15)
    (hdecC : X86.decode subC = some (.alu .cmp .Q64 (.reg .rdx) (.imm (BitVec.ofNat 64 k)), subC.length))
    (hsubJ : (memsetAtom.bytes.drop offJ).take subJ.length = subJ) (hposJ : 1 ≤ subJ.length) (hleJ : subJ.length ≤ 15)
    (hdecJ : X86.decode subJ = some (.jccRel .b disp, subJ.length))
    (hrdxI : rbIn.readReg64 .rdx = BitVec.ofNat 64 n)
    (hk : ∀ rbOut : X86Regs, (∀ r, rbOut.readReg64 r = rbIn.readReg64 r) → rbOut.rflags.df = rbIn.rflags.df →
      X86.Reaches cfg (if n < k then base + BitVec.ofNat 64 offNext + disp else base + BitVec.ofNat 64 offNext)
        (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rbOut ∗ X86.ptsTo dst .full oldBs ∗
          X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗
          (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c)))) :
    X86.Reaches cfg (base + BitVec.ofNat 64 offC)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rbIn ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))) := by
  have hC := step_cmp_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 offC) (bs := subC)
    (r := .rdx) (imm := BitVec.ofNat 64 k) (rb := rbIn) (hext _) hposC hleC hdecC
  rw [show base + BitVec.ofNat 64 offC + BitVec.ofNat 64 subC.length = base + BitVec.ofNat 64 offJ by rw [bv64_add_ofNat, hCJ]] at hC
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := offC) (len := subC.length) (by rw [h355]; omega) h264 hsubC) hC ?_
  let rbOut := rbIn.setRFlags (computeSub .Q64 (rbIn.readReg64 .rdx) (BitVec.ofNat 64 k) false rbIn.rflags.df).2
  have hJ := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 offJ) (bs := subJ)
    (cc := .b) (disp := disp) (rb := rbOut) (hext _) hposJ hleJ hdecJ
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := offJ) (len := subJ.length) (by rw [h355]; omega) h264 hsubJ) hJ ?_
  have hcond : X86.evalCond .b rbOut.rflags = decide (n < k) := by
    dsimp only [rbOut, X86Regs.setRFlags]; rw [evalCond_jb_subFlags, hrdxI]
    simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt, Nat.mod_eq_of_lt hkLt]
  have hpcN : base + BitVec.ofNat 64 offJ + BitVec.ofNat 64 subJ.length = base + BitVec.ofNat 64 offNext := by
    rw [bv64_add_ofNat, hJN]
  simp only [hcond, hpcN]
  have hres := hk rbOut (fun _ => rfl) (by dsimp only [rbOut]; rw [setRFlags_rflags, computeSub_df])
  by_cases hlt : n < k <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hres ⊢ <;> exact hres

private theorem memset_3_4 {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n : Nat} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (h355 : memsetAtom.bytes.length = 355) (hlen : oldBs.length = n) (h3 : 3 ≤ n) (h4 : n ≤ 4)
    (hrax : rb.readReg64 .rax = dst) (hrsi : (rb.readReg64 .rsi).truncate 8 = c)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x11c)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))) := by
  refine step_movzx_r32_r8 (off := 0x11c) (len := 4) (sub := [0x40#8, 0x0f#8, 0xb6#8, 0xce#8])
    (dst := .rcx) (src := .sil) (v := c) hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide)
    (by decide) hrsi ?_
  refine step_shift_imm (off := 0x120) (len := 3) (sub := [0xc1#8, 0xe6#8, 0x08#8])
    (op := .shl) (sz := .D32) (r := .rsi) (sc := .imm 8#8) (k := 8) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨8#8, rfl, by decide⟩) (by decide) (by decide) (by decide)
    fun rb4 hag4 => ?_
  refine step_or32_reg (off := 0x123) (len := 2) (sub := [0x09#8, 0xce#8]) (dst := .rsi) (src := .rcx)
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb5 hag5 => ?_
  have hsi5 : (rb5.readReg64 .rsi).truncate 16 = (c ++ c) := by
    rw [agreeExcept_readReg64 hag5 .rsi, readReg64_setRFlags, readReg64_writeReg64_self,
      agreeExcept_readReg64 hag4 .rsi, readReg64_writeReg64_self,
      agreeExcept_readReg64 hag4 .rcx, readReg64_writeReg64_of_ne _ _ (by decide),
      readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_self]
    dsimp only [shiftVal]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc : ∀ j < 8, (rb.readReg64 .rsi).getLsbD j = c.getLsbD j := by
      intro j hj; rw [← hrsi]; change _ = (BitVec.setWidth 8 _).getLsbD j; simp [hj]
    change (BitVec.setWidth 16 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (rb.readReg64 .rsi) <<< 8)) |||
       BitVec.setWidth 32 (BitVec.setWidth 64 c)))).getLsbD i = (c ++ c).getLsbD i
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
      hi, Nat.lt_trans hi (by decide : 16 < 32), Nat.lt_trans hi (by decide : 16 < 64), decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, show 8 ≤ i by omega, show i - 8 < 32 by omega, hc (i - 8) (by omega)]
  have hk5 : ∀ r, r ≠ .rcx → r ≠ .rsi → rb5.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    rw [agreeExcept_readReg64 hag5 r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm,
      agreeExcept_readReg64 hag4 r, readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_writeReg64_of_ne _ _ h1.symm]
  have hread5 : ∀ s : X86.State, X86Regs.ofState s = rb5 →
      X86.readOperand s .W16 (.reg .rsi) 3 = .ok ((c ++ c).zeroExtend 64) := fun s hrb => by
    dsimp only [readOperand, CpuState.readRegSize, CpuState.readReg16]
    change Except.ok (BitVec.zeroExtend 64 (BitVec.truncate 16 (s.readReg64 .rsi))) = _
    rw [state_readReg64_eq hrb .rsi, hsi5]
  have hread5b : ∀ s : X86.State, X86Regs.ofState s = rb5 →
      X86.readOperand s .W16 (.reg .rsi) 5 = .ok ((c ++ c).zeroExtend 64) := hread5
  exact memset_two_scalar_ret (k := 2) (off0 := 0x125) (len0 := 3) (off1 := 0x128) (len1 := 5) (offR := 0x12d)
    (sub0 := [0x66#8, 0x89#8, 0x30#8]) (sub1 := [0x66#8, 0x89#8, 0x74#8, 0x10#8, 0xfe#8])
    (sz := .W16) (src := .reg .rsi) (disp := 0xfffffffffffffffe#64) (val := (c ++ c).zeroExtend 64)
    hext h264 h355 hlen (by omega) (by omega) (by omega) rfl (by decide) rfl rfl (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    ((hk5 .rax (by decide) (by decide)).trans hrax) ((hk5 .rdx (by decide) (by decide)).trans hrdx)
    ((hk5 .rsp (by decide) (by decide)).trans hrsp)
    (by rw [agreeExcept_df hag5, setRFlags_rflags, computeLogicFlags_df,
            agreeExcept_df hag4, writeReg64_rflags, writeReg64_rflags]; exact hdf)
    ⟨(hk5 .rbx (by decide) (by decide)).trans hcs.1, (hk5 .rbp (by decide) (by decide)).trans hcs.2.1,
     (hk5 .r12 (by decide) (by decide)).trans hcs.2.2.1, (hk5 .r13 (by decide) (by decide)).trans hcs.2.2.2.1,
     (hk5 .r14 (by decide) (by decide)).trans hcs.2.2.2.2.1, (hk5 .r15 (by decide) (by decide)).trans hcs.2.2.2.2.2⟩
    hread5 hread5b (fun m a hcw => by
      dsimp only [writeOpSize]; rw [hcw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write16_eq_writeBytes]
      have htr16 : ((c ++ c).zeroExtend 64).truncate 16 = c ++ c := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 16 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi]
      rw [htr16, leBytes16_bcast2]; rfl)

private theorem decode_imul3_rcx_01010101 :
    X86.decode [0x69#8, 0xc9#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8] =
      some (.imul3 .D32 .rcx (.reg .rcx) 0x01010101#64, 6) := by
  have h : ∀ b0 b1 b2 b3 : BitVec 8,
      X86.decode [0x69#8, 0xc9#8, b0, b1, b2, b3] =
        some (.imul3 .D32 .rcx (.reg .rcx) ((b3 ++ b2 ++ b1 ++ b0).signExtend 64), 6) := fun _ _ _ _ => rfl
  rw [h]
  have hv : (0x01#8 ++ 0x01#8 ++ 0x01#8 ++ 0x01#8 : BitVec 32).signExtend 64 = 0x01010101#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [show ((0x01#8 ++ 0x01#8 ++ 0x01#8 ++ 0x01#8 : BitVec 32).signExtend 64).toNat =
        ((BitVec.ofInt 64 (0x01#8 ++ 0x01#8 ++ 0x01#8 ++ 0x01#8 : BitVec 32).toInt)).toNat from rfl,
      BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond, bv_append_toNat, bv_append_toNat, bv_append_toNat]
    have h1 : (0x01#8 : BitVec 8).toNat = 1 := rfl
    have h2 : (0x01010101#64 : BitVec 64).toNat = 0x01010101 := rfl
    rw [h1, h2]; omega
  rw [hv]

private theorem trunc32_01010101 : (0x01010101#64 : BitVec 64).truncate 32 = 0x01010101#32 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 32 0x01010101#64).toNat = (0x01010101#32).toNat
  rw [BitVec.toNat_setWidth]
  have h1 : (0x01010101#64).toNat = 0x01010101 := rfl
  have h2 : (0x01010101#32).toNat = 0x01010101 := rfl
  rw [h1, h2]

private theorem trunc32_zext64_8 (c : BitVec 8) : (c.zeroExtend 64).truncate 32 = c.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 c)).getLsbD i = _; simp [hi]

private theorem memset_5_8_stores {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb4 : X86Regs} {cap n : Nat} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (h355 : memsetAtom.bytes.length = 355) (hlen : oldBs.length = n) (h5 : 5 ≤ n) (h8 : n ≤ 8)
    (hcx4 : rb4.readReg64 .rcx = (bcast4 c).zeroExtend 64)
    (hrax : rb4.readReg64 .rax = dst) (hrdx : rb4.readReg64 .rdx = BitVec.ofNat 64 n)
    (hrsp : rb4.readReg64 .rsp = rb0.readReg64 .rsp) (hdf : rb4.rflags.df = rb0.rflags.df)
    (hcs : rb4.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb4.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb4.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb4.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb4.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb4.readReg64 .r15 = rb0.readReg64 .r15) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x138)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb4 ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))) := by
  have htr4 : ((bcast4 c).zeroExtend 64).truncate 32 = bcast4 c := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi]
  have hread4 : ∀ s : X86.State, X86Regs.ofState s = rb4 →
      X86.readOperand s .D32 (.reg .rcx) 2 = .ok ((bcast4 c).zeroExtend 64) := fun s hrb => by
    dsimp only [readOperand, CpuState.readRegSize, CpuState.readReg32]
    change Except.ok (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.readReg64 .rcx))) = _
    rw [state_readReg64_eq hrb .rcx, hcx4, htr4]
  have hread4b : ∀ s : X86.State, X86Regs.ofState s = rb4 →
      X86.readOperand s .D32 (.reg .rcx) 4 = .ok ((bcast4 c).zeroExtend 64) := hread4
  exact memset_two_scalar_ret (k := 4) (off0 := 0x138) (len0 := 2) (off1 := 0x13a) (len1 := 4) (offR := 0x13e)
    (sub0 := [0x89#8, 0x08#8]) (sub1 := [0x89#8, 0x4c#8, 0x10#8, 0xfc#8])
    (sz := .D32) (src := .reg .rcx) (disp := 0xfffffffffffffffc#64) (val := (bcast4 c).zeroExtend 64)
    hext h264 h355 hlen (by omega) (by omega) (by omega) rfl (by decide) rfl rfl (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    hrax hrdx hrsp hdf hcs hread4 hread4b (fun m a hcw => by
      dsimp only [writeOpSize]; rw [hcw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htr4, mem_write32_eq_writeBytes, leBytes32_bcast4])

private theorem memset_5_8 {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n : Nat} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (h355 : memsetAtom.bytes.length = 355) (hlen : oldBs.length = n) (h5 : 5 ≤ n) (h8 : n ≤ 8)
    (hrax : rb.readReg64 .rax = dst) (hrsi : (rb.readReg64 .rsi).truncate 8 = c)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x12e)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))) := by
  refine step_movzx_r32_r8 (off := 0x12e) (len := 4) (sub := [0x40#8, 0x0f#8, 0xb6#8, 0xce#8])
    (dst := .rcx) (src := .sil) (v := c) hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide)
    (by decide) hrsi ?_
  refine step_imul3_d32 (off := 0x132) (len := 6) (sub := [0x69#8, 0xc9#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8])
    (dst := .rcx) (src := .rcx) (imm := 0x01010101#64) (v32 := bcast4 c) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) decode_imul3_rcx_01010101
    (by rw [readReg64_writeReg64_self, trunc32_zext64_8, trunc32_01010101, bcast4_eq_mul]) fun rb4 hag4 => ?_
  have hcx4 : rb4.readReg64 .rcx = (bcast4 c).zeroExtend 64 := by
    rw [agreeExcept_readReg64 hag4 .rcx, readReg64_writeReg64_self]
  have hk4 : ∀ r, r ≠ .rcx → rb4.readReg64 r = rb.readReg64 r := fun r h1 => by
    rw [agreeExcept_readReg64 hag4 r, readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h1.symm]
  exact memset_5_8_stores hext h264 h355 hlen h5 h8 hcx4
    ((hk4 .rax (by decide)).trans hrax) ((hk4 .rdx (by decide)).trans hrdx)
    ((hk4 .rsp (by decide)).trans hrsp) ((agreeExcept_df hag4).trans hdf)
    ⟨(hk4 .rbx (by decide)).trans hcs.1, (hk4 .rbp (by decide)).trans hcs.2.1,
     (hk4 .r12 (by decide)).trans hcs.2.2.1, (hk4 .r13 (by decide)).trans hcs.2.2.2.1,
     (hk4 .r14 (by decide)).trans hcs.2.2.2.2.1, (hk4 .r15 (by decide)).trans hcs.2.2.2.2.2⟩

private theorem memset_9_16 {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n : Nat} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (h355 : memsetAtom.bytes.length = 355) (hlen : oldBs.length = n) (h9 : 9 ≤ n) (h16 : n ≤ 16)
    (hrax : rb.readReg64 .rax = dst) (hrsi : (rb.readReg64 .rsi).truncate 8 = c)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x148)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))) := by
  refine step_movzx_r32_r8 (off := 0x148) (len := 4) (sub := [0x40#8, 0x0f#8, 0xb6#8, 0xce#8])
    (dst := .rcx) (src := .sil) (v := c) hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide)
    (by decide) hrsi ?_
  refine step_movabs (off := 0x14c) (len := 10) (sub := [0x48#8, 0xbe#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8])
    (dst := .rsi) (imm := 0x0101010101010101#64) hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
  refine step_imul2_q64 (off := 0x156) (len := 4) (sub := [0x48#8, 0x0f#8, 0xaf#8, 0xf1#8]) (dst := .rsi) (src := .rcx)
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb5 hag5 => ?_
  have hsi5 : rb5.readReg64 .rsi = bcast8 c := by
    rw [agreeExcept_readReg64 hag5 .rsi, readReg64_writeReg64_self, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_self]
    exact bcast8_eq_mul c
  have hk5 : ∀ r, r ≠ .rcx → r ≠ .rsi → rb5.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    rw [agreeExcept_readReg64 hag5 r, readReg64_writeReg64_of_ne _ _ h2.symm,
      readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_writeReg64_of_ne _ _ h1.symm]
  have hread5 : ∀ s : X86.State, X86Regs.ofState s = rb5 →
      X86.readOperand s .Q64 (.reg .rsi) 3 = .ok (bcast8 c) := fun s hrb => by
    dsimp only [readOperand, CpuState.readRegSize]; rw [state_readReg64_eq hrb .rsi, hsi5]
  have hread5b : ∀ s : X86.State, X86Regs.ofState s = rb5 →
      X86.readOperand s .Q64 (.reg .rsi) 5 = .ok (bcast8 c) := hread5
  exact memset_two_scalar_ret (k := 8) (off0 := 0x15a) (len0 := 3) (off1 := 0x15d) (len1 := 5) (offR := 0x162)
    (sub0 := [0x48#8, 0x89#8, 0x30#8]) (sub1 := [0x48#8, 0x89#8, 0x74#8, 0x10#8, 0xf8#8])
    (sz := .Q64) (src := .reg .rsi) (disp := 0xfffffffffffffff8#64) (val := bcast8 c)
    hext h264 h355 hlen (by omega) (by omega) (by omega) rfl (by decide) rfl rfl (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    ((hk5 .rax (by decide) (by decide)).trans hrax) ((hk5 .rdx (by decide) (by decide)).trans hrdx)
    ((hk5 .rsp (by decide) (by decide)).trans hrsp) ((agreeExcept_df hag5).trans hdf)
    ⟨(hk5 .rbx (by decide) (by decide)).trans hcs.1, (hk5 .rbp (by decide) (by decide)).trans hcs.2.1,
     (hk5 .r12 (by decide) (by decide)).trans hcs.2.2.1, (hk5 .r13 (by decide) (by decide)).trans hcs.2.2.2.1,
     (hk5 .r14 (by decide) (by decide)).trans hcs.2.2.2.2.1, (hk5 .r15 (by decide) (by decide)).trans hcs.2.2.2.2.2⟩
    hread5 hread5b (fun m a hcw => by
      dsimp only [writeOpSize]; rw [hcw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write64_eq_writeBytes, leBytes64_bcast8])

private theorem memset_17_32 {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n : Nat} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memsetAtom.bytes.length ≤ 2 ^ 64)
    (h355 : memsetAtom.bytes.length = 355) (hlen : oldBs.length = n) (h17 : 17 ≤ n) (h32 : n ≤ 32)
    (hrax : rb.readReg64 .rax = dst) (hrsi : (rb.readReg64 .rsi).truncate 8 = c)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x7f)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))) := by
  refine step_memset_bcast16 (off := 0x7f) (c := c) hext (by rw [h355]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) hrsi h264 ?_
  let rb5 := (rb.writeReg64 .rcx (c.zeroExtend 64)).writeXmm .xmm0 (bcast16 c)
  have hk5 : ∀ r, r ≠ .rcx → rb5.readReg64 r = rb.readReg64 r := fun r h1 => by
    dsimp only [rb5]; change (rb.writeReg64 .rcx _).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ _ h1.symm]
  refine step_store_sse16 (off := 0x95) (len := 4) (sub := [0xf3#8, 0x0f#8, 0x7f#8, 0x00#8]) (kind := .movdqu)
    (addr := baseDispAddr .rax 0#64) (wOff := 0) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) (by rw [hlen]; omega) (by rw [hlen]; omega)
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rax, hk5 _ (by decide), hrax])
    (fun h => by cases h) ?_
  refine step_store_sse16 (off := 0x99) (len := 6) (sub := [0xf3#8, 0x0f#8, 0x7f#8, 0x44#8, 0x10#8, 0xf0#8]) (kind := .movdqu)
    (addr := { base := some .rax, index := some (.rdx, .s1), disp := 0xfffffffffffffff0#64 }) (wOff := n - 16)
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) ms_dec_10e
    (by rw [listOverwrite_length (by simp [hlen]; omega), hlen]; omega)
    (by rw [listOverwrite_length (by simp [hlen]; omega), hlen]; omega)
    (fun s hrb => by
      rw [evalAddr_sib1, state_readReg64_eq hrb .rax, state_readReg64_eq hrb .rdx,
        hk5 _ (by decide), hk5 _ (by decide), hrax, hrdx]
      exact bv64_add_sub_disp dst (by omega) (by omega) _ (by decide))
    (fun h => by cases h) ?_
  rw [show rb5.readXmm .xmm0 = bcast16 c from rfl, leBytes128_bcast16, overwrite_ends_replicate hlen (by omega) (by omega)]
  exact X86.Reaches.mono_pre (by sep_perm) (step_ret_finish (off := 0x9f) (rb0 := rb0) (rb := rb5) hext
    (by rw [h355]; omega) h264 (by decide) ((hk5 .rax (by decide)).trans hrax) ((hk5 .rsp (by decide)).trans hrsp) hdf
    ⟨(hk5 .rbx (by decide)).trans hcs.1, (hk5 .rbp (by decide)).trans hcs.2.1,
     (hk5 .r12 (by decide)).trans hcs.2.2.1, (hk5 .r13 (by decide)).trans hcs.2.2.2.1,
     (hk5 .r14 (by decide)).trans hcs.2.2.2.2.1, (hk5 .r15 (by decide)).trans hcs.2.2.2.2.2⟩)

/-- Small-size `memset` paths (`n ≤ 32`) starting at `0x58`. -/
private theorem memset_small_paths {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n : Nat} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64) (h355 : memsetAtom.bytes.length = 355)
    (hnLe32 : n ≤ 32) (hlen : oldBs.length = n)
    (hrax : rb.readReg64 .rax = dst) (hrsi : (rb.readReg64 .rsi).truncate 8 = c)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n)
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp) (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15) :
    let post := fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb0.readReg64 .rsp) cap ∗
      (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))
    X86.Reaches cfg (base + BitVec.ofNat 64 0x58)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      post := by
  intro post
  refine step_test64_self (off := 0x58) (len := 3) (sub := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx)
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb1 hag1 => ?_
  have hzf1 : rb1.rflags.zf = decide (n = 0) := by
    rw [(hag1.2.2.1.2.2.2.1 rfl).symm]; dsimp only [computeLogicFlags, X86Regs.setRFlags, opSizeMask]
    rw [hrdx, bv64_and_allOnes]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, decide_false, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at this; omega
  have hkeep1 : ∀ r : Reg64, rb1.readReg64 r = rb.readReg64 r := fun r => agreeExcept_readReg64 hag1 r
  have hdf1 : rb1.rflags.df = rb0.rflags.df := (agreeExcept_df hag1).trans hdf
  have hJe := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x5b) (bs := [0x0f#8, 0x84#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8])
    (cc := .e) (disp := 0xb4#64) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x5b) (len := 6) (by rw [h355]; omega) h264 (by decide)) hJe ?_
  simp only [show X86.evalCond .e rb1.rflags = decide (n = 0) by simp [X86.evalCond, hzf1]]
  by_cases hn0 : n = 0
  · subst hn0
    have hpc : base + BitVec.ofNat 64 0x5b + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8].length + 0xb4#64 =
        base + BitVec.ofNat 64 0x115 := by
      simp only [List.length_cons, List.length_nil]; rw [bv64_add_ofNat base 0x5b 6, bv64_add_ofNat]
    simp only [decide_true, ↓reduceIte]; rw [hpc, List.eq_nil_of_length_eq_zero hlen]
    exact X86.Reaches.mono_pre (by sep_perm) (step_ret_finish (off := 0x115) (rb0 := rb0) (rb := rb1) hext
      (by rw [h355]; omega) h264 ms_sub_115 ((hkeep1 .rax).trans hrax) ((hkeep1 .rsp).trans hrsp) hdf1
      ⟨(hkeep1 .rbx).trans hcs.1, (hkeep1 .rbp).trans hcs.2.1, (hkeep1 .r12).trans hcs.2.2.1,
       (hkeep1 .r13).trans hcs.2.2.2.1, (hkeep1 .r14).trans hcs.2.2.2.2.1, (hkeep1 .r15).trans hcs.2.2.2.2.2⟩)
  · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show base + BitVec.ofNat 64 0x5b + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8].length =
        base + BitVec.ofNat 64 0x61 from bv64_add_ofNat base 0x5b 6]
    refine memset_cmp_jb (offC := 0x61) (offJ := 0x65) (offNext := 0x6b) (k := 5) (disp := 0xab#64)
      (subC := [0x48#8, 0x83#8, 0xfa#8, 0x05#8]) (subJ := [0x0f#8, 0x82#8, 0xab#8, 0x00#8, 0x00#8, 0x00#8])
      hext h264 h355 (by omega) (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ((hkeep1 .rdx).trans hrdx) fun rb2 hkeep2 hdf2 => ?_
    by_cases hn5 : n < 5
    · simp only [hn5, ↓reduceIte]
      rw [show base + BitVec.ofNat 64 0x6b + 0xab#64 = base + BitVec.ofNat 64 0x116 from bv64_add_ofNat _ _ _]
      refine memset_cmp_jb (offC := 0x116) (offJ := 0x11a) (offNext := 0x11c) (k := 3) (disp := 0x23#64)
        (subC := [0x48#8, 0x83#8, 0xfa#8, 0x03#8]) (subJ := [0x72#8, 0x23#8])
        hext h264 h355 (by omega) (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) ((hkeep2 .rdx).trans ((hkeep1 .rdx).trans hrdx)) fun rb3 hkeep3 hdf3 => ?_
      have hk3 : ∀ r, rb3.readReg64 r = rb.readReg64 r := fun r => (hkeep3 r).trans ((hkeep2 r).trans (hkeep1 r))
      have hdf3' : rb3.rflags.df = rb0.rflags.df := hdf3.trans (hdf2.trans hdf1)
      by_cases hn3 : n < 3
      · simp only [hn3, ↓reduceIte]
        rw [show base + BitVec.ofNat 64 0x11c + 0x23#64 = base + BitVec.ofNat 64 0x13f from bv64_add_ofNat _ _ _]
        exact memset_two_scalar_ret (k := 1) (off0 := 0x13f) (len0 := 3) (off1 := 0x142) (len1 := 5) (offR := 0x147)
          (sub0 := [0x40#8, 0x88#8, 0x30#8]) (sub1 := [0x40#8, 0x88#8, 0x74#8, 0x10#8, 0xff#8])
          (sz := .B8) (src := .reg8 .sil) (disp := 0xffffffffffffffff#64) (val := c.zeroExtend 64)
          hext h264 h355 hlen (by omega) (by omega) (by omega) rfl (by decide) rfl rfl (by decide)
          (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
          ((hk3 .rax).trans hrax) ((hk3 .rdx).trans hrdx) ((hk3 .rsp).trans hrsp) hdf3'
          ⟨(hk3 .rbx).trans hcs.1, (hk3 .rbp).trans hcs.2.1, (hk3 .r12).trans hcs.2.2.1,
           (hk3 .r13).trans hcs.2.2.2.1, (hk3 .r14).trans hcs.2.2.2.2.1, (hk3 .r15).trans hcs.2.2.2.2.2⟩
          (fun s hrb => by dsimp only [readOperand, CpuState.readReg8]; change Except.ok (((X86Regs.ofState s).readReg64 .rsi).truncate 8 |>.zeroExtend 64) = _; rw [hrb, hk3, hrsi])
          (fun s hrb => by dsimp only [readOperand, CpuState.readReg8]; change Except.ok (((X86Regs.ofState s).readReg64 .rsi).truncate 8 |>.zeroExtend 64) = _; rw [hrb, hk3, hrsi])
          (fun m a hcw => by dsimp only [writeOpSize]; rw [hcw]; simp [mem_write8_eq_writeBytes])
      · simp only [hn3, ↓reduceIte]
        exact memset_3_4 hext h264 h355 hlen (by omega) (by omega) ((hk3 .rax).trans hrax) (by rw [hk3, hrsi])
          ((hk3 .rdx).trans hrdx) ((hk3 .rsp).trans hrsp) hdf3'
          ⟨(hk3 .rbx).trans hcs.1, (hk3 .rbp).trans hcs.2.1, (hk3 .r12).trans hcs.2.2.1,
           (hk3 .r13).trans hcs.2.2.2.1, (hk3 .r14).trans hcs.2.2.2.2.1, (hk3 .r15).trans hcs.2.2.2.2.2⟩
    · simp only [hn5, ↓reduceIte]
      refine memset_cmp_jb (offC := 0x6b) (offJ := 0x6f) (offNext := 0x75) (k := 9) (disp := 0xb9#64)
        (subC := [0x48#8, 0x83#8, 0xfa#8, 0x09#8]) (subJ := [0x0f#8, 0x82#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8])
        hext h264 h355 (by omega) (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) ((hkeep2 .rdx).trans ((hkeep1 .rdx).trans hrdx)) fun rb3 hkeep3 hdf3 => ?_
      have hk3 : ∀ r, rb3.readReg64 r = rb.readReg64 r := fun r => (hkeep3 r).trans ((hkeep2 r).trans (hkeep1 r))
      have hdf3' : rb3.rflags.df = rb0.rflags.df := hdf3.trans (hdf2.trans hdf1)
      by_cases hn9 : n < 9
      · simp only [hn9, ↓reduceIte]
        rw [show base + BitVec.ofNat 64 0x75 + 0xb9#64 = base + BitVec.ofNat 64 0x12e from bv64_add_ofNat _ _ _]
        exact memset_5_8 hext h264 h355 hlen (by omega) (by omega) ((hk3 .rax).trans hrax) (by rw [hk3, hrsi])
          ((hk3 .rdx).trans hrdx) ((hk3 .rsp).trans hrsp) hdf3'
          ⟨(hk3 .rbx).trans hcs.1, (hk3 .rbp).trans hcs.2.1, (hk3 .r12).trans hcs.2.2.1,
           (hk3 .r13).trans hcs.2.2.2.1, (hk3 .r14).trans hcs.2.2.2.2.1, (hk3 .r15).trans hcs.2.2.2.2.2⟩
      · simp only [hn9, ↓reduceIte]
        refine memset_cmp_jb (offC := 0x75) (offJ := 0x79) (offNext := 0x7f) (k := 17) (disp := 0xc9#64)
          (subC := [0x48#8, 0x83#8, 0xfa#8, 0x11#8]) (subJ := [0x0f#8, 0x82#8, 0xc9#8, 0x00#8, 0x00#8, 0x00#8])
          hext h264 h355 (by omega) (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) ((hk3 .rdx).trans hrdx) fun rb4 hkeep4 hdf4 => ?_
        have hk4 : ∀ r, rb4.readReg64 r = rb.readReg64 r := fun r => (hkeep4 r).trans (hk3 r)
        have hdf4' : rb4.rflags.df = rb0.rflags.df := hdf4.trans hdf3'
        by_cases hn17 : n < 17
        · simp only [hn17, ↓reduceIte]
          rw [show base + BitVec.ofNat 64 0x7f + 0xc9#64 = base + BitVec.ofNat 64 0x148 from bv64_add_ofNat _ _ _]
          exact memset_9_16 hext h264 h355 hlen (by omega) (by omega) ((hk4 .rax).trans hrax) (by rw [hk4, hrsi])
            ((hk4 .rdx).trans hrdx) ((hk4 .rsp).trans hrsp) hdf4'
            ⟨(hk4 .rbx).trans hcs.1, (hk4 .rbp).trans hcs.2.1, (hk4 .r12).trans hcs.2.2.1,
             (hk4 .r13).trans hcs.2.2.2.1, (hk4 .r14).trans hcs.2.2.2.2.1, (hk4 .r15).trans hcs.2.2.2.2.2⟩
        · simp only [hn17, ↓reduceIte]
          exact memset_17_32 hext h264 h355 hlen (by omega) (by omega) ((hk4 .rax).trans hrax) (by rw [hk4, hrsi])
            ((hk4 .rdx).trans hrdx) ((hk4 .rsp).trans hrsp) hdf4'
            ⟨(hk4 .rbx).trans hcs.1, (hk4 .rbp).trans hcs.2.1, (hk4 .r12).trans hcs.2.2.1,
             (hk4 .r13).trans hcs.2.2.2.1, (hk4 .r14).trans hcs.2.2.2.2.1, (hk4 .r15).trans hcs.2.2.2.2.2⟩

/-- Large-size `memset` (`n ≥ 33`) setup from `0x09` through dispatch to `memset_8x_loop` / `memset_at_0xf1`. -/
private theorem memset_large_setup {cfg : RunCfg} {base dst retAddr : BitVec 64} {c : BitVec 8}
    {rb0 rb : X86Regs} {cap n : Nat} {oldBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h264 : memsetAtom.bytes.length ≤ 2 ^ 64) (h355 : memsetAtom.bytes.length = 355)
    (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hn33 : 33 ≤ n) (hlen : oldBs.length = n)
    (hrax : rb.readReg64 .rax = dst) (hrsi : (rb.readReg64 .rsi).truncate 8 = c)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n)
    (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp) (hdf : rb.rflags.df = rb0.rflags.df)
    (hcs : rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb.readReg64 .r12 = rb0.readReg64 .r12 ∧ rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb.readReg64 .r14 = rb0.readReg64 .r14 ∧ rb.readReg64 .r15 = rb0.readReg64 .r15) :
    let post := fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb0.readReg64 .rsp) cap ∗
      (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c))
    X86.Reaches cfg (base + BitVec.ofNat 64 0x09)
      (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)
      post := by
  intro post
  have hne : oldBs ≠ [] := by intro h; simp [h] at hlen; omega
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo dst .full oldBs ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.assert_pure_left (X86.ptsTo_va_bound hne)))
      (by sep_perm : _ ⊢ ⌜dst.toNat + oldBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗
          X86.ptsTo dst .full oldBs ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap)))) ?_
  refine X86.reaches_pure_elim fun hva0 => ?_
  have hva : dst.toNat + n ≤ X86_USER_VA_LIMIT.toNat := by rwa [hlen] at hva0
  have hnLt64 : n < 2 ^ 64 := by have := X86_USER_VA_LIMIT.isLt; omega
  have hn264 : n ≤ 2 ^ 64 := Nat.le_of_lt hnLt64
  -- 0x09: push rbp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _) ?_
  refine split_stackBytes_pre hcap8 hcap264 ?_
  have hPush := X86.step_push_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x09) (bs := [0x55#8])
    (src := .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hPush
  rw [hrsp, hcs.2.1, bv64_add_ofNat base 0x09 1] at hPush
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base memsetAtom.bytes ∗
    (X86.regsOwn rb ∗ X86.ptsToUninit (rb0.readReg64 .rsp - 8#64) 8) ∗
    (X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.ptsTo dst .full oldBs ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr))) ?_
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x09) (len := 1) (sub := [0x55#8]) (by rw [h355]; omega) h264 (by decide))
    (X86.Reaches.mono_pre (by sep_perm) hPush) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base memsetAtom.bytes ∗
    X86.regsOwn (rb.writeReg64 .rsp (rb0.readReg64 .rsp - 8#64)) ∗ _)) ?_
  -- 0x0a: mov rbp, rsp
  let rb1 := rb.writeReg64 .rsp (rb0.readReg64 .rsp - 8#64)
  have hMovBp := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x0a) (bs := [0x48#8, 0x89#8, 0xe5#8])
    (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMovBp
  rw [bv64_add_ofNat base 0x0a 3] at hMovBp
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x0a) (len := 3) (sub := [0x48#8, 0x89#8, 0xe5#8]) (by rw [h355]; omega) h264 (by decide)) hMovBp ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  -- 0x0d..0x23: bcast16 c into xmm0
  refine step_memset_bcast16 (off := 0x0d) (c := c) hext (by rw [h355]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change (rb2.readReg64 .rsi).truncate 8 = c; simp [rb2, rb1, readReg64_writeReg64_of_ne, hrsi]) h264 ?_
  let rb3 := (rb2.writeReg64 .rcx (c.zeroExtend 64)).writeXmm .xmm0 (bcast16 c)
  have hrax3 : rb3.readReg64 .rax = dst := by
    change ((rb2.writeReg64 .rcx _).readReg64 .rax) = dst
    simp [rb2, rb1, readReg64_writeReg64_of_ne, hrax]
  -- 0x23: movdqu [rax], xmm0
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb3 ∗
    X86.ptsTo dst .full oldBs ∗ _)) ?_
  refine step_store_sse16 (off := 0x23) (len := 4) (sub := [0xf3#8, 0x0f#8, 0x7f#8, 0x00#8]) (kind := .movdqu)
    (addr := baseDispAddr .rax 0#64) (wOff := 0) hext (by rw [h355]; omega) h264
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rax, hrax3, BitVec.add_zero])
    (fun h => by cases h) ?_
  rw [show rb3.readXmm .xmm0 = bcast16 c from rfl, leBytes128_bcast16]
  let bs1 := listOverwrite oldBs 0 (List.replicate 16 c)
  have hlen1 : bs1.length = n := by rw [listOverwrite_length (by simp; omega), hlen]
  let lead : Nat := 16 - dst.toNat % 16
  have hleadBnd : 1 ≤ lead ∧ lead ≤ 16 := by dsimp [lead]; omega
  have hpre1 : bs1.take lead = List.replicate lead c := by
    have h16 : bs1.take 16 = List.replicate 16 c := by
      have := overwrite_replicate_prefix (bs := oldBs) (c := c) (p := 0) (off := 0) (k := 16) rfl (Nat.le_refl 0) (by omega)
      simp [bs1] at this ⊢
    have ht : bs1.take lead = (bs1.take 16).take lead := by rw [List.take_take, Nat.min_eq_left hleadBnd.2]
    rw [ht, h16, List.take_replicate, Nat.min_eq_left hleadBnd.2]
  -- 0x27: mov rcx, rax
  have hMovCx := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x27) (bs := [0x48#8, 0x89#8, 0xc1#8])
    (dst := .rcx) (src := .rax) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMovCx; rw [bv64_add_ofNat base 0x27 3] at hMovCx
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x27) (len := 3) (sub := [0x48#8, 0x89#8, 0xc1#8]) (by rw [h355]; omega) h264 (by decide)) hMovCx ?_
  -- 0x2a: and rcx, -16
  let rb4 := rb3.writeReg64 .rcx (rb3.readReg64 .rax)
  have hAndCx := step_and_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x2a) (bs := [0x48#8, 0x83#8, 0xe1#8, 0xf0#8])
    (r := .rcx) (imm := 0xfffffffffffffff0#64) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hAndCx; rw [bv64_add_ofNat base 0x2a 4] at hAndCx
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x2a) (len := 4) (sub := [0x48#8, 0x83#8, 0xe1#8, 0xf0#8]) (by rw [h355]; omega) h264 (by decide)) hAndCx ?_
  rw [X86.sepConj_comm (X86.codeAt base memsetAtom.bytes), X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb5 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun hag5 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb5 ∗ _) ?_
  have hrcx5_toNat : (rb5.readReg64 .rcx).toNat = dst.toNat - dst.toNat % 16 := by
    rw [agreeExcept_readReg64 hag5 .rcx, readReg64_setRFlags, readReg64_writeReg64_self]
    dsimp only [rb4]; rw [readReg64_writeReg64_self, hrax3]
    have hm : (0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 4) := by decide
    rw [hm, bv64_and_neg_pow2 dst (k := 4) (by decide)]
  have hrcx5_add16 : rb5.readReg64 .rcx + 16#64 = dst + BitVec.ofNat 64 lead := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrcx5_toNat]
    have hlt1 : dst.toNat + lead < 2 ^ 64 := by have := X86_USER_VA_LIMIT.isLt; dsimp [lead]; omega
    rw [Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : dst.toNat - dst.toNat % 16 + 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by dsimp [lead]; omega : lead < 2 ^ 64), Nat.mod_eq_of_lt hlt1]
    dsimp [lead]; omega
  -- 0x2e: lea rdi, [rax + rdx]
  have hrdx3 : rb3.readReg64 .rdx = BitVec.ofNat 64 n := by
    change (rb2.writeReg64 .rcx _).readReg64 .rdx = _; simp [rb2, rb1, readReg64_writeReg64_of_ne, hrdx]
  refine step_lea_any (off := 0x2e) (len := 4) (sub := [0x48#8, 0x8d#8, 0x3c#8, 0x10#8]) (dst := .rdi)
    (addr := { base := some .rax, index := some (.rdx, .s1), disp := 0#64 }) (val := dst + BitVec.ofNat 64 n)
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by
      dsimp only [evalEffectiveOffset, Scale.shift]
      rw [state_readReg64_eq hrb .rax, state_readReg64_eq hrb .rdx, BitVec.add_zero]
      rw [agreeExcept_readReg64 hag5 .rax, agreeExcept_readReg64 hag5 .rdx, readReg64_setRFlags, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide)]
      dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hrax3, hrdx3]
      simp [BitVec.shiftLeft_zero]) ?_
  -- 0x32: sub rdi, rcx
  refine step_addsub64_reg (off := 0x32) (len := 3) (sub := [0x48#8, 0x29#8, 0xcf#8]) (op := .sub) (dst := .rdi) (src := .rcx)
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) ?_
  dsimp only
  simp only [show (AluOp.sub == AluOp.add) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ _ (by decide : Reg64.rdi ≠ Reg64.rcx)]
  have hdiff : dst + BitVec.ofNat 64 n - rb5.readReg64 .rcx = BitVec.ofNat 64 (n + dst.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_add, hrcx5_toNat]
    simp only [BitVec.toNat_ofNat]
    have hlt1 : dst.toNat + n < 2 ^ 64 := by have := X86_USER_VA_LIMIT.isLt; omega
    have hlt2 : n + dst.toNat % 16 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hnLt64, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
  rw [hdiff]
  generalize hrf7 : (computeSub .Q64 (dst + BitVec.ofNat 64 n) (rb5.readReg64 .rcx) false (rb5.writeReg64 .rdi (dst + BitVec.ofNat 64 n)).rflags.df).2 = rf7
  have hdf7 : rf7.df = rb5.rflags.df := by rw [← hrf7]; rfl
  let rb7 := ((rb5.writeReg64 .rdi (dst + BitVec.ofNat 64 n)).writeReg64 .rdi (BitVec.ofNat 64 (n + dst.toNat % 16))).setRFlags rf7
  -- 0x35: add rcx, 16
  have hAddCx := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x35) (bs := [0x48#8, 0x83#8, 0xc1#8, 0x10#8])
    (r := .rcx) (imm := 16#64) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hAddCx; rw [bv64_add_ofNat base 0x35 4] at hAddCx
  have hrcx7 : rb7.readReg64 .rcx = rb5.readReg64 .rcx := by
    dsimp only [rb7]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide)]
  rw [hrcx7, hrcx5_add16] at hAddCx
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x35) (len := 4) (sub := [0x48#8, 0x83#8, 0xc1#8, 0x10#8]) (by rw [h355]; omega) h264 (by decide)) hAddCx ?_
  generalize hrf8 : (computeAdd .Q64 (rb5.readReg64 .rcx) 16#64 false rb7.rflags.df).2 = rf8
  have hdf8 : rf8.df = rb5.rflags.df := by rw [← hrf8]; exact hdf7
  let rb8 := (rb7.writeReg64 .rcx (dst + BitVec.ofNat 64 lead)).setRFlags rf8
  -- 0x39: add rdi, -17 (0xffffffffffffffef)
  have hAddDi := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x39) (bs := [0x48#8, 0x83#8, 0xc7#8, 0xef#8])
    (r := .rdi) (imm := 0xffffffffffffffef#64) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hAddDi; rw [bv64_add_ofNat base 0x39 4] at hAddDi
  have hrdi8 : rb8.readReg64 .rdi = BitVec.ofNat 64 (n + dst.toNat % 16) := by
    dsimp only [rb8, rb7]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
      readReg64_setRFlags, readReg64_writeReg64_self]
  have h17 : BitVec.ofNat 64 (n + dst.toNat % 16) + 0xffffffffffffffef#64 = BitVec.ofNat 64 (n - 1 - lead) := by
    have := bv64_add_sub_disp 0#64 (n := n + dst.toNat % 16) (k := 17) (by omega) (by omega) 0xffffffffffffffef#64 (by decide)
    simpa [BitVec.zero_add, show n + dst.toNat % 16 - 17 = n - 1 - lead by dsimp [lead]; omega] using this
  rw [hrdi8, h17] at hAddDi
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x39) (len := 4) (sub := [0x48#8, 0x83#8, 0xc7#8, 0xef#8]) (by rw [h355]; omega) h264 (by decide)) hAddDi ?_
  generalize hrf9 : (computeAdd .Q64 (BitVec.ofNat 64 (n + dst.toNat % 16)) 0xffffffffffffffef#64 false rb8.rflags.df).2 = rf9
  have hdf9 : rf9.df = rb5.rflags.df := by
    rw [← hrf9, computeAdd_df]
    dsimp only [rb8]; rw [setRFlags_rflags]; exact hdf8
  -- 0x3d: shr rdi, 4
  refine step_shift_imm (off := 0x3d) (len := 4) (sub := [0x48#8, 0xc1#8, 0xef#8, 0x04#8]) (op := .shr) (sz := .Q64)
    (r := .rdi) (sc := .imm 4#8) (k := 4) hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (Or.inr rfl) (Or.inr rfl)
    (Or.inr ⟨4#8, rfl, by decide⟩) (by decide) (by decide) (by decide) fun rb10 hag10 => ?_
  let cnt : Nat := (n - 1 - lead) / 16
  have hcntPos : 1 ≤ cnt := by dsimp [cnt, lead]; omega
  have hcntBnd : lead + 16 * cnt ≤ n ∧ n - 16 ≤ lead + 16 * cnt := by dsimp [cnt, lead]; omega
  have hrdi10 : rb10.readReg64 .rdi = BitVec.ofNat 64 cnt := by
    rw [agreeExcept_readReg64 hag10 .rdi, readReg64_writeReg64_self]
    dsimp only [shiftVal]
    rw [readReg64_setRFlags, readReg64_writeReg64_self]
    apply BitVec.eq_of_toNat_eq; rw [bv64_toNat_shr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n - 1 - lead < 2 ^ 64), Nat.mod_eq_of_lt (by dsimp [cnt]; omega)]
  -- 0x41: lea r8, [rdi - 1]
  refine step_lea_any (off := 0x41) (len := 4) (sub := [0x4c#8, 0x8d#8, 0x47#8, 0xff#8]) (dst := .r8)
    (addr := baseDispAddr .rdi 0xffffffffffffffff#64) (val := BitVec.ofNat 64 (cnt - 1))
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by
      dsimp only [evalEffectiveOffset, baseDispAddr]
      rw [state_readReg64_eq hrb .rdi, hrdi10]
      have := bv64_add_sub_disp 0#64 (n := cnt) (k := 1) hcntPos (by dsimp [cnt]; omega) 0xffffffffffffffff#64 (by decide)
      simpa [BitVec.zero_add] using this) ?_
  -- 0x45: mov esi, edi
  let rb11 := rb10.writeReg64 .r8 (BitVec.ofNat 64 (cnt - 1))
  have hMovSi := step_mov_reg32_reg32 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x45) (bs := [0x89#8, 0xfe#8])
    (dst := .rsi) (src := .rdi) (rb := rb11) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMovSi; rw [bv64_add_ofNat base 0x45 2] at hMovSi
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x45) (len := 2) (sub := [0x89#8, 0xfe#8]) (by rw [h355]; omega) h264 (by decide)) hMovSi ?_
  -- 0x47: and esi, 7
  refine step_and32_imm (off := 0x47) (len := 3) (sub := [0x83#8, 0xe6#8, 0x07#8]) (r := .rsi) (imm := 7#64)
    hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb13 hag13 => ?_
  -- 0x4a: cmp r8, 7; 0x4e: jae 0xa0
  have hCmp8 := step_cmp_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0x4a) (bs := [0x49#8, 0x83#8, 0xf8#8, 0x07#8])
    (r := .r8) (imm := 7#64) (rb := rb13) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hCmp8; rw [bv64_add_ofNat base 0x4a 4] at hCmp8
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x4a) (len := 4) (sub := [0x49#8, 0x83#8, 0xf8#8, 0x07#8]) (by rw [h355]; omega) h264 (by decide)) hCmp8 ?_
  let rb14 := rb13.setRFlags (computeSub .Q64 (rb13.readReg64 .r8) 7#64 false rb13.rflags.df).2
  have hr8_13 : rb13.readReg64 .r8 = BitVec.ofNat 64 (cnt - 1) := by
    rw [agreeExcept_readReg64 hag13 .r8, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
      readReg64_writeReg64_of_ne _ _ (by decide)]; dsimp only [rb11]; rw [readReg64_writeReg64_self]
  have hJae := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x4e) (bs := [0x73#8, 0x50#8])
    (cc := .ae) (disp := 0x50#64) (rb := rb14) (hext _) (by decide) (by decide) (by decide)
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x4e) (len := 2) (by rw [h355]; omega) h264 (by decide)) hJae ?_
  have hcond14 : X86.evalCond .ae rb14.rflags = decide (8 ≤ cnt) := by
    dsimp only [rb14, X86Regs.setRFlags]; rw [evalCond_jae_subFlags, hr8_13]
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [cnt]; omega : cnt - 1 < 2 ^ 64)]
    by_cases h8 : 8 ≤ cnt <;> simp [show 7 ≤ cnt - 1 ↔ 8 ≤ cnt by omega, h8]
  simp only [hcond14]
  have hkeep14 : ∀ r, r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → r ≠ .r8 → r ≠ .rbp → r ≠ .rsp → rb14.readReg64 r = rb.readReg64 r := by
    intro r h1 h2 h3 h4 h5 h6
    dsimp only [rb14]; rw [readReg64_setRFlags, agreeExcept_readReg64 hag13 r, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ _ h3.symm, readReg64_writeReg64_of_ne _ _ h3.symm]
    dsimp only [rb11]; rw [readReg64_writeReg64_of_ne _ _ h4.symm, agreeExcept_readReg64 hag10 r,
      readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm]
    dsimp only [rb8, rb7]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm,
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_writeReg64_of_ne _ _ h2.symm,
      agreeExcept_readReg64 hag5 r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm]
    dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ _ h1.symm]
    change (rb2.writeReg64 .rcx _).readReg64 r = _
    rw [readReg64_writeReg64_of_ne _ _ h1.symm]; dsimp only [rb2, rb1]
    rw [readReg64_writeReg64_of_ne _ _ h5.symm, readReg64_writeReg64_of_ne _ _ h6.symm]
  have hrsp14 : rb14.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 := by
    dsimp only [rb14]; rw [readReg64_setRFlags, agreeExcept_readReg64 hag13 .rsp, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide)]
    dsimp only [rb11]; rw [readReg64_writeReg64_of_ne _ _ (by decide), agreeExcept_readReg64 hag10 .rsp,
      readReg64_writeReg64_of_ne _ _ (by decide), readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)]
    dsimp only [rb8, rb7]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
      readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide),
      agreeExcept_readReg64 hag5 .rsp, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)]
    dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ _ (by decide)]
    change (rb2.writeReg64 .rcx _).readReg64 .rsp = _
    simp [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hrcx14 : rb14.readReg64 .rcx = dst + BitVec.ofNat 64 lead := by
    dsimp only [rb14]; rw [readReg64_setRFlags, agreeExcept_readReg64 hag13 .rcx, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide)]
    dsimp only [rb11]; rw [readReg64_writeReg64_of_ne _ _ (by decide), agreeExcept_readReg64 hag10 .rcx,
      readReg64_writeReg64_of_ne _ _ (by decide), readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide)]
    dsimp only [rb8]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
  have hrdi14 : rb14.readReg64 .rdi = BitVec.ofNat 64 cnt := by
    dsimp only [rb14]; rw [readReg64_setRFlags, agreeExcept_readReg64 hag13 .rdi, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide)]
    dsimp only [rb11]; rw [readReg64_writeReg64_of_ne _ _ (by decide), hrdi10]
  have hrsi14 : rb14.readReg64 .rsi = BitVec.ofNat 64 (cnt % 8) := by
    dsimp only [rb14]; rw [readReg64_setRFlags, agreeExcept_readReg64 hag13 .rsi, readReg64_setRFlags,
      readReg64_writeReg64_self, readReg64_writeReg64_self]
    have hdi11 : rb11.readReg64 .rdi = BitVec.ofNat 64 cnt := by
      dsimp only [rb11]; rw [readReg64_writeReg64_of_ne _ _ (by decide), hrdi10]
    change BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (rb11.readReg64 .rdi))) &&& 7#32) = _
    rw [hdi11]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt))) &&& 7#32)).toNat = _
    have hsw : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt))) =
        BitVec.setWidth 32 (BitVec.ofNat 64 cnt) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hsw, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by dsimp [cnt]; omega : cnt < 2 ^ 64),
      show (7 % 2 ^ 32 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 3 ∣ 2 ^ 32), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cnt % 2 ^ 3 < 2 ^ 64)]
  have hxmm14 : rb14.readXmm .xmm0 = bcast16 c := by
    dsimp only [rb14]; rw [readXmm_setRFlags, agreeExcept_readXmm hag13, readXmm_setRFlags,
      readXmm_writeReg64, readXmm_writeReg64]
    dsimp only [rb11]; rw [readXmm_writeReg64, agreeExcept_readXmm hag10, readXmm_writeReg64,
      readXmm_setRFlags, readXmm_writeReg64]
    dsimp only [rb8, rb7]; rw [readXmm_setRFlags, readXmm_writeReg64, readXmm_setRFlags,
      readXmm_writeReg64, readXmm_writeReg64, agreeExcept_readXmm hag5, readXmm_setRFlags,
      readXmm_writeReg64]
    dsimp only [rb4, rb3]; rw [readXmm_writeReg64, readXmm_writeXmm_self]
  have hdf14 : rb14.rflags.df = rb0.rflags.df := by
    dsimp only [rb14]; rw [setRFlags_rflags, computeSub_df, agreeExcept_df hag13, setRFlags_rflags,
      computeLogicFlags_df, writeReg64_rflags]
    dsimp only [rb11]; rw [writeReg64_rflags, agreeExcept_df hag10, writeReg64_rflags,
      setRFlags_rflags, hdf9, agreeExcept_df hag5, setRFlags_rflags, computeLogicFlags_df]
    dsimp only [rb4, rb3, rb2, rb1]
    rw [writeReg64_rflags, writeXmm_rflags, writeReg64_rflags, writeReg64_rflags, writeReg64_rflags]
    exact hdf
  by_cases h8 : 8 ≤ cnt
  · -- cnt ≥ 8: jump to 0xa0 (8x loop)
    simp only [h8, decide_true, ↓reduceIte]
    rw [show base + BitVec.ofNat 64 0x4e + BitVec.ofNat 64 [0x73#8, 0x50#8].length + 0x50#64 = base + BitVec.ofNat 64 0xa0 by
      simp only [List.length_cons, List.length_nil]; rw [bv64_add_ofNat base 0x4e 2, bv64_add_ofNat]]
    -- 0xa0: and rdi, -8
    have hAndDi := step_and_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0xa0) (bs := [0x48#8, 0x83#8, 0xe7#8, 0xf8#8])
      (r := .rdi) (imm := 0xfffffffffffffff8#64) (rb := rb14) (hext _) (by decide) (by decide) (by decide)
    simp only [List.length_cons, List.length_nil] at hAndDi; rw [bv64_add_ofNat base 0xa0 4] at hAndDi
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0xa0) (len := 4) (sub := [0x48#8, 0x83#8, 0xe7#8, 0xf8#8]) (by rw [h355]; omega) h264 (by decide)) hAndDi ?_
    rw [X86.sepConj_comm (X86.codeAt base memsetAtom.bytes), X86.sepConj_assoc, X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun rb15 => ?_
    rw [X86.sepConj_assoc]
    refine X86.reaches_pure_elim fun hag15 => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb15 ∗ _) ?_
    -- 0xa4: lea r9, [rcx + 0x70]
    refine step_lea_any (off := 0xa4) (len := 4) (sub := [0x4c#8, 0x8d#8, 0x49#8, 0x70#8]) (dst := .r9)
      (addr := baseDispAddr .rcx 0x70#64) (val := dst + BitVec.ofNat 64 (lead + 0x70))
      hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide)
      (fun s hrb => by
        dsimp only [evalEffectiveOffset, baseDispAddr]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        rw [state_readReg64_eq hrb .rcx, agreeExcept_readReg64 hag15 .rcx, readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ _ (by decide), hrcx14,
          show (0x70#64 : BitVec 64) = BitVec.ofNat 64 0x70 from rfl, bv64_add_ofNat]) ?_
    -- 0xa8: xor r8d, r8d
    refine step_xor32_self (off := 0xa8) (len := 3) (sub := [0x45#8, 0x31#8, 0xc0#8]) (r := .r8)
      hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb17 hag17 => ?_
    -- 0xab: nop [rax+rax+0]
    refine step_nop_atom (off := 0xab) (len := 5) (sub := [0x0f#8, 0x1f#8, 0x44#8, 0x00#8, 0x00#8])
      hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
    have hk17 : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .rdi → rb17.readReg64 r = rb14.readReg64 r := fun r h1 h2 h3 => by
      rw [agreeExcept_readReg64 hag17 r, readReg64_writeReg64_of_ne _ _ h1.symm,
        readReg64_writeReg64_of_ne _ _ h2.symm, agreeExcept_readReg64 hag15 r,
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h3.symm]
    have hrdi17 : rb17.readReg64 .rdi = BitVec.ofNat 64 (8 * (cnt / 8)) := by
      rw [agreeExcept_readReg64 hag17 .rdi, readReg64_writeReg64_of_ne _ _ (by decide),
        readReg64_writeReg64_of_ne _ _ (by decide), agreeExcept_readReg64 hag15 .rdi,
        readReg64_setRFlags, readReg64_writeReg64_self, hrdi14]
      apply BitVec.eq_of_toNat_eq
      rw [show (0xfffffffffffffff8#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 3) by decide,
        bv64_and_neg_pow2 _ (k := 3) (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp [cnt]; omega : cnt < 2 ^ 64),
        Nat.mod_eq_of_lt (by dsimp [cnt]; omega : 8 * (cnt / 8) < 2 ^ 64)]; omega
    refine X86.Reaches.mono_pre (by sep_perm) (memset_8x_loop (q8 := cnt / 8) (rem := cnt % 8) (lead := lead)
      hext h264 hcap8 hcap264 h355 hn33 hn264 hlen1 (by omega) (by omega) (by omega) (by omega) hpre1 (by dsimp [lead]; omega)
      ((hk17 .rax (by decide) (by decide) (by decide)).trans ((hkeep14 .rax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrax))
      ((hk17 .rdx (by decide) (by decide) (by decide)).trans ((hkeep14 .rdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrdx))
      ((hk17 .rcx (by decide) (by decide) (by decide)).trans hrcx14) hrdi17
      ((hk17 .rsi (by decide) (by decide) (by decide)).trans hrsi14)
      (by rw [agreeExcept_readReg64 hag17 .r8, readReg64_writeReg64_self])
      (by rw [agreeExcept_readReg64 hag17 .r9, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_self])
      (by rw [agreeExcept_readXmm hag17]; change rb15.readXmm .xmm0 = _; rw [agreeExcept_readXmm hag15]; exact hxmm14)
      ((hk17 .rsp (by decide) (by decide) (by decide)).trans hrsp14)
      (by rw [agreeExcept_df hag17, writeReg64_rflags, writeReg64_rflags,
              agreeExcept_df hag15, setRFlags_rflags, computeLogicFlags_df]; exact hdf14)
      ⟨(hk17 .rbx (by decide) (by decide) (by decide)).trans ((hkeep14 .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.1),
       (hk17 .r12 (by decide) (by decide) (by decide)).trans ((hkeep14 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.1),
       (hk17 .r13 (by decide) (by decide) (by decide)).trans ((hkeep14 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.2.1),
       (hk17 .r14 (by decide) (by decide) (by decide)).trans ((hkeep14 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.2.2.1),
       (hk17 .r15 (by decide) (by decide) (by decide)).trans ((hkeep14 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.2.2.2)⟩
      hva)
  · -- 1 ≤ cnt < 8: 0x50 xor r8d, r8d; 0x53 jmp 0xf1 -> memset_at_0xf1
    simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show base + BitVec.ofNat 64 0x4e + BitVec.ofNat 64 [0x73#8, 0x50#8].length = base + BitVec.ofNat 64 0x50 from
      bv64_add_ofNat base 0x4e 2]
    refine step_xor32_self (off := 0x50) (len := 3) (sub := [0x45#8, 0x31#8, 0xc0#8]) (r := .r8)
      hext (by rw [h355]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb15 hag15 => ?_
    have hJmp := step_jmp_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x53) (bs := [0xe9#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8])
      (disp := 0x99#64) (rb := rb15) (hext _) (by decide) (by decide) (by decide)
    simp only [List.length_cons, List.length_nil] at hJmp
    rw [show base + BitVec.ofNat 64 0x53 + BitVec.ofNat 64 5 + 0x99#64 = base + BitVec.ofNat 64 0xf1 by
      rw [bv64_add_ofNat base 0x53 5, bv64_add_ofNat]] at hJmp
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x53) (len := 5) (sub := [0xe9#8, 0x99#8, 0x00#8, 0x00#8, 0x00#8]) (by rw [h355]; omega) h264 (by decide)) hJmp ?_
    have hk15 : ∀ r, r ≠ .r8 → rb15.readReg64 r = rb14.readReg64 r := fun r h1 => by
      rw [agreeExcept_readReg64 hag15 r, readReg64_writeReg64_of_ne _ _ h1.symm]
    refine X86.Reaches.mono_pre (by sep_perm) (memset_at_0xf1 (lead := lead) (done8 := 0) (rem := cnt)
      hext h264 hcap8 hcap264 h355 hn33 hn264 hlen1 hcntPos (by omega) (by omega) (by omega)
      (by simpa using hpre1) (by dsimp [lead]; omega)
      ((hk15 .rax (by decide)).trans ((hkeep14 .rax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrax))
      ((hk15 .rdx (by decide)).trans ((hkeep14 .rdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrdx))
      ((hk15 .rcx (by decide)).trans hrcx14)
      (by rw [agreeExcept_readReg64 hag15 .r8, readReg64_writeReg64_self])
      (by rw [hk15 .rsi (by decide), hrsi14, Nat.mod_eq_of_lt (by omega)])
      (by rw [agreeExcept_readXmm hag15]; exact hxmm14)
      ((hk15 .rsp (by decide)).trans hrsp14)
      ((agreeExcept_df hag15).trans hdf14)
      ⟨(hk15 .rbx (by decide)).trans ((hkeep14 .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.1),
       (hk15 .r12 (by decide)).trans ((hkeep14 .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.1),
       (hk15 .r13 (by decide)).trans ((hkeep14 .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.2.1),
       (hk15 .r14 (by decide)).trans ((hkeep14 .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.2.2.1),
       (hk15 .r15 (by decide)).trans ((hkeep14 .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcs.2.2.2.2.2)⟩
      hva)

set_option maxRecDepth 2000 in
private theorem memsetAtom_len : memsetAtom.bytes.length = 355 := rfl

/-- Machine proof for `memsetAtom` (`compiler_rt.fastMemset`, 355 B) against `memsetFnSpec`. -/
public theorem memset_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (dst : BitVec 64) (c : BitVec 8) (oldBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memsetAtomId)
      (CodeAtomLoaded memsetAtom pl) (memsetFnSpec dst c oldBs) := by
  intro rb retAddr cap _ hdf hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr memsetAtomId
  dsimp only [FnSpecAt, memsetFnSpec, tlsRes]
  have hargs : readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi), .int .w64 (rb.readReg64 .rdx),
       .int .w64 (rb.readReg64 .rcx), .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] :=
    readCallConvArgs_sysv6 rb
  rw [hargs]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb.readReg64 .rdi = dst ∧ (rb.readReg64 .rsi).truncate 8 = c ∧
    (rb.readReg64 .rdx).toNat = oldBs.length ∧ dst.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ _) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hrsi, hlenEq, _⟩ => ?_
  have hcodeAll : CodeAtomLoaded memsetAtom pl ⊢ X86.codeAt base memsetAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have h355 : memsetAtom.bytes.length = 355 := memsetAtom_len
  have h264 : memsetAtom.bytes.length ≤ 2 ^ 64 := by rw [h355]; omega
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ CodeAtomLoaded memsetAtom pl ∗ _)
    (X86.sepConj_mono_left _ hcodeAll)) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb.readReg64 .rsp) cap ∗ _) ?_
  refine reaches_stackBytes_cap fun hcap264 => ?_
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base memsetAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full oldBs ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap) ∗ _)
      (X86.sepConj_elim_left _ _)) ?_
  have hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 oldBs.length := by
    rw [← hlenEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- 0x00: mov rax, rdi
  have hMov := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0) (bs := [0x48#8, 0x89#8, 0xf8#8])
    (dst := .rax) (src := .rdi) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMov; rw [bv64_add_ofNat base 0 3] at hMov
  have hpc0 : base = base + BitVec.ofNat 64 0 := by simp
  change X86.Reaches cfg base _ _
  rw [show X86.Reaches cfg base = X86.Reaches cfg (base + BitVec.ofNat 64 0) by rw [← hpc0]]
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0) (len := 3) (sub := [0x48#8, 0x89#8, 0xf8#8]) (by rw [h355]; omega) h264 (by decide))
    hMov ?_
  let rb1 := rb.writeReg64 .rax (rb.readReg64 .rdi)
  -- 0x03: cmp rdx, 0x20
  have hCmp := step_cmp_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 3) (bs := [0x48#8, 0x83#8, 0xfa#8, 0x20#8])
    (r := .rdx) (imm := 0x20#64) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hCmp; rw [bv64_add_ofNat base 3 4] at hCmp
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 3) (len := 4) (sub := [0x48#8, 0x83#8, 0xfa#8, 0x20#8]) (by rw [h355]; omega) h264 (by decide)) hCmp ?_
  let rb2 := rb1.setRFlags (computeSub .Q64 (rb1.readReg64 .rdx) 0x20#64 false rb1.rflags.df).2
  -- 0x07: jbe 0x58
  have hJbe := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 7) (bs := [0x76#8, 0x4f#8])
    (cc := .be) (disp := 0x4f#64) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 7) (len := 2) (by rw [h355]; omega) h264 (by decide)) hJbe ?_
  have hcond : X86.evalCond .be rb2.rflags = decide (oldBs.length ≤ 32) := by
    dsimp only [rb2, X86Regs.setRFlags]; rw [evalCond_jbe_subFlags]
    have h1 : rb1.readReg64 .rdx = rb.readReg64 .rdx := readReg64_writeReg64_of_ne _ _ (by decide)
    rw [h1]; simp only [BitVec.le_def, hlenEq]; rfl
  simp only [hcond]
  have hrax2 : rb2.readReg64 .rax = dst := by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_self, hrdi]
  have hrsi2 : (rb2.readReg64 .rsi).truncate 8 = c := by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrsi]
  have hrdx2 : rb2.readReg64 .rdx = BitVec.ofNat 64 oldBs.length := by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrdx]
  have hrsp2 : rb2.readReg64 .rsp = rb.readReg64 .rsp := by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne]
  have hdf2 : rb2.rflags.df = rb.rflags.df := by
    dsimp only [rb2, rb1]; rw [setRFlags_rflags, computeSub_df, writeReg64_rflags]
  have hcs2 : rb2.readReg64 .rbx = rb.readReg64 .rbx ∧ rb2.readReg64 .rbp = rb.readReg64 .rbp ∧
      rb2.readReg64 .r12 = rb.readReg64 .r12 ∧ rb2.readReg64 .r13 = rb.readReg64 .r13 ∧
      rb2.readReg64 .r14 = rb.readReg64 .r14 ∧ rb2.readReg64 .r15 = rb.readReg64 .r15 :=
    ⟨by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne],
     by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne],
     by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne],
     by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne],
     by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne],
     by simp [rb2, rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne]⟩
  by_cases hle : oldBs.length ≤ 32
  · simp only [hle, decide_true, ↓reduceIte]
    rw [show base + BitVec.ofNat 64 7 + BitVec.ofNat 64 [0x76#8, 0x4f#8].length + 0x4f#64 = base + BitVec.ofNat 64 0x58 by
      simp only [List.length_cons, List.length_nil]; rw [bv64_add_ofNat base 7 2, bv64_add_ofNat]]
    exact memset_small_paths hext h264 h355 hle rfl hrax2 hrsi2 hrdx2 hrsp2 hdf2 hcs2
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show base + BitVec.ofNat 64 7 + BitVec.ofNat 64 [0x76#8, 0x4f#8].length = base + BitVec.ofNat 64 0x09 from
      bv64_add_ofNat base 7 2]
    have hcap8 : 8 ≤ cap := by dsimp only [memsetFnSpec] at hcap; omega
    exact memset_large_setup hext h264 h355 hcap8 hcap264 (by omega) rfl hrax2 hrsi2 hrdx2 hrsp2 hdf2 hcs2

/-- Uninitialized-destination corollary of `memset_fnSpecAt` (used e.g. by `__init_libc`). -/
@[expose] public def memsetUninitFnSpec (dst : BitVec 64) (c : BitVec 8) (n : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 byte :: .int .w64 len :: _ =>
          ⌜p = dst ∧ byte.truncate 8 = c ∧ len.toNat = n ∧ dst.toNat + n ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit dst n
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c) }

public theorem memset_uninit_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (dst : BitVec 64) (c : BitVec 8) (n : Nat) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memsetAtomId)
      (CodeAtomLoaded memsetAtom pl) (memsetUninitFnSpec dst c n) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [FnSpecAt, memsetUninitFnSpec, tlsRes]
  have hargs : readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi), .int .w64 (rb.readReg64 .rdx),
       .int .w64 (rb.readReg64 .rcx), .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] :=
    readCallConvArgs_sysv6 rb
  rw [hargs]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToUninit dst n ∗ _) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo dst n fun oldBs hlen => ?_
  have h := memset_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    dst c oldBs rb retAddr cap halign hdf hcap
  dsimp only [FnSpecAt, memsetFnSpec, tlsRes] at h
  rw [hargs] at h; dsimp only at h
  rw [hlen] at h
  exact X86.Reaches.mono_pre (by sep_perm) h

/-! ## 5. `memcpy` & `memmove` (`memcpyAtom`, 351 B, 0 relocs) -/

set_option maxRecDepth 2000 in
private theorem memcpyAtom_len : memcpyAtom.bytes.length = 351 := rfl

private abbrev MemcpyCs (rb rb0 : X86Regs) : Prop :=
  rb.readReg64 .rbx = rb0.readReg64 .rbx ∧ rb.readReg64 .r12 = rb0.readReg64 .r12 ∧
  rb.readReg64 .r13 = rb0.readReg64 .r13 ∧ rb.readReg64 .r14 = rb0.readReg64 .r14 ∧
  rb.readReg64 .r15 = rb0.readReg64 .r15

private abbrev MemcpyPost (dst src : BitVec 64) (qSrc : Dfrac) (srcBs : List (BitVec 8))
    (rb0 : X86Regs) (retAddr : BitVec 64) (cap : Nat) : BitVec 64 → X86.SepProp :=
  fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗
    X86.regsOwn rb' ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    X86.stackBytes (rb0.readReg64 .rsp) cap ∗
    (⌜readCallConvRets sysv6Cc rb' = [.int .w64 dst]⌝ ∗
      X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs)

private theorem overwrite_copy_cover3 {dstBs srcBs : List (BitVec 8)} {n : Nat}
    (hd : dstBs.length = n) (hs : srcBs.length = n) (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    let b1 := listOverwrite dstBs 0 ((srcBs.drop 0).take 1)
    let b2 := listOverwrite b1 (n / 2) ((srcBs.drop (n / 2)).take 1)
    listOverwrite b2 (n - 1) ((srcBs.drop (n - 1)).take 1) = srcBs := by
  intro b1 b2
  have h1p : b1.take 1 = srcBs.take 1 := by
    simpa [b1] using overwrite_copy_prefix (p := 0) (off := 0) (k := 1) (hd.trans hs.symm) rfl (by omega) (by omega)
  have h2p : b2.take (n / 2 + 1) = srcBs.take (n / 2 + 1) := by
    have hb1 : b1.length = srcBs.length := by rw [listOverwrite_length (by simp [hd]; omega), hd, hs]
    have h := overwrite_copy_prefix (p := 1) (off := n / 2) (k := 1) hb1 h1p (by omega) (by omega)
    have hmax : Nat.max 1 (n / 2 + 1) = n / 2 + 1 := Nat.max_eq_right (by omega)
    rwa [hmax] at h
  have hb2 : b2.length = srcBs.length := by
    have hb1 : b1.length = n := by rw [listOverwrite_length (by simp [hd]; omega), hd]
    rw [listOverwrite_length (by simp [hb1]; omega), hb1, hs]
  let out := listOverwrite b2 (n - 1) ((srcBs.drop (n - 1)).take 1)
  have h3p : out.take (Nat.max (n / 2 + 1) (n - 1 + 1)) = srcBs.take (Nat.max (n / 2 + 1) (n - 1 + 1)) :=
    overwrite_copy_prefix (p := n / 2 + 1) (off := n - 1) (k := 1) hb2 h2p (by omega) (by omega)
  have hmax : Nat.max (n / 2 + 1) (n - 1 + 1) = n := by simp [Nat.max_def]; split <;> omega
  have hl3 : out.length = n := by dsimp only [out]; rw [listOverwrite_length (by simp [hb2, hs]; omega), hb2, hs]
  rw [hmax, show out.take n = out by rw [← hl3, List.take_length], show srcBs.take n = srcBs by rw [← hs, List.take_length]] at h3p
  exact h3p

private theorem overwrite_copy_cover4 {dstBs srcBs : List (BitVec 8)} {n k c1 : Nat}
    (hd : dstBs.length = n) (hs : srcBs.length = n)
    (hk : k ≤ n) (h4k : n ≤ 4 * k) (hc1 : c1 = if n < 2 * k then 0 else k) :
    let b1 := listOverwrite dstBs 0 ((srcBs.drop 0).take k)
    let b2 := listOverwrite b1 c1 ((srcBs.drop c1).take k)
    let b3 := listOverwrite b2 (n - k - c1) ((srcBs.drop (n - k - c1)).take k)
    listOverwrite b3 (n - k) ((srcBs.drop (n - k)).take k) = srcBs := by
  intro b1 b2 b3
  have h1p : b1.take k = srcBs.take k := by
    simpa [b1] using overwrite_copy_prefix (p := 0) (off := 0) (k := k) (hd.trans hs.symm) rfl (by omega) (by omega)
  have hb1 : b1.length = n := by rw [listOverwrite_length (by simp [hd, hs]; omega), hd]
  have h2p : b2.take (c1 + k) = srcBs.take (c1 + k) := by
    have h := overwrite_copy_prefix (p := k) (off := c1) (k := k) (hb1.trans hs.symm) h1p (by split at hc1 <;> omega) (by split at hc1 <;> omega)
    have hm : Nat.max k (c1 + k) = c1 + k := by simp []
    rwa [hm] at h
  have hb2 : b2.length = n := by rw [listOverwrite_length (by simp [hb1, hs]; split at hc1 <;> omega), hb1]
  let p3 := Nat.max (c1 + k) (n - c1)
  have h3p : b3.take p3 = srcBs.take p3 := by
    have h := overwrite_copy_prefix (p := c1 + k) (off := n - k - c1) (k := k) (hb2.trans hs.symm) h2p (by split at hc1 <;> omega) (by split at hc1 <;> omega)
    have hm : Nat.max (c1 + k) (n - k - c1 + k) = p3 := by dsimp [p3]; congr 1; split at hc1 <;> omega
    rwa [hm] at h
  have hb3 : b3.length = n := by rw [listOverwrite_length (by simp [hb2, hs]; split at hc1 <;> omega), hb2]
  let out := listOverwrite b3 (n - k) ((srcBs.drop (n - k)).take k)
  have h4p : out.take (Nat.max p3 (n - k + k)) = srcBs.take (Nat.max p3 (n - k + k)) :=
    overwrite_copy_prefix (p := p3) (off := n - k) (k := k) (hb3.trans hs.symm) h3p (by dsimp [p3]; simp [Nat.max_def]; split <;> (split at hc1 <;> omega)) (by omega)
  have hm : Nat.max p3 (n - k + k) = n := by dsimp [p3]; simp [Nat.max_def]; split <;> (try split) <;> (split at hc1 <;> omega)
  have hl4 : out.length = n := by dsimp only [out]; rw [listOverwrite_length (by simp [hb3, hs]; omega), hb3]
  rw [hm, show out.take n = out by rw [← hl4, List.take_length], show srcBs.take n = srcBs by rw [← hs, List.take_length]] at h4p
  exact h4p

private theorem overwrite_copy_ends {curBs srcBs : List (BitVec 8)} {p n : Nat}
    (hd : curBs.length = n) (hs : srcBs.length = n) (hp : curBs.take p = srcBs.take p)
    (hpGe : n - 16 ≤ p) (hpLe : p ≤ n) (h16 : 16 ≤ n) :
    listOverwrite curBs (n - 16) ((srcBs.drop (n - 16)).take 16) = srcBs := by
  let out := listOverwrite curBs (n - 16) ((srcBs.drop (n - 16)).take 16)
  have h : out.take (Nat.max p (n - 16 + 16)) = srcBs.take (Nat.max p (n - 16 + 16)) :=
    overwrite_copy_prefix (p := p) (off := n - 16) (k := 16) (hd.trans hs.symm) hp hpGe (by omega)
  have hm : Nat.max p (n - 16 + 16) = n := by simp [Nat.max_def]; split <;> omega
  have hl : out.length = n := by dsimp only [out]; rw [listOverwrite_length (by simp [hd, hs]; omega), hd]
  rw [hm, show out.take n = out by rw [← hl, List.take_length], show srcBs.take n = srcBs by rw [← hs, List.take_length]] at h
  exact h

private theorem step_pop_rbp_ret {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {atom : CodeAtom} {offPop offRet cap : Nat} {rb0 rb : X86Regs} {srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (h264 : atom.bytes.length ≤ 2 ^ 64) (hoff : offPop + 2 ≤ atom.bytes.length) (hretOff : offPop + 1 = offRet)
    (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hsubP : (atom.bytes.drop offPop).take 1 = [0x5d#8])
    (hsubR : (atom.bytes.drop offRet).take 1 = [0xc3#8])
    (hrax : rb.readReg64 .rax = dst) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 offPop)
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  have hPop := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 offPop) (bs := [0x5d#8])
    (dst := .rbp) (q := .full) (v := rb0.readReg64 .rbp) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hPop
  rw [hrsp, BitVec.sub_add_cancel, bv64_add_ofNat, hretOff] at hPop
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base atom.bytes ∗
    (X86.regsOwn rb ∗ X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := offPop) (len := 1) (by omega) h264 hsubP)
    (X86.Reaches.mono_pre (by sep_perm) hPop) ?_
  refine reclaim_pushed_slot hcap8 hcap264 (by sep_perm : _ ⊢
    (X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗
      X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp)) ∗ _) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base atom.bytes ∗
    X86.regsOwn ((rb.writeReg64 .rsp (rb0.readReg64 .rsp)).writeReg64 .rbp (rb0.readReg64 .rbp)) ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
    (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs))) ?_
  exact step_ret_finish (off := offRet) hext (by omega) h264 hsubR
    (by simp [readReg64_writeReg64_of_ne, hrax])
    (by simp [readReg64_writeReg64_of_ne, readReg64_writeReg64_self])
    (by simpa [X86Regs.writeReg64] using hdf)
    ⟨by simp [readReg64_writeReg64_of_ne, hcs.1],
     by simp [readReg64_writeReg64_self],
     by simp [readReg64_writeReg64_of_ne, hcs.2.1],
     by simp [readReg64_writeReg64_of_ne, hcs.2.2.1],
     by simp [readReg64_writeReg64_of_ne, hcs.2.2.2.1],
     by simp [readReg64_writeReg64_of_ne, hcs.2.2.2.2]⟩

/-- Fused 1-byte load+store (`movzx tmp, BYTE PTR [srcAddr]; mov BYTE PTR [dstAddr], tmp8`). -/
private theorem step_copy_b8 {cfg : RunCfg} {base dst src : BitVec 64} {qSrc : Dfrac} {atom : CodeAtom}
    {offL lenL offS lenS wOff : Nat} {subL subS : List (BitVec 8)} {tmp : Reg64} {tmp8 : Reg8}
    {srcAddr dstAddr : MemAddr} {rb : X86Regs} {curBs srcBs : List (BitVec 8)} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hoffL : offL + lenL = offS) (hoffS : offS + lenS ≤ atom.bytes.length)
    (hsubL : (atom.bytes.drop offL).take lenL = subL) (hlL : subL.length = lenL) (hpL : 1 ≤ subL.length) (h15L : subL.length ≤ 15)
    (hdecL : X86.decode subL = some (.movzx .D32 .B8 tmp (.mem srcAddr), subL.length))
    (hsubS : (atom.bytes.drop offS).take lenS = subS) (hlS : subS.length = lenS) (hpS : 1 ≤ subS.length) (h15S : subS.length ≤ 15)
    (hdecS : X86.decode subS = some (.mov .B8 (.mem dstAddr) (.reg8 tmp8), subS.length))
    (hreg8 : tmp8.toReg64 = tmp ∧ tmp8.isHigh = false)
    (hsrcBnd : wOff + 1 ≤ srcBs.length) (hsrc264 : srcBs.length ≤ 2 ^ 64)
    (hcurBnd : wOff + 1 ≤ curBs.length) (hcur264 : curBs.length ≤ 2 ^ 64)
    (haddrS : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s srcAddr subL.length = src + BitVec.ofNat 64 wOff)
    (haddrD : ∀ s : X86.State, X86Regs.ofState s = rb.writeReg64 tmp ((srcBs[wOff]'(by omega)).zeroExtend 64) →
      X86.evalAddr s dstAddr subS.length = dst + BitVec.ofNat 64 wOff)
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (offS + lenS))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeReg64 tmp ((srcBs[wOff]'(by omega)).zeroExtend 64)) ∗
        X86.ptsTo dst .full (listOverwrite curBs wOff ((srcBs.drop wOff).take 1)) ∗ X86.ptsTo src qSrc srcBs ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 offL)
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗ F) post := by
  let b := srcBs[wOff]'(by omega)
  have hwin : (srcBs.drop wOff).take 1 = [b] := by
    have hl : ((srcBs.drop wOff).take 1).length = 1 := by simp; omega
    rcases heq : (srcBs.drop wOff).take 1 with _ | ⟨x, _ | _⟩
    · simp [heq] at hl
    · have h0 := congrArg (fun l => l[0]?) heq
      simp only [List.getElem?_take, show 0 < 1 by decide, ↓reduceIte, List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem (by omega : wOff < srcBs.length), List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0; rfl
    · simp [heq] at hl
  rw [ptsTo_window_split (base := src) (off := wOff) (k := 1) hsrcBnd hsrc264, hwin]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗
    X86.ptsTo (src + BitVec.ofNat 64 wOff) qSrc [b] ∗ _)) ?_
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := base + BitVec.ofNat 64 (offL + subL.length))
    (hext _) (codeAt_noReloc_sub (by omega) h264 hsubL) hpL h15L hdecL
    (rb' := rb.writeReg64 tmp (b.zeroExtend 64)) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      have ha := haddrS s hrb
      have hr8 : s.mem.read8 (src + BitVec.ofNat 64 wOff) = b := by
        simpa [BitVec.add_zero] using hbytes 0 (by simp)
      simp only [List.length_cons, List.length_nil] at hcr
      dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOperand, readOpSize, writeRmOperand,
        CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
      rw [ha, hcr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr8, hrip, bv64_add_ofNat]
      have htz : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by
        apply BitVec.eq_of_toNat_eq
        have hb32 : b.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le b.isLt (by decide)
        have hb64 : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le b.isLt (by decide)
        simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt hb64]
      refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      change X86Regs.ofState ((s.writeReg64 tmp (((b.zeroExtend 64).truncate 32).zeroExtend 64)).setRip _) = _
      rw [htz, ← hrb]; rfl) (fun rbF hag => ?_)
  rw [X86Regs.agreeExcept_zero_iff.mp hag, hlL, hoffL]
  refine X86.Reaches.mono_pre (by
    have hj : X86.ptsTo src qSrc (srcBs.take wOff) ∗ X86.ptsTo (src + BitVec.ofNat 64 wOff) qSrc [b] ∗
        X86.ptsTo (src + BitVec.ofNat 64 (wOff + 1)) qSrc (srcBs.drop (wOff + 1)) = X86.ptsTo src qSrc srcBs := by
      rw [← hwin]; exact (ptsTo_window_split (base := src) (off := wOff) (k := 1) hsrcBnd hsrc264).symm
    rw [← hj]; sep_perm : _ ⊢ X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeReg64 tmp (b.zeroExtend 64)) ∗
      X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗ F) ?_
  refine step_store_scalar (off := offS) (len := lenS) (sub := subS) (sz := .B8) (addr := dstAddr) (src := .reg8 tmp8)
    (wOff := wOff) (rep := [b]) (val := b.zeroExtend 64) hext hoffS h264 hsubS hpS h15S hdecS rfl
    hcurBnd hcur264 haddrD
    (fun s hrb => by
      dsimp only [readOperand, CpuState.readReg8]
      rw [hreg8.2]; simp only [Bool.false_eq_true, ↓reduceIte, hreg8.1]
      rw [show s.regs.get tmp = b.zeroExtend 64 from (state_readReg64_eq hrb tmp).trans (readReg64_writeReg64_self _ _ _)]
      congr 1; apply BitVec.eq_of_toNat_eq
      have hb8 : b.toNat < 2 ^ 8 := b.isLt
      have hb64 : b.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hb8 (by decide)
      simp [BitVec.zeroExtend, BitVec.extractLsb', Nat.mod_eq_of_lt hb64])
    (fun m hcw => by
      dsimp only [writeOpSize]; rw [hcw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_write8_eq_writeBytes]
      have ht8 : (b.zeroExtend 64).truncate 8 = b := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 8 (BitVec.setWidth 64 b)).getLsbD i = _; simp [hi]
      rw [ht8]) ?_
  rw [hlS, ← hwin]; exact hk

/-- Fused 4-byte load+store (`mov tmp32, DWORD PTR [srcAddr]; mov DWORD PTR [dstAddr], tmp32`). -/
private theorem step_copy_d32 {cfg : RunCfg} {base dst src : BitVec 64} {qSrc : Dfrac} {atom : CodeAtom}
    {offL lenL offS lenS wOff : Nat} {subL subS : List (BitVec 8)} {tmp : Reg64}
    {srcAddr dstAddr : MemAddr} {rb : X86Regs} {curBs srcBs : List (BitVec 8)} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hoffL : offL + lenL = offS) (hoffS : offS + lenS ≤ atom.bytes.length)
    (hsubL : (atom.bytes.drop offL).take lenL = subL) (hlL : subL.length = lenL) (hpL : 1 ≤ subL.length) (h15L : subL.length ≤ 15)
    (hdecL : X86.decode subL = some (.mov .D32 (.reg tmp) (.mem srcAddr), subL.length))
    (hsubS : (atom.bytes.drop offS).take lenS = subS) (hlS : subS.length = lenS) (hpS : 1 ≤ subS.length) (h15S : subS.length ≤ 15)
    (hdecS : X86.decode subS = some (.mov .D32 (.mem dstAddr) (.reg tmp), subS.length))
    (hsrcBnd : wOff + 4 ≤ srcBs.length) (hsrc264 : srcBs.length ≤ 2 ^ 64)
    (hcurBnd : wOff + 4 ≤ curBs.length) (hcur264 : curBs.length ≤ 2 ^ 64)
    (haddrS : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s srcAddr subL.length = src + BitVec.ofNat 64 wOff)
    (haddrD : ∀ (v32 : BitVec 32) (s : X86.State), X86Regs.ofState s = rb.writeReg64 tmp (v32.zeroExtend 64) →
      X86.evalAddr s dstAddr subS.length = dst + BitVec.ofNat 64 wOff)
    (hk : ∀ v32 : BitVec 32, X86.Reaches cfg (base + BitVec.ofNat 64 (offS + lenS))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeReg64 tmp (v32.zeroExtend 64)) ∗
        X86.ptsTo dst .full (listOverwrite curBs wOff ((srcBs.drop wOff).take 4)) ∗ X86.ptsTo src qSrc srcBs ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 offL)
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗ F) post := by
  let win := (srcBs.drop wOff).take 4
  have hwinLen : win.length = 4 := by simp [win]; omega
  obtain ⟨v32, hle⟩ : ∃ v : BitVec 32, AsmCore.leBytes32 v = win := by
    rcases h : win with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    · simp [h] at hwinLen
    · simp [h] at hwinLen
    · simp [h] at hwinLen
    · simp [h] at hwinLen
    · refine ⟨b3 ++ b2 ++ b1 ++ b0, ?_⟩
      unfold AsmCore.leBytes32; simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append]; simp [hi, show ¬ (8 + i < 8) by omega]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]; simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 = i by omega]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]; simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega, show ¬ (24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
    · simp [h] at hwinLen
  rw [ptsTo_window_split (base := src) (off := wOff) (k := 4) hsrcBnd hsrc264]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗
    X86.ptsTo (src + BitVec.ofNat 64 wOff) qSrc win ∗ _)) ?_
  refine X86.Reaches.step_mem_read_in_ctx (nextPc := base + BitVec.ofNat 64 (offL + subL.length))
    (hext _) (codeAt_noReloc_sub (by omega) h264 hsubL) hpL h15L hdecL
    (rb' := rb.writeReg64 tmp (v32.zeroExtend 64)) (ug := 0#16) (uf := RFlagsMask.none)
    (fun s hrun hrip hrb hcr hbytes => by
      have ha := haddrS s hrb; rw [hwinLen] at hcr
      have hr32 : s.mem.read32 (src + BitVec.ofNat 64 wOff) = v32 := by
        have hb : ∀ (i : Nat) (hi : i < 4), s.mem.read8 (src + BitVec.ofNat 64 wOff + BitVec.ofNat 64 i) =
            (AsmCore.leBytes32 v32)[i]'(by simp [AsmCore.leBytes32]; exact hi) := fun i hi => by
          rw [hbytes i (by omega)]; simp only [hle]
        have g0 := hb 0 (by omega); have g1 := hb 1 (by omega); have g2 := hb 2 (by omega); have g3 := hb 3 (by omega)
        simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2 g3
        unfold AsmCore.Mem.read32; dsimp only; rw [g0, g1, g2, g3]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        by_cases c8 : i < 8
        · simp [c8]
        · by_cases c16 : i - 8 < 8
          · simp [c8, c16, show 8 + (i - 8) = i by omega]
          · by_cases c24 : i - 8 - 8 < 8
            · simp [c8, c16, c24, show 16 + (i - 8 - 8) = i by omega]
            · simp [c8, c16, c24, show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
      dsimp only [execInstPure, execInstWithSvc, readOperand, readOpSize, writeRmOperand,
        CpuState.writeRegSize, CpuState.writeReg32, OpSize.bytes]
      rw [ha, hcr]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr32, hrip, bv64_add_ofNat]
      have htz : (v32.zeroExtend 64).truncate 32 = v32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 v32)).getLsbD i = _; simp [hi]
      refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      change X86Regs.ofState ((s.writeReg64 tmp (((v32.zeroExtend 64).truncate 32).zeroExtend 64)).setRip _) = _
      rw [htz, ← hrb]; rfl) (fun rbF hag => ?_)
  rw [X86Regs.agreeExcept_zero_iff.mp hag, hlL, hoffL]
  refine X86.Reaches.mono_pre (by
    have hj := (ptsTo_window_split (base := src) (q := qSrc) (bs := srcBs) (off := wOff) (k := 4) hsrcBnd hsrc264).symm
    rw [← hj]; sep_perm : _ ⊢ X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeReg64 tmp (v32.zeroExtend 64)) ∗
      X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗ F) ?_
  have htr : (v32.zeroExtend 64).truncate 32 = v32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 v32)).getLsbD i = _; simp [hi]
  refine step_store_scalar (off := offS) (len := lenS) (sub := subS) (sz := .D32) (addr := dstAddr) (src := .reg tmp)
    (wOff := wOff) (rep := win) (val := v32.zeroExtend 64) hext hoffS h264 hsubS hpS h15S hdecS hwinLen
    hcurBnd hcur264 (haddrD v32)
    (fun s hrb => by
      dsimp only [readOperand, CpuState.readRegSize, CpuState.readReg32]
      change Except.ok (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.readReg64 tmp))) = _
      rw [state_readReg64_eq hrb tmp, readReg64_writeReg64_self, htr])
    (fun m hcw => by
      dsimp only [writeOpSize]; rw [hcw]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htr, mem_write32_eq_writeBytes, hle]) ?_
  rw [hlS]; exact hk v32

/-- Fused 16-byte SSE load+store (`movups/movaps xmm0, [srcAddr]; movups [dstAddr], xmm0`). -/
private theorem step_copy_sse16 {cfg : RunCfg} {base dst src : BitVec 64} {qSrc : Dfrac} {atom : CodeAtom}
    {offL lenL offS lenS wOff : Nat} {subL subS : List (BitVec 8)} {kindL : SseMoveKind}
    {srcAddr dstAddr : MemAddr} {rb : X86Regs} {curBs srcBs : List (BitVec 8)} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hoffL : offL + lenL = offS) (hoffS : offS + lenS ≤ atom.bytes.length)
    (hsubL : (atom.bytes.drop offL).take lenL = subL) (hlL : subL.length = lenL) (hpL : 1 ≤ subL.length) (h15L : subL.length ≤ 15)
    (hdecL : X86.decode subL = some (.sseMove128 kindL (.xmm .xmm0) (.mem srcAddr), subL.length))
    (hsubS : (atom.bytes.drop offS).take lenS = subS) (hlS : subS.length = lenS) (hpS : 1 ≤ subS.length) (h15S : subS.length ≤ 15)
    (hdecS : X86.decode subS = some (.sseMove128 .movups (.mem dstAddr) (.xmm .xmm0), subS.length))
    (hsrcBnd : wOff + 16 ≤ srcBs.length) (hsrc264 : srcBs.length ≤ 2 ^ 64)
    (hcurBnd : wOff + 16 ≤ curBs.length) (hcur264 : curBs.length ≤ 2 ^ 64)
    (haddrS : ∀ s : X86.State, X86Regs.ofState s = rb → X86.evalAddr s srcAddr subL.length = src + BitVec.ofNat 64 wOff)
    (halignS : (kindL == .movaps || kindL == .movdqa) = true → ((src + BitVec.ofNat 64 wOff) &&& 0xf#64) = 0#64)
    (haddrD : ∀ s : X86.State, (∀ r, s.readReg64 r = rb.readReg64 r) → X86.evalAddr s dstAddr subS.length = dst + BitVec.ofNat 64 wOff)
    (hk : ∀ v : BitVec 128, X86.Reaches cfg (base + BitVec.ofNat 64 (offS + lenS))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeXmm .xmm0 v) ∗
        X86.ptsTo dst .full (listOverwrite curBs wOff ((srcBs.drop wOff).take 16)) ∗ X86.ptsTo src qSrc srcBs ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 offL)
      (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗ F) post := by
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo src qSrc srcBs ∗ _) ?_
  refine step_load_sse16 (off := offL) (len := lenL) (sub := subL) (kind := kindL) (addr := srcAddr) (wOff := wOff)
    hext (by omega) h264 hsubL hpL h15L hdecL hsrcBnd hsrc264 haddrS halignS fun v hle => ?_
  rw [hlL, hoffL]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeXmm .xmm0 v) ∗ X86.ptsTo dst .full curBs ∗ _) ?_
  refine step_store_sse16 (off := offS) (len := lenS) (sub := subS) (kind := .movups) (addr := dstAddr) (wOff := wOff)
    hext hoffS h264 hsubS hpS h15S hdecS hcurBnd hcur264
    (fun s hrb => haddrD s fun r => by rw [state_readReg64_eq hrb r]; rfl) (fun h => by cases h) ?_
  rw [hlS, show (rb.writeXmm .xmm0 v).readXmm .xmm0 = v from rfl, hle]
  exact X86.Reaches.mono_pre (by sep_perm) (hk v)

/-- Final `0x153`: `movups [rsi+rdx-16]` -> `[rax+rdx-16]; pop rbp; ret` (shared by `16..63` and `≥64`). -/
private theorem memcpy_tail_153 {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n p : Nat} {curBs srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h16 : 16 ≤ n) (hn264 : n < 2 ^ 64) (hcur : curBs.length = n) (hsrc : srcBs.length = n)
    (hpre : curBs.take p = srcBs.take p) (hpGe : n - 16 ≤ p) (hpLe : p ≤ n)
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x153)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  refine step_copy_sse16 (offL := 0x153) (lenL := 5) (offS := 0x158) (lenS := 5) (wOff := n - 16)
    (subL := [0x0f#8, 0x10#8, 0x44#8, 0x16#8, 0xf0#8]) (subS := [0x0f#8, 0x11#8, 0x44#8, 0x10#8, 0xf0#8])
    (kindL := .movups) (srcAddr := { base := some .rsi, index := some (.rdx, .s1), disp := 0xfffffffffffffff0#64 })
    (dstAddr := { base := some .rax, index := some (.rdx, .s1), disp := 0xfffffffffffffff0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .rdx, hrsi, hrdx]; exact bv64_add_sub_disp src h16 hn264 _ (by decide))
    (fun h => by cases h)
    (fun s hrb => by rw [evalAddr_sib1, hrb .rax, hrb .rdx, hrax, hrdx]; exact bv64_add_sub_disp dst h16 hn264 _ (by decide))
    fun v => ?_
  rw [overwrite_copy_ends hcur hsrc hpre hpGe hpLe h16]
  exact step_pop_rbp_ret (offPop := 0x15d) (offRet := 0x15e) hext h264 (by rw [h351]; omega) rfl hcap8 hcap264
    (by decide) (by decide) hrax hrsp hdf hcs

/-- `memcpy` for `1 ≤ n ≤ 3` at `0x1c`. -/
private theorem memcpy_1_3 {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n : Nat} {dstOld srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h1 : 1 ≤ n) (h3 : n ≤ 3) (hd : dstOld.length = n) (hs : srcBs.length = n)
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x1c)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  refine step_copy_b8 (offL := 0x1c) (lenL := 3) (offS := 0x1f) (lenS := 2) (wOff := 0) (tmp := .rcx) (tmp8 := .cl)
    (subL := [0x0f#8, 0xb6#8, 0x0e#8]) (subS := [0x88#8, 0x08#8])
    (srcAddr := baseDispAddr .rsi 0#64) (dstAddr := baseDispAddr .rax 0#64)
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) ⟨rfl, rfl⟩
    (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rsi, hrsi])
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rax, readReg64_writeReg64_of_ne _ _ (by decide), hrax]) ?_
  let rb1 := rb.writeReg64 .rcx ((srcBs[0]'(by omega)).zeroExtend 64)
  have hMov := step_mov_reg64_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x21) (bs := [0x48#8, 0x89#8, 0xd1#8])
    (dst := .rcx) (src := .rdx) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMov; rw [bv64_add_ofNat base 0x21 3] at hMov
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x21) (len := 3) (sub := [0x48#8, 0x89#8, 0xd1#8]) (by rw [h351]; omega) h264 (by decide)) hMov ?_
  refine step_shift_imm (off := 0x24) (len := 3) (sub := [0x48#8, 0xd1#8, 0xe9#8]) (op := .shr) (sz := .Q64)
    (r := .rcx) (sc := .one) (k := 1) hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide)
    (Or.inr rfl) (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) fun rb3 hag3 => ?_
  have hrcx3 : rb3.readReg64 .rcx = BitVec.ofNat 64 (n / 2) := by
    rw [agreeExcept_readReg64 hag3 .rcx, readReg64_writeReg64_self]
    dsimp only [shiftVal]
    rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ _ (by decide), hrdx]
    apply BitVec.eq_of_toNat_eq; rw [bv64_toNat_shr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n / 2 < 2 ^ 64)]
  have hk3 : ∀ r, r ≠ .rcx → rb3.readReg64 r = rb.readReg64 r := fun r hne => by
    rw [agreeExcept_readReg64 hag3 r, readReg64_writeReg64_of_ne _ _ hne.symm,
      readReg64_writeReg64_of_ne _ _ hne.symm, readReg64_writeReg64_of_ne _ _ hne.symm]
  have hb1Len : (listOverwrite dstOld 0 ((srcBs.drop 0).take 1)).length = n := by
    rw [listOverwrite_length (by simp [hd, hs]; omega), hd]
  refine step_copy_b8 (offL := 0x27) (lenL := 4) (offS := 0x2b) (lenS := 4) (wOff := n / 2) (tmp := .rdi) (tmp8 := .dil)
    (subL := [0x0f#8, 0xb6#8, 0x3c#8, 0x0e#8]) (subS := [0x40#8, 0x88#8, 0x3c#8, 0x08#8])
    (srcAddr := { base := some .rsi, index := some (.rcx, .s1), disp := 0#64 })
    (dstAddr := { base := some .rax, index := some (.rcx, .s1), disp := 0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) ⟨rfl, rfl⟩
    (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .rcx, hk3 _ (by decide), hrsi, hrcx3, BitVec.add_zero])
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rax, state_readReg64_eq hrb .rcx, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk3 _ (by decide), hrax, hrcx3, BitVec.add_zero]) ?_
  have hb2Len : (listOverwrite (listOverwrite dstOld 0 ((srcBs.drop 0).take 1)) (n / 2) ((srcBs.drop (n / 2)).take 1)).length = n := by
    rw [listOverwrite_length (by simp [hs]; omega), hb1Len]
  refine step_copy_b8 (offL := 0x2f) (lenL := 5) (offS := 0x34) (lenS := 4) (wOff := n - 1) (tmp := .rcx) (tmp8 := .cl)
    (subL := [0x0f#8, 0xb6#8, 0x4c#8, 0x16#8, 0xff#8]) (subS := [0x88#8, 0x4c#8, 0x10#8, 0xff#8])
    (srcAddr := { base := some .rsi, index := some (.rdx, .s1), disp := 0xffffffffffffffff#64 })
    (dstAddr := { base := some .rax, index := some (.rdx, .s1), disp := 0xffffffffffffffff#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) ⟨rfl, rfl⟩
    (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .rdx, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk3 _ (by decide), hk3 _ (by decide), hrsi, hrdx]; exact bv64_add_sub_disp src h1 (by omega) _ (by decide))
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rax, state_readReg64_eq hrb .rdx, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk3 _ (by decide), hk3 _ (by decide), hrax, hrdx]; exact bv64_add_sub_disp dst h1 (by omega) _ (by decide)) ?_
  rw [overwrite_copy_cover3 hd hs h1 h3]
  let rb5 := (rb3.writeReg64 .rdi ((srcBs[n / 2]'(by omega)).zeroExtend 64)).writeReg64 .rcx ((srcBs[n - 1]'(by omega)).zeroExtend 64)
  have hk5 : ∀ r, r ≠ .rcx → r ≠ .rdi → rb5.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    dsimp only [rb5]; rw [readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h2.symm, hk3 r h1]
  exact step_pop_rbp_ret (offPop := 0x38) (offRet := 0x39) hext h264 (by rw [h351]; omega) rfl hcap8 hcap264
    (by decide) (by decide) ((hk5 .rax (by decide) (by decide)).trans hrax)
    ((hk5 .rsp (by decide) (by decide)).trans hrsp) ((agreeExcept_df hag3).trans hdf)
    ⟨(hk5 .rbx (by decide) (by decide)).trans hcs.1, (hk5 .r12 (by decide) (by decide)).trans hcs.2.1,
     (hk5 .r13 (by decide) (by decide)).trans hcs.2.2.1, (hk5 .r14 (by decide) (by decide)).trans hcs.2.2.2.1,
     (hk5 .r15 (by decide) (by decide)).trans hcs.2.2.2.2⟩

/-- `memcpy` for `4 ≤ n ≤ 15` at `0x69`. -/
private theorem memcpy_4_15 {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n : Nat} {dstOld srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h4 : 4 ≤ n) (h15 : n ≤ 15) (hd : dstOld.length = n) (hs : srcBs.length = n)
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x69)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  have hMov := step_mov_reg32_reg32 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x69) (bs := [0x89#8, 0xd1#8])
    (dst := .rcx) (src := .rdx) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMov; rw [bv64_add_ofNat base 0x69 2] at hMov
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x69) (len := 2) (sub := [0x89#8, 0xd1#8]) (by rw [h351]; omega) h264 (by decide)) hMov ?_
  refine step_shift_imm (off := 0x6b) (len := 2) (sub := [0xd1#8, 0xe9#8]) (op := .shr) (sz := .D32)
    (r := .rcx) (sc := .one) (k := 1) hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide)
    (Or.inr rfl) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) fun rb2 hag2 => ?_
  refine step_and32_imm (off := 0x6d) (len := 3) (sub := [0x83#8, 0xe1#8, 0x04#8]) (r := .rcx) (imm := 4#64)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb3 hag3 => ?_
  let c1 : Nat := if n < 8 then 0 else 4
  have hrcx3 : rb3.readReg64 .rcx = BitVec.ofNat 64 c1 := by
    rw [agreeExcept_readReg64 hag3 .rcx, readReg64_setRFlags, readReg64_writeReg64_self,
      agreeExcept_readReg64 hag2 .rcx, readReg64_writeReg64_self]
    dsimp only [shiftVal]
    rw [readReg64_writeReg64_self, show (rb.readReg64 .rdx).truncate 32 = BitVec.ofNat 32 n by
      rw [hrdx]; apply BitVec.eq_of_toNat_eq; change (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = (BitVec.ofNat 32 n).toNat
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]]
    have hsw1 : ((BitVec.ofNat 32 n).zeroExtend 64).truncate 32 = BitVec.ofNat 32 n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi]
    rw [hsw1]
    have hsw2 : ((BitVec.ofNat 32 n >>> 1).zeroExtend 64).truncate 32 = BitVec.ofNat 32 n >>> 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi, show 1 + i < 64 by omega]
    rw [hsw2]
    apply BitVec.eq_of_toNat_eq
    rw [show (BitVec.zeroExtend 64 (BitVec.ofNat 32 n >>> 1 &&& (4#64).truncate 32)).toNat =
        ((BitVec.ofNat 32 n >>> 1) &&& (4#64).truncate 32).toNat % 2 ^ 64 by
      change (BitVec.setWidth 64 _).toNat = _; rw [BitVec.toNat_setWidth]]
    rw [BitVec.toNat_and, show ((4#64 : BitVec 64).truncate 32).toNat = 4 by decide,
      show (BitVec.ofNat 32 n >>> 1).toNat = n / 2 by rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [c1]; split <;> omega : c1 < 2 ^ 64)]
    dsimp only [c1]
    have hcases : ∀ k ≤ 15, 4 ≤ k → (k / 2 &&& 4) % 2 ^ 64 = if k < 8 then 0 else 4 := by decide
    exact hcases n h15 h4
  have hk3 : ∀ r, r ≠ .rcx → rb3.readReg64 r = rb.readReg64 r := fun r hne => by
    rw [agreeExcept_readReg64 hag3 r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ hne.symm,
      agreeExcept_readReg64 hag2 r, readReg64_writeReg64_of_ne _ _ hne.symm, readReg64_writeReg64_of_ne _ _ hne.symm]
  refine step_lea_any (off := 0x70) (len := 4) (sub := [0x48#8, 0x8d#8, 0x7a#8, 0xfc#8]) (dst := .rdi)
    (addr := baseDispAddr .rdx 0xfffffffffffffffc#64) (val := BitVec.ofNat 64 (n - 4))
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by
      dsimp only [evalEffectiveOffset, baseDispAddr]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      rw [state_readReg64_eq hrb .rdx, hk3 _ (by decide), hrdx]
      have := bv64_add_sub_disp 0#64 (n := n) (k := 4) h4 (by omega) 0xfffffffffffffffc#64 (by decide)
      simpa [BitVec.zero_add] using this) ?_
  refine step_addsub64_reg (off := 0x74) (len := 3) (sub := [0x48#8, 0x29#8, 0xcf#8]) (op := .sub) (dst := .rdi) (src := .rcx)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) ?_
  dsimp only; simp only [show (AluOp.sub == AluOp.add) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ _ (by decide : Reg64.rdi ≠ Reg64.rcx), hrcx3]
  have hsubDi : BitVec.ofNat 64 (n - 4) - BitVec.ofNat 64 c1 = BitVec.ofNat 64 (n - 4 - c1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    dsimp [c1] at *; split <;> omega
  rw [hsubDi]
  generalize hrf5 : (computeSub .Q64 (BitVec.ofNat 64 (n - 4)) (BitVec.ofNat 64 c1) false (rb3.writeReg64 .rdi (BitVec.ofNat 64 (n - 4))).rflags.df).2 = rf5
  have hdf5 : rf5.df = rb0.rflags.df := by
    rw [← hrf5]; change rb3.rflags.df = _; rw [agreeExcept_df hag3]; change rb2.rflags.df = _
    rw [agreeExcept_df hag2]; exact hdf
  let rb5 := ((rb3.writeReg64 .rdi (BitVec.ofNat 64 (n - 4))).writeReg64 .rdi (BitVec.ofNat 64 (n - 4 - c1))).setRFlags rf5
  have hk5 : ∀ r, r ≠ .rcx → r ≠ .rdi → rb5.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    dsimp only [rb5]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_writeReg64_of_ne _ _ h2.symm, hk3 r h1]
  have hrcx5 : rb5.readReg64 .rcx = BitVec.ofNat 64 c1 := by
    dsimp only [rb5]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hrcx3]
  have hrdi5 : rb5.readReg64 .rdi = BitVec.ofNat 64 (n - 4 - c1) := by
    dsimp only [rb5]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
  refine step_copy_d32 (offL := 0x77) (lenL := 3) (offS := 0x7a) (lenS := 3) (wOff := 0) (tmp := .r8)
    (subL := [0x44#8, 0x8b#8, 0x06#8]) (subS := [0x44#8, 0x89#8, 0x00#8])
    (srcAddr := baseDispAddr .rsi 0#64) (dstAddr := baseDispAddr .rax 0#64)
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rsi, hk5 _ (by decide) (by decide), hrsi])
    (fun v s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rax, readReg64_writeReg64_of_ne _ _ (by decide), hk5 _ (by decide) (by decide), hrax])
    fun v1 => ?_
  have hb1 : (listOverwrite dstOld 0 ((srcBs.drop 0).take 4)).length = n := by rw [listOverwrite_length (by simp [hd, hs]; omega), hd]
  refine step_copy_d32 (offL := 0x7d) (lenL := 4) (offS := 0x81) (lenS := 4) (wOff := c1) (tmp := .r8)
    (subL := [0x44#8, 0x8b#8, 0x04#8, 0x0e#8]) (subS := [0x44#8, 0x89#8, 0x04#8, 0x08#8])
    (srcAddr := { base := some .rsi, index := some (.rcx, .s1), disp := 0#64 })
    (dstAddr := { base := some .rax, index := some (.rcx, .s1), disp := 0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by by_cases hlt : n < 8 <;> simp [c1, hlt] <;> omega) (by omega) (by by_cases hlt : n < 8 <;> simp [c1, hlt] <;> omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .rcx, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk5 _ (by decide) (by decide), hrsi, hrcx5, BitVec.add_zero])
    (fun v s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rax, state_readReg64_eq hrb .rcx, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk5 _ (by decide) (by decide), hrax, hrcx5, BitVec.add_zero])
    fun v2 => ?_
  have hb2 : (listOverwrite (listOverwrite dstOld 0 ((srcBs.drop 0).take 4)) c1 ((srcBs.drop c1).take 4)).length = n := by
    rw [listOverwrite_length (by simp [hs]; by_cases hlt : n < 8 <;> simp [c1, hlt] <;> omega), hb1]
  refine step_copy_d32 (offL := 0x85) (lenL := 3) (offS := 0x88) (lenS := 3) (wOff := n - 4 - c1) (tmp := .rcx)
    (subL := [0x8b#8, 0x0c#8, 0x3e#8]) (subS := [0x89#8, 0x0c#8, 0x38#8])
    (srcAddr := { base := some .rsi, index := some (.rdi, .s1), disp := 0#64 })
    (dstAddr := { base := some .rax, index := some (.rdi, .s1), disp := 0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by by_cases hlt : n < 8 <;> simp [c1, hlt] <;> omega) (by omega) (by by_cases hlt : n < 8 <;> simp [c1, hlt] <;> omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .rdi, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk5 _ (by decide) (by decide), hrsi, hrdi5, BitVec.add_zero])
    (fun v s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rax, state_readReg64_eq hrb .rdi, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk5 _ (by decide) (by decide), hrax, hrdi5, BitVec.add_zero])
    fun v3 => ?_
  have hb3 : (listOverwrite (listOverwrite (listOverwrite dstOld 0 ((srcBs.drop 0).take 4)) c1 ((srcBs.drop c1).take 4)) (n - 4 - c1) ((srcBs.drop (n - 4 - c1)).take 4)).length = n := by
    rw [listOverwrite_length (by simp [hs]; by_cases hlt : n < 8 <;> simp [c1, hlt] <;> omega), hb2]
  refine step_copy_d32 (offL := 0x8b) (lenL := 4) (offS := 0x8f) (lenS := 4) (wOff := n - 4) (tmp := .rcx)
    (subL := [0x8b#8, 0x4c#8, 0x16#8, 0xfc#8]) (subS := [0x89#8, 0x4c#8, 0x10#8, 0xfc#8])
    (srcAddr := { base := some .rsi, index := some (.rdx, .s1), disp := 0xfffffffffffffffc#64 })
    (dstAddr := { base := some .rax, index := some (.rdx, .s1), disp := 0xfffffffffffffffc#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .rdx, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk5 _ (by decide) (by decide), hk5 _ (by decide) (by decide), hrsi, hrdx]; exact bv64_add_sub_disp src h4 (by omega) _ (by decide))
    (fun v s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rax, state_readReg64_eq hrb .rdx, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk5 _ (by decide) (by decide), hk5 _ (by decide) (by decide), hrax, hrdx]; exact bv64_add_sub_disp dst h4 (by omega) _ (by decide))
    fun v4 => ?_
  rw [overwrite_copy_cover4 (k := 4) (c1 := c1) hd hs h4 (by omega) rfl]
  have hkF : ∀ r, r ≠ .rcx → r ≠ .rdi → r ≠ .r8 →
      ((((rb5.writeReg64 .r8 (v1.zeroExtend 64)).writeReg64 .r8 (v2.zeroExtend 64)).writeReg64 .rcx (v3.zeroExtend 64)).writeReg64 .rcx (v4.zeroExtend 64)).readReg64 r = rb.readReg64 r := fun r h1 h2 h3 => by
    rw [readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h1.symm,
      readReg64_writeReg64_of_ne _ _ h3.symm, readReg64_writeReg64_of_ne _ _ h3.symm, hk5 r h1 h2]
  exact step_pop_rbp_ret (offPop := 0x93) (offRet := 0x94) hext h264 (by rw [h351]; omega) rfl hcap8 hcap264
    (by decide) (by decide) ((hkF .rax (by decide) (by decide) (by decide)).trans hrax)
    ((hkF .rsp (by decide) (by decide) (by decide)).trans hrsp) hdf5
    ⟨(hkF .rbx (by decide) (by decide) (by decide)).trans hcs.1, (hkF .r12 (by decide) (by decide) (by decide)).trans hcs.2.1,
     (hkF .r13 (by decide) (by decide) (by decide)).trans hcs.2.2.1, (hkF .r14 (by decide) (by decide) (by decide)).trans hcs.2.2.2.1,
     (hkF .r15 (by decide) (by decide) (by decide)).trans hcs.2.2.2.2⟩

/-- `memcpy` for `16 ≤ n ≤ 63` at `0x40`. -/
private theorem memcpy_16_63 {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n : Nat} {dstOld srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h16 : 16 ≤ n) (h63 : n ≤ 63) (hd : dstOld.length = n) (hs : srcBs.length = n)
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x40)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  have hMov := step_mov_reg32_reg32 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x40) (bs := [0x89#8, 0xd1#8])
    (dst := .rcx) (src := .rdx) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMov; rw [bv64_add_ofNat base 0x40 2] at hMov
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x40) (len := 2) (sub := [0x89#8, 0xd1#8]) (by rw [h351]; omega) h264 (by decide)) hMov ?_
  refine step_shift_imm (off := 0x42) (len := 2) (sub := [0xd1#8, 0xe9#8]) (op := .shr) (sz := .D32)
    (r := .rcx) (sc := .one) (k := 1) hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide)
    (Or.inr rfl) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) fun rb2 hag2 => ?_
  refine step_and32_imm (off := 0x44) (len := 3) (sub := [0x83#8, 0xe1#8, 0x10#8]) (r := .rcx) (imm := 0x10#64)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb3 hag3 => ?_
  let c1 : Nat := if n < 32 then 0 else 16
  have hrcx3 : rb3.readReg64 .rcx = BitVec.ofNat 64 c1 := by
    rw [agreeExcept_readReg64 hag3 .rcx, readReg64_setRFlags, readReg64_writeReg64_self,
      agreeExcept_readReg64 hag2 .rcx, readReg64_writeReg64_self]
    dsimp only [shiftVal]
    rw [readReg64_writeReg64_self, show (rb.readReg64 .rdx).truncate 32 = BitVec.ofNat 32 n by
      rw [hrdx]; apply BitVec.eq_of_toNat_eq; change (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = (BitVec.ofNat 32 n).toNat
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]]
    have hsw1 : ((BitVec.ofNat 32 n).zeroExtend 64).truncate 32 = BitVec.ofNat 32 n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi]
    rw [hsw1]
    have hsw2 : ((BitVec.ofNat 32 n >>> 1).zeroExtend 64).truncate 32 = BitVec.ofNat 32 n >>> 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi, show 1 + i < 64 by omega]
    rw [hsw2]
    apply BitVec.eq_of_toNat_eq
    rw [show (BitVec.zeroExtend 64 (BitVec.ofNat 32 n >>> 1 &&& (0x10#64).truncate 32)).toNat =
        ((BitVec.ofNat 32 n >>> 1) &&& (0x10#64).truncate 32).toNat % 2 ^ 64 by
      change (BitVec.setWidth 64 _).toNat = _; rw [BitVec.toNat_setWidth]]
    rw [BitVec.toNat_and, show ((0x10#64 : BitVec 64).truncate 32).toNat = 16 by decide,
      show (BitVec.ofNat 32 n >>> 1).toNat = n / 2 by rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [c1]; split <;> omega : c1 < 2 ^ 64)]
    dsimp only [c1]
    have hcases : ∀ k ≤ 63, 16 ≤ k → (k / 2 &&& 16) % 2 ^ 64 = if k < 32 then 0 else 16 := by decide
    exact hcases n h63 h16
  have hk3 : ∀ r, r ≠ .rcx → rb3.readReg64 r = rb.readReg64 r := fun r hne => by
    rw [agreeExcept_readReg64 hag3 r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ hne.symm,
      agreeExcept_readReg64 hag2 r, readReg64_writeReg64_of_ne _ _ hne.symm, readReg64_writeReg64_of_ne _ _ hne.symm]
  refine step_lea_any (off := 0x47) (len := 4) (sub := [0x48#8, 0x8d#8, 0x7a#8, 0xf0#8]) (dst := .rdi)
    (addr := baseDispAddr .rdx 0xfffffffffffffff0#64) (val := BitVec.ofNat 64 (n - 16))
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by
      dsimp only [evalEffectiveOffset, baseDispAddr]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      rw [state_readReg64_eq hrb .rdx, hk3 _ (by decide), hrdx]
      have := bv64_add_sub_disp 0#64 (n := n) (k := 16) h16 (by omega) 0xfffffffffffffff0#64 (by decide)
      simpa [BitVec.zero_add] using this) ?_
  refine step_addsub64_reg (off := 0x4b) (len := 3) (sub := [0x48#8, 0x29#8, 0xcf#8]) (op := .sub) (dst := .rdi) (src := .rcx)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) ?_
  dsimp only; simp only [show (AluOp.sub == AluOp.add) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ _ (by decide : Reg64.rdi ≠ Reg64.rcx), hrcx3]
  have hsubDi : BitVec.ofNat 64 (n - 16) - BitVec.ofNat 64 c1 = BitVec.ofNat 64 (n - 16 - c1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    dsimp [c1] at *; split <;> omega
  rw [hsubDi]
  generalize hrf5 : (computeSub .Q64 (BitVec.ofNat 64 (n - 16)) (BitVec.ofNat 64 c1) false (rb3.writeReg64 .rdi (BitVec.ofNat 64 (n - 16))).rflags.df).2 = rf5
  have hdf5 : rf5.df = rb0.rflags.df := by
    rw [← hrf5]; change rb3.rflags.df = _; rw [agreeExcept_df hag3]; change rb2.rflags.df = _
    rw [agreeExcept_df hag2]; exact hdf
  let rb5 := ((rb3.writeReg64 .rdi (BitVec.ofNat 64 (n - 16))).writeReg64 .rdi (BitVec.ofNat 64 (n - 16 - c1))).setRFlags rf5
  have hk5 : ∀ r, r ≠ .rcx → r ≠ .rdi → rb5.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    dsimp only [rb5]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_writeReg64_of_ne _ _ h2.symm, hk3 r h1]
  have hrcx5 : rb5.readReg64 .rcx = BitVec.ofNat 64 c1 := by
    dsimp only [rb5]; rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hrcx3]
  have hrdi5 : rb5.readReg64 .rdi = BitVec.ofNat 64 (n - 16 - c1) := by
    dsimp only [rb5]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
  refine step_copy_sse16 (offL := 0x4e) (lenL := 3) (offS := 0x51) (lenS := 3) (wOff := 0) (kindL := .movups)
    (subL := [0x0f#8, 0x10#8, 0x06#8]) (subS := [0x0f#8, 0x11#8, 0x00#8])
    (srcAddr := baseDispAddr .rsi 0#64) (dstAddr := baseDispAddr .rax 0#64)
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rsi, hk5 _ (by decide) (by decide), hrsi])
    (fun h => by cases h)
    (fun s hrb => by rw [evalAddr_baseDisp, hrb .rax, hk5 _ (by decide) (by decide), hrax]) fun v1 => ?_
  have hb1 : (listOverwrite dstOld 0 ((srcBs.drop 0).take 16)).length = n := by rw [listOverwrite_length (by simp [hd, hs]; omega), hd]
  refine step_copy_sse16 (offL := 0x54) (lenL := 4) (offS := 0x58) (lenS := 4) (wOff := c1) (kindL := .movups)
    (subL := [0x0f#8, 0x10#8, 0x04#8, 0x0e#8]) (subS := [0x0f#8, 0x11#8, 0x04#8, 0x08#8])
    (srcAddr := { base := some .rsi, index := some (.rcx, .s1), disp := 0#64 })
    (dstAddr := { base := some .rax, index := some (.rcx, .s1), disp := 0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega) (by omega) (by by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .rcx]; change rb5.readReg64 .rsi + rb5.readReg64 .rcx + 0#64 = _; rw [hk5 _ (by decide) (by decide), hrsi, hrcx5, BitVec.add_zero])
    (fun h => by cases h)
    (fun s hrb => by rw [evalAddr_sib1, hrb .rax, hrb .rcx]; change rb5.readReg64 .rax + rb5.readReg64 .rcx + 0#64 = _; rw [hk5 _ (by decide) (by decide), hrax, hrcx5, BitVec.add_zero]) fun v2 => ?_
  have hb2 : (listOverwrite (listOverwrite dstOld 0 ((srcBs.drop 0).take 16)) c1 ((srcBs.drop c1).take 16)).length = n := by
    rw [listOverwrite_length (by simp [hs]; by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega), hb1]
  refine step_copy_sse16 (offL := 0x5c) (lenL := 4) (offS := 0x60) (lenS := 4) (wOff := n - 16 - c1) (kindL := .movups)
    (subL := [0x0f#8, 0x10#8, 0x04#8, 0x3e#8]) (subS := [0x0f#8, 0x11#8, 0x04#8, 0x38#8])
    (srcAddr := { base := some .rsi, index := some (.rdi, .s1), disp := 0#64 })
    (dstAddr := { base := some .rax, index := some (.rdi, .s1), disp := 0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega) (by omega) (by by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .rdi]; change rb5.readReg64 .rsi + rb5.readReg64 .rdi + 0#64 = _; rw [hk5 _ (by decide) (by decide), hrsi, hrdi5, BitVec.add_zero])
    (fun h => by cases h)
    (fun s hrb => by rw [evalAddr_sib1, hrb .rax, hrb .rdi]; change rb5.readReg64 .rax + rb5.readReg64 .rdi + 0#64 = _; rw [hk5 _ (by decide) (by decide), hrax, hrdi5, BitVec.add_zero]) fun v3 => ?_
  let rb8 := ((rb5.writeXmm .xmm0 v1).writeXmm .xmm0 v2).writeXmm .xmm0 v3
  have hJmp := step_jmp_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x64) (bs := [0xe9#8, 0xea#8, 0x00#8, 0x00#8, 0x00#8])
    (disp := 0xea#64) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hJmp
  rw [show base + BitVec.ofNat 64 0x64 + BitVec.ofNat 64 5 + 0xea#64 = base + BitVec.ofNat 64 0x153 by
    rw [bv64_add_ofNat base 0x64 5, bv64_add_ofNat]] at hJmp
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x64) (len := 5) (sub := [0xe9#8, 0xea#8, 0x00#8, 0x00#8, 0x00#8]) (by rw [h351]; omega) h264 (by decide)) hJmp ?_
  have hb3 : (listOverwrite (listOverwrite (listOverwrite dstOld 0 ((srcBs.drop 0).take 16)) c1 ((srcBs.drop c1).take 16)) (n - 16 - c1) ((srcBs.drop (n - 16 - c1)).take 16)).length = n := by
    rw [listOverwrite_length (by simp [hs]; by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega), hb2]
  let p3 := Nat.max (c1 + 16) (n - c1)
  have hpre3 : (listOverwrite (listOverwrite (listOverwrite dstOld 0 ((srcBs.drop 0).take 16)) c1 ((srcBs.drop c1).take 16)) (n - 16 - c1) ((srcBs.drop (n - 16 - c1)).take 16)).take p3 = srcBs.take p3 := by
    have h1p : (listOverwrite dstOld 0 ((srcBs.drop 0).take 16)).take 16 = srcBs.take 16 := by
      simpa using overwrite_copy_prefix (p := 0) (off := 0) (k := 16) (hd.trans hs.symm) rfl (by omega) (by omega)
    have h2p : (listOverwrite (listOverwrite dstOld 0 ((srcBs.drop 0).take 16)) c1 ((srcBs.drop c1).take 16)).take (c1 + 16) = srcBs.take (c1 + 16) := by
      have h := overwrite_copy_prefix (p := 16) (off := c1) (k := 16) (hb1.trans hs.symm) h1p (by dsimp [c1]; split <;> omega) (by dsimp [c1]; split <;> omega)
      have hm : Nat.max 16 (c1 + 16) = c1 + 16 := by simp []
      rwa [hm] at h
    have h := overwrite_copy_prefix (p := c1 + 16) (off := n - 16 - c1) (k := 16) (hb2.trans hs.symm) h2p (by by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega) (by by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega)
    have hm : Nat.max (c1 + 16) (n - 16 - c1 + 16) = p3 := by dsimp [p3]; congr 1; by_cases hlt : n < 32 <;> simp [c1, hlt] <;> omega
    rwa [hm] at h
  exact memcpy_tail_153 (p := p3) hext h264 h351 hcap8 hcap264 h16 (by omega) hb3 hs hpre3
    (by dsimp [p3]; simp [Nat.max_def]; by_cases hlt : n < 32 <;> simp [c1, hlt] <;> (try split) <;> omega)
    (by dsimp [p3]; simp [Nat.max_def]; by_cases hlt : n < 32 <;> simp [c1, hlt] <;> (try split) <;> omega)
    ((hk5 .rax (by decide) (by decide)).trans hrax) ((hk5 .rsi (by decide) (by decide)).trans hrsi)
    ((hk5 .rdx (by decide) (by decide)).trans hrdx) ((hk5 .rsp (by decide) (by decide)).trans hrsp) hdf5
    ⟨(hk5 .rbx (by decide) (by decide)).trans hcs.1, (hk5 .r12 (by decide) (by decide)).trans hcs.2.1,
     (hk5 .r13 (by decide) (by decide)).trans hcs.2.2.1, (hk5 .r14 (by decide) (by decide)).trans hcs.2.2.2.1,
     (hk5 .r15 (by decide) (by decide)).trans hcs.2.2.2.2⟩

private theorem evalCond_ja_subFlags (a b : BitVec 64) (df : Bool) :
    evalCond .a (computeSub .Q64 a b false df).2 = decide (b < a) := by
  have hbe := evalCond_jbe_subFlags a b df
  dsimp only [evalCond] at hbe ⊢
  rw [← Bool.not_or, hbe]
  by_cases h : b.toNat < a.toNat
  · have h1 : b < a := BitVec.lt_def.mpr h
    have h2 : ¬ (a ≤ b) := fun hle => by have := BitVec.le_def.mp hle; omega
    simp [h1, h2]
  · have h1 : ¬ (b < a) := fun hlt => h (BitVec.lt_def.mp hlt)
    have h2 : a ≤ b := BitVec.le_def.mpr (by omega)
    simp [h1, h2]

private theorem bv64_align16_of_lead (src : BitVec 64) (k : Nat) :
    ((src + BitVec.ofNat 64 (16 - src.toNat % 16 + 16 * k)) &&& 0xf#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, show (0xf#64 : BitVec 64).toNat = 15 by decide,
    show (0#64 : BitVec 64).toNat = 0 by decide, Nat.and_two_pow_sub_one_eq_mod _ 4]
  have h16 : 16 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ h16, Nat.add_mod, Nat.mod_mod_of_dvd _ h16]
  omega

private theorem memcpyCs_of_eq {rb rb' rb0 : X86Regs} (hcs : MemcpyCs rb rb0)
    (h1 : rb'.readReg64 .rbx = rb.readReg64 .rbx) (h2 : rb'.readReg64 .r12 = rb.readReg64 .r12)
    (h3 : rb'.readReg64 .r13 = rb.readReg64 .r13) (h4 : rb'.readReg64 .r14 = rb.readReg64 .r14)
    (h5 : rb'.readReg64 .r15 = rb.readReg64 .r15) : MemcpyCs rb' rb0 :=
  ⟨h1.trans hcs.1, h2.trans hcs.2.1, h3.trans hcs.2.2.1, h4.trans hcs.2.2.2.1, h5.trans hcs.2.2.2.2⟩

/-- Generic `add r, imm` step inside a no-reloc atom. -/
private theorem step_add64_imm_atom {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {r : Reg64} {imm : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub) (hl : sub.length = len) (hp : 1 ≤ sub.length) (h15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.alu .add .Q64 (.reg r) (.imm imm), sub.length))
    (hk : ∀ rb' : X86Regs, (∀ q, q ≠ r → rb'.readReg64 q = rb.readReg64 q) →
      rb'.readReg64 r = rb.readReg64 r + imm → rb'.rflags.df = rb.rflags.df →
      X86.Reaches cfg (base + BitVec.ofNat 64 (off + len)) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post := by
  have h := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (bs := sub) (r := r) (imm := imm) (rb := rb)
    (hext _) hp h15 hdec
  rw [hl, bv64_add_ofNat] at h
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub hoff h264 hsub) h ?_
  exact hk _ (fun q hne => by simp [readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ hne.symm])
    (by simp [readReg64_setRFlags, readReg64_writeReg64_self]) (by rw [setRFlags_rflags, computeAdd_df])

/-- Generic `cmp r, imm; jcc` step inside a no-reloc atom. -/
private theorem step_cmp64_imm_jcc {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {offC lenC offJ lenJ : Nat} {subC subJ : List (BitVec 8)} {r : Reg64} {imm disp : BitVec 64}
    {cc : CondCode} {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hCJ : offC + lenC = offJ) (hoffJ : offJ + lenJ ≤ atom.bytes.length)
    (hsubC : (atom.bytes.drop offC).take lenC = subC) (hlC : subC.length = lenC) (hpC : 1 ≤ subC.length) (h15C : subC.length ≤ 15)
    (hdecC : X86.decode subC = some (.alu .cmp .Q64 (.reg r) (.imm imm), subC.length))
    (hsubJ : (atom.bytes.drop offJ).take lenJ = subJ) (hlJ : subJ.length = lenJ) (hpJ : 1 ≤ subJ.length) (h15J : subJ.length ≤ 15)
    (hdecJ : X86.decode subJ = some (.jccRel cc disp, subJ.length))
    (hk : ∀ rb' : X86Regs, (∀ q, rb'.readReg64 q = rb.readReg64 q) → rb'.rflags.df = rb.rflags.df →
      X86.Reaches cfg (if X86.evalCond cc (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
        then base + BitVec.ofNat 64 (offJ + lenJ) + disp else base + BitVec.ofNat 64 (offJ + lenJ))
        (X86.codeAt base atom.bytes ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 offC) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post := by
  have hC := step_cmp_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 offC) (bs := subC) (r := r) (imm := imm) (rb := rb)
    (hext _) hpC h15C hdecC
  rw [hlC, bv64_add_ofNat, hCJ] at hC
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (by omega) h264 hsubC) hC ?_
  let rb1 := rb.setRFlags (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2
  have hJ := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 offJ) (bs := subJ) (cc := cc) (disp := disp) (rb := rb1)
    (hext _) hpJ h15J hdecJ
  rw [hlJ, bv64_add_ofNat] at hJ
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub hoffJ h264 hsubJ) hJ ?_
  exact hk rb1 (fun _ => rfl) (by dsimp only [rb1]; rw [setRFlags_rflags, computeSub_df])

/-- Generic `mov r32d, imm32` step inside a no-reloc atom. -/
private theorem step_mov32_imm_atom {cfg : RunCfg} {base : BitVec 64} {atom : CodeAtom}
    {off len : Nat} {sub : List (BitVec 8)} {r : Reg64} {imm : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (hoff : off + len ≤ atom.bytes.length) (h264 : atom.bytes.length ≤ 2 ^ 64)
    (hsub : (atom.bytes.drop off).take len = sub) (hl : sub.length = len) (hp : 1 ≤ sub.length) (h15 : sub.length ≤ 15)
    (hdec : X86.decode sub = some (.mov .D32 (.reg r) (.imm imm), sub.length))
    (hk : X86.Reaches cfg (base + BitVec.ofNat 64 (off + len))
      (X86.codeAt base atom.bytes ∗ X86.regsOwn (rb.writeReg64 r ((imm.truncate 32).zeroExtend 64)) ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 off) (X86.codeAt base atom.bytes ∗ X86.regsOwn rb ∗ F) post := by
  refine step_det hext hoff h264 hsub hp h15 hdec (rb' := rb.writeReg64 r ((imm.truncate 32).zeroExtend 64))
    (fun s hrun hrip hrb => by
      subst hrb
      dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize, CpuState.writeReg32, opSizeMask]
      have hm : (imm &&& 0xffffffff#64).truncate 32 = imm.truncate 32 := by
        apply BitVec.eq_of_toNat_eq
        change (BitVec.setWidth 32 (imm &&& 0xffffffff#64)).toNat = (BitVec.setWidth 32 imm).toNat
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
          show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_mod]
      rw [hm, hrip, bv64_add_ofNat]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_
  rw [hl]; exact hk

/-- 16-byte aligned tail loop at `0x140` (`1 ≤ rem ≤ 3`), falling through to `memcpy_tail_153`. -/
private theorem memcpy_16b_loop {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n baseOff rem done : Nat} {curBs srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h16 : 16 ≤ n) (hn264 : n < 2 ^ 64) (hcur : curBs.length = n) (hsrc : srcBs.length = n)
    (hdoneLt : done < rem) (hrem3 : rem ≤ 3)
    (hbnd : baseOff + 16 * rem ≤ n) (hcov : n - 16 ≤ baseOff + 16 * rem)
    (hpre : curBs.take (baseOff + 16 * done) = srcBs.take (baseOff + 16 * done))
    (halign : ∀ j : Nat, ((src + BitVec.ofNat 64 (baseOff + 16 * j)) &&& 0xf#64) = 0#64)
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hrdi : rb.readReg64 .rdi = src + BitVec.ofNat 64 baseOff)
    (hr8 : rb.readReg64 .r8 = dst + BitVec.ofNat 64 baseOff)
    (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 (16 * rem))
    (hr9 : rb.readReg64 .r9 = BitVec.ofNat 64 (16 * done))
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x140)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  suffices hL : ∀ (k : Nat) (rbL : X86Regs) (bsL : List (BitVec 8)),
      1 ≤ k → k ≤ rem → bsL.length = n →
      bsL.take (baseOff + 16 * (rem - k)) = srcBs.take (baseOff + 16 * (rem - k)) →
      rbL.readReg64 .rax = dst → rbL.readReg64 .rsi = src → rbL.readReg64 .rdx = BitVec.ofNat 64 n →
      rbL.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 → rbL.readReg64 .rdi = src + BitVec.ofNat 64 baseOff →
      rbL.readReg64 .r8 = dst + BitVec.ofNat 64 baseOff → rbL.readReg64 .rcx = BitVec.ofNat 64 (16 * rem) →
      rbL.readReg64 .r9 = BitVec.ofNat 64 (16 * (rem - k)) → rbL.rflags.df = rb0.rflags.df → MemcpyCs rbL rb0 →
      X86.Reaches cfg (base + BitVec.ofNat 64 0x140)
        (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rbL ∗ X86.ptsTo dst .full bsL ∗ X86.ptsTo src qSrc srcBs ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
        (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) by
    have heq : rem - (rem - done) = done := by omega
    exact hL (rem - done) rb curBs (by omega) (by omega) hcur (by rwa [heq]) hrax hrsi hrdx hrsp hrdi hr8 hrcx
      (by rwa [heq]) hdf hcs
  intro k; induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro rbL bsL _ hkLe hlenL hpreL hraxL hrsiL hrdxL hrspL hrdiL hr8L hrcxL hr9L hdfL hcsL
    let j := rem - (k + 1)
    refine step_copy_sse16 (offL := 0x140) (lenL := 5) (offS := 0x145) (lenS := 5) (wOff := baseOff + 16 * j)
      (subL := [0x42#8, 0x0f#8, 0x28#8, 0x04#8, 0x0f#8]) (subS := [0x43#8, 0x0f#8, 0x11#8, 0x04#8, 0x08#8])
      (kindL := .movaps) (srcAddr := { base := some .rdi, index := some (.r9, .s1), disp := 0#64 })
      (dstAddr := { base := some .r8, index := some (.r9, .s1), disp := 0#64 })
      hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by dsimp [j]; omega) (by omega) (by dsimp [j]; omega) (by omega)
      (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rdi, state_readReg64_eq hrb .r9, hrdiL, hr9L, BitVec.add_zero, bv64_add_ofNat])
      (fun _ => halign j)
      (fun s hrb => by rw [evalAddr_sib1, hrb .r8, hrb .r9, hr8L, hr9L, BitVec.add_zero, bv64_add_ofNat]) fun v => ?_
    let bsN := listOverwrite bsL (baseOff + 16 * j) ((srcBs.drop (baseOff + 16 * j)).take 16)
    have hlenN : bsN.length = n := by dsimp [bsN]; rw [listOverwrite_length (by simp [hlenL, hsrc]; dsimp [j]; omega), hlenL]
    have hpreN : bsN.take (baseOff + 16 * (rem - k)) = srcBs.take (baseOff + 16 * (rem - k)) := by
      have h := overwrite_copy_prefix (p := baseOff + 16 * j) (off := baseOff + 16 * j) (k := 16) (hlenL.trans hsrc.symm) hpreL (Nat.le_refl _) (by dsimp [j]; omega)
      have hm : Nat.max (baseOff + 16 * j) (baseOff + 16 * j + 16) = baseOff + 16 * (rem - k) := by dsimp [j]; simp []; omega
      rwa [hm] at h
    refine step_add64_imm_atom (off := 0x14a) (len := 4) (sub := [0x49#8, 0x83#8, 0xc1#8, 0x10#8]) (r := .r9) (imm := 16#64)
      hext (by rw [h351]; omega) h264 (by decide) rfl (by decide) (by decide) (by decide) fun rb1 hk1 hr9_1 hdf1 => ?_
    have hr9_1' : rb1.readReg64 .r9 = BitVec.ofNat 64 (16 * (rem - k)) := by
      rw [hr9_1]; change rbL.readReg64 .r9 + 16#64 = _; rw [hr9L, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      congr 1; omega
    refine step_cmp64_reg (off := 0x14e) (len := 3) (sub := [0x4c#8, 0x39#8, 0xc9#8]) (lhs := .rcx) (rhs := .r9)
      hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
    let rb2 := rb1.setRFlags (computeSub .Q64 (rb1.readReg64 .rcx) (rb1.readReg64 .r9) false rb1.rflags.df).2
    have hJne := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x151) (bs := [0x75#8, 0xed#8])
      (cc := .ne) (disp := 0xffffffffffffffed#64) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    simp only [List.length_cons, List.length_nil] at hJne
    rw [show base + BitVec.ofNat 64 0x151 + BitVec.ofNat 64 2 = base + BitVec.ofNat 64 0x153 by rw [bv64_add_ofNat]] at hJne
    rw [show base + BitVec.ofNat 64 0x153 + 0xffffffffffffffed#64 = base + BitVec.ofNat 64 0x140 by
      exact bv64_add_sub_disp base (k := 19) (n := 0x153) (by decide) (by decide) _ (by decide)] at hJne
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x151) (len := 2) (by rw [h351]; omega) h264 (by decide)) hJne ?_
    have hr2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun _ => rfl
    have hdf2 : rb2.rflags.df = rb1.rflags.df := rfl
    have hcond : X86.evalCond .ne rb2.rflags = decide (k ≠ 0) := by
      dsimp only [rb2, X86.evalCond, computeSub, opSizeMask, X86Regs.setRFlags]
      rw [hk1 .rcx (by decide), hr9_1']
      simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_allOnes, BitVec.sub_zero]
      have hrcxE : (rbL.writeXmm .xmm0 v).readReg64 .rcx = BitVec.ofNat 64 (16 * rem) := hrcxL
      rw [hrcxE]; by_cases hk0 : k = 0
      · subst hk0; simp
      · have hne : BitVec.ofNat 64 (16 * rem) - BitVec.ofNat 64 (16 * (rem - k)) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at htn
          simp only [show (0#64 : BitVec 64).toNat = 0 by decide] at htn; omega
        simp [hk0, hne]
    rw [hcond]; cases k with
    | zero =>
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpreDone : bsN.take (baseOff + 16 * rem) = srcBs.take (baseOff + 16 * rem) := by
        simpa only [Nat.sub_zero] using hpreN
      exact memcpy_tail_153 (p := baseOff + 16 * rem) hext h264 h351 hcap8 hcap264 h16 hn264 hlenN hsrc
        hpreDone hcov hbnd
        ((hr2 .rax).trans ((hk1 .rax (by decide)).trans hraxL)) ((hr2 .rsi).trans ((hk1 .rsi (by decide)).trans hrsiL))
        ((hr2 .rdx).trans ((hk1 .rdx (by decide)).trans hrdxL)) ((hr2 .rsp).trans ((hk1 .rsp (by decide)).trans hrspL))
        (hdf2.trans (hdf1.trans hdfL))
        (memcpyCs_of_eq hcsL ((hr2 .rbx).trans (hk1 .rbx (by decide))) ((hr2 .r12).trans (hk1 .r12 (by decide)))
          ((hr2 .r13).trans (hk1 .r13 (by decide))) ((hr2 .r14).trans (hk1 .r14 (by decide))) ((hr2 .r15).trans (hk1 .r15 (by decide))))
    | succ k' =>
      rw [decide_eq_true (by omega : k' + 1 ≠ 0)]; simp only [↓reduceIte]
      exact ih rb2 bsN (by omega) (by omega) hlenN hpreN
        ((hr2 .rax).trans ((hk1 .rax (by decide)).trans hraxL)) ((hr2 .rsi).trans ((hk1 .rsi (by decide)).trans hrsiL))
        ((hr2 .rdx).trans ((hk1 .rdx (by decide)).trans hrdxL)) ((hr2 .rsp).trans ((hk1 .rsp (by decide)).trans hrspL))
        ((hr2 .rdi).trans ((hk1 .rdi (by decide)).trans hrdiL)) ((hr2 .r8).trans ((hk1 .r8 (by decide)).trans hr8L))
        ((hr2 .rcx).trans ((hk1 .rcx (by decide)).trans hrcxL)) ((hr2 .r9).trans hr9_1')
        (hdf2.trans (hdf1.trans hdfL))
        (memcpyCs_of_eq hcsL ((hr2 .rbx).trans (hk1 .rbx (by decide))) ((hr2 .r12).trans (hk1 .r12 (by decide)))
          ((hr2 .r13).trans (hk1 .r13 (by decide))) ((hr2 .r14).trans (hk1 .r14 (by decide))) ((hr2 .r15).trans (hk1 .r15 (by decide))))

/-- Setup at `0x120` before the 16-byte tail loop (`1 ≤ rem ≤ 3`). -/
private theorem memcpy_at_0x120 {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n done4 rem : Nat} {curBs srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h16 : 16 ≤ n) (hn264 : n < 2 ^ 64) (hcur : curBs.length = n) (hsrc : srcBs.length = n)
    (hrem1 : 1 ≤ rem) (hrem3 : rem ≤ 3)
    (hbnd : (16 - src.toNat % 16) + 16 * done4 + 16 * rem ≤ n)
    (hcov : n - 16 ≤ (16 - src.toNat % 16) + 16 * done4 + 16 * rem)
    (hpre : curBs.take ((16 - src.toNat % 16) + 16 * done4) = srcBs.take ((16 - src.toNat % 16) + 16 * done4))
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hrdi : rb.readReg64 .rdi = BitVec.ofNat 64 (src.toNat % 16))
    (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 rem)
    (hr9 : rb.readReg64 .r9 = BitVec.ofNat 64 done4)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x120)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  let lead := 16 - src.toNat % 16
  refine step_shift_imm (off := 0x120) (len := 4) (sub := [0x49#8, 0xc1#8, 0xe1#8, 0x04#8]) (op := .shl) (sz := .Q64)
    (r := .r9) (sc := .imm 4#8) (k := 4) hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide)
    (Or.inl rfl) (Or.inr rfl) (Or.inr ⟨4#8, rfl, rfl⟩) (by decide) (by decide) (by decide) fun rb1 hag1 => ?_
  have hr9_1 : rb1.readReg64 .r9 = BitVec.ofNat 64 (16 * done4) := by
    rw [agreeExcept_readReg64 hag1 .r9, readReg64_writeReg64_self, hr9]
    apply BitVec.eq_of_toNat_eq; dsimp [shiftVal]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : done4 < 2 ^ 64), Nat.shiftLeft_eq]
    simp [Nat.mul_comm]
  refine step_addsub64_reg (off := 0x124) (len := 3) (sub := [0x49#8, 0x29#8, 0xf9#8]) (op := .sub) (dst := .r9) (src := .rdi)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) ?_
  dsimp only; simp only [show (AluOp.sub == AluOp.add) = false by decide, Bool.false_eq_true, ↓reduceIte]
  let rb2 := (rb1.writeReg64 .r9 (rb1.readReg64 .r9 - rb1.readReg64 .rdi)).setRFlags (computeSub .Q64 (rb1.readReg64 .r9) (rb1.readReg64 .rdi) false rb1.rflags.df).2
  have hr2 : ∀ r, rb2.readReg64 r = if r = .r9 then rb1.readReg64 .r9 - rb1.readReg64 .rdi else rb1.readReg64 r := fun r => by
    by_cases h : r = .r9
    · subst h; simp [rb2, readReg64_setRFlags, readReg64_writeReg64_self]
    · simp [rb2, h, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (Ne.symm h)]
  have hdf2 : rb2.rflags.df = rb1.rflags.df := rfl
  have hr9_2 : rb2.readReg64 .r9 = BitVec.ofNat 64 (16 * done4) - BitVec.ofNat 64 (src.toNat % 16) := by
    rw [hr2 .r9]; simp [hr9_1, agreeExcept_readReg64 hag1 .rdi, readReg64_writeReg64_of_ne, hrdi]
  have hadd16 : ∀ p : BitVec 64, p + rb2.readReg64 .r9 + 16#64 = p + BitVec.ofNat 64 (lead + 16 * done4) := fun p => by
    rw [hr9_2, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have hlt1 : 16 * done4 < 2 ^ 64 := by omega
    have hlt2 : src.toNat % 16 < 2 ^ 64 := by omega
    have hlt3 : lead + 16 * done4 < 2 ^ 64 := by dsimp [lead]; omega
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (16#64 : BitVec 64).toNat = 16 by decide, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
    dsimp [lead]; omega
  refine step_lea_any (off := 0x127) (len := 4) (sub := [0x4a#8, 0x8d#8, 0x3c#8, 0x0e#8]) (dst := .rdi)
    (addr := { base := some .rsi, index := some (.r9, .s1), disp := 0#64 }) (val := src + rb2.readReg64 .r9)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by
      change X86Regs.ofState s = rb2 at hrb
      have hrsi2 : rb2.readReg64 .rsi = src := by
        rw [hr2 .rsi, ite_eq_right (by decide), agreeExcept_readReg64 hag1 .rsi, readReg64_writeReg64_of_ne _ _ (by decide), hrsi]
      simp only [X86.evalEffectiveOffset, X86.Scale.shift, Bool.false_eq_true, ↓reduceIte, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .r9, hrsi2, BitVec.shiftLeft_zero, BitVec.add_zero]) ?_
  refine step_add64_imm_atom (off := 0x12b) (len := 4) (sub := [0x48#8, 0x83#8, 0xc7#8, 0x10#8]) (r := .rdi) (imm := 16#64)
    hext (by rw [h351]; omega) h264 (by decide) rfl (by decide) (by decide) (by decide) fun rb4 hk4 hrdi4 hdf4 => ?_
  refine step_lea_any (off := 0x12f) (len := 4) (sub := [0x4e#8, 0x8d#8, 0x04#8, 0x08#8]) (dst := .r8)
    (addr := { base := some .rax, index := some (.r9, .s1), disp := 0#64 }) (val := dst + rb2.readReg64 .r9)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by
      have hrax4 : rb4.readReg64 .rax = dst := by
        rw [hk4 .rax (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hr2 .rax, ite_eq_right (by decide),
          agreeExcept_readReg64 hag1 .rax, readReg64_writeReg64_of_ne _ _ (by decide), hrax]
      have hr9_4 : rb4.readReg64 .r9 = rb2.readReg64 .r9 := by
        rw [hk4 .r9 (by decide), readReg64_writeReg64_of_ne _ _ (by decide)]
      simp only [X86.evalEffectiveOffset, X86.Scale.shift, Bool.false_eq_true, ↓reduceIte, state_readReg64_eq hrb .rax, state_readReg64_eq hrb .r9, hrax4, hr9_4, BitVec.shiftLeft_zero, BitVec.add_zero]) ?_
  refine step_add64_imm_atom (off := 0x133) (len := 4) (sub := [0x49#8, 0x83#8, 0xc0#8, 0x10#8]) (r := .r8) (imm := 16#64)
    hext (by rw [h351]; omega) h264 (by decide) rfl (by decide) (by decide) (by decide) fun rb6 hk6 hr8_6 hdf6 => ?_
  refine step_shift_imm (off := 0x137) (len := 3) (sub := [0xc1#8, 0xe1#8, 0x04#8]) (op := .shl) (sz := .D32)
    (r := .rcx) (sc := .imm 4#8) (k := 4) hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide)
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨4#8, rfl, rfl⟩) (by decide) (by decide) (by decide) fun rb7 hag7 => ?_
  refine step_xor32_self (off := 0x13a) (len := 3) (sub := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb8 hag8 => ?_
  have hr8_8 : ∀ r, rb8.readReg64 r = if r = .r9 then 0#64 else rb7.readReg64 r := fun r => by
    rw [agreeExcept_readReg64 hag8 r]; by_cases h : r = .r9
    · subst h; simp [readReg64_writeReg64_self]
    · simp [h, readReg64_writeReg64_of_ne _ _ (Ne.symm h)]
  have hdf8 : rb8.rflags.df = rb7.rflags.df := by rw [agreeExcept_df hag8]; rfl
  refine step_nop_atom (off := 0x13d) (len := 3) (sub := [0x0f#8, 0x1f#8, 0x00#8])
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
  have hkeep : ∀ r, r ≠ .r9 → r ≠ .rdi → r ≠ .r8 → r ≠ .rcx → rb8.readReg64 r = rb.readReg64 r := fun r h1 h2 h3 h4 => by
    rw [hr8_8 r, ite_eq_right h1, agreeExcept_readReg64 hag7 r, readReg64_writeReg64_of_ne _ _ h4.symm,
      hk6 r h3, readReg64_writeReg64_of_ne _ _ h3.symm, hk4 r h2, readReg64_writeReg64_of_ne _ _ h2.symm,
      hr2 r, ite_eq_right h1, agreeExcept_readReg64 hag1 r, readReg64_writeReg64_of_ne _ _ h1.symm]
  have hrcx8 : rb8.readReg64 .rcx = BitVec.ofNat 64 (16 * rem) := by
    rw [hr8_8 .rcx, ite_eq_right (by decide), agreeExcept_readReg64 hag7 .rcx, readReg64_writeReg64_self]
    have hprev : rb6.readReg64 .rcx = BitVec.ofNat 64 rem := by
      rw [hk6 .rcx (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hk4 .rcx (by decide),
        readReg64_writeReg64_of_ne _ _ (by decide), hr2 .rcx, ite_eq_right (by decide),
        agreeExcept_readReg64 hag1 .rcx, readReg64_writeReg64_of_ne _ _ (by decide), hrcx]
    rw [hprev]; dsimp [shiftVal]; apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 rem) <<< 4)).toNat = (BitVec.ofNat 64 (16 * rem)).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1 : rem < 2 ^ 64 := by omega
    have h2 : rem < 2 ^ 32 := by omega
    have h3 : rem * 2 ^ 4 < 2 ^ 32 := by omega
    have h4 : 16 * rem < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt (by omega : rem * 2 ^ 4 < 2 ^ 64), Nat.mod_eq_of_lt h4]; omega
  have hrdi8 : rb8.readReg64 .rdi = src + BitVec.ofNat 64 (lead + 16 * done4) := by
    rw [hr8_8 .rdi, ite_eq_right (by decide), agreeExcept_readReg64 hag7 .rdi, readReg64_writeReg64_of_ne _ _ (by decide),
      hk6 .rdi (by decide), readReg64_writeReg64_of_ne _ _ (by decide), hrdi4, readReg64_writeReg64_self, hadd16]
  have hr8_8' : rb8.readReg64 .r8 = dst + BitVec.ofNat 64 (lead + 16 * done4) := by
    rw [hr8_8 .r8, ite_eq_right (by decide), agreeExcept_readReg64 hag7 .r8, readReg64_writeReg64_of_ne _ _ (by decide),
      hr8_6, readReg64_writeReg64_self, hadd16]
  have hdf8' : rb8.rflags.df = rb0.rflags.df := by
    rw [hdf8, agreeExcept_df hag7]; change rb6.rflags.df = rb0.rflags.df
    rw [hdf6]; change rb4.rflags.df = rb0.rflags.df
    rw [hdf4]; change rb2.rflags.df = rb0.rflags.df
    rw [hdf2, agreeExcept_df hag1]; exact hdf
  exact memcpy_16b_loop (baseOff := lead + 16 * done4) (rem := rem) (done := 0)
    hext h264 h351 hcap8 hcap264 h16 hn264 hcur hsrc hrem1 hrem3 hbnd hcov (by simpa using hpre)
    (fun j => by rw [show lead + 16 * done4 + 16 * j = lead + 16 * (done4 + j) by omega]; exact bv64_align16_of_lead src (done4 + j))
    ((hkeep .rax (by decide) (by decide) (by decide) (by decide)).trans hrax)
    ((hkeep .rsi (by decide) (by decide) (by decide) (by decide)).trans hrsi)
    ((hkeep .rdx (by decide) (by decide) (by decide) (by decide)).trans hrdx)
    ((hkeep .rsp (by decide) (by decide) (by decide) (by decide)).trans hrsp)
    hrdi8 hr8_8' hrcx8 (by rw [hr8_8 .r9]; simp) hdf8'
    (memcpyCs_of_eq hcs (hkeep .rbx (by decide) (by decide) (by decide) (by decide))
      (hkeep .r12 (by decide) (by decide) (by decide) (by decide)) (hkeep .r13 (by decide) (by decide) (by decide) (by decide))
      (hkeep .r14 (by decide) (by decide) (by decide) (by decide)) (hkeep .r15 (by decide) (by decide) (by decide) (by decide)))

/-- 4-way unrolled 64-byte aligned copy body (`0xe0`..`0x10e`). -/
private theorem memcpy_64b_body {cfg : RunCfg} {base dst src : BitVec 64} {qSrc : Dfrac}
    {rb : X86Regs} {n p : Nat} {curBs srcBs : List (BitVec 8)} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcur : curBs.length = n) (hsrc : srcBs.length = n)
    (hp64 : p + 64 ≤ n) (hn264 : n < 2 ^ 64) (hpre : curBs.take p = srcBs.take p)
    (halign : ∀ j : Nat, ((src + BitVec.ofNat 64 (p + 16 * j)) &&& 0xf#64) = 0#64)
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hr10 : rb.readReg64 .r10 = BitVec.ofNat 64 (p + 48))
    (hk : ∀ (bs4 : List (BitVec 8)) (rb' : X86Regs), bs4.length = n → bs4.take (p + 64) = srcBs.take (p + 64) →
      (∀ r, rb'.readReg64 r = rb.readReg64 r) → rb'.rflags.df = rb.rflags.df →
      X86.Reaches cfg (base + BitVec.ofNat 64 0x10e)
        (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb' ∗
          X86.ptsTo dst .full bs4 ∗ X86.ptsTo src qSrc srcBs ∗ F) post) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0xe0)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗ F) post := by
  have hstep : ∀ (bs : List (BitVec 8)) (off : Nat), bs.length = n → bs.take off = srcBs.take off →
      off + 16 ≤ n →
      (listOverwrite bs off ((srcBs.drop off).take 16)).length = n ∧
      (listOverwrite bs off ((srcBs.drop off).take 16)).take (off + 16) = srcBs.take (off + 16) := by
    intro bs off hl hp' hb
    refine ⟨by rw [listOverwrite_length (by simp [hl, hsrc]; omega), hl], ?_⟩
    have h := overwrite_copy_prefix (p := off) (off := off) (k := 16) (hl.trans hsrc.symm) hp' (Nat.le_refl _) (by omega)
    have hm : Nat.max off (off + 16) = off + 16 := by simp []
    rwa [hm] at h
  have haddr : ∀ (b : BitVec 64) (d : Nat) (disp : BitVec 64), d ≤ 48 → BitVec.ofNat 64 d + disp = 0#64 →
      b + BitVec.ofNat 64 (p + 48) + disp = b + BitVec.ofNat 64 (p + (48 - d)) := fun b d disp hd hdisp => by
    have := bv64_add_sub_disp b (n := p + 48) (k := d) (by omega) (by omega) disp hdisp
    rwa [Nat.add_sub_assoc hd] at this
  refine step_copy_sse16 (offL := 0xe0) (lenL := 6) (offS := 0xe6) (lenS := 6) (wOff := p)
    (subL := [0x42#8, 0x0f#8, 0x28#8, 0x44#8, 0x16#8, 0xd0#8]) (subS := [0x42#8, 0x0f#8, 0x11#8, 0x44#8, 0x10#8, 0xd0#8])
    (kindL := .movaps) (srcAddr := { base := some .rsi, index := some (.r10, .s1), disp := 0xffffffffffffffd0#64 })
    (dstAddr := { base := some .rax, index := some (.r10, .s1), disp := 0xffffffffffffffd0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .r10, hrsi, hr10]; simpa using haddr src 48 _ (by decide) (by decide))
    (fun _ => by simpa using halign 0)
    (fun s hrb => by rw [evalAddr_sib1, hrb .rax, hrb .r10, hrax, hr10]; simpa using haddr dst 48 _ (by decide) (by decide)) fun v1 => ?_
  have ⟨hl1, hp1⟩ := hstep curBs p hcur hpre (by omega)
  refine step_copy_sse16 (offL := 0xec) (lenL := 6) (offS := 0xf2) (lenS := 6) (wOff := p + 16)
    (subL := [0x42#8, 0x0f#8, 0x28#8, 0x44#8, 0x16#8, 0xe0#8]) (subS := [0x42#8, 0x0f#8, 0x11#8, 0x44#8, 0x10#8, 0xe0#8])
    (kindL := .movaps) (srcAddr := { base := some .rsi, index := some (.r10, .s1), disp := 0xffffffffffffffe0#64 })
    (dstAddr := { base := some .rax, index := some (.r10, .s1), disp := 0xffffffffffffffe0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .r10]; change rb.readReg64 .rsi + rb.readReg64 .r10 + _ = _; rw [hrsi, hr10]; simpa using haddr src 32 _ (by decide) (by decide))
    (fun _ => by simpa using halign 1)
    (fun s hrb => by rw [evalAddr_sib1, hrb .rax, hrb .r10]; change rb.readReg64 .rax + rb.readReg64 .r10 + _ = _; rw [hrax, hr10]; simpa using haddr dst 32 _ (by decide) (by decide)) fun v2 => ?_
  have ⟨hl2, hp2⟩ := hstep _ (p + 16) hl1 hp1 (by omega)
  refine step_copy_sse16 (offL := 0xf8) (lenL := 6) (offS := 0xfe) (lenS := 6) (wOff := p + 32)
    (subL := [0x42#8, 0x0f#8, 0x28#8, 0x44#8, 0x16#8, 0xf0#8]) (subS := [0x42#8, 0x0f#8, 0x11#8, 0x44#8, 0x10#8, 0xf0#8])
    (kindL := .movaps) (srcAddr := { base := some .rsi, index := some (.r10, .s1), disp := 0xfffffffffffffff0#64 })
    (dstAddr := { base := some .rax, index := some (.r10, .s1), disp := 0xfffffffffffffff0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .r10]; change rb.readReg64 .rsi + rb.readReg64 .r10 + _ = _; rw [hrsi, hr10]; simpa using haddr src 16 _ (by decide) (by decide))
    (fun _ => by simpa using halign 2)
    (fun s hrb => by rw [evalAddr_sib1, hrb .rax, hrb .r10]; change rb.readReg64 .rax + rb.readReg64 .r10 + _ = _; rw [hrax, hr10]; simpa using haddr dst 16 _ (by decide) (by decide)) fun v3 => ?_
  have ⟨hl3, hp3⟩ := hstep _ (p + 32) hl2 (by simpa [Nat.add_assoc] using hp2) (by omega)
  refine step_copy_sse16 (offL := 0x104) (lenL := 5) (offS := 0x109) (lenS := 5) (wOff := p + 48)
    (subL := [0x42#8, 0x0f#8, 0x28#8, 0x04#8, 0x16#8]) (subS := [0x42#8, 0x0f#8, 0x11#8, 0x04#8, 0x10#8])
    (kindL := .movaps) (srcAddr := { base := some .rsi, index := some (.r10, .s1), disp := 0#64 })
    (dstAddr := { base := some .rax, index := some (.r10, .s1), disp := 0#64 })
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_sib1, state_readReg64_eq hrb .rsi, state_readReg64_eq hrb .r10]; change rb.readReg64 .rsi + rb.readReg64 .r10 + 0#64 = _; rw [hrsi, hr10, BitVec.add_zero])
    (fun _ => by simpa using halign 3)
    (fun s hrb => by rw [evalAddr_sib1, hrb .rax, hrb .r10]; change rb.readReg64 .rax + rb.readReg64 .r10 + 0#64 = _; rw [hrax, hr10, BitVec.add_zero]) fun v4 => ?_
  have ⟨hl4, hp4⟩ := hstep _ (p + 48) hl3 (by simpa [Nat.add_assoc] using hp3) (by omega)
  exact hk _ _ hl4 (by simpa [Nat.add_assoc] using hp4) (fun _ => rfl) rfl

/-- 64-byte aligned loop (`0xe0`..`0x11e`), dispatching to `memcpy_tail_153` (`rem = 0`) or `memcpy_at_0x120` (`rem ≥ 1`). -/
private theorem memcpy_64b_loop {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n q4 rem : Nat} {curBs srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h16 : 16 ≤ n) (hn264 : n < 2 ^ 64) (hcur : curBs.length = n) (hsrc : srcBs.length = n)
    (hq4Pos : 1 ≤ q4) (hrem3 : rem ≤ 3)
    (hbnd : (16 - src.toNat % 16) + 64 * q4 + 16 * rem ≤ n)
    (hcov : n - 16 ≤ (16 - src.toNat % 16) + 64 * q4 + 16 * rem)
    (hpre : curBs.take (16 - src.toNat % 16) = srcBs.take (16 - src.toNat % 16))
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hrdi : rb.readReg64 .rdi = BitVec.ofNat 64 (src.toNat % 16))
    (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 rem)
    (hr8 : rb.readReg64 .r8 = BitVec.ofNat 64 (4 * q4))
    (hr9 : rb.readReg64 .r9 = 0#64)
    (hr10 : rb.readReg64 .r10 = BitVec.ofNat 64 ((16 - src.toNat % 16) + 48))
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0xe0)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full curBs ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  let lead := 16 - src.toNat % 16
  suffices hL : ∀ (k : Nat) (rbL : X86Regs) (bsL : List (BitVec 8)),
      1 ≤ k → k ≤ q4 → bsL.length = n →
      bsL.take (lead + 64 * (q4 - k)) = srcBs.take (lead + 64 * (q4 - k)) →
      rbL.readReg64 .rax = dst → rbL.readReg64 .rsi = src → rbL.readReg64 .rdx = BitVec.ofNat 64 n →
      rbL.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 → rbL.readReg64 .rdi = BitVec.ofNat 64 (src.toNat % 16) →
      rbL.readReg64 .rcx = BitVec.ofNat 64 rem → rbL.readReg64 .r8 = BitVec.ofNat 64 (4 * q4) →
      rbL.readReg64 .r9 = BitVec.ofNat 64 (4 * (q4 - k)) →
      rbL.readReg64 .r10 = BitVec.ofNat 64 (lead + 64 * (q4 - k) + 48) →
      rbL.rflags.df = rb0.rflags.df → MemcpyCs rbL rb0 →
      X86.Reaches cfg (base + BitVec.ofNat 64 0xe0)
        (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rbL ∗ X86.ptsTo dst .full bsL ∗ X86.ptsTo src qSrc srcBs ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
        (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) by
    exact hL q4 rb curBs hq4Pos (Nat.le_refl _) hcur (by simpa [Nat.sub_self] using hpre)
      hrax hrsi hrdx hrsp hrdi hrcx hr8 (by simpa [Nat.sub_self] using hr9) (by simpa [Nat.sub_self] using hr10) hdf hcs
  intro k; induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro rbL bsL _ hkLe hlenL hpreL hraxL hrsiL hrdxL hrspL hrdiL hrcxL hr8L hr9L hr10L hdfL hcsL
    let p := lead + 64 * (q4 - (k + 1))
    refine memcpy_64b_body (p := p) hext h264 h351 hlenL hsrc (by dsimp [p, lead]; omega) hn264 hpreL
      (fun j => by rw [show p + 16 * j = lead + 16 * (4 * (q4 - (k + 1)) + j) by dsimp [p]; omega]; exact bv64_align16_of_lead src _)
      hraxL hrsiL hr10L fun bs4 rb0B hlen4 hpre4 hrb0B hdf0B => ?_
    refine step_add64_imm_atom (off := 0x10e) (len := 4) (sub := [0x49#8, 0x83#8, 0xc1#8, 0x04#8]) (r := .r9) (imm := 4#64)
      hext (by rw [h351]; omega) h264 (by decide) rfl (by decide) (by decide) (by decide) fun rb1 hk1 hr9_1 hdf1 => ?_
    refine step_add64_imm_atom (off := 0x112) (len := 4) (sub := [0x49#8, 0x83#8, 0xc2#8, 0x40#8]) (r := .r10) (imm := 0x40#64)
      hext (by rw [h351]; omega) h264 (by decide) rfl (by decide) (by decide) (by decide) fun rb2 hk2 hr10_2 hdf2 => ?_
    have hr9_2 : rb2.readReg64 .r9 = BitVec.ofNat 64 (4 * (q4 - k)) := by
      rw [hk2 .r9 (by decide), hr9_1, hrb0B .r9, hr9L, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    have hr10_2' : rb2.readReg64 .r10 = BitVec.ofNat 64 (lead + 64 * (q4 - k) + 48) := by
      rw [hr10_2, hk1 .r10 (by decide), hrb0B .r10, hr10L, show (0x40#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    refine step_cmp64_reg (off := 0x116) (len := 3) (sub := [0x4d#8, 0x39#8, 0xc8#8]) (lhs := .r8) (rhs := .r9)
      hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
    let rb3 := rb2.setRFlags (computeSub .Q64 (rb2.readReg64 .r8) (rb2.readReg64 .r9) false rb2.rflags.df).2
    have hJne := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x119) (bs := [0x75#8, 0xc5#8])
      (cc := .ne) (disp := 0xffffffffffffffc5#64) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    simp only [List.length_cons, List.length_nil] at hJne
    rw [show base + BitVec.ofNat 64 0x119 + BitVec.ofNat 64 2 = base + BitVec.ofNat 64 0x11b by rw [bv64_add_ofNat]] at hJne
    rw [show base + BitVec.ofNat 64 0x11b + 0xffffffffffffffc5#64 = base + BitVec.ofNat 64 0xe0 by
      exact bv64_add_sub_disp base (k := 59) (n := 0x11b) (by decide) (by decide) _ (by decide)] at hJne
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x119) (len := 2) (by rw [h351]; omega) h264 (by decide)) hJne ?_
    have hr3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r := fun _ => rfl
    have hdf3 : rb3.rflags.df = rb2.rflags.df := rfl
    have hkeep3 : ∀ r, r ≠ .r9 → r ≠ .r10 → rb3.readReg64 r = rbL.readReg64 r := fun r h1 h2 => by
      rw [hr3 r, hk2 r h2, hk1 r h1, hrb0B r]
    have hcond : X86.evalCond .ne rb3.rflags = decide (k ≠ 0) := by
      dsimp only [rb3, X86.evalCond, computeSub, opSizeMask, X86Regs.setRFlags]
      rw [hk2 .r8 (by decide), hk1 .r8 (by decide), hrb0B .r8, hr8L, hr9_2]
      simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_allOnes, BitVec.sub_zero]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hne : BitVec.ofNat 64 (4 * q4) - BitVec.ofNat 64 (4 * (q4 - k)) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at htn
          simp only [show (0#64 : BitVec 64).toNat = 0 by decide] at htn; omega
        simp [hk0, hne]
    rw [hcond]; cases k with
    | zero =>
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpreDone : bs4.take (lead + 64 * q4) = srcBs.take (lead + 64 * q4) := by
        rw [show lead + 64 * q4 = p + 64 by dsimp [p]; omega]; exact hpre4
      refine step_test64_self (off := 0x11b) (len := 3) (sub := [0x48#8, 0x85#8, 0xc9#8]) (r := .rcx)
        hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb4 hag4 => ?_
      have hr4 : ∀ r, rb4.readReg64 r = rb3.readReg64 r := fun r => agreeExcept_readReg64 hag4 r
      have hdf4 : rb4.rflags.df = rb3.rflags.df := by rw [agreeExcept_df hag4]; rfl
      have hJe := step_jcc_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0x11e) (bs := [0x74#8, 0x33#8])
        (cc := .e) (disp := 0x33#64) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      simp only [List.length_cons, List.length_nil] at hJe
      rw [show base + BitVec.ofNat 64 0x11e + BitVec.ofNat 64 2 = base + BitVec.ofNat 64 0x120 by rw [bv64_add_ofNat],
        show base + BitVec.ofNat 64 0x120 + 0x33#64 = base + BitVec.ofNat 64 0x153 by rw [bv64_add_ofNat]] at hJe
      refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x11e) (len := 2) (by rw [h351]; omega) h264 (by decide)) hJe ?_
      have hzf4 : rb4.rflags.zf = (rb3.readReg64 .rcx == 0#64) := by
        have := (hag4.2.2.1.2.2.2.1 (by decide)).symm
        simpa [X86Regs.setRFlags, computeLogicFlags, opSizeMask, bv64_and_allOnes] using this
      have hcz : X86.evalCond .e rb4.rflags = decide (rem = 0) := by
        dsimp only [X86.evalCond]; rw [hzf4, hkeep3 .rcx (by decide) (by decide), hrcxL]
        by_cases hr0 : rem = 0
        · subst hr0; simp
        · have hne : BitVec.ofNat 64 rem ≠ 0#64 := by
            intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
          simp [hr0, hne]
      rw [hcz]; by_cases hr0 : rem = 0
      · subst hr0; simp only [decide_true, ↓reduceIte]
        exact memcpy_tail_153 (p := lead + 64 * q4) hext h264 h351 hcap8 hcap264 h16 hn264 hlen4 hsrc hpreDone
          (by omega) (by omega)
          ((hr4 .rax).trans ((hkeep3 .rax (by decide) (by decide)).trans hraxL))
          ((hr4 .rsi).trans ((hkeep3 .rsi (by decide) (by decide)).trans hrsiL))
          ((hr4 .rdx).trans ((hkeep3 .rdx (by decide) (by decide)).trans hrdxL))
          ((hr4 .rsp).trans ((hkeep3 .rsp (by decide) (by decide)).trans hrspL))
          (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans (hdf0B.trans hdfL)))))
          (memcpyCs_of_eq hcsL ((hr4 .rbx).trans (hkeep3 .rbx (by decide) (by decide)))
            ((hr4 .r12).trans (hkeep3 .r12 (by decide) (by decide))) ((hr4 .r13).trans (hkeep3 .r13 (by decide) (by decide)))
            ((hr4 .r14).trans (hkeep3 .r14 (by decide) (by decide))) ((hr4 .r15).trans (hkeep3 .r15 (by decide) (by decide))))
      · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hpre120 : bs4.take (lead + 16 * (4 * q4)) = srcBs.take (lead + 16 * (4 * q4)) := by
          rw [show lead + 16 * (4 * q4) = lead + 64 * q4 by omega]; exact hpreDone
        exact memcpy_at_0x120 (done4 := 4 * q4) (rem := rem) hext h264 h351 hcap8 hcap264 h16 hn264 hlen4 hsrc
          (by omega) hrem3 (by omega) (by omega) hpre120
          ((hr4 .rax).trans ((hkeep3 .rax (by decide) (by decide)).trans hraxL))
          ((hr4 .rsi).trans ((hkeep3 .rsi (by decide) (by decide)).trans hrsiL))
          ((hr4 .rdx).trans ((hkeep3 .rdx (by decide) (by decide)).trans hrdxL))
          ((hr4 .rsp).trans ((hkeep3 .rsp (by decide) (by decide)).trans hrspL))
          ((hr4 .rdi).trans ((hkeep3 .rdi (by decide) (by decide)).trans hrdiL))
          ((hr4 .rcx).trans ((hkeep3 .rcx (by decide) (by decide)).trans hrcxL))
          ((hr4 .r9).trans ((hr3 .r9).trans (by simpa only [Nat.sub_zero] using hr9_2)))
          (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans (hdf0B.trans hdfL)))))
          (memcpyCs_of_eq hcsL ((hr4 .rbx).trans (hkeep3 .rbx (by decide) (by decide)))
            ((hr4 .r12).trans (hkeep3 .r12 (by decide) (by decide))) ((hr4 .r13).trans (hkeep3 .r13 (by decide) (by decide)))
            ((hr4 .r14).trans (hkeep3 .r14 (by decide) (by decide))) ((hr4 .r15).trans (hkeep3 .r15 (by decide) (by decide))))
    | succ k' =>
      rw [decide_eq_true (by omega : k' + 1 ≠ 0)]; simp only [↓reduceIte]
      have hpreNext : bs4.take (lead + 64 * (q4 - (k' + 1))) = srcBs.take (lead + 64 * (q4 - (k' + 1))) := by
        simpa [p, show lead + 64 * (q4 - (k' + 1 + 1)) + 64 = lead + 64 * (q4 - (k' + 1)) by omega] using hpre4
      exact ih rb3 bs4 (by omega) (by omega) hlen4 hpreNext
        ((hkeep3 .rax (by decide) (by decide)).trans hraxL) ((hkeep3 .rsi (by decide) (by decide)).trans hrsiL)
        ((hkeep3 .rdx (by decide) (by decide)).trans hrdxL) ((hkeep3 .rsp (by decide) (by decide)).trans hrspL)
        ((hkeep3 .rdi (by decide) (by decide)).trans hrdiL) ((hkeep3 .rcx (by decide) (by decide)).trans hrcxL)
        ((hkeep3 .r8 (by decide) (by decide)).trans hr8L) ((hr3 .r9).trans hr9_2) ((hr3 .r10).trans hr10_2')
        (hdf3.trans (hdf2.trans (hdf1.trans (hdf0B.trans hdfL))))
        (memcpyCs_of_eq hcsL (hkeep3 .rbx (by decide) (by decide)) (hkeep3 .r12 (by decide) (by decide))
          (hkeep3 .r13 (by decide) (by decide)) (hkeep3 .r14 (by decide) (by decide)) (hkeep3 .r15 (by decide) (by decide)))

/-- Setup at `0xc1` (`cnt ≥ 4`) entering the 64-byte aligned loop at `0xe0`. -/
private theorem memcpy_large_at_0xc1 {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n cnt : Nat} {bs1 srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h64 : 64 ≤ n) (hn264 : n < 2 ^ 64) (hcnt4 : 4 ≤ cnt) (hcntEq : cnt = (n - (16 - src.toNat % 16)) / 16)
    (hl1 : bs1.length = n) (hs : srcBs.length = n)
    (hpre1 : bs1.take (16 - src.toNat % 16) = srcBs.take (16 - src.toNat % 16))
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hrdi : rb.readReg64 .rdi = BitVec.ofNat 64 (src.toNat % 16))
    (hrcx : rb.readReg64 .rcx = BitVec.ofNat 64 (cnt % 4))
    (hr8 : rb.readReg64 .r8 = BitVec.ofNat 64 cnt)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0xc1)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full bs1 ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  let srcMod := src.toNat % 16
  let lead := 16 - srcMod
  let q4 := cnt / 4
  let rem := cnt % 4
  have hAnd := step_and_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 0xc1) (bs := [0x49#8, 0x83#8, 0xe0#8, 0xfc#8])
    (r := .r8) (imm := 0xfffffffffffffffc#64) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hAnd; rw [bv64_add_ofNat] at hAnd
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0xc1) (len := 4) (by rw [h351]; omega) h264 (by decide)) hAnd ?_
  rw [X86.sepConj_comm (X86.codeAt base memcpyAtom.bytes), X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rbA => ?_; rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hagA => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rbA ∗ _) ?_
  have hcntLt : cnt < 2 ^ 64 := by rw [hcntEq]; omega
  have hr8_A : rbA.readReg64 .r8 = BitVec.ofNat 64 (4 * q4) := by
    rw [agreeExcept_readReg64 hagA .r8, readReg64_setRFlags, readReg64_writeReg64_self, hr8]
    apply BitVec.eq_of_toNat_eq
    have hq4Lt : 4 * q4 < 2 ^ 64 := by dsimp [q4]; omega
    rw [show (0xfffffffffffffffc#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 2) by decide,
      bv64_and_neg_pow2 _ (k := 2) (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcntLt, Nat.mod_eq_of_lt hq4Lt]
    dsimp [q4]; omega
  refine step_mov32_imm_atom (off := 0xc5) (len := 6) (sub := [0x41#8, 0xba#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8]) (r := .r10) (imm := 0x40#64)
    hext (by rw [h351]; omega) h264 (by decide) rfl (by decide) (by decide) (by decide) ?_
  refine step_addsub64_reg (off := 0xcb) (len := 3) (sub := [0x49#8, 0x29#8, 0xfa#8]) (op := .sub) (dst := .r10) (src := .rdi)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) ?_
  dsimp only; simp only [show (AluOp.sub == AluOp.add) = false by decide, Bool.false_eq_true, ↓reduceIte]
  let rbB := rbA.writeReg64 .r10 ((0x40#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  let rbC := (rbB.writeReg64 .r10 (rbB.readReg64 .r10 - rbB.readReg64 .rdi)).setRFlags (computeSub .Q64 (rbB.readReg64 .r10) (rbB.readReg64 .rdi) false rbB.rflags.df).2
  have hrC : ∀ r, rbC.readReg64 r = if r = .r10 then rbB.readReg64 .r10 - rbB.readReg64 .rdi else rbB.readReg64 r := fun r => by
    by_cases h : r = .r10
    · subst h; simp [rbC, readReg64_setRFlags, readReg64_writeReg64_self]
    · simp [rbC, h, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (Ne.symm h)]
  refine step_xor32_self (off := 0xce) (len := 3) (sub := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rbD hagD => ?_
  have hrD : ∀ r, rbD.readReg64 r = if r = .r9 then 0#64 else rbC.readReg64 r := fun r => by
    rw [agreeExcept_readReg64 hagD r]; by_cases h : r = .r9
    · subst h; simp [readReg64_writeReg64_self]
    · rw [ite_eq_right h]; exact readReg64_writeReg64_of_ne _ _ (Ne.symm h)
  refine step_nop_atom (off := 0xd1) (len := 10) (sub := [0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
  refine step_nop_atom (off := 0xdb) (len := 5) (sub := [0x0f#8, 0x1f#8, 0x44#8, 0x00#8, 0x00#8])
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) ?_
  have hkeepD : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → rbD.readReg64 r = rb.readReg64 r := fun r h1 h2 h3 => by
    rw [hrD r, ite_eq_right h2, hrC r, ite_eq_right h3]; dsimp [rbB]
    rw [readReg64_writeReg64_of_ne _ _ h3.symm, agreeExcept_readReg64 hagA r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h1.symm]
  have hr10_D : rbD.readReg64 .r10 = BitVec.ofNat 64 (lead + 48) := by
    rw [hrD .r10, ite_eq_right (by decide), hrC .r10, ite_eq_left rfl]; dsimp [rbB]
    rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ _ (by decide), agreeExcept_readReg64 hagA .rdi, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ _ (by decide), hrdi]
    apply BitVec.eq_of_toNat_eq
    have h1 : srcMod < 2 ^ 64 := by dsimp [srcMod]; omega
    have h2 : lead + 48 < 2 ^ 64 := by dsimp [lead]; omega
    simp only [BitVec.toNat_sub, 
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    dsimp [lead]; omega
  have hdfD' : rbD.rflags.df = rb0.rflags.df := by
    rw [agreeExcept_df hagD]; change rbA.rflags.df = rb0.rflags.df; rw [agreeExcept_df hagA]; exact hdf
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢
    (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rbD ∗ X86.ptsTo dst .full bs1 ∗ X86.ptsTo src qSrc srcBs ∗
      X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
      X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr) ∗ _)
    (X86.sepConj_elim_left _ _)) ?_
  exact memcpy_64b_loop (q4 := q4) (rem := rem) hext h264 h351 hcap8 hcap264 (by omega) hn264 hl1 hs
    (by dsimp [q4]; omega) (by dsimp [rem]; omega) (by dsimp [q4, rem, lead, srcMod]; omega) (by dsimp [q4, rem, lead, srcMod]; omega) hpre1
    ((hkeepD .rax (by decide) (by decide) (by decide)).trans hrax)
    ((hkeepD .rsi (by decide) (by decide) (by decide)).trans hrsi)
    ((hkeepD .rdx (by decide) (by decide) (by decide)).trans hrdx)
    ((hkeepD .rsp (by decide) (by decide) (by decide)).trans hrsp)
    ((hkeepD .rdi (by decide) (by decide) (by decide)).trans hrdi)
    ((hkeepD .rcx (by decide) (by decide) (by decide)).trans hrcx)
    (by rw [hrD .r8, ite_eq_right (by decide), hrC .r8, ite_eq_right (by decide)]; dsimp [rbB]; rw [readReg64_writeReg64_of_ne _ _ (by decide), hr8_A])
    (by rw [hrD .r9]; simp) hr10_D hdfD'
    (memcpyCs_of_eq hcs (hkeepD .rbx (by decide) (by decide) (by decide)) (hkeepD .r12 (by decide) (by decide) (by decide))
      (hkeepD .r13 (by decide) (by decide) (by decide)) (hkeepD .r14 (by decide) (by decide) (by decide)) (hkeepD .r15 (by decide) (by decide) (by decide)))

/-- Dispatch at `0xac` (`cnt ≥ 3`) choosing `memcpy_large_at_0xc1` (`cnt ≥ 4`) or `memcpy_at_0x120` (`cnt = 3`). -/
private theorem memcpy_large_dispatch_0xac {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n cnt : Nat} {bs1 srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h64 : 64 ≤ n) (hn264 : n < 2 ^ 64) (hcnt3 : 3 ≤ cnt) (hcntEq : cnt = (n - (16 - src.toNat % 16)) / 16)
    (hl1 : bs1.length = n) (hs : srcBs.length = n)
    (hpre1 : bs1.take (16 - src.toNat % 16) = srcBs.take (16 - src.toNat % 16))
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hrdi : rb.readReg64 .rdi = BitVec.ofNat 64 (src.toNat % 16))
    (hr8 : rb.readReg64 .r8 = BitVec.ofNat 64 cnt)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0xac)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full bs1 ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  let srcMod := src.toNat % 16
  let lead := 16 - srcMod
  let rem := cnt % 4
  have hcntLt : cnt < 2 ^ 64 := by rw [hcntEq]; omega
  refine step_lea_any (off := 0xac) (len := 4) (sub := [0x4d#8, 0x8d#8, 0x48#8, 0xff#8]) (dst := .r9)
    (addr := baseDispAddr .r8 0xffffffffffffffff#64) (val := BitVec.ofNat 64 (cnt - 1))
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by simp only [X86.evalEffectiveOffset, baseDispAddr, Bool.false_eq_true, ↓reduceIte, state_readReg64_eq hrb .r8, hr8]; simpa using bv64_add_sub_disp 0#64 (n := cnt) (k := 1) (by omega) hcntLt _ (by decide)) ?_
  let rb6 := rb.writeReg64 .r9 (BitVec.ofNat 64 (cnt - 1))
  have hMov2 := step_mov_reg32_reg32 (cfg := cfg) (pc := base + BitVec.ofNat 64 0xb0) (bs := [0x44#8, 0x89#8, 0xc1#8])
    (dst := .rcx) (src := .r8) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMov2; rw [bv64_add_ofNat] at hMov2
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0xb0) (len := 3) (by rw [h351]; omega) h264 (by decide)) hMov2 ?_
  refine step_and32_imm (off := 0xb3) (len := 3) (sub := [0x83#8, 0xe1#8, 0x03#8]) (r := .rcx) (imm := 3#64)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb8 hag8 => ?_
  have hrcx8 : rb8.readReg64 .rcx = BitVec.ofNat 64 rem := by
    rw [agreeExcept_readReg64 hag8 .rcx, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_self,
      readReg64_writeReg64_of_ne _ _ (by decide), hr8]
    apply BitVec.eq_of_toNat_eq
    have htr : (((BitVec.ofNat 64 cnt).truncate 32).zeroExtend 64).truncate 32 = (BitVec.ofNat 64 cnt).truncate 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi]
    rw [htr]; change (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt) &&& 3#32)).toNat = (BitVec.ofNat 64 rem).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
      show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod _ 2,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcntLt, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 2 ∣ 2 ^ 32)]
  have hkeep8 : ∀ r, r ≠ .r9 → r ≠ .rcx → rb8.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    rw [agreeExcept_readReg64 hag8 r, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ h2.symm,
      readReg64_writeReg64_of_ne _ _ h2.symm, readReg64_writeReg64_of_ne _ _ h1.symm]
  have hr9_8 : rb8.readReg64 .r9 = BitVec.ofNat 64 (cnt - 1) := by
    rw [agreeExcept_readReg64 hag8 .r9, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
      readReg64_writeReg64_of_ne _ _ (by decide), readReg64_writeReg64_self]
  have hdf8 : rb8.rflags.df = rb0.rflags.df := by rw [agreeExcept_df hag8]; exact hdf
  refine step_cmp64_imm_jcc (offC := 0xb6) (lenC := 4) (offJ := 0xba) (lenJ := 2)
    (subC := [0x49#8, 0x83#8, 0xf9#8, 0x03#8]) (subJ := [0x73#8, 0x05#8]) (r := .r9) (imm := 3#64) (disp := 5#64) (cc := .ae)
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) fun rb9 hr9 hdf9 => ?_
  have hcondAe : X86.evalCond .ae (computeSub .Q64 (rb8.readReg64 .r9) 3#64 false rb8.rflags.df).2 = decide (3 ≤ cnt - 1) := by
    rw [evalCond_jae_subFlags, hr9_8, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl]
    by_cases h : 3 ≤ cnt - 1
    · have hle : BitVec.ofNat 64 3 ≤ BitVec.ofNat 64 (cnt - 1) := BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cnt - 1 < 2 ^ 64)]; exact h)
      simp [h, hle]
    · have hnl : ¬ BitVec.ofNat 64 3 ≤ BitVec.ofNat 64 (cnt - 1) := fun hle => by
        have := BitVec.le_def.mp hle; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cnt - 1 < 2 ^ 64)] at this; exact h this
      simp [h, hnl]
  rw [hcondAe, show base + BitVec.ofNat 64 0xbc + 5#64 = base + BitVec.ofNat 64 0xc1 by rw [bv64_add_ofNat]]
  by_cases hge : 4 ≤ cnt
  · simp only [show 3 ≤ cnt - 1 by omega, decide_true, ↓reduceIte]
    exact memcpy_large_at_0xc1 (cnt := cnt) hext h264 h351 hcap8 hcap264 h64 hn264 hge hcntEq hl1 hs hpre1
      ((hr9 .rax).trans ((hkeep8 .rax (by decide) (by decide)).trans hrax))
      ((hr9 .rsi).trans ((hkeep8 .rsi (by decide) (by decide)).trans hrsi))
      ((hr9 .rdx).trans ((hkeep8 .rdx (by decide) (by decide)).trans hrdx))
      ((hr9 .rsp).trans ((hkeep8 .rsp (by decide) (by decide)).trans hrsp))
      ((hr9 .rdi).trans ((hkeep8 .rdi (by decide) (by decide)).trans hrdi))
      ((hr9 .rcx).trans hrcx8) ((hr9 .r8).trans ((hkeep8 .r8 (by decide) (by decide)).trans hr8)) (hdf9.trans hdf8)
      (memcpyCs_of_eq hcs ((hr9 .rbx).trans (hkeep8 .rbx (by decide) (by decide)))
        ((hr9 .r12).trans (hkeep8 .r12 (by decide) (by decide)))
        ((hr9 .r13).trans (hkeep8 .r13 (by decide) (by decide)))
        ((hr9 .r14).trans (hkeep8 .r14 (by decide) (by decide)))
        ((hr9 .r15).trans (hkeep8 .r15 (by decide) (by decide))))
  · simp only [show ¬ 3 ≤ cnt - 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hcntEq3 : cnt = 3 := by omega
    refine step_xor32_self (off := 0xbc) (len := 3) (sub := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9)
      hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rbA hagA => ?_
    have hrA : ∀ r, rbA.readReg64 r = if r = .r9 then 0#64 else rb9.readReg64 r := fun r => by
      rw [agreeExcept_readReg64 hagA r]; by_cases h : r = .r9
      · subst h; simp [readReg64_writeReg64_self]
      · rw [ite_eq_right h]; exact readReg64_writeReg64_of_ne _ _ (Ne.symm h)
    have hJmp := step_jmp_rel (cfg := cfg) (pc := base + BitVec.ofNat 64 0xbf) (bs := [0xeb#8, 0x5f#8])
      (disp := 0x5f#64) (rb := rbA) (hext _) (by decide) (by decide) (by decide)
    simp only [List.length_cons, List.length_nil] at hJmp
    rw [show base + BitVec.ofNat 64 0xbf + BitVec.ofNat 64 2 + 0x5f#64 = base + BitVec.ofNat 64 0x120 by
      rw [bv64_add_ofNat base 0xbf 2, bv64_add_ofNat]] at hJmp
    refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0xbf) (len := 2) (by rw [h351]; omega) h264 (by decide)) hJmp ?_
    have hkA : ∀ r, r ≠ .r9 → rbA.readReg64 r = rb8.readReg64 r := fun r hne => by rw [hrA r, ite_eq_right hne, hr9 r]
    have hpre120 : bs1.take (lead + 16 * 0) = srcBs.take (lead + 16 * 0) := by
      simpa only [Nat.mul_zero, Nat.add_zero] using hpre1
    exact memcpy_at_0x120 (done4 := 0) (rem := 3) hext h264 h351 hcap8 hcap264 (by omega) hn264 hl1 hs
      (by decide) (by decide) (by dsimp [lead, srcMod]; omega) (by dsimp [lead, srcMod]; omega) hpre120
      ((hkA .rax (by decide)).trans ((hkeep8 .rax (by decide) (by decide)).trans hrax))
      ((hkA .rsi (by decide)).trans ((hkeep8 .rsi (by decide) (by decide)).trans hrsi))
      ((hkA .rdx (by decide)).trans ((hkeep8 .rdx (by decide) (by decide)).trans hrdx))
      ((hkA .rsp (by decide)).trans ((hkeep8 .rsp (by decide) (by decide)).trans hrsp))
      ((hkA .rdi (by decide)).trans ((hkeep8 .rdi (by decide) (by decide)).trans hrdi))
      ((hkA .rcx (by decide)).trans (by simpa [rem, hcntEq3] using hrcx8))
      (by rw [hrA .r9]; simp) (by rw [agreeExcept_df hagA]; exact hdf9.trans hdf8)
      (memcpyCs_of_eq hcs ((hkA .rbx (by decide)).trans (hkeep8 .rbx (by decide) (by decide)))
        ((hkA .r12 (by decide)).trans (hkeep8 .r12 (by decide) (by decide)))
        ((hkA .r13 (by decide)).trans (hkeep8 .r13 (by decide) (by decide)))
        ((hkA .r14 (by decide)).trans (hkeep8 .r14 (by decide) (by decide)))
        ((hkA .r15 (by decide)).trans (hkeep8 .r15 (by decide) (by decide))))

/-- Large-size setup at `0x95` (`n ≥ 64`) entering `memcpy_large_dispatch_0xac`. -/
private theorem memcpy_large_setup {cfg : RunCfg} {base dst src retAddr : BitVec 64} {qSrc : Dfrac}
    {rb0 rb : X86Regs} {cap n : Nat} {dstOld srcBs : List (BitVec 8)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none) (h264 : memcpyAtom.bytes.length ≤ 2 ^ 64)
    (h351 : memcpyAtom.bytes.length = 351) (hcap8 : 8 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (h64 : 64 ≤ n) (hn264 : n < 2 ^ 64) (_hsrcBnd : src.toNat + n ≤ 2 ^ 64)
    (hd : dstOld.length = n) (hs : srcBs.length = n)
    (hrax : rb.readReg64 .rax = dst) (hrsi : rb.readReg64 .rsi = src)
    (hrdx : rb.readReg64 .rdx = BitVec.ofNat 64 n) (hrsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 8#64)
    (hdf : rb.rflags.df = rb0.rflags.df) (hcs : MemcpyCs rb rb0) :
    X86.Reaches cfg (base + BitVec.ofNat 64 0x95)
      (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb ∗ X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.stackBytes (rb0.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)
      (MemcpyPost dst src qSrc srcBs rb0 retAddr cap) := by
  let srcMod := src.toNat % 16
  let lead := 16 - srcMod
  let cnt := (n - lead) / 16
  have hcntGe3 : 3 ≤ cnt := by dsimp [cnt, lead, srcMod]; omega
  refine step_copy_sse16 (offL := 0x95) (lenL := 3) (offS := 0x98) (lenS := 3) (wOff := 0)
    (subL := [0x0f#8, 0x10#8, 0x06#8]) (subS := [0x0f#8, 0x11#8, 0x00#8]) (kindL := .movups)
    (srcAddr := baseDispAddr .rsi 0#64) (dstAddr := baseDispAddr .rax 0#64)
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun s hrb => by rw [evalAddr_baseDisp, state_readReg64_eq hrb .rsi, hrsi, BitVec.add_zero])
    (fun h => by cases h)
    (fun s hrb => by rw [evalAddr_baseDisp, hrb .rax, hrax, BitVec.add_zero]) fun v0 => ?_
  let bs1 := listOverwrite dstOld 0 ((srcBs.drop 0).take 16)
  have hl1 : bs1.length = n := by dsimp [bs1]; rw [listOverwrite_length (by simp [hd, hs]; omega), hd]
  have hpre1 : bs1.take lead = srcBs.take lead := by
    have h16 : bs1.take 16 = srcBs.take 16 := by simpa [bs1] using overwrite_copy_prefix (p := 0) (off := 0) (k := 16) (hd.trans hs.symm) rfl (Nat.le_refl _) (by omega)
    rw [show bs1.take lead = (bs1.take 16).take lead by rw [List.take_take, Nat.min_eq_left (by dsimp [lead]; omega)],
      h16, List.take_take, Nat.min_eq_left (by dsimp [lead]; omega)]
  let rb0' := rb.writeXmm .xmm0 v0
  have hMov1 := step_mov_reg32_reg32 (cfg := cfg) (pc := base + BitVec.ofNat 64 0x9b) (bs := [0x89#8, 0xf7#8])
    (dst := .rdi) (src := .rsi) (rb := rb0') (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMov1; rw [bv64_add_ofNat] at hMov1
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x9b) (len := 2) (by rw [h351]; omega) h264 (by decide)) hMov1 ?_
  refine step_and32_imm (off := 0x9d) (len := 3) (sub := [0x83#8, 0xe7#8, 0x0f#8]) (r := .rdi) (imm := 0xf#64)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb2 hag2 => ?_
  have hrdi2 : rb2.readReg64 .rdi = BitVec.ofNat 64 srcMod := by
    rw [agreeExcept_readReg64 hag2 .rdi, readReg64_setRFlags, readReg64_writeReg64_self, readReg64_writeReg64_self,
      show rb0'.readReg64 .rsi = src from hrsi]
    change (((src.truncate 32).zeroExtend 64).truncate 32 &&& (0xf#64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 srcMod
    apply BitVec.eq_of_toNat_eq
    have htr : ((src.truncate 32).zeroExtend 64).truncate 32 = src.truncate 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; change (BitVec.setWidth 32 (BitVec.setWidth 64 _)).getLsbD i = _; simp [hi]
    rw [htr]; change (BitVec.setWidth 64 (BitVec.setWidth 32 src &&& 0xf#32)).toNat = (BitVec.ofNat 64 srcMod).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
      show (0xf#32 : BitVec 32).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod _ 4,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 32), BitVec.toNat_ofNat]
  refine step_lea_any (off := 0xa0) (len := 4) (sub := [0x4c#8, 0x8d#8, 0x04#8, 0x17#8]) (dst := .r8)
    (addr := { base := some .rdi, index := some (.rdx, .s1), disp := 0#64 }) (val := BitVec.ofNat 64 srcMod + BitVec.ofNat 64 n)
    hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide)
    (fun s hrb => by
      have hrdx2 : rb2.readReg64 .rdx = BitVec.ofNat 64 n := by
        rw [agreeExcept_readReg64 hag2 .rdx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ _ (by decide),
          readReg64_writeReg64_of_ne _ _ (by decide)]; exact hrdx
      simp only [X86.evalEffectiveOffset, X86.Scale.shift, Bool.false_eq_true, ↓reduceIte, state_readReg64_eq hrb .rdi, state_readReg64_eq hrb .rdx, hrdi2, hrdx2, BitVec.shiftLeft_zero, BitVec.add_zero]) ?_
  refine step_add64_imm_atom (off := 0xa4) (len := 4) (sub := [0x49#8, 0x83#8, 0xc0#8, 0xf0#8]) (r := .r8) (imm := 0xfffffffffffffff0#64)
    hext (by rw [h351]; omega) h264 (by decide) rfl (by decide) (by decide) (by decide) fun rb4 hk4 hr8_4 hdf4 => ?_
  have hr8_4' : rb4.readReg64 .r8 = BitVec.ofNat 64 (n - lead) := by
    rw [hr8_4, readReg64_writeReg64_self, ← BitVec.ofNat_add]
    have hsm : srcMod ≤ src.toNat := Nat.mod_le _ _
    have hEq : srcMod + n - 16 = n - lead := by dsimp [lead]; omega
    have h16 : BitVec.ofNat 64 (n - lead) + 16#64 = BitVec.ofNat 64 (srcMod + n) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1; dsimp [lead]; omega
    rw [← h16, BitVec.add_assoc, show (16#64 : BitVec 64) + 0xfffffffffffffff0#64 = 0#64 by decide, BitVec.add_zero]
  refine step_shift_imm (off := 0xa8) (len := 4) (sub := [0x49#8, 0xc1#8, 0xe8#8, 0x04#8]) (op := .shr) (sz := .Q64)
    (r := .r8) (sc := .imm 4#8) (k := 4) hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide)
    (Or.inr rfl) (Or.inr rfl) (Or.inr ⟨4#8, rfl, rfl⟩) (by decide) (by decide) (by decide) fun rb5 hag5 => ?_
  have hr8_5 : rb5.readReg64 .r8 = BitVec.ofNat 64 cnt := by
    rw [agreeExcept_readReg64 hag5 .r8, readReg64_writeReg64_self, hr8_4']
    apply BitVec.eq_of_toNat_eq; dsimp [shiftVal, cnt]
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [lead]; omega), Nat.mod_eq_of_lt (by dsimp [lead]; omega), Nat.shiftRight_eq_div_pow]
  have hkeep5 : ∀ r, r ≠ .rdi → r ≠ .r8 → rb5.readReg64 r = rb.readReg64 r := fun r h1 h2 => by
    rw [agreeExcept_readReg64 hag5 r, readReg64_writeReg64_of_ne _ _ h2.symm, hk4 r h2,
      readReg64_writeReg64_of_ne _ _ h2.symm, agreeExcept_readReg64 hag2 r, readReg64_setRFlags,
      readReg64_writeReg64_of_ne _ _ h1.symm, readReg64_writeReg64_of_ne _ _ h1.symm]; rfl
  have hrdi5 : rb5.readReg64 .rdi = BitVec.ofNat 64 srcMod := by
    rw [agreeExcept_readReg64 hag5 .rdi, readReg64_writeReg64_of_ne _ _ (by decide), hk4 .rdi (by decide),
      readReg64_writeReg64_of_ne _ _ (by decide), hrdi2]
  have hdf5 : rb5.rflags.df = rb0.rflags.df := by
    rw [agreeExcept_df hag5]; change rb4.rflags.df = rb0.rflags.df
    rw [hdf4]; change rb2.rflags.df = rb0.rflags.df
    rw [agreeExcept_df hag2]; exact hdf
  exact memcpy_large_dispatch_0xac (cnt := cnt) hext h264 h351 hcap8 hcap264 h64 hn264 hcntGe3 rfl hl1 hs hpre1
    ((hkeep5 .rax (by decide) (by decide)).trans hrax) ((hkeep5 .rsi (by decide) (by decide)).trans hrsi)
    ((hkeep5 .rdx (by decide) (by decide)).trans hrdx) ((hkeep5 .rsp (by decide) (by decide)).trans hrsp)
    hrdi5 hr8_5 hdf5
    (memcpyCs_of_eq hcs (hkeep5 .rbx (by decide) (by decide)) (hkeep5 .r12 (by decide) (by decide))
      (hkeep5 .r13 (by decide) (by decide)) (hkeep5 .r14 (by decide) (by decide)) (hkeep5 .r15 (by decide) (by decide)))

/-- Whole-function `FnSpecAt` proof for stock Zig/musl x86-64 `memcpy(dst, src, n)`. -/
public theorem memcpy_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (dst src : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memcpyAtomId)
      (CodeAtomLoaded memcpyAtom pl)
      (memcpyFnSpec dst src qSrc srcBs dstOld) := by
  intro rb0 retAddr cap _ _ hcap
  dsimp only [FnSpecAt, memcpyFnSpec, tlsRes]
  have hargs : readCallConvArgs sysv6Cc rb0 =
      [.int .w64 (rb0.readReg64 .rdi), .int .w64 (rb0.readReg64 .rsi), .int .w64 (rb0.readReg64 .rdx),
       .int .w64 (rb0.readReg64 .rcx), .int .w64 (rb0.readReg64 .r8), .int .w64 (rb0.readReg64 .r9)] :=
    readCallConvArgs_sysv6 rb0
  rw [hargs]; dsimp only
  have hcodeAll : CodeAtomLoaded memcpyAtom pl ⊢ X86.codeAt (pl.atomAddr memcpyAtomId) memcpyAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ CodeAtomLoaded memcpyAtom pl ∗ _)
    (X86.sepConj_mono_left _ hcodeAll)) ?_
  refine X86.Reaches.mono_pre (by
    sep_perm : _ ⊢ ⌜rb0.readReg64 .rdi = dst ∧ rb0.readReg64 .rsi = src ∧
        (rb0.readReg64 .rdx).toNat = srcBs.length ∧ dstOld.length = srcBs.length ∧
        dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      (X86.codeAt (pl.atomAddr memcpyAtomId) memcpyAtom.bytes ∗ X86.regsOwn rb0 ∗
        X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi0, hrsi0, hrdx0, hdLen, hdstBnd, hsrcBnd⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _)
    (reaches_stackBytes_cap fun hcap264 => ?_)
  let base := pl.atomAddr memcpyAtomId
  let n := srcBs.length
  have hext : ∀ pc, (pureMemCfg onExit oom onFault).prog.externAt? pc = none := fun _ => rfl
  have h351 : memcpyAtom.bytes.length = 351 := memcpyAtom_len
  have h264 : memcpyAtom.bytes.length ≤ 2 ^ 64 := by rw [h351]; decide
  have hcap8 : 8 ≤ cap := by dsimp [memcpyFnSpec] at hcap; omega
  have hn264 : n < 2 ^ 64 := by
    have := (rb0.readReg64 .rdx).isLt; dsimp [n]; omega
  have hrdx : rb0.readReg64 .rdx = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [hrdx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn264]
  -- 0x00: push rbp; 0x01: mov rbp, rsp; 0x04: mov rax, rdi
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _) ?_
  refine split_stackBytes_pre hcap8 hcap264 ?_
  have hPush := X86.step_push_reg64 (cfg := pureMemCfg onExit oom onFault) (pc := base + BitVec.ofNat 64 0)
    (bs := [0x55#8]) (src := .rbp) (rb := rb0) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hPush; rw [bv64_add_ofNat] at hPush
  have hpc0 : pl.atomAddr memcpyAtomId = base + BitVec.ofNat 64 0 := by
    dsimp [base]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base memcpyAtom.bytes ∗
    (X86.regsOwn rb0 ∗ X86.ptsToUninit (rb0.readReg64 .rsp - 8#64) 8) ∗ _)) ?_
  rw [hpc0]
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0) (len := 1) (sub := [0x55#8]) (by rw [h351]; omega) h264 (by decide))
    (X86.Reaches.mono_pre (by sep_perm) hPush) ?_
  let rb1 := rb0.writeReg64 .rsp (rb0.readReg64 .rsp - 8#64)
  have hMovBp := step_mov_reg64_reg64 (cfg := pureMemCfg onExit oom onFault) (pc := base + BitVec.ofNat 64 1)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMovBp; rw [bv64_add_ofNat] at hMovBp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.codeAt base memcpyAtom.bytes ∗ X86.regsOwn rb1 ∗ _)) ?_
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 1) (len := 3) (by rw [h351]; omega) h264 (by decide)) hMovBp ?_
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  have hMovAx := step_mov_reg64_reg64 (cfg := pureMemCfg onExit oom onFault) (pc := base + BitVec.ofNat 64 4)
    (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  simp only [List.length_cons, List.length_nil] at hMovAx; rw [bv64_add_ofNat] at hMovAx
  refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 4) (len := 3) (by rw [h351]; omega) h264 (by decide)) hMovAx ?_
  let rb3 := rb2.writeReg64 .rax (rb2.readReg64 .rdi)
  have hrax3 : rb3.readReg64 .rax = dst := by simp [rb3, rb2, rb1, readReg64_writeReg64_self, readReg64_writeReg64_of_ne, hrdi0]
  have hrsi3 : rb3.readReg64 .rsi = src := by simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne, hrsi0]
  have hrdx3 : rb3.readReg64 .rdx = BitVec.ofNat 64 n := by simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne, hrdx]
  have hrsp3 : rb3.readReg64 .rsp = rb0.readReg64 .rsp - 8#64 := by simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hcs3 : MemcpyCs rb3 rb0 := ⟨by simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne], by simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne],
    by simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne], by simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne], by simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne]⟩
  have hdf3 : rb3.rflags.df = rb0.rflags.df := rfl
  have hja : ∀ (k : Nat) (hk : k < 2 ^ 64) (df : Bool),
      X86.evalCond .a (computeSub .Q64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 k) false df).2 = decide (k < n) := fun k hk df => by
    rw [evalCond_ja_subFlags]
    by_cases h : k < n
    · have hlt : BitVec.ofNat 64 k < BitVec.ofNat 64 n := BitVec.lt_def.mpr (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn264]; exact h)
      simp [h, hlt]
    · have hnl : ¬ BitVec.ofNat 64 k < BitVec.ofNat 64 n := fun hlt => by
        have := BitVec.lt_def.mp hlt; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn264] at this; exact h this
      simp [h, hnl]
  -- 0x07: cmp rdx, 0xf; 0x0b: ja 0x3a
  refine step_cmp64_imm_jcc (offC := 0x07) (lenC := 4) (offJ := 0x0b) (lenJ := 2)
    (subC := [0x48#8, 0x83#8, 0xfa#8, 0x0f#8]) (subJ := [0x77#8, 0x2d#8]) (r := .rdx) (imm := 0xf#64) (disp := 0x2d#64) (cc := .a)
    hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) fun rb4 hr4 hdf4 => ?_
  rw [hrdx3, show (0xf#64 : BitVec 64) = BitVec.ofNat 64 15 from rfl, hja 15 (by decide),
    show base + BitVec.ofNat 64 0x0d + 0x2d#64 = base + BitVec.ofNat 64 0x3a by rw [bv64_add_ofNat]]
  by_cases hgt15 : 15 < n
  · simp only [hgt15, decide_true, ↓reduceIte]
    -- 0x3a: cmp rdx, 0x3f; 0x3e: ja 0x95
    refine step_cmp64_imm_jcc (offC := 0x3a) (lenC := 4) (offJ := 0x3e) (lenJ := 2)
      (subC := [0x48#8, 0x83#8, 0xfa#8, 0x3f#8]) (subJ := [0x77#8, 0x55#8]) (r := .rdx) (imm := 0x3f#64) (disp := 0x55#64) (cc := .a)
      hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) fun rb5 hr5 hdf5 => ?_
    rw [hr4 .rdx, hrdx3, show (0x3f#64 : BitVec 64) = BitVec.ofNat 64 63 from rfl, hja 63 (by decide),
      show base + BitVec.ofNat 64 0x40 + 0x55#64 = base + BitVec.ofNat 64 0x95 by rw [bv64_add_ofNat]]
    by_cases hgt63 : 63 < n
    · simp only [hgt63, decide_true, ↓reduceIte]
      refine X86.Reaches.mono_pre (by sep_perm) (memcpy_large_setup hext h264 h351 hcap8 hcap264 (by omega) hn264 hsrcBnd hdLen rfl
        ((hr5 .rax).trans ((hr4 .rax).trans hrax3)) ((hr5 .rsi).trans ((hr4 .rsi).trans hrsi3))
        ((hr5 .rdx).trans ((hr4 .rdx).trans hrdx3)) ((hr5 .rsp).trans ((hr4 .rsp).trans hrsp3))
        (hdf5.trans (hdf4.trans hdf3))
        (memcpyCs_of_eq hcs3 ((hr5 .rbx).trans (hr4 .rbx)) ((hr5 .r12).trans (hr4 .r12))
          ((hr5 .r13).trans (hr4 .r13)) ((hr5 .r14).trans (hr4 .r14)) ((hr5 .r15).trans (hr4 .r15))))
    · simp only [hgt63, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine X86.Reaches.mono_pre (by sep_perm) (memcpy_16_63 hext h264 h351 hcap8 hcap264 (by omega) (by omega) hdLen rfl
        ((hr5 .rax).trans ((hr4 .rax).trans hrax3)) ((hr5 .rsi).trans ((hr4 .rsi).trans hrsi3))
        ((hr5 .rdx).trans ((hr4 .rdx).trans hrdx3)) ((hr5 .rsp).trans ((hr4 .rsp).trans hrsp3))
        (hdf5.trans (hdf4.trans hdf3))
        (memcpyCs_of_eq hcs3 ((hr5 .rbx).trans (hr4 .rbx)) ((hr5 .r12).trans (hr4 .r12))
          ((hr5 .r13).trans (hr4 .r13)) ((hr5 .r14).trans (hr4 .r14)) ((hr5 .r15).trans (hr4 .r15))))
  · simp only [hgt15, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- 0x0d: cmp rdx, 0x3; 0x11: ja 0x69
    refine step_cmp64_imm_jcc (offC := 0x0d) (lenC := 4) (offJ := 0x11) (lenJ := 2)
      (subC := [0x48#8, 0x83#8, 0xfa#8, 0x03#8]) (subJ := [0x77#8, 0x56#8]) (r := .rdx) (imm := 3#64) (disp := 0x56#64) (cc := .a)
      hext h264 rfl (by rw [h351]; omega) (by decide) rfl (by decide) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) fun rb5 hr5 hdf5 => ?_
    rw [hr4 .rdx, hrdx3, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hja 3 (by decide),
      show base + BitVec.ofNat 64 0x13 + 0x56#64 = base + BitVec.ofNat 64 0x69 by rw [bv64_add_ofNat]]
    by_cases hgt3 : 3 < n
    · simp only [hgt3, decide_true, ↓reduceIte]
      refine X86.Reaches.mono_pre (by sep_perm) (memcpy_4_15 hext h264 h351 hcap8 hcap264 (by omega) (by omega) hdLen rfl
        ((hr5 .rax).trans ((hr4 .rax).trans hrax3)) ((hr5 .rsi).trans ((hr4 .rsi).trans hrsi3))
        ((hr5 .rdx).trans ((hr4 .rdx).trans hrdx3)) ((hr5 .rsp).trans ((hr4 .rsp).trans hrsp3))
        (hdf5.trans (hdf4.trans hdf3))
        (memcpyCs_of_eq hcs3 ((hr5 .rbx).trans (hr4 .rbx)) ((hr5 .r12).trans (hr4 .r12))
          ((hr5 .r13).trans (hr4 .r13)) ((hr5 .r14).trans (hr4 .r14)) ((hr5 .r15).trans (hr4 .r15))))
    · simp only [hgt3, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- 0x13: test rdx, rdx; 0x16: je 0x15d
      refine step_test64_self (off := 0x13) (len := 3) (sub := [0x48#8, 0x85#8, 0xd2#8]) (r := .rdx)
        hext (by rw [h351]; omega) h264 (by decide) (by decide) (by decide) (by decide) fun rb6 hag6 => ?_
      have hr6 : ∀ r, rb6.readReg64 r = rb5.readReg64 r := fun r => agreeExcept_readReg64 hag6 r
      have hdf6 : rb6.rflags.df = rb5.rflags.df := by rw [agreeExcept_df hag6]; rfl
      have hJe := step_jcc_rel (cfg := pureMemCfg onExit oom onFault) (pc := base + BitVec.ofNat 64 0x16)
        (bs := [0x0f#8, 0x84#8, 0x41#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .e) (disp := 0x141#64) (rb := rb6)
        (hext _) (by decide) (by decide) (by decide)
      simp only [List.length_cons, List.length_nil] at hJe
      rw [show base + BitVec.ofNat 64 0x16 + BitVec.ofNat 64 6 = base + BitVec.ofNat 64 0x1c by rw [bv64_add_ofNat],
        show base + BitVec.ofNat 64 0x1c + 0x141#64 = base + BitVec.ofNat 64 0x15d by rw [bv64_add_ofNat]] at hJe
      refine X86.Reaches.step_code_in_ctx (codeAt_noReloc_sub (off := 0x16) (len := 6) (by rw [h351]; omega) h264 (by decide)) hJe ?_
      have hzf6 : rb6.rflags.zf = (rb5.readReg64 .rdx == 0#64) := by
        have := (hag6.2.2.1.2.2.2.1 (by decide)).symm
        simpa [X86Regs.setRFlags, computeLogicFlags, opSizeMask, bv64_and_allOnes] using this
      have hcz : X86.evalCond .e rb6.rflags = decide (n = 0) := by
        dsimp only [X86.evalCond]; rw [hzf6, hr5 .rdx, hr4 .rdx, hrdx3]
        by_cases hn0 : n = 0
        · rw [hn0]; decide
        · have hne : BitVec.ofNat 64 n ≠ 0#64 := by intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
          simp [hn0, hne]
      rw [hcz]; by_cases hn0 : n = 0
      · simp only [hn0, decide_true, ↓reduceIte]
        have hEq : dstOld = srcBs := by
          cases dstOld <;> cases srcBs <;> simp [n] at hn0 hdLen ⊢
        subst hEq
        refine X86.Reaches.mono_pre (by sep_perm) (step_pop_rbp_ret (offPop := 0x15d) (offRet := 0x15e)
          hext h264 (by rw [h351]; omega) rfl hcap8 hcap264 (by decide) (by decide)
          ((hr6 .rax).trans ((hr5 .rax).trans ((hr4 .rax).trans hrax3)))
          ((hr6 .rsp).trans ((hr5 .rsp).trans ((hr4 .rsp).trans hrsp3)))
          (hdf6.trans (hdf5.trans (hdf4.trans hdf3)))
          (memcpyCs_of_eq hcs3 ((hr6 .rbx).trans ((hr5 .rbx).trans (hr4 .rbx)))
            ((hr6 .r12).trans ((hr5 .r12).trans (hr4 .r12))) ((hr6 .r13).trans ((hr5 .r13).trans (hr4 .r13)))
            ((hr6 .r14).trans ((hr5 .r14).trans (hr4 .r14))) ((hr6 .r15).trans ((hr5 .r15).trans (hr4 .r15)))))
      · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine X86.Reaches.mono_pre (by sep_perm) (memcpy_1_3 hext h264 h351 hcap8 hcap264 (by omega) (by omega) hdLen rfl
          ((hr6 .rax).trans ((hr5 .rax).trans ((hr4 .rax).trans hrax3)))
          ((hr6 .rsi).trans ((hr5 .rsi).trans ((hr4 .rsi).trans hrsi3)))
          ((hr6 .rdx).trans ((hr5 .rdx).trans ((hr4 .rdx).trans hrdx3)))
          ((hr6 .rsp).trans ((hr5 .rsp).trans ((hr4 .rsp).trans hrsp3)))
          (hdf6.trans (hdf5.trans (hdf4.trans hdf3)))
          (memcpyCs_of_eq hcs3 ((hr6 .rbx).trans ((hr5 .rbx).trans (hr4 .rbx)))
            ((hr6 .r12).trans ((hr5 .r12).trans (hr4 .r12))) ((hr6 .r13).trans ((hr5 .r13).trans (hr4 .r13)))
            ((hr6 .r14).trans ((hr5 .r14).trans (hr4 .r14))) ((hr6 .r15).trans ((hr5 .r15).trans (hr4 .r15)))))

/-- Uninitialized-destination contract for `memcpy(dst, src, srcBs.length)`. -/
@[expose] public def memcpyUninitFnSpec (dst src : BitVec 64) (qSrc : Dfrac) (srcBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 d :: .int .w64 s :: .int .w64 len :: _ =>
          ⌜d = dst ∧ s = src ∧ len.toNat = srcBs.length ∧
           dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit dst srcBs.length ∗ X86.ptsTo src qSrc srcBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs }

/-- Corollary: `memcpy` writing into an uninitialized buffer `ptsToUninit dst srcBs.length`. -/
public theorem memcpy_uninit_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (dst src : BitVec 64) (qSrc : Dfrac) (srcBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memcpyAtomId)
      (CodeAtomLoaded memcpyAtom pl)
      (memcpyUninitFnSpec dst src qSrc srcBs) := by
  intro rb0 retAddr cap halign hdf hcap
  dsimp only [FnSpecAt, memcpyUninitFnSpec, tlsRes]
  have hargs : readCallConvArgs sysv6Cc rb0 =
      [.int .w64 (rb0.readReg64 .rdi), .int .w64 (rb0.readReg64 .rsi), .int .w64 (rb0.readReg64 .rdx),
       .int .w64 (rb0.readReg64 .rcx), .int .w64 (rb0.readReg64 .r8), .int .w64 (rb0.readReg64 .r9)] :=
    readCallConvArgs_sysv6 rb0
  rw [hargs]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.ptsToUninit dst srcBs.length ∗ _) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo dst srcBs.length fun dstOld hlen => ?_
  have h := memcpy_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) dst src qSrc srcBs dstOld rb0 retAddr cap halign hdf hcap
  dsimp only [FnSpecAt, memcpyFnSpec, tlsRes] at h
  rw [hargs] at h; dsimp only at h
  simp only [X86.emp_sepConj] at h
  refine X86.Reaches.mono_pre ?_ h
  refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜rb0.readReg64 .rdi = dst ∧ rb0.readReg64 .rsi = src ∧
      (rb0.readReg64 .rdx).toNat = srcBs.length ∧ dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗ _) ?_
  refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  have hp : rb0.readReg64 .rdi = dst ∧ rb0.readReg64 .rsi = src ∧ (rb0.readReg64 .rdx).toNat = srcBs.length ∧
      dstOld.length = srcBs.length ∧ dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64 :=
    ⟨h1, h2, h3, hlen, h4, h5⟩
  exact X86.Entails.trans (X86.pure_sepConj_intro_left hp (X86.Entails.refl _)) (by sep_perm)

/-- Disjoint-buffer `memmove` contract (`Spec.lean` aliases `memmoveFnSpec := memcpyFnSpec`,
    and Zig/musl static builds route disjoint `memmove` calls through `memcpyAtom`). -/
public theorem memmove_of_memcpy_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} (dst src : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr memcpyAtomId)
      (CodeAtomLoaded memcpyAtom pl)
      (memmoveFnSpec dst src qSrc srcBs dstOld) :=
  memcpy_fnSpecAt dst src qSrc srcBs dstOld

end VerifiedLibraries.MuslX86

end
