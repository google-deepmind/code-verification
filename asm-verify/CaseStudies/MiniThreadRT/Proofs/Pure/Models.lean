/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure Functional Models for `CaseStudies.MiniThreadRT`

Pure functional specifications and algebraic self-check correctness theorems for
all 10 concurrent C programs in `CaseStudies/MiniThreadRT/Implementation/c/` and
the shared pure helpers in `CaseStudies/MiniThreadRT/Implementation/mt/mt.c`.
-/

set_option autoImplicit false

namespace CaseStudies.MiniThreadRT.Proofs.Pure

/-! ## 0. Little-Endian Decoding & Associative Fold Helper -/

@[expose] public def loadLe32 (b0 b1 b2 b3 : BitVec 8) : BitVec 64 :=
  b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) ||| (b3.zeroExtend 64 <<< 24)
@[expose] public def bytesToU32s : List (BitVec 8) → List (BitVec 64)
  | b0 :: b1 :: b2 :: b3 :: rest => loadLe32 b0 b1 b2 b3 :: bytesToU32s rest
  | _ => []
public theorem bytesToU32s_length (bs : List (BitVec 8)) : (bytesToU32s bs).length = bs.length / 4 := by
  fun_induction bytesToU32s bs with
  | case1 _ _ _ _ _ ih => simp only [List.length_cons, ih]; omega
  | case2 bs h =>
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
    all_goals first | (simp; done) | exact absurd rfl (h _ _ _ _ _)

@[expose] public def loadLe64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) ||| (b3.zeroExtend 64 <<< 24) |||
  (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) ||| (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)
@[expose] public def bytesToU64s : List (BitVec 8) → List (BitVec 64)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => loadLe64 b0 b1 b2 b3 b4 b5 b6 b7 :: bytesToU64s rest
  | _ => []
public theorem bytesToU64s_length (bs : List (BitVec 8)) : (bytesToU64s bs).length = bs.length / 8 := by
  fun_induction bytesToU64s bs with
  | case1 _ _ _ _ _ _ _ _ _ ih => simp only [List.length_cons, ih]; omega
  | case2 bs h =>
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals first | (simp; done) | exact absurd rfl (h _ _ _ _ _ _ _ _ _)

private theorem foldl_shift {α β : Type} (op : α → α → α) (f : β → α) (zero : α)
    (hzl : ∀ x, op zero x = x) (hzr : ∀ x, op x zero = x)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z)) (acc : α) (xs : List β) :
    xs.foldl (fun a b => op a (f b)) acc = op acc (xs.foldl (fun a b => op a (f b)) zero) := by
  induction xs generalizing acc with
  | nil => simp [hzr]
  | cons x _ ih => simp only [List.foldl_cons, hzl]; rw [ih (op acc (f x)), ih (f x), hassoc]

/-! ## 1. Chunking, Reverse, Partitioning & Byte Aggregates
(`goroutine_pipe`, `pipeline_reverse`, `parallel_count`, `prodcons_queue`) -/

@[expose] public def chunkBytesAux (chunkSize : Nat) (h : 0 < chunkSize) :
    List (BitVec 8) → List (List (BitVec 8))
  | [] => []
  | b :: bs => (b :: bs).take chunkSize :: chunkBytesAux chunkSize h ((b :: bs).drop chunkSize)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega
@[expose] public def chunkBytes (bs : List (BitVec 8)) (chunkSize : Nat) : List (List (BitVec 8)) :=
  if h : 0 < chunkSize then chunkBytesAux chunkSize h bs else []

public theorem chunkBytes_flatten (bs : List (BitVec 8)) (k : Nat) (hk : 0 < k) :
    (chunkBytes bs k).flatten = bs := by
  simp only [chunkBytes, hk, ↓reduceDIte]
  fun_induction chunkBytesAux k hk bs with
  | case1 => simp | case2 _ _ ih => simp only [List.flatten_cons, ih, List.take_append_drop]
public theorem chunkBytes_length (bs : List (BitVec 8)) (k : Nat) (hk : 0 < k) :
    (chunkBytes bs k).length = (bs.length + k - 1) / k := by
  simp only [chunkBytes, hk, ↓reduceDIte]
  fun_induction chunkBytesAux k hk bs with
  | case1 => simp only [List.length_nil, Nat.zero_add]; exact (Nat.div_eq_of_lt (by omega)).symm
  | case2 _ rest ih =>
    rw [List.length_cons, ih, List.length_drop, List.length_cons]
    by_cases hle : rest.length + 1 ≤ k
    · rw [show rest.length + 1 - k = 0 by omega, show (0 + k - 1) / k = 0 from Nat.div_eq_of_lt (by omega),
          show rest.length + 1 + k - 1 = rest.length + k by omega, Nat.add_div_right _ hk, Nat.div_eq_of_lt (by omega)]
    · rw [show rest.length + 1 + k - 1 = (rest.length + 1 - k + k - 1) + k by omega, Nat.add_div_right _ hk]
public theorem chunkBytes_getElem? (bs : List (BitVec 8)) (k : Nat) (hk : 0 < k) (i : Nat)
    (hi : i < (chunkBytes bs k).length) : (chunkBytes bs k)[i]? = some ((bs.drop (i * k)).take k) := by
  simp only [chunkBytes, hk, ↓reduceDIte] at hi ⊢
  fun_induction chunkBytesAux k hk bs generalizing i with
  | case1 => simp at hi
  | case2 _ _ ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.length_cons] at hi; simp only [List.getElem?_cons_succ]
      rw [ih j (by omega), List.drop_drop, show k + j * k = (j + 1) * k by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]

public theorem reverse_reverse_bytes (bs : List (BitVec 8)) : bs.reverse.reverse = bs := List.reverse_reverse bs
public theorem pipelineReverse_roundtrip (bs : List (BitVec 8)) (k : Nat) (hk : 0 < k) :
    ((chunkBytes bs k).map (fun c => c.reverse.reverse)).flatten = bs := by
  have hmap : (chunkBytes bs k).map (fun c => c.reverse.reverse) = chunkBytes bs k := by simp [List.reverse_reverse]
  rw [hmap, chunkBytes_flatten bs k hk]

@[expose] public def countLines (bs : List (BitVec 8)) : BitVec 64 :=
  bs.foldl (fun acc b => acc + if b == 0x0a#8 then 1#64 else 0#64) 0#64
@[expose] public def sumBytes (bs : List (BitVec 8)) : BitVec 64 := bs.foldl (fun acc b => acc + b.zeroExtend 64) 0#64
@[expose] public def xorBytes (bs : List (BitVec 8)) : BitVec 64 := bs.foldl (fun acc b => acc ^^^ b.zeroExtend 64) 0#64

public theorem countLines_append (a b : List (BitVec 8)) : countLines (a ++ b) = countLines a + countLines b := by
  simpa [countLines, List.foldl_append] using
    foldl_shift (· + ·) (fun b => if b == 0x0a#8 then 1#64 else 0#64) 0#64 BitVec.zero_add BitVec.add_zero BitVec.add_assoc (countLines a) b
public theorem sumBytes_append (a b : List (BitVec 8)) : sumBytes (a ++ b) = sumBytes a + sumBytes b := by
  simpa [sumBytes, List.foldl_append] using
    foldl_shift (· + ·) (fun b => b.zeroExtend 64) 0#64 BitVec.zero_add BitVec.add_zero BitVec.add_assoc (sumBytes a) b
public theorem xorBytes_append (a b : List (BitVec 8)) : xorBytes (a ++ b) = xorBytes a ^^^ xorBytes b := by
  simpa [xorBytes, List.foldl_append] using
    foldl_shift (· ^^^ ·) (fun b => b.zeroExtend 64) 0#64 (fun _ => BitVec.zero_xor) (fun _ => BitVec.xor_zero) BitVec.xor_assoc (xorBytes a) b

@[expose] public def partitionRange (bs : List (BitVec 8)) (workers : Nat) : List (List (BitVec 8)) :=
  (List.range workers).map fun w =>
    let s := (w * bs.length) / workers; let e := ((w + 1) * bs.length) / workers; (bs.drop s).take (e - s)
public theorem partitionRange_flatten (bs : List (BitVec 8)) (workers : Nat) (hw : 0 < workers) :
    (partitionRange bs workers).flatten = bs := by
  suffices h : ∀ k ≤ workers, ((List.range k).map fun w =>
      (bs.drop ((w * bs.length) / workers)).take (((w + 1) * bs.length) / workers - (w * bs.length) / workers)).flatten =
      bs.take ((k * bs.length) / workers) by
    have hfull := h workers (Nat.le_refl _); rwa [Nat.mul_div_cancel_left _ hw, List.take_length] at hfull
  intro k hk; induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        ih (by omega), ← List.take_add, Nat.add_sub_cancel' (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ m)))]

/-! ## 2. IEEE 802.3 CRC32 & Table Equivalence (`fanout_crc32`, `lazy_once_crc`) -/

@[expose] public def crc32StepBit (c : BitVec 32) : BitVec 32 := (c >>> 1) ^^^ (0xedb88320#32 &&& (0#32 - (c &&& 1#32)))
@[expose] public def crc32StepByte (c : BitVec 32) (b : BitVec 8) : BitVec 32 := Nat.repeat crc32StepBit 8 (c ^^^ b.zeroExtend 32)
@[expose] public def crc32Update (crc : BitVec 32) (bs : List (BitVec 8)) : BitVec 32 := ~~~ (bs.foldl crc32StepByte (~~~ crc))

public theorem crc32StepBit_eq_if (c : BitVec 32) :
    crc32StepBit c = if (c &&& 1#32) == 1#32 then (c >>> 1) ^^^ 0xedb88320#32 else c >>> 1 := by
  have hlt : (c &&& 1#32).toNat < 2 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rcases (by omega : (c &&& 1#32).toNat = 0 ∨ (c &&& 1#32).toNat = 1) with h0 | h1
  · simp [crc32StepBit, BitVec.eq_of_toNat_eq (by simpa using h0 : (c &&& 1#32).toNat = (0#32).toNat)]
  · simp [crc32StepBit, BitVec.eq_of_toNat_eq (by simpa using h1 : (c &&& 1#32).toNat = (1#32).toNat)]

public theorem crc32Update_nil (crc : BitVec 32) : crc32Update crc [] = crc := by simp [crc32Update]
public theorem crc32Update_append (crc : BitVec 32) (a b : List (BitVec 8)) :
    crc32Update crc (a ++ b) = crc32Update (crc32Update crc a) b := by simp [crc32Update, List.foldl_append]
public theorem crc32Update_flatten (crc : BitVec 32) (chunks : List (List (BitVec 8))) :
    crc32Update crc chunks.flatten = chunks.foldl crc32Update crc := by
  induction chunks generalizing crc with
  | nil => simp [crc32Update_nil] | cons _ _ ih => simp only [List.flatten_cons, List.foldl_cons, crc32Update_append, ih]
public theorem crc32Update_chunked_eq (bs : List (BitVec 8)) (stride : Nat) (hs : 0 < stride) :
    (chunkBytes bs stride).foldl crc32Update 0#32 = crc32Update 0#32 bs := by
  rw [← crc32Update_flatten, chunkBytes_flatten bs stride hs]

@[expose] public def crc32TableEntry (i : BitVec 8) : BitVec 32 := crc32StepByte 0#32 i
@[expose] public def crc32TableStep (c : BitVec 32) (b : BitVec 8) : BitVec 32 :=
  (c >>> 8) ^^^ crc32TableEntry ((c ^^^ b.zeroExtend 32).truncate 8)
@[expose] public def crc32TableUpdate (crc : BitVec 32) (bs : List (BitVec 8)) : BitVec 32 :=
  ~~~ (bs.foldl crc32TableStep (~~~ crc))

private theorem crc32StepBit_xor (x y : BitVec 32) : crc32StepBit (x ^^^ y) = crc32StepBit x ^^^ crc32StepBit y := by
  have hx : (x &&& 1#32).toNat < 2 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : (y &&& 1#32).toNat < 2 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hand : (x ^^^ y) &&& 1#32 = (x &&& 1#32) ^^^ (y &&& 1#32) :=
    BitVec.eq_of_getLsbD_eq fun i _ => by simp [Bool.and_xor_distrib_right]
  have hshr : (x ^^^ y) >>> 1 = (x >>> 1) ^^^ (y >>> 1) := BitVec.eq_of_getLsbD_eq fun i _ => by simp
  rw [crc32StepBit_eq_if, crc32StepBit_eq_if, crc32StepBit_eq_if, hand, hshr]
  rcases (by omega : (x &&& 1#32).toNat = 0 ∨ (x &&& 1#32).toNat = 1) with hx0 | hx1 <;>
  rcases (by omega : (y &&& 1#32).toNat = 0 ∨ (y &&& 1#32).toNat = 1) with hy0 | hy1
  · simp [BitVec.eq_of_toNat_eq (by simpa using hx0 : (x &&& 1#32).toNat = (0#32).toNat),
          BitVec.eq_of_toNat_eq (by simpa using hy0 : (y &&& 1#32).toNat = (0#32).toNat)]
  · simp [BitVec.eq_of_toNat_eq (by simpa using hx0 : (x &&& 1#32).toNat = (0#32).toNat),
          BitVec.eq_of_toNat_eq (by simpa using hy1 : (y &&& 1#32).toNat = (1#32).toNat), BitVec.xor_assoc]
  · simp only [BitVec.eq_of_toNat_eq (by simpa using hx1 : (x &&& 1#32).toNat = (1#32).toNat),
               BitVec.eq_of_toNat_eq (by simpa using hy0 : (y &&& 1#32).toNat = (0#32).toNat),
               BitVec.xor_zero, beq_self_eq_true, ↓reduceIte, show (0#32 == 1#32) = false by decide, Bool.false_eq_true]
    rw [BitVec.xor_assoc, BitVec.xor_comm (y >>> 1), ← BitVec.xor_assoc]
  · simp only [BitVec.eq_of_toNat_eq (by simpa using hx1 : (x &&& 1#32).toNat = (1#32).toNat),
               BitVec.eq_of_toNat_eq (by simpa using hy1 : (y &&& 1#32).toNat = (1#32).toNat),
               BitVec.xor_self, beq_self_eq_true, ↓reduceIte, show (0#32 == 1#32) = false by decide, Bool.false_eq_true]
    rw [BitVec.xor_assoc, BitVec.xor_comm (0xedb88320#32), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem crc32StepBit_repeat_xor (n : Nat) (x y : BitVec 32) :
    Nat.repeat crc32StepBit n (x ^^^ y) = Nat.repeat crc32StepBit n x ^^^ Nat.repeat crc32StepBit n y := by
  induction n generalizing x y with | zero => rfl | succ _ ih => simp only [Nat.repeat, crc32StepBit_xor, ih]

private theorem crc32StepBit_shiftLeft (k : Nat) (v : BitVec 32) :
    crc32StepBit (v <<< (k + 1)) = (v <<< (k + 1)) >>> 1 := by
  rw [crc32StepBit_eq_if]
  have hlsb : (v <<< (k + 1)) &&& 1#32 = 0#32 := BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    cases i with | zero => simp | succ m => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
  simp [hlsb]

private theorem crc32StepBit_repeat8_hi (c : BitVec 32) :
    Nat.repeat crc32StepBit 8 ((c >>> 8) <<< 8) = c >>> 8 := by
  have step : ∀ k < 8, crc32StepBit ((c >>> 8) <<< (8 - k)) = (c >>> 8) <<< (7 - k) := by
    intro k hk; rw [show 8 - k = (7 - k) + 1 by omega, crc32StepBit_shiftLeft]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h1 : 1 + i < 32
    · by_cases h2 : 1 + i < 7 - k + 1
      · have h3 : i < 7 - k := by omega
        simp [hi, h1, h2, h3]
      · have h3 : ¬ (i < 7 - k) := by omega
        have h4 : 1 + i - (7 - k + 1) = i - (7 - k) := by omega
        simp [hi, h1, h2, h3, h4]
    · have h3 : ¬ (i < 7 - k) := by omega
      have h4 : c.getLsbD (8 + (i - (7 - k))) = false := BitVec.getLsbD_of_ge c _ (by omega)
      simp [hi, h1, h3, h4]
  simp only [Nat.repeat]
  rw [step 0 (by omega), step 1 (by omega), step 2 (by omega), step 3 (by omega),
      step 4 (by omega), step 5 (by omega), step 6 (by omega), step 7 (by omega)]; simp

public theorem crc32TableStep_eq (c : BitVec 32) (b : BitVec 8) : crc32TableStep c b = crc32StepByte c b := by
  have hsplit : c ^^^ b.zeroExtend 32 =
      ((c >>> 8) <<< 8) ^^^ ((c ^^^ b.zeroExtend 32).truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi32, hi]
    · have hadd : 8 + (i - 8) = i := by omega
      have hb : b.getLsbD i = false := BitVec.getLsbD_of_ge b i (by omega)
      simp [hi32, hi, hadd, hb]
  unfold crc32TableStep crc32TableEntry crc32StepByte
  rw [BitVec.zero_xor, ← crc32StepBit_repeat8_hi c, ← crc32StepBit_repeat_xor, ← hsplit]

public theorem crc32TableUpdate_eq (crc : BitVec 32) (bs : List (BitVec 8)) :
    crc32TableUpdate crc bs = crc32Update crc bs := by
  unfold crc32TableUpdate crc32Update; congr 1
  rw [show crc32TableStep = crc32StepByte from funext fun c => funext fun b => crc32TableStep_eq c b]

/-! ## 3. U64 Merge Sort (`par_mergesort`) -/

@[expose] public def mergeU64 : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)
  | [], r => r | l, [] => l
  | x :: xs, y :: ys => if x.ule y then x :: mergeU64 xs (y :: ys) else y :: mergeU64 (x :: xs) ys
@[expose] public def sortU64 (xs : List (BitVec 64)) : List (BitVec 64) :=
  if _ : xs.length ≤ 1 then xs
  else let mid := xs.length / 2; mergeU64 (sortU64 (xs.take mid)) (sortU64 (xs.drop mid))
termination_by xs.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega
@[expose] public def isSortedU64 : List (BitVec 64) → Bool
  | [] => true | [_] => true | x :: y :: rest => x.ule y && isSortedU64 (y :: rest)
@[expose] public def sumU64 (xs : List (BitVec 64)) : BitVec 64 := xs.foldl (· + ·) 0#64
@[expose] public def xorU64 (xs : List (BitVec 64)) : BitVec 64 := xs.foldl (· ^^^ ·) 0#64

private theorem ule_trans {a b c : BitVec 64} (h1 : a.ule b = true) (h2 : b.ule c = true) :
    a.ule c = true := by simp only [BitVec.ule, decide_eq_true_eq] at h1 h2 ⊢; omega
private theorem mem_mergeU64 {z : BitVec 64} {l r : List (BitVec 64)} : z ∈ mergeU64 l r → z ∈ l ∨ z ∈ r := by
  fun_induction mergeU64 l r with
  | case1 _ => exact Or.inr | case2 _ => exact Or.inl
  | case3 x _ _ _ _ ih => intro hz; exact (List.mem_cons.mp hz).elim (fun h => Or.inl (h ▸ List.mem_cons_self)) (fun h => (ih h).imp (List.mem_cons_of_mem x) id)
  | case4 _ _ y _ _ ih => intro hz; exact (List.mem_cons.mp hz).elim (fun h => Or.inr (h ▸ List.mem_cons_self)) (fun h => (ih h).imp id (List.mem_cons_of_mem y))
private theorem forall_ule_of_isSortedU64 {x : BitVec 64} {xs : List (BitVec 64)}
    (hs : isSortedU64 (x :: xs) = true) : ∀ z ∈ xs, x.ule z = true := by
  induction xs generalizing x with
  | nil => intro _ hz; cases hz
  | cons _ _ ih =>
    simp only [isSortedU64, Bool.and_eq_true] at hs; intro z hz
    exact (List.mem_cons.mp hz).elim (fun h => h ▸ hs.1) (fun h => ule_trans hs.1 (ih hs.2 z h))
private theorem isSortedU64_cons_of_forall {x : BitVec 64} {xs : List (BitVec 64)}
    (hall : ∀ z ∈ xs, x.ule z = true) (hs : isSortedU64 xs = true) : isSortedU64 (x :: xs) = true := by
  cases xs with | nil => rfl | cons y _ => simp only [isSortedU64, Bool.and_eq_true]; exact ⟨hall y List.mem_cons_self, hs⟩
private theorem isSortedU64_tail {x : BitVec 64} {xs : List (BitVec 64)} (h : isSortedU64 (x :: xs) = true) :
    isSortedU64 xs = true := by cases xs with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp h).2

public theorem mergeU64_length (l r : List (BitVec 64)) : (mergeU64 l r).length = l.length + r.length := by
  fun_induction mergeU64 l r with | case1 _ | case2 _ => simp | case3 _ _ _ _ _ ih | case4 _ _ _ _ _ ih => simp [ih]; omega
public theorem isSortedU64_mergeU64 (l r : List (BitVec 64))
    (hl : isSortedU64 l = true) (hr : isSortedU64 r = true) : isSortedU64 (mergeU64 l r) = true := by
  fun_induction mergeU64 l r with
  | case1 _ => exact hr | case2 _ => exact hl
  | case3 x _ y _ hxy ih =>
    refine isSortedU64_cons_of_forall (fun z hz => ?_) (ih (isSortedU64_tail hl) hr)
    rcases mem_mergeU64 hz with hzl | hzr
    · exact forall_ule_of_isSortedU64 hl z hzl
    · exact (List.mem_cons.mp hzr).elim (fun h => h ▸ hxy) (fun h => ule_trans hxy (forall_ule_of_isSortedU64 hr z h))
  | case4 x _ y _ hxy ih =>
    have hyx : y.ule x = true := by simp only [BitVec.ule, decide_eq_true_eq] at hxy ⊢; omega
    refine isSortedU64_cons_of_forall (fun z hz => ?_) (ih hl (isSortedU64_tail hr))
    rcases mem_mergeU64 hz with hzl | hzr
    · exact (List.mem_cons.mp hzl).elim (fun h => h ▸ hyx) (fun h => ule_trans hyx (forall_ule_of_isSortedU64 hl z h))
    · exact forall_ule_of_isSortedU64 hr z hzr

public theorem sumU64_cons (x : BitVec 64) (xs : List (BitVec 64)) : sumU64 (x :: xs) = x + sumU64 xs := by
  simpa [sumU64] using foldl_shift (· + ·) id 0#64 BitVec.zero_add BitVec.add_zero BitVec.add_assoc x xs
public theorem sumU64_append (l r : List (BitVec 64)) : sumU64 (l ++ r) = sumU64 l + sumU64 r := by
  simpa [sumU64, List.foldl_append] using foldl_shift (· + ·) id 0#64 BitVec.zero_add BitVec.add_zero BitVec.add_assoc (sumU64 l) r
public theorem sumU64_mergeU64 (l r : List (BitVec 64)) : sumU64 (mergeU64 l r) = sumU64 l + sumU64 r := by
  fun_induction mergeU64 l r with
  | case1 _ | case2 _ => simp [sumU64]
  | case3 _ _ _ _ _ ih => simp only [sumU64_cons, ih, BitVec.add_assoc]
  | case4 x xs y _ _ ih => simp only [sumU64_cons, ih]; rw [← BitVec.add_assoc, BitVec.add_comm y (x + sumU64 xs), BitVec.add_assoc]

public theorem xorU64_cons (x : BitVec 64) (xs : List (BitVec 64)) : xorU64 (x :: xs) = x ^^^ xorU64 xs := by
  simpa [xorU64] using foldl_shift (· ^^^ ·) id 0#64 (fun _ => BitVec.zero_xor) (fun _ => BitVec.xor_zero) BitVec.xor_assoc x xs
public theorem xorU64_append (l r : List (BitVec 64)) : xorU64 (l ++ r) = xorU64 l ^^^ xorU64 r := by
  simpa [xorU64, List.foldl_append] using foldl_shift (· ^^^ ·) id 0#64 (fun _ => BitVec.zero_xor) (fun _ => BitVec.xor_zero) BitVec.xor_assoc (xorU64 l) r
public theorem xorU64_mergeU64 (l r : List (BitVec 64)) : xorU64 (mergeU64 l r) = xorU64 l ^^^ xorU64 r := by
  fun_induction mergeU64 l r with
  | case1 _ | case2 _ => simp [xorU64]
  | case3 _ _ _ _ _ ih => simp only [xorU64_cons, ih, BitVec.xor_assoc]
  | case4 x xs y _ _ ih => simp only [xorU64_cons, ih]; rw [← BitVec.xor_assoc, BitVec.xor_comm y (x ^^^ xorU64 xs), BitVec.xor_assoc]

public theorem sortU64_length (xs : List (BitVec 64)) : (sortU64 xs).length = xs.length := by
  fun_induction sortU64 xs with | case1 _ _ => rfl | case2 _ _ _ ihL ihR => rw [mergeU64_length, ihL, ihR, List.length_take, List.length_drop]; omega
public theorem isSortedU64_sortU64 (xs : List (BitVec 64)) : isSortedU64 (sortU64 xs) = true := by
  fun_induction sortU64 xs with | case1 xs _ => rcases xs with _ | ⟨_, _ | _⟩ <;> simp_all [isSortedU64] | case2 _ _ _ ihL ihR => exact isSortedU64_mergeU64 _ _ ihL ihR
public theorem sumU64_sortU64 (xs : List (BitVec 64)) : sumU64 (sortU64 xs) = sumU64 xs := by
  fun_induction sortU64 xs with | case1 _ _ => rfl | case2 _ _ _ ihL ihR => rw [sumU64_mergeU64, ihL, ihR, ← sumU64_append, List.take_append_drop]
public theorem xorU64_sortU64 (xs : List (BitVec 64)) : xorU64 (sortU64 xs) = xorU64 xs := by
  fun_induction sortU64 xs with | case1 _ _ => rfl | case2 _ _ _ ihL ihR => rw [xorU64_mergeU64, ihL, ihR, ← xorU64_append, List.take_append_drop]

/-! ## 4. Open-Addressing U64 Key-Value Table (`mutex_kv`) -/

@[expose] public def kvCap : Nat := 32768
@[expose] public def kvHash (k : BitVec 64) : Nat := ((k * 2654435761#64) &&& 32767#64).toNat
public abbrev KvTableN (cap : Nat) := Fin cap → Option (BitVec 64 × Nat)
public abbrev KvTable := KvTableN kvCap
@[expose] public def kvEmptyN (cap : Nat) : KvTableN cap := fun _ => none
@[expose] public def kvEmpty : KvTable := kvEmptyN kvCap
@[expose] public def kvSet {cap : Nat} (t : KvTableN cap) (idx : Fin cap) (v : Option (BitVec 64 × Nat)) : KvTableN cap :=
  fun i => if i = idx then v else t i
@[expose] public def kvProbeIdx {cap : Nat} (hc : 0 < cap) (base probe : Nat) : Fin cap := ⟨(base + probe) % cap, Nat.mod_lt _ hc⟩
@[expose] public def listSum {α β : Type} (zero : β) (add : β → β → β) (f : α → β) : List α → β
  | [] => zero | x :: xs => add (f x) (listSum zero add f xs)
@[expose] public def kvTotal {cap : Nat} (t : KvTableN cap) : Nat := listSum 0 (· + ·) (fun i => (t i).elim 0 Prod.snd) (List.finRange cap)
@[expose] public def kvDistinct {cap : Nat} (t : KvTableN cap) : Nat := listSum 0 (· + ·) (fun i => (t i).elim 0 (fun _ => 1)) (List.finRange cap)
@[expose] public def kvWeightedSum {cap : Nat} (t : KvTableN cap) : BitVec 64 :=
  listSum 0#64 (· + ·) (fun i => (t i).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2)) (List.finRange cap)
@[expose] public def KvPosCounts {cap : Nat} (t : KvTableN cap) : Prop := ∀ i k c, t i = some (k, c) → 0 < c
@[expose] public def KvExtends {cap : Nat} (t t' : KvTableN cap) : Prop := ∀ i k c, t i = some (k, c) → ∃ c', c ≤ c' ∧ t' i = some (k, c')

section KvTableProofs
variable {cap : Nat} (hc : 0 < cap)

@[expose] public def kvIncAux (t : KvTableN cap) (k : BitVec 64) (base : Nat) : Nat → Nat → Option (KvTableN cap)
  | _, 0 => none
  | probe, fuel + 1 =>
    let idx := kvProbeIdx hc base probe
    (t idx).elim (some (kvSet t idx (some (k, 1))))
      (fun p => if p.1 == k then some (kvSet t idx (some (p.1, p.2 + 1))) else kvIncAux t k base (probe + 1) fuel)
@[expose] public def kvIncN (t : KvTableN cap) (k : BitVec 64) : Option (KvTableN cap) := kvIncAux hc t k (kvHash k % cap) 0 cap
@[expose] public def kvGetAux (t : KvTableN cap) (k : BitVec 64) (base : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | probe, fuel + 1 =>
    let idx := kvProbeIdx hc base probe
    (t idx).elim 0 (fun p => if p.1 == k then p.2 else kvGetAux t k base (probe + 1) fuel)
@[expose] public def kvGetN (t : KvTableN cap) (k : BitVec 64) : Nat := kvGetAux hc t k (kvHash k % cap) 0 cap
@[expose] public def kvInsertAllN (t : KvTableN cap) : List (BitVec 64) → Option (KvTableN cap)
  | [] => some t | k :: ks => (kvIncN hc t k).bind (fun t' => kvInsertAllN t' ks)

private theorem listSum_zero {α β : Type} (zero : β) (add : β → β → β) (hzl : ∀ x, add zero x = x) (l : List α) :
    listSum zero add (fun _ => zero) l = zero := by
  induction l with | nil => rfl | cons _ _ ih => simp [listSum, ih, hzl]
private theorem listSum_update_notin {α β : Type} [DecidableEq α] (zero : β) (add : β → β → β) (f : α → β)
    (a : α) (v : β) (l : List α) (hnotin : a ∉ l) :
    listSum zero add (fun x => if x = a then v else f x) l = listSum zero add f l := by
  induction l with
  | nil => rfl
  | cons y _ ih =>
    have hne : y ≠ a := fun h => hnotin (h ▸ List.mem_cons_self)
    simp only [listSum, hne, ↓reduceIte, ih (fun hm => hnotin (List.mem_cons_of_mem y hm))]
private theorem listSum_update {α β : Type} [DecidableEq α] (zero : β) (add : β → β → β)
    (hcomm : ∀ x y, add x y = add y x) (hassoc : ∀ x y z, add (add x y) z = add x (add y z))
    (f : α → β) (a : α) (v : β) (l : List α) (hnd : l.Nodup) (hmem : a ∈ l) :
    add (listSum zero add (fun x => if x = a then v else f x) l) (f a) = add (listSum zero add f l) v := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [listSum, ↓reduceIte, listSum_update_notin zero add f a v xs hnd.1]
      rw [hassoc, hcomm (listSum zero add f xs) (f a), ← hassoc, hcomm v (f a), hassoc, hcomm v (listSum zero add f xs), ← hassoc]
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem')
      simp only [listSum, hne, ↓reduceIte]; rw [hassoc, ih hnd.2 hmem', ← hassoc]
private theorem listSum_nat_ge_len {α : Type} (f : α → Nat) (l : List α) (hge : ∀ x ∈ l, 1 ≤ f x) :
    l.length ≤ listSum 0 (· + ·) f l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.length_cons, listSum]
    have h1 := hge x List.mem_cons_self; have h2 := ih (fun y hy => hge y (List.mem_cons_of_mem x hy)); omega

private theorem kvProbeIdx_surj (base : Nat) (idx : Fin cap) : ∃ p < cap, kvProbeIdx hc base p = idx := by
  refine ⟨(idx.val + cap - base % cap) % cap, Nat.mod_lt _ hc, Fin.ext ?_⟩
  dsimp only [kvProbeIdx]; have h1 : base % cap < cap := Nat.mod_lt _ hc
  have h2 : (base + (idx.val + cap - base % cap) % cap) % cap = (base % cap + (idx.val + cap - base % cap)) % cap := by
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [h2, show base % cap + (idx.val + cap - base % cap) = idx.val + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]

private theorem kvIncAux_some_of_none (t : KvTableN cap) (k : BitVec 64) (base : Nat) :
    ∀ (fuel probe : Nat), (∃ p < fuel, t (kvProbeIdx hc base (probe + p)) = none) → (kvIncAux hc t k base probe fuel).isSome = true
  | 0, _, ⟨_, hp, _⟩ => absurd hp (Nat.not_lt_zero _)
  | fuel + 1, probe, ⟨p, hp, hnone⟩ => by
    simp only [kvIncAux]
    cases hslot : t (kvProbeIdx hc base probe) with
    | none => simp
    | some _ =>
      simp only [Option.elim_some]; split
      · simp
      · cases p with
        | zero => simp only [Nat.add_zero] at hnone; rw [hnone] at hslot; cases hslot
        | succ p' => exact kvIncAux_some_of_none t k base fuel (probe + 1) ⟨p', by omega, by simpa [show probe + 1 + p' = probe + (p' + 1) by omega] using hnone⟩

private theorem kvIncN_some_of_distinct_lt (t : KvTableN cap) (k : BitVec 64) (hlt : kvDistinct t < cap) :
    ∃ t', kvIncN hc t k = some t' := by
  have hex : ∃ idx : Fin cap, t idx = none := Classical.byContradiction fun hall => by
    have hall' : ∀ idx ∈ List.finRange cap, 1 ≤ (t idx).elim 0 (fun _ => 1) := fun idx _ => by
      cases h : t idx with | none => exact absurd ⟨idx, h⟩ hall | some _ => simp
    have hge := listSum_nat_ge_len (fun i => (t i).elim 0 (fun _ => 1)) (List.finRange cap) hall'
    rw [List.length_finRange] at hge; exact absurd hge (by unfold kvDistinct at hlt; omega)
  obtain ⟨idx, hnone⟩ := hex; obtain ⟨p, hp, hpEq⟩ := kvProbeIdx_surj hc (kvHash k % cap) idx
  exact Option.isSome_iff_exists.mp (kvIncAux_some_of_none hc t k (kvHash k % cap) cap 0 ⟨p, hp, by simpa [hpEq] using hnone⟩)

private theorem kvSet_stats (t : KvTableN cap) (idx : Fin cap) (k : BitVec 64) (c : Nat) :
    kvTotal (kvSet t idx (some (k, c))) + (t idx).elim 0 Prod.snd = kvTotal t + c ∧
    kvDistinct (kvSet t idx (some (k, c))) + (t idx).elim 0 (fun _ => 1) = kvDistinct t + 1 ∧
    kvWeightedSum (kvSet t idx (some (k, c))) + (t idx).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2) =
      kvWeightedSum t + k * BitVec.ofNat 64 c := by
  have h1 := listSum_update 0 (· + ·) Nat.add_comm Nat.add_assoc (fun i => (t i).elim 0 Prod.snd) idx c (List.finRange cap) (List.nodup_finRange _) (List.mem_finRange _)
  have h2 := listSum_update 0 (· + ·) Nat.add_comm Nat.add_assoc (fun i => (t i).elim 0 (fun _ => 1)) idx 1 (List.finRange cap) (List.nodup_finRange _) (List.mem_finRange _)
  have h3 := listSum_update 0#64 (· + ·) BitVec.add_comm BitVec.add_assoc (fun i => (t i).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2)) idx
    (k * BitVec.ofNat 64 c) (List.finRange cap) (List.nodup_finRange _) (List.mem_finRange _)
  have f1 : (fun i => (kvSet t idx (some (k, c)) i).elim 0 Prod.snd) = (fun i => if i = idx then c else (t i).elim 0 Prod.snd) :=
    funext fun i => by by_cases hi : i = idx <;> simp [kvSet, hi]
  have f2 : (fun i => (kvSet t idx (some (k, c)) i).elim 0 (fun _ => 1)) = (fun i => if i = idx then 1 else (t i).elim 0 (fun _ => 1)) :=
    funext fun i => by by_cases hi : i = idx <;> simp [kvSet, hi]
  have f3 : (fun i => (kvSet t idx (some (k, c)) i).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2)) =
      (fun i => if i = idx then k * BitVec.ofNat 64 c else (t i).elim 0#64 (fun p => p.1 * BitVec.ofNat 64 p.2)) :=
    funext fun i => by by_cases hi : i = idx <;> simp [kvSet, hi]
  exact ⟨by unfold kvTotal; rw [f1, h1], by unfold kvDistinct; rw [f2, h2], by unfold kvWeightedSum; rw [f3, h3]⟩

private theorem kvIncAux_props (t t' : KvTableN cap) (k : BitVec 64) (base : Nat) :
    ∀ (probe fuel : Nat), KvPosCounts t → kvIncAux hc t k base probe fuel = some t' →
      kvTotal t' = kvTotal t + 1 ∧ kvDistinct t' ≤ kvDistinct t + 1 ∧
      kvWeightedSum t' = kvWeightedSum t + k ∧ KvPosCounts t' ∧ KvExtends t t' ∧ 0 < kvGetAux hc t' k base probe fuel
  | _, 0, _, h => by simp [kvIncAux] at h
  | probe, fuel + 1, hpos, h => by
    simp only [kvIncAux] at h
    cases hslot : t (kvProbeIdx hc base probe) with
    | none =>
      simp only [hslot, Option.elim_none, Option.some.injEq] at h; subst h
      obtain ⟨htot, hdis, hwsum⟩ := kvSet_stats t (kvProbeIdx hc base probe) k 1
      simp only [hslot, Option.elim_none, Nat.add_zero, BitVec.add_zero, BitVec.mul_one] at htot hdis hwsum
      refine ⟨htot, by omega, hwsum, ?_, ?_, by simp [kvGetAux, kvSet]⟩
      · intro i k' c hi; by_cases hEq : i = kvProbeIdx hc base probe
        · subst hEq; simp only [kvSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi; omega
        · simp only [kvSet, hEq, ↓reduceIte] at hi; exact hpos i k' c hi
      · intro i k' c hi; by_cases hEq : i = kvProbeIdx hc base probe
        · subst hEq; rw [hslot] at hi; cases hi
        · exact ⟨c, Nat.le_refl _, by simp [kvSet, hEq, hi]⟩
    | some p =>
      simp only [hslot, Option.elim_some] at h
      split at h
      · next heq =>
        simp only [Option.some.injEq] at h; subst h; have hpk : p.1 = k := beq_iff_eq.mp heq
        obtain ⟨htot, hdis, hwsum⟩ := kvSet_stats t (kvProbeIdx hc base probe) p.1 (p.2 + 1)
        simp only [hslot, Option.elim_some] at htot hdis hwsum
        have hws_eq : kvWeightedSum (kvSet t (kvProbeIdx hc base probe) (some (p.1, p.2 + 1))) = kvWeightedSum t + k := by
          have h1 : kvWeightedSum (kvSet t (kvProbeIdx hc base probe) (some (p.1, p.2 + 1))) + p.1 * BitVec.ofNat 64 p.2 =
              (kvWeightedSum t + k) + p.1 * BitVec.ofNat 64 p.2 := by
            rw [hwsum, show p.1 * BitVec.ofNat 64 (p.2 + 1) = p.1 * BitVec.ofNat 64 p.2 + k by rw [hpk, BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one],
                BitVec.add_assoc, BitVec.add_comm (p.1 * BitVec.ofNat 64 p.2) k, ← BitVec.add_assoc]
          simpa [BitVec.add_sub_cancel] using congrArg (· - p.1 * BitVec.ofNat 64 p.2) h1
        refine ⟨by omega, by omega, hws_eq, ?_, ?_, by simp [kvGetAux, kvSet, hpk]⟩
        · intro i k' c hi; by_cases hEq : i = kvProbeIdx hc base probe
          · subst hEq; simp only [kvSet, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi; omega
          · simp only [kvSet, hEq, ↓reduceIte] at hi; exact hpos i k' c hi
        · intro i k' c hi; by_cases hEq : i = kvProbeIdx hc base probe
          · subst hEq; rw [hslot] at hi; injection hi with hp'; cases hp'; exact ⟨c + 1, Nat.le_succ _, by simp [kvSet]⟩
          · exact ⟨c, Nat.le_refl _, by simp [kvSet, hEq, hi]⟩
      · next hne =>
        obtain ⟨htot, hdis, hws, hpos', hext, hget⟩ := kvIncAux_props t t' k base (probe + 1) fuel hpos h
        obtain ⟨_, _, hslot'⟩ := hext (kvProbeIdx hc base probe) p.1 p.2 hslot
        refine ⟨htot, hdis, hws, hpos', hext, ?_⟩
        simp only [kvGetAux, hslot', Option.elim_some, hne, Bool.false_eq_true, ↓reduceIte]; exact hget

private theorem kvGetAux_mono (t t' : KvTableN cap) (k : BitVec 64) (base : Nat) :
    ∀ (probe fuel : Nat), KvExtends t t' → 0 < kvGetAux hc t k base probe fuel → 0 < kvGetAux hc t' k base probe fuel
  | _, 0, _, h => by simp [kvGetAux] at h
  | probe, fuel + 1, hext, h => by
    simp only [kvGetAux] at h ⊢
    cases hslot : t (kvProbeIdx hc base probe) with
    | none => simp [hslot] at h
    | some p =>
      obtain ⟨_, hle, hslot'⟩ := hext (kvProbeIdx hc base probe) p.1 p.2 hslot
      simp only [hslot, Option.elim_some] at h; simp only [hslot', Option.elim_some]
      split at h <;> rename_i heq
      · simp only [heq, ↓reduceIte]; omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]; exact kvGetAux_mono t t' k base (probe + 1) fuel hext h

private theorem kvInsertAllN_go (t0 : KvTableN cap) (n : Nat) (accSum : BitVec 64) (rem : List (BitVec 64))
    (htot : kvTotal t0 = n) (hdis : kvDistinct t0 ≤ n) (hws : kvWeightedSum t0 = accSum)
    (hpos : KvPosCounts t0) (hbound : kvDistinct t0 + rem.length ≤ cap) :
    ∃ t, kvInsertAllN hc t0 rem = some t ∧ kvTotal t = n + rem.length ∧
         kvDistinct t ≤ n + rem.length ∧ kvWeightedSum t = accSum + sumU64 rem ∧
         KvPosCounts t ∧ KvExtends t0 t ∧ (∀ k ∈ rem, 0 < kvGetN hc t k) := by
  induction rem generalizing t0 n accSum with
  | nil => exact ⟨t0, rfl, by simpa using htot, by simpa using hdis, by simpa [sumU64] using hws, hpos, fun _ _ c h => ⟨c, Nat.le_refl _, h⟩, fun _ h => by cases h⟩
  | cons k ks ih =>
    simp only [List.length_cons] at hbound
    obtain ⟨t1, hinc⟩ := kvIncN_some_of_distinct_lt hc t0 k (by omega)
    obtain ⟨htot1, hdis1, hws1, hpos1, hext1, hget1⟩ := kvIncAux_props hc t0 t1 k _ 0 cap hpos hinc
    obtain ⟨t2, hall2, htot2, hdis2, hws2, hpos2, hext2, hmem2⟩ :=
      ih t1 (n + 1) (accSum + k) (by omega) (by omega) (by rw [hws1, hws]) hpos1 (by omega)
    refine ⟨t2, by simp [kvInsertAllN, hinc, hall2], by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega, by rw [hws2, sumU64_cons, BitVec.add_assoc], hpos2, ?_, ?_⟩
    · intro i k' c hi; obtain ⟨c1, h1, hi1⟩ := hext1 i k' c hi; obtain ⟨c2, h2, hi2⟩ := hext2 i k' c1 hi1; exact ⟨c2, Nat.le_trans h1 h2, hi2⟩
    · intro u hu; exact (List.mem_cons.mp hu).elim (fun h => h ▸ kvGetAux_mono hc t1 t2 k _ 0 cap hext2 hget1) (hmem2 u)

public theorem kvInsertAllN_spec (keys : List (BitVec 64)) (hlen : keys.length ≤ cap) :
    ∃ t, kvInsertAllN hc (kvEmptyN cap) keys = some t ∧ kvTotal t = keys.length ∧
         kvDistinct t ≤ keys.length ∧ kvWeightedSum t = sumU64 keys ∧ (∀ k ∈ keys, 0 < kvGetN hc t k) := by
  have h0 : kvTotal (kvEmptyN cap) = 0 := listSum_zero 0 (· + ·) Nat.zero_add _
  have hd0 : kvDistinct (kvEmptyN cap) = 0 := listSum_zero 0 (· + ·) Nat.zero_add _
  have hw0 : kvWeightedSum (kvEmptyN cap) = 0#64 := listSum_zero 0#64 (· + ·) BitVec.zero_add _
  obtain ⟨t, hall, htot, hdis, hws, _, _, hmem⟩ :=
    kvInsertAllN_go hc (kvEmptyN cap) 0 0#64 keys h0 (by omega) hw0 (fun _ _ _ h => by cases h) (by omega)
  exact ⟨t, hall, by simpa using htot, by simpa using hdis, by simpa [BitVec.zero_add] using hws, hmem⟩
end KvTableProofs

@[expose] public def kvInc (t : KvTable) (k : BitVec 64) : Option KvTable := kvIncN (cap := kvCap) (by decide) t k
@[expose] public def kvGet (t : KvTable) (k : BitVec 64) : Nat := kvGetN (cap := kvCap) (by decide) t k
@[expose] public def kvInsertAll (t : KvTable) (ks : List (BitVec 64)) : Option KvTable := kvInsertAllN (cap := kvCap) (by decide) t ks
public theorem kvInsertAll_spec (keys : List (BitVec 64)) (hlen : keys.length ≤ 16384) :
    ∃ t, kvInsertAll kvEmpty keys = some t ∧ kvTotal t = keys.length ∧
         kvDistinct t ≤ keys.length ∧ kvWeightedSum t = sumU64 keys ∧ (∀ k ∈ keys, 0 < kvGet t k) :=
  kvInsertAllN_spec (cap := kvCap) (by decide) keys (by unfold kvCap; omega)

/-! ## 5. 1D Ping-Pong Stencil (`barrier_stencil`) -/

@[expose] public def stencilByte (src : List (BitVec 8)) (i : Nat) : BitVec 8 :=
  let l := if i == 0 then 0 else i - 1; let r := if i + 1 == src.length then src.length - 1 else i + 1
  src.getD l 0#8 ^^^ src.getD i 0#8 ^^^ src.getD r 0#8
@[expose] public def stencilRange (src : List (BitVec 8)) (start stop : Nat) : List (BitVec 8) :=
  (List.range (stop - start)).map (fun k => stencilByte src (start + k))
@[expose] public def stencilStep (src : List (BitVec 8)) : List (BitVec 8) := (List.range src.length).map (stencilByte src)
@[expose] public def stencilRounds : Nat → List (BitVec 8) → List (BitVec 8)
  | 0, src => src | k + 1, src => stencilRounds k (stencilStep src)
public theorem stencilStep_length (src : List (BitVec 8)) : (stencilStep src).length = src.length := by simp [stencilStep]
public theorem stencilRounds_length (k : Nat) (src : List (BitVec 8)) : (stencilRounds k src).length = src.length := by
  induction k generalizing src with | zero => rfl | succ _ ih => rw [stencilRounds, ih, stencilStep_length]
public theorem stencilRange_eq_slice (src : List (BitVec 8)) (start stop : Nat) (hle : start ≤ stop) (hstop : stop ≤ src.length) :
    stencilRange src start stop = ((stencilStep src).drop start).take (stop - start) := by
  apply List.ext_getElem
  · simp [stencilRange, stencilStep]; omega
  · intro i _ _; simp only [stencilRange, stencilStep, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
public theorem stencilStep_range_eq (src : List (BitVec 8)) (workers : Nat) (hw : 0 < workers) :
    ((List.range workers).map fun w => stencilRange src ((w * src.length) / workers) (((w + 1) * src.length) / workers)).flatten =
      stencilStep src := by
  have hmap : ((List.range workers).map fun w => stencilRange src ((w * src.length) / workers) (((w + 1) * src.length) / workers)) =
      partitionRange (stencilStep src) workers := by
    apply List.map_congr_left; intro w hwMem
    have hwLt : w < workers := List.mem_range.mp hwMem
    have hle : (w * src.length) / workers ≤ ((w + 1) * src.length) / workers := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ w))
    have hstop : ((w + 1) * src.length) / workers ≤ src.length := by
      calc ((w + 1) * src.length) / workers ≤ (workers * src.length) / workers := Nat.div_le_div_right (Nat.mul_le_mul_right _ hwLt)
        _ = src.length := Nat.mul_div_cancel_left _ hw
    simp only [stencilStep_length]; exact stencilRange_eq_slice src _ _ hle hstop
  rw [hmap, partitionRange_flatten (stencilStep src) workers hw]

/-! ## 6. Tagged 64-Bit CAS Treiber Stack (`cas_treiber_stack`) -/

@[expose] public def tsEmpty : BitVec 32 := 0xffffffff#32
@[expose] public def tsPack (tag idx : BitVec 32) : BitVec 64 := (tag.zeroExtend 64 <<< 32) ||| idx.zeroExtend 64
@[expose] public def tsIdx (v : BitVec 64) : BitVec 32 := v.truncate 32
@[expose] public def tsTag (v : BitVec 64) : BitVec 32 := (v >>> 32).truncate 32

public theorem tsIdx_tsPack (tag idx : BitVec 32) : tsIdx (tsPack tag idx) = idx := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [tsIdx, tsPack, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h64 : i < 64 := by omega
  simp [hi, h64]
public theorem tsTag_tsPack (tag idx : BitVec 32) : tsTag (tsPack tag idx) = tag := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [tsTag, tsPack, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  simp [hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, show 32 + i - 32 = i by omega, show i < 64 by omega]
public theorem tsPack_tsTag_tsIdx (v : BitVec 64) : tsPack (tsTag v) (tsIdx v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i h64
  simp only [tsPack, tsTag, tsIdx, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hi : i < 32
  · simp [h64, hi]
  · simp [h64, hi, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega, show i - 32 < 64 by omega]

end CaseStudies.MiniThreadRT.Proofs.Pure
