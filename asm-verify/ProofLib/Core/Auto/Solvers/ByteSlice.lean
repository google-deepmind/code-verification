/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.Core.Pure.Bytes
public import ProofLib.Core.Solvers.ListSlice
public import ProofLib.Core.BV.SliceSmt
public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.Auto.Solvers.PureCtx
public import ProofLib.Core.Auto.Solvers.BvNat
public meta import Lean
public meta import ProofLib.Core.Solvers.ListSlice
public meta import ProofLib.Core.BV.SliceSmt
public meta import ProofLib.Core.Auto.Solvers.PureCtx
public meta import ProofLib.Core.Auto.Solvers.BvNat

/-!
# Unified Byte-Slice, Word-Encoding, & `Val.encodeLE`/`decodeLE` Solver (`ByteSlice`)

- **Layer / Role**: Untrusted ISA-agnostic solver (`ProofLibCoreAuto`, zero extra axioms).
- **Purpose**:
  1. Bridges `Val.encodeLE` / `Val.decodeLE` ↔ `[b]` / `AsmCore.leBytes{16,32,64,128}` /
     `AsmCore.word{16,32,64,128}OfBytesLE`, with fast `MetaM` normalizers `normEncodeLE` and
     `normDecodeLE` used directly by the native IPM V5 load/store stepper and memory bi-abductor.
  2. Provides injectivity, `take`/`drop`/`readSlice`/`writeSlice` reassembly, and small-width
     (1/2/4/8-byte) expansion lemmas (e.g. `word32OfBytesLE [b0, b1, b2, b3] 0 = c`).
  3. Exports `byte_slice_norm`, `byte_slice_solve`, and `proveByteListEq?`, composing
     normalization + `bv_nat` + `list_solve` + small-width expansion + `slice_smt`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Auto.ByteSlice

open ProofLib.V4 AtomSep.Pure

/-! ## 1. `Val.encodeLE` / `Val.decodeLE` Normalization Lemmas -/

theorem encodeLE_w8_int (b : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

theorem encodeLE_w16_int (v : BitVec 16) :
    Val.encodeLE .w16 (.int .w16 v) = AsmCore.leBytes16 v := rfl

theorem encodeLE_w32_int (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) = AsmCore.leBytes32 v := rfl

theorem encodeLE_w64_int (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = AsmCore.leBytes64 v := rfl

theorem encodeLE_w128_v128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = AsmCore.leBytes128 v := rfl

theorem encodeLE_w8_int_eq {b b' : BitVec 8} (h : b = b') :
    Val.encodeLE .w8 (.int .w8 b) = [b'] := by subst h; rfl

theorem encodeLE_w16_int_eq {v v' : BitVec 16} (h : v = v') :
    Val.encodeLE .w16 (.int .w16 v) = AsmCore.leBytes16 v' := by subst h; rfl

theorem encodeLE_w32_int_eq {v v' : BitVec 32} (h : v = v') :
    Val.encodeLE .w32 (.int .w32 v) = AsmCore.leBytes32 v' := by subst h; rfl

theorem encodeLE_w64_int_eq {v v' : BitVec 64} (h : v = v') :
    Val.encodeLE .w64 (.int .w64 v) = AsmCore.leBytes64 v' := by subst h; rfl

theorem decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := rfl

theorem decodeLE_w16_leBytes16 (v : BitVec 16) :
    Val.decodeLE .w16 (AsmCore.leBytes16 v) = .int .w16 v := by
  simp [Val.decodeLE, AtomSep.Pure.word16OfBytesLE_leBytes16]

theorem decodeLE_w32_leBytes32 (v : BitVec 32) :
    Val.decodeLE .w32 (AsmCore.leBytes32 v) = .int .w32 v := by
  simp [Val.decodeLE, AtomSep.Pure.word32OfBytesLE_leBytes32]

theorem decodeLE_w64_leBytes64 (v : BitVec 64) :
    Val.decodeLE .w64 (AsmCore.leBytes64 v) = .int .w64 v := by
  simp [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem decodeLE_w128_leBytes128 (v : BitVec 128) :
    Val.decodeLE .w128 (AsmCore.leBytes128 v) = .v128 v := by
  simp [Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128]

theorem decodeLE_w8_getD (bs : List (BitVec 8)) :
    Val.decodeLE .w8 bs = .int .w8 (bs.getD 0 0#8) := rfl

theorem decodeLE_w16_word (bs : List (BitVec 8)) :
    Val.decodeLE .w16 bs = .int .w16 (AsmCore.word16OfBytesLE bs 0) := rfl

theorem decodeLE_w32_word (bs : List (BitVec 8)) :
    Val.decodeLE .w32 bs = .int .w32 (AsmCore.word32OfBytesLE bs 0) := rfl

theorem decodeLE_w64_word (bs : List (BitVec 8)) :
    Val.decodeLE .w64 bs = .int .w64 (AsmCore.word64OfBytesLE bs 0) := rfl

theorem decodeLE_w128_word (bs : List (BitVec 8)) :
    Val.decodeLE .w128 bs = .v128 (AsmCore.word128OfBytesLE bs 0) := rfl

/-! ## 2. `leBytes*` Injectivity & Small-Width Word/Byte Lemmas -/

theorem leBytes16_eq_iff (a b : BitVec 16) :
    AsmCore.leBytes16 a = AsmCore.leBytes16 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun xs => AsmCore.word16OfBytesLE xs 0) h
    simpa [AtomSep.Pure.word16OfBytesLE_leBytes16] using this
  · intro h; subst h; rfl

theorem leBytes32_eq_iff (a b : BitVec 32) :
    AsmCore.leBytes32 a = AsmCore.leBytes32 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun xs => AsmCore.word32OfBytesLE xs 0) h
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using this
  · intro h; subst h; rfl

theorem leBytes64_eq_iff (a b : BitVec 64) :
    AsmCore.leBytes64 a = AsmCore.leBytes64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun xs => AsmCore.word64OfBytesLE xs 0) h
    simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using this
  · intro h; subst h; rfl

theorem leBytes128_eq_iff (a b : BitVec 128) :
    AsmCore.leBytes128 a = AsmCore.leBytes128 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun xs => AsmCore.word128OfBytesLE xs 0) h
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using this
  · intro h; subst h; rfl

theorem word16OfBytesLE_eq_iff_leBytes {bs : List (BitVec 8)} {off : Nat} {w : BitVec 16}
    (h : off + 2 ≤ bs.length) :
    AsmCore.word16OfBytesLE bs off = w ↔ (bs.drop off).take 2 = AsmCore.leBytes16 w := by
  constructor
  · intro hw
    have h1 := AtomSep.Pure.leBytes16_word16OfBytesLE_eq_readSlice h
    rw [hw, AtomSep.Pure.readSlice_eq_drop_take] at h1
    exact h1.symm
  · intro hs
    have h1 := AtomSep.Pure.leBytes16_word16OfBytesLE_eq_readSlice h
    rw [AtomSep.Pure.readSlice_eq_drop_take, hs] at h1
    exact (leBytes16_eq_iff _ _).mp h1

theorem word32OfBytesLE_eq_iff_leBytes {bs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (h : off + 4 ≤ bs.length) :
    AsmCore.word32OfBytesLE bs off = w ↔ (bs.drop off).take 4 = AsmCore.leBytes32 w := by
  constructor
  · intro hw
    have h1 := AtomSep.Pure.leBytes32_word32OfBytesLE_eq_readSlice h
    rw [hw, AtomSep.Pure.readSlice_eq_drop_take] at h1
    exact h1.symm
  · intro hs
    have h1 := AtomSep.Pure.leBytes32_word32OfBytesLE_eq_readSlice h
    rw [AtomSep.Pure.readSlice_eq_drop_take, hs] at h1
    exact (leBytes32_eq_iff _ _).mp h1

theorem word64OfBytesLE_eq_iff_leBytes {bs : List (BitVec 8)} {off : Nat} {w : BitVec 64}
    (h : off + 8 ≤ bs.length) :
    AsmCore.word64OfBytesLE bs off = w ↔ (bs.drop off).take 8 = AsmCore.leBytes64 w := by
  constructor
  · intro hw
    have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h
    rw [hw, AtomSep.Pure.readSlice_eq_drop_take] at h1
    exact h1.symm
  · intro hs
    have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h
    rw [AtomSep.Pure.readSlice_eq_drop_take, hs] at h1
    exact (leBytes64_eq_iff _ _).mp h1

theorem word128OfBytesLE_eq_iff_leBytes {bs : List (BitVec 8)} {off : Nat} {w : BitVec 128}
    (h : off + 16 ≤ bs.length) :
    AsmCore.word128OfBytesLE bs off = w ↔ (bs.drop off).take 16 = AsmCore.leBytes128 w := by
  constructor
  · intro hw
    have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice h
    rw [hw, AtomSep.Pure.readSlice_eq_drop_take] at h1
    exact h1.symm
  · intro hs
    have h1 := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice h
    rw [AtomSep.Pure.readSlice_eq_drop_take, hs] at h1
    exact (leBytes128_eq_iff _ _).mp h1

theorem word16OfBytesLE_writeSlice_same {bs : List (BitVec 8)} {off : Nat} {v : BitVec 16}
    (h : off + 2 ≤ bs.length) :
    AsmCore.word16OfBytesLE (AtomSep.Pure.writeSlice bs off (AsmCore.leBytes16 v)) off = v := by
  have hFit : off + (AsmCore.leBytes16 v).length ≤ bs.length := by
    simpa [AtomSep.Pure.leBytes16_length] using h
  have h1 := AtomSep.Pure.readSlice_writeSlice_same (bs := bs) (off := off)
    (patch := AsmCore.leBytes16 v) hFit
  rw [AtomSep.Pure.readSlice_eq_drop_take, AtomSep.Pure.leBytes16_length] at h1
  exact (word16OfBytesLE_eq_iff_leBytes (by rw [AtomSep.Pure.writeSlice_length hFit]; exact h)).mpr h1

theorem word32OfBytesLE_writeSlice_same {bs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    (h : off + 4 ≤ bs.length) :
    AsmCore.word32OfBytesLE (AtomSep.Pure.writeSlice bs off (AsmCore.leBytes32 v)) off = v := by
  have hFit : off + (AsmCore.leBytes32 v).length ≤ bs.length := by
    simpa [AtomSep.Pure.leBytes32_length] using h
  have h1 := AtomSep.Pure.readSlice_writeSlice_same (bs := bs) (off := off)
    (patch := AsmCore.leBytes32 v) hFit
  rw [AtomSep.Pure.readSlice_eq_drop_take, AtomSep.Pure.leBytes32_length] at h1
  exact (word32OfBytesLE_eq_iff_leBytes (by rw [AtomSep.Pure.writeSlice_length hFit]; exact h)).mpr h1

theorem word64OfBytesLE_writeSlice_same {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (h : off + 8 ≤ bs.length) :
    AsmCore.word64OfBytesLE (AtomSep.Pure.writeSlice bs off (AsmCore.leBytes64 v)) off = v := by
  have hFit : off + (AsmCore.leBytes64 v).length ≤ bs.length := by
    simpa [AtomSep.Pure.leBytes64_length] using h
  have h1 := AtomSep.Pure.readSlice_writeSlice_same (bs := bs) (off := off)
    (patch := AsmCore.leBytes64 v) hFit
  rw [AtomSep.Pure.readSlice_eq_drop_take, AtomSep.Pure.leBytes64_length] at h1
  exact (word64OfBytesLE_eq_iff_leBytes (by rw [AtomSep.Pure.writeSlice_length hFit]; exact h)).mpr h1

theorem word128OfBytesLE_writeSlice_same {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (h : off + 16 ≤ bs.length) :
    AsmCore.word128OfBytesLE (AtomSep.Pure.writeSlice bs off (AsmCore.leBytes128 v)) off = v := by
  have hFit : off + (AsmCore.leBytes128 v).length ≤ bs.length := by
    simpa [AtomSep.Pure.leBytes128_length] using h
  have h1 := AtomSep.Pure.readSlice_writeSlice_same (bs := bs) (off := off)
    (patch := AsmCore.leBytes128 v) hFit
  rw [AtomSep.Pure.readSlice_eq_drop_take, AtomSep.Pure.leBytes128_length] at h1
  exact (word128OfBytesLE_eq_iff_leBytes (by rw [AtomSep.Pure.writeSlice_length hFit]; exact h)).mpr h1

/-! ## 3. Slice Reassembly & `List` / `ByteArray` Bridges -/

theorem take_append_drop_take {α : Type _} (bs : List α) (off len : Nat) :
    bs.take off ++ (bs.drop off).take len = bs.take (off + len) := by
  rw [List.take_add]

theorem take_append_drop_take_assoc {α : Type _} (bs : List α) (off len : Nat) (rest : List α) :
    bs.take off ++ ((bs.drop off).take len ++ rest) = bs.take (off + len) ++ rest := by
  rw [← List.append_assoc, List.take_add]

theorem drop_take_append_drop {α : Type _} (bs : List α) (off len : Nat) :
    (bs.drop off).take len ++ bs.drop (off + len) = bs.drop off := by
  rw [← List.drop_drop, List.take_append_drop]

theorem drop_take_append_drop_assoc {α : Type _} (bs : List α) (off len : Nat) (rest : List α) :
    (bs.drop off).take len ++ (bs.drop (off + len) ++ rest) = bs.drop off ++ rest := by
  rw [← List.append_assoc, drop_take_append_drop]

theorem take_append_drop_assoc {α : Type _} (bs : List α) (n : Nat) (rest : List α) :
    bs.take n ++ (bs.drop n ++ rest) = bs ++ rest := by
  rw [← List.append_assoc, List.take_append_drop]

theorem drop_take_one_eq_getElem {α : Type _} (bs : List α) (off : Nat) (h : off < bs.length) :
    (bs.drop off).take 1 = [bs[off]] := by
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem drop_take_zero {α : Type _} (bs : List α) (off : Nat) :
    (bs.drop off).take 0 = [] := List.take_zero

theorem take_drop_eq_self {α : Type _} (bs : List α) (off len : Nat)
    (h0 : off = 0) (hl : bs.length ≤ len) :
    (bs.drop off).take len = bs := by
  subst h0; simp [List.take_of_length_le hl]

theorem list_eq_nil_of_length_zero {α : Type _} {bs : List α} (h : bs.length = 0) :
    bs = [] := List.eq_nil_of_length_eq_zero h

theorem list_ext_getD_of_len {α : Type _} (d : α) {xs ys : List α}
    (hlen : xs.length = ys.length)
    (h : ∀ i, i < xs.length → xs.getD i d = ys.getD i d) : xs = ys := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hi := h i h1
  simpa [List.getD, h1, h2] using hi

theorem list_eq_len1 {α : Type _} {xs ys : List α} (d : α)
    (hx : xs.length = 1) (hy : ys.length = 1)
    (h0 : xs.getD 0 d = ys.getD 0 d) : xs = ys :=
  list_ext_getD_of_len d (hx.trans hy.symm) fun i hi => by
    have : i = 0 := by omega
    subst this; exact h0

theorem list_eq_len2 {α : Type _} {xs ys : List α} (d : α)
    (hx : xs.length = 2) (hy : ys.length = 2)
    (h0 : xs.getD 0 d = ys.getD 0 d) (h1 : xs.getD 1 d = ys.getD 1 d) : xs = ys :=
  list_ext_getD_of_len d (hx.trans hy.symm) fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption

theorem list_eq_len4 {α : Type _} {xs ys : List α} (d : α)
    (hx : xs.length = 4) (hy : ys.length = 4)
    (h0 : xs.getD 0 d = ys.getD 0 d) (h1 : xs.getD 1 d = ys.getD 1 d)
    (h2 : xs.getD 2 d = ys.getD 2 d) (h3 : xs.getD 3 d = ys.getD 3 d) : xs = ys :=
  list_ext_getD_of_len d (hx.trans hy.symm) fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption

theorem list_eq_len8 {α : Type _} {xs ys : List α} (d : α)
    (hx : xs.length = 8) (hy : ys.length = 8)
    (h0 : xs.getD 0 d = ys.getD 0 d) (h1 : xs.getD 1 d = ys.getD 1 d)
    (h2 : xs.getD 2 d = ys.getD 2 d) (h3 : xs.getD 3 d = ys.getD 3 d)
    (h4 : xs.getD 4 d = ys.getD 4 d) (h5 : xs.getD 5 d = ys.getD 5 d)
    (h6 : xs.getD 6 d = ys.getD 6 d) (h7 : xs.getD 7 d = ys.getD 7 d) : xs = ys :=
  list_ext_getD_of_len d (hx.trans hy.symm) fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem byteArray_eq_iff_toList (a b : ByteArray) : a = b ↔ a.data.toList = b.data.toList := by
  constructor
  · intro h; subst h; rfl
  · intro h
    cases a with | mk da =>
    cases b with | mk db =>
    exact congrArg ByteArray.mk (Array.toList_inj.mp h)

theorem byteArray_size_eq_length_toList (a : ByteArray) : a.size = a.data.toList.length := by
  rw [Array.length_toList]; rfl

theorem byteArray_empty_toList : ByteArray.empty.data.toList = [] := rfl

theorem byteArray_mk_toList (xs : List UInt8) : (ByteArray.mk xs.toArray).data.toList = xs := by
  simp

theorem byteArray_push_toList (a : ByteArray) (b : UInt8) :
    (a.push b).data.toList = a.data.toList ++ [b] := by
  simp [ByteArray.push]

theorem byteArray_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  have h : (a ++ b).data = a.data ++ b.data := ByteArray.data_append
  rw [h, Array.toList_append]

theorem getD_drop {α : Type _} (xs : List α) (off i : Nat) (d : α) :
    (xs.drop off).getD i d = xs.getD (off + i) d := by
  simp [List.getD, List.getElem?_drop]

theorem getD_take {α : Type _} (xs : List α) (n i : Nat) (d : α) :
    (xs.take n).getD i d = if i < n then xs.getD i d else d := by
  by_cases h : i < n
  · simp [List.getD, List.getElem?_take_of_lt h, h]
  · simp [List.getD, List.getElem?_take, h]

theorem getD_append {α : Type _} (xs ys : List α) (i : Nat) (d : α) :
    (xs ++ ys).getD i d = if i < xs.length then xs.getD i d else ys.getD (i - xs.length) d := by
  by_cases h : i < xs.length
  · simp [List.getD, List.getElem?_append_left h, h]
  · simp [List.getD, List.getElem?_append_right (Nat.le_of_not_lt h), h]

theorem getD_set {α : Type _} (xs : List α) (k i : Nat) (v d : α) :
    (xs.set k v).getD i d = if i = k ∧ k < xs.length then v else xs.getD i d := by
  by_cases hk : k < xs.length
  · by_cases hik : i = k
    · subst hik; simp [List.getD, hk]
    · simp [List.getD, List.getElem?_set_ne (Ne.symm hik), hik]
  · simp [List.set_eq_of_length_le (Nat.le_of_not_lt hk), hk]

theorem getD_of_getElem {α : Type _} (xs : List α) (i : Nat) (d : α) (h : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, h]

theorem cons_eq_singleton_append {α : Type _} (x : α) (xs : List α) :
    x :: xs = [x] ++ xs := rfl

theorem leBytes16_getD_0 (v : BitVec 16) : (AsmCore.leBytes16 v).getD 0 0#8 = v.extractLsb' 0 8 := rfl
theorem leBytes16_getD_1 (v : BitVec 16) : (AsmCore.leBytes16 v).getD 1 0#8 = v.extractLsb' 8 8 := rfl

end ProofLib.Core.Auto.ByteSlice

end

public meta section

namespace ProofLib.Core.Auto

open Lean Meta Elab Tactic

/-- Fold a trivial constant `BitVec.truncate w c` / `BitVec.zeroExtend w c` / `BitVec.setWidth w c`
    to `BitVec.ofNat w (c % 2^w)` when `c` is a literal. Returns `(e', h : e = e')`. -/
private def foldSimpleBvConst (w : Nat) (e : Expr) : MetaM (Expr × Expr) := do
  let eC := e.consumeMData
  if (eC.isAppOfArity ``BitVec.truncate 3 || eC.isAppOfArity ``BitVec.zeroExtend 3 ||
      eC.isAppOfArity ``BitVec.setWidth 3) then
    let srcW? := evalFastNat? (eC.getArg! 0)
    let src := (eC.getArg! 2).consumeMData
    let srcK? : Option Nat :=
      if src.isAppOfArity ``BitVec.ofNat 2 then evalFastNat? (src.getArg! 1)
      else if src.isAppOfArity ``OfNat.ofNat 3 then evalFastNat? (src.getArg! 1)
      else none
    if let (some sw, some k) := (srcW?, srcK?) then
      if sw ≤ 128 && w ≤ 128 then
        let k' := (k % (2 ^ sw)) % (2 ^ w)
        let out := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit k')
        let st ← saveState
        if ← (try withTransparency .default (isDefEq eC out) catch _ => pure false) then
          return (out, ← mkEqRefl out)
        restoreState st
  return (e, ← mkEqRefl e)

/-- Build `[b] : List (BitVec 8)`. -/
def mkByteSingleton (b : Expr) : Expr :=
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  mkApp3 (mkConst ``List.cons [Level.zero]) bv8 b
    (mkApp (mkConst ``List.nil [Level.zero]) bv8)

/-- Build `bs.length` for `bs : List (BitVec 8)`. -/
def mkByteListLen (bs : Expr) : Expr :=
  mkApp2 (mkConst ``List.length [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs

/-- Fast syntactic length of a `List (BitVec 8)` expression (returns a `Nat` literal for
    `[b]`, `leBytes{16,32,64,128}`, `Val.encodeLE`, `[]`, and concrete `cons` lists, or
    `some n` for `List.replicate n _`, or `none` to fall back to `bs.length`). -/
partial def fastByteListLen? (bs : Expr) (fuel : Nat := 16) : Option Expr :=
  if fuel == 0 then none
  else
    let bs := bs.consumeMData
    match bs.getAppFn.constName?, bs.getAppArgs with
    | some ``List.nil, #[_] => some (mkNatLit 0)
    | some ``List.cons, #[_, _, tl] =>
      match fastByteListLen? tl (fuel - 1) with
      | some n =>
        match evalFastNat? n with
        | some k => some (mkNatLit (k + 1))
        | none => none
      | none => none
    | some ``AsmCore.leBytes16, #[_] => some (mkNatLit 2)
    | some ``AsmCore.leBytes32, #[_] => some (mkNatLit 4)
    | some ``AsmCore.leBytes64, #[_] => some (mkNatLit 8)
    | some ``AsmCore.leBytes128, #[_] => some (mkNatLit 16)
    | some ``ProofLib.V4.Val.encodeLE, #[w, _] =>
      (evalFastNat? (mkApp (mkConst ``ProofLib.V4.MemW.bytes) w)).map mkNatLit
    | some ``List.replicate, #[_, n, _] => some n
    | some ``List.set, #[_, bs', _, _] => fastByteListLen? bs' (fuel - 1)
    | some ``AtomSep.Pure.writeSlice, #[bs', _, _] => fastByteListLen? bs' (fuel - 1)
    | some ``HAppend.hAppend, #[_, _, _, _, a, b] =>
      match fastByteListLen? a (fuel - 1), fastByteListLen? b (fuel - 1) with
      | some la, some lb =>
        match evalFastNat? la, evalFastNat? lb with
        | some ka, some kb => some (mkNatLit (ka + kb))
        | _, _ => none
      | _, _ => none
    | some ``List.append, #[_, a, b] =>
      match fastByteListLen? a (fuel - 1), fastByteListLen? b (fuel - 1) with
      | some la, some lb =>
        match evalFastNat? la, evalFastNat? lb with
        | some ka, some kb => some (mkNatLit (ka + kb))
        | _, _ => none
      | _, _ => none
    | some nm, #[_] =>
      let s := nm.toString
      if s.endsWith ".leBytes16" then some (mkNatLit 2)
      else if s.endsWith ".leBytes32" then some (mkNatLit 4)
      else if s.endsWith ".leBytes64" then some (mkNatLit 8)
      else if s.endsWith ".leBytes128" then some (mkNatLit 16)
      else none
    | _, _ => none

/-- Normalize `Val.encodeLE memW valExpr` into `(normBs, h : Val.encodeLE memW valExpr = normBs)`,
    turning `.w8/.w16/.w32/.w64/.w128` typed values into `[b]` / `AsmCore.leBytes* v` and folding
    trivial constant truncations like `BitVec.truncate 8 0#64 ↦ 0#8`. -/
def normEncodeLE (memW valExpr : Expr) : MetaM (Expr × Expr) := do
  let wC := (← whnfR memW).consumeMData
  let vC := (← whnfR valExpr).consumeMData
  match wC.constName?, vC.getAppFn.constName?, vC.getAppArgs with
  | some ``ProofLib.V4.MemW.w8, some ``ProofLib.V4.Val.int, #[vw, b] =>
    if (← whnfR vw).isConstOf ``ProofLib.V4.W.w8 then
      let (b', hb) ← foldSimpleBvConst 8 b
      return (mkByteSingleton b',
        mkApp3 (mkConst ``ByteSlice.encodeLE_w8_int_eq) b b' hb)
  | some ``ProofLib.V4.MemW.w16, some ``ProofLib.V4.Val.int, #[vw, v] =>
    if (← whnfR vw).isConstOf ``ProofLib.V4.W.w16 then
      let (v', hv) ← foldSimpleBvConst 16 v
      return (mkApp (mkConst ``AsmCore.leBytes16) v',
        mkApp3 (mkConst ``ByteSlice.encodeLE_w16_int_eq) v v' hv)
  | some ``ProofLib.V4.MemW.w32, some ``ProofLib.V4.Val.int, #[vw, v] =>
    if (← whnfR vw).isConstOf ``ProofLib.V4.W.w32 then
      let (v', hv) ← foldSimpleBvConst 32 v
      return (mkApp (mkConst ``AsmCore.leBytes32) v',
        mkApp3 (mkConst ``ByteSlice.encodeLE_w32_int_eq) v v' hv)
  | some ``ProofLib.V4.MemW.w64, some ``ProofLib.V4.Val.int, #[vw, v] =>
    if (← whnfR vw).isConstOf ``ProofLib.V4.W.w64 then
      let (v', hv) ← foldSimpleBvConst 64 v
      return (mkApp (mkConst ``AsmCore.leBytes64) v',
        mkApp3 (mkConst ``ByteSlice.encodeLE_w64_int_eq) v v' hv)
  | some ``ProofLib.V4.MemW.w128, some ``ProofLib.V4.Val.v128, #[v] =>
    return (mkApp (mkConst ``AsmCore.leBytes128) v,
      mkApp (mkConst ``ByteSlice.encodeLE_w128_v128) v)
  | _, _, _ => pure ()
  let raw := mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) memW valExpr
  return (raw, ← mkEqRefl raw)

/-- Recognize a scalar byte encoding (`[b]`, `leBytes{16,32,64,128} v`, or `Val.encodeLE .w* (.int _ v)`),
    returning `(widthBits, valExpr, canonBs, h : bs = canonBs)`. -/
partial def matchScalarBytes? (bs : Expr) : MetaM (Option (Nat × Expr × Expr × Expr)) := do
  let bsC := (← instantiateMVars bs).consumeMData
  if bsC.isAppOfArity ``ProofLib.V4.Val.encodeLE 2 then
    let (norm, hNorm) ← normEncodeLE (bsC.getArg! 0) (bsC.getArg! 1)
    if norm != bsC then
      if let some (w, v, canon, h2) ← matchScalarBytes? norm then
        return some (w, v, canon, ← mkEqTrans hNorm h2)
    return none
  match bsC.getAppFn.constName?, bsC.getAppArgs with
  | some ``List.cons, #[_, b, tl] =>
    if tl.consumeMData.isAppOfArity ``List.nil 1 then
      return some (8, b, bsC, ← mkEqRefl bsC)
    return none
  | some ``AsmCore.leBytes16, #[v] => return some (16, v, bsC, ← mkEqRefl bsC)
  | some ``AsmCore.leBytes32, #[v] => return some (32, v, bsC, ← mkEqRefl bsC)
  | some ``AsmCore.leBytes64, #[v] => return some (64, v, bsC, ← mkEqRefl bsC)
  | some ``AsmCore.leBytes128, #[v] => return some (128, v, bsC, ← mkEqRefl bsC)
  | some nm, #[v] =>
    let s := nm.toString
    let target? :=
      if s.endsWith ".leBytes16" then some (16, ``AsmCore.leBytes16)
      else if s.endsWith ".leBytes32" then some (32, ``AsmCore.leBytes32)
      else if s.endsWith ".leBytes64" then some (64, ``AsmCore.leBytes64)
      else if s.endsWith ".leBytes128" then some (128, ``AsmCore.leBytes128)
      else none
    if let some (w, cnm) := target? then
      let canon := mkApp (mkConst cnm) v
      let st ← saveState
      if ← (try withTransparency .default (isDefEq bsC canon) catch _ => pure false) then
        return some (w, v, canon, ← mkEqRefl canon)
      restoreState st
    return none
  | _, _ => return none

/-- Normalize `Val.decodeLE memW bs` into `(resVal, h : Val.decodeLE memW bs = resVal)`. -/
def normDecodeLE (memW bs : Expr) : MetaM (Expr × Expr) := do
  let wC := (← whnfR memW).consumeMData
  if let some (bits, v, canon, hBs) ← matchScalarBytes? bs then
    let mkWith (res : Expr) (hDec : Expr) : MetaM (Expr × Expr) := do
      if canon == bs then return (res, hDec)
      let hCongr ← mkCongrArg (mkApp (mkConst ``ProofLib.V4.Val.decodeLE) memW) hBs
      return (res, ← mkEqTrans hCongr hDec)
    match wC.constName?, bits with
    | some ``ProofLib.V4.MemW.w8, 8 =>
      return ← mkWith (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w8) v)
        (mkApp (mkConst ``ByteSlice.decodeLE_w8_singleton) v)
    | some ``ProofLib.V4.MemW.w16, 16 =>
      return ← mkWith (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w16) v)
        (mkApp (mkConst ``ByteSlice.decodeLE_w16_leBytes16) v)
    | some ``ProofLib.V4.MemW.w32, 32 =>
      return ← mkWith (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w32) v)
        (mkApp (mkConst ``ByteSlice.decodeLE_w32_leBytes32) v)
    | some ``ProofLib.V4.MemW.w64, 64 =>
      return ← mkWith (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) v)
        (mkApp (mkConst ``ByteSlice.decodeLE_w64_leBytes64) v)
    | some ``ProofLib.V4.MemW.w128, 128 =>
      return ← mkWith (mkApp (mkConst ``ProofLib.V4.Val.v128) v)
        (mkApp (mkConst ``ByteSlice.decodeLE_w128_leBytes128) v)
    | _, _ => pure ()
  match wC.constName? with
  | some ``ProofLib.V4.MemW.w8 =>
    let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
    let z8 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0)
    let g := mkApp4 (mkConst ``List.getD [Level.zero]) bv8 bs (mkNatLit 0) z8
    return (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w8) g,
      mkApp (mkConst ``ByteSlice.decodeLE_w8_getD) bs)
  | some ``ProofLib.V4.MemW.w16 =>
    let w := mkApp2 (mkConst ``AsmCore.word16OfBytesLE) bs (mkNatLit 0)
    return (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w16) w,
      mkApp (mkConst ``ByteSlice.decodeLE_w16_word) bs)
  | some ``ProofLib.V4.MemW.w32 =>
    let w := mkApp2 (mkConst ``AsmCore.word32OfBytesLE) bs (mkNatLit 0)
    return (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w32) w,
      mkApp (mkConst ``ByteSlice.decodeLE_w32_word) bs)
  | some ``ProofLib.V4.MemW.w64 =>
    let w := mkApp2 (mkConst ``AsmCore.word64OfBytesLE) bs (mkNatLit 0)
    return (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) w,
      mkApp (mkConst ``ByteSlice.decodeLE_w64_word) bs)
  | some ``ProofLib.V4.MemW.w128 =>
    let w := mkApp2 (mkConst ``AsmCore.word128OfBytesLE) bs (mkNatLit 0)
    return (mkApp (mkConst ``ProofLib.V4.Val.v128) w,
      mkApp (mkConst ``ByteSlice.decodeLE_w128_word) bs)
  | _ =>
    let raw := mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) memW bs
    return (raw, ← mkEqRefl raw)

/-- Normalize byte-slice and word-encoding expressions in the current goal. -/
def byteSliceNormCore (atAll : Bool := false) : TacticM Unit := do
  let tac ← if atAll then
    `(tactic|
      simp -failIfUnchanged only [
        auto_pure_simp,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w8_int,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w16_int,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w32_int,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w64_int,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w128_v128,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w8_singleton,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w16_leBytes16,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w32_leBytes32,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w64_leBytes64,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w128_leBytes128,
        ProofLib.Core.Auto.BvNat.envGet_cons_zero,
        ProofLib.Core.Auto.BvNat.envGet_cons_succ,
        ProofLib.Core.Auto.BvNat.val_asInt_int,
        ProofLib.Core.Auto.BvNat.val_as64_int64,
        ProofLib.Core.Auto.ByteSlice.leBytes16_eq_iff,
        ProofLib.Core.Auto.ByteSlice.leBytes32_eq_iff,
        ProofLib.Core.Auto.ByteSlice.leBytes64_eq_iff,
        ProofLib.Core.Auto.ByteSlice.leBytes128_eq_iff,
        ProofLib.Core.Auto.ByteSlice.byteArray_eq_iff_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_size_eq_length_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_empty_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_mk_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_push_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_append_toList,
        AtomSep.Pure.word16OfBytesLE_leBytes16,
        AtomSep.Pure.word32OfBytesLE_leBytes32,
        AtomSep.Pure.word64OfBytesLE_leBytes64,
        AtomSep.Pure.word128OfBytesLE_leBytes128,
        AtomSep.Pure.readSlice_eq_drop_take,
        AtomSep.Pure.readSlice_zero_len,
        List.extract_eq_take_drop,
        List.take_zero, List.drop_zero, List.take_nil, List.drop_nil,
        List.nil_append, List.append_nil, List.append_assoc,
        List.cons_append, List.cons.injEq,
        List.take_append_drop,
        ProofLib.Core.Auto.ByteSlice.take_append_drop_assoc,
        ProofLib.Core.Auto.ByteSlice.take_append_drop_take,
        ProofLib.Core.Auto.ByteSlice.take_append_drop_take_assoc,
        ProofLib.Core.Auto.ByteSlice.drop_take_append_drop,
        ProofLib.Core.Auto.ByteSlice.drop_take_append_drop_assoc,
        List.drop_drop, List.take_take,
        List.length_nil, List.length_cons, List.length_append,
        List.length_take, List.length_drop, List.length_set,
        List.length_replicate, List.length_map,
        AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
        AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
        ProofLib.V4.Val.encodeLE_length,
        Nat.add_zero, Nat.zero_add, and_true, true_and
      ] at *)
  else
    `(tactic|
      simp -failIfUnchanged only [
        auto_pure_simp,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w8_int,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w16_int,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w32_int,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w64_int,
        ProofLib.Core.Auto.ByteSlice.encodeLE_w128_v128,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w8_singleton,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w16_leBytes16,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w32_leBytes32,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w64_leBytes64,
        ProofLib.Core.Auto.ByteSlice.decodeLE_w128_leBytes128,
        ProofLib.Core.Auto.BvNat.envGet_cons_zero,
        ProofLib.Core.Auto.BvNat.envGet_cons_succ,
        ProofLib.Core.Auto.BvNat.val_asInt_int,
        ProofLib.Core.Auto.BvNat.val_as64_int64,
        ProofLib.Core.Auto.ByteSlice.leBytes16_eq_iff,
        ProofLib.Core.Auto.ByteSlice.leBytes32_eq_iff,
        ProofLib.Core.Auto.ByteSlice.leBytes64_eq_iff,
        ProofLib.Core.Auto.ByteSlice.leBytes128_eq_iff,
        ProofLib.Core.Auto.ByteSlice.byteArray_eq_iff_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_size_eq_length_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_empty_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_mk_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_push_toList,
        ProofLib.Core.Auto.ByteSlice.byteArray_append_toList,
        AtomSep.Pure.word16OfBytesLE_leBytes16,
        AtomSep.Pure.word32OfBytesLE_leBytes32,
        AtomSep.Pure.word64OfBytesLE_leBytes64,
        AtomSep.Pure.word128OfBytesLE_leBytes128,
        AtomSep.Pure.readSlice_eq_drop_take,
        AtomSep.Pure.readSlice_zero_len,
        List.extract_eq_take_drop,
        List.take_zero, List.drop_zero, List.take_nil, List.drop_nil,
        List.nil_append, List.append_nil, List.append_assoc,
        List.cons_append, List.cons.injEq,
        List.take_append_drop,
        ProofLib.Core.Auto.ByteSlice.take_append_drop_assoc,
        ProofLib.Core.Auto.ByteSlice.take_append_drop_take,
        ProofLib.Core.Auto.ByteSlice.take_append_drop_take_assoc,
        ProofLib.Core.Auto.ByteSlice.drop_take_append_drop,
        ProofLib.Core.Auto.ByteSlice.drop_take_append_drop_assoc,
        List.drop_drop, List.take_take,
        List.length_nil, List.length_cons, List.length_append,
        List.length_take, List.length_drop, List.length_set,
        List.length_replicate, List.length_map,
        AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
        AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
        ProofLib.V4.Val.encodeLE_length,
        Nat.add_zero, Nat.zero_add, and_true, true_and
      ])
  evalTactic tac

/-- Try to close a small-width (`1, 2, 4, 8` bytes) `List (BitVec 8)` equality by pointwise `getD`
    expansion + `bv_nat` / `v5_bv_solve_fast`. -/
private def trySmallWidthExpand (g : MVarId) : MetaM Bool := do
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | return false
  let len? : Option Nat :=
    match fastByteListLen? lhs >>= evalFastNat? with
    | some k => some k
    | none => fastByteListLen? rhs >>= evalFastNat?
  let some k := len? | return false
  let lem? := match k with
    | 1 => some ``ByteSlice.list_eq_len1
    | 2 => some ``ByteSlice.list_eq_len2
    | 4 => some ``ByteSlice.list_eq_len4
    | 8 => some ``ByteSlice.list_eq_len8
    | _ => none
  let some lem := lem? | return false
  tryCloseWithTactic g 40000 do
    let lemId := mkIdent lem
    evalTactic (← `(tactic| apply $lemId:ident (0#8)))
    let gs ← getGoals
    for sg in gs do
      setGoals [sg]
      evalTactic (← `(tactic|
        simp -failIfUnchanged only [
          AtomSep.Pure.readSlice_eq_drop_take,
          ProofLib.Core.Auto.ByteSlice.getD_drop,
          ProofLib.Core.Auto.ByteSlice.getD_take,
          ProofLib.Core.Auto.ByteSlice.getD_append,
          ProofLib.Core.Auto.ByteSlice.getD_set,
          AsmCore.leBytes16, AsmCore.leBytes32, AsmCore.leBytes64,
          List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
          List.length_nil, List.length_cons, List.length_append,
          List.length_take, List.length_drop, List.length_set,
          Nat.add_zero, Nat.zero_add
        ]))
      if (← getGoals).isEmpty then continue
      let cur ← getMainGoal
      if ← tryFastAssumption cur then continue
      if ← tryBvNat cur 15000 then continue
      evalTactic (← `(tactic| first | rfl | v5_bv_solve_fast | (simp [*]; try v5_bv_solve_fast)))
    setGoals []

/-- Fast structural congruence for `List` equalities over `++`, `::`, `take`, `drop`, `extract`,
    `set`, and `replicate`, closing `Nat` index equalities with `proveNatProp?` and element
    equalities with `bvNatProve?` without invoking `grind` or `list_solve`. -/
private partial def tryListCongrEq? (lhs rhs : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let l := (← instantiateMVars lhs).consumeMData
  let r := (← instantiateMVars rhs).consumeMData
  if l == r then return some (← mkEqRefl l)
  if l.hasExprMVar || r.hasExprMVar then return none
  let st0 ← saveState
  if ← (try withTransparency .reducible (isDefEq l r) catch _ => pure false) then
    return some (← mkEqRefl l)
  restoreState st0
  let some lNm := l.getAppFn.consumeMData.constName? | return none
  let some rNm := r.getAppFn.consumeMData.constName? | return none
  if lNm != rNm then return none
  let la := l.getAppArgs
  let ra := r.getAppArgs
  if la.size != ra.size then return none
  let proveElem? (a b : Expr) : MetaM (Option Expr) := do
    let a := a.consumeMData; let b := b.consumeMData
    if a == b then return some (← mkEqRefl a)
    let st ← saveState
    if ← (try withTransparency .reducible (isDefEq a b) catch _ => pure false) then
      return some (← mkEqRefl a)
    restoreState st
    bvNatProve? (← mkEq a b) 6000
  let proveNat? (a b : Expr) : MetaM (Option Expr) := do
    if a.consumeMData == b.consumeMData then return some (← mkEqRefl a)
    proveNatProp? (← mkEq a b) 6000
  let mkCongr2 (pfx : Expr) (h1 h2 : Expr) : MetaM Expr := do
    mkCongr (← mkCongrArg pfx h1) h2
  let mkCongr3 (pfx : Expr) (h1 h2 h3 : Expr) : MetaM Expr := do
    mkCongr (← mkCongr (← mkCongrArg pfx h1) h2) h3
  let pfxEq (k : Nat) : MetaM (Option Expr) := do
    let pL := mkAppN l.getAppFn (la.extract 0 k)
    let pR := mkAppN r.getAppFn (ra.extract 0 k)
    if pL == pR then return some pL
    let st ← saveState
    let ok ← try withTransparency .reducible (isDefEq pL pR) catch _ => pure false
    restoreState st
    return if ok then some pL else none
  if lNm == ``HAppend.hAppend && la.size == 6 then
    let some pfx ← pfxEq 4 | return none
    let some h1 ← tryListCongrEq? la[4]! ra[4]! (fuel - 1) | return none
    let some h2 ← tryListCongrEq? la[5]! ra[5]! (fuel - 1) | return none
    return some (← mkCongr2 pfx h1 h2)
  else if lNm == ``List.append && la.size == 3 then
    let some pfx ← pfxEq 1 | return none
    let some h1 ← tryListCongrEq? la[1]! ra[1]! (fuel - 1) | return none
    let some h2 ← tryListCongrEq? la[2]! ra[2]! (fuel - 1) | return none
    return some (← mkCongr2 pfx h1 h2)
  else if lNm == ``List.cons && la.size == 3 then
    let some pfx ← pfxEq 1 | return none
    let some h1 ← proveElem? la[1]! ra[1]! | return none
    let some h2 ← tryListCongrEq? la[2]! ra[2]! (fuel - 1) | return none
    return some (← mkCongr2 pfx h1 h2)
  else if (lNm == ``List.take || lNm == ``List.drop) && la.size == 3 then
    let some pfx ← pfxEq 1 | return none
    let some h1 ← proveNat? la[1]! ra[1]! | return none
    let some h2 ← tryListCongrEq? la[2]! ra[2]! (fuel - 1) | return none
    return some (← mkCongr2 pfx h1 h2)
  else if lNm == ``List.extract && la.size == 4 then
    let some pfx ← pfxEq 1 | return none
    let some h1 ← tryListCongrEq? la[1]! ra[1]! (fuel - 1) | return none
    let some h2 ← proveNat? la[2]! ra[2]! | return none
    let some h3 ← proveNat? la[3]! ra[3]! | return none
    return some (← mkCongr3 pfx h1 h2 h3)
  else if lNm == ``List.set && la.size == 4 then
    let some pfx ← pfxEq 1 | return none
    let some h1 ← tryListCongrEq? la[1]! ra[1]! (fuel - 1) | return none
    let some h2 ← proveNat? la[2]! ra[2]! | return none
    let some h3 ← proveElem? la[3]! ra[3]! | return none
    return some (← mkCongr3 pfx h1 h2 h3)
  else if lNm == ``List.replicate && la.size == 3 then
    let some pfx ← pfxEq 1 | return none
    let some h1 ← proveNat? la[1]! ra[1]! | return none
    let some h2 ← proveElem? la[2]! ra[2]! | return none
    return some (← mkCongr2 pfx h1 h2)
  else if (lNm == ``AsmCore.leBytes16 || lNm == ``AsmCore.leBytes32 ||
           lNm == ``AsmCore.leBytes64 || lNm == ``AsmCore.leBytes128) && la.size == 1 then
    let some h1 ← proveElem? la[0]! ra[0]! | return none
    return some (← mkCongrArg l.getAppFn h1)
  else
    return none

/-- Fast `O(k)` closure of `word{16,32,64,128}OfBytesLE (writeSlice bs off (leBytes* v)) off = v`
    using `proveNatProp?` (peeling nested `writeSlice`/`List.set` lengths in linear time). -/
private def tryWordWriteSliceSame? (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.consumeMData.eq? | return false
  let lC := lhs.consumeMData
  let info? : Option (Name × Nat × Name) :=
    if lC.isAppOfArity ``AsmCore.word16OfBytesLE 2 then
      some (``AsmCore.leBytes16, 2, ``ByteSlice.word16OfBytesLE_writeSlice_same)
    else if lC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
      some (``AsmCore.leBytes32, 4, ``ByteSlice.word32OfBytesLE_writeSlice_same)
    else if lC.isAppOfArity ``AsmCore.word64OfBytesLE 2 then
      some (``AsmCore.leBytes64, 8, ``ByteSlice.word64OfBytesLE_writeSlice_same)
    else if lC.isAppOfArity ``AsmCore.word128OfBytesLE 2 then
      some (``AsmCore.leBytes128, 16, ``ByteSlice.word128OfBytesLE_writeSlice_same)
    else none
  let some (leNm, nBytes, lemNm) := info? | return false
  let wr := (lC.getArg! 0).consumeMData
  let offR := lC.getArg! 1
  if !wr.isAppOfArity ``AtomSep.Pure.writeSlice 3 then return false
  let bs := wr.getArg! 0
  let offW := wr.getArg! 1
  let patch := (wr.getArg! 2).consumeMData
  if !patch.isAppOfArity leNm 1 then return false
  let v := patch.getArg! 0
  let st ← saveState
  try
    if !(← isDefEq offW offR) || !(← isDefEq v rhs) then
      restoreState st; return false
    let sumE ← mkAppM ``HAdd.hAdd #[offW, mkNatLit nBytes]
    let fitTy ← mkAppM ``LE.le #[sumE, mkByteListLen bs]
    let some hFit ← proveNatProp? fitTy 15000 | do restoreState st; return false
    let pf := mkApp4 (mkConst lemNm) bs offW v hFit
    if ← isDefEq (← inferType pf) ty then
      g.assign pf
      return true
    restoreState st
    return false
  catch _ =>
    restoreState st
    return false

/-- Unified byte-slice solver core:
    1. `byte_slice_norm` + `rfl` / `assumption` / `bv_nat` / structural `List` congruence / `v5_bv_solve_fast`
    2. `list_solve` (piece-table solver for `take`/`drop`/`append`)
    3. Small-width (1/2/4/8B) `getD` expansion (and `word{16,32,64}OfBytesLE` ↔ `leBytes*`)
    4. `slice_smt` (when `useSmt = true`). -/
def byteSliceSolveCore (useSmt : Bool := true) : TacticM Unit := do
  let g0 ← getMainGoal
  if ← tryFastAssumption g0 then
    setGoals []
    return
  -- Tier 1: normalization + `bv_nat` / `v5_bv_solve_fast` (and `congrArg` on `++` of equal pieces).
  let ok1 ← tryCloseWithTactic g0 35000 do
    let g ← clearHeavyHyps (← getMainGoal)
    let g ← flattenAndHyps g
    setGoals [g]
    byteSliceNormCore (atAll := false)
    if (← getGoals).isEmpty then return
    let cur ← getMainGoal
    if ← tryFastAssumption cur then setGoals []; return
    if ← tryWordWriteSliceSame? cur then setGoals []; return
    let okWord ← tryCloseWithTactic cur 15000 <| evalTactic (← `(tactic|
      first
      | rfl
      | assumption
      | exact ProofLib.Core.Auto.ByteSlice.word16OfBytesLE_writeSlice_same (by bv_nat)
      | exact ProofLib.Core.Auto.ByteSlice.word32OfBytesLE_writeSlice_same (by bv_nat)
      | exact ProofLib.Core.Auto.ByteSlice.word64OfBytesLE_writeSlice_same (by bv_nat)
      | exact ProofLib.Core.Auto.ByteSlice.word128OfBytesLE_writeSlice_same (by bv_nat)
      | (rw [ProofLib.Core.Auto.ByteSlice.word16OfBytesLE_eq_iff_leBytes (by bv_nat)]; first | rfl | list_solve)
      | (rw [ProofLib.Core.Auto.ByteSlice.word32OfBytesLE_eq_iff_leBytes (by bv_nat)]; first | rfl | list_solve)
      | (rw [ProofLib.Core.Auto.ByteSlice.word64OfBytesLE_eq_iff_leBytes (by bv_nat)]; first | rfl | list_solve)
      | (rw [ProofLib.Core.Auto.ByteSlice.word128OfBytesLE_eq_iff_leBytes (by bv_nat)]; first | rfl | list_solve)
      | (rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by bv_nat)]; first | rfl | list_solve)
      | (rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by bv_nat)]; first | rfl | list_solve)
      | (rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by bv_nat)]; first | rfl | list_solve)
      | (rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by bv_nat)]; first | rfl | list_solve)))
    if okWord then setGoals []; return
    if ← tryBvNat cur 20000 then setGoals []; return
    -- Also try structural `List` congruence before falling through to `list_solve`.
    let curTy ← cur.withContext do instantiateMVars (← cur.getType)
    let isListEq := match curTy.consumeMData.eq? with
      | some (α, _, _) => α.consumeMData.isAppOf ``List || α.consumeMData.isConstOf ``ByteArray
      | none => false
    if isListEq then
      if let some (_, l, r) := curTy.consumeMData.eq? then
        if let some hEq ← cur.withContext (tryListCongrEq? l r) then
          cur.assign hEq; setGoals []; return
    if !isListEq && hasTrueBitwiseOp curTy then
      v5BvSolveCore (useSmt := false) (skipBvNat := true)
    else
      throwError "byte_slice_solve: tier 1 open"
  if ok1 then setGoals []; return
  -- Tier 2: `list_solve` (after normalizing `readSlice` / `encodeLE` / `ByteArray`).
  let ok2 ← tryCloseWithTactic g0 40000 do
    let g ← clearHeavyHyps (← getMainGoal)
    let g ← flattenAndHyps g
    setGoals [g]
    byteSliceNormCore (atAll := false)
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| list_solve))
  if ok2 then setGoals []; return
  -- Tier 3: `byte_slice_norm at *` + `list_solve` or small-width expansion.
  let ok3 ← tryCloseWithTactic g0 45000 do
    let g ← clearHeavyHyps (← getMainGoal)
    let g ← flattenAndHyps g
    setGoals [g]
    byteSliceNormCore (atAll := true)
    if (← getGoals).isEmpty then return
    let cur ← getMainGoal
    if ← tryFastAssumption cur then setGoals []; return
    if ← trySmallWidthExpand cur then setGoals []; return
    evalTactic (← `(tactic|
      first
      | (rw [ProofLib.Core.Auto.ByteSlice.word16OfBytesLE_eq_iff_leBytes (by bv_nat)] at *;
         first | rfl | assumption | simp only [AsmCore.leBytes16, List.cons.injEq] at *; bv_nat)
      | (rw [ProofLib.Core.Auto.ByteSlice.word32OfBytesLE_eq_iff_leBytes (by bv_nat)] at *;
         first | rfl | assumption | simp only [AsmCore.leBytes32, List.cons.injEq] at *; bv_nat)
      | (rw [ProofLib.Core.Auto.ByteSlice.word64OfBytesLE_eq_iff_leBytes (by bv_nat)] at *;
         first | rfl | assumption | simp only [AsmCore.leBytes64, List.cons.injEq] at *; bv_nat)
      | (rw [ProofLib.Core.Auto.ByteSlice.word128OfBytesLE_eq_iff_leBytes (by bv_nat)] at *;
         first | rfl | assumption | simp only [AsmCore.leBytes128, List.cons.injEq] at *; bv_nat)
      | (rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by bv_nat)] at *;
         first | rfl | assumption | list_solve | bv_nat)
      | list_solve
      | bv_nat))
  if ok3 then setGoals []; return
  -- Tier 4: `slice_smt` (external `bv-smt --solve-slice` with 1-to-1 kernel replay).
  if useSmt then
    let ok4 ← tryCloseWithTactic g0 60000 do
      let g ← clearHeavyHyps (← getMainGoal)
      let g ← flattenAndHyps g
      setGoals [g]
      evalTactic (← `(tactic|
        simp -failIfUnchanged only [
          ProofLib.Core.Auto.ByteSlice.encodeLE_w8_int,
          ProofLib.Core.Auto.ByteSlice.encodeLE_w16_int,
          ProofLib.Core.Auto.ByteSlice.encodeLE_w32_int,
          ProofLib.Core.Auto.ByteSlice.encodeLE_w64_int,
          ProofLib.Core.Auto.ByteSlice.encodeLE_w128_v128,
          ProofLib.Core.Auto.ByteSlice.decodeLE_w8_singleton,
          ProofLib.Core.Auto.ByteSlice.decodeLE_w16_leBytes16,
          ProofLib.Core.Auto.ByteSlice.decodeLE_w32_leBytes32,
          ProofLib.Core.Auto.ByteSlice.decodeLE_w64_leBytes64,
          ProofLib.Core.Auto.ByteSlice.decodeLE_w128_leBytes128
        ]))
      if (← getGoals).isEmpty then return
      ProofLib.BV.SliceSmt.sliceSmtGoal (← getMainGoal) (some 1500)
      setGoals []
    if ok4 then setGoals []; return
  throwError "byte_slice_solve: could not close goal"

/-- Prove `lhs = rhs` for `lhs, rhs : List (BitVec 8)` (supporting MVar unification on scalar
    encodings like `leBytes64 v` vs `leBytes64 ?x` or `Val.encodeLE .w64 (.int .w64 v)` vs
    `leBytes64 ?x`!). -/
def proveByteListEq? (lhs rhs : Expr) (useSmt : Bool := false) (budgetOpt : Nat := 30000) :
    MetaM (Option Expr) := do
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  if lhs == rhs then return some (← mkEqRefl lhs)
  -- Fast path 1: reducible `isDefEq` (also pins bare MVar `?bs`!).
  let st0 ← saveState
  if ← (try withTransparency .reducible (isDefEq lhs rhs) catch _ => pure false) then
    return some (← mkEqRefl lhs)
  restoreState st0
  -- Fast path 2: both are scalar encodings of the same width (`[b]`, `leBytes*`, `Val.encodeLE`).
  if let (some (w1, v1, _c1, h1), some (w2, v2, _c2, h2)) :=
      (← matchScalarBytes? lhs, ← matchScalarBytes? rhs) then
    if w1 != w2 then return none
    let v1 ← instantiateMVars v1
    let v2 ← instantiateMVars v2
    let hv? : Option Expr ← do
      if v1 == v2 then pure (some (← mkEqRefl v1))
      else
        let stV ← saveState
        if ← (try withTransparency .reducible (isDefEq v1 v2) catch _ => pure false) then
          pure (some (← mkEqRefl v1))
        else
          restoreState stV
          if v1.hasExprMVar || v2.hasExprMVar then pure none
          else if w1 == 64 then proveBv64Eq? v1 v2 true 15000
          else bvNatProve? (← mkEq v1 v2) 15000
    if let some hv := hv? then
      let hMid ← match w1 with
        | 8 =>
          let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
          let fn ← withLocalDeclD `b bv8 fun b => mkLambdaFVars #[b] (mkByteSingleton b)
          mkCongrArg fn hv
        | 16 => mkCongrArg (mkConst ``AsmCore.leBytes16) hv
        | 32 => mkCongrArg (mkConst ``AsmCore.leBytes32) hv
        | 64 => mkCongrArg (mkConst ``AsmCore.leBytes64) hv
        | _ => mkCongrArg (mkConst ``AsmCore.leBytes128) hv
      return some (← mkEqTrans h1 (← mkEqTrans hMid (← mkEqSymm h2)))
    -- If either still has MVars, stop here without calling `byteSliceSolveCore`.
    if v1.hasExprMVar || v2.hasExprMVar then return none
  if lhs.hasExprMVar || rhs.hasExprMVar then return none
  -- Fast negative filter: distinct concrete lengths.
  if let (some l1, some l2) := (fastByteListLen? lhs >>= evalFastNat?, fastByteListLen? rhs >>= evalFastNat?) then
    if l1 != l2 then return none
  -- Fast path 2b: structural `List` congruence (e.g. `take (4*n+3) bs` vs `take (3+4*n) bs`).
  if let some hCongr ← tryListCongrEq? lhs rhs then
    return some hCongr
  -- Fast path 3: `byteSliceSolveCore`.
  let eqTy ← mkEq lhs rhs
  withCappedMeta? budgetOpt do
    let mv ← mkFreshExprSyntheticOpaqueMVar eqTy
    if ← tryCloseWithTactic mv.mvarId! budgetOpt (byteSliceSolveCore useSmt) then
      return some (← instantiateMVars mv)
    return none

/-- Normalize byte-slice and `Val.encodeLE`/`decodeLE` expressions in the goal. -/
elab "byte_slice_norm" : tactic => byteSliceNormCore (atAll := false)

/-- Unified zero-TCB byte-slice and word-encoding solver (`byte_slice_norm` + `bv_nat` +
    `list_solve` + small-width expansion + `slice_smt`). -/
elab "byte_slice_solve" : tactic => byteSliceSolveCore (useSmt := true)

end ProofLib.Core.Auto
