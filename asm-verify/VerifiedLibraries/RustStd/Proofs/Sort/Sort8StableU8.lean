/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure
import VerifiedLibraries.RustStd.Generated.Sort.Sort8StableU8Decomp

/-!
# ProofLib V5 Proof of Rust 1.98.1 `sort8_stable<u8>`

Verifies `core::slice::sort::shared::smallsort::sort8_stable` on ascending `u8` (`160` insns,
`frameSize = 0`, `0` local allocas, `1` dead panic reloc at `0x27c` pruned via `v4_dead_offsets =
[0x274]`) using ProofLib V5 Tier 1 (`BufReaches` with `Mem2RegPlan.empty`) over materialized
8-byte `src`/`dst`/`scratch` buffers, plus `sort4Net` and `bidirectional_merge_even`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.Sort8StableU8Decomp

/-! ## 1. Lowering Soundness (`LiveVeneers`, Zero Live Relocs) -/

private theorem sort8StableU8_liveVeneers_emp (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded sort8StableU8CanonAtom sort8StableU8_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hMem _ hLive => ?_
  have hFalse : False := by
    have : ∀ r ∈ sort8StableU8CanonAtom.relocs,
        ¬ (∃ b ∈ sort8StableU8_hints.blocks,
            b.dead = false ∧ b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4) := by
      decide
    exact this r hMem hLive
  exact False.elim hFalse

private theorem sort8StableU8_lower
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded sort8StableU8CanonAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr sort8StableU8CanonAtom.id)
      ctx envCtx sort8StableU8_cc sort8StableStackNeed .sysv sort8StableU8_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded sort8StableU8CanonAtom sort8StableU8_hints pl :=
    Entails.trans (affine_elim ctx) (sort8StableU8_liveVeneers_emp pl)
  have hL := (sort8StableU8_lowerSoundWith_liveVeneers onExit pl ctx envCtx hCode hVen).forget
  have hSn : sort8StableU8_hints.frameSize + sort8StableU8_hints.maxCalleeStack =
      sort8StableStackNeed := rfl
  simpa [hSn] using hL

/-! ## 2. Tier-1 `BufReaches` Execution of `sort8_stable<u8>` -/

private theorem u8_zext32_ult (x y : BitVec 8) :
    (BitVec.zeroExtend 32 x).ult (BitVec.zeroExtend 32 y) = decide (x.toNat < y.toNat) := by
  simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 32 := Nat.lt_trans x.isLt (by decide)
  have hy : y.toNat < 2 ^ 32 := Nat.lt_trans y.isLt (by decide)
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem u8_zext32_ule (x y : BitVec 8) :
    (BitVec.zeroExtend 32 x).ule (BitVec.zeroExtend 32 y) = !decide (y.toNat < x.toNat) := by
  simp only [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 32 := Nat.lt_trans x.isLt (by decide)
  have hy : y.toNat < 2 ^ 32 := Nat.lt_trans y.isLt (by decide)
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : y.toNat < x.toNat
  · have h2 : ¬ x.toNat ≤ y.toNat := by omega
    simp [decide_eq_true h, decide_eq_false h2]
  · have h2 : x.toNat ≤ y.toNat := by omega
    simp [decide_eq_false h, decide_eq_true h2]

private theorem bv_u8_ite_zext32_trunc8 (c : Bool) (x y : BitVec 8) :
    BitVec.truncate 8 (if c = true then BitVec.zeroExtend 32 x else BitVec.zeroExtend 32 y) =
      if c then x else y := by
  have h8 : ∀ v : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 v) = v := fun v => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide)), Nat.mod_eq_of_lt v.isLt]
  cases c <;> simp [h8]

private theorem bv_zext64_of_bool_u32 (b : Bool) :
    BitVec.zeroExtend 64 (if b = true then 1#32 else 0#32) =
      BitVec.ofNat 64 (if b then 1 else 0) := by
  cases b <;> rfl

private theorem rd_u8_val (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (i : Nat) (v : BitVec 8) (hAddr : addr = base + BitVec.ofNat 64 i)
    (hi : i < xs.length) (hv : xs[i] = v) (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq xs).read addr .w8 = some (.int .w8 v) := by
  rw [← hv]
  exact bufCell_read_u8List_addr base addr dq xs (i := i) hAddr hi hBound

private theorem wr_u8_val (base addr : BitVec 64) (xs xs' : List (BitVec 8))
    (i : Nat) (v : BitVec 8) (hAddr : addr = base + BitVec.ofNat 64 i)
    (hi : i < xs.length) (hSet : xs.set i v = xs') (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full xs).write addr .w8 (.int .w8 v) =
      some [.init base .full xs'] := by
  rw [← hSet]
  exact bufCell_write_u8List_addr base addr xs (i := i) v hAddr hi hBound

private theorem nat_ite_add (c : Bool) (k x y : Nat) :
    (if c = true then k + x else k + y) = k + if c then x else y := by
  cases c <;> rfl

private theorem nat_ite_not (b : Bool) (x y : Nat) :
    (if (!b) = true then x else y) = if b then y else x := by
  cases b <;> rfl

private theorem bv64_ite_add (base : BitVec 64) (c : Bool) (i j : Nat) :
    (if c = true then base + BitVec.ofNat 64 i else base + BitVec.ofNat 64 j) =
      base + BitVec.ofNat 64 (if c then i else j) := by
  cases c <;> rfl

private theorem bv64_ite_ofNat (c : Bool) (i j : Nat) :
    (if c = true then BitVec.ofNat 64 i else BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (if c then i else j) := by
  cases c <;> rfl

private theorem bv64_zext_u32_01 (b : Bool) :
    BitVec.zeroExtend 64 (if b = true then 0#32 else 1#32) =
      BitVec.ofNat 64 (if !b then 1 else 0) := by
  cases b <;> rfl

private theorem bv64_zext_u32_not_01 (b : Bool) :
    BitVec.zeroExtend 64 (if (!b) = true then 0#32 else 1#32) =
      BitVec.ofNat 64 (if b then 1 else 0) := by
  cases b <;> rfl

private theorem bv64_ite_not_2_3 (b : Bool) :
    (if (!b) = true then 2#64 else 3#64) = BitVec.ofNat 64 (if b then 3 else 2) := by
  cases b <;> rfl

private theorem bv64_ite_2_3 (b : Bool) :
    (if b = true then 2#64 else 3#64) = BitVec.ofNat 64 (if !b then 3 else 2) := by
  cases b <;> rfl

private theorem bv64_ite_base_1 (base : BitVec 64) (b : Bool) :
    (if b = true then base else base + 1#64) = base + BitVec.ofNat 64 (if !b then 1 else 0) := by
  cases b <;> simp

private theorem bv64_add_ofNat_ofNat (base : BitVec 64) (i j : Nat) :
    (base + BitVec.ofNat 64 i) + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem rd_u8_0 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (h0 : 0 < xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq xs).read base .w8 = some (.int .w8 xs[0]) :=
  bufCell_read_u8List_addr base base dq xs (i := 0) (by simp) h0 hBound

private theorem rd_u8 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (i : Nat) (hi : i < xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq xs).read (base + BitVec.ofNat 64 i) .w8 = some (.int .w8 xs[i]) :=
  bufCell_read_u8List_addr base (base + BitVec.ofNat 64 i) dq xs (i := i) rfl hi hBound

private theorem rd_u8_addr (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (i : Nat) (hAddr : addr = base + BitVec.ofNat 64 i)
    (hi : i < xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq xs).read addr .w8 = some (.int .w8 xs[i]) :=
  bufCell_read_u8List_addr base addr dq xs (i := i) hAddr hi hBound

private theorem wr_u8 (base : BitVec 64) (xs : List (BitVec 8))
    (i : Nat) (v : BitVec 8) (hi : i < xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full xs).write (base + BitVec.ofNat 64 i) .w8 (.int .w8 v) =
      some [.init base .full (xs.set i v)] :=
  bufCell_write_u8List_addr base (base + BitVec.ofNat 64 i) xs (i := i) v rfl hi hBound

private theorem wr_u8_0 (base : BitVec 64) (xs : List (BitVec 8))
    (v : BitVec 8) (h0 : 0 < xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full xs).write base .w8 (.int .w8 v) =
      some [.init base .full (xs.set 0 v)] :=
  bufCell_write_u8List_addr base base xs (i := 0) v (by simp) h0 hBound

private def get4 (a0 a1 a2 a3 : BitVec 8) (i : Nat) : BitVec 8 :=
  match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private theorem get4_lo {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8} {i : Nat} (hi : i < 4) :
    ([a0, a1, a2, a3, a4, a5, a6, a7])[i]'(by simp; omega) = get4 a0 a1 a2 a3 i := by
  rcases i with _ | _ | _ | _ | _ <;> (try omega) <;> rfl

private theorem get4_hi {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8} {i : Nat} (hi : i < 4) :
    ([a0, a1, a2, a3, a4, a5, a6, a7])[4 + i]'(by simp; omega) = get4 a4 a5 a6 a7 i := by
  rcases i with _ | _ | _ | _ | _ <;> (try omega) <;> rfl

private theorem u8_select_hi_eq_ult (x y : BitVec 8) :
    (if decide (y.toNat < x.toNat) then x else y) =
      (if decide (x.toNat < y.toNat) then y else x) := by
  by_cases h1 : y.toNat < x.toNat
  · have h2 : ¬ x.toNat < y.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : x.toNat < y.toNat
    · simp [h1, h2]
    · have heq : x = y := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem bv_u8_ite_zext64_zext32 (c : Bool) (x y : BitVec 8) :
    BitVec.zeroExtend 64 (if c = true then BitVec.zeroExtend 32 x else BitVec.zeroExtend 32 y) =
      BitVec.zeroExtend 64 (if c then x else y) := by
  have h : ∀ v : BitVec 8, BitVec.zeroExtend 64 (BitVec.zeroExtend 32 v) = BitVec.zeroExtend 64 v := fun v => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  cases c <;> simp [h]

private theorem bv_u8_trunc32_zext64 (v : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v) = BitVec.zeroExtend 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

private theorem bv_u8_trunc8_zext64 (v : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide)), Nat.mod_eq_of_lt v.isLt]

private theorem bv64_zext_u32_01_eq (b : Bool) :
    BitVec.zeroExtend 64 (if b = true then 0#32 else 1#32) =
      BitVec.ofNat 64 (if !b then 1 else 0) :=
  bv64_zext_u32_01 b

private theorem bv64_ite_4_5 (base : BitVec 64) (b : Bool) :
    (if b = true then base + 4#64 else base + 5#64) =
      base + BitVec.ofNat 64 (4 + if !b then 1 else 0) := by
  cases b <;> simp

private theorem bv64_sub_ofNat_le (base : BitVec 64) {a b : Nat} (h : b ≤ a) :
    (base + BitVec.ofNat 64 a) - BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem bv64_sub_sub_ofNat_le (base : BitVec 64) {a b c : Nat} (h : b + c ≤ a) :
    (base + BitVec.ofNat 64 a) - BitVec.ofNat 64 b - BitVec.ofNat 64 c =
      base + BitVec.ofNat 64 (a - b - c) := by
  rw [bv64_sub_ofNat_le base (by omega), bv64_sub_ofNat_le base (by omega)]

private theorem bv64_sub_add1_ofNat_le (base : BitVec 64) {a b : Nat} (h : b ≤ a + 1) :
    ((base + BitVec.ofNat 64 a) - BitVec.ofNat 64 b) + 1#64 =
      base + BitVec.ofNat 64 (a + 1 - b) := by
  have h1 : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1 - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
  have h2 : (base + BitVec.ofNat 64 a) - BitVec.ofNat 64 b + 1#64 =
      (base + (BitVec.ofNat 64 a + 1#64)) - BitVec.ofNat 64 b := by
    simp only [BitVec.sub_eq_add_neg]; ac_rfl
  rw [h2, h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem bv64_sub_sub_add1_ofNat_le (base : BitVec 64) {a b c : Nat} (h : b + c ≤ a + 1) :
    ((base + BitVec.ofNat 64 a) - BitVec.ofNat 64 b - BitVec.ofNat 64 c) + 1#64 =
      base + BitVec.ofNat 64 (a + 1 - b - c) := by
  have hsub : (base + BitVec.ofNat 64 a) - BitVec.ofNat 64 b - BitVec.ofNat 64 c =
      (base + BitVec.ofNat 64 a) - BitVec.ofNat 64 (b + c) := by
    rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hsub, bv64_sub_add1_ofNat_le base h, Nat.sub_sub]

private theorem evalSbb_w64 (a b : BitVec 64) (borrow : Bool) :
    evalSbb W.w64 a b borrow = a - b - BitVec.ofNat 64 (if borrow then 1 else 0) := by
  cases borrow <;> simp [evalSbb]

private theorem bv64_zext_u32_10 (b : Bool) :
    BitVec.zeroExtend 64 (if b = true then 1#32 else 0#32) =
      BitVec.ofNat 64 (if b then 1 else 0) := by
  cases b <;> rfl

private theorem u8_select_hi_zext32_trunc8 (x y : BitVec 8) :
    BitVec.truncate 8
      (if (BitVec.zeroExtend 32 y).ult (BitVec.zeroExtend 32 x) = true then
        BitVec.zeroExtend 32 x
      else BitVec.zeroExtend 32 y) =
      if decide (x.toNat < y.toNat) then y else x := by
  rw [u8_zext32_ult, bv_u8_ite_zext32_trunc8, u8_select_hi_eq_ult]

private theorem get8_lo (s0 s1 s2 s3 t0 t1 t2 t3 : BitVec 8) {i : Nat} (hi : i < 4) :
    ([s0, s1, s2, s3, t0, t1, t2, t3])[i]'(by simp; omega) = ([s0, s1, s2, s3])[i]'(by simp; omega) := by
  rcases i with _ | _ | _ | _ | _ <;> (try omega) <;> rfl

private theorem get8_hi (s0 s1 s2 s3 t0 t1 t2 t3 : BitVec 8) {i : Nat} (hi : i < 4) :
    ([s0, s1, s2, s3, t0, t1, t2, t3])[4 + i]'(by simp; omega) = ([t0, t1, t2, t3])[i]'(by simp; omega) := by
  rcases i with _ | _ | _ | _ | _ <;> (try omega) <;> rfl

private theorem fwdMerge_step_u8 (L R : List (BitVec 8)) (k l r : Nat) (acc : List (BitVec 8))
    (hPrev : fwdMerge BitVec.toNat L R k = (l, r, acc))
    (hl : l < L.length) (hr : r < R.length) :
    let c := decide (R[r].toNat < L[l].toNat)
    fwdMerge BitVec.toNat L R (k + 1) =
      (if c then l else l + 1, if c then r + 1 else r, acc ++ [if c then R[r] else L[l]]) := by
  dsimp only [fwdMerge]
  rw [hPrev, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr]
  by_cases h : R[r].toNat < L[l].toNat <;> simp [h]

private theorem bwdMerge_step_u8 (L R : List (BitVec 8)) (k l r : Nat) (acc : List (BitVec 8))
    (hPrev : bwdMerge BitVec.toNat L R k = (l, r, acc))
    (hl0 : 0 < l) (hr0 : 0 < r) (hl : l ≤ L.length) (hr : r ≤ R.length) :
    let c := decide (R[r - 1].toNat < L[l - 1].toNat)
    bwdMerge BitVec.toNat L R (k + 1) =
      (if c then l - 1 else l, if c then r else r - 1, (if c then L[l - 1] else R[r - 1]) :: acc) := by
  dsimp only [bwdMerge]
  simp only [hPrev, List.getElem?_eq_getElem (by omega : l - 1 < L.length),
    List.getElem?_eq_getElem (by omega : r - 1 < R.length)]
  by_cases h : R[r - 1].toNat < L[l - 1].toNat <;> simp [h]

private theorem get8_append_lo {L R : List (BitVec 8)} (hL : L.length = 4) {i : Nat} (hi : i < 4) :
    (L ++ R)[i]'(by simp [hL]; omega) = L[i]'(by omega) :=
  List.getElem_append_left (by omega)

private theorem get8_append_hi {L R : List (BitVec 8)} (hL : L.length = 4) (hR : R.length = 4)
    {i : Nat} (hi : i < 4) :
    (L ++ R)[4 + i]'(by simp [hL, hR]; omega) = R[i]'(by omega) := by
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

private theorem u8_zext32_beq (x y : BitVec 8) :
    (BitVec.zeroExtend 32 x == BitVec.zeroExtend 32 y) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : BitVec.zeroExtend 32 x ≠ BitVec.zeroExtend 32 y := fun heq => by
      apply h
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at h1
      rw [Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans y.isLt (by decide))] at h1
      exact h1
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private theorem u8_select_hi_bool_trunc8 (x y : BitVec 8) :
    BitVec.truncate 8
      (if ((!decide (x.toNat < y.toNat)) && !(x == y)) = true then
        BitVec.truncate 32 (BitVec.zeroExtend 64 x)
      else BitVec.truncate 32 (BitVec.zeroExtend 64 y)) =
      if decide (x.toNat < y.toNat) then y else x := by
  rw [bv_u8_trunc32_zext64, bv_u8_trunc32_zext64, bv_u8_ite_zext32_trunc8]
  by_cases h1 : x.toNat < y.toNat
  · simp [h1]
  · by_cases h2 : x = y
    · subst h2; simp
    · simp [h1, h2]

private theorem val_encodeLE_w16_bvInsertBits (d3 d4 : BitVec 8) :
    Val.encodeLE .w16
      (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 d3) (BitVec.zeroExtend 16 d4))) =
      [d3, d4] := by
  dsimp only [Val.encodeLE, Val.asInt, Arm64.leBytes16, ProofLib.V4.bvInsertBits]
  have hmask1 : ~~~((BitVec.ofNat 16 (2 ^ 8 - 1)) <<< 8) = 0x00ff#16 := by decide
  have hmask2 : BitVec.ofNat 16 (2 ^ 8 - 1) = 0x00ff#16 := by decide
  rw [hmask1, hmask2]
  simp only [List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;>
      simp [BitVec.zeroExtend]
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try omega) <;>
      simp [BitVec.zeroExtend]

private theorem wr_u16_pair_at3 (base : BitVec 64)
    (d0 d1 d2 d0_3 d0_4 d5 d6 d7 d3 d4 : BitVec 8) :
    (BufCell.init base .full [d0, d1, d2, d0_3, d0_4, d5, d6, d7]).write (base + 3#64) .w16
      (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 d3) (BitVec.zeroExtend 16 d4))) =
      some [.init base .full [d0, d1, d2, d3, d4, d5, d6, d7]] := by
  have h := BufCell.write_init_at base [d0, d1, d2, d0_3, d0_4, d5, d6, d7] 3 .w16
    (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 d3) (BitVec.zeroExtend 16 d4)))
    (by simp) (by simp [MemW.bytes])
  rw [val_encodeLE_w16_bvInsertBits] at h
  simpa [updateBytes] using h

private theorem sort8StableU8_blk2
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dq : Dfrac) (src dst scratch : BitVec 64)
    (xs L4 R4 : List (BitVec 8))
    (hL4 : L4.length = 4) (hR4 : R4.length = 4)
    (hL_sorted : SortedByKey BitVec.toNat L4)
    (hR_sorted : SortedByKey BitVec.toNat R4)
    (d0 d1 d2 d0_2 d0_3 d0_4 d0_5 d6 d7 : BitVec 8)
    (l_f3 r_f3 l_b2 r_b2 : Nat)
    (hl_f3 : l_f3 < 4) (hr_f3 : r_f3 < 4)
    (hl_b2_lo : 2 ≤ l_b2) (hr_b2_lo : 2 ≤ r_b2)
    (hl_b2_hi : l_b2 ≤ 4) (hr_b2_hi : r_b2 ≤ 4)
    (hFwd3 : fwdMerge BitVec.toNat L4 R4 3 = (l_f3, r_f3, [d0, d1, d2]))
    (hBwd2 : bwdMerge BitVec.toNat L4 R4 2 = (l_b2, r_b2, [d6, d7])) :
    let wL2 := L4[l_b2 - 1]'(by omega)
    let wR2 := R4[r_b2 - 1]'(by omega)
    let c_b2 := decide (wR2.toNat < wL2.toNat)
    BufReaches (promoteFn sort8StableU8_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = [.init src dq xs,
              .init dst .full (stableMerge BitVec.toNat L4 R4),
              .init scratch .full (L4 ++ R4)])
      2
      [.int .w64 dst,
       .int .w64 (scratch + BitVec.ofNat 64 (4 + (r_b2 - 1))),
       .int .w64 (BitVec.zeroExtend 64 wL2),
       .int .w64 (scratch + BitVec.ofNat 64 (l_b2 - 1)),
       .int .w64 (scratch + BitVec.ofNat 64 l_f3),
       .int .w64 (BitVec.zeroExtend 64 wR2),
       .int .w64 (scratch + BitVec.ofNat 64 (4 + r_f3)),
       .int .w64 (BitVec.zeroExtend 64 d2),
       .int .w64 (scratch + BitVec.ofNat 64 (4 + r_f3)),
       .int .w64 (scratch + BitVec.ofNat 64 l_f3),
       .bool (!c_b2),
       .bool (wR2 == wL2)]
      []
      [.init src dq xs,
       .init dst .full [d0, d1, d0_2, d0_3, d0_4, d0_5, d6, d7],
       .init scratch .full (L4 ++ R4)] := by
  intro wL2 wR2 c_b2
  let d5 : BitVec 8 := if c_b2 then wL2 else wR2
  let l_b3 : Nat := if c_b2 then l_b2 - 1 else l_b2
  let r_b3 : Nat := if c_b2 then r_b2 else r_b2 - 1
  have hl_b3_pos : 1 ≤ l_b3 := by dsimp [l_b3]; split <;> omega
  have hr_b3_pos : 1 ≤ r_b3 := by dsimp [r_b3]; split <;> omega
  have hl_b3_le : l_b3 ≤ 4 := by dsimp [l_b3]; split <;> omega
  have hr_b3_le : r_b3 ≤ 4 := by dsimp [r_b3]; split <;> omega
  let vR3 : BitVec 8 := R4[r_f3]'(by omega)
  let vL3 : BitVec 8 := L4[l_f3]'(by omega)
  let wR3 : BitVec 8 := R4[r_b3 - 1]'(by omega)
  let wL3 : BitVec 8 := L4[l_b3 - 1]'(by omega)
  let c_f3 : Bool := decide (vR3.toNat < vL3.toNat)
  let d3 : BitVec 8 := if c_f3 then vR3 else vL3
  let l_f4 : Nat := if c_f3 then l_f3 else l_f3 + 1
  let r_f4 : Nat := if c_f3 then r_f3 + 1 else r_f3
  let c_b3 : Bool := decide (wR3.toNat < wL3.toNat)
  let d4 : BitVec 8 := if c_b3 then wL3 else wR3
  let l_b4 : Nat := if c_b3 then l_b3 - 1 else l_b3
  let r_b4 : Nat := if c_b3 then r_b3 else r_b3 - 1
  have hFwd4 : fwdMerge BitVec.toNat L4 R4 4 = (l_f4, r_f4, [d0, d1, d2, d3]) := by
    have h := fwdMerge_step_u8 L4 R4 3 l_f3 r_f3 [d0, d1, d2] hFwd3 (by omega) (by omega)
    simpa only [vL3, vR3, c_f3, l_f4, r_f4, d3, List.cons_append, List.nil_append] using h
  have hBwd3 : bwdMerge BitVec.toNat L4 R4 3 = (l_b3, r_b3, [d5, d6, d7]) := by
    have h := bwdMerge_step_u8 L4 R4 2 l_b2 r_b2 [d6, d7] hBwd2 (by omega) (by omega)
      (by omega) (by omega)
    simpa only [wL2, wR2, c_b2, l_b3, r_b3, d5] using h
  have hBwd4 : bwdMerge BitVec.toNat L4 R4 4 = (l_b4, r_b4, [d4, d5, d6, d7]) := by
    have h := bwdMerge_step_u8 L4 R4 3 l_b3 r_b3 [d5, d6, d7] hBwd3 (by omega) (by omega)
      (by omega) (by omega)
    simpa only [wL3, wR3, c_b3, l_b4, r_b4, d4] using h
  have hBi := bidirectional_merge_even hL_sorted hR_sorted (by omega)
  dsimp only at hBi
  rw [hL4, hFwd4, hBwd4] at hBi
  rcases hBi with ⟨hEqL, hEqR, hMergeEq⟩
  dsimp only [List.cons_append, List.nil_append] at hEqL hEqR hMergeEq
  have hLRLen : (L4 ++ R4).length = 8 := by simp [hL4, hR4]
  buf_enter
  buf_pure 16
  -- Load `vR3 = scratch[4 + r_f3]`
  buf_load 2
  · exact rd_u8_val scratch _ .full (L4 ++ R4) (4 + r_f3) vR3 rfl (by omega)
      (get8_append_hi hL4 hR4 hr_f3) (by omega)
  buf_pure 3
  -- Load `vL3 = scratch[l_f3]`
  buf_load 2
  · exact rd_u8_val scratch _ .full (L4 ++ R4) l_f3 vL3 rfl (by omega)
      (get8_append_lo hL4 hl_f3) (by omega)
  buf_pure 1
  -- Load `wR3 = scratch[4 + (r_b3 - 1)]`
  buf_load 2
  · refine rd_u8_val scratch _ .full (L4 ++ R4) (4 + (r_b3 - 1)) wR3 ?_ (by omega)
      (get8_append_hi hL4 hR4 (by omega)) (by omega)
    rw [bv64_zext_u32_01, bv64_sub_ofNat_le scratch (by split <;> omega)]
    congr 2
    by_cases h : wR2.toNat < wL2.toNat <;> simp [c_b2, r_b3, h] <;> omega
  -- Load `wL3 = scratch[l_b3 - 1]`
  buf_load 2
  · refine rd_u8_val scratch _ .full (L4 ++ R4) (l_b3 - 1) wL3 ?_ (by omega)
      (get8_append_lo hL4 (by omega)) (by omega)
    rw [bv64_zext_u32_01, Bool.not_not, bv64_sub_ofNat_le scratch (by split <;> omega)]
    congr 2
    by_cases h : wR2.toNat < wL2.toNat <;> simp [c_b2, l_b3, h] <;> omega
  -- Step remaining pure ops up to the 4 consecutive `dst` stores
  buf_pure
  buf_store 1
  · exact wr_u8_val dst _ _ [d0, d1, d2, d0_3, d0_4, d0_5, d6, d7] 2 d2 rfl (by simp) rfl (by simp)
  buf_store 1
  · rw [u8_select_hi_bool_trunc8]
    exact wr_u8_val dst _ _ [d0, d1, d2, d0_3, d0_4, d5, d6, d7] 5 d5 rfl (by simp) rfl (by simp)
  buf_pure
  -- Coalesced `.w16` store of `(d3, d4)` to `dst[3..4]`
  buf_store 1
  · rw [u8_zext32_ult, bv_u8_ite_zext32_trunc8, u8_select_hi_zext32_trunc8]
    exact wr_u16_pair_at3 dst d0 d1 d2 d0_3 d0_4 d5 d6 d7 d3 d4
  -- Guard 1 (`b.ne 0x274`): `l_f4 == l_b4` (always false!)
  simp only [evalPromotedOps, evalPromotedTerm, envGet, envGetList, List.map, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.asBool]
  have hGuard1 :
      ((if (BitVec.zeroExtend 32 vR3).ult (BitVec.zeroExtend 32 vL3) = true then
          scratch + BitVec.ofNat 64 l_f3
        else scratch + BitVec.ofNat 64 l_f3 + 1#64) !=
        evalSbb W.w64 (scratch + BitVec.ofNat 64 (l_b2 - 1))
          (BitVec.zeroExtend 64 (if (!c_b2) = true then 0#32 else 1#32))
          ((BitVec.zeroExtend 32 wR3).ult (BitVec.zeroExtend 32 wL3)) + 1#64) = false := by
    rw [u8_zext32_ult, u8_zext32_ult, bv64_add_ofNat_ofNat, bv64_ite_add, evalSbb_w64,
      bv64_zext_u32_01, Bool.not_not,
      bv64_sub_sub_add1_ofNat_le scratch (by split <;> split <;> omega)]
    have hLhs : (if decide (vR3.toNat < vL3.toNat) = true then l_f3 else l_f3 + 1) = l_f4 := rfl
    have hRhs : l_b2 - 1 + 1 - (if c_b2 = true then 1 else 0) -
        (if decide (wR3.toNat < wL3.toNat) = true then 1 else 0) = l_b4 := by
      dsimp only [l_b4, l_b3, c_b3]
      by_cases h1 : wR2.toNat < wL2.toNat <;> by_cases h2 : wR3.toNat < wL3.toNat <;>
        simp [c_b2, h1, h2] <;> omega
    rw [hLhs, hRhs, hEqL, bne_self_eq_false]
  rw [hGuard1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine BufFuncMReaches.ret ?_
  dsimp only
  -- Block 3: Guard 2 (`b.ne 0x274`: `r_f4 == r_b4`) -> Block 4 (`ret`)
  buf_enter
  buf_pure
  have hGuard2 :
      ((if (BitVec.zeroExtend 32 vL3).ule (BitVec.zeroExtend 32 vR3) = true then
          scratch + BitVec.ofNat 64 (4 + r_f3)
        else scratch + BitVec.ofNat 64 (4 + r_f3) + 1#64) !=
        (scratch + BitVec.ofNat 64 (4 + (r_b2 - 1)) -
          BitVec.zeroExtend 64 (if (!!c_b2) = true then 0#32 else 1#32) -
          BitVec.zeroExtend 64 (if (BitVec.zeroExtend 32 wR3).ult (BitVec.zeroExtend 32 wL3) = true then 0#32 else 1#32)) +
        1#64) = false := by
    rw [u8_zext32_ule, u8_zext32_ult, bv64_add_ofNat_ofNat, bv64_ite_add,
      bv64_zext_u32_01, bv64_zext_u32_01, Bool.not_not,
      bv64_sub_sub_add1_ofNat_le scratch (by split <;> split <;> omega)]
    have hLhs : (if (!decide (vR3.toNat < vL3.toNat)) = true then 4 + r_f3 else 4 + r_f3 + 1) =
        4 + r_f4 := by
      dsimp only [r_f4, c_f3]
      by_cases h : vR3.toNat < vL3.toNat <;> simp [h] <;> omega
    have hRhs : 4 + (r_b2 - 1) + 1 - (if (!c_b2) = true then 1 else 0) -
        (if (!decide (wR3.toNat < wL3.toNat)) = true then 1 else 0) = 4 + r_b4 := by
      dsimp only [r_b4, r_b3, c_b3]
      by_cases h1 : wR2.toNat < wL2.toNat <;> by_cases h2 : wR3.toNat < wL3.toNat <;>
        simp [c_b2, h1, h2] <;> omega
    rw [hLhs, hRhs, hEqR, bne_self_eq_false]
  rw [hGuard2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  buf_enter
  buf_ret
  refine ⟨⟨[], rfl⟩, ?_⟩
  simp [hMergeEq]

private theorem sort8StableU8_blk1
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dq : Dfrac) (src dst scratch : BitVec 64)
    (xs : List (BitVec 8)) (hXsLen : xs.length = 8)
    (a4 a5 a6 a7 : BitVec 8)
    (hXsHi : ∀ i (hi : i < 4), xs[4 + i]'(by omega) = get4 a4 a5 a6 a7 i)
    (s0 s1 s2 s3 : BitVec 8)
    (hL_sorted : SortedByKey BitVec.toNat [s0, s1, s2, s3])
    (d0_0 d0_1 d0_2 d0_3 d0_4 d0_5 d0_6 d0_7 sc4 sc5 sc6 sc7 : BitVec 8) :
    let b45 : Bool := decide (a5.toNat < a4.toNat)
    let j_hi45 : Nat := if !b45 then 1 else 0
    let j_lo45 : Nat := if b45 then 1 else 0
    let b67 : Bool := decide (a7.toNat < a6.toNat)
    let j_hi67 : Nat := if !b67 then 3 else 2
    let j_lo67 : Nat := if b67 then 3 else 2
    let q0 := get4 a4 a5 a6 a7 j_lo45
    let q1 := get4 a4 a5 a6 a7 j_hi45
    let q2 := get4 a4 a5 a6 a7 j_lo67
    let q3 := get4 a4 a5 a6 a7 j_hi67
    let b2_hi : Bool := decide (q3.toNat < q1.toNat)
    let j_x4 := if b2_hi then j_lo67 else j_hi45
    let R := sort4Net BitVec.toNat a4 a5 a6 a7
    let ys := stableMerge BitVec.toNat [s0, s1, s2, s3] R
    BufReaches (promoteFn sort8StableU8_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = [.init src dq xs,
              .init dst .full ys,
              .init scratch .full ([s0, s1, s2, s3] ++ R)])
      1
      [.int .w64 (src + 4#64), .int .w64 dst, .int .w64 scratch,
       .int .w64 (BitVec.zeroExtend 64 q1),
       .int .w64 (BitVec.zeroExtend 64 q3),
       .int .w64 (BitVec.zeroExtend 64 q2),
       .int .w64 (BitVec.ofNat 64 j_x4),
       .int .w64 (scratch + 3#64),
       .int .w64 (BitVec.zeroExtend 64 s3),
       .int .w64 (BitVec.zeroExtend 64 s0),
       .int .w64 (scratch + 1#64),
       .int .w64 (BitVec.ofNat 64 j_lo67),
       .int .w64 (BitVec.ofNat 64 j_hi45),
       .int .w64 (src + BitVec.ofNat 64 (4 + j_hi45)),
       .int .w64 (BitVec.ofNat 64 j_lo45),
       .int .w64 (BitVec.ofNat 64 j_hi67),
       .int .w64 (src + BitVec.ofNat 64 (4 + j_hi67)),
       .int .w64 (BitVec.zeroExtend 64 q0),
       .bool (!b2_hi)]
      []
      [.init src dq xs,
       .init dst .full [d0_0, d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d0_7],
       .init scratch .full [s0, s1, s2, s3, sc4, sc5, sc6, sc7]] := by
  intro b45 j_hi45 j_lo45 b67 j_hi67 j_lo67 q0 q1 q2 q3 b2_hi j_x4 R ys
  let b2_lo : Bool := decide (q2.toNat < q0.toNat)
  let t0 := if b2_lo then q2 else q0
  let t3 := if b2_hi then q1 else q3
  let j_m1 := if b2_lo then j_lo45 else j_x4
  let j_x8 := if b2_lo then j_hi45 else j_lo67
  let j_m2 := if b2_hi then j_hi67 else j_x8
  let n1 := get4 a4 a5 a6 a7 j_m1
  let n2 := get4 a4 a5 a6 a7 j_m2
  let b2_mid : Bool := decide (n2.toNat < n1.toNat)
  let t1 := if b2_mid then n2 else n1
  let t2 := if b2_mid then n1 else n2
  have hj_lo45_lt : j_lo45 < 4 := by dsimp [j_lo45]; split <;> omega
  have hj_hi45_lt : j_hi45 < 4 := by dsimp [j_hi45]; split <;> omega
  have hj_lo67_lt : j_lo67 < 4 := by dsimp [j_lo67]; split <;> omega
  have hj_hi67_lt : j_hi67 < 4 := by dsimp [j_hi67]; split <;> omega
  have hj_x4_lt : j_x4 < 4 := by dsimp [j_x4]; split <;> assumption
  have hj_m1_lt : j_m1 < 4 := by dsimp [j_m1]; split <;> assumption
  have hj_x8_lt : j_x8 < 4 := by dsimp [j_x8]; split <;> assumption
  have hj_m2_lt : j_m2 < 4 := by dsimp [j_m2]; split <;> assumption
  buf_enter
  buf_pure 19
  -- Load `n1 = xs[4 + j_m1]`
  buf_load 0
  · refine rd_u8_val src _ dq xs (4 + j_m1) n1 ?_ (by omega) (hXsHi j_m1 hj_m1_lt) (by omega)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, bv64_ite_ofNat, bv64_add_ofNat_ofNat,
      b2_lo, j_m1]
  buf_pure 1
  -- Load `n2 = xs[4 + j_m2]`
  buf_load 0
  · refine rd_u8_val src _ dq xs (4 + j_m2) n2 ?_ (by omega) (hXsHi j_m2 hj_m2_lt) (by omega)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, bv64_ite_ofNat, bv64_add_ofNat_ofNat,
      b2_hi, b2_lo, j_x8, j_m2]
  buf_pure 3
  -- Store `scratch[4] := t0`
  buf_store 2
  · have hVal : BitVec.truncate 8
        (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
            (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
          BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
        else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = t0 := by
      simp only [bv_u8_trunc32_zext64, u8_zext32_ult, bv_u8_ite_zext32_trunc8]
      rfl
    rw [hVal]
    exact wr_u8_val scratch _ _ [s0, s1, s2, s3, t0, sc5, sc6, sc7] 4 t0 (by simp) (by simp) rfl (by simp)
  buf_pure 8
  -- Load `t1`
  buf_load 0
  · refine rd_u8_val src _ dq xs (4 + if b2_mid then j_m2 else j_m1) t1 ?_
      (by have : (if b2_mid then j_m2 else j_m1) < 4 := by split <;> assumption
          omega)
      (by
        rw [hXsHi _ (by split <;> assumption)]
        dsimp only [t1, n1, n2]; split <;> rfl)
      (by omega)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, bv64_ite_ofNat, bv64_ite_add,
      bv64_add_ofNat_ofNat, nat_ite_add, b2_hi, b2_lo, b2_mid, j_x8, j_m1, j_m2]
  buf_pure 12
  -- Store `scratch[5] := t1`
  buf_store 2
  · exact wr_u8_val scratch _ _ [s0, s1, s2, s3, t0, t1, sc6, sc7] 5 t1 rfl (by simp) rfl (by simp)
  -- Load `t2`
  buf_load 0
  · refine rd_u8_val src _ dq xs (4 + if b2_mid then j_m1 else j_m2) t2 ?_
      (by have : (if b2_mid then j_m1 else j_m2) < 4 := by split <;> assumption
          omega)
      (by
        rw [hXsHi _ (by split <;> assumption)]
        dsimp only [t2, n1, n2]; split <;> rfl)
      (by omega)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, bv64_ite_ofNat, bv64_ite_add,
      bv64_add_ofNat_ofNat, nat_ite_add, b2_hi, b2_lo, b2_mid, j_x8, j_m1, j_m2]
  -- Forward merge step 0: `c_f0 := decide (t0.toNat < s0.toNat)`
  let c_f0 : Bool := decide (t0.toNat < s0.toNat)
  let r_f1 : Nat := if c_f0 then 1 else 0
  let l_f1 : Nat := if c_f0 then 0 else 1
  let d0 : BitVec 8 := if c_f0 then t0 else s0
  let vR1 : BitVec 8 := get4 t0 t1 t2 t3 r_f1
  let vL1 : BitVec 8 := get4 s0 s1 s2 s3 l_f1
  buf_pure 2
  -- Load `vR1 = scratch[4 + r_f1]`
  buf_load 2
  · refine rd_u8_val scratch _ .full [s0, s1, s2, s3, t0, t1, sc6, sc7] (4 + r_f1) vR1 ?_
      (by dsimp [r_f1]; split <;> simp)
      (by dsimp [vR1, r_f1, get4]; split <;> rfl)
      (by simp)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, b2_lo, t0, c_f0, r_f1]
    by_cases h1 : q2.toNat < q0.toNat <;> simp only [h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · by_cases h2 : q2.toNat < s0.toNat <;> simp [h2, u8_zext32_ule]
    · by_cases h2 : q0.toNat < s0.toNat <;> simp [h2, u8_zext32_ule]
  buf_pure 2
  -- Store `scratch[6] := t2`
  buf_store 2
  · exact wr_u8_val scratch _ _ [s0, s1, s2, s3, t0, t1, t2, sc7] 6 t2 rfl (by simp) rfl (by simp)
  buf_pure 2
  -- Load `vL1 = scratch[l_f1]`
  buf_load 2
  · refine rd_u8_val scratch _ .full [s0, s1, s2, s3, t0, t1, t2, sc7] l_f1 vL1 ?_
      (by dsimp [l_f1]; split <;> simp)
      (by dsimp [vL1, l_f1, get4]; split <;> rfl)
      (by simp)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, b2_lo, t0, c_f0, l_f1]
    by_cases h1 : q2.toNat < q0.toNat <;> simp only [h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · by_cases h2 : q2.toNat < s0.toNat <;> simp [h2, u8_zext32_ult]
    · by_cases h2 : q0.toNat < s0.toNat <;> simp [h2, u8_zext32_ult]
  -- Load `t3`
  buf_load 0
  · refine rd_u8_val src _ dq xs (4 + if b2_hi then j_hi45 else j_hi67) t3 ?_
      (by have : (if b2_hi then j_hi45 else j_hi67) < 4 := by split <;> assumption
          omega)
      (by
        rw [hXsHi _ (by split <;> assumption)]
        dsimp only [t3, q1, q3]; split <;> rfl)
      (by omega)
    simp only [bv64_ite_add, nat_ite_add, Bool.not_not, b2_hi]
  buf_pure 5
  -- Store `scratch[7] := t3`
  buf_store 2
  · exact wr_u8_val scratch _ _ [s0, s1, s2, s3, t0, t1, t2, t3] 7 t3 rfl (by simp) rfl (by simp)
  buf_pure 1
  -- Store `dst[0] := d0`
  buf_store 1
  · have hVal : BitVec.truncate 8
        (if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
              (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
            BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
          else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)).ult
          (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)) = true then
          if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
              (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
            BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
          else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)
        else BitVec.truncate 32 (BitVec.zeroExtend 64 s0)) = d0 := by
      simp only [bv_u8_trunc32_zext64, u8_zext32_ult, b2_lo, t0, c_f0, d0]
      by_cases h1 : q2.toNat < q0.toNat <;> simp only [h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      · rw [u8_zext32_ult, bv_u8_ite_zext32_trunc8]
      · rw [u8_zext32_ult, bv_u8_ite_zext32_trunc8]
    rw [hVal]
    exact wr_u8_val dst _ _ [d0, d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d0_7] 0 d0 (by simp) (by simp) rfl (by simp)
  -- Backward step 0: `c_b0 := decide (t3.toNat < s3.toNat)`
  let L4 : List (BitVec 8) := [s0, s1, s2, s3]
  let R4 : List (BitVec 8) := [t0, t1, t2, t3]
  let c_b0 : Bool := decide (t3.toNat < s3.toNat)
  let d7 : BitVec 8 := if c_b0 then s3 else t3
  let l_b1 : Nat := if c_b0 then 3 else 4
  let r_b1 : Nat := if c_b0 then 4 else 3
  let wR1 : BitVec 8 := R4[r_b1 - 1]'(by dsimp [R4, r_b1]; split <;> simp)
  let wL1 : BitVec 8 := L4[l_b1 - 1]'(by dsimp [L4, l_b1]; split <;> simp)
  -- Forward step 1: `c_f1 := decide (vR1.toNat < vL1.toNat)`
  let c_f1 : Bool := decide (vR1.toNat < vL1.toNat)
  let d1 : BitVec 8 := if c_f1 then vR1 else vL1
  let l_f2 : Nat := if c_f1 then l_f1 else l_f1 + 1
  let r_f2 : Nat := if c_f1 then r_f1 + 1 else r_f1
  buf_pure 20
  -- Store `dst[7] := d7`
  buf_store 1
  · have hVal : BitVec.truncate 8
        (if (BitVec.truncate 32 (BitVec.zeroExtend 64 s3)).ult
            (BitVec.zeroExtend 32 t3) = true then
          BitVec.zeroExtend 32 t3
        else BitVec.truncate 32 (BitVec.zeroExtend 64 s3)) = d7 := by
      rw [bv_u8_trunc32_zext64, u8_select_hi_zext32_trunc8]
    rw [hVal]
    exact wr_u8_val dst _ _ [d0, d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d7] 7 d7 rfl (by simp) rfl (by simp)
  buf_pure 2
  -- Load `wR1 = scratch[4 + (r_b1 - 1)]`
  buf_load 2
  · refine rd_u8_val scratch _ .full [s0, s1, s2, s3, t0, t1, t2, t3] (4 + (r_b1 - 1)) wR1 ?_
      (by dsimp [r_b1]; split <;> simp)
      (by exact get8_hi s0 s1 s2 s3 t0 t1 t2 t3 (by dsimp [r_b1]; split <;> omega))
      (by simp)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, bv64_zext_u32_01, r_b1, c_b0]
    by_cases h : t3.toNat < s3.toNat
    · simp [h]
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact bv64_sub_ofNat_le scratch (a := 7) (b := 1) (by omega)
  -- Load `wL1 = scratch[l_b1 - 1]`
  buf_load 2
  · refine rd_u8_val scratch _ .full [s0, s1, s2, s3, t0, t1, t2, t3] (l_b1 - 1) wL1 ?_
      (by dsimp [l_b1]; split <;> simp)
      (by exact get8_lo s0 s1 s2 s3 t0 t1 t2 t3 (by dsimp [l_b1]; split <;> omega))
      (by simp)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ule, bv64_zext_u32_01, Bool.not_not, l_b1, c_b0]
    by_cases h : t3.toNat < s3.toNat
    · simp only [h, decide_true, ↓reduceIte]
      exact bv64_sub_ofNat_le scratch (a := 3) (b := 1) (by omega)
    · simp [h]
  buf_pure 11
  -- Store `dst[1] := d1`
  buf_store 1
  · have hVal : BitVec.truncate 8
        (if (BitVec.zeroExtend 32 vR1).ult (BitVec.zeroExtend 32 vL1) = true then
          BitVec.zeroExtend 32 vR1
        else BitVec.zeroExtend 32 vL1) = d1 := by
      rw [u8_zext32_ult, bv_u8_ite_zext32_trunc8]
    rw [hVal]
    exact wr_u8_val dst _ _ [d0, d1, d0_2, d0_3, d0_4, d0_5, d0_6, d7] 1 d1 rfl (by simp) rfl (by simp)
  buf_pure 18
  -- Forward step 2 loads (`vR2`, `vL2`) and Backward step 1 (`c_b1`, `wL2`, `wR2`, `d6`)
  have hl_f2_lt : l_f2 < 4 := by dsimp [l_f2, l_f1]; split <;> split <;> omega
  have hr_f2_lt : r_f2 < 4 := by dsimp [r_f2, r_f1]; split <;> split <;> omega
  let vR2 : BitVec 8 := R4[r_f2]'(by change r_f2 < 4; omega)
  let vL2 : BitVec 8 := L4[l_f2]'(by change l_f2 < 4; omega)
  let c_b1 : Bool := decide (wR1.toNat < wL1.toNat)
  let d6 : BitVec 8 := if c_b1 then wL1 else wR1
  let l_b2 : Nat := if c_b1 then l_b1 - 1 else l_b1
  let r_b2 : Nat := if c_b1 then r_b1 else r_b1 - 1
  have hl_b2_pos : 0 < l_b2 := by dsimp [l_b2, l_b1]; split <;> split <;> omega
  have hr_b2_pos : 0 < r_b2 := by dsimp [r_b2, r_b1]; split <;> split <;> omega
  have hl_b2_le : l_b2 ≤ 4 := by dsimp [l_b2, l_b1]; split <;> split <;> omega
  have hr_b2_le : r_b2 ≤ 4 := by dsimp [r_b2, r_b1]; split <;> split <;> omega
  let wL2 : BitVec 8 := L4[l_b2 - 1]'(by change l_b2 - 1 < 4; omega)
  let wR2 : BitVec 8 := R4[r_b2 - 1]'(by change r_b2 - 1 < 4; omega)
  have hRf1_eq : (if (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)).ule
        (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
            (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
          BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
        else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
      scratch + 4#64 else scratch + 5#64) = scratch + BitVec.ofNat 64 (4 + r_f1) := by
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, b2_lo, t0, c_f0, r_f1]
    by_cases h1 : q2.toNat < q0.toNat <;> simp only [h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · by_cases h2 : q2.toNat < s0.toNat <;> simp [h2, u8_zext32_ule]
    · by_cases h2 : q0.toNat < s0.toNat <;> simp [h2, u8_zext32_ule]
  have hLf1_eq : (if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
            (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
          BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
        else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)).ult
        (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)) = true then
      scratch else scratch + 1#64) = scratch + BitVec.ofNat 64 l_f1 := by
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, b2_lo, t0, c_f0, l_f1]
    by_cases h1 : q2.toNat < q0.toNat <;> simp only [h1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · by_cases h2 : q2.toNat < s0.toNat <;> simp [h2, u8_zext32_ult]
    · by_cases h2 : q0.toNat < s0.toNat <;> simp [h2, u8_zext32_ult]
  -- Load `vR2 = scratch[4 + r_f2]`
  buf_load 2
  · refine rd_u8_val scratch _ .full [s0, s1, s2, s3, t0, t1, t2, t3] (4 + r_f2) vR2 ?_
      (by simp; omega)
      (by exact get8_hi s0 s1 s2 s3 t0 t1 t2 t3 hr_f2_lt)
      (by simp)
    simp only [hRf1_eq, u8_zext32_ule, bv64_add_ofNat_ofNat, bv64_ite_add, r_f2, c_f1]
    by_cases h : vR1.toNat < vL1.toNat <;> simp [h, Nat.add_assoc]
  buf_pure 2
  -- Load `vL2 = scratch[l_f2]`
  buf_load 2
  · refine rd_u8_val scratch _ .full [s0, s1, s2, s3, t0, t1, t2, t3] l_f2 vL2 ?_
      (by simp; omega)
      (by exact get8_lo s0 s1 s2 s3 t0 t1 t2 t3 hl_f2_lt)
      (by simp)
    simp only [hLf1_eq, u8_zext32_ult, bv64_add_ofNat_ofNat, bv64_ite_add, l_f2, c_f1]
  buf_pure 3
  -- Load `wL2 = scratch[l_b2 - 1]`
  buf_load 2
  · refine rd_u8_val scratch _ .full [s0, s1, s2, s3, t0, t1, t2, t3] (l_b2 - 1) wL2 ?_
      (by simp; omega)
      (by exact get8_lo s0 s1 s2 s3 t0 t1 t2 t3 (by omega))
      (by simp)
    rw [evalSbb_w64]
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, u8_zext32_ule, bv64_zext_u32_01, Bool.not_not]
    rw [bv64_sub_sub_ofNat_le scratch (by split <;> split <;> omega)]
    congr 2; dsimp only [l_b2, l_b1, c_b1, c_b0]; split <;> split <;> omega
  buf_pure 5
  -- Load `wR2 = scratch[4 + (r_b2 - 1)]`
  buf_load 2
  · refine rd_u8_val scratch _ .full [s0, s1, s2, s3, t0, t1, t2, t3] (4 + (r_b2 - 1)) wR2 ?_
      (by simp; omega)
      (by exact get8_hi s0 s1 s2 s3 t0 t1 t2 t3 (by omega))
      (by simp)
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, bv64_zext_u32_01]
    rw [bv64_sub_sub_ofNat_le scratch (by split <;> split <;> omega)]
    congr 2
    dsimp only [r_b2, r_b1, c_b1, c_b0]
    by_cases h1 : t3.toNat < s3.toNat <;> by_cases h2 : wR1.toNat < wL1.toNat <;> simp [h1, h2]
  buf_pure 7
  -- Store `dst[6] := d6`
  buf_store 1
  · have hVal : BitVec.truncate 8
        (if (BitVec.zeroExtend 32 wL1).ult (BitVec.zeroExtend 32 wR1) = true then
          BitVec.zeroExtend 32 wR1
        else BitVec.zeroExtend 32 wL1) = d6 := by
      exact u8_select_hi_zext32_trunc8 wR1 wL1
    rw [hVal]
    exact wr_u8_val dst _ _ [d0, d1, d0_2, d0_3, d0_4, d0_5, d6, d7] 6 d6 rfl (by simp) rfl (by simp)
  buf_pure 12
  buf_br
  -- Connect `L4`, `R4` to `sort4Net` and invoke `sort8StableU8_blk2`
  have hReq : R4 = R := by
    change sort4NetIdx BitVec.toNat a4 a5 a6 a7 = sort4Net BitVec.toNat a4 a5 a6 a7
    exact sort4NetIdx_eq_sort4Net a4 a5 a6 a7
  have hR_sorted : SortedByKey BitVec.toNat R4 := by
    rw [hReq]
    exact (StableSortedByKey.of_sort4Net (key := BitVec.toNat) a4 a5 a6 a7).2.1
  let c_f2 : Bool := decide (vR2.toNat < vL2.toNat)
  let d2 : BitVec 8 := if c_f2 then vR2 else vL2
  let l_f3 : Nat := if c_f2 then l_f2 else l_f2 + 1
  let r_f3 : Nat := if c_f2 then r_f2 + 1 else r_f2
  have hl_f3 : l_f3 < 4 := by dsimp [l_f3, l_f2, l_f1]; split <;> split <;> split <;> omega
  have hr_f3 : r_f3 < 4 := by dsimp [r_f3, r_f2, r_f1]; split <;> split <;> split <;> omega
  have hl_b2_lo : 2 ≤ l_b2 := by dsimp [l_b2, l_b1]; split <;> split <;> omega
  have hr_b2_lo : 2 ≤ r_b2 := by dsimp [r_b2, r_b1]; split <;> split <;> omega
  have hFwd1 : fwdMerge BitVec.toNat L4 R4 1 = (l_f1, r_f1, [d0]) := by
    simpa [L4, R4, c_f0, l_f1, r_f1, d0] using
      fwdMerge_step_u8 L4 R4 0 0 0 [] rfl (by simp [L4]) (by simp [R4])
  have hFwd2 : fwdMerge BitVec.toNat L4 R4 2 = (l_f2, r_f2, [d0, d1]) := by
    have hL1 : L4[l_f1]'(by dsimp [L4, l_f1]; split <;> simp) = vL1 := by
      dsimp [L4, vL1, l_f1, get4]; split <;> rfl
    have hR1 : R4[r_f1]'(by dsimp [R4, r_f1]; split <;> simp) = vR1 := by
      dsimp [R4, vR1, r_f1, get4]; split <;> rfl
    have h := fwdMerge_step_u8 L4 R4 1 l_f1 r_f1 [d0] hFwd1
      (by dsimp [L4, l_f1]; split <;> simp) (by dsimp [R4, r_f1]; split <;> simp)
    simpa only [hL1, hR1, c_f1, l_f2, r_f2, d1, List.cons_append, List.nil_append] using h
  have hFwd3 : fwdMerge BitVec.toNat L4 R4 3 = (l_f3, r_f3, [d0, d1, d2]) := by
    have h := fwdMerge_step_u8 L4 R4 2 l_f2 r_f2 [d0, d1] hFwd2
      (by simp [L4]; omega) (by simp [R4]; omega)
    simpa only [vL2, vR2, c_f2, l_f3, r_f3, d2, List.cons_append, List.nil_append] using h
  have hBwd1 : bwdMerge BitVec.toNat L4 R4 1 = (l_b1, r_b1, [d7]) := by
    simpa [L4, R4, c_b0, l_b1, r_b1, d7] using
      bwdMerge_step_u8 L4 R4 0 4 4 [] rfl (by omega) (by omega) (by simp [L4]) (by simp [R4])
  have hBwd2 : bwdMerge BitVec.toNat L4 R4 2 = (l_b2, r_b2, [d6, d7]) := by
    have h := bwdMerge_step_u8 L4 R4 1 l_b1 r_b1 [d7] hBwd1
      (by dsimp [l_b1]; split <;> omega) (by dsimp [r_b1]; split <;> omega)
      (by dsimp [L4, l_b1]; split <;> simp) (by dsimp [R4, r_b1]; split <;> simp)
    simpa only [wL1, wR1, c_b1, l_b2, r_b2, d6] using h
  have hMem :
      (BufCell.init src dq xs ::
        ([BufCell.init dst Dfrac.full [d0, d1, d0_2, d0_3, d0_4, d0_5, d6, d7]] ++
          [BufCell.init scratch Dfrac.full [s0, s1, s2, s3, t0, t1, t2, t3]])) =
      [.init src dq xs,
       .init dst .full [d0, d1, d0_2, d0_3, d0_4, d0_5, d6, d7],
       .init scratch .full (L4 ++ R4)] := rfl
  have hArgRb2 :
      scratch + 7#64 -
          BitVec.zeroExtend 64
            (if (BitVec.zeroExtend 32 t3).ult (BitVec.truncate 32 (BitVec.zeroExtend 64 s3)) = true then 0#32
            else 1#32) -
        BitVec.zeroExtend 64 (if (BitVec.zeroExtend 32 wR1).ult (BitVec.zeroExtend 32 wL1) = true then 0#32 else 1#32) =
      scratch + BitVec.ofNat 64 (4 + (r_b2 - 1)) := by
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, bv64_zext_u32_01]
    rw [bv64_sub_sub_ofNat_le scratch (by split <;> split <;> omega)]
    congr 2
    dsimp only [r_b2, r_b1, c_b1, c_b0]
    by_cases h1 : t3.toNat < s3.toNat <;> by_cases h2 : wR1.toNat < wL1.toNat <;> simp [h1, h2]
  have hArgLb2 :
      evalSbb W.w64 (scratch + 3#64)
        (BitVec.zeroExtend 64
          (if (BitVec.truncate 32 (BitVec.zeroExtend 64 s3)).ule (BitVec.zeroExtend 32 t3) = true then 0#32 else 1#32))
        ((BitVec.zeroExtend 32 wR1).ult (BitVec.zeroExtend 32 wL1)) =
      scratch + BitVec.ofNat 64 (l_b2 - 1) := by
    rw [evalSbb_w64]
    simp only [bv_u8_trunc32_zext64, u8_zext32_ult, u8_zext32_ule, bv64_zext_u32_01, Bool.not_not]
    rw [bv64_sub_sub_ofNat_le scratch (by split <;> split <;> omega)]
    congr 2; dsimp only [l_b2, l_b1, c_b1, c_b0]; split <;> split <;> omega
  have hArgLf3 :
      (if (BitVec.zeroExtend 32 vR2).ult (BitVec.zeroExtend 32 vL2) = true then
        if (BitVec.zeroExtend 32 vR1).ult (BitVec.zeroExtend 32 vL1) = true then
          if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
                (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
              BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
            else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)).ult
            (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)) = true then
            scratch else scratch + 1#64
        else
          (if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
                (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
              BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
            else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)).ult
            (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)) = true then
            scratch else scratch + 1#64) + 1#64
      else
        (if (BitVec.zeroExtend 32 vR1).ult (BitVec.zeroExtend 32 vL1) = true then
          if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
                (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
              BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
            else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)).ult
            (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)) = true then
            scratch else scratch + 1#64
        else
          (if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
                (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
              BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
            else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)).ult
            (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)) = true then
            scratch else scratch + 1#64) + 1#64) + 1#64) =
      scratch + BitVec.ofNat 64 l_f3 := by
    simp only [hLf1_eq, u8_zext32_ult, bv64_add_ofNat_ofNat, bv64_ite_add, l_f3, l_f2, c_f2, c_f1]
  have hArgRf3 :
      (if (BitVec.zeroExtend 32 vL2).ule (BitVec.zeroExtend 32 vR2) = true then
        if (BitVec.zeroExtend 32 vL1).ule (BitVec.zeroExtend 32 vR1) = true then
          if (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)).ule
              (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
                  (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
                BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
              else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
            scratch + 4#64 else scratch + 5#64
        else
          (if (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)).ule
              (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
                  (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
                BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
              else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
            scratch + 4#64 else scratch + 5#64) + 1#64
      else
        (if (BitVec.zeroExtend 32 vL1).ule (BitVec.zeroExtend 32 vR1) = true then
          if (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)).ule
              (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
                  (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
                BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
              else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
            scratch + 4#64 else scratch + 5#64
        else
          (if (BitVec.truncate 32 (BitVec.zeroExtend 64 s0)).ule
              (if (BitVec.truncate 32 (BitVec.zeroExtend 64 q2)).ult
                  (BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
                BitVec.truncate 32 (BitVec.zeroExtend 64 q2)
              else BitVec.truncate 32 (BitVec.zeroExtend 64 q0)) = true then
            scratch + 4#64 else scratch + 5#64) + 1#64) + 1#64) =
      scratch + BitVec.ofNat 64 (4 + r_f3) := by
    simp only [hRf1_eq, u8_zext32_ule, bv64_add_ofNat_ofNat, bv64_ite_add, r_f3, r_f2, c_f2, c_f1]
    congr 2
    by_cases h1 : vR1.toNat < vL1.toNat <;> by_cases h2 : vR2.toNat < vL2.toNat <;> simp [h1, h2] <;> omega
  have hArgD2 :
      BitVec.zeroExtend 64
        (if (BitVec.zeroExtend 32 vR2).ult (BitVec.zeroExtend 32 vL2) = true then
          BitVec.zeroExtend 32 vR2 else BitVec.zeroExtend 32 vL2) =
      BitVec.zeroExtend 64 d2 := by
    rw [u8_zext32_ult, bv_u8_ite_zext64_zext32]
  rw [hMem, hArgRb2, hArgLb2, hArgLf3, hArgRf3, hArgD2, u8_zext32_ule, u8_zext32_beq]
  dsimp only [ys]
  rw [← hReq]
  exact sort8StableU8_blk2 symAddr ab dq src dst scratch xs L4 R4 rfl rfl hL_sorted hR_sorted
    d0 d1 d2 d0_2 d0_3 d0_4 d0_5 d6 d7 l_f3 r_f3 l_b2 r_b2 hl_f3 hr_f3 hl_b2_lo hr_b2_lo
    hl_b2_le hr_b2_le hFwd3 hBwd2

private theorem sort8StableU8_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dq : Dfrac) (src dst scratch : BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8)
    (dstBs scBs : List (BitVec 8))
    (hDstLen : dstBs.length = 8) (hScLen : scBs.length = 8) :
    let L := sort4Net BitVec.toNat a0 a1 a2 a3
    let R := sort4Net BitVec.toNat a4 a5 a6 a7
    let ys := stableMerge BitVec.toNat L R
    BufReaches (promoteFn sort8StableU8_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = [.init src dq [a0, a1, a2, a3, a4, a5, a6, a7],
              .init dst .full ys,
              .init scratch .full (L ++ R)])
      sort8StableU8_l2.entry
      [.int .w64 src, .int .w64 dst, .int .w64 scratch]
      (initRegs Mem2RegPlan.empty)
      [.init src dq [a0, a1, a2, a3, a4, a5, a6, a7],
       .init dst .full dstBs,
       .init scratch .full scBs] := by
  intro L R ys
  rcases dstBs with _ | ⟨d0_0, _ | ⟨d0_1, _ | ⟨d0_2, _ | ⟨d0_3, _ | ⟨d0_4, _ | ⟨d0_5, _ | ⟨d0_6, _ | ⟨d0_7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hDstLen)
  rcases scBs with _ | ⟨sc0, _ | ⟨sc1, _ | ⟨sc2, _ | ⟨sc3, _ | ⟨sc4, _ | ⟨sc5, _ | ⟨sc6, _ | ⟨sc7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hScLen)
  buf_enter
  -- Stage 1: `sort4_stable(src[0..4])` -> `scratch[0..4]`
  buf_pure 2
  buf_load 0
  · exact rd_u8_val src _ dq _ 0 a0 (by simp) (by simp) rfl (by simp)
  buf_pure 2
  buf_load 0
  · exact rd_u8_val src _ dq _ 3 a3 rfl (by simp) rfl (by simp)
  buf_pure 2
  buf_load 0
  · exact rd_u8_val src _ dq _ 1 a1 rfl (by simp) rfl (by simp)
  buf_pure 2
  buf_load 0
  · exact rd_u8_val src _ dq _ 2 a2 rfl (by simp) rfl (by simp)
  buf_pure 19
  let b01 : Bool := decide (a1.toNat < a0.toNat)
  let i_hi01 : Nat := if !b01 then 1 else 0
  let i_lo01 : Nat := if b01 then 1 else 0
  let b23 : Bool := decide (a3.toNat < a2.toNat)
  let i_hi23 : Nat := if !b23 then 3 else 2
  let i_lo23 : Nat := if b23 then 3 else 2
  let p0 := get4 a0 a1 a2 a3 i_lo01
  let p1 := get4 a0 a1 a2 a3 i_hi01
  let p2 := get4 a0 a1 a2 a3 i_lo23
  let p3 := get4 a0 a1 a2 a3 i_hi23
  let b_hi : Bool := decide (p3.toNat < p1.toNat)
  let b_lo : Bool := decide (p2.toNat < p0.toNat)
  let s0 := if b_lo then p2 else p0
  let s3 := if b_hi then p1 else p3
  let i_x4 := if b_hi then i_lo23 else i_hi01
  let i_m1 := if b_lo then i_lo01 else i_x4
  let i_x8 := if b_lo then i_hi01 else i_lo23
  let i_m2 := if b_hi then i_hi23 else i_x8
  let m1 := get4 a0 a1 a2 a3 i_m1
  let m2 := get4 a0 a1 a2 a3 i_m2
  let b_mid : Bool := decide (m2.toNat < m1.toNat)
  let s1 := if b_mid then m2 else m1
  let s2 := if b_mid then m1 else m2
  have hi_lo01_lt : i_lo01 < 4 := by dsimp [i_lo01]; split <;> omega
  have hi_hi01_lt : i_hi01 < 4 := by dsimp [i_hi01]; split <;> omega
  have hi_lo23_lt : i_lo23 < 4 := by dsimp [i_lo23]; split <;> omega
  have hi_hi23_lt : i_hi23 < 4 := by dsimp [i_hi23]; split <;> omega
  have hi_x4_lt : i_x4 < 4 := by dsimp [i_x4]; split <;> assumption
  have hi_m1_lt : i_m1 < 4 := by dsimp [i_m1]; split <;> assumption
  have hi_x8_lt : i_x8 < 4 := by dsimp [i_x8]; split <;> assumption
  have hi_m2_lt : i_m2 < 4 := by dsimp [i_m2]; split <;> assumption
  buf_load 0
  · refine rd_u8_val src _ dq _ i_lo01 p0 ?_ (by simp; omega) (get4_lo hi_lo01_lt) (by simp)
    simp only [u8_zext32_ule, i_lo01, b01]
    by_cases h : a1.toNat < a0.toNat <;> simp [h]
  buf_pure 5
  buf_load 0
  · refine rd_u8_val src _ dq _ i_hi01 p1 ?_ (by simp; omega) (get4_lo hi_hi01_lt) (by simp)
    simp only [u8_zext32_ult, i_hi01, b01]
    by_cases h : a1.toNat < a0.toNat <;> simp [h]
  buf_pure 2
  buf_load 0
  · refine rd_u8_val src _ dq _ i_lo23 p2 ?_ (by simp; omega) (get4_lo hi_lo23_lt) (by simp)
    simp only [u8_zext32_ule, i_lo23, b23]
    by_cases h : a3.toNat < a2.toNat <;> simp [h]
  buf_load 0
  · refine rd_u8_val src _ dq _ i_hi23 p3 ?_ (by simp; omega) (get4_lo hi_hi23_lt) (by simp)
    simp only [u8_zext32_ult, i_hi23, b23]
    by_cases h : a3.toNat < a2.toNat <;> simp [h]
  buf_pure 22
  -- Load `m1 = src[i_m1]`
  buf_load 0
  · refine rd_u8_val src _ dq _ i_m1 m1 ?_ (by simp; omega) (get4_lo hi_m1_lt) (by simp)
    simp only [u8_zext32_ult, u8_zext32_ule, bv64_zext_u32_01, bv64_ite_ofNat,
      Bool.not_not, nat_ite_not, b01, b23, b_hi, b_lo, i_hi01, i_lo01, i_lo23, i_x4, i_m1]
  buf_pure 1
  -- Load `m2 = src[i_m2]`
  buf_load 0
  · refine rd_u8_val src _ dq _ i_m2 m2 ?_ (by simp; omega) (get4_lo hi_m2_lt) (by simp)
    simp only [u8_zext32_ult, u8_zext32_ule, bv64_zext_u32_01, bv64_ite_ofNat,
      nat_ite_not, b01, b23, b_hi, b_lo, i_hi01, i_hi23, i_lo23, i_x8, i_m2]
  buf_pure 1
  -- Store `scratch[0] := s0`
  buf_store 2
  · have hVal : BitVec.truncate 8
        (if (BitVec.zeroExtend 32 p2).ult (BitVec.zeroExtend 32 p0) = true then
          BitVec.zeroExtend 32 p2 else BitVec.zeroExtend 32 p0) = s0 := by
      rw [u8_zext32_ult, bv_u8_ite_zext32_trunc8]
    rw [hVal]
    exact wr_u8_val scratch _ _ [s0, sc1, sc2, sc3, sc4, sc5, sc6, sc7] 0 s0 (by simp) (by simp) rfl (by simp)
  -- Compute `b_mid`, load `s1`, store `scratch[1] := s1`, load `s2`, store `scratch[2] := s2`, load `s3`, store `scratch[3] := s3`
  buf_pure 6
  buf_load 0
  · refine rd_u8_val src _ dq _ (if b_mid then i_m2 else i_m1) s1 ?_
      (by have : (if b_mid then i_m2 else i_m1) < 4 := by split <;> assumption
          simp; omega)
      (by
        rw [get4_lo (by split <;> assumption)]
        dsimp only [s1, m1, m2]
        split <;> rfl)
      (by simp)
    simp only [u8_zext32_ult, u8_zext32_ule, bv64_zext_u32_01, bv64_ite_ofNat,
      bv64_ite_add, Bool.not_not, nat_ite_not,
      b01, b23, b_hi, b_lo, b_mid, i_hi01, i_lo01, i_hi23, i_lo23, i_x4, i_m1, i_x8, i_m2]
  buf_pure 4
  buf_store 2
  · exact wr_u8_val scratch _ _ [s0, s1, sc2, sc3, sc4, sc5, sc6, sc7] 1 s1 (by simp) (by simp) rfl (by simp)
  buf_load 0
  · refine rd_u8_val src _ dq _ (if b_mid then i_m1 else i_m2) s2 ?_
      (by have : (if b_mid then i_m1 else i_m2) < 4 := by split <;> assumption
          simp; omega)
      (by
        rw [get4_lo (by split <;> assumption)]
        dsimp only [s2, m1, m2]
        split <;> rfl)
      (by simp)
    simp only [u8_zext32_ult, u8_zext32_ule, bv64_zext_u32_01, bv64_ite_ofNat,
      bv64_ite_add, Bool.not_not, nat_ite_not,
      b01, b23, b_hi, b_lo, b_mid, i_hi01, i_lo01, i_hi23, i_lo23, i_x4, i_m1, i_x8, i_m2]
  buf_pure 2
  buf_store 2
  · exact wr_u8_val scratch _ _ [s0, s1, s2, sc3, sc4, sc5, sc6, sc7] 2 s2 rfl (by simp) rfl (by simp)
  buf_load 0
  · refine rd_u8_val src _ dq _ (if b_hi then i_hi01 else i_hi23) s3 ?_
      (by have : (if b_hi then i_hi01 else i_hi23) < 4 := by split <;> assumption
          simp; omega)
      (by
        rw [get4_lo (by split <;> assumption)]
        dsimp only [s3, p1, p3]
        split <;> rfl)
      (by simp)
    simp only [u8_zext32_ult, bv64_ite_base_1, bv64_ite_2_3, bv64_ite_add,
      b01, b23, b_hi, i_hi01, i_hi23]
  buf_pure 5
  buf_store 2
  · exact wr_u8_val scratch _ _ [s0, s1, s2, s3, sc4, sc5, sc6, sc7] 3 s3 (by simp) (by simp) rfl (by simp)
  -- Stage 2: `sort4_stable(src[4..8])` -> `scratch[4..8]`
  buf_pure 2
  buf_load 0
  · exact rd_u8_val src _ dq _ 4 a4 rfl (by simp) rfl (by simp)
  buf_pure 4
  buf_load 0
  · exact rd_u8_val src _ dq _ 5 a5 rfl (by simp) rfl (by simp)
  buf_pure 2
  buf_load 0
  · exact rd_u8_val src _ dq _ 7 a7 rfl (by simp) rfl (by simp)
  buf_pure 2
  buf_load 0
  · exact rd_u8_val src _ dq _ 6 a6 rfl (by simp) rfl (by simp)
  buf_pure 18
  let b45 : Bool := decide (a5.toNat < a4.toNat)
  let j_hi45 : Nat := if !b45 then 1 else 0
  let j_lo45 : Nat := if b45 then 1 else 0
  let b67 : Bool := decide (a7.toNat < a6.toNat)
  let j_hi67 : Nat := if !b67 then 3 else 2
  let j_lo67 : Nat := if b67 then 3 else 2
  let q0 := get4 a4 a5 a6 a7 j_lo45
  let q1 := get4 a4 a5 a6 a7 j_hi45
  let q2 := get4 a4 a5 a6 a7 j_lo67
  let q3 := get4 a4 a5 a6 a7 j_hi67
  let b2_hi : Bool := decide (q3.toNat < q1.toNat)
  let b2_lo : Bool := decide (q2.toNat < q0.toNat)
  let t0 := if b2_lo then q2 else q0
  let t3 := if b2_hi then q1 else q3
  let j_x4 := if b2_hi then j_lo67 else j_hi45
  let j_m1 := if b2_lo then j_lo45 else j_x4
  let j_x8 := if b2_lo then j_hi45 else j_lo67
  let j_m2 := if b2_hi then j_hi67 else j_x8
  let n1 := get4 a4 a5 a6 a7 j_m1
  let n2 := get4 a4 a5 a6 a7 j_m2
  let b2_mid : Bool := decide (n2.toNat < n1.toNat)
  let t1 := if b2_mid then n2 else n1
  let t2 := if b2_mid then n1 else n2
  have hj_lo45_lt : j_lo45 < 4 := by dsimp [j_lo45]; split <;> omega
  have hj_hi45_lt : j_hi45 < 4 := by dsimp [j_hi45]; split <;> omega
  have hj_lo67_lt : j_lo67 < 4 := by dsimp [j_lo67]; split <;> omega
  have hj_hi67_lt : j_hi67 < 4 := by dsimp [j_hi67]; split <;> omega
  have hj_x4_lt : j_x4 < 4 := by dsimp [j_x4]; split <;> assumption
  have hj_m1_lt : j_m1 < 4 := by dsimp [j_m1]; split <;> assumption
  have hj_x8_lt : j_x8 < 4 := by dsimp [j_x8]; split <;> assumption
  have hj_m2_lt : j_m2 < 4 := by dsimp [j_m2]; split <;> assumption
  buf_load 0
  · refine rd_u8_val src _ dq _ (4 + j_lo45) q0 ?_ (by simp; omega) (get4_hi hj_lo45_lt) (by simp)
    simp only [u8_zext32_ule, j_lo45, b45]
    by_cases h : a5.toNat < a4.toNat <;> simp [h]
  buf_pure 6
  buf_load 0
  · refine rd_u8_val src _ dq _ (4 + j_hi45) q1 ?_ (by simp; omega) (get4_hi hj_hi45_lt) (by simp)
    simp only [u8_zext32_ult, j_hi45, b45]
    by_cases h : a5.toNat < a4.toNat <;> simp [h]
  buf_pure 3
  buf_load 0
  · refine rd_u8_val src _ dq _ (4 + j_lo67) q2 ?_ (by simp; omega) (get4_hi hj_lo67_lt) (by simp)
    simp only [u8_zext32_ule, j_lo67, b67]
    by_cases h : a7.toNat < a6.toNat <;> simp [h]
  buf_pure 1
  buf_load 0
  · refine rd_u8_val src _ dq _ (4 + j_hi67) q3 ?_ (by simp; omega) (get4_hi hj_hi67_lt) (by simp)
    simp only [u8_zext32_ult, j_hi67, b67]
    by_cases h : a7.toNat < a6.toNat <;> simp [h]
  buf_pure 6
  buf_br
  have hLeq : [s0, s1, s2, s3] = L := by
    change sort4NetIdx BitVec.toNat a0 a1 a2 a3 = sort4Net BitVec.toNat a0 a1 a2 a3
    exact sort4NetIdx_eq_sort4Net a0 a1 a2 a3
  have hL_sorted : SortedByKey BitVec.toNat [s0, s1, s2, s3] := by
    rw [hLeq]
    exact (StableSortedByKey.of_sort4Net (key := BitVec.toNat) a0 a1 a2 a3).2.1
  dsimp only [ys]
  rw [← hLeq]
  have hNormArgs :
      [Val.int W.w64 (src + 4#64), Val.int W.w64 dst, Val.int W.w64 scratch,
       Val.int W.w64 (BitVec.zeroExtend 64 q1),
       Val.int W.w64 (BitVec.zeroExtend 64 q3),
       Val.int W.w64 (BitVec.zeroExtend 64 q2),
       Val.int W.w64
         (if (BitVec.zeroExtend 32 q3).ult (BitVec.zeroExtend 32 q1) = true then
           if (BitVec.zeroExtend 32 a6).ule (BitVec.zeroExtend 32 a7) = true then 2#64 else 3#64
         else
           BitVec.zeroExtend 64 (if (BitVec.zeroExtend 32 a5).ult (BitVec.zeroExtend 32 a4) = true then 0#32 else 1#32)),
       Val.int W.w64 (scratch + 3#64), Val.int W.w64 (BitVec.zeroExtend 64 s3),
       Val.int W.w64
         (BitVec.zeroExtend 64
           (if (BitVec.zeroExtend 32 p2).ult (BitVec.zeroExtend 32 p0) = true then BitVec.zeroExtend 32 p2
           else BitVec.zeroExtend 32 p0)),
       Val.int W.w64 (scratch + 1#64),
       Val.int W.w64 (if (BitVec.zeroExtend 32 a6).ule (BitVec.zeroExtend 32 a7) = true then 2#64 else 3#64),
       Val.int W.w64
         (BitVec.zeroExtend 64 (if (BitVec.zeroExtend 32 a5).ult (BitVec.zeroExtend 32 a4) = true then 0#32 else 1#32)),
       Val.int W.w64 (if (BitVec.zeroExtend 32 a5).ult (BitVec.zeroExtend 32 a4) = true then src + 4#64 else src + 5#64),
       Val.int W.w64
         (BitVec.zeroExtend 64 (if (BitVec.zeroExtend 32 a4).ule (BitVec.zeroExtend 32 a5) = true then 0#32 else 1#32)),
       Val.int W.w64 (if (BitVec.zeroExtend 32 a7).ult (BitVec.zeroExtend 32 a6) = true then 2#64 else 3#64),
       Val.int W.w64 (src + 4#64 + if (BitVec.zeroExtend 32 a7).ult (BitVec.zeroExtend 32 a6) = true then 2#64 else 3#64),
       Val.int W.w64 (BitVec.zeroExtend 64 q0), Val.bool ((BitVec.zeroExtend 32 q1).ule (BitVec.zeroExtend 32 q3))] =
      [Val.int W.w64 (src + 4#64), Val.int W.w64 dst, Val.int W.w64 scratch,
       Val.int W.w64 (BitVec.zeroExtend 64 q1),
       Val.int W.w64 (BitVec.zeroExtend 64 q3),
       Val.int W.w64 (BitVec.zeroExtend 64 q2),
       Val.int W.w64 (BitVec.ofNat 64 j_x4),
       Val.int W.w64 (scratch + 3#64),
       Val.int W.w64 (BitVec.zeroExtend 64 s3),
       Val.int W.w64 (BitVec.zeroExtend 64 s0),
       Val.int W.w64 (scratch + 1#64),
       Val.int W.w64 (BitVec.ofNat 64 j_lo67),
       Val.int W.w64 (BitVec.ofNat 64 j_hi45),
       Val.int W.w64 (src + BitVec.ofNat 64 (4 + j_hi45)),
       Val.int W.w64 (BitVec.ofNat 64 j_lo45),
       Val.int W.w64 (BitVec.ofNat 64 j_hi67),
       Val.int W.w64 (src + BitVec.ofNat 64 (4 + j_hi67)),
       Val.int W.w64 (BitVec.zeroExtend 64 q0),
       Val.bool (!b2_hi)] := by
    simp only [u8_zext32_ult, u8_zext32_ule, bv64_zext_u32_01, bv64_ite_ofNat,
      bv64_ite_4_5, bv64_add_ofNat_ofNat, bv_u8_ite_zext64_zext32, Bool.not_not, nat_ite_not,
      b45, b67, b2_hi, b_lo, j_hi45, j_lo45, j_hi67, j_lo67, j_x4, s0]
  rw [hNormArgs]
  exact sort8StableU8_blk1 symAddr ab dq src dst scratch [a0, a1, a2, a3, a4, a5, a6, a7] rfl
    a4 a5 a6 a7 (fun i hi => get4_hi hi) s0 s1 s2 s3 hL_sorted
    d0_0 d0_1 d0_2 d0_3 d0_4 d0_5 d0_6 d0_7 sc4 sc5 sc6 sc7

/-! ## 3. Public `FnSpecAt` & `AbiCallOk` Contracts -/

public section

/-- Placement-generic `FnSpecAt` for canonical `sort8StableU8CanonAtom`. -/
theorem ruststd_sort8_stable_u8_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (xs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded sort8StableU8CanonAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sort8StableU8CanonAtom.id)
      (sort8StableU8Spec dq xs) := by
  let ext : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr sort8StableU8CanonAtom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := sort8StableU8_ccTable }
  let stackOf : SymId → Nat := fun _ => sort8StableStackNeed
  have hCc : ext.callConvs.lookup 0 = some sort8StableU8_cc := rfl
  have hSig : callConvToCallSig? sort8StableU8_cc (stackOf 0) .sysv =
      some (sort8StableU8Spec dq xs).sig := rfl
  let topSpec := V4CallSpec.ofCallSpecExact 0 3 0 (sort8StableU8Spec dq xs)
  have hAbi : AbiCallOk onExit (ext.symAddr 0) ctx
      (V4CallSpec.toAbiSpec sort8StableU8_cc (stackOf 0) topSpec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr
      (ext := ext) (stackOf := stackOf) (sym := 0) (ccId := 0)
      (cc := sort8StableU8_cc) (fn := sort8StableU8_l2) (spec := topSpec)
      (hExt := fun _ _ _ _ _ hCall _ _ => False.elim hCall)
      (hLookup := hCc)
      (hSig := hSig)
      (hLower := fun envCtx _ _ _ _ => sort8StableU8_lower pl ctx envCtx hCode)
      ?_
    intro args
    dsimp only [topSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, sort8StableU8Spec,
      CallSpec.fn3_void]
    refine matchGprList_elim 3 args _
      (fun a => wpProgCall arm64V4Arch .erased
        (MidProg.add MidProg.empty 0 { fn := sort8StableU8_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 a
        (fun rets => matchGprList 3 a fun xs_1 => matchGprList 0 rets fun _ =>
          ∃ₛ ys : List (BitVec 8),
            ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
            ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) dq (u8ListBytes xs) ∗
            ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 1) .full (u8ListBytes ys) ∗
            ptsToUninit (CallSpec.a64 (xs_1.map AbiVal.gpr) 2) 8))
      fun argVals hLen => ?_
    rcases argVals with _ | ⟨src, _ | ⟨dst, _ | ⟨scratch, _ | _⟩⟩⟩
    all_goals try (simp at hLen)
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList]
    refine pure_sepConj_elim_left fun hXsLen => ?_
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hXsLen)
    -- Materialize `ptsToUninit dst 8` and `ptsToUninit scratch 8` via `ElimUninit` on `wpProgCall`.
    have hMat1 :
        (ptsTo src dq (u8ListBytes [a0, a1, a2, a3, a4, a5, a6, a7]) ∗
          ptsToUninit dst 8 ∗ ptsToUninit scratch 8) ⊢
        (ptsToUninit dst 8 ∗
          (ptsTo src dq (u8ListBytes [a0, a1, a2, a3, a4, a5, a6, a7]) ∗
            ptsToUninit scratch 8)) := by sep_perm
    refine Entails.trans hMat1
      (AtomSep.IPM.ElimUninit.elim_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) dst 8 _ fun dstBs hDstLen => ?_)
    have hMat2 :
        (ptsTo dst .full dstBs ∗
          (ptsTo src dq (u8ListBytes [a0, a1, a2, a3, a4, a5, a6, a7]) ∗
            ptsToUninit scratch 8)) ⊢
        (ptsToUninit scratch 8 ∗
          (ptsTo src dq (u8ListBytes [a0, a1, a2, a3, a4, a5, a6, a7]) ∗
            ptsTo dst .full dstBs)) := by sep_perm
    refine Entails.trans hMat2
      (AtomSep.IPM.ElimUninit.elim_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) scratch 8 _ fun scBs hScLen => ?_)
    let L := sort4Net BitVec.toNat a0 a1 a2 a3
    let R := sort4Net BitVec.toNat a4 a5 a6 a7
    let ys := stableMerge BitVec.toNat L R
    have hPreBuf :
        (ptsTo scratch .full scBs ∗
          (ptsTo src dq (u8ListBytes [a0, a1, a2, a3, a4, a5, a6, a7]) ∗
            ptsTo dst .full dstBs)) ⊢
        (interpBufMem arm64V4Arch.logic
          [.init src dq [a0, a1, a2, a3, a4, a5, a6, a7],
           .init dst .full dstBs,
           .init scratch .full scBs] ∗ emp) := by
      dsimp only [interpBufMem, interpBufCell, u8ListBytes]
      simp only [arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp]
      sep_perm
    refine Entails.trans hPreBuf ?_
    let mf0 : MidFn := { fn := sort8StableU8_l2, cc := 0 }
    have hLk0 : (MidProg.add MidProg.empty 0 mf0).fns 0 = some mf0 := by
      simp [MidProg.add]
    refine wpProgCall_of_bufReaches (A := arm64V4Arch) (cfg := { tlsBase := 0#64 })
      (rets := []) (raw := .empty)
      (P := MidProg.add MidProg.empty 0 mf0)
      (sym := 0) (mf := mf0)
      (plan := Mem2RegPlan.empty) (hLookup := hLk0) (hCc := rfl)
      (hValid := checkMem2Reg_empty sort8StableU8_l2) ?_
    intro ab _
    refine ⟨[.init src dq [a0, a1, a2, a3, a4, a5, a6, a7],
             .init dst .full dstBs,
             .init scratch .full scBs],
            [.init src dq [a0, a1, a2, a3, a4, a5, a6, a7],
             .init dst .full ys,
             .init scratch .full (L ++ R)],
            emp, ?_, ?_, ?_⟩
    · have hAll : mf0.fn.allocas = [] := rfl
      dsimp only [planKeptRes, allSlotPartitions]
      rw [hAll]
      simp only [List.zipIdx_nil, List.map_nil, List.foldr_nil, arm64V4Arch_logic_entails,
        arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp]
      sep_perm
    · exact sort8StableU8_bufReaches ext.symAddr ab dq src dst scratch
        a0 a1 a2 a3 a4 a5 a6 a7 dstBs scBs hDstLen hScLen
    · have hAll : mf0.fn.allocas = [] := rfl
      dsimp only [interpBufMem, interpBufCell, planKeptRes, allSlotPartitions, matchGprList]
      rw [hAll]
      simp only [List.zipIdx_nil, List.map_nil, List.foldr_nil, arm64V4Arch_logic_entails,
        arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp,
        arm64V4Arch_logic_bupd]
      have hStable : StableSortedByKey BitVec.toNat [a0, a1, a2, a3, a4, a5, a6, a7] ys := by
        have h1 := StableSortedByKey.of_sort4Net (key := BitVec.toNat) a0 a1 a2 a3
        have h2 := StableSortedByKey.of_sort4Net (key := BitVec.toNat) a4 a5 a6 a7
        exact StableSortedByKey.of_stableMerge h1 h2
      have hLRLen : (L ++ R).length = 8 := by
        have h1 := (StableSortedByKey.of_sort4Net (key := BitVec.toNat) a0 a1 a2 a3).1.length_eq
        have h2 := (StableSortedByKey.of_sort4Net (key := BitVec.toNat) a4 a5 a6 a7).1.length_eq
        simp [L, R, h1, h2]
      have hRec : ptsTo scratch .full (L ++ R) ⊢ |==> ptsToUninit scratch 8 := by
        simpa only [hLRLen] using ptsTo_uninit_of_full scratch (L ++ R)
      have hU8Ys : u8ListBytes ys = ys := rfl
      have hU8Xs : u8ListBytes [a0, a1, a2, a3, a4, a5, a6, a7] = [a0, a1, a2, a3, a4, a5, a6, a7] := rfl
      have hPack :
          ((ptsTo src dq [a0, a1, a2, a3, a4, a5, a6, a7] ∗
            (ptsTo dst .full ys ∗ (ptsTo scratch .full (L ++ R) ∗ emp))) ∗ emp) ⊢
          (ptsTo scratch .full (L ++ R) ∗
            (ptsTo src dq [a0, a1, a2, a3, a4, a5, a6, a7] ∗ ptsTo dst .full ys)) := by sep_perm
      refine Entails.trans hPack ?_
      refine Entails.trans (sepConj_mono_left _ hRec) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine Entails.trans ?_ (sepConj_mono_right emp (sepExists_intro _ ys))
      refine Entails.trans ?_ (sepConj_mono_right emp (pure_sepConj_intro_left hStable (Entails.refl _)))
      rw [hU8Ys, hU8Xs]
      sep_perm
  have hCcEq : sort8StableU8_cc = aapcs64CallConv 3 0 0 0 false := rfl
  rw [hCcEq] at hAbi
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 3) (nRets := 0)
    (sn := sort8StableStackNeed) (stackNeed := stackOf 0) (spec := sort8StableU8Spec dq xs)
    rfl (Nat.le_refl _) hAbi

/-- Placement-generic `FnSpecAt` for any `CodeAtom` matching `isSort8StableU8Atom`. -/
theorem ruststd_sort8_stable_u8_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : Sort8StableTargets)
    (dq : Dfrac) (xs : List (BitVec 8))
    (hMatch : isSort8StableU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (sort8StableU8Spec dq xs) := by
  let pl' := driftPullPlacementTarget pl canonSort8StableU8AtomId atom.id t.symMap
  have hCodeCanon : ctx ⊢ CodeAtomLoaded sort8StableU8CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_isSort8StableU8Atom hMatch)
  have hEntry : pl'.atomAddr sort8StableU8CanonAtom.id = pl.atomAddr atom.id :=
    driftPullPlacementTarget_atomAddr_self pl canonSort8StableU8AtomId atom.id t.symMap
  rw [← hEntry]
  exact ruststd_sort8_stable_u8_canon_fnSpecAt dq xs hCodeCanon

/-- Placement-generic `AbiCallOk` wrapper for any `CodeAtom` matching `isSort8StableU8Atom`. -/
theorem ruststd_sort8_stable_u8_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : Sort8StableTargets)
    (dq : Dfrac) (xs : List (BitVec 8))
    (hMatch : isSort8StableU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (sort8StableU8Spec dq xs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (ruststd_sort8_stable_u8_fnSpecAt atom t dq xs hMatch hCode)

end

end VerifiedLibraries.RustStd.Sort
