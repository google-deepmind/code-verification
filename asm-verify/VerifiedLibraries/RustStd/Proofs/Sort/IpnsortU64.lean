/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Generated.Sort.IpnsortU64Decomp

/-!
# ProofLib V5 Machine-Code Proof for Rust 1.98.1 `ipnsort<u64/usize>`

Verifies `core::slice::sort::unstable::ipnsort<u64/usize>` (48 AArch64 instructions,
`frameSize = 0`, single `.jump26` tail-call relocation to `quicksort<u64/usize>`) via
ProofLib V5 Tier 0 (`MidProg`) over `IpnsortU64Decomp.ipnsortU64_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AsmCore.Process
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.IpnsortU64Decomp

/-! ## 1. Pure List, BitVec, & Array-Split Helpers -/

private theorem sortedByKey_of_adj {α : Type} {key : α → Nat} :
    ∀ (xs : List α), (∀ k (hk : k + 1 < xs.length), key xs[k] ≤ key xs[k + 1]) →
      SortedByKey key xs
  | [], _ | [_], _ => trivial
  | _ :: b :: rest, h =>
    ⟨h 0 (by simp), sortedByKey_of_adj (b :: rest) (fun k hk => h (k + 1) (by simp at hk ⊢; omega))⟩

private theorem strictlyDescendingByKey_of_adj {α : Type} {key : α → Nat} :
    ∀ (xs : List α), (∀ k (hk : k + 1 < xs.length), key xs[k + 1] < key xs[k]) →
      StrictlyDescendingByKey key xs
  | [], _ | [_], _ => trivial
  | _ :: b :: rest, h =>
    ⟨h 0 (by simp), strictlyDescendingByKey_of_adj (b :: rest) (fun k hk => h (k + 1) (by simp at hk ⊢; omega))⟩

private theorem unstableSorted_of_lt_two {xs : List (BitVec 64)} (h : xs.length < 2) :
    UnstableSortedByKey BitVec.toNat xs xs := by
  match xs with
  | [] => exact UnstableSortedByKey.nil
  | [a] => exact UnstableSortedByKey.singleton a
  | _ :: _ :: _ => simp at h; omega

private theorem list_ends_decomp {α : Type} :
    ∀ (l : List α), 2 ≤ l.length →
      ∃ (a b : α) (inner : List α), l = a :: (inner ++ [b]) ∧ inner.length + 2 = l.length
  | a :: b :: rest, _ => by
    induction rest generalizing b with
    | nil => exact ⟨a, b, [], rfl, rfl⟩
    | cons c tl ih =>
      obtain ⟨_, last, inner, hEq, hLen⟩ := ih c (by simp)
      exact ⟨a, last, b :: inner, by simp [(List.cons.inj hEq).2], by simp at hLen ⊢; omega⟩
  | [], h | [_], h => by simp at h

private theorem list_reverse_eq_self_of_le_one {α : Type} :
    ∀ (l : List α), l.length ≤ 1 → l.reverse = l
  | [], _ | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h

private theorem bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · rintro rfl; rfl

private theorem bv64_ofNat_ne {a b : Nat} (h : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b) :
    a ≠ b :=
  fun heq => h (heq ▸ rfl)

private theorem bv64_add_stride (base : BitVec 64) (a b : Nat) (h : 8 * (a + b) < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * a)) + BitVec.ofNat 64 (8 * b) =
      base + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : 8 * a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * b < 2 ^ 64), Nat.mod_eq_of_lt h]
  omega

private theorem bv64_ofNat_add_one {i : Nat} (h : i + 1 < 2 ^ 64) :
    BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem bv64_sub_stride (base : BitVec 64) (a : Nat) (ha : 1 ≤ a) (h : 8 * a < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * a)) - 8#64 = base + BitVec.ofNat 64 (8 * (a - 1)) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : 8 * (a - 1) < 2 ^ 64)]
  omega

private theorem u64Array_split_ends (base a b : BitVec 64) (inner : List (BitVec 64))
    (hBound : 8 * (inner.length + 2) ≤ 2 ^ 64) :
    ptsTo base .full (u64ListBytes (a :: (inner ++ [b]))) =
      ptsTo base .full (Arm64.leBytes64 a) ∗
      ptsTo (base + 8#64) .full (u64ListBytes inner) ∗
      ptsTo (base + BitVec.ofNat 64 (8 * (inner.length + 1))) .full (Arm64.leBytes64 b) := by
  have hBytes : u64ListBytes (a :: (inner ++ [b])) =
      Arm64.leBytes64 a ++ (u64ListBytes inner ++ Arm64.leBytes64 b) := by
    simp [u64ListBytes_cons, u64ListBytes_append, u64ListBytes_nil]
  rw [hBytes,
    AtomSep.ptsTo_append (by rw [List.length_append, u64ListBytes_length]; change 8 + (8 * inner.length + 8) ≤ 2 ^ 64; omega),
    show (Arm64.leBytes64 a).length = 8 from rfl,
    AtomSep.ptsTo_append (by rw [u64ListBytes_length]; change 8 * inner.length + 8 ≤ 2 ^ 64; omega),
    u64ListBytes_length]
  have hAddr : (base + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * inner.length) =
      base + BitVec.ofNat 64 (8 * (inner.length + 1)) := by
    simpa [Nat.add_comm] using bv64_add_stride base 1 inner.length (by omega)
  rw [hAddr]

private theorem u64Array_merge_snoc (ptr : BitVec 64) (l : List (BitVec 64)) (x : BitVec 64)
    (hBound : 8 * (l.length + 1) ≤ 2 ^ 64) :
    ptsTo ptr .full (u64ListBytes l) ∗
      ptsTo (ptr + BitVec.ofNat 64 (8 * l.length)) .full (Arm64.leBytes64 x) =
      ptsTo ptr .full (u64ListBytes (l ++ [x])) := by
  have hBytes : u64ListBytes (l ++ [x]) = u64ListBytes l ++ Arm64.leBytes64 x := by
    simp [u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil]
  rw [hBytes, AtomSep.ptsTo_append (by rw [u64ListBytes_length]; change 8 * l.length + 8 ≤ 2 ^ 64; omega),
    u64ListBytes_length]

private theorem u64Array_merge_cons (base x : BitVec 64) (r : List (BitVec 64))
    (hBound : 8 * (r.length + 1) ≤ 2 ^ 64) :
    ptsTo base .full (Arm64.leBytes64 x) ∗ ptsTo (base + 8#64) .full (u64ListBytes r) =
      ptsTo base .full (u64ListBytes (x :: r)) := by
  rw [u64ListBytes_cons,
    AtomSep.ptsTo_append (by rw [u64ListBytes_length]; change 8 + 8 * r.length ≤ 2 ^ 64; omega)]
  rfl

private theorem u64Array_merge3 (ptr : BitVec 64) (l m r : List (BitVec 64))
    (hBound : 8 * (l.length + m.length + r.length) ≤ 2 ^ 64) :
    (ptsTo ptr .full (u64ListBytes l) ∗
      ptsTo (ptr + BitVec.ofNat 64 (8 * l.length)) .full (u64ListBytes m) ∗
      ptsTo (ptr + BitVec.ofNat 64 (8 * (l.length + m.length))) .full (u64ListBytes r)) ⊢
      ptsTo ptr .full (u64ListBytes (l ++ m ++ r)) := by
  have hSplit1 := u64Array_split_at ptr .full ((l ++ m) ++ r) (l.length + m.length)
    (by simp) (by simp; omega)
  have hTake1 : ((l ++ m) ++ r).take (l.length + m.length) = l ++ m := by
    rw [← List.length_append, List.take_left]
  have hDrop1 : ((l ++ m) ++ r).drop (l.length + m.length) = r := by
    rw [← List.length_append, List.drop_left]
  rw [hTake1, hDrop1] at hSplit1
  have hSplit2 := u64Array_split_at ptr .full (l ++ m) l.length (by simp) (by simp; omega)
  rw [List.take_left, List.drop_left] at hSplit2
  rw [hSplit1, hSplit2]; sep_perm

/-! ## 2. V5 Environment & MidProg Setup -/

private def ipnsortU64Sym : SymId := 1
private def quicksortU64Sym : SymId := 0

private def ipnsortU64BaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun s =>
      if s == quicksortU64Sym then pl.atomAddr canonQuicksortU64AtomId
      else pl.atomAddr ipnsortU64CanonAtom.id
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := ipnsortU64_ccTable }

private def ipnsortU64Ext (pl : LinkPlacement) (xs : List (BitVec 64))
    (stackNeed : Nat) : Arm64EnvCtx :=
  (ipnsortU64BaseEnv pl).withCall quicksortU64Sym 1
    (V4CallSpec.ofCallSpecExact 1 5 0
      (quicksortU64Spec xs none (Pure.ipnsortLimit xs.length) stackNeed))

private def ipnsortU64Prog : MidProg :=
  MidProg.add MidProg.empty ipnsortU64Sym { fn := ipnsortU64_l2, cc := 0 }

private theorem ipnsortU64Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (xs : List (BitVec 64)) (stackNeed : Nat)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr canonQuicksortU64AtomId)
      (quicksortU64Spec xs none (Pure.ipnsortLimit xs.length) stackNeed)) :
    Arm64ExtSound onExit ctx (ipnsortU64Ext pl xs stackNeed) (fun _ => stackNeed) .sysv :=
  arm64ExtSound_withCall_callSpec (fun _ _ _ _ _ h => False.elim h) rfl rfl (Nat.le_refl _) hQuick

private abbrev ipnsortPost (ptr : BitVec 64) (xs : List (BitVec 64)) : List Val → SepProp :=
  fun rets => matchGprList 0 rets fun _ =>
    ∃ₛ ys : List (BitVec 64),
      ⌜UnstableSortedByKey BitVec.toNat xs ys⌝ ∗
      ptsTo ptr .full (u64ListBytes ys)

private theorem ipnsortPost_intro {ptr : BitVec 64} {xs ys : List (BitVec 64)}
    (hSorted : UnstableSortedByKey BitVec.toNat xs ys) :
    ptsTo ptr .full (u64ListBytes ys) ⊢ ipnsortPost ptr xs [] :=
  (pure_sepConj_intro_left hSorted (Entails.refl _)).trans
    (sepExists_intro (fun zs => ⌜UnstableSortedByKey BitVec.toNat xs zs⌝ ∗
      ptsTo ptr .full (u64ListBytes zs)) ys)

private def ipnsortCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (xs : List (BitVec 64)) (stackNeed : Nat) (ptr : BitVec 64)
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := ipnsortU64Prog
  ext := ipnsortU64Ext pl xs stackNeed
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := ipnsortU64_l2
  ab := ab
  post := ipnsortPost ptr xs

private theorem wpOps_load_u64List
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (hAddr : (envGet env addrVar).as64 = ptr + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hCont : ptsTo ptr .full (u64ListBytes xs) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        rest (.int .w64 xs[i] :: env) k) :
    ptsTo ptr .full (u64ListBytes xs) ⊢
      wpOps (progArch arm64V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased P envCtx cfg onExit)
    (w := .w64) (bs := u64ListBytes xs) (F := emp) (off := 8 * i)
    (AtomSep.sepConj_emp _).symm hAddr
    (by rw [u64ListBytes_length]; change 8 * i + 8 ≤ 8 * xs.length; omega) ?_
  rw [show MemW.w64.bytes = 8 from rfl, u64ListBytes_drop_take_eight xs hi,
    val_decodeLE_w64_leBytes64]
  exact hCont

/-! ## 3. Per-Block `MidProg` Proofs -/

private theorem ipnsort_blk16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {xs ys : List (BitVec 64)} {stackNeed : Nat} {ptr : BitVec 64} {ab : AllocaId → BitVec 64}
    (hSorted : UnstableSortedByKey BitVec.toNat xs ys) :
    ptsTo ptr .full (u64ListBytes ys) ⊢
      (ipnsortCtx onExit pl xs stackNeed ptr ab).wpBlk 16 [] := by
  prog_enter; prog_steps_block
  exact ipnsortPost_intro hSorted

private theorem ipnsort_blk9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {xs : List (BitVec 64)} {stackNeed : Nat} {ptr isLess : BitVec 64}
    {ab : AllocaId → BitVec 64} (hLenBound : xs.length < 2 ^ 60) :
    ptsTo ptr .full (u64ListBytes xs) ⊢
      (ipnsortCtx onExit pl xs stackNeed ptr ab).wpBlk 9
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess] := by
  prog_enter; prog_steps_block
  refine wpProgTerm_tailCall_ext_gpr0 (F := emp) (nArgs := 5)
    (xs := [ptr, BitVec.ofNat 64 xs.length, 0#64,
      BitVec.zeroExtend 64
        ((BitVec.truncate 32 (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 xs.length ||| 1#64))) <<< 1) ^^^ 0x7e#32),
      isLess])
    rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ ?_
  · dsimp only [quicksortU64Spec, CallSpec.fn5_void, List.map, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64, ancPivotU64Res]
    have hLimEq :
        (BitVec.zeroExtend 64
          ((BitVec.truncate 32 (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 xs.length ||| 1#64))) <<< 1) ^^^ 0x7e#32)).truncate 32 =
        BitVec.ofNat 32 (Pure.ipnsortLimit xs.length) := by
      have h1 := ipnsortLimit_bv64_eq (BitVec.ofNat 64 xs.length)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at h1
      apply BitVec.eq_of_toNat_eq
      rw [bv32_trunc_zext64, h1, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := Pure.ipnsortLimit_le_126 xs.length; omega)]
    rw [AtomSep.sepConj_emp]
    exact pure_sepConj_intro_left
      ⟨rfl, hLimEq, by have := Pure.ipnsortLimit_le_126 xs.length; omega, hLenBound⟩
      (pure_sepConj_intro_right rfl (Entails.refl _))
  · dsimp only [quicksortU64Spec, CallSpec.fn5_void, List.map, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64, ancPivotU64Res, ipnsortCtx, ipnsortPost, matchGprList]
    rw [AtomSep.sepConj_emp]
    refine sepExists_elim fun ys => pure_sepConj_elim_left fun hSorted =>
      pure_sepConj_elim_right fun _ => ipnsortPost_intro hSorted

private theorem ipnsort_blk15 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {xs : List (BitVec 64)} {stackNeed : Nat} {ptr : BitVec 64} {ab : AllocaId → BitVec 64}
    (hLenBound : xs.length < 2 ^ 60) (hStrict : StrictlyDescendingByKey BitVec.toNat xs) :
    ∀ (count : Nat) (leftDone mid rightDone : List (BitVec 64)),
      1 ≤ count → leftDone.length + mid.length + rightDone.length = xs.length →
      2 * count ≤ mid.length → mid.length ≤ 2 * count + 1 →
      leftDone ++ mid.reverse ++ rightDone = xs.reverse →
      (ptsTo ptr .full (u64ListBytes leftDone) ∗
        ptsTo (ptr + BitVec.ofNat 64 (8 * leftDone.length)) .full (u64ListBytes mid) ∗
        ptsTo (ptr + BitVec.ofNat 64 (8 * (leftDone.length + mid.length))) .full
          (u64ListBytes rightDone)) ⊢
        (ipnsortCtx onExit pl xs stackNeed ptr ab).wpBlk 15
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * leftDone.length)),
           .int .w64 (BitVec.ofNat 64 count),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (leftDone.length + mid.length - 1)))] := by
  let inv : Nat → List Val → SepProp := fun count args =>
    ∃ₛ leftDone : List (BitVec 64), ∃ₛ mid : List (BitVec 64), ∃ₛ rightDone : List (BitVec 64),
      ⌜args = [.int .w64 (ptr + BitVec.ofNat 64 (8 * leftDone.length)),
               .int .w64 (BitVec.ofNat 64 count),
               .int .w64 (ptr + BitVec.ofNat 64 (8 * (leftDone.length + mid.length - 1)))] ∧
        1 ≤ count ∧ leftDone.length + mid.length + rightDone.length = xs.length ∧
        2 * count ≤ mid.length ∧ mid.length ≤ 2 * count + 1 ∧
        leftDone ++ mid.reverse ++ rightDone = xs.reverse⌝ ∗
      ptsTo ptr .full (u64ListBytes leftDone) ∗
      ptsTo (ptr + BitVec.ofNat 64 (8 * leftDone.length)) .full (u64ListBytes mid) ∗
      ptsTo (ptr + BitVec.ofNat 64 (8 * (leftDone.length + mid.length))) .full
        (u64ListBytes rightDone)
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased ipnsortU64Prog (ipnsortU64Ext pl xs stackNeed)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := ipnsortU64Ext pl xs stackNeed) (cfg := { tlsBase := 0#64 })
    (fn := ipnsortU64_l2) (ab := ab) (post := ipnsortPost ptr xs) (tailPost := ipnsortPost ptr xs)
    (onExit := fun o _ => onExit o) 15 inv (fun count args ih => by
      refine sepExists_elim fun leftDone => sepExists_elim fun mid =>
        sepExists_elim fun rightDone => pure_sepConj_elim_left fun hInv => ?_
      rcases hInv with ⟨rfl, hCountGe, hTotLen, hMidLo, hMidHi, hRevEq⟩
      obtain ⟨a, b, inner, hMidEq, hInnerLen⟩ := list_ends_decomp mid (by omega)
      subst hMidEq
      have hLeftPlus8 : (ptr + BitVec.ofNat 64 (8 * leftDone.length)) + 8#64 =
          ptr + BitVec.ofNat 64 (8 * (leftDone.length + 1)) := by
        simpa using bv64_add_stride ptr leftDone.length 1 (by omega)
      have hRightAddr :
          (ptr + BitVec.ofNat 64 (8 * leftDone.length)) + BitVec.ofNat 64 (8 * (inner.length + 1)) =
            ptr + BitVec.ofNat 64 (8 * (leftDone.length + (a :: (inner ++ [b])).length - 1)) := by
        rw [bv64_add_stride ptr leftDone.length (inner.length + 1) (by omega)]; congr 2; omega
      rw [u64Array_split_ends (ptr + BitVec.ofNat 64 (8 * leftDone.length)) a b inner (by omega),
        hLeftPlus8, hRightAddr]
      prog_enter; prog_steps_block
      have hRightPlus8 :
          ptr + BitVec.ofNat 64 (8 * (leftDone.length + (a :: (inner ++ [b])).length - 1)) + 8#64 =
            ptr + BitVec.ofNat 64 (8 * (leftDone.length + (a :: (inner ++ [b])).length)) := by
        have hAdd := bv64_add_stride ptr (leftDone.length + (a :: (inner ++ [b])).length - 1) 1
          (by omega)
        rw [show leftDone.length + (a :: (inner ++ [b])).length - 1 + 1 =
          leftDone.length + (a :: (inner ++ [b])).length by omega] at hAdd
        simpa using hAdd
      have hLeftMerge := u64Array_merge_snoc ptr leftDone b (by omega)
      have hRightMerge := u64Array_merge_cons
        (ptr + BitVec.ofNat 64 (8 * (leftDone.length + (a :: (inner ++ [b])).length - 1)))
        a rightDone (by omega)
      rw [hRightPlus8] at hRightMerge
      have hMemEnt :
          (ptsTo (ptr + BitVec.ofNat 64 (8 * (leftDone.length + (a :: (inner ++ [b])).length - 1)))
              .full (Val.encodeLE .w64 (.int .w64 a)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (8 * leftDone.length))
              .full (Val.encodeLE .w64 (.int .w64 b)) ∗
            ptsTo ptr .full (u64ListBytes leftDone) ∗
            ptsTo (ptr + BitVec.ofNat 64 (8 * (leftDone.length + 1))) .full (u64ListBytes inner) ∗
            ptsTo (ptr + BitVec.ofNat 64 (8 * (leftDone.length + (a :: (inner ++ [b])).length)))
              .full (u64ListBytes rightDone)) ⊢
          (ptsTo ptr .full (u64ListBytes (leftDone ++ [b])) ∗
            ptsTo (ptr + BitVec.ofNat 64 (8 * (leftDone ++ [b]).length)) .full (u64ListBytes inner) ∗
            ptsTo (ptr + BitVec.ofNat 64 (8 * ((leftDone ++ [b]).length + inner.length))) .full
              (u64ListBytes (a :: rightDone))) := by
        have hLen1 : (leftDone ++ [b]).length = leftDone.length + 1 := by simp
        have hLen2 : (leftDone ++ [b]).length + inner.length =
            leftDone.length + (a :: (inner ++ [b])).length - 1 := by simp; omega
        rw [val_encodeLE_w64, val_encodeLE_w64, hLen2, hLen1, ← hLeftMerge, ← hRightMerge]
        sep_perm
      have hRevStep : (leftDone ++ [b]) ++ inner.reverse ++ (a :: rightDone) = xs.reverse := by
        simpa [List.reverse_cons, List.reverse_append, List.append_assoc] using hRevEq
      split
      · rename_i hNe1
        have hCountGt1 : 2 ≤ count := by
          have hNe : BitVec.ofNat 64 count ≠ BitVec.ofNat 64 1 := by simpa [bne_iff_ne] using hNe1
          have := bv64_ofNat_ne hNe; omega
        have hSub1 : BitVec.ofNat 64 count - 1#64 = BitVec.ofNat 64 (count - 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : count < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : count - 1 < 2 ^ 64)]; omega
        have hRightSub8 :
            ptr + BitVec.ofNat 64 (8 * (leftDone.length + (a :: (inner ++ [b])).length - 1)) +
                18446744073709551608#64 =
              ptr + BitVec.ofNat 64 (8 * ((leftDone ++ [b]).length + inner.length - 1)) := by
          have hNeg8 : (18446744073709551608#64 : BitVec 64) = -8#64 := rfl
          rw [hNeg8, ← BitVec.sub_eq_add_neg, bv64_sub_stride ptr _ (by omega) (by omega)]
          congr 2; simp
        refine hMemEnt.trans ?_
        rw [hLeftPlus8, show leftDone.length + 1 = (leftDone ++ [b]).length by simp,
          hSub1, hRightSub8]
        refine Entails.trans ?_ (ih (count - 1) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (leftDone ++ [b]))
        refine Entails.trans ?_ (sepExists_intro _ inner)
        refine Entails.trans ?_ (sepExists_intro _ (a :: rightDone))
        exact pure_sepConj_intro_left
          ⟨rfl, by omega, by simp; omega, by omega, by omega, hRevStep⟩ (Entails.refl _)
      · rename_i hEq1
        have hCountEq1 : count = 1 :=
          (bv64_ofNat_eq_iff (by omega) (by omega)).mp (by simpa [bne_iff_ne] using hEq1)
        have hFull : (leftDone ++ [b]) ++ inner ++ (a :: rightDone) = xs.reverse := by
          simpa [list_reverse_eq_self_of_le_one inner (by omega), List.append_assoc] using hRevStep
        refine hMemEnt.trans ((u64Array_merge3 ptr (leftDone ++ [b]) inner (a :: rightDone)
          (by simp; omega)).trans ?_)
        rw [hFull]
        exact ipnsort_blk16 (UnstableSortedByKey.reverse_of_strictly_desc hStrict))
  intro count leftDone mid rightDone hCount hTot hLo hHi hRev
  refine Entails.trans ?_ (hLoop count _)
  refine Entails.trans ?_ (sepExists_intro _ leftDone)
  refine Entails.trans ?_ (sepExists_intro _ mid)
  refine Entails.trans ?_ (sepExists_intro _ rightDone)
  exact pure_sepConj_intro_left ⟨rfl, hCount, hTot, hLo, hHi, hRev⟩ (Entails.refl _)

private theorem ipnsort_blk13 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {xs : List (BitVec 64)} {stackNeed : Nat} {ptr : BitVec 64} {ab : AllocaId → BitVec 64}
    (hLenGe : 2 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60)
    (hOrd : (SortedByKey BitVec.toNat xs ∧ xs[0].toNat ≤ xs[1].toNat) ∨
            (StrictlyDescendingByKey BitVec.toNat xs ∧ xs[1].toNat < xs[0].toNat)) :
    ptsTo ptr .full (u64ListBytes xs) ⊢
      (ipnsortCtx onExit pl xs stackNeed ptr ab).wpBlk 13
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 xs[1], .int .w64 xs[0]] := by
  prog_enter; prog_steps_block
  split
  · rename_i hAsc
    have hLe : xs[0].toNat ≤ xs[1].toNat := by simpa [BitVec.ule_iff_toNat_le] using hAsc
    rcases hOrd with ⟨hSorted, _⟩ | ⟨_, hDesc⟩
    · exact ipnsort_blk16 (UnstableSortedByKey.of_sorted hSorted)
    · omega
  · rename_i hDesc
    have hLt : xs[1].toNat < xs[0].toNat := by
      have : ¬ xs[0].toNat ≤ xs[1].toNat := by simpa [BitVec.ule_iff_toNat_le] using hDesc
      omega
    rcases hOrd with ⟨_, hLe⟩ | ⟨hStrict, _⟩
    · omega
    · prog_steps_block
      have hHalf : BitVec.ofNat 64 xs.length >>> 1 = BitVec.ofNat 64 (xs.length / 2) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : xs.length / 2 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      have hEnd : ptr + (BitVec.ofNat 64 xs.length <<< 3) - 8#64 =
          ptr + BitVec.ofNat 64 (8 * (xs.length - 1)) := by
        rw [bv64_ofNat_shl3 (by omega), bv64_sub_stride ptr xs.length (by omega) (by omega)]
      have hSplitEnd := u64Array_split_at ptr .full xs xs.length (Nat.le_refl _) (by omega)
      have hSplitStart := u64Array_split_at ptr .full xs 0 (Nat.zero_le _) (by omega)
      rw [List.take_length, List.drop_length] at hSplitEnd
      rw [List.take_zero, List.drop_zero] at hSplitStart
      have hInitMem : ptsTo ptr .full (u64ListBytes xs) =
          ptsTo ptr .full (u64ListBytes []) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * ([] : List (BitVec 64)).length)) .full (u64ListBytes xs) ∗
          ptsTo (ptr + BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + xs.length))) .full
            (u64ListBytes []) := by
        have hZero : ptr + BitVec.ofNat 64 0 = ptr := by simp
        calc ptsTo ptr .full (u64ListBytes xs)
            = ptsTo ptr .full (u64ListBytes []) ∗ ptsTo ptr .full (u64ListBytes xs) := by
                simpa [hZero] using hSplitStart
          _ = ptsTo ptr .full (u64ListBytes []) ∗
                (ptsTo ptr .full (u64ListBytes xs) ∗
                  ptsTo (ptr + BitVec.ofNat 64 (8 * xs.length)) .full (u64ListBytes [])) := by
                rw [← hSplitEnd]
          _ = _ := by simp [hZero]
      rw [hInitMem, hHalf, hEnd]
      simpa using ipnsort_blk15 (onExit := onExit) (pl := pl) (stackNeed := stackNeed) (ptr := ptr)
        (ab := ab) hLenBound hStrict (xs.length / 2) [] xs [] (by omega) (by simp) (by omega)
        (by omega) (by simp)

private theorem ipnsort_blk8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {xs : List (BitVec 64)} {stackNeed : Nat} {ptr isLess : BitVec 64}
    {ab : AllocaId → BitVec 64} {i : Nat}
    (hLenGe : 2 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60) (hiLe : i ≤ xs.length)
    (hDone : i = xs.length →
      (SortedByKey BitVec.toNat xs ∧ xs[0].toNat ≤ xs[1].toNat) ∨
      (StrictlyDescendingByKey BitVec.toNat xs ∧ xs[1].toNat < xs[0].toNat)) :
    ptsTo ptr .full (u64ListBytes xs) ⊢
      (ipnsortCtx onExit pl xs stackNeed ptr ab).wpBlk 8
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess,
         .int .w64 xs[1], .int .w64 xs[0], .int .w64 (BitVec.ofNat 64 i)] := by
  prog_enter; prog_steps_block
  split
  · rename_i hEq
    exact ipnsort_blk13 hLenGe hLenBound
      (hDone ((bv64_ofNat_eq_iff (by omega) (by omega)).mp (by simpa [beq_iff_eq] using hEq)))
  · exact ipnsort_blk9 hLenBound

private theorem ipnsort_blk4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {xs : List (BitVec 64)} {stackNeed : Nat} {ptr isLess : BitVec 64}
    {ab : AllocaId → BitVec 64} (hLenGe : 2 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60) :
    ∀ (rem i : Nat) (hiGe : 2 ≤ i) (hiLt : i < xs.length),
      rem = xs.length - i →
      (∀ k (hk : k + 1 < i), xs[k + 1].toNat < xs[k].toNat) →
      ptsTo ptr .full (u64ListBytes xs) ⊢
        (ipnsortCtx onExit pl xs stackNeed ptr ab).wpBlk 4
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess,
           .int .w64 xs[1], .int .w64 xs[0],
           .int .w64 (BitVec.ofNat 64 i), .int .w64 (xs[i - 1]'(by omega))] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ i : Nat,
      ⌜2 ≤ i ∧ i < xs.length ∧ rem = xs.length - i ∧
        (∀ k (hk : k + 1 < xs.length), k + 1 < i → xs[k + 1].toNat < xs[k].toNat) ∧
        args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess,
                .int .w64 (xs[1]'(by omega)), .int .w64 (xs[0]'(by omega)),
                .int .w64 (BitVec.ofNat 64 i), .int .w64 (xs.getD (i - 1) 0#64)]⌝ ∗
      ptsTo ptr .full (u64ListBytes xs)
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased ipnsortU64Prog (ipnsortU64Ext pl xs stackNeed)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := ipnsortU64Ext pl xs stackNeed) (cfg := { tlsBase := 0#64 })
    (fn := ipnsortU64_l2) (ab := ab) (post := ipnsortPost ptr xs) (tailPost := ipnsortPost ptr xs)
    (onExit := fun o _ => onExit o) 4 inv (fun rem args ih => by
      refine sepExists_elim fun i => pure_sepConj_elim_left fun hInv => ?_
      rcases hInv with ⟨hiGe, hiLt, hRem, hAdj, rfl⟩
      rw [show xs.getD (i - 1) 0#64 = xs[i - 1]'(by omega) by
        simp [List.getD, List.getElem?_eq_getElem (by omega : i - 1 < xs.length)]]
      prog_enter; prog_steps_block
      refine wpOps_load_u64List (i := i)
        (by change ptr + (BitVec.ofNat 64 i <<< 3) = ptr + BitVec.ofNat 64 (8 * i)
            rw [bv64_ofNat_shl3 (by omega)]) hiLt ?_
      prog_steps_block
      split
      · exact ipnsort_blk8 hLenGe hLenBound (by omega) (fun h => by omega)
      · rename_i hLtCur
        have hCurLt : xs[i].toNat < xs[i - 1].toNat := by
          have : ¬ xs[i - 1].toNat ≤ xs[i].toNat := by simpa [BitVec.ule_iff_toNat_le] using hLtCur
          omega
        have hAdjNext : ∀ k (hk : k + 1 < xs.length), k + 1 < i + 1 →
            xs[k + 1].toNat < xs[k].toNat := fun k hk hki1 => by
          by_cases hki : k + 1 < i
          · exact hAdj k hk hki
          · have hkEq : k = i - 1 := by omega
            subst hkEq; simpa [show i - 1 + 1 = i by omega] using hCurLt
        prog_enter; prog_steps_block
        split
        · rename_i hNeLen
          have hiNextLt : i + 1 < xs.length := by
            rw [bv64_ofNat_add_one (by omega)] at hNeLen
            have hNe : BitVec.ofNat 64 xs.length ≠ BitVec.ofNat 64 (i + 1) := by
              simpa [evalCmpPred, L2.cmpPredInvert] using hNeLen
            have := bv64_ofNat_ne hNe; omega
          rw [bv64_ofNat_add_one (by omega)]
          refine Entails.trans ?_ (ih (xs.length - (i + 1)) _ (by omega))
          refine Entails.trans ?_ (sepExists_intro _ (i + 1))
          exact pure_sepConj_intro_left
            ⟨by omega, hiNextLt, rfl, hAdjNext, by simp [List.getElem?_eq_getElem hiLt]⟩
            (Entails.refl _)
        · rename_i hEqLen
          have hiNextEq : i + 1 = xs.length := by
            rw [bv64_ofNat_add_one (by omega)] at hEqLen
            have hEq : BitVec.ofNat 64 xs.length = BitVec.ofNat 64 (i + 1) := by
              simpa [evalCmpPred, L2.cmpPredInvert] using hEqLen
            exact ((bv64_ofNat_eq_iff (by omega) (by omega)).mp hEq).symm
          prog_enter; dsimp only [wpOps, wpTerm, envGetList, envGet]
          exact ipnsort_blk13 hLenGe hLenBound
            (Or.inr ⟨strictlyDescendingByKey_of_adj xs (fun k hk => hAdjNext k hk (by omega)),
              hAdj 0 (by omega) (by omega)⟩))
  intro rem i hiGe hiLt hRem hAdj
  refine Entails.trans ?_ (hLoop rem _)
  refine Entails.trans ?_ (sepExists_intro _ i)
  exact pure_sepConj_intro_left
    ⟨hiGe, hiLt, hRem, fun k _ hk => hAdj k hk,
      by simp [List.getElem?_eq_getElem (by omega : i - 1 < xs.length)]⟩ (Entails.refl _)

private theorem ipnsort_blk11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {xs : List (BitVec 64)} {stackNeed : Nat} {ptr isLess : BitVec 64}
    {ab : AllocaId → BitVec 64} (hLenGe : 2 ≤ xs.length) (hLenBound : xs.length < 2 ^ 60) :
    ∀ (rem i : Nat) (hiGe : 2 ≤ i) (hiLt : i < xs.length),
      rem = xs.length - i →
      (∀ k (hk : k + 1 < i), xs[k].toNat ≤ xs[k + 1].toNat) →
      ptsTo ptr .full (u64ListBytes xs) ⊢
        (ipnsortCtx onExit pl xs stackNeed ptr ab).wpBlk 11
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess,
           .int .w64 xs[1], .int .w64 xs[0],
           .int .w64 (BitVec.ofNat 64 i), .int .w64 (xs[i - 1]'(by omega))] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ i : Nat,
      ⌜2 ≤ i ∧ i < xs.length ∧ rem = xs.length - i ∧
        (∀ k (hk : k + 1 < xs.length), k + 1 < i → xs[k].toNat ≤ xs[k + 1].toNat) ∧
        args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess,
                .int .w64 (xs[1]'(by omega)), .int .w64 (xs[0]'(by omega)),
                .int .w64 (BitVec.ofNat 64 i), .int .w64 (xs.getD (i - 1) 0#64)]⌝ ∗
      ptsTo ptr .full (u64ListBytes xs)
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased ipnsortU64Prog (ipnsortU64Ext pl xs stackNeed)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := ipnsortU64Ext pl xs stackNeed) (cfg := { tlsBase := 0#64 })
    (fn := ipnsortU64_l2) (ab := ab) (post := ipnsortPost ptr xs) (tailPost := ipnsortPost ptr xs)
    (onExit := fun o _ => onExit o) 11 inv (fun rem args ih => by
      refine sepExists_elim fun i => pure_sepConj_elim_left fun hInv => ?_
      rcases hInv with ⟨hiGe, hiLt, hRem, hAdj, rfl⟩
      rw [show xs.getD (i - 1) 0#64 = xs[i - 1]'(by omega) by
        simp [List.getD, List.getElem?_eq_getElem (by omega : i - 1 < xs.length)]]
      prog_enter; prog_steps_block
      refine wpOps_load_u64List (i := i)
        (by change ptr + (BitVec.ofNat 64 i <<< 3) = ptr + BitVec.ofNat 64 (8 * i)
            rw [bv64_ofNat_shl3 (by omega)]) hiLt ?_
      prog_steps_block
      split
      · exact ipnsort_blk8 hLenGe hLenBound (by omega) (fun h => by omega)
      · rename_i hGeCur
        have hCurGe : xs[i - 1].toNat ≤ xs[i].toNat := by
          have : ¬ xs[i].toNat < xs[i - 1].toNat := by
            simpa [evalCmpPred, L2.cmpPredInvert, BitVec.ult_iff_toNat_lt] using hGeCur
          omega
        have hAdjNext : ∀ k (hk : k + 1 < xs.length), k + 1 < i + 1 →
            xs[k].toNat ≤ xs[k + 1].toNat := fun k hk hki1 => by
          by_cases hki : k + 1 < i
          · exact hAdj k hk hki
          · have hkEq : k = i - 1 := by omega
            subst hkEq; simpa [show i - 1 + 1 = i by omega] using hCurGe
        prog_enter; prog_steps_block
        split
        · rename_i hNeLen
          have hiNextLt : i + 1 < xs.length := by
            rw [bv64_ofNat_add_one (by omega)] at hNeLen
            have hNe : BitVec.ofNat 64 xs.length ≠ BitVec.ofNat 64 (i + 1) := by
              simpa [evalCmpPred, L2.cmpPredInvert] using hNeLen
            have := bv64_ofNat_ne hNe; omega
          rw [bv64_ofNat_add_one (by omega)]
          refine Entails.trans ?_ (ih (xs.length - (i + 1)) _ (by omega))
          refine Entails.trans ?_ (sepExists_intro _ (i + 1))
          exact pure_sepConj_intro_left
            ⟨by omega, hiNextLt, rfl, hAdjNext, by simp [List.getElem?_eq_getElem hiLt]⟩
            (Entails.refl _)
        · rename_i hEqLen
          have hiNextEq : i + 1 = xs.length := by
            rw [bv64_ofNat_add_one (by omega)] at hEqLen
            have hEq : BitVec.ofNat 64 xs.length = BitVec.ofNat 64 (i + 1) := by
              simpa [evalCmpPred, L2.cmpPredInvert] using hEqLen
            exact ((bv64_ofNat_eq_iff (by omega) (by omega)).mp hEq).symm
          exact ipnsort_blk13 hLenGe hLenBound
            (Or.inl ⟨sortedByKey_of_adj xs (fun k hk => hAdjNext k hk (by omega)),
              hAdj 0 (by omega) (by omega)⟩))
  intro rem i hiGe hiLt hRem hAdj
  refine Entails.trans ?_ (hLoop rem _)
  refine Entails.trans ?_ (sepExists_intro _ i)
  exact pure_sepConj_intro_left
    ⟨hiGe, hiLt, hRem, fun k _ hk => hAdj k hk,
      by simp [List.getElem?_eq_getElem (by omega : i - 1 < xs.length)]⟩ (Entails.refl _)

private theorem ipnsortU64_wp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (xs : List (BitVec 64)) (stackNeed : Nat) (args : List Val) :
    (V4CallSpec.ofCallSpecExact 0 3 0 (ipnsortU64Spec xs stackNeed)).pre args ⊢
      wpProgCall arm64V4Arch .erased ipnsortU64Prog (ipnsortU64Ext pl xs stackNeed)
        { tlsBase := 0#64 } (fun o _ => onExit o) ipnsortU64Sym 0 args
        ((V4CallSpec.ofCallSpecExact 0 3 0 (ipnsortU64Spec xs stackNeed)).post args) := by
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
  refine matchGprList_elim3 (Q := fun a =>
    wpProgCall arm64V4Arch .erased ipnsortU64Prog (ipnsortU64Ext pl xs stackNeed)
      { tlsBase := 0#64 } (fun o _ => onExit o) ipnsortU64Sym 0 a
      (fun rets => matchGprList 3 a fun xs₁ => matchGprList 0 rets fun rs =>
        (ipnsortU64Spec xs stackNeed).post (xs₁.map AbiVal.gpr) (rs.map AbiVal.gpr)))
    fun ptr len isLess => ?_
  dsimp only [matchGprList, ipnsortU64Spec, CallSpec.fn3_void, List.map,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hLen, hLenBound⟩ => ?_
  subst hLen
  prog_inline; intro ab _
  let c := ipnsortCtx onExit pl xs stackNeed ptr ab
  change ptsTo ptr .full (u64ListBytes xs) ⊢
    c.wpFn [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 isLess]
  prog_enter; prog_steps_block
  split
  · rename_i hLt2
    have hLenLt : xs.length < 2 := by
      simp [evalCmpPred, L2.cmpPredInvert, BitVec.ult_iff_toNat_lt,
        Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at hLt2
      exact hLt2
    exact ipnsort_blk16 (unstableSorted_of_lt_two hLenLt)
  · rename_i hGe2
    have hLenGe : 2 ≤ xs.length := by
      simp [evalCmpPred, L2.cmpPredInvert, BitVec.ult_iff_toNat_lt,
        Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at hGe2; omega
    prog_enter
    refine wpOps_load_u64List (i := 0) (by change ptr = ptr + 0#64; simp) (by omega) ?_
    prog_steps_block
    refine wpOps_load_u64List (i := 1) (by change ptr + 8#64 = ptr + 8#64; rfl) (by omega) ?_
    prog_steps_block
    have hTwoEq : BitVec.zeroExtend W.w64.bits 2#32 = BitVec.ofNat 64 2 := rfl
    split
    · rename_i hAsc01
      have h01 : xs[0].toNat ≤ xs[1].toNat := by simpa [BitVec.ule_iff_toNat_le] using hAsc01
      prog_enter; prog_steps_block
      split
      · rename_i hNe2
        have hGt2 : 2 < xs.length := by
          have hNe : BitVec.ofNat 64 xs.length ≠ BitVec.ofNat 64 2 := by
            simpa [evalCmpPred, L2.cmpPredInvert] using hNe2
          have := bv64_ofNat_ne hNe; omega
        prog_enter; prog_pure; prog_pure
        dsimp only [wpOps, wpTerm, envGetList, envGet]; rw [hTwoEq]
        exact ipnsort_blk11 hLenGe hLenBound (xs.length - 2) 2 (Nat.le_refl _) hGt2 rfl
          (fun k hk => by simpa [show k = 0 by omega] using h01)
      · rename_i hEq2
        have hLenEq2 : xs.length = 2 :=
          (bv64_ofNat_eq_iff (by omega) (by omega)).mp
            (by simpa [evalCmpPred, L2.cmpPredInvert] using hEq2)
        rw [hTwoEq]
        exact ipnsort_blk8 hLenGe hLenBound (by omega) fun _ =>
          Or.inl ⟨sortedByKey_of_adj xs (fun k hk => by simpa [show k = 0 by omega] using h01), h01⟩
    · rename_i hDesc01
      have h01 : xs[1].toNat < xs[0].toNat := by
        have : ¬ xs[0].toNat ≤ xs[1].toNat := by simpa [BitVec.ule_iff_toNat_le] using hDesc01
        omega
      prog_enter; prog_steps_block
      split
      · rename_i hEq2
        have hLenEq2 : xs.length = 2 :=
          (bv64_ofNat_eq_iff (by omega) (by omega)).mp (by simpa [beq_iff_eq] using hEq2)
        rw [hTwoEq]
        exact ipnsort_blk8 hLenGe hLenBound (by omega) fun _ =>
          Or.inr ⟨strictlyDescendingByKey_of_adj xs (fun k hk => by simpa [show k = 0 by omega] using h01), h01⟩
      · rename_i hNe2
        have hGt2 : 2 < xs.length := by
          have hNe : BitVec.ofNat 64 xs.length ≠ BitVec.ofNat 64 2 := by
            simpa [beq_iff_eq] using hNe2
          have := bv64_ofNat_ne hNe; omega
        prog_enter; prog_pure; prog_pure
        dsimp only [wpOps, wpTerm, envGetList, envGet]; rw [hTwoEq]
        exact ipnsort_blk4 hLenGe hLenBound (xs.length - 2) 2 (Nat.le_refl _) hGt2 rfl
          (fun k hk => by simpa [show k = 0 by omega] using h01)

/-! ## 4. Exported Public Theorems -/

public theorem ruststd_ipnsort_u64_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (stackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded ipnsortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded ipnsortU64CanonAtom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr canonQuicksortU64AtomId)
      (quicksortU64Spec xs none (Pure.ipnsortLimit xs.length) stackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr ipnsortU64CanonAtom.id)
      (ipnsortU64Spec xs stackNeed) := by
  have hExt := ipnsortU64Ext_sound xs stackNeed hQuick
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := ipnsortU64Ext pl xs stackNeed) (stackOf := fun _ => stackNeed)
    (sym := ipnsortU64Sym) (ccId := 0) (nArgs := 3) (nRets := 0) (sn := stackNeed)
    (fn := ipnsortU64_l2) (spec := ipnsortU64Spec xs stackNeed)
    hExt rfl rfl (Nat.le_refl _) ?_ (ipnsortU64_wp pl xs stackNeed)
  intro envCtx _ _ _ hEnvCalls
  have hAddr1 : (ipnsortU64Ext pl xs stackNeed).symAddr ipnsortU64Sym =
      pl.atomAddr ipnsortU64CanonAtom.id := rfl
  have hAddr0 : (ipnsortU64Ext pl xs stackNeed).symAddr 0 =
      pl.atomAddr canonQuicksortU64AtomId := rfl
  have hFrame : ipnsortU64_hints.frameSize + stackNeed = stackNeed := Nat.zero_add stackNeed
  have hLower := (ipnsortU64_lowerSoundWith onExit pl ctx envCtx stackNeed (fun _ => stackNeed)
    hCode hVen (fun _ _ => Nat.le_refl _) ?_).forget
  · rw [hFrame] at hLower
    change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr ipnsortU64CanonAtom.id) ctx envCtx
      (aapcs64CallConv 3 0 0 0 false) stackNeed .sysv ipnsortU64_l2 at hLower
    rwa [hAddr1]
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [ipnsortU64_hints, List.mem_singleton] at hMem
    subst hMem
    have hCall' := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
    rw [hAddr0] at hCall'
    exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hCall'⟩

public theorem ruststd_ipnsort_u64_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (quicksortId : AtomId)
    (xs : List (BitVec 64)) (stackNeed : Nat)
    (hMatch : isIpnsortU64Atom atom quicksortId = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortId)
      (quicksortU64Spec xs none (Pure.ipnsortLimit xs.length) stackNeed)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (ipnsortU64Spec xs stackNeed) := by
  let idMap := ipnsortIdMap2 canonIpnsortU64AtomId atom.id canonQuicksortU64AtomId quicksortId
  let pl' := pullPlacement0 pl idMap id
  have hBytes : atom.bytes = ipnsortU64CanonAtom.bytes := by
    simp only [isIpnsortU64Atom, Bool.and_eq_true, beq_iff_eq] at hMatch; exact hMatch.1.1
  have hRels : atom.relocs = ipnsortU64CanonAtom.relocs.map (remapReloc0 idMap id) := by
    simp only [isIpnsortU64Atom, Bool.and_eq_true, beq_iff_eq] at hMatch; exact hMatch.1.2
  have hAlign : Nat.max atom.align 4 % 4 = 0 := by
    simp only [isIpnsortU64Atom, Bool.and_eq_true, beq_iff_eq] at hMatch; exact hMatch.2
  have hid : atom.id = idMap ipnsortU64CanonAtom.id := by
    simp [idMap, ipnsortIdMap2, ipnsortU64CanonAtom, canonIpnsortU64AtomId]
  have hCode' : ctx ⊢ CodeAtomLoaded ipnsortU64CanonAtom pl' :=
    hCode.trans (codeAtomLoaded_of_retag0_match hid rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded ipnsortU64CanonAtom pl' :=
    hVen.trans (atomVeneersLoaded_of_retag0 hid hRels)
  have hQuick' : ctx ⊢ FnSpecAt onExit (pl'.atomAddr canonQuicksortU64AtomId)
      (quicksortU64Spec xs none (Pure.ipnsortLimit xs.length) stackNeed) := by
    simpa [pl', pullPlacement0, idMap, ipnsortIdMap2, canonIpnsortU64AtomId,
      canonQuicksortU64AtomId] using hQuick
  have hRes := ruststd_ipnsort_u64_canon_fnSpecAt (pl := pl') xs stackNeed hCode' hVen' hQuick'
  simpa [pl', pullPlacement0, idMap, ipnsortIdMap2, ipnsortU64CanonAtom,
    canonIpnsortU64AtomId] using hRes

public theorem ruststd_ipnsort_u64_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (quicksortId : AtomId)
    (xs : List (BitVec 64)) (stackNeed : Nat)
    (hMatch : isIpnsortU64Atom atom quicksortId = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hQuick : ctx ⊢ FnSpecAt onExit (pl.atomAddr quicksortId)
      (quicksortU64Spec xs none (Pure.ipnsortLimit xs.length) stackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (ipnsortU64Spec xs stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_ipnsort_u64_fnSpecAt atom quicksortId xs stackNeed hMatch hCode hVen hQuick)

end VerifiedLibraries.RustStd.Sort
