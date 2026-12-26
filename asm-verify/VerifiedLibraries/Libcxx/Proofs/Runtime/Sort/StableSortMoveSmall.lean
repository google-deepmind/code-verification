/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
public import VerifiedLibraries.Libcxx.Generated.StdStableSortMoveMov64Sp3Decomp
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortMoveCommon

/-!
# ProofLib V5 Proof of `std::__1::__stable_sort_move` Insertion-Sort-Move (`3 ≤ len ≤ 8`, `blk 8..30`)

Internal proof module (imported **privately** by `StableSortMove.lean`). Proves `blk8_ok`:
1. `blk24_ok`: move-assign `x` at `prevI + 64` into a moved-from hole (`blk 24 -> 26 -> 28 -> 30 -> 11`).
2. `blk16_ok`: inner shift loop (`blk 16 -> 17 -> 19 -> 21 -> 15 -> 16/23 -> 24`).
3. `blk12_ok`: outer insertion loop (`blk 12 -> 10/13 -> 11 -> 12/49`).
4. `blk8_ok`: entry block moving `xs[0]` into `buff` and initializing the `unique_ptr` guard.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdStableSortMoveMov64Sp3Decomp

private theorem bv64_add_off (base a b c : BitVec 64) (h : a + b = c) :
    base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

private theorem list_snoc_of_ne_nil {α : Type} :
    ∀ {xs : List α}, xs ≠ [] → ∃ pfx y, xs = pfx ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
      obtain ⟨pfx, z, hz⟩ := list_snoc_of_ne_nil (List.cons_ne_nil y rest)
      exact ⟨x :: pfx, z, by simp [hz]⟩

private theorem mov64Sp3At_open_blk13 (p : BitVec 64) (e : Movable64Sp3Val) :
    Movable64Sp3At p e =
      (ptsToU128 p .full (e.c0 ++ e.p0) ∗
       ptsToU64 (p + 16#64) .full e.w2 ∗
       ptsToU128 (p + 24#64) .full (e.c3 ++ e.p3) ∗
       ptsToU64 (p + 40#64) .full e.p5 ∗
       ptsToU64 (p + 48#64) .full e.c5 ∗
       ptsToU32 (p + 56#64) .full e.w7 ∗
       ptsToUninit (p + 60#64) 4) := by
  rw [mov64Sp3At_open8 p e, ← ptsToU64_pair_eq_ptsToU128 p e.p0 e.c0,
      ← ptsToU64_pair_off p (by decide : 24#64 + 8#64 = 32#64) e.p3 e.c3]
  sep_perm

private theorem ptsToUninit64_split_blk13 (p : BitVec 64) :
    ptsToUninit (p + 64#64) 64 =
      (ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 8 ∗
       ptsToUninit (p + 88#64) 16 ∗ ptsToUninit (p + 104#64) 8 ∗
       ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 4 ∗
       ptsToUninit (p + 124#64) 4) := by
  have h := ptsToUninit_mov64Sp3_split_slot (p + 64#64)
  have h16 : ptsToUninit (p + 64#64 + 40#64) 16 =
      (ptsToUninit (p + 64#64 + 40#64) 8 ∗ ptsToUninit (p + 64#64 + 40#64 + 8#64) 8) :=
    ptsToUninit_add (addr := p + 64#64 + 40#64) (m := 8) (n := 8) (by omega)
  rw [h, h16]
  simp only [bv64_add_off p 64#64 16#64 80#64 (by decide),
    bv64_add_off p 64#64 24#64 88#64 (by decide),
    bv64_add_off p 64#64 40#64 104#64 (by decide),
    bv64_add_off p 104#64 8#64 112#64 (by decide),
    bv64_add_off p 64#64 56#64 120#64 (by decide),
    bv64_add_off p 64#64 60#64 124#64 (by decide)]
  sep_perm

private theorem mov64Sp3At_open_shift64 (p : BitVec 64) (e : Movable64Sp3Val) :
    Movable64Sp3At (p + 64#64) e =
      (ptsToU64 (p + 64#64) .full e.p0 ∗
       ptsToU64 (p + 72#64) .full e.c0 ∗
       ptsToU64 (p + 80#64) .full e.w2 ∗
       ptsToU64 (p + 88#64) .full e.p3 ∗
       ptsToU64 (p + 96#64) .full e.c3 ∗
       ptsToU64 (p + 104#64) .full e.p5 ∗
       ptsToU64 (p + 112#64) .full e.c5 ∗
       ptsToU32 (p + 120#64) .full e.w7 ∗
       ptsToUninit (p + 124#64) 4) := by
  rw [mov64Sp3At_open8 (p + 64#64) e]
  simp only [bv64_add_off p 64#64 8#64 72#64 (by decide),
    bv64_add_off p 64#64 16#64 80#64 (by decide),
    bv64_add_off p 64#64 24#64 88#64 (by decide),
    bv64_add_off p 64#64 32#64 96#64 (by decide),
    bv64_add_off p 64#64 40#64 104#64 (by decide),
    bv64_add_off p 64#64 48#64 112#64 (by decide),
    bv64_add_off p 64#64 56#64 120#64 (by decide),
    bv64_add_off p 64#64 60#64 124#64 (by decide)]

private theorem ptsToUninit64_split8_shift64 (p : BitVec 64) :
    ptsToUninit (p + 64#64) 64 =
      (ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 8 ∗
       ptsToUninit (p + 80#64) 8 ∗ ptsToUninit (p + 88#64) 8 ∗
       ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 8 ∗
       ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 4 ∗
       ptsToUninit (p + 124#64) 4) := by
  rw [ptsToUninit64_split8 (p + 64#64)]
  simp only [bv64_add_off p 64#64 8#64 72#64 (by decide),
    bv64_add_off p 64#64 16#64 80#64 (by decide),
    bv64_add_off p 64#64 24#64 88#64 (by decide),
    bv64_add_off p 64#64 32#64 96#64 (by decide),
    bv64_add_off p 64#64 40#64 104#64 (by decide),
    bv64_add_off p 64#64 48#64 112#64 (by decide),
    bv64_add_off p 64#64 56#64 120#64 (by decide),
    bv64_add_off p 64#64 60#64 124#64 (by decide)]

/-- `blk 24 -> 26 -> 28 -> 30 -> 11`: move-assign `x` at `prevI + 64#64` into a moved-from slot
    `hole` (`h.isMovedFrom`), leaving `prevI + 64#64` moved-from (`x.movedFrom`) and `hole` holding `x`,
    then jumping to `blk 11`. -/
private theorem blk24_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    (buff prevI last lastOut hole : BitVec 64)
    (x h : Movable64Sp3Val) (hmf : h.isMovedFrom) :
    Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3At hole h ∗
    (Movable64Sp3At (prevI + 64#64) x.movedFrom ∗ Movable64Sp3At hole x -∗
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 11
        [.int .w64 buff, .int .w64 last, .int .w64 (ab 0 + 32#64),
         .int .w64 lastOut, .int .w64 (prevI + 64#64)]) ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 24
        [.int .w64 buff, .int .w64 prevI, .int .w64 last, .int .w64 (ab 0 + 32#64),
         .int .w64 lastOut, .int .w64 (prevI + 64#64), .int .w64 hole] := by
  rcases hmf with ⟨hc0, hc3, hc5⟩
  let K := Movable64Sp3At (prevI + 64#64) x.movedFrom ∗ Movable64Sp3At hole x -∗
    (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 11
      [.int .w64 buff, .int .w64 last, .int .w64 (ab 0 + 32#64),
       .int .w64 lastOut, .int .w64 (prevI + 64#64)]
  have hPre : Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3At hole h ∗ K =
      (ptsToU64 (prevI + 64#64) .full x.p0 ∗ ptsToU64 (prevI + 72#64) .full x.c0 ∗
       ptsToU64 (prevI + 80#64) .full x.w2 ∗ ptsToU64 (prevI + 88#64) .full x.p3 ∗
       ptsToU64 (prevI + 96#64) .full x.c3 ∗ ptsToU64 (prevI + 104#64) .full x.p5 ∗
       ptsToU64 (prevI + 112#64) .full x.c5 ∗ ptsToU32 (prevI + 120#64) .full x.w7 ∗
       ptsToUninit (prevI + 124#64) 4) ∗
      (ptsToU64 hole .full h.p0 ∗ ptsToU64 (hole + 8#64) .full 0#64 ∗
       ptsToU64 (hole + 16#64) .full h.w2 ∗ ptsToU64 (hole + 24#64) .full h.p3 ∗
       ptsToU64 (hole + 32#64) .full 0#64 ∗ ptsToU64 (hole + 40#64) .full h.p5 ∗
       ptsToU64 (hole + 48#64) .full 0#64 ∗ ptsToU32 (hole + 56#64) .full h.w7 ∗
       ptsToUninit (hole + 60#64) 4) ∗ K := by
    rw [mov64Sp3At_open_shift64 prevI x, mov64Sp3At_open8 hole h, hc0, hc3, hc5]
  refine Entails.trans (Entails.of_eq hPre) ?_
  prog_steps_block
  rw [ptsToU64_pair_off_r prevI (by decide : 64#64 + 8#64 = 72#64)]
  prog_steps_block
  prog_steps_block
  rw [ptsToU64_pair_off_r prevI (by decide : 88#64 + 8#64 = 96#64)]
  prog_steps_block
  prog_steps_block
  rw [ptsToU64_pair_off_r prevI (by decide : 104#64 + 8#64 = 112#64)]
  prog_steps_block
  prog_steps_block
  refine Entails.trans (Entails.of_eq (Q :=
      K ∗ (Movable64Sp3At (prevI + 64#64) x.movedFrom ∗ Movable64Sp3At hole x)) ?_)
    (sepImp_elim (Entails.refl _))
  rw [mov64Sp3At_open_shift64 prevI x.movedFrom, mov64Sp3At_open8 hole x]
  simp only [Movable64Sp3Val.movedFrom, ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq,
    val_encodeLE_w128_eq,
    ptsTo_leBytes128_zero_off prevI (by decide : 64#64 + 8#64 = 72#64),
    ptsTo_leBytes128_zero_off prevI (by decide : 88#64 + 8#64 = 96#64),
    ptsTo_leBytes128_zero_off prevI (by decide : 104#64 + 8#64 = 112#64)]
  unfold ptsToU64 ptsToU32; sep_perm

/-- `blk 16 -> 17 -> 19 -> 21 -> 15 -> 16/23 -> 24`: inner shift loop shifting `pfx` right while
    `lt x pfxLast = true`, then move-assigning `x` into the resulting moved-from hole. -/
private theorem blk16_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} (hord : StrictWeakOrder lt)
    (buff prevI last lastOut : BitVec 64) (x : Movable64Sp3Val) (hvx : valid x) :
    ∀ (k : Nat) (pfx sfx : List Movable64Sp3Val) (h : Movable64Sp3Val),
      pfx.length = k → 0 < k → k < 2 ^ 56 →
      h.isMovedFrom →
      SortedBy lt (pfx ++ sfx) →
      (∀ z ∈ pfx, valid z) →
      (∀ z ∈ sfx, lt x z = true) →
      Movable64Sp3At (prevI + 64#64) x ∗
      Movable64Sp3Array buff pfx ∗
      Movable64Sp3At (buff + BitVec.ofNat 64 (64 * k)) h ∗
      Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k + 1))) sfx ∗
      cmpMem ∗
      (Movable64Sp3At (prevI + 64#64) x.movedFrom ∗
        Movable64Sp3Array buff (stableInsertRight lt x (pfx ++ sfx)) ∗ cmpMem -∗
        (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 11
          [.int .w64 buff, .int .w64 last, .int .w64 (ab 0 + 32#64),
           .int .w64 lastOut, .int .w64 (prevI + 64#64)]) ⊢
        (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 16
          [.int .w64 buff, .int .w64 prevI, .int .w64 last, .int .w64 (ab 0 + 32#64),
           .int .w64 lastOut, .int .w64 (prevI + 64#64),
           .int .w64 (buff + BitVec.ofNat 64 (64 * k))] := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hpos; omega
  | succ k' ih =>
    intro pfx sfx h hLen _ hBound hmf hSorted hValPfx hLtSfx
    have hne : pfx ≠ [] := fun hn => by simp [hn] at hLen
    obtain ⟨pfx', y, rfl⟩ := list_snoc_of_ne_nil hne
    have hLen' : pfx'.length = k' := by simp at hLen; omega
    let hole := buff + BitVec.ofNat 64 (64 * (k' + 1))
    let prevSlot := buff + BitVec.ofNat 64 (64 * k')
    have hPrevEq : hole - 64#64 = prevSlot := by
      dsimp only [hole, prevSlot]
      rw [show 64 * (k' + 1) = 64 * k' + 64 by omega]; bv_omega
    have hNeg64 : hole + 18446744073709551552#64 = prevSlot := by
      dsimp only [hole, prevSlot]
      rw [show 64 * (k' + 1) = 64 * k' + 64 by omega]; bv_omega
    have hNeg48 : hole + 18446744073709551568#64 = prevSlot + 16#64 := by
      dsimp only [hole, prevSlot]
      rw [show 64 * (k' + 1) = 64 * k' + 64 by omega]; bv_omega
    have hNeg40 : hole + 18446744073709551576#64 = prevSlot + 24#64 := by
      dsimp only [hole, prevSlot]
      rw [show 64 * (k' + 1) = 64 * k' + 64 by omega]; bv_omega
    have hNeg32 : hole + 18446744073709551584#64 = prevSlot + 32#64 := by
      dsimp only [hole, prevSlot]
      rw [show 64 * (k' + 1) = 64 * k' + 64 by omega]; bv_omega
    have hNeg24 : hole + 18446744073709551592#64 = prevSlot + 40#64 := by
      dsimp only [hole, prevSlot]
      rw [show 64 * (k' + 1) = 64 * k' + 64 by omega]; bv_omega
    have hNeg8 : hole + 18446744073709551608#64 = prevSlot + 56#64 := by
      dsimp only [hole, prevSlot]
      rw [show 64 * (k' + 1) = 64 * k' + 64 by omega]; bv_omega
    let K := Movable64Sp3At (prevI + 64#64) x.movedFrom ∗
      Movable64Sp3Array buff (stableInsertRight lt x ((pfx' ++ [y]) ++ sfx)) ∗ cmpMem -∗
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 11
        [.int .w64 buff, .int .w64 last, .int .w64 (ab 0 + 32#64),
         .int .w64 lastOut, .int .w64 (prevI + 64#64)]
    have hSplitPfx : Movable64Sp3Array buff (pfx' ++ [y]) =
        (Movable64Sp3Array buff pfx' ∗ Movable64Sp3At prevSlot y) := by
      rw [mov64Sp3Array_snoc, hLen']
    refine Entails.trans (Entails.of_eq (by
      rw [hSplitPfx]; sep_perm) : _ ⊢
      Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3At prevSlot y ∗ cmpMem ∗
      (Movable64Sp3Array buff pfx' ∗ Movable64Sp3At hole h ∗
       Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k' + 1 + 1))) sfx ∗ K)) ?_
    prog_steps_block
    refine wpMove_call_cmp (prevI + 64#64) prevSlot x y
      (by simp [envGetList, envGet]; exact hPrevEq) hvx (hValPfx y (by simp)) fun r0 hRes => ?_
    prog_steps_block
    rw [ssm_bv64_and1_eq_zero_iff r0 (lt x y) hRes]
    cases hLt : lt x y
    · -- `lt x y = false`: insert `x` into `hole` via `blk 24`!
      simp only [Bool.not_false, ↓reduceIte]
      have hIns : stableInsertRight lt x ((pfx' ++ [y]) ++ sfx) = pfx' ++ y :: x :: sfx := by
        rw [List.append_assoc, List.singleton_append] at hSorted ⊢
        exact stableInsertRight_split_mid hord hSorted hLt hLtSfx
      refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
        Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3At hole h ∗
        (Movable64Sp3Array buff pfx' ∗ Movable64Sp3At prevSlot y ∗
         Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k' + 1 + 1))) sfx ∗ cmpMem ∗ K)) ?_
      refine Entails.trans ?_ (blk24_ok buff prevI last lastOut hole x h hmf)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
      have hJoin :
          Movable64Sp3Array buff pfx' ∗ Movable64Sp3At prevSlot y ∗
          Movable64Sp3At hole x ∗
          Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k' + 1 + 1))) sfx =
          Movable64Sp3Array buff (stableInsertRight lt x ((pfx' ++ [y]) ++ sfx)) := by
        rw [hIns, mov64Sp3Array_append, hLen', mov64Sp3Array_cons, mov64Sp3Array_cons]
        have h1 : prevSlot + 64#64 = hole := by dsimp only [prevSlot, hole]; bv_omega
        have h2 : hole + 64#64 = buff + BitVec.ofNat 64 (64 * (k' + 1 + 1)) := by
          dsimp only [hole]; bv_omega
        rw [h1, h2]
      refine Entails.trans (Entails.of_eq (by
        rw [← hJoin]; sep_perm) : _ ⊢
        K ∗ (Movable64Sp3At (prevI + 64#64) x.movedFrom ∗
          Movable64Sp3Array buff (stableInsertRight lt x ((pfx' ++ [y]) ++ sfx)) ∗ cmpMem)) ?_
      exact sepImp_elim (Entails.refl _)
    · -- `lt x y = true`: `blk 17 -> 19 -> 21 -> 15`, shift `y` from `prevSlot` into moved-from `hole`!
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hmf with ⟨hc0, hc3, hc5⟩
      have hOpenShift :
          Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3At prevSlot y ∗ cmpMem ∗
          (Movable64Sp3Array buff pfx' ∗ Movable64Sp3At hole h ∗
           Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k' + 1 + 1))) sfx ∗ K) =
          (ptsToU64 prevSlot .full y.p0 ∗ ptsToU64 (prevSlot + 8#64) .full y.c0 ∗
           ptsToU64 (prevSlot + 16#64) .full y.w2 ∗ ptsToU64 (prevSlot + 24#64) .full y.p3 ∗
           ptsToU64 (prevSlot + 32#64) .full y.c3 ∗ ptsToU64 (prevSlot + 40#64) .full y.p5 ∗
           ptsToU64 (prevSlot + 48#64) .full y.c5 ∗ ptsToU32 (prevSlot + 56#64) .full y.w7 ∗
           ptsToUninit (prevSlot + 60#64) 4) ∗
          (ptsToU64 hole .full h.p0 ∗ ptsToU64 (hole + 8#64) .full 0#64 ∗
           ptsToU64 (hole + 16#64) .full h.w2 ∗ ptsToU64 (hole + 24#64) .full h.p3 ∗
           ptsToU64 (hole + 32#64) .full 0#64 ∗ ptsToU64 (hole + 40#64) .full h.p5 ∗
           ptsToU64 (hole + 48#64) .full 0#64 ∗ ptsToU32 (hole + 56#64) .full h.w7 ∗
           ptsToUninit (hole + 60#64) 4) ∗
          Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3Array buff pfx' ∗
          Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k' + 1 + 1))) sfx ∗ cmpMem ∗ K := by
        rw [mov64Sp3At_open8 prevSlot y, mov64Sp3At_open8 hole h, hc0, hc3, hc5]
        sep_perm
      refine Entails.trans (Entails.of_eq hOpenShift) ?_
      rw [hPrevEq]
      -- blk 17: normalize hole + (-64) = prevSlot, step through blk 17 -> 19
      prog_steps_block
      rw [hNeg64]
      prog_steps_block
      -- blk 19: pair (prevSlot+16, +24) and (hole+16, +24) for q0 load/store, then (prevSlot+24, +32) for stp xzr
      prog_steps_block
      rw [hNeg48, ptsToU64_pair_off_r prevSlot (by decide : 16#64 + 8#64 = 24#64)]
      prog_steps_block
      rw [hNeg40, ← ptsToU64_pair_off_r prevSlot (by decide : 16#64 + 8#64 = 24#64),
          ptsToU64_pair_off_r prevSlot (by decide : 24#64 + 8#64 = 32#64),
          ptsToU64_pair_off_r hole (by decide : 16#64 + 8#64 = 24#64)]
      prog_steps_block
      -- blk 21: normalize hole + (-24) = prevSlot + 40, step through blk 21 -> 15
      prog_steps_block
      rw [hNeg24, bv64_add_off prevSlot 40#64 8#64 48#64 (by decide)]
      prog_steps_block
      rw [ptsToU64_pair_off_r prevSlot (by decide : 40#64 + 8#64 = 48#64)]
      prog_steps_block
      -- blk 15: copy w7 (`hole + 56`) from `prevSlot + 56` and branch on `prevSlot == buff`
      prog_steps_block
      have hCloseShift :
          (ptsTo (hole + 56#64) .full (Val.encodeLE .w32 (.int .w32 y.w7)) ∗
           ptsTo (hole + 48#64) .full (leBytes64 y.c5) ∗
           ptsTo (hole + 40#64) .full (leBytes64 y.p5) ∗
           ptsTo (prevSlot + 40#64) .full (leBytes128 0#128) ∗
           ptsTo (hole + 32#64) .full (leBytes64 y.c3) ∗
           ptsTo (hole + 16#64) .full (leBytes128 (y.p3 ++ y.w2)) ∗
           ptsTo (prevSlot + 24#64) .full (leBytes128 0#128) ∗
           ptsTo (hole + 8#64) .full (leBytes64 y.c0) ∗
           ptsTo hole .full (leBytes64 y.p0) ∗
           ptsTo prevSlot .full (leBytes128 0#128) ∗
           ptsToU64 (prevSlot + 16#64) .full y.w2 ∗
           ptsToU32 (prevSlot + 56#64) .full y.w7 ∗
           ptsToUninit (prevSlot + 60#64) 4 ∗
           ptsToUninit (hole + 60#64) 4) =
          (Movable64Sp3At prevSlot y.movedFrom ∗ Movable64Sp3At hole y) := by
        rw [mov64Sp3At_open8 prevSlot y.movedFrom, mov64Sp3At_open8 hole y]
        have hPair16 : ptsTo (hole + 16#64) .full (leBytes128 (y.p3 ++ y.w2)) =
            (ptsToU64 (hole + 16#64) .full y.w2 ∗ ptsToU64 (hole + 24#64) .full y.p3) := by
          rw [ptsTo_leBytes128_pair, show hole + 16#64 + 8#64 = hole + 24#64 by bv_omega]
        rw [hPair16]
        simp only [Movable64Sp3Val.movedFrom, ptsTo_encodeLE_w32_eq,
          ptsTo_leBytes128_zero prevSlot,
          ptsTo_leBytes128_zero_off prevSlot (by decide : 24#64 + 8#64 = 32#64),
          ptsTo_leBytes128_zero_off prevSlot (by decide : 40#64 + 8#64 = 48#64)]
        unfold ptsToU64 ptsToU32; sep_perm
      have hPrevEqBuff : (prevSlot == buff) = decide (k' = 0) := by
        have h0 : buff = buff + BitVec.ofNat 64 (64 * 0) := by bv_omega
        conv => lhs; arg 2; rw [h0]
        exact bv64_add_64_mul_eq_iff (by omega) (by omega)
      rw [hPrevEqBuff]
      cases k' with
      | zero =>
        simp only [decide_true, ↓reduceIte]
        prog_steps_block
        have hNil : pfx' = [] := List.eq_nil_of_length_eq_zero hLen'
        subst hNil
        have hIns : stableInsertRight lt x (([] ++ [y]) ++ sfx) = x :: y :: sfx := by
          simp only [List.nil_append, List.singleton_append]
          refine stableInsertRight_of_all_lt fun z hz => ?_
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hLt
          · exact hLtSfx z hz'
        have hPrev0 : prevSlot = buff := by dsimp only [prevSlot]; bv_omega
        refine Entails.trans (Entails.of_eq (Q :=
            Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3At buff y.movedFrom ∗
            (Movable64Sp3At hole y ∗
             Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (0 + 1 + 1))) sfx ∗ cmpMem ∗ K)) ?_) ?_
        · rw [show Movable64Sp3At buff y.movedFrom = Movable64Sp3At prevSlot y.movedFrom by rw [hPrev0],
              show
                (Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3At prevSlot y.movedFrom ∗
                  (Movable64Sp3At hole y ∗
                   Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (0 + 1 + 1))) sfx ∗ cmpMem ∗ K)) =
                ((Movable64Sp3At prevSlot y.movedFrom ∗ Movable64Sp3At hole y) ∗
                 Movable64Sp3At (prevI + 64#64) x ∗
                 Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (0 + 1 + 1))) sfx ∗ cmpMem ∗ K) by sep_perm,
              ← hCloseShift]
          simp only [Movable64Sp3Array, emp_sepConj]; sep_perm
        refine Entails.trans ?_ (blk24_ok buff prevI last lastOut buff x y.movedFrom
          (mov64Sp3Val_movedFrom_isMovedFrom y))
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
        have hJoin : Movable64Sp3At buff x ∗ Movable64Sp3At hole y ∗
            Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (0 + 1 + 1))) sfx =
            Movable64Sp3Array buff (stableInsertRight lt x (([] ++ [y]) ++ sfx)) := by
          rw [hIns, mov64Sp3Array_cons, mov64Sp3Array_cons]
          have h1 : buff + 64#64 = hole := rfl
          have h2 : hole + 64#64 = buff + BitVec.ofNat 64 (64 * (0 + 1 + 1)) := by
            dsimp only [hole]; bv_omega
          rw [h1, h2]
        refine Entails.trans (Entails.of_eq (by
          rw [← hJoin]; sep_perm) : _ ⊢
          K ∗ (Movable64Sp3At (prevI + 64#64) x.movedFrom ∗
            Movable64Sp3Array buff (stableInsertRight lt x (([] ++ [y]) ++ sfx)) ∗ cmpMem)) ?_
        exact sepImp_elim (Entails.refl _)
      | succ k'' =>
        simp only [Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (ih pfx' (y :: sfx) y.movedFrom hLen' (by omega) (by omega)
          (mov64Sp3Val_movedFrom_isMovedFrom y)
          (by simpa [List.append_assoc] using hSorted)
          (fun z hz => hValPfx z (List.mem_append_left _ hz))
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hLt
            · exact hLtSfx z hz'))
        have hSfxJoin :
            Movable64Sp3At hole y ∗
            Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k'' + 1 + 1 + 1))) sfx =
            Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k'' + 1 + 1))) (y :: sfx) := by
          rw [mov64Sp3Array_cons]
          have h1 : buff + BitVec.ofNat 64 (64 * (k'' + 1 + 1)) + 64#64 =
              buff + BitVec.ofNat 64 (64 * (k'' + 1 + 1 + 1)) := bv64_add_64_mul_succ buff _
          rw [h1]
        have hEqList : (pfx' ++ [y]) ++ sfx = pfx' ++ y :: sfx := by simp [List.append_assoc]
        refine Entails.of_eq ?_
        rw [← hSfxJoin, ← hEqList]
        rw [show
            (Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3Array buff pfx' ∗
              Movable64Sp3At prevSlot y.movedFrom ∗
              (Movable64Sp3At hole y ∗ Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k'' + 1 + 1 + 1))) sfx) ∗
              cmpMem ∗ K) =
            ((Movable64Sp3At prevSlot y.movedFrom ∗ Movable64Sp3At hole y) ∗
             Movable64Sp3At (prevI + 64#64) x ∗ Movable64Sp3Array buff pfx' ∗
             Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * (k'' + 1 + 1 + 1))) sfx ∗ cmpMem ∗ K) by sep_perm,
            ← hCloseShift]
        sep_perm

/-- `blk 12 -> 10/13 -> 11 -> 12/49`: outer insertion-sort-move loop inserting `rem` left-to-right
    into the already-sorted prefix `out` in `[buff, buff + 64 * out.length)`. -/
private theorem blk12_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (hord : StrictWeakOrder lt) (buff : BitVec 64) :
    ∀ (rem out : List Movable64Sp3Val) (prevI cnt : BitVec 64),
      0 < rem.length → 0 < out.length →
      out.length + rem.length < 2 ^ 56 →
      SortedBy lt out →
      (∀ z ∈ out, valid z) → (∀ z ∈ rem, valid z) →
      GuardStack ab buff cnt ∗
      Movable64Sp3Array buff out ∗
      ptsToUninit (buff + BitVec.ofNat 64 (64 * out.length)) (64 * rem.length) ∗
      Movable64Sp3Array (prevI + 64#64) rem ∗
      cmpMem ∗
      (ptsToUninit (ab 0) 32 ∗
        Movable64Sp3MovedArray (prevI + 64#64) rem.length ∗
        Movable64Sp3Array buff (rem.foldl (fun a x => stableInsertRight lt x a) out) ∗
        cmpMem -∗ |==> Q) ⊢
        (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 12
          [.int .w64 buff, .int .w64 prevI,
           .int .w64 (prevI + 64#64 + BitVec.ofNat 64 (64 * rem.length)),
           .int .w64 (ab 0 + 32#64),
           .int .w64 (buff + BitVec.ofNat 64 (64 * (out.length - 1))),
           .int .w64 (prevI + 64#64)] := by
  intro rem
  induction rem with
  | nil => intro _ _ _ hpos; simp at hpos
  | cons x rest ih =>
    intro out prevI cnt _ hOutPos hBound hOutSorted hValOut hValRem
    have hOutNe : out ≠ [] := fun hn => by simp [hn] at hOutPos
    obtain ⟨init, y, rfl⟩ := list_snoc_of_ne_nil hOutNe
    let lastOut := buff + BitVec.ofNat 64 (64 * init.length)
    let curI := prevI + 64#64
    let last := curI + BitVec.ofNat 64 (64 * (rest.length + 1))
    let out' := stableInsertRight lt x (init ++ [y])
    have hOutLen : (init ++ [y]).length = init.length + 1 := by simp
    have hOutLenSub : (init ++ [y]).length - 1 = init.length := by simp
    have hOut'Len : out'.length = init.length + 2 := by
      dsimp only [out']; rw [stableInsertRight_length]; simp
    have hOut'Sorted : SortedBy lt out' := stableInsertRight_sorted hord hOutSorted
    have hValOut' : ∀ z ∈ out', valid z := fun z hz => by
      rcases stableInsertRight_mem.mp hz with hEq | hz'
      · rw [hEq]; exact hValRem x (List.mem_cons_self ..)
      · exact hValOut z hz'
    let W := ptsToUninit (ab 0) 32 ∗
      Movable64Sp3MovedArray curI (rest.length + 1) ∗
      Movable64Sp3Array buff ((x :: rest).foldl (fun a e => stableInsertRight lt e a) (init ++ [y])) ∗
      cmpMem -∗ |==> Q
    -- Shared continuation at `blk 11` once `x` has been inserted into `buff` as `out'` and `curI` is moved-from.
    have hBlk11 :
        GuardStack ab buff (cnt + 1#64) ∗
        Movable64Sp3At curI x.movedFrom ∗
        Movable64Sp3Array buff out' ∗
        ptsToUninit (buff + BitVec.ofNat 64 (64 * (init.length + 2))) (64 * rest.length) ∗
        Movable64Sp3Array (curI + 64#64) rest ∗ cmpMem ∗ W ⊢
        (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 11
          [.int .w64 buff, .int .w64 last, .int .w64 (ab 0 + 32#64),
           .int .w64 lastOut, .int .w64 curI] := by
      prog_steps_block
      have hDone : (curI + 64#64 == last) = decide (rest.length = 0) := by
        dsimp only [last]
        have h1 : curI + 64#64 = curI + BitVec.ofNat 64 (64 * 1) := by bv_omega
        rw [h1, bv64_add_64_mul_eq_iff (by omega) (by simp at hBound; omega)]
        by_cases h : rest.length = 0 <;> simp [h]
      rw [hDone]
      cases rest with
      | nil =>
        simp only [List.length_nil, decide_true, ↓reduceIte]
        refine Entails.trans ?_ (blk49_bupd_ok hPost buff (cnt + 1#64))
        refine Entails.trans (Entails.of_eq (Q := GuardStack ab buff (cnt + 1#64) ∗
            (Movable64Sp3At curI x.movedFrom ∗ Movable64Sp3Array buff out' ∗ cmpMem ∗ W)) ?_)
          (sepConj_mono_right _ (sepImp_intro ?_))
        · simp only [Movable64Sp3Array, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]
        · refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
            Movable64Sp3At curI x.movedFrom ∗
            (ptsToUninit (ab 0) 32 ∗ Movable64Sp3Array buff out' ∗ cmpMem ∗ W)) ?_
          refine Entails.trans (sepConj_mono_left _
            (mov64Sp3MovedArray_of_single curI x.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom x))) ?_
          refine Entails.trans (Entails.of_eq (by
            dsimp only [W, out']; simp only [List.foldl_cons, List.foldl_nil]; sep_perm) : _ ⊢
            W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray curI 1 ∗
              Movable64Sp3Array buff out' ∗ cmpMem)) ?_
          exact sepImp_elim (Entails.refl _)
      | cons x' rest' =>
        simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hLast' : last = curI + 64#64 + BitVec.ofNat 64 (64 * (x' :: rest').length) := by
          dsimp only [last]
          have h1 : 64 * ((x' :: rest').length + 1) = 64 + 64 * (x' :: rest').length := by omega
          rw [h1]; bv_omega
        have hLastOut' : lastOut + 64#64 = buff + BitVec.ofNat 64 (64 * (out'.length - 1)) := by
          dsimp only [lastOut]; rw [hOut'Len]; bv_omega
        rw [hLast', hLastOut']
        refine Entails.trans ?_ (ih out' curI (cnt + 1#64) (by simp) (by omega)
          (by simp only [List.length_cons, List.length_append] at hBound ⊢; omega)
          hOut'Sorted hValOut'
          (fun z hz => hValRem z (List.mem_cons_of_mem x hz)))
        refine Entails.trans (Entails.of_eq (Q :=
            GuardStack ab buff (cnt + 1#64) ∗
            Movable64Sp3Array buff out' ∗
            ptsToUninit (buff + BitVec.ofNat 64 (64 * out'.length)) (64 * (x' :: rest').length) ∗
            Movable64Sp3Array (curI + 64#64) (x' :: rest') ∗ cmpMem ∗
            (Movable64Sp3At curI x.movedFrom ∗ W)) ?_)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
        · rw [hOut'Len]; simp only [List.length_cons]; sep_perm
        · have hCons := mov64Sp3MovedArray_cons_at curI x.movedFrom (rest'.length + 1)
            (mov64Sp3Val_movedFrom_isMovedFrom x)
          refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
            (Movable64Sp3At curI x.movedFrom ∗ Movable64Sp3MovedArray (curI + 64#64) (rest'.length + 1)) ∗
            (ptsToUninit (ab 0) 32 ∗
              Movable64Sp3Array buff ((x' :: rest').foldl (fun a e => stableInsertRight lt e a) out') ∗
              cmpMem ∗ W)) ?_
          refine Entails.trans (sepConj_mono_left _ hCons) ?_
          refine Entails.trans (Entails.of_eq (by
            simp only [List.foldl_cons]; sep_perm) : _ ⊢
            W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray curI (rest'.length + 1 + 1) ∗
              Movable64Sp3Array buff ((x :: x' :: rest').foldl (fun a e => stableInsertRight lt e a) (init ++ [y])) ∗
              cmpMem)) ?_
          exact sepImp_elim (Entails.refl _)
    -- Now step `blk 12`: compare `curI` (`x`) with `lastOut` (`y`).
    rw [hOutLenSub]
    have hNextOut : buff + BitVec.ofNat 64 (64 * (init.length + 1)) = lastOut + 64#64 := by
      dsimp only [lastOut]; bv_omega
    have hNextOut2 : lastOut + 64#64 + 64#64 = buff + BitVec.ofNat 64 (64 * (init.length + 2)) := by
      dsimp only [lastOut]; bv_omega
    have hPre12 :
        GuardStack ab buff cnt ∗ Movable64Sp3Array buff (init ++ [y]) ∗
        ptsToUninit (buff + BitVec.ofNat 64 (64 * (init ++ [y]).length)) (64 * (x :: rest).length) ∗
        Movable64Sp3Array curI (x :: rest) ∗ cmpMem ∗ W =
        Movable64Sp3At curI x ∗ Movable64Sp3At lastOut y ∗ cmpMem ∗
        (GuardStack ab buff cnt ∗ Movable64Sp3Array buff init ∗
         ptsToUninit (lastOut + 64#64) 64 ∗
         ptsToUninit (buff + BitVec.ofNat 64 (64 * (init.length + 2))) (64 * rest.length) ∗
         Movable64Sp3Array (curI + 64#64) rest ∗ W) := by
      rw [mov64Sp3Array_snoc buff init y, hOutLen, hNextOut, List.length_cons,
          ptsToUninit_mov64Sp3_succ (lastOut + 64#64) rest.length (by simp at hBound; omega),
          hNextOut2, mov64Sp3Array_cons curI x rest]
      sep_perm
    refine Entails.trans (Entails.of_eq hPre12) ?_
    prog_steps_block
    refine wpMove_call_cmp curI lastOut x y (by simp [envGetList, envGet, curI, lastOut])
      (hValRem x (List.mem_cons_self ..)) (hValOut y (by simp)) fun r0 hRes => ?_
    prog_steps_block
    rw [ssm_bv64_and1_eq_zero_iff r0 (lt x y) hRes]
    cases hLt : lt x y
    · -- `lt x y = false`: `blk 10 -> 11`, move-construct `x` into `lastOut + 64#64`!
      simp only [Bool.not_false, ↓reduceIte]
      have hOut'Eq : out' = (init ++ [y]) ++ [x] := by
        dsimp only [out']
        simpa [List.append_assoc] using stableInsertRight_snoc_false hord hOutSorted hLt
      have hOpen10 :
          Movable64Sp3At curI x ∗ Movable64Sp3At lastOut y ∗ cmpMem ∗
          (GuardStack ab buff cnt ∗ Movable64Sp3Array buff init ∗
           ptsToUninit (lastOut + 64#64) 64 ∗
           ptsToUninit (buff + BitVec.ofNat 64 (64 * (init.length + 2))) (64 * rest.length) ∗
           Movable64Sp3Array (curI + 64#64) rest ∗ W) =
          (ptsToU64 (prevI + 64#64) .full x.p0 ∗ ptsToU64 (prevI + 72#64) .full x.c0 ∗
           ptsToU64 (prevI + 80#64) .full x.w2 ∗ ptsToU64 (prevI + 88#64) .full x.p3 ∗
           ptsToU64 (prevI + 96#64) .full x.c3 ∗ ptsToU64 (prevI + 104#64) .full x.p5 ∗
           ptsToU64 (prevI + 112#64) .full x.c5 ∗ ptsToU32 (prevI + 120#64) .full x.w7 ∗
           ptsToUninit (prevI + 124#64) 4) ∗
          (ptsToUninit (lastOut + 64#64) 8 ∗ ptsToUninit (lastOut + 72#64) 8 ∗
           ptsToUninit (lastOut + 80#64) 8 ∗ ptsToUninit (lastOut + 88#64) 8 ∗
           ptsToUninit (lastOut + 96#64) 8 ∗ ptsToUninit (lastOut + 104#64) 8 ∗
           ptsToUninit (lastOut + 112#64) 8 ∗ ptsToUninit (lastOut + 120#64) 4 ∗
           ptsToUninit (lastOut + 124#64) 4) ∗
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full buff ∗
           ptsToU64 (ab 0 + 16#64) .full (ab 0 + 24#64) ∗ ptsToU64 (ab 0 + 24#64) .full cnt) ∗
          Movable64Sp3Array buff init ∗ Movable64Sp3At lastOut y ∗
          ptsToUninit (buff + BitVec.ofNat 64 (64 * (init.length + 2))) (64 * rest.length) ∗
          Movable64Sp3Array (curI + 64#64) rest ∗ cmpMem ∗ W := by
        rw [mov64Sp3At_open_shift64 prevI x, ptsToUninit64_split8_shift64 lastOut]
        unfold GuardStack; sep_perm
      refine Entails.trans (Entails.of_eq hOpen10) ?_
      prog_steps_block
      rw [ptsToU64_pair_off_r prevI (by decide : 64#64 + 8#64 = 72#64)]
      prog_steps_block
      rw [ptsToU64_pair_off_r prevI (by decide : 88#64 + 8#64 = 96#64)]
      prog_steps_block
      rw [ptsToU64_pair_off_r prevI (by decide : 104#64 + 8#64 = 112#64)]
      prog_steps_block
      refine Entails.trans ?_ hBlk11
      refine Entails.of_eq ?_
      have hArrOut' : Movable64Sp3Array buff out' =
          Movable64Sp3Array buff init ∗ Movable64Sp3At lastOut y ∗
          Movable64Sp3At (lastOut + 64#64) x := by
        rw [hOut'Eq, mov64Sp3Array_snoc, hOutLen, hNextOut, mov64Sp3Array_snoc]; sep_perm
      rw [hArrOut', mov64Sp3At_open_shift64 prevI x.movedFrom, mov64Sp3At_open_shift64 lastOut x]
      unfold GuardStack Movable64Sp3Val.movedFrom
      simp only [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, val_encodeLE_w128_eq,
        ptsTo_leBytes128_zero_off prevI (by decide : 64#64 + 8#64 = 72#64),
        ptsTo_leBytes128_zero_off prevI (by decide : 88#64 + 8#64 = 96#64),
        ptsTo_leBytes128_zero_off prevI (by decide : 104#64 + 8#64 = 112#64)]
      unfold ptsToU64 ptsToU32; sep_perm
    · -- `lt x y = true`: `blk 13`, move-construct `y` from `lastOut` into `lastOut + 64#64`!
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hOpen13 :
          Movable64Sp3At curI x ∗ Movable64Sp3At lastOut y ∗ cmpMem ∗
          (GuardStack ab buff cnt ∗ Movable64Sp3Array buff init ∗
           ptsToUninit (lastOut + 64#64) 64 ∗
           ptsToUninit (buff + BitVec.ofNat 64 (64 * (init.length + 2))) (64 * rest.length) ∗
           Movable64Sp3Array (curI + 64#64) rest ∗ W) =
          (ptsToU128 lastOut .full (y.c0 ++ y.p0) ∗
           ptsToU64 (lastOut + 16#64) .full y.w2 ∗
           ptsToU128 (lastOut + 24#64) .full (y.c3 ++ y.p3) ∗
           ptsToU64 (lastOut + 40#64) .full y.p5 ∗
           ptsToU64 (lastOut + 48#64) .full y.c5 ∗
           ptsToU32 (lastOut + 56#64) .full y.w7 ∗
           ptsToUninit (lastOut + 60#64) 4) ∗
          (ptsToUninit (lastOut + 64#64) 16 ∗ ptsToUninit (lastOut + 80#64) 8 ∗
           ptsToUninit (lastOut + 88#64) 16 ∗ ptsToUninit (lastOut + 104#64) 8 ∗
           ptsToUninit (lastOut + 112#64) 8 ∗ ptsToUninit (lastOut + 120#64) 4 ∗
           ptsToUninit (lastOut + 124#64) 4) ∗
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full buff ∗
           ptsToU64 (ab 0 + 16#64) .full (ab 0 + 24#64) ∗ ptsToU64 (ab 0 + 24#64) .full cnt) ∗
          Movable64Sp3At curI x ∗ Movable64Sp3Array buff init ∗
          ptsToUninit (buff + BitVec.ofNat 64 (64 * (init.length + 2))) (64 * rest.length) ∗
          Movable64Sp3Array (curI + 64#64) rest ∗ cmpMem ∗ W := by
        rw [mov64Sp3At_open_blk13 lastOut y, ptsToUninit64_split_blk13 lastOut]
        unfold GuardStack; sep_perm
      refine Entails.trans (Entails.of_eq hOpen13) ?_
      prog_steps_block
      rw [ptsToU64_pair_off_r lastOut (by decide : 40#64 + 8#64 = 48#64)]
      prog_steps_block
      have hClose13 :
          (ptsTo (lastOut + 40#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
           ptsTo (lastOut + 120#64) .full (Val.encodeLE .w32 (.int .w32 y.w7)) ∗
           ptsTo (lastOut + 88#64) .full (Val.encodeLE .w128 (.v128 (y.c3 ++ y.p3))) ∗
           ptsTo (lastOut + 112#64) .full (Val.encodeLE .w64 (.int .w64 y.c5)) ∗
           ptsTo (lastOut + 104#64) .full (Val.encodeLE .w64 (.int .w64 y.p5)) ∗
           ptsTo (lastOut + 24#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
           ptsTo (lastOut + 64#64) .full (Val.encodeLE .w128 (.v128 (y.c0 ++ y.p0))) ∗
           ptsTo (lastOut + 80#64) .full (Val.encodeLE .w64 (.int .w64 y.w2)) ∗
           ptsTo lastOut .full (Val.encodeLE .w128 (.v128 0#128)) ∗
           ptsToU64 (lastOut + 16#64) .full y.w2 ∗
           ptsToU32 (lastOut + 56#64) .full y.w7 ∗
           ptsToUninit (lastOut + 60#64) 4 ∗
           ptsToUninit (lastOut + 124#64) 4) =
          (Movable64Sp3At lastOut y.movedFrom ∗ Movable64Sp3At (lastOut + 64#64) y) := by
        rw [mov64Sp3At_open8 lastOut y.movedFrom, mov64Sp3At_open_shift64 lastOut y]
        have hP0 : ptsTo (lastOut + 64#64) .full (Val.encodeLE .w128 (.v128 (y.c0 ++ y.p0))) =
            (ptsToU64 (lastOut + 64#64) .full y.p0 ∗ ptsToU64 (lastOut + 72#64) .full y.c0) := by
          rw [ptsTo_encodeLE_w128_pair, bv64_add_off lastOut 64#64 8#64 72#64 (by decide)]
        have hP3 : ptsTo (lastOut + 88#64) .full (Val.encodeLE .w128 (.v128 (y.c3 ++ y.p3))) =
            (ptsToU64 (lastOut + 88#64) .full y.p3 ∗ ptsToU64 (lastOut + 96#64) .full y.c3) := by
          rw [ptsTo_encodeLE_w128_pair, bv64_add_off lastOut 88#64 8#64 96#64 (by decide)]
        rw [hP0, hP3]
        simp only [Movable64Sp3Val.movedFrom, ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq,
          val_encodeLE_w128_eq, ptsTo_leBytes128_zero lastOut,
          ptsTo_leBytes128_zero_off lastOut (by decide : 24#64 + 8#64 = 32#64),
          ptsTo_leBytes128_zero_off lastOut (by decide : 40#64 + 8#64 = 48#64)]
        unfold ptsToU64 ptsToU32; sep_perm
      have hEqBuff : (lastOut == buff) = decide (init.length = 0) := by
        have h0 : buff = buff + BitVec.ofNat 64 (64 * 0) := by bv_omega
        conv => lhs; arg 2; rw [h0]
        exact bv64_add_64_mul_eq_iff (by simp at hBound; omega) (by omega)
      rw [hEqBuff]
      cases hInit : init with
      | nil =>
        simp only [List.length_nil, decide_true, ↓reduceIte]
        have hL0 : lastOut = buff := by dsimp only [lastOut]; rw [hInit]; simp
        have hB0 : buff + BitVec.ofNat 64 (64 * 0) = lastOut := by rw [hL0]; bv_omega
        rw [hB0]
        refine Entails.trans (Entails.of_eq (Q :=
            Movable64Sp3At curI x ∗ Movable64Sp3At lastOut y.movedFrom ∗
            (GuardStack ab buff (cnt + 1#64) ∗ Movable64Sp3At (lastOut + 64#64) y ∗
             ptsToUninit (buff + BitVec.ofNat 64 (64 * (0 + 2))) (64 * rest.length) ∗
             Movable64Sp3Array (curI + 64#64) rest ∗ cmpMem ∗ W)) ?_) ?_
        · rw [show
              (Movable64Sp3At curI x ∗ Movable64Sp3At lastOut y.movedFrom ∗
                (GuardStack ab buff (cnt + 1#64) ∗ Movable64Sp3At (lastOut + 64#64) y ∗
                 ptsToUninit (buff + BitVec.ofNat 64 (64 * (0 + 2))) (64 * rest.length) ∗
                 Movable64Sp3Array (curI + 64#64) rest ∗ cmpMem ∗ W)) =
              ((Movable64Sp3At lastOut y.movedFrom ∗ Movable64Sp3At (lastOut + 64#64) y) ∗
               Movable64Sp3At curI x ∗ GuardStack ab buff (cnt + 1#64) ∗
               ptsToUninit (buff + BitVec.ofNat 64 (64 * (0 + 2))) (64 * rest.length) ∗
               Movable64Sp3Array (curI + 64#64) rest ∗ cmpMem ∗ W) by sep_perm,
              ← hClose13]
          unfold GuardStack
          simp only [Movable64Sp3Array, emp_sepConj, ptsTo_encodeLE_w64_eq]
          sep_perm
        have hArgs24 :
            [Val.int .w64 buff, Val.int .w64 prevI,
             Val.int .w64 (prevI + 64#64 + BitVec.ofNat 64 (64 * (x :: rest).length)),
             Val.int .w64 (ab 0 + 32#64), Val.int .w64 lastOut,
             Val.int .w64 (prevI + 64#64), Val.int .w64 buff] =
            [Val.int .w64 buff, Val.int .w64 prevI, Val.int .w64 last,
             Val.int .w64 (ab 0 + 32#64), Val.int .w64 lastOut,
             Val.int .w64 (prevI + 64#64), Val.int .w64 lastOut] := by
          simp [last, curI, hL0]
        rw [hArgs24]
        refine Entails.trans ?_ (blk24_ok buff prevI last lastOut lastOut x y.movedFrom
          (mov64Sp3Val_movedFrom_isMovedFrom y))
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
        have hOut'Eq : out' = [x, y] := by
          dsimp only [out']; rw [hInit]; simp [stableInsertRight, hLt]
        have hJoin : Movable64Sp3At lastOut x ∗ Movable64Sp3At (lastOut + 64#64) y =
            Movable64Sp3Array buff out' := by
          rw [hL0, hOut'Eq, mov64Sp3Array_cons, mov64Sp3Array_singleton]
        refine Entails.trans ?_ hBlk11
        refine Entails.of_eq ?_
        rw [← hJoin]; simp only [hInit, List.length_nil]; sep_perm
      | cons a init' =>
        simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hInitLenPos : 0 < (a :: init').length := by simp
        have hL : buff + BitVec.ofNat 64 (64 * (a :: init').length) = lastOut := by
          dsimp only [lastOut]; rw [hInit]
        have hNextOut' : buff + BitVec.ofNat 64 (64 * ((a :: init').length + 1)) = lastOut + 64#64 := by
          rw [← hInit]; exact hNextOut
        refine Entails.trans (Entails.of_eq (Q :=
            Movable64Sp3At curI x ∗
            Movable64Sp3Array buff (a :: init') ∗
            Movable64Sp3At (buff + BitVec.ofNat 64 (64 * (a :: init').length)) y.movedFrom ∗
            Movable64Sp3Array (buff + BitVec.ofNat 64 (64 * ((a :: init').length + 1))) [y] ∗
            cmpMem ∗
            (GuardStack ab buff (cnt + 1#64) ∗
             ptsToUninit (buff + BitVec.ofNat 64 (64 * ((a :: init').length + 2))) (64 * rest.length) ∗
             Movable64Sp3Array (curI + 64#64) rest ∗ W)) ?_) ?_
        · rw [mov64Sp3Array_singleton, hNextOut', hL,
              show
                (Movable64Sp3At curI x ∗ Movable64Sp3Array buff (a :: init') ∗
                  Movable64Sp3At lastOut y.movedFrom ∗ Movable64Sp3At (lastOut + 64#64) y ∗
                  cmpMem ∗ GuardStack ab buff (cnt + 1#64) ∗
                  ptsToUninit (buff + BitVec.ofNat 64 (64 * ((a :: init').length + 2))) (64 * rest.length) ∗
                  Movable64Sp3Array (curI + 64#64) rest ∗ W) =
                ((Movable64Sp3At lastOut y.movedFrom ∗ Movable64Sp3At (lastOut + 64#64) y) ∗
                 Movable64Sp3At curI x ∗ Movable64Sp3Array buff (a :: init') ∗ cmpMem ∗
                 GuardStack ab buff (cnt + 1#64) ∗
                 ptsToUninit (buff + BitVec.ofNat 64 (64 * ((a :: init').length + 2))) (64 * rest.length) ∗
                 Movable64Sp3Array (curI + 64#64) rest ∗ W) by sep_perm,
              ← hClose13]
          unfold GuardStack
          simp only [ptsTo_encodeLE_w64_eq, List.length_cons]
          sep_perm
        have hArgs16 :
            [Val.int .w64 buff, Val.int .w64 prevI,
             Val.int .w64 (prevI + 64#64 + BitVec.ofNat 64 (64 * (rest.length + 1))),
             Val.int .w64 (ab 0 + 32#64),
             Val.int .w64 (buff + BitVec.ofNat 64 (64 * (init'.length + 1))),
             Val.int .w64 (prevI + 64#64),
             Val.int .w64 (buff + BitVec.ofNat 64 (64 * (init'.length + 1)))] =
            [Val.int .w64 buff, Val.int .w64 prevI, Val.int .w64 last,
             Val.int .w64 (ab 0 + 32#64), Val.int .w64 lastOut,
             Val.int .w64 (prevI + 64#64),
             Val.int .w64 (buff + BitVec.ofNat 64 (64 * (a :: init').length))] := by
          simp only [last, curI, List.length_cons, ← hL]
        rw [hArgs16]
        refine Entails.trans ?_ (blk16_ok hord buff prevI last lastOut x
          (hValRem x (List.mem_cons_self ..)) (a :: init').length (a :: init') [y] y.movedFrom
          rfl hInitLenPos
          (by simp only [hInit, List.length_cons, List.length_append] at hBound ⊢; omega)
          (mov64Sp3Val_movedFrom_isMovedFrom y)
          (by simpa [hInit] using hOutSorted)
          (fun z hz => hValOut z (by rw [hInit]; exact List.mem_append_left _ hz))
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hLt))
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))))
        refine Entails.trans ?_ hBlk11
        refine Entails.of_eq ?_
        have hOutEq : stableInsertRight lt x ((a :: init') ++ [y]) = out' := by
          dsimp only [out']; rw [hInit]
        rw [hOutEq, hInit]; sep_perm

/-- `blk 8 -> 9 -> 12`: entry for `2 ≤ xs.length < 2 ^ 56` (in particular `3 ≤ len ≤ 8`) —
    move-construct `xs[0]` into `buff`, initialize `GuardStack ab buff 1#64`, and run `blk12_ok`. -/
theorem blk8_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (hord : StrictWeakOrder lt)
    (first buff : BitVec 64) (e0 e1 : Movable64Sp3Val) (rest : List Movable64Sp3Val)
    (hBound : (e0 :: e1 :: rest).length < 2 ^ 56)
    (hVal : ∀ x ∈ e0 :: e1 :: rest, valid x) :
    ptsToUninit (ab 0) 32 ∗
    Movable64Sp3Array first (e0 :: e1 :: rest) ∗
    ptsToUninit buff (64 * (e0 :: e1 :: rest).length) ∗ cmpMem ∗
    (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first (e0 :: e1 :: rest).length ∗
      Movable64Sp3Array buff (stableSort lt (e0 :: e1 :: rest)) ∗ cmpMem -∗ |==> Q) ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 8
        [.int .w64 buff, .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (64 * (e0 :: e1 :: rest).length)),
         .int .w64 (ab 0 + 32#64)] := by
  let W := ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first (e0 :: e1 :: rest).length ∗
    Movable64Sp3Array buff (stableSort lt (e0 :: e1 :: rest)) ∗ cmpMem -∗ |==> Q
  have hPreEq :
      ptsToUninit (ab 0) 32 ∗ Movable64Sp3Array first (e0 :: e1 :: rest) ∗
      ptsToUninit buff (64 * (e0 :: e1 :: rest).length) ∗ cmpMem ∗ W =
      (ptsToU64 first .full e0.p0 ∗ ptsToU64 (first + 8#64) .full e0.c0 ∗
       ptsToU64 (first + 16#64) .full e0.w2 ∗ ptsToU64 (first + 24#64) .full e0.p3 ∗
       ptsToU64 (first + 32#64) .full e0.c3 ∗ ptsToU64 (first + 40#64) .full e0.p5 ∗
       ptsToU64 (first + 48#64) .full e0.c5 ∗ ptsToU32 (first + 56#64) .full e0.w7 ∗
       ptsToUninit (first + 60#64) 4) ∗
      (ptsToUninit buff 8 ∗ ptsToUninit (buff + 8#64) 8 ∗
       ptsToUninit (buff + 16#64) 8 ∗ ptsToUninit (buff + 24#64) 8 ∗
       ptsToUninit (buff + 32#64) 8 ∗ ptsToUninit (buff + 40#64) 8 ∗
       ptsToUninit (buff + 48#64) 8 ∗ ptsToUninit (buff + 56#64) 4 ∗
       ptsToUninit (buff + 60#64) 4) ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16 ∗ ptsToUninit (ab 0 + 24#64) 8) ∗
      Movable64Sp3Array (first + 64#64) (e1 :: rest) ∗
      ptsToUninit (buff + 64#64) (64 * (e1 :: rest).length) ∗ cmpMem ∗ W := by
    rw [mov64Sp3Array_cons first e0 (e1 :: rest), mov64Sp3At_open8 first e0,
        List.length_cons,
        ptsToUninit_mov64Sp3_succ buff (e1 :: rest).length
          (by simp only [List.length_cons] at hBound ⊢; omega),
        ptsToUninit64_split8 buff, ptsToUninit32_split_guard (ab 0)]
    sep_perm
  refine Entails.trans (Entails.of_eq hPreEq) ?_
  prog_steps_block
  rw [ptsToU64_pair_off_r first (by decide : 24#64 + 8#64 = 32#64)]
  prog_steps_block
  rw [ptsToU64_pair_off_r first (by decide : 40#64 + 8#64 = 48#64)]
  prog_steps_block
  have hNe : (first + 64#64 == first + BitVec.ofNat 64 (64 * (e0 :: e1 :: rest).length)) = false := by
    have h1 : first + 64#64 = first + BitVec.ofNat 64 (64 * 1) := by bv_omega
    rw [h1, bv64_add_64_mul_eq_iff (by omega) hBound]; simp
  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hLastEq : first + BitVec.ofNat 64 (64 * (e0 :: e1 :: rest).length) =
      first + 64#64 + BitVec.ofNat 64 (64 * (e1 :: rest).length) := by
    have h1 : 64 * (e0 :: e1 :: rest).length = 64 + 64 * (e1 :: rest).length := by simp; omega
    rw [h1]; bv_omega
  rw [hLastEq]
  have hArgs12 :
      [Val.int .w64 buff, Val.int .w64 first,
       Val.int .w64 (first + 64#64 + BitVec.ofNat 64 (64 * (e1 :: rest).length)),
       Val.int .w64 (ab 0 + 32#64), Val.int .w64 buff, Val.int .w64 (first + 64#64)] =
      [Val.int .w64 buff, Val.int .w64 first,
       Val.int .w64 (first + 64#64 + BitVec.ofNat 64 (64 * (e1 :: rest).length)),
       Val.int .w64 (ab 0 + 32#64),
       Val.int .w64 (buff + BitVec.ofNat 64 (64 * ([e0].length - 1))),
       Val.int .w64 (first + 64#64)] := by
    simp
  rw [hArgs12]
  refine Entails.trans (Entails.of_eq (Q :=
      GuardStack ab buff 1#64 ∗
      Movable64Sp3Array buff [e0] ∗
      ptsToUninit (buff + BitVec.ofNat 64 (64 * [e0].length)) (64 * (e1 :: rest).length) ∗
      Movable64Sp3Array (first + 64#64) (e1 :: rest) ∗ cmpMem ∗
      (Movable64Sp3At first e0.movedFrom ∗ W)) ?_) ?_
  · rw [mov64Sp3Array_singleton, mov64Sp3At_open8 buff e0, mov64Sp3At_open8 first e0.movedFrom]
    unfold GuardStack Movable64Sp3Val.movedFrom
    have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    have h64 : buff + BitVec.ofNat 64 (64 * [e0].length) = buff + 64#64 := by simp
    rw [h16, h64]
    simp only [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, val_encodeLE_w128_eq,
      ptsTo_leBytes128_zero first,
      ptsTo_leBytes128_zero_off first (by decide : 24#64 + 8#64 = 32#64),
      ptsTo_leBytes128_zero_off first (by decide : 40#64 + 8#64 = 48#64)]
    unfold ptsToU64 ptsToU32; sep_perm
  refine Entails.trans ?_ (blk12_ok hPost hord buff (e1 :: rest) [e0] first 1#64
    (by simp) (by simp) (by simp at hBound ⊢; omega) (by simp [SortedBy])
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact hVal e0 (List.mem_cons_self ..))
    (fun z hz => hVal z (List.mem_cons_of_mem e0 hz)))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))))
  have hCons := mov64Sp3MovedArray_cons_at first e0.movedFrom (e1 :: rest).length
    (mov64Sp3Val_movedFrom_isMovedFrom e0)
  have hFoldEq : (e1 :: rest).foldl (fun a x => stableInsertRight lt x a) [e0] =
      stableSort lt (e0 :: e1 :: rest) := rfl
  refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
    (Movable64Sp3At first e0.movedFrom ∗ Movable64Sp3MovedArray (first + 64#64) (e1 :: rest).length) ∗
    (ptsToUninit (ab 0) 32 ∗
      Movable64Sp3Array buff ((e1 :: rest).foldl (fun a x => stableInsertRight lt x a) [e0]) ∗
      cmpMem ∗ W)) ?_
  refine Entails.trans (sepConj_mono_left _ hCons) ?_
  refine Entails.trans (Entails.of_eq (by
    rw [hFoldEq]; simp only [List.length_cons]; sep_perm) : _ ⊢
    W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first (e0 :: e1 :: rest).length ∗
      Movable64Sp3Array buff (stableSort lt (e0 :: e1 :: rest)) ∗ cmpMem)) ?_
  exact sepImp_elim (Entails.refl _)

end VerifiedLibraries.Libcxx.Sort

end
