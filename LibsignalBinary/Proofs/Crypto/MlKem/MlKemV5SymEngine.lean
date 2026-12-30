/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V4.Arm64WpSteps
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts

/-!
# Unified ProofLib V5 Symbolic Execution Engine & Memory/SIMD Helpers (`MlKemV5SymEngine`)

Shared symbolic execution engine and memory/SIMD helper library built on top of
`MlKemV5BufSim` and `ProofLib.Arm64.V5`:

1. **Section 1 (`MlKemV5MemHelpers`)**: `updateBytes`, `lookupNat`, `disjointRange`, 64-bit
   pointer arithmetic, `ptsTo` splitting/reassembly (`ptsTo_split_slice`,
   `ptsTo_split_two_disjoint`, `ptsTo_split_four_disjoint`, `ptsTo_split3`, `ptsTo_split5`),
   SIMD / rejection-sampling lemmas (`lane8_pack16x8`, `bvInsertBits_8_4_eq_rej12D1W32`,
   `evalPure_simdSshl8h`, `evalSimdImmShiftPure_*`), and `memset`/`memcpy` specs + call steppers.
2. **Section 2 (Generic `wpOps` / `wpBlockPartial` / `wpPromotedBlock` ↔ `BufReaches` Bridges)**:
   Function-generic bridges lifting `BufFuncMReaches` to `wpOps` and `BufReaches` to
   `jump` / `wpBlockPartial` (total or partial/divergence), plus `keptAllocaPlan` helpers.
3. **Section 3 (Unified Non-Destructive Multi-Width Symbolic Engine `ExtVal` / `ExtBuf`)**:
   `.w8`/`.w16`/`.w32`/`.w64`/`.w128` stores + spilled pointer caching without wiping untouched
   `chunk16` or `constBytes` slices, optional `.any` values, CPS-strict `stepExtOpsFast` /
   `stepExtBr` / `stepExtCondBr` / `runExtBrChain`, and dual soundness for `BufFuncMReaches`,
   `BufReaches`, `arm64WpFuncM`, and `wpOps`.
4. **Section 4 (Mixed `.init` / `.zero` / `.uninit` Piecewise Stack Region Engine)**:
   `StackSeg` / `StackPiece`, `stepUninitOps` / `stepUninitOpsFast`, `wpOps_of_stepUninitOps`,
   `interpStackSegs_to_uninit`, `materializeStackSegs`, and `partitionSegs`.
5. **Section 5 (Exact Write-Log Symbolic Stepper `WriteEntry` / `stepLogOpsFast`)**:
   Write-log stepper producing `applyWritesRev bases stack0 wlog'` with `BufFuncMReaches`,
   `arm64WpFuncM`, and `wpOps` soundness theorems.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine

public section

open Arm64 (VReg)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs emp ptsTo ptsToUninit)
open ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open ProofLib.V4 hiding IdxTree
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane8 pack16x8)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdSshl8h simdSshr8h)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdShrn4h16 simdUsra2d
  evalSimdImmShiftPure?_sshr_8h evalSimdImmShiftPure?_usra_2d evalSimdImmShiftPure?_shrn_4h_16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1W32 rej12D2W32
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  evalMlKemRaw evalMlKemRaw_sound SymVal SymBuf SymBufsMatch
  lookupNat disjointRange isDfracFull keptAllocaPlan
  bufReaches_keptAllocaPlan evalPromotedOps_append_bind
  wpOps_cons_pure_val_arm64 wpOps_cons_load_materialize_arm64 wpOps_cons_store_uninit_arm64
)

/-! ## Section 1: Shared Memory, Byte-Slice, BitVec, `ptsTo`, SIMD, & Call Helpers -/

/-! ### 1a. Byte-Slice (`updateBytes`) & Lookup Lemmas -/

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  match hb : Nat.beq a b with | false => rfl | true => absurd (Nat.beq_eq.mp hb) h

/-! ### 1a0. Kernel-Fast `IdxTree`, `NatTrie`, and Shift-Free `FastEnv` -/

/-- Chunk `xs` 8 elements at a time into balanced depth-3 `IdxTree` leaves (depth `⌈N/8⌉`, Meta-`decide` friendly). -/
@[expose] def chunk8Idx {α : Type} : List α → List (Nat × IdxTree α)
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      (8, .node 4 (.node 2 (.node 1 (.leaf a) (.leaf b)) (.node 1 (.leaf c) (.leaf d)))
                  (.node 2 (.node 1 (.leaf e) (.leaf f)) (.node 1 (.leaf g) (.leaf h)))) :: chunk8Idx rest
  | a :: b :: c :: d :: rest =>
      (4, .node 2 (.node 1 (.leaf a) (.leaf b)) (.node 1 (.leaf c) (.leaf d))) :: chunk8Idx rest
  | a :: b :: rest => (2, .node 1 (.leaf a) (.leaf b)) :: chunk8Idx rest
  | [a] => [(1, .leaf a)]
  | [] => []

/-- Merge adjacent `(size, IdxTree)` chunks pairwise. -/
@[expose] def mergePairsIdx {α : Type} : List (Nat × IdxTree α) → List (Nat × IdxTree α)
  | (s1, t1) :: (s2, t2) :: rest => (Nat.add s1 s2, .node s1 t1 t2) :: mergePairsIdx rest
  | xs => xs

/-- Repeatedly pair-merge chunks into a single balanced `IdxTree`. -/
@[expose] def mergeAllIdx {α : Type} : Nat → List (Nat × IdxTree α) → IdxTree α
  | _, [] => .empty
  | _, [(_, t)] => t
  | 0, (_, t) :: _ => t
  | fuel + 1, xs => mergeAllIdx fuel (mergePairsIdx xs)

/-- Build a balanced `IdxTree` over `xs` via 8-strided bottom-up merging (O(B) build, O(log B) lookup, low Meta WHNF depth). -/
@[expose] def idxTreeOfList {α : Type} (xs : List α) : IdxTree α :=
  let cs := chunk8Idx xs
  mergeAllIdx cs.length cs

private theorem nat_sub_eq' (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_add_eq' (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_shr1_eq (a : Nat) : Nat.shiftRight a 1 = a / 2 := Nat.shiftRight_one a
private theorem nat_shl1_eq (a : Nat) : Nat.shiftLeft a 1 = 2 * a := by
  change a <<< 1 = 2 * a; rw [Nat.shiftLeft_eq]; omega
private theorem nat_land1_eq (a : Nat) : Nat.land a 1 = a % 2 := by
  change a &&& 1 = a % 2; exact Nat.and_one_is_mod a

private def IdxChunksOk {α : Type} : List (Nat × IdxTree α) → List α → Prop
  | [], xs => xs = []
  | (sz, t) :: rest, xs =>
      sz ≤ xs.length ∧ (∀ i, t.get? i = (xs.take sz)[i]?) ∧ IdxChunksOk rest (xs.drop sz)

private theorem idxNode_get?_take {α : Type} {s1 s2 : Nat} {t1 t2 : IdxTree α} {xs : List α}
    (_hs1 : s1 ≤ xs.length) (_hs2 : s2 ≤ (xs.drop s1).length)
    (h1 : ∀ i, t1.get? i = (xs.take s1)[i]?)
    (h2 : ∀ i, t2.get? i = ((xs.drop s1).take s2)[i]?) (i : Nat) :
    (IdxTree.node s1 t1 t2).get? i = (xs.take (Nat.add s1 s2))[i]? := by
  dsimp only [ProofLib.Arm64.V4.IdxTree.get?] at h1 h2 ⊢
  simp only [ProofLib.V4.IdxTree.get?, nat_add_eq']
  cases hlt : Nat.blt i s1 with
  | true =>
      have hi : i < s1 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hlt)
      rw [h1 i, List.getElem?_take_of_lt hi, List.getElem?_take_of_lt (by omega : i < s1 + s2)]
  | false =>
      have hge : s1 ≤ i := by
        have hnot : ¬ (i < s1) := fun h => by
          have hb : Nat.blt i s1 = true := Nat.ble_eq.mpr h; rw [hb] at hlt; cases hlt
        omega
      rw [h2 (Nat.sub i s1), nat_sub_eq']
      by_cases hi2 : i < s1 + s2
      · dsimp only; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_take_of_lt hi2]
        congr 1; omega
      · dsimp only; rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
          List.getElem?_eq_none (by simp [List.length_take]; omega)]

private theorem chunk8Idx_ok {α : Type} : ∀ xs : List α, IdxChunksOk (chunk8Idx xs) xs
  | [] => rfl
  | [a] => ⟨by simp, fun i => by cases i <;> rfl, rfl⟩
  | [a, b] => ⟨by simp, fun i => by rcases i with _ | _ | i <;> rfl, rfl⟩
  | [a, b, c] => ⟨by simp, fun i => by rcases i with _ | _ | i <;> rfl,
      ⟨by simp, fun i => by cases i <;> rfl, rfl⟩⟩
  | a :: b :: c :: d :: [] => ⟨by simp, fun i => by rcases i with _ | _ | _ | _ | i <;> rfl, rfl⟩
  | a :: b :: c :: d :: [e] => ⟨by simp, fun i => by rcases i with _ | _ | _ | _ | i <;> rfl,
      ⟨by simp, fun i => by cases i <;> rfl, rfl⟩⟩
  | a :: b :: c :: d :: [e, f] => ⟨by simp, fun i => by rcases i with _ | _ | _ | _ | i <;> rfl,
      ⟨by simp, fun i => by rcases i with _ | _ | i <;> rfl, rfl⟩⟩
  | a :: b :: c :: d :: [e, f, g] => ⟨by simp, fun i => by rcases i with _ | _ | _ | _ | i <;> rfl,
      ⟨by simp, fun i => by rcases i with _ | _ | i <;> rfl,
       ⟨by simp, fun i => by cases i <;> rfl, rfl⟩⟩⟩
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      ⟨by simp, fun i => by rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl, chunk8Idx_ok rest⟩

private theorem mergePairsIdx_ok {α : Type} :
    ∀ (cs : List (Nat × IdxTree α)) (xs : List α),
      IdxChunksOk cs xs → IdxChunksOk (mergePairsIdx cs) xs
  | [], _, h => h
  | [_], _, h => h
  | (s1, t1) :: (s2, t2) :: rest, xs, ⟨hs1, ht1, hs2, ht2, hrest⟩ => by
      refine ⟨by rw [nat_add_eq']; simp [List.length_drop] at hs2; omega,
        idxNode_get?_take hs1 hs2 ht1 ht2, ?_⟩
      rw [nat_add_eq', ← List.drop_drop]
      exact mergePairsIdx_ok rest (xs.drop s1 |>.drop s2) hrest

private theorem mergePairsIdx_length_lt {α : Type} :
    ∀ cs : List (Nat × IdxTree α), 2 ≤ cs.length → (mergePairsIdx cs).length < cs.length
  | _ :: _ :: [], _ => by simp [mergePairsIdx]
  | _ :: _ :: [_], _ => by simp [mergePairsIdx]
  | _ :: _ :: c :: d :: rest, _ => by
      have ih := mergePairsIdx_length_lt (c :: d :: rest) (by simp)
      simp only [mergePairsIdx, List.length_cons] at ih ⊢; omega

private theorem mergeAllIdx_ok {α : Type} :
    ∀ (fuel : Nat) (cs : List (Nat × IdxTree α)) (xs : List α),
      cs.length ≤ fuel → IdxChunksOk cs xs → ∀ i, (mergeAllIdx fuel cs).get? i = xs[i]?
  | fuel, [], xs, _, hOk, i => by subst hOk; cases fuel <;> rfl
  | fuel, [(sz, t)], xs, _, ⟨hsz, ht, hnil⟩, i => by
      have hlen : xs.length = sz := by
        have := congrArg List.length hnil; simp [List.length_drop] at this; omega
      have hti := ht i; rw [← hlen, List.take_length] at hti
      cases fuel <;> exact hti
  | 0, _ :: _ :: _, _, hf, _, _ => by simp at hf
  | fuel + 1, a :: b :: rest, xs, hf, hOk, i => by
      have hlt := mergePairsIdx_length_lt (a :: b :: rest) (by simp)
      exact mergeAllIdx_ok fuel (mergePairsIdx (a :: b :: rest)) xs (by omega)
        (mergePairsIdx_ok (a :: b :: rest) xs hOk) i

theorem get?_idxTreeOfList {α : Type} (xs : List α) (i : Nat) :
    (idxTreeOfList xs).get? i = xs[i]? :=
  mergeAllIdx_ok (chunk8Idx xs).length (chunk8Idx xs) xs (Nat.le_refl _) (chunk8Idx_ok xs) i

/-- Kernel-fast bijective-base-2 trie keyed by `Nat` (native `Nat.beq`/`Nat.sub`/`Nat.land`/`Nat.shiftRight` only). -/
inductive NatTrie (α : Type) where
  | empty
  | node (val : Option α) (lo hi : NatTrie α)

namespace NatTrie

@[expose] def get? {α : Type} : NatTrie α → Nat → Option α
  | .empty, _ => none
  | .node v lo hi, k =>
      match Nat.beq k 0 with
      | true => v
      | false =>
          let k' := Nat.sub k 1
          match Nat.beq (Nat.land k' 1) 0 with
          | true => lo.get? (Nat.shiftRight k' 1)
          | false => hi.get? (Nat.shiftRight k' 1)

@[expose] def setAux {α : Type} : Nat → NatTrie α → Nat → Option α → NatTrie α
  | 0, t, _, _ => t
  | fuel + 1, t, k, v =>
      match Nat.beq k 0 with
      | true =>
          match t with
          | .empty => match v with | none => .empty | some x => .node (some x) .empty .empty
          | .node _ lo hi => .node v lo hi
      | false =>
          let k' := Nat.sub k 1
          let next := Nat.shiftRight k' 1
          match t with
          | .empty =>
              match v with
              | none => .empty
              | some _ =>
                  match Nat.beq (Nat.land k' 1) 0 with
                  | true => .node none (setAux fuel .empty next v) .empty
                  | false => .node none .empty (setAux fuel .empty next v)
          | .node cur lo hi =>
              match Nat.beq (Nat.land k' 1) 0 with
              | true => .node cur (setAux fuel lo next v) hi
              | false => .node cur lo (setAux fuel hi next v)

/-- Unconditional O(log k) trie update (terminates at `k == 0`, so runs `⌊log2(k+1)⌋ + 1` steps). -/
@[expose] def set {α : Type} (t : NatTrie α) (k : Nat) (v : Option α) : NatTrie α :=
  setAux (Nat.add k 1) t k v

@[expose] def filterKeyAux {α : Type} (pred : Nat → Bool) (step base : Nat) : NatTrie α → NatTrie α
  | .empty => .empty
  | .node v lo hi =>
      let v' := match v with | some x => if pred base then some x else none | none => none
      let step2 := Nat.shiftLeft step 1
      let lo' := filterKeyAux pred step2 (Nat.add base step) lo
      let hi' := filterKeyAux pred step2 (Nat.add base step2) hi
      match v', lo', hi' with
      | none, .empty, .empty => .empty
      | _, _, _ => .node v' lo' hi'

@[expose] def filterKey {α : Type} (pred : Nat → Bool) (t : NatTrie α) : NatTrie α :=
  filterKeyAux pred 1 0 t

private theorem get?_node_eq {α : Type} (cur : Option α) (lo hi : NatTrie α) (p : Nat) :
    (NatTrie.node cur lo hi).get? p =
      if p = 0 then cur
      else if (p - 1) % 2 = 0 then lo.get? ((p - 1) / 2)
      else hi.get? ((p - 1) / 2) := by
  simp only [get?, nat_sub_eq', nat_land1_eq, nat_shr1_eq]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · simp only [nat_beq_false hp0, hp0, ↓reduceIte]
    by_cases hm : (p - 1) % 2 = 0
    · simp [hm]
    · simp [nat_beq_false hm, hm]

private theorem get?_setAux {α : Type} :
    ∀ (fuel : Nat) (t : NatTrie α) (k p : Nat) (v : Option α), k < fuel →
      (setAux fuel t k v).get? p = if p = k then v else t.get? p
  | 0, _, _, _, _, hk => by omega
  | fuel + 1, t, k, p, v, hk => by
      simp only [setAux]
      by_cases hk0 : k = 0
      · subst hk0; dsimp only [Nat.beq]
        cases t with
        | empty =>
            cases v with
            | none => by_cases hp0 : p = 0 <;> simp [get?, hp0]
            | some x => rw [get?_node_eq]; split_ifs <;> rfl
        | node cur lo hi => rw [get?_node_eq, get?_node_eq]; by_cases hp0 : p = 0 <;> simp [hp0]
      · simp only [nat_beq_false hk0, nat_sub_eq', nat_land1_eq, nat_shr1_eq]
        have hNextLt : (k - 1) / 2 < fuel := by omega
        have hstep : ∀ (cur : Option α) (lo hi : NatTrie α),
            (match Nat.beq ((k - 1) % 2) 0 with
             | true => NatTrie.node cur (setAux fuel lo ((k - 1) / 2) v) hi
             | false => NatTrie.node cur lo (setAux fuel hi ((k - 1) / 2) v)).get? p =
            if p = k then v else (NatTrie.node cur lo hi).get? p := fun cur lo hi => by
          by_cases hmk : (k - 1) % 2 = 0
          · simp only [hmk, Nat.beq_refl, get?_node_eq, get?_setAux fuel lo _ _ _ hNextLt]
            split_ifs <;> first | rfl | omega
          · simp only [nat_beq_false hmk, get?_node_eq, get?_setAux fuel hi _ _ _ hNextLt]
            split_ifs <;> first | rfl | omega
        cases t with
        | empty =>
            cases v with
            | none => by_cases hpk : p = k <;> simp [get?, hpk]
            | some x =>
                have h := hstep none .empty .empty
                rw [show (NatTrie.node none (.empty : NatTrie α) .empty).get? p = none by
                  rw [get?_node_eq]; split_ifs <;> rfl] at h
                exact h
        | node cur lo hi => exact hstep cur lo hi

theorem get?_set {α : Type} (t : NatTrie α) (k p : Nat) (v : Option α) :
    (t.set k v).get? p = if p = k then v else t.get? p :=
  get?_setAux (Nat.add k 1) t k p v (Nat.lt_succ_self k)

private theorem get?_filterKeyAux {α : Type} (pred : Nat → Bool) :
    ∀ (step base : Nat) (t : NatTrie α) (k : Nat),
      (filterKeyAux pred step base t).get? k = if pred (base + step * k) then t.get? k else none
  | _, _, .empty, _ => by simp [filterKeyAux, get?]
  | step, base, .node v lo hi, k => by
      simp only [filterKeyAux]
      set v' := match v with | some x => if pred base then some x else none | none => none
      set lo' := filterKeyAux pred (Nat.shiftLeft step 1) (Nat.add base step) lo
      set hi' := filterKeyAux pred (Nat.shiftLeft step 1) (Nat.add base (Nat.shiftLeft step 1)) hi
      have hCollapse : (match v', lo', hi' with | none, .empty, .empty => (.empty : NatTrie α) | _, _, _ => NatTrie.node v' lo' hi').get? k =
          (NatTrie.node v' lo' hi').get? k := by
        cases v' <;> cases lo' <;> cases hi' <;> first | rfl | (rw [get?_node_eq]; split_ifs <;> rfl)
      refine hCollapse.trans ?_
      rw [get?_node_eq, get?_node_eq]
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero, v']
        cases v <;> cases pred base <;> rfl
      · simp only [hk0, ↓reduceIte]
        by_cases hm : (k - 1) % 2 = 0
        · simp only [hm, ↓reduceIte, lo', get?_filterKeyAux, nat_add_eq', nat_shl1_eq]
          have hKey : base + step + 2 * step * ((k - 1) / 2) = base + step * k := by
            have hkEq : k = 2 * ((k - 1) / 2) + 1 := by omega
            calc base + step + 2 * step * ((k - 1) / 2)
                = base + step * (2 * ((k - 1) / 2) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2, Nat.mul_left_comm]; omega
              _ = base + step * k := by rw [← hkEq]
          rw [hKey]
        · simp only [hm, ↓reduceIte, hi', get?_filterKeyAux, nat_add_eq', nat_shl1_eq]
          have hKey : base + 2 * step + 2 * step * ((k - 1) / 2) = base + step * k := by
            have hkEq : k = 2 * ((k - 1) / 2) + 2 := by omega
            calc base + 2 * step + 2 * step * ((k - 1) / 2)
                = base + step * (2 * ((k - 1) / 2) + 2) := by rw [Nat.mul_add, Nat.mul_assoc 2, Nat.mul_left_comm, Nat.mul_comm step 2]; omega
              _ = base + step * k := by rw [← hkEq]
          rw [hKey]

theorem get?_filterKey {α : Type} (pred : Nat → Bool) (t : NatTrie α) (k : Nat) :
    (t.filterKey pred).get? k = if pred k then t.get? k else none := by
  simpa [filterKey] using get?_filterKeyAux pred 1 0 t k

end NatTrie

/-- Shift-free O(log E) block variable environment backed by `NatTrie`. -/
structure FastEnv (α : Type) where
  depth : Nat
  trie : NatTrie α

namespace FastEnv

@[expose] def empty {α : Type} : FastEnv α := ⟨0, .empty⟩

@[expose] def push {α : Type} (e : FastEnv α) (v : α) : FastEnv α :=
  ⟨Nat.add e.depth 1, e.trie.set e.depth (some v)⟩

@[expose] def pushList {α : Type} (e : FastEnv α) : List α → FastEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

@[expose] def ofArgs {α : Type} (args : List α) : FastEnv α :=
  pushList empty args

@[expose] def get? {α : Type} (e : FastEnv α) (i : Nat) : Option α :=
  match Nat.blt i e.depth with
  | true => e.trie.get? (Nat.sub (Nat.sub e.depth 1) i)
  | false => none

@[expose] def getD {α : Type} (e : FastEnv α) (i : Nat) (dflt : α) : α :=
  match e.get? i with | some v => v | none => dflt

def Equiv {α : Type} (e : FastEnv α) (senv : List α) : Prop :=
  e.depth = senv.length ∧ ∀ i, e.get? i = senv[i]?

theorem equiv_empty {α : Type} : Equiv (empty : FastEnv α) [] :=
  ⟨rfl, fun i => by simp [empty, get?, Nat.blt, Nat.ble]⟩

theorem equiv_push {α : Type} {e : FastEnv α} {senv : List α} (h : Equiv e senv) (v : α) :
    Equiv (e.push v) (v :: senv) := by
  rcases h with ⟨hd, hg⟩
  refine ⟨by simp [push, hd], fun i => ?_⟩
  cases i with
  | zero =>
      simp only [get?, push]
      have hlt : Nat.blt 0 (Nat.add e.depth 1) = true := Nat.ble_eq.mpr (Nat.succ_le_succ (Nat.zero_le _))
      rw [hlt]
      have hsub : Nat.sub (Nat.sub (Nat.add e.depth 1) 1) 0 = e.depth := by rw [nat_sub_eq', nat_sub_eq', nat_add_eq']; omega
      rw [hsub, NatTrie.get?_set]; simp
  | succ j =>
      simp only [get?, push]
      by_cases hlt : j < e.depth
      · have hlt1 : Nat.blt (j + 1) (Nat.add e.depth 1) = true := Nat.ble_eq.mpr (Nat.succ_le_succ hlt)
        rw [hlt1]
        have hsub : Nat.sub (Nat.sub (Nat.add e.depth 1) 1) (j + 1) = Nat.sub (Nat.sub e.depth 1) j := by
          rw [nat_sub_eq', nat_sub_eq', nat_sub_eq', nat_sub_eq', nat_add_eq']; omega
        rw [hsub, NatTrie.get?_set]
        have hne : Nat.sub (Nat.sub e.depth 1) j ≠ e.depth := by rw [nat_sub_eq', nat_sub_eq']; omega
        simp only [hne, ↓reduceIte]
        have hj := hg j; simp only [get?, show Nat.blt j e.depth = true from Nat.ble_eq.mpr hlt] at hj
        exact hj
      · have hge1 : Nat.blt (j + 1) (Nat.add e.depth 1) = false := by
          cases hb : Nat.blt (j + 1) (Nat.add e.depth 1) with
          | false => rfl
          | true => have := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb); rw [nat_add_eq'] at this; omega
        rw [hge1]; exact (List.getElem?_eq_none (by simp [← hd]; omega)).symm

theorem equiv_pushList {α : Type} :
    ∀ {e : FastEnv α} {senv : List α} (vs : List α), Equiv e senv → Equiv (e.pushList vs) (vs.reverse ++ senv)
  | _, _, [], h => by simpa [pushList] using h
  | e, senv, v :: vs, h => by
      simpa [pushList, List.reverse_cons, List.append_assoc] using equiv_pushList vs (equiv_push h v)

theorem equiv_ofArgs {α : Type} (args : List α) : Equiv (ofArgs args) args.reverse := by
  simpa [ofArgs] using equiv_pushList args equiv_empty

theorem equiv_getD {α : Type} {e : FastEnv α} {senv : List α} (h : Equiv e senv) (i : Nat) (dflt : α) :
    e.getD i dflt = senv.getD i dflt := by
  simp only [getD, h.2 i, List.getD_eq_getElem?_getD]; cases senv[i]? <;> rfl

end FastEnv

@[expose] def memWBeq : MemW → MemW → Bool
  | .w8, .w8 | .w16, .w16 | .w32, .w32 | .w64, .w64 | .w128, .w128 => true
  | _, _ => false

theorem memWBeq_eq_beq (a b : MemW) : memWBeq a b = (a == b) := by
  cases a <;> cases b <;> rfl

theorem disjointRange_iff (a la b lb : Nat) :
    disjointRange a la b lb = true ↔ a + la ≤ b ∨ b + lb ≤ a := by
  simp [disjointRange, Bool.or_eq_true, Nat.ble_eq]

theorem lookupNat_mem {α : Type} :
    ∀ {l : List (Nat × α)} {k : Nat} {v : α}, lookupNat l k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k0, v0) :: rest, k, v, h => by
      simp only [lookupNat] at h; split at h
      · rename_i hEq; have hEq' := Nat.beq_eq.mp hEq
        injection h with hV; subst hEq' hV; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (lookupNat_mem h)

theorem lookupNat_filter_key {α : Type} (xs : List (Nat × α)) (pred : Nat → Bool) (key : Nat) :
    lookupNat (xs.filter (fun p => pred p.1)) key = if pred key then lookupNat xs key else none := by
  induction xs with
  | nil => simp [lookupNat]
  | cons p rest ih =>
      rcases p with ⟨k, v⟩; simp only [List.filter_cons]
      by_cases hk : k = key
      · subst hk; cases hp : pred k <;> simp [lookupNat, ih, hp]
      · have hne := nat_beq_false hk; cases hp : pred k <;> simp [lookupNat, hne, ih]

theorem lookupNat_filter_of_mem {α : Type} {f : Nat × α → Bool} {k : Nat} {v : α}
    (hf : f (k, v) = true) :
    ∀ {l : List (Nat × α)}, lookupNat l k = some v → lookupNat (l.filter f) k = some v
  | [], h => by cases h
  | (k0, v0) :: rest, h => by
      simp only [lookupNat] at h; split at h
      · rename_i hEq; have hEq' := Nat.beq_eq.mp hEq
        injection h with hV; subst hEq' hV; simp [hf, lookupNat]
      · rename_i hNe; simp only [List.filter_cons]; split
        · simp only [lookupNat, hNe, Bool.false_eq_true, ↓reduceIte]
          exact lookupNat_filter_of_mem hf h
        · exact lookupNat_filter_of_mem hf h

theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (hEnd : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes; simp only [List.length_append, List.length_take, List.length_drop]; omega

theorem updateBytes_slice_eq {bs patch : List (BitVec 8)} {off : Nat}
    (hEnd : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  unfold updateBytes
  have hT : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_append, hT, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_left' rfl]

theorem updateBytes_slice_disjoint {bs patch : List (BitVec 8)} {off off' len' : Nat}
    (hEnd : off + patch.length ≤ bs.length)
    (hDisj : off' + len' ≤ off ∨ off + patch.length ≤ off') :
    ((updateBytes bs off patch).drop off').take len' = (bs.drop off').take len' := by
  unfold updateBytes
  have hT : (bs.take off).length = off := by simp; omega
  rcases hDisj with hL | hG
  · rw [List.append_assoc, List.drop_append, show off' - (bs.take off).length = 0 by omega,
      List.take_append, show ((bs.take off).drop off').length = off - off' by simp; omega,
      show len' - (off - off') = 0 by omega, List.take_zero, List.append_nil,
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.drop_append, show (bs.take off ++ patch).length = off + patch.length by simp [hT],
      List.drop_eq_nil_of_le (by simp [hT]; omega), List.nil_append,
      List.drop_drop, show off + patch.length + (off' - (off + patch.length)) = off' by omega]

theorem updateBytes_getElem?_inside {bs patch : List (BitVec 8)} {off idx : Nat}
    (hEnd : off + patch.length ≤ bs.length) (hLo : off ≤ idx) (hHi : idx < off + patch.length) :
    (updateBytes bs off patch)[idx]? = patch[idx - off]? := by
  unfold updateBytes
  have hT : (bs.take off).length = off := by simp; omega
  rw [List.getElem?_append_left (by simp [hT]; omega), List.getElem?_append_right (by omega), hT]

theorem updateBytes_getElem?_outside {bs patch : List (BitVec 8)} {off idx : Nat}
    (hEnd : off + patch.length ≤ bs.length) (hDisj : idx < off ∨ off + patch.length ≤ idx) :
    (updateBytes bs off patch)[idx]? = bs[idx]? := by
  unfold updateBytes
  have hT : (bs.take off).length = off := by simp; omega
  rcases hDisj with hL | hG
  · rw [List.getElem?_append_left (by simp [hT]; omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hL]
  · rw [List.getElem?_append_right (by simp [hT]; omega), List.length_append, hT, List.getElem?_drop]
    congr 1; omega

theorem updateBytes_getElem? {bs patch : List (BitVec 8)} {off idx : Nat}
    (hEnd : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch)[idx]? =
      if off ≤ idx ∧ idx < off + patch.length then patch[idx - off]? else bs[idx]? := by
  by_cases hIn : off ≤ idx ∧ idx < off + patch.length
  · simp only [hIn]; exact updateBytes_getElem?_inside hEnd hIn.1 hIn.2
  · simp only [hIn]; exact updateBytes_getElem?_outside hEnd (by omega)

theorem updateBytes_getElem {bs patch : List (BitVec 8)} {off i : Nat}
    (hEnd : off + patch.length ≤ bs.length) (hi : i < (updateBytes bs off patch).length) :
    (updateBytes bs off patch)[i]'hi =
      if h : off ≤ i ∧ i < off + patch.length then patch[i - off]'(by omega)
      else bs[i]'(by rw [updateBytes_length hEnd] at hi; exact hi) := by
  have hLen := updateBytes_length hEnd
  have hQ := updateBytes_getElem? (bs := bs) (patch := patch) (off := off) (idx := i) hEnd
  rw [List.getElem?_eq_getElem hi] at hQ
  split
  · rename_i hIn; simp only [hIn] at hQ; rw [List.getElem?_eq_getElem (by omega)] at hQ
    exact Option.some.inj hQ
  · rename_i hOut; simp only [hOut, ite_false] at hQ; rw [List.getElem?_eq_getElem (by rw [hLen] at hi; exact hi)] at hQ
    exact Option.some.inj hQ

theorem list_slice_eq_of_getElem? {xs ys : List (BitVec 8)} {off len : Nat}
    (h : ∀ j, off ≤ j → j < off + len → xs[j]? = ys[j]?) :
    (xs.drop off).take len = (ys.drop off).take len := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < len
  · simp only [List.getElem?_take_of_lt hk, List.getElem?_drop]; exact h (off + k) (by omega) (by omega)
  · simp [hk]

theorem updateBytes_noop_of_eq (bs patch : List (BitVec 8)) (off : Nat)
    (hEq : (bs.drop off).take patch.length = patch) :
    updateBytes bs off patch = bs := by
  unfold updateBytes
  have hD : bs.drop (off + patch.length) = (bs.drop off).drop patch.length := by
    rw [List.drop_drop, Nat.add_comm]
  rw [List.append_assoc, hD]
  conv_lhs => arg 2; arg 1; rw [← hEq]
  rw [List.take_append_drop, List.take_append_drop]

theorem slice_of_slice {bs : List (BitVec 8)} {o1 l1 o2 l2 : Nat} (hSub : o2 + l2 ≤ l1) :
    (((bs.drop o1).take l1).drop o2).take l2 = (bs.drop (o1 + o2)).take l2 := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

theorem slice_append_eq {bs : List (BitVec 8)} {off l1 l2 : Nat}
    (hEnd : off + l1 + l2 ≤ bs.length) :
    (bs.drop off).take l1 ++ (bs.drop (off + l1)).take l2 = (bs.drop off).take (l1 + l2) := by
  apply List.ext_getElem?; intro k
  have hL1 : ((bs.drop off).take l1).length = l1 := by simp; omega
  by_cases h1 : k < l1
  · rw [List.getElem?_append_left (by omega)]
    simp only [List.getElem?_take_of_lt h1, List.getElem?_take_of_lt (show k < l1 + l2 by omega), List.getElem?_drop]
  · rw [List.getElem?_append_right (by omega), hL1]
    by_cases h2 : k < l1 + l2
    · simp only [List.getElem?_take_of_lt (show k - l1 < l2 by omega), List.getElem?_take_of_lt h2, List.getElem?_drop]
      congr 1; omega
    · simp [show ¬ (k - l1 < l2) by omega, h2]

/-! ### 1b. BitVec 64 Pointer & Alignment Helpers -/

theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_add_ofNat_sub (base : BitVec 64) {a b : Nat} (h : b ≤ a) :
    base + BitVec.ofNat 64 a - BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a - b) := by
  have ha : a = (a - b) + b := by omega
  conv_lhs => rw [ha]
  rw [← bv64_add_ofNat_add]; bv_omega

theorem bv64_add_neg_ofNat (base : BitVec 64) {off : Nat} {k : BitVec 64}
    (h : (0#64 - k).toNat ≤ off) :
    base + BitVec.ofNat 64 off + k = base + BitVec.ofNat 64 (off - (0#64 - k).toNat) := by
  have hk : BitVec.ofNat 64 (0#64 - k).toNat = 0#64 - k := by apply BitVec.eq_of_toNat_eq; simp
  rw [← bv64_add_ofNat_sub base h, hk]; bv_omega

theorem bv64_align16_or {base : BitVec 64} (hAlign : base.toNat % 16 = 0)
    {off : Nat} (hOff : off % 16 = 0) {k : BitVec 64} (hk : k.toNat < 16) :
    (base + BitVec.ofNat 64 off) ||| k = base + BitVec.ofNat 64 (off + k.toNat) := by
  have hMod : (base + BitVec.ofNat 64 off).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hEq : base + BitVec.ofNat 64 (off + k.toNat) = (base + BitVec.ofNat 64 off) + k := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc]
  rw [hEq]
  have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  have hLo : (base + BitVec.ofNat 64 off) &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod]; exact hMod
  have hHi : k &&& 15#64 = k := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hk
  have hCore : ∀ x y : BitVec 64, x &&& 15#64 = 0#64 → y &&& 15#64 = y → (x ||| y) = x + y := by
    intro x y hx hy; bv_solve
  exact hCore _ _ hLo hHi

theorem bv64_add_toNat_le {base : BitVec 64} {off n limit : Nat}
    (hb : base.toNat + limit ≤ 2 ^ 64) (h : off + n ≤ limit) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; have := (base + BitVec.ofNat 64 off).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_page_add_off (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0x0000000000000fff#64) = x := by
  bv_solve

/-! ### 1c. `ptsTo` Splitting & Reassembly Helpers -/

theorem ptsTo_split_slice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hEnd : off + len ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  have h1 : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have hD : bs.drop (off + len) = (bs.drop off).drop len := by rw [List.drop_drop, Nat.add_comm]
    rw [hD, List.take_append_drop, List.take_append_drop]
  have hL1 : (bs.take off).length = off := by simp; omega
  have hL2 : ((bs.drop off).take len).length = len := by simp; omega
  conv_lhs => rw [h1]
  rw [AtomSep.ptsTo_append (by simp [hL1]; omega), hL1,
    AtomSep.ptsTo_append (by simp [hL2]; omega), hL2, bv64_add_ofNat_add]

theorem ptsTo_merge_slice {base : BitVec 64} {dq : Dfrac} {bs patch : List (BitVec 8)}
    {off len : Nat} (hEnd : off + len ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hPLen : patch.length = len) :
    (ptsTo base dq (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) dq patch ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) =
      ptsTo base dq (updateBytes bs off patch) := by
  have hL1 : (bs.take off).length = off := by simp; omega
  have hL3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  symm; simp only [updateBytes, hPLen, List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp [hL1, hPLen, hL3]; omega), hL1,
    AtomSep.ptsTo_append (by simp [hPLen, hL3]; omega), hPLen, bv64_add_ofNat_add]

theorem ptsTo_split_two_ordered {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 : Nat} (hOrd : o1 + l1 ≤ o2) (hEnd : o2 + l2 ≤ bs.length)
    (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take o1) ∗
        ptsTo (base + BitVec.ofNat 64 o1) dq ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 (o1 + l1)) dq ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
        ptsTo (base + BitVec.ofNat 64 o2) dq ((bs.drop o2).take l2) ∗
        ptsTo (base + BitVec.ofNat 64 (o2 + l2)) dq (bs.drop (o2 + l2))) := by
  rw [ptsTo_split_slice (off := o1) (len := l1) (by omega) hBnd]
  have hTail := ptsTo_split_slice (base := base + BitVec.ofNat 64 (o1 + l1)) (dq := dq)
    (bs := bs.drop (o1 + l1)) (off := o2 - (o1 + l1)) (len := l2) (by simp; omega) (by simp; omega)
  rw [List.drop_drop, bv64_add_ofNat_add, bv64_add_ofNat_add,
    show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega,
    show o1 + l1 + (o2 - (o1 + l1) + l2) = o2 + l2 by omega,
    List.drop_drop, show o1 + l1 + (o2 - (o1 + l1) + l2) = o2 + l2 by omega] at hTail
  rw [hTail]

theorem ptsTo_merge_two_ordered {base : BitVec 64} {dq : Dfrac} {bs p1 : List (BitVec 8)}
    {o1 l1 o2 l2 : Nat} (hOrd : o1 + l1 ≤ o2) (hEnd : o2 + l2 ≤ bs.length)
    (hBnd : bs.length ≤ 2 ^ 64) (hp1 : p1.length = l1) :
    (ptsTo base dq (bs.take o1) ∗
      ptsTo (base + BitVec.ofNat 64 o1) dq p1 ∗
      ptsTo (base + BitVec.ofNat 64 (o1 + l1)) dq ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
      ptsTo (base + BitVec.ofNat 64 o2) dq ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 (o2 + l2)) dq (bs.drop (o2 + l2))) =
      ptsTo base dq (updateBytes bs o1 p1) := by
  have hTail := ptsTo_split_slice (base := base + BitVec.ofNat 64 (o1 + l1)) (dq := dq)
    (bs := bs.drop (o1 + l1)) (off := o2 - (o1 + l1)) (len := l2) (by simp; omega) (by simp; omega)
  rw [List.drop_drop, bv64_add_ofNat_add, bv64_add_ofNat_add,
    show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega,
    show o1 + l1 + (o2 - (o1 + l1) + l2) = o2 + l2 by omega,
    List.drop_drop, show o1 + l1 + (o2 - (o1 + l1) + l2) = o2 + l2 by omega] at hTail
  rw [← ptsTo_merge_slice (off := o1) (len := l1) (by omega) hBnd hp1, hTail]

/-! Generic interval-carving engine proving `ptsTo_split_two_disjoint` and
    `ptsTo_split_four_disjoint` without `k!` case explosions. -/

private def rangeDisj (a b : Nat × Nat) : Prop :=
  a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

private def interpRanges (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    List (Nat × Nat) → SepProp
  | [] => emp
  | (o, l) :: rest =>
      ptsTo (base + BitVec.ofNat 64 o) dq ((bs.drop o).take l) ∗ interpRanges base dq bs rest

private theorem interpRanges_congr {base : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    {rs : List (Nat × Nat)}
    (h : ∀ r ∈ rs, (bs1.drop r.1).take r.2 = (bs2.drop r.1).take r.2) :
    interpRanges base dq bs1 rs = interpRanges base dq bs2 rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      rcases r with ⟨o, l⟩; simp only [interpRanges]
      rw [h (o, l) (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem carve_one_from_list {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hBnd : bs.length ≤ 2 ^ 64) {o l : Nat} :
    ∀ {rs : List (Nat × Nat)},
      (∀ r ∈ rs, r.1 + r.2 ≤ bs.length) →
      rs.Pairwise rangeDisj →
      (∃ r ∈ rs, r.1 ≤ o ∧ o + l ≤ r.1 + r.2) →
      ∃ rs' : List (Nat × Nat),
        rs'.Pairwise rangeDisj ∧
        (∀ r' ∈ rs', (r' ∈ rs ∧ rangeDisj r' (o, l)) ∨
          ∃ r ∈ rs, r.1 ≤ o ∧ o + l ≤ r.1 + r.2 ∧
            (r' = (r.1, o - r.1) ∨ r' = (o + l, r.1 + r.2 - (o + l)))) ∧
        (∀ j, (∃ r ∈ rs, r.1 ≤ j ∧ j < r.1 + r.2) → (j < o ∨ o + l ≤ j) →
          ∃ r' ∈ rs', r'.1 ≤ j ∧ j < r'.1 + r'.2) ∧
        (∀ bs' : List (BitVec 8), bs'.length = bs.length →
          interpRanges base dq bs' rs =
            (ptsTo (base + BitVec.ofNat 64 o) dq ((bs'.drop o).take l) ∗
              interpRanges base dq bs' rs'))
  | [], _, _, ⟨_, h, _⟩ => nomatch h
  | (a, len) :: rest, hWf, hPair, hEx => by
      have ⟨hHdRest, hRestPair⟩ := List.pairwise_cons.mp hPair
      by_cases hIn : a ≤ o ∧ o + l ≤ a + len
      · refine ⟨(a, o - a) :: (o + l, a + len - (o + l)) :: rest, ?_, ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hRestPair⟩⟩
          · intro r' hr'
            rcases List.mem_cons.mp hr' with rfl | hr2
            · exact Or.inl (by dsimp; omega)
            · have hd := hHdRest r' hr2; unfold rangeDisj at hd ⊢; omega
          · intro r' hr2; have hd := hHdRest r' hr2; unfold rangeDisj at hd ⊢; omega
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr1
          · exact Or.inr ⟨(a, len), List.mem_cons_self .., hIn.1, hIn.2, Or.inl rfl⟩
          · rcases List.mem_cons.mp hr1 with rfl | hr2
            · exact Or.inr ⟨(a, len), List.mem_cons_self .., hIn.1, hIn.2, Or.inr rfl⟩
            · have hd := hHdRest r' hr2
              exact Or.inl ⟨List.mem_cons_of_mem _ hr2, by unfold rangeDisj at hd ⊢; omega⟩
        · intro j ⟨r, hr, hlo, hhi⟩ hOut
          rcases List.mem_cons.mp hr with rfl | hr2
          · rcases hOut with hj | hj
            · exact ⟨(a, o - a), List.mem_cons_self .., hlo, by omega⟩
            · exact ⟨(o + l, a + len - (o + l)), List.mem_cons_of_mem _ (List.mem_cons_self ..), hj, by omega⟩
          · exact ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2), hlo, hhi⟩
        · intro bs' hLen'
          have hLe : a + len ≤ bs'.length := by have := hWf (a, len) (List.mem_cons_self ..); omega
          have hSp := ptsTo_split_slice (base := base + BitVec.ofNat 64 a) (dq := dq)
            (bs := (bs'.drop a).take len) (off := o - a) (len := l) (by simp; omega) (by simp; omega)
          rw [bv64_add_ofNat_add, bv64_add_ofNat_add, Nat.add_sub_of_le hIn.1,
            show a + (o - a + l) = o + l by omega,
            List.take_take, Nat.min_eq_left (by omega : o - a ≤ len),
            slice_of_slice (by omega : o - a + l ≤ len), Nat.add_sub_of_le hIn.1,
            List.drop_take, List.drop_drop, show a + (o - a + l) = o + l by omega,
            show len - (o - a + l) = a + len - (o + l) by omega] at hSp
          simp only [interpRanges]; rw [hSp]; sep_perm
      · have hEx' : ∃ r ∈ rest, r.1 ≤ o ∧ o + l ≤ r.1 + r.2 := by
          rcases hEx with ⟨r, hr, hlo, hhi⟩
          rcases List.mem_cons.mp hr with rfl | hr2
          · exact absurd ⟨hlo, hhi⟩ hIn
          · exact ⟨r, hr2, hlo, hhi⟩
        obtain ⟨rs', hPair', hMem', hCov', hEq'⟩ := carve_one_from_list hBnd
          (fun r hr => hWf r (List.mem_cons_of_mem _ hr)) hRestPair hEx'
        refine ⟨(a, len) :: rs', ?_, ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun r' hr' => ?_, hPair'⟩
          rcases hMem' r' hr' with ⟨hr, _⟩ | ⟨r, hr, h1, h2, h3⟩
          · exact hHdRest r' hr
          · have hd := hHdRest r hr
            rcases h3 with rfl | rfl <;> (unfold rangeDisj at hd ⊢; omega)
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr2
          · rcases hEx' with ⟨r, hr, h1, h2⟩
            have hd := hHdRest r hr
            exact Or.inl ⟨List.mem_cons_self .., by unfold rangeDisj at hd ⊢; omega⟩
          · rcases hMem' r' hr2 with ⟨h1, h2⟩ | ⟨r, hr, h1, h2, h3⟩
            · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
            · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h1, h2, h3⟩
        · intro j ⟨r, hr, hlo, hhi⟩ hOut
          rcases List.mem_cons.mp hr with rfl | hr2
          · exact ⟨(a, len), List.mem_cons_self .., hlo, hhi⟩
          · obtain ⟨r', hr', h1, h2⟩ := hCov' j ⟨r, hr2, hlo, hhi⟩ hOut
            exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩
        · intro bs' hLen'
          simp only [interpRanges]; rw [hEq' bs' hLen']; sep_perm

private def CarveInv (n : Nat) (carved rs : List (Nat × Nat)) : Prop :=
  (∀ r ∈ rs, r.1 + r.2 ≤ n ∧ (r.1 + r.2 = n ∨ ∃ c ∈ carved, c.1 = r.1 + r.2) ∧
    ∀ c ∈ carved, rangeDisj r c) ∧
  rs.Pairwise rangeDisj ∧
  (∀ j < n, (∀ c ∈ carved, j < c.1 ∨ c.1 + c.2 ≤ j) → ∃ r ∈ rs, r.1 ≤ j ∧ j < r.1 + r.2)

private theorem carve_step {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hBnd : bs.length ≤ 2 ^ 64) {carved rs : List (Nat × Nat)} {o l : Nat}
    (hInv : CarveInv bs.length carved rs) (hEnd : o + l ≤ bs.length)
    (hDisj : ∀ c ∈ carved, rangeDisj (o, l) c) :
    ∃ (carved' rs' : List (Nat × Nat)),
      CarveInv bs.length carved' rs' ∧
      (∀ c ∈ carved, c ∈ carved') ∧
      (0 < l → (o, l) ∈ carved') ∧
      (∀ c ∈ carved', c ∈ carved ∨ c = (o, l)) ∧
      (∀ bs' : List (BitVec 8), bs'.length = bs.length →
        interpRanges base dq bs' rs =
          (ptsTo (base + BitVec.ofNat 64 o) dq ((bs'.drop o).take l) ∗ interpRanges base dq bs' rs')) := by
  rcases hInv with ⟨hRs, hPair, hCov⟩
  by_cases hl : l = 0
  · subst hl
    refine ⟨carved, rs, ⟨hRs, hPair, hCov⟩, fun _ h => h, fun h => absurd h (by omega),
      fun _ h => Or.inl h, fun bs' _ => ?_⟩
    simp [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
  · have hInSome : ∃ r ∈ rs, r.1 ≤ o ∧ o + l ≤ r.1 + r.2 := by
      obtain ⟨r, hr, hlo, hhi⟩ := hCov o (by omega) fun c hc => by
        have hd := hDisj c hc; unfold rangeDisj at hd; omega
      obtain ⟨_, hE, _⟩ := hRs r hr
      refine ⟨r, hr, hlo, ?_⟩
      rcases hE with hN | ⟨c, hc, heq⟩
      · omega
      · have hd := hDisj c hc; unfold rangeDisj at hd; omega
    obtain ⟨rs', hPair', hMem', hCov', hEq'⟩ :=
      carve_one_from_list hBnd (fun r hr => (hRs r hr).1) hPair hInSome
    refine ⟨(o, l) :: carved, rs', ⟨?_, hPair', ?_⟩,
      fun _ h => List.mem_cons_of_mem _ h, fun _ => List.mem_cons_self ..,
      fun _ h => by rcases List.mem_cons.mp h with rfl | h'; exact Or.inr rfl; exact Or.inl h', hEq'⟩
    · intro r' hr'
      rcases hMem' r' hr' with ⟨hr, hD⟩ | ⟨r, hr, h1, h2, h3⟩
      · obtain ⟨hLe, hE, hDC⟩ := hRs r' hr
        refine ⟨hLe, ?_, fun c hc => ?_⟩
        · rcases hE with hN | ⟨c, hc, heq⟩
          · exact Or.inl hN
          · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, heq⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact hD
          · exact hDC c hc'
      · obtain ⟨hLe, hE, hDC⟩ := hRs r hr
        rcases h3 with rfl | rfl
        · refine ⟨by dsimp; omega, Or.inr ⟨(o, l), List.mem_cons_self .., by dsimp; omega⟩, fun c hc => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl (by dsimp; omega)
          · have hd := hDC c hc'; unfold rangeDisj at hd ⊢; omega
        · refine ⟨by dsimp; omega, ?_, fun c hc => ?_⟩
          · rcases hE with hN | ⟨c, hc, heq⟩
            · exact Or.inl (by dsimp; omega)
            · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, by dsimp; omega⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact Or.inr (by dsimp; omega)
            · have hd := hDC c hc'; unfold rangeDisj at hd ⊢; omega
    · intro j hj hNot
      exact hCov' j (hCov j hj fun c hc => hNot c (List.mem_cons_of_mem _ hc))
        (hNot (o, l) (List.mem_cons_self ..))

theorem ptsTo_split_four_disjoint {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 : Nat}
    (h1 : o1 + l1 ≤ bs.length) (h2 : o2 + l2 ≤ bs.length)
    (h3 : o3 + l3 ≤ bs.length) (h4 : o4 + l4 ≤ bs.length)
    (h12 : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (h13 : o1 + l1 ≤ o3 ∨ o3 + l3 ≤ o1)
    (h14 : o1 + l1 ≤ o4 ∨ o4 + l4 ≤ o1) (h23 : o2 + l2 ≤ o3 ∨ o3 + l3 ≤ o2)
    (h24 : o2 + l2 ≤ o4 ∨ o4 + l4 ≤ o2) (h34 : o3 + l3 ≤ o4 ∨ o4 + l4 ≤ o3)
    (hBnd : bs.length ≤ 2 ^ 64) :
    ∃ rest : SepProp,
      ptsTo base dq bs =
        (ptsTo (base + BitVec.ofNat 64 o1) dq ((bs.drop o1).take l1) ∗
          ptsTo (base + BitVec.ofNat 64 o2) dq ((bs.drop o2).take l2) ∗
          ptsTo (base + BitVec.ofNat 64 o3) dq ((bs.drop o3).take l3) ∗
          ptsTo (base + BitVec.ofNat 64 o4) dq ((bs.drop o4).take l4) ∗ rest) ∧
      (∀ p1 : List (BitVec 8), p1.length = l1 →
        (ptsTo (base + BitVec.ofNat 64 o1) dq p1 ∗
          ptsTo (base + BitVec.ofNat 64 o2) dq ((bs.drop o2).take l2) ∗
          ptsTo (base + BitVec.ofNat 64 o3) dq ((bs.drop o3).take l3) ∗
          ptsTo (base + BitVec.ofNat 64 o4) dq ((bs.drop o4).take l4) ∗ rest) =
          ptsTo base dq (updateBytes bs o1 p1)) := by
  have hInv0 : CarveInv bs.length [] [(0, bs.length)] :=
    ⟨fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact ⟨by omega, Or.inl (by omega), fun _ h => nomatch h⟩,
     List.pairwise_singleton _ _,
     fun j hj _ => ⟨(0, bs.length), List.mem_singleton_self _, Nat.zero_le j, by omega⟩⟩
  have hInit : ∀ bs' : List (BitVec 8), bs'.length = bs.length →
      ptsTo base dq bs' = interpRanges base dq bs' [(0, bs.length)] := fun bs' hL => by
    simp [interpRanges, ← hL, AtomSep.sepConj_emp]
  obtain ⟨c1, rs1, hInv1, _, hMem1, hSub1, hE1⟩ :=
    carve_step (base := base) (dq := dq) hBnd hInv0 h1 (fun _ h => nomatch h)
  obtain ⟨c2, rs2, hInv2, hSub12, _, hSub2, hE2⟩ :=
    carve_step (base := base) (dq := dq) hBnd hInv1 h2 fun c hc => by
      rcases hSub1 c hc with h | rfl
      · exact nomatch h
      · exact Or.symm h12
  obtain ⟨c3, rs3, hInv3, hSub23, _, hSub3, hE3⟩ :=
    carve_step (base := base) (dq := dq) hBnd hInv2 h3 fun c hc => by
      rcases hSub2 c hc with hc1 | rfl
      · rcases hSub1 c hc1 with h | rfl
        · exact nomatch h
        · exact Or.symm h13
      · exact Or.symm h23
  obtain ⟨c4, rs4, hInv4, hSub34, _, _, hE4⟩ :=
    carve_step (base := base) (dq := dq) hBnd hInv3 h4 fun c hc => by
      rcases hSub3 c hc with hc2 | rfl
      · rcases hSub2 c hc2 with hc1 | rfl
        · rcases hSub1 c hc1 with h | rfl
          · exact nomatch h
          · exact Or.symm h14
        · exact Or.symm h24
      · exact Or.symm h34
  refine ⟨interpRanges base dq bs rs4, ?_, ?_⟩
  · rw [hInit bs rfl, hE1 bs rfl, hE2 bs rfl, hE3 bs rfl, hE4 bs rfl]
  · intro p1 hp1
    have hULen : (updateBytes bs o1 p1).length = bs.length := updateBytes_length (by omega)
    have hU := hInit (updateBytes bs o1 p1) hULen
    rw [hE1 _ hULen, hE2 _ hULen, hE3 _ hULen, hE4 _ hULen] at hU
    have hS1 : ((updateBytes bs o1 p1).drop o1).take l1 = p1 := by
      rw [← hp1]; exact updateBytes_slice_eq (by omega)
    have hS2 : ((updateBytes bs o1 p1).drop o2).take l2 = (bs.drop o2).take l2 :=
      updateBytes_slice_disjoint (by omega) (by omega)
    have hS3 : ((updateBytes bs o1 p1).drop o3).take l3 = (bs.drop o3).take l3 :=
      updateBytes_slice_disjoint (by omega) (by omega)
    have hS4 : ((updateBytes bs o1 p1).drop o4).take l4 = (bs.drop o4).take l4 :=
      updateBytes_slice_disjoint (by omega) (by omega)
    have hRS : interpRanges base dq (updateBytes bs o1 p1) rs4 = interpRanges base dq bs rs4 := by
      by_cases hl1 : l1 = 0
      · subst hl1; have hp1' : p1 = [] := List.eq_nil_of_length_eq_zero hp1; subst hp1'
        rw [updateBytes_noop_of_eq bs [] o1 rfl]
      · refine interpRanges_congr fun r hr => ?_
        have hIn4 : (o1, l1) ∈ c4 := hSub34 _ (hSub23 _ (hSub12 _ (hMem1 (by omega))))
        have hDisj1 := (hInv4.1 r hr).2.2 (o1, l1) hIn4
        exact updateBytes_slice_disjoint (by omega) (by unfold rangeDisj at hDisj1; omega)
    rw [hU, hS1, hS2, hS3, hS4, hRS]

theorem ptsTo_split_two_disjoint {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 : Nat} (h1 : o1 + l1 ≤ bs.length) (h2 : o2 + l2 ≤ bs.length)
    (hDisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (hBnd : bs.length ≤ 2 ^ 64) :
    ∃ rest : SepProp,
      ptsTo base dq bs =
        (ptsTo (base + BitVec.ofNat 64 o1) dq ((bs.drop o1).take l1) ∗
          ptsTo (base + BitVec.ofNat 64 o2) dq ((bs.drop o2).take l2) ∗ rest) ∧
      (∀ p1 : List (BitVec 8), p1.length = l1 →
        (ptsTo (base + BitVec.ofNat 64 o1) dq p1 ∗
          ptsTo (base + BitVec.ofNat 64 o2) dq ((bs.drop o2).take l2) ∗ rest) =
          ptsTo base dq (updateBytes bs o1 p1)) := by
  rcases hDisj with hOrd | hOrd
  · refine ⟨ptsTo base dq (bs.take o1) ∗
        ptsTo (base + BitVec.ofNat 64 (o1 + l1)) dq ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
        ptsTo (base + BitVec.ofNat 64 (o2 + l2)) dq (bs.drop (o2 + l2)), ?_, ?_⟩
    · rw [ptsTo_split_two_ordered hOrd h2 hBnd]; sep_perm
    · intro p1 hp1; rw [← ptsTo_merge_two_ordered hOrd h2 hBnd hp1]; sep_perm
  · refine ⟨ptsTo base dq (bs.take o2) ∗
        ptsTo (base + BitVec.ofNat 64 (o2 + l2)) dq ((bs.drop (o2 + l2)).take (o1 - (o2 + l2))) ∗
        ptsTo (base + BitVec.ofNat 64 (o1 + l1)) dq (bs.drop (o1 + l1)), ?_, ?_⟩
    · rw [ptsTo_split_two_ordered hOrd h1 hBnd]; sep_perm
    · intro p1 hp1
      have hTail := ptsTo_merge_slice (base := base + BitVec.ofNat 64 (o2 + l2)) (dq := dq)
        (bs := bs.drop (o2 + l2)) (patch := p1) (off := o1 - (o2 + l2)) (len := l1)
        (by simp; omega) (by simp; omega) hp1
      rw [bv64_add_ofNat_add, bv64_add_ofNat_add, Nat.add_sub_of_le hOrd,
        show o2 + l2 + (o1 - (o2 + l2) + l1) = o1 + l1 by omega,
        List.drop_drop, show o2 + l2 + (o1 - (o2 + l2) + l1) = o1 + l1 by omega] at hTail
      have hEqU : updateBytes (bs.drop (o2 + l2)) (o1 - (o2 + l2)) p1 =
          (updateBytes bs o1 p1).drop (o2 + l2) := by
        apply List.ext_getElem?; intro k
        have hEnd1 : o1 + p1.length ≤ bs.length := by omega
        have hEnd2 : (o1 - (o2 + l2)) + p1.length ≤ (bs.drop (o2 + l2)).length := by simp; omega
        by_cases hIn : o1 ≤ o2 + l2 + k ∧ o2 + l2 + k < o1 + p1.length
        · have hIn2 : o1 - (o2 + l2) ≤ k ∧ k < o1 - (o2 + l2) + p1.length := by omega
          rw [updateBytes_getElem?_inside hEnd2 hIn2.1 hIn2.2, List.getElem?_drop,
            updateBytes_getElem?_inside hEnd1 hIn.1 hIn.2]
          congr 1; omega
        · rw [updateBytes_getElem?_outside hEnd2 (by omega), List.getElem?_drop,
            List.getElem?_drop, updateBytes_getElem?_outside hEnd1 (by omega)]
      have hPre : (updateBytes bs o1 p1).take o2 = bs.take o2 := by
        have := updateBytes_slice_disjoint (bs := bs) (patch := p1) (off := o1) (off' := 0) (len' := o2)
          (by omega) (Or.inl (by omega))
        simpa using this
      have hMid : ((updateBytes bs o1 p1).drop o2).take l2 = (bs.drop o2).take l2 :=
        updateBytes_slice_disjoint (by omega) (Or.inl (by omega))
      have hSpU := ptsTo_split_slice (base := base) (dq := dq) (bs := updateBytes bs o1 p1)
        (off := o2) (len := l2) (by rw [updateBytes_length (by omega)]; omega)
        (by rw [updateBytes_length (by omega)]; exact hBnd)
      rw [hSpU, hPre, hMid, ← hEqU, ← hTail]; sep_perm

theorem ptsTo_split3 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {n1 n2 : Nat} (h12 : n1 + n2 ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take n1) ∗
        ptsTo (base + BitVec.ofNat 64 n1) dq ((bs.drop n1).take n2) ∗
        ptsTo (base + BitVec.ofNat 64 (n1 + n2)) dq (bs.drop (n1 + n2))) :=
  ptsTo_split_slice h12 hBnd

theorem ptsTo_join3 {base : BitVec 64} {dq : Dfrac} {a b c : List (BitVec 8)}
    {n1 n2 : Nat} (ha : a.length = n1) (hb : b.length = n2) (hBnd : a.length + b.length + c.length ≤ 2 ^ 64) :
    (ptsTo base dq a ∗ ptsTo (base + BitVec.ofNat 64 n1) dq b ∗
      ptsTo (base + BitVec.ofNat 64 (n1 + n2)) dq c) = ptsTo base dq (a ++ b ++ c) := by
  rw [List.append_assoc, AtomSep.ptsTo_append (by simp; omega), ha,
    AtomSep.ptsTo_append (by simp; omega), hb, bv64_add_ofNat_add]

theorem ptsTo_split5 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {n1 n2 n3 n4 : Nat} (hEnd : n1 + n2 + n3 + n4 ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take n1) ∗
        ptsTo (base + BitVec.ofNat 64 n1) dq ((bs.drop n1).take n2) ∗
        ptsTo (base + BitVec.ofNat 64 (n1 + n2)) dq ((bs.drop (n1 + n2)).take n3) ∗
        ptsTo (base + BitVec.ofNat 64 (n1 + n2 + n3)) dq ((bs.drop (n1 + n2 + n3)).take n4) ∗
        ptsTo (base + BitVec.ofNat 64 (n1 + n2 + n3 + n4)) dq (bs.drop (n1 + n2 + n3 + n4))) := by
  rw [ptsTo_split_slice (off := n1) (len := n2) (by omega) hBnd]
  have hTail := ptsTo_split_slice (base := base + BitVec.ofNat 64 (n1 + n2)) (dq := dq)
    (bs := bs.drop (n1 + n2)) (off := n3) (len := n4) (by simp; omega) (by simp; omega)
  rw [List.drop_drop, bv64_add_ofNat_add, bv64_add_ofNat_add, List.drop_drop,
    show n1 + n2 + (n3 + n4) = n1 + n2 + n3 + n4 by omega] at hTail
  rw [hTail]

theorem ptsTo_join5 {base : BitVec 64} {dq : Dfrac} {a b c d e : List (BitVec 8)}
    {n1 n2 n3 n4 : Nat} (ha : a.length = n1) (hb : b.length = n2) (hc : c.length = n3) (hd : d.length = n4)
    (hBnd : a.length + b.length + c.length + d.length + e.length ≤ 2 ^ 64) :
    (ptsTo base dq a ∗ ptsTo (base + BitVec.ofNat 64 n1) dq b ∗
      ptsTo (base + BitVec.ofNat 64 (n1 + n2)) dq c ∗
      ptsTo (base + BitVec.ofNat 64 (n1 + n2 + n3)) dq d ∗
      ptsTo (base + BitVec.ofNat 64 (n1 + n2 + n3 + n4)) dq e) =
      ptsTo base dq (a ++ b ++ c ++ d ++ e) := by
  have h1 := ptsTo_join3 (base := base) (dq := dq) (a := a) (b := b) (c := c ++ d ++ e)
    ha hb (by simp; omega)
  have h2 := ptsTo_join3 (base := base + BitVec.ofNat 64 (n1 + n2)) (dq := dq)
    (a := c) (b := d) (c := e) hc hd (by simp; omega)
  rw [bv64_add_ofNat_add, bv64_add_ofNat_add, show n1 + n2 + (n3 + n4) = n1 + n2 + n3 + n4 by omega] at h2
  have hApp : a ++ b ++ c ++ d ++ e = a ++ b ++ (c ++ d ++ e) := by simp [List.append_assoc]
  rw [hApp, ← h1, ← h2]

theorem interpBufMem_singleton_init (b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init b dq bs] = ptsTo b dq bs := by
  simp [interpBufMem, interpBufCell, AtomSep.sepConj_emp]

theorem interpBufMem_pair_init (b0 b1 : BitVec 64) (dq0 dq1 : Dfrac) (bs0 bs1 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init b0 dq0 bs0, .init b1 dq1 bs1] =
      (ptsTo b0 dq0 bs0 ∗ ptsTo b1 dq1 bs1) := by
  simp [interpBufMem, interpBufCell, AtomSep.sepConj_emp]

theorem interpBufMem_triple_init (b0 b1 b2 : BitVec 64) (dq0 dq1 dq2 : Dfrac)
    (bs0 bs1 bs2 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic [.init b0 dq0 bs0, .init b1 dq1 bs1, .init b2 dq2 bs2] =
      (ptsTo b0 dq0 bs0 ∗ ptsTo b1 dq1 bs1 ∗ ptsTo b2 dq2 bs2) := by
  simp [interpBufMem, interpBufCell, AtomSep.sepConj_emp]

theorem interpBufMem_quad_init (b0 b1 b2 b3 : BitVec 64) (dq0 dq1 dq2 dq3 : Dfrac)
    (bs0 bs1 bs2 bs3 : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic
      [.init b0 dq0 bs0, .init b1 dq1 bs1, .init b2 dq2 bs2, .init b3 dq3 bs3] =
      (ptsTo b0 dq0 bs0 ∗ ptsTo b1 dq1 bs1 ∗ ptsTo b2 dq2 bs2 ∗ ptsTo b3 dq3 bs3) := by
  simp [interpBufMem, interpBufCell, AtomSep.sepConj_emp]

/-! ### 1d. Shared SIMD & Rejection-Sampling Helpers -/

theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (i : Fin 16) :
    lane8 (pack16x8 f) i = f i := by
  fin_cases i <;> unfold lane8 pack16x8 <;> bv_solve

theorem bvInsertBits_8_4_eq_rej12D1W32 (b0 b1 : BitVec 8) :
    bvInsertBits 8 4 (b0.zeroExtend 32) (b1.zeroExtend 32) = rej12D1W32 b0 b1 := by
  unfold bvInsertBits rej12D1W32; bv_solve

theorem lshr4_or_shl4_eq_rej12D2W32 (b1 b2 : BitVec 8) :
    (b1.zeroExtend 32 >>> 4#32) ||| (b2.zeroExtend 32 <<< 4#32) = rej12D2W32 b1 b2 := by
  unfold rej12D2W32; bv_solve

theorem evalPure_simdSshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdShifts.evalPure_simdSshl8h pc rm rn rd rb

theorem evalSimdImmShiftPure_sshr_8h (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs)
    (h16 : 16 ≤ (immh ++ immb).toNat) (h32 : (immh ++ immb).toNat < 32) :
    AtomSep.evalSimdImmShiftPure? pc true false immh immb 0#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) (32 - (immh ++ immb).toNat))) :=
  evalSimdImmShiftPure?_sshr_8h pc immh immb rn rd rb h16 h32

theorem evalSimdImmShiftPure_usra_2d (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (hhi : immh.getLsbD 3 = true) :
    AtomSep.evalSimdImmShiftPure? pc true true immh immb 2#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdUsra2d (rb.readVReg128 rd) (rb.readVReg128 rn) (128 - (immh ++ immb).toNat))) :=
  evalSimdImmShiftPure?_usra_2d pc immh immb rn rd rb hhi

theorem evalSimdImmShiftPure_shrn_4h_16 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalSimdImmShiftPure? pc false false 2#4 0#3 16#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShrn4h16 (rb.readVReg128 rn))) :=
  evalSimdImmShiftPure?_shrn_4h_16 pc rn rd rb

/-! ### 1e. Shared `memset` / `memcpy` `V4CallSpec`s & Stack Call Steppers -/

@[expose] def memsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dstBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full dstBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let ch := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (ch.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝

@[expose] def memsetUninitV4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let ch := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ptsTo dst .full (List.replicate n.toNat (ch.truncate 8)) ∗ ⌜rets = [.int .w64 dst]⌝

/-- Definitionally equal to `KeccakNeon72Pad.memcpyFullV4Spec`. -/
@[expose] def memcpyFullV4Spec (ccId : CallConvId) (dq : Dfrac)
    (dstBs srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜dstBs.length = n.toNat ∧ srcBs.length = n.toNat ∧
      dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo dst .full dstBs ∗ ptsTo src dq srcBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rets = [.int .w64 dst]⌝

@[expose] def memcpyUninitV4Spec (ccId : CallConvId) (dq : Dfrac)
    (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    let n := (args.getD 2 (.int .w64 0#64)).as64
    ⌜srcBs.length = n.toNat ∧
      dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
  post := fun args rets =>
    let dst := (args.getD 0 (.int .w64 0#64)).as64
    let src := (args.getD 1 (.int .w64 0#64)).as64
    ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rets = [.int .w64 dst]⌝

section CallHelpers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {sym : SymId} {cc : CallConvId} {F : SepProp}

theorem arm64WpFuncM_call_memset_stack {α : Type} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base ch : BitVec 64} {stack : List (BitVec 8)} {dstOff n : Nat} {k : List Val → FuncM α}
    (hMemset : envCtx.calls sym cc (memsetFullV4Spec cc ((stack.drop dstOff).take n)))
    (hBase : base.toNat + stack.length ≤ 2 ^ 64)
    (hSLen : stack.length < 2 ^ 64) (hDst : dstOff + n ≤ stack.length)
    (hCont : (ptsTo base .full (updateBytes stack dstOff (List.replicate n (ch.truncate 8))) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (base + BitVec.ofNat 64 dstOff)])) :
    (ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (.call sym cc [.int .w64 (base + BitVec.ofNat 64 dstOff), .int .w64 ch,
        .int .w64 (BitVec.ofNat 64 n)] k) := by
  let oldSlice := (stack.drop dstOff).take n
  let rest := ptsTo base .full (stack.take dstOff) ∗
    ptsTo (base + BitVec.ofNat 64 (dstOff + n)) .full (stack.drop (dstOff + n))
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine arm64WpFuncM_call (memsetFullV4Spec cc oldSlice) hMemset (F := rest ∗ F) ?_ ?_
  · rw [ptsTo_split_slice (off := dstOff) (len := n) hDst (by omega)]
    dsimp only [memsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn]
    have hPure : oldSlice.length = n ∧ (base + BitVec.ofNat 64 dstOff).toNat + n ≤ 2 ^ 64 :=
      ⟨by simp only [oldSlice, List.length_take, List.length_drop]; omega, bv64_add_toNat_le hBase hDst⟩
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hPure (Entails.refl _)))
    dsimp only [oldSlice, rest]; sep_perm
  · intro rets
    dsimp only [memsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn, ← AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_right fun hrets => ?_; subst hrets
    have hM := ptsTo_merge_slice (base := base) (dq := .full) (bs := stack)
      (patch := List.replicate n (ch.truncate 8)) (off := dstOff) (len := n) hDst (by omega) List.length_replicate
    refine Entails.trans ?_ hCont; rw [← hM]; dsimp only [rest]; sep_perm

theorem arm64WpFuncM_call_memcpy_stack {α : Type} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base : BitVec 64} {stack : List (BitVec 8)} {dstOff srcOff n : Nat} {k : List Val → FuncM α}
    (hMemcpy : envCtx.calls sym cc
      (memcpyFullV4Spec cc .full ((stack.drop dstOff).take n) ((stack.drop srcOff).take n)))
    (hBase : base.toNat + stack.length ≤ 2 ^ 64) (hSLen : stack.length < 2 ^ 64)
    (hDst : dstOff + n ≤ stack.length) (hSrc : srcOff + n ≤ stack.length)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hCont : (ptsTo base .full (updateBytes stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (base + BitVec.ofNat 64 dstOff)])) :
    (ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (.call sym cc [.int .w64 (base + BitVec.ofNat 64 dstOff),
        .int .w64 (base + BitVec.ofNat 64 srcOff), .int .w64 (BitVec.ofNat 64 n)] k) := by
  let dstSlice := (stack.drop dstOff).take n; let srcSlice := (stack.drop srcOff).take n
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdl : dstSlice.length = n := by simp only [dstSlice, List.length_take, List.length_drop]; omega
  have hsl : srcSlice.length = n := by simp only [srcSlice, List.length_take, List.length_drop]; omega
  obtain ⟨rest, hSp, hRe⟩ := ptsTo_split_two_disjoint (base := base) (dq := .full) (bs := stack)
    hDst hSrc hDisj (by omega)
  refine arm64WpFuncM_call (memcpyFullV4Spec cc .full dstSlice srcSlice) hMemcpy (F := rest ∗ F) ?_ ?_
  · rw [hSp]
    dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn]
    have hPure := And.intro hdl (And.intro hsl
      (And.intro (bv64_add_toNat_le hBase hDst) (bv64_add_toNat_le hBase hSrc)))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hPure (Entails.refl _)))
    dsimp only [dstSlice, srcSlice]; sep_perm
  · intro rets
    dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_right fun hrets => ?_; subst hrets
    refine Entails.trans ?_ hCont; rw [← hRe srcSlice hsl]; dsimp only [srcSlice]; sep_perm

theorem arm64WpFuncM_call_memcpy_from_buf {α : Type} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {base srcPtr : BitVec 64} {dq : Dfrac} {stack srcBs : List (BitVec 8)}
    {dstOff n : Nat} {k : List Val → FuncM α}
    (hMemcpy : envCtx.calls sym cc (memcpyFullV4Spec cc dq ((stack.drop dstOff).take n) srcBs))
    (hBase : base.toNat + stack.length ≤ 2 ^ 64) (hSrcBnd : srcPtr.toNat + n ≤ 2 ^ 64)
    (hSLen : stack.length < 2 ^ 64) (hDst : dstOff + n ≤ stack.length) (hSrcLen : srcBs.length = n)
    (hCont : (ptsTo base .full (updateBytes stack dstOff srcBs) ∗ ptsTo srcPtr dq srcBs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 (base + BitVec.ofNat 64 dstOff)])) :
    (ptsTo base .full stack ∗ ptsTo srcPtr dq srcBs ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (.call sym cc [.int .w64 (base + BitVec.ofNat 64 dstOff), .int .w64 srcPtr,
        .int .w64 (BitVec.ofNat 64 n)] k) := by
  let dstSlice := (stack.drop dstOff).take n
  let rest := ptsTo base .full (stack.take dstOff) ∗
    ptsTo (base + BitVec.ofNat 64 (dstOff + n)) .full (stack.drop (dstOff + n))
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdl : dstSlice.length = n := by simp only [dstSlice, List.length_take, List.length_drop]; omega
  refine arm64WpFuncM_call (memcpyFullV4Spec cc dq dstSlice srcBs) hMemcpy (F := rest ∗ F) ?_ ?_
  · rw [ptsTo_split_slice (off := dstOff) (len := n) hDst (by omega)]
    dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn]
    have hPure := And.intro hdl (And.intro hSrcLen (And.intro (bv64_add_toNat_le hBase hDst) hSrcBnd))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hPure (Entails.refl _)))
    dsimp only [dstSlice, rest]; sep_perm
  · intro rets
    dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_right fun hrets => ?_; subst hrets
    have hM := ptsTo_merge_slice (base := base) (dq := .full) (bs := stack)
      (patch := srcBs) (off := dstOff) (len := n) hDst (by omega) hSrcLen
    refine Entails.trans ?_ hCont; rw [← hM]; dsimp only [rest]; sep_perm

theorem arm64WpFuncM_call_memcpy_uninit {α : Type} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {outDst base : BitVec 64} {stack : List (BitVec 8)} {srcOff n : Nat} {k : List Val → FuncM α}
    (hMemcpy : envCtx.calls sym cc (memcpyUninitV4Spec cc .full ((stack.drop srcOff).take n)))
    (hOut : outDst.toNat + n ≤ 2 ^ 64) (hBase : base.toNat + stack.length ≤ 2 ^ 64)
    (hSLen : stack.length < 2 ^ 64) (hSrc : srcOff + n ≤ stack.length)
    (hCont : (ptsTo outDst .full ((stack.drop srcOff).take n) ∗ ptsTo base .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k [.int .w64 outDst])) :
    (ptsToUninit outDst n ∗ ptsTo base .full stack ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (.call sym cc [.int .w64 outDst, .int .w64 (base + BitVec.ofNat 64 srcOff),
        .int .w64 (BitVec.ofNat 64 n)] k) := by
  let srcSlice := (stack.drop srcOff).take n
  let rest := ptsTo base .full (stack.take srcOff) ∗
    ptsTo (base + BitVec.ofNat 64 (srcOff + n)) .full (stack.drop (srcOff + n))
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsl : srcSlice.length = n := by simp only [srcSlice, List.length_take, List.length_drop]; omega
  refine arm64WpFuncM_call (memcpyUninitV4Spec cc .full srcSlice) hMemcpy (F := rest ∗ F) ?_ ?_
  · rw [ptsTo_split_slice (off := srcOff) (len := n) hSrc (by omega)]
    dsimp only [memcpyUninitV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn]
    have hPure := And.intro hsl (And.intro hOut (bv64_add_toNat_le hBase hSrc))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hPure (Entails.refl _)))
    dsimp only [srcSlice, rest]; sep_perm
  · intro rets
    dsimp only [memcpyUninitV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_right fun hrets => ?_; subst hrets
    have hM := ptsTo_merge_slice (base := base) (dq := .full) (bs := stack)
      (patch := srcSlice) (off := srcOff) (len := n) hSrc (by omega) hsl
    rw [updateBytes_noop_of_eq stack srcSlice srcOff (by rw [hsl])] at hM
    refine Entails.trans ?_ hCont; rw [← hM]; dsimp only [srcSlice, rest]; sep_perm

theorem wpOps_cons_call_arm64
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (spec : V4CallSpec SepProp) {P : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post (envGetList env argVars) rets) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  Entails.trans hPre (ProofLib.Arm64.V4.wpOps_cons_call_erased hCall hCont)

theorem wpOps_call_memset_stack
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base ch : BitVec 64} {stack : List (BitVec 8)} {dstOff n : Nat}
    (hArgs : envGetList env argVars =
      [.int .w64 (base + BitVec.ofNat 64 dstOff), .int .w64 ch, .int .w64 (BitVec.ofNat 64 n)])
    (hMemset : envCtx.calls sym cc (memsetFullV4Spec cc ((stack.drop dstOff).take n)))
    (hBase : base.toNat + stack.length ≤ 2 ^ 64)
    (hSLen : stack.length < 2 ^ 64) (hDst : dstOff + n ≤ stack.length)
    (hCont : (ptsTo base .full (updateBytes stack dstOff (List.replicate n (ch.truncate 8))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (base + BitVec.ofNat 64 dstOff) :: env) k) :
    (ptsTo base .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  let oldSlice := (stack.drop dstOff).take n
  let restSep := ptsTo base .full (stack.take dstOff) ∗
    ptsTo (base + BitVec.ofNat 64 (dstOff + n)) .full (stack.drop (dstOff + n))
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wpOps_cons_call_arm64 (memsetFullV4Spec cc oldSlice) hMemset (F := restSep ∗ F) ?_ ?_
  · rw [hArgs, ptsTo_split_slice (off := dstOff) (len := n) hDst (by omega)]
    dsimp only [memsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn]
    have hPure : oldSlice.length = n ∧ (base + BitVec.ofNat 64 dstOff).toNat + n ≤ 2 ^ 64 :=
      ⟨by simp only [oldSlice, List.length_take, List.length_drop]; omega, bv64_add_toNat_le hBase hDst⟩
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hPure (Entails.refl _)))
    dsimp only [oldSlice, restSep]; sep_perm
  · intro rets; rw [hArgs]
    dsimp only [memsetFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn, ← AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_right fun hrets => ?_; subst hrets
    have hM := ptsTo_merge_slice (base := base) (dq := .full) (bs := stack)
      (patch := List.replicate n (ch.truncate 8)) (off := dstOff) (len := n) hDst (by omega) List.length_replicate
    refine Entails.trans ?_ hCont; rw [← hM]; dsimp only [restSep]; sep_perm

theorem wpOps_call_memcpy_stack
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {stack : List (BitVec 8)} {dstOff srcOff n : Nat}
    (hArgs : envGetList env argVars =
      [.int .w64 (base + BitVec.ofNat 64 dstOff), .int .w64 (base + BitVec.ofNat 64 srcOff),
       .int .w64 (BitVec.ofNat 64 n)])
    (hMemcpy : envCtx.calls sym cc
      (memcpyFullV4Spec cc .full ((stack.drop dstOff).take n) ((stack.drop srcOff).take n)))
    (hBase : base.toNat + stack.length ≤ 2 ^ 64) (hSLen : stack.length < 2 ^ 64)
    (hDst : dstOff + n ≤ stack.length) (hSrc : srcOff + n ≤ stack.length)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hCont : (ptsTo base .full (updateBytes stack dstOff ((stack.drop srcOff).take n)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (base + BitVec.ofNat 64 dstOff) :: env) k) :
    (ptsTo base .full stack ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  let dstSlice := (stack.drop dstOff).take n; let srcSlice := (stack.drop srcOff).take n
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdl : dstSlice.length = n := by simp only [dstSlice, List.length_take, List.length_drop]; omega
  have hsl : srcSlice.length = n := by simp only [srcSlice, List.length_take, List.length_drop]; omega
  obtain ⟨restSep, hSp, hRe⟩ := ptsTo_split_two_disjoint (base := base) (dq := .full) (bs := stack)
    hDst hSrc hDisj (by omega)
  refine wpOps_cons_call_arm64 (memcpyFullV4Spec cc .full dstSlice srcSlice) hMemcpy (F := restSep ∗ F) ?_ ?_
  · rw [hArgs, hSp]
    dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [hn]
    have hPure := And.intro hdl (And.intro hsl
      (And.intro (bv64_add_toNat_le hBase hDst) (bv64_add_toNat_le hBase hSrc)))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hPure (Entails.refl _)))
    dsimp only [dstSlice, srcSlice]; sep_perm
  · intro rets; rw [hArgs]
    dsimp only [memcpyFullV4Spec, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
    rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_right fun hrets => ?_; subst hrets
    refine Entails.trans ?_ hCont; rw [← hRe srcSlice hsl]; dsimp only [srcSlice]; sep_perm

theorem arm64WpFuncM_isaRaw_preserveLow64
    {onExit : ProcessOutcome → Prop} {Q : StepOutcome → SepProp} {Qtail : List Val → SepProp}
    {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {rs : RegEnv}
    {k : List Val → RegEnv → FuncM StepOutcome} {P : SepProp} {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v])
    (hCont : ∀ v' : BitVec 128, v'.truncate 64 = v.truncate 64 →
      P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (.v128 v' :: env) rs k)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.isaRaw 280 argVars) :: rest) env rs k) := by
  have hBind :
      evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig (.isaRaw 280 argVars) :: rest) env rs k =
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [.orig (.isaRaw 280 argVars)] env rs (fun e _ => .ret e)).bind
        (fun env' => evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env' rs k) := rfl
  rw [hBind]; unfold arm64WpFuncM; rw [wpFuncM_bind arm64V4Arch envCtx cfg]
  have hBuf : BufFuncMReaches []
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase [.orig (.isaRaw 280 argVars)] env rs (fun e _ => .ret e))
      (fun env' m' => m' = [] ∧ ∃ v' : BitVec 128, v'.truncate 64 = v.truncate 64 ∧ env' = .v128 v' :: env)
      arm64BufRawSem :=
    buf_step_isaRaw_preserveLow64 hIns fun v' hLo => .ret ⟨rfl, v', hLo, rfl⟩
  have hWp := wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) (F := P)
    (post := fun env' => arm64WpFuncM envCtx cfg onExit Q Qtail
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env' rs k))
    (tailPost := Qtail) hBuf (fun env' m' ⟨hm, v', hLo, hEnv⟩ => by
      subst hm; subst hEnv; change emp ∗ P ⊢ _; rw [AtomSep.emp_sepConj]; exact hCont v' hLo)
  change emp ∗ P ⊢ _ at hWp; rwa [AtomSep.emp_sepConj] at hWp

end CallHelpers

/-! ## Section 2: Generic `wpOps` / `wpBlockPartial` / `wpPromotedBlock` ↔ `BufReaches` Bridges -/

section Bridges

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}

private theorem buildSlotPartition_empty (s sz : Nat) :
    buildSlotPartition s sz Mem2RegPlan.empty = some (if sz == 0 then [] else [.pad 0 sz]) := by
  cases sz <;> simp [buildSlotPartition, collectSlotPieces, sortPiecesByOff, fillGaps, Mem2RegPlan.empty]

theorem planFieldsRes_empty (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) (regs : RegEnv) :
    planFieldsRes arm64V4Arch.logic allocas Mem2RegPlan.empty ab regs = emp := by
  unfold planFieldsRes allSlotPartitions
  have hGen : ∀ (idx : Nat) (slots : List AllocaSlot),
      ((slots.zipIdx idx).map fun (d, s) => (s, (buildSlotPartition s d.size Mem2RegPlan.empty).getD [])).foldr
        (fun (s, ps) acc => arm64V4Arch.logic.sepConj (slotFieldsRes arm64V4Arch.logic (ab s) regs ps) acc)
        arm64V4Arch.logic.emp = emp := by
    intro idx slots
    induction slots generalizing idx with
    | nil => exact arm64V4Arch_logic_emp
    | cons d tl ih =>
        simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons]
        rw [ih (idx + 1), buildSlotPartition_empty]
        cases d.size <;> simp [slotFieldsRes, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp, AtomSep.sepConj_emp]
  exact hGen 0 allocas

theorem checkPlanValid_empty (allocas : List AllocaSlot) :
    checkPlanValid allocas Mem2RegPlan.empty = true := by
  simp only [checkPlanValid, checkPlanLayout, Mem2RegPlan.empty, Bool.and_true, List.all_nil, List.zipIdx_nil]
  rw [List.all_eq_true]; intro p _
  cases p.1.size <;> simp [buildSlotPartition, collectSlotPieces, sortPiecesByOff, fillGaps]

/-- Function-independent lift from `BufFuncMReaches` directly to `wpOps` (arbitrary `onExit`). -/
theorem wpOps_of_bufFuncMReaches
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp}
    {m : BufMem} {Q : List Val → BufMem → Prop} {F : SepProp}
    (hReach : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env [] (fun e _ => .ret e))
      Q arm64BufRawSem)
    (hCont : ∀ env' m', Q env' m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ k env') :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  have hSound := evalPromotedOps_sound (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := onExit)
    (arm64WpSyscall_frame_l .erased cfg onExit)
    [] Mem2RegPlan.empty (checkPlanValid_empty [])
    k (fun _ => emp) k (fun e _ => .ret e)
    ops [] env [] (absEnvMatches_nil ab env) (by simp [RegEnvWf, Mem2RegPlan.empty])
    (fun env' regs' _ _ => by
      rw [planFieldsRes_empty]
      simp only [arm64V4Arch_logic_sepConj, AtomSep.emp_sepConj, wpFuncM]
      exact Entails.refl _)
  have hPO : promoteOps Mem2RegPlan.empty.fields Mem2RegPlan.empty.retArities [] ops = ops.map .orig := by
    simpa [Mem2RegPlan.empty] using promoteOps_empty [] ops
  rw [planFieldsRes_empty, hPO] at hSound
  have hWp := wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg onExit (F := F)
    (post := k) (tailPost := fun _ => emp) hReach hCont
  refine Entails.trans ?_ hSound
  simp only [arm64V4Arch_logic_sepConj, AtomSep.emp_sepConj]; exact hWp

theorem wpBlockStep_enter_arm64
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {fn : V4Fn} {post tailPost : List Val → SepProp} {jump : BlockId → List Val → SepProp}
    {blkId : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hOps : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost blk.term env')) :
    P ⊢ wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump blkId args := by
  unfold wpBlockStep; rw [hBlk]
  change P ⊢ emp ∗ _; rw [AtomSep.emp_sepConj]; exact hOps

/-- Generic lift from `BufReaches (promoteFn fn Mem2RegPlan.empty)` to any `jump` closed under
    `wpBlockStep` (works for `wpBlockPartial` and `wpBlockPartial_loop` invariants). -/
theorem jump_of_bufReaches
    {fn : V4Fn} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs,
      wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs)
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp} {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop b vs [] m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ jump nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ jump b vs := by
  have hAux : ∀ {b vs rs m},
      BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop b vs rs m arm64BufRawSem →
      RegEnvWf Mem2RegPlan.empty.fields rs →
      (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ jump b vs := by
    intro b vs rs m hR
    induction hR with
    | done b vs rs m hStop => intro _; exact hJump b vs rs m hStop
    | stepMid b vs rs m Mid hBuf hMidRet _ ih =>
        intro hWf
        apply Entails.trans _ (hStep b vs)
        have hBlkSound := mem2reg_blockStep_sound (A := arm64V4Arch)
          (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
          (arm64WpSyscall_frame_l .erased cfg onExit)
          fn Mem2RegPlan.empty (checkMem2Reg_empty fn)
          jump post tailPost b vs rs hWf (absEnvMatches_nil ab _)
        rw [planFieldsRes_empty] at hBlkSound
        have hFunc := wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg onExit (F := F)
          (post := fun out => match out with
            | .jump nb nvs nrs =>
                arm64V4Arch.logic.sepImp
                  (arm64V4Arch.logic.pure (RegEnvWf Mem2RegPlan.empty.fields nrs ∧
                    AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty nb).reverse nvs.reverse))
                  (arm64V4Arch.logic.sepImp (planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab nrs) (jump nb nvs))
            | .ret vals nrs =>
                arm64V4Arch.logic.sepImp (planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab nrs) (post vals))
          (tailPost := fun vals => arm64V4Arch.logic.sepForallT fun nrs : RegEnv =>
            arm64V4Arch.logic.sepImp (planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab nrs) (tailPost vals))
          hBuf (fun out m₁ hQ => by
            cases out with
            | ret vals nrs =>
                dsimp only
                rw [planFieldsRes_empty, arm64V4Arch_logic_sepImp]
                refine AtomSep.sepImp_intro ?_; rw [AtomSep.sepConj_emp]
                exact hRet vals nrs m₁ (hMidRet vals nrs m₁ hQ)
            | jump nb nvs nrs =>
                dsimp only
                rw [planFieldsRes_empty, arm64V4Arch_logic_sepImp, arm64V4Arch_logic_sepImp, arm64V4Arch_logic_pure]
                refine AtomSep.sepImp_intro ?_; rw [AtomSep.sepConj_comm]
                refine AtomSep.pure_sepConj_elim_left fun ⟨hWf', _⟩ => ?_
                refine AtomSep.sepImp_intro ?_; rw [AtomSep.sepConj_emp]
                exact ih nb nvs nrs m₁ hQ hWf')
        refine Entails.trans ?_ hBlkSound
        simp only [arm64V4Arch_logic_sepConj, AtomSep.emp_sepConj]; exact hFunc
  exact hAux hReach (by simp [RegEnvWf, Mem2RegPlan.empty])

theorem wpBlockPartial_of_bufReaches
    {fn : V4Fn} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp} {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop b vs [] m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs :=
  jump_of_bufReaches (fun b' vs' => wpBlockPartial_fold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b' vs')
    hReach hJump hRet

theorem planFieldsRes_kept {sz al : Nat} (ab : AllocaId → BitVec 64) :
    planFieldsRes arm64V4Arch.logic [{ size := sz, align := al }] (keptAllocaPlan sz) ab [] = emp := by
  have hP : buildSlotPartition 0 sz (keptAllocaPlan sz) = some [.kept 0 0 sz] := by
    simp [buildSlotPartition, collectSlotPieces, sortPiecesByOff, insertPieceByOff, fillGaps,
      SlotPiece.off, SlotPiece.len, keptAllocaPlan]
  simp [planFieldsRes, allSlotPartitions, hP, slotFieldsRes,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp, AtomSep.sepConj_emp]

theorem planPadsRes_kept {sz al : Nat} (_hPos : 0 < sz) (ab : AllocaId → BitVec 64) :
    planPadsRes arm64V4Arch.logic [{ size := sz, align := al }] (keptAllocaPlan sz) ab =
      ⌜(ab 0).toNat + sz ≤ 2 ^ 64⌝ := by
  have hP : buildSlotPartition 0 sz (keptAllocaPlan sz) = some [.kept 0 0 sz] := by
    simp [buildSlotPartition, collectSlotPieces, sortPiecesByOff, insertPieceByOff, fillGaps,
      SlotPiece.off, SlotPiece.len, keptAllocaPlan]
  simp [planPadsRes, hP, slotPadsRes,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp, arm64V4Arch_logic_pure, AtomSep.sepConj_emp]

theorem arm64WpPromotedBlock_kept_of_bufReaches
    {onExit : ProcessOutcome → Prop} {fn : V4Fn} {sz : Nat}
    (hValid : checkMem2Reg fn (keptAllocaPlan sz) = true)
    {post tailPost : List Val → SepProp} {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop b vs rs m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit fn (keptAllocaPlan sz) post tailPost nb nvs nrs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        |==> (planKeptRes arm64V4Arch.logic fn.allocas (keptAllocaPlan sz) ab ∗ post vals)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit fn (keptAllocaPlan sz) post tailPost b vs rs :=
  arm64WpPromotedBlock_of_bufReaches hValid (bufReaches_keptAllocaPlan hReach) hJump hRet

theorem arm64WpPromotedBlock_kept_enter
    {onExit : ProcessOutcome → Prop} {fn : V4Fn} {sz : Nat}
    (hValid : checkMem2Reg fn (keptAllocaPlan sz) = true)
    {post tailPost : List Val → SepProp} {b : BlockId} {blk : V4Block}
    {vs : List Val} {rs : RegEnv} {P : SepProp}
    (hBlk : fn.blocks[b]? = some blk)
    (hBody : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit fn (keptAllocaPlan sz) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic fn.allocas (keptAllocaPlan sz) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic fn.allocas (keptAllocaPlan sz) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) vs.reverse rs
        (fun env' regs' => evalPromotedTerm blk.term env' regs'))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn (keptAllocaPlan sz) post tailPost b vs rs := by
  have hStep := arm64WpPromotedBlock_step (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (fn := fn) (plan := keptAllocaPlan sz) (post := post) (tailPost := tailPost)
    hValid (blkId := b) (args := vs) (regs := rs)
  rw [evalPromotedBlockStep_of_eq fn (keptAllocaPlan sz) _ _ _ b hBlk] at hStep
  have hOps : (promoteBlock (keptAllocaPlan sz) b blk).ops = blk.ops.map .orig := by
    simp only [promoteBlock, keptAllocaPlan, promoteOps_empty]
  rw [hOps] at hStep; exact Entails.trans hBody hStep

theorem arm64WpPromotedBlock_kept_intro
    {onExit : ProcessOutcome → Prop} {fn : V4Fn} {sz al : Nat}
    (hAlloca : fn.allocas = [{ size := sz, align := al }]) (hPos : 0 < sz)
    {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic fn.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic fn.allocas ab ∗ tailPost rets))
      (fun o _ => onExit o) blkId args) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn (keptAllocaPlan sz) post tailPost blkId args [] := by
  unfold arm64WpPromotedBlock wpPromotedBlock
  simp only [hAlloca, planFieldsRes_kept, planPadsRes_kept hPos,
    arm64V4Arch_logic_sepImp, arm64V4Arch_logic_pure, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_bupd]
  refine AtomSep.sepImp_intro ?_; rw [AtomSep.sepConj_comm]
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  refine AtomSep.sepImp_intro ?_; rw [AtomSep.sepConj_emp]
  refine AtomSep.sepImp_intro ?_; rw [AtomSep.sepConj_comm]
  exact AtomSep.pure_sepConj_elim_left fun _ => by simpa [hAlloca] using h

theorem arm64WpPromotedBlock_kept_elim
    {onExit : ProcessOutcome → Prop} {fn : V4Fn} {sz al : Nat}
    (hAlloca : fn.allocas = [{ size := sz, align := al }]) (hPos : 0 < sz)
    {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val} {P : SepProp}
    (hBase : (ab 0).toNat + sz ≤ 2 ^ 64)
    (h : P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn (keptAllocaPlan sz) post tailPost blkId args []) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic fn.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic fn.allocas ab ∗ tailPost rets))
      (fun o _ => onExit o) blkId args := by
  unfold arm64WpPromotedBlock wpPromotedBlock at h
  simp only [hAlloca, planFieldsRes_kept, planPadsRes_kept hPos,
    arm64V4Arch_logic_sepImp, arm64V4Arch_logic_pure, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_bupd] at h
  have hWf : RegEnvWf (keptAllocaPlan sz).fields [] ∧
      AbsEnvMatches ab (entryAbsAt (keptAllocaPlan sz) blkId).reverse args.reverse :=
    ⟨by simp [RegEnvWf, keptAllocaPlan], by simpa [entryAbsAt, keptAllocaPlan] using absEnvMatches_nil ab args.reverse⟩
  have h1 : P ⊢ (emp -∗ ⌜(ab 0).toNat + sz ≤ 2 ^ 64⌝ -∗
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic [{ size := sz, align := al }] ab ∗ post rets))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic [{ size := sz, align := al }] ab ∗ tailPost rets))
        (fun o _ => onExit o) blkId args) :=
    Entails.trans (AtomSep.pure_sepConj_intro_left hWf h)
      (by rw [AtomSep.sepConj_comm]; exact AtomSep.sepImp_mp _ _)
  have h2 : P ⊢ (⌜(ab 0).toNat + sz ≤ 2 ^ 64⌝ -∗
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic [{ size := sz, align := al }] ab ∗ post rets))
        (fun rets => |==> (boundedAllocas arm64V4Arch.logic [{ size := sz, align := al }] ab ∗ tailPost rets))
        (fun o _ => onExit o) blkId args) :=
    Entails.trans (by rw [← AtomSep.sepConj_emp P]; exact AtomSep.sepConj_mono_left emp h1) (AtomSep.sepImp_mp _ _)
  have h3 := Entails.trans (AtomSep.pure_sepConj_intro_left hBase h2)
    (by rw [AtomSep.sepConj_comm]; exact AtomSep.sepImp_mp _ _)
  simpa [hAlloca] using h3

end Bridges

/-! ## Section 3: Unified Non-Destructive Multi-Width Symbolic Engine (`ExtVal` / `ExtBuf`) -/

inductive ExtVal where
  | val (v : Val)
  | ptr (bufIdx : Nat) (off : Nat)
  | ptrPage (bufIdx : Nat) (off : Nat)
  | ptrPageOff (bufIdx : Nat) (off : Nat)
  | any
  deriving BEq, Inhabited

@[expose] def ExtVal.ofSymVal : SymVal → ExtVal
  | .val v => .val v
  | .ptr i o => .ptr i o
  | .ptrPage i o => .ptrPage i o
  | .ptrPageOff i o => .ptrPageOff i o

abbrev ExtVal.sym8 (x : BitVec 8) : ExtVal := .val (.int .w8 x)
abbrev ExtVal.sym16 (x : BitVec 16) : ExtVal := .val (.int .w16 x)
abbrev ExtVal.sym32 (x : BitVec 32) : ExtVal := .val (.int .w32 x)
abbrev ExtVal.sym64 (x : BitVec 64) : ExtVal := .val (.int .w64 x)
abbrev ExtVal.sym128 (v : BitVec 128) : ExtVal := .val (.v128 v)

@[expose] def ExtVal.eval (bases : Nat → BitVec 64) : ExtVal → Val
  | .val v => v
  | .ptr i 0 => .int .w64 (bases i)
  | .ptr i off => .int .w64 (bases i + BitVec.ofNat 64 off)
  | .ptrPage i off => .int .w64 ((bases i + BitVec.ofNat 64 off) &&& 0xfffffffffffff000#64)
  | .ptrPageOff i off => .int .w64 ((bases i + BitVec.ofNat 64 off) &&& 0x0000000000000fff#64)
  | .any => .int .w64 0#64

@[expose] def ExtVal.Matches (bases : Nat → BitVec 64) : ExtVal → Val → Prop
  | .val v, v' => v' = v
  | .ptr i off, v' => v' = .int .w64 (bases i + BitVec.ofNat 64 off)
  | .ptrPage i off, v' => v' = .int .w64 ((bases i + BitVec.ofNat 64 off) &&& 0xfffffffffffff000#64)
  | .ptrPageOff i off, v' => v' = .int .w64 ((bases i + BitVec.ofNat 64 off) &&& 0x0000000000000fff#64)
  | .any, _ => True

theorem ExtVal.eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (ExtVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off with | zero => simp [ExtVal.eval] | succ _ => rfl

theorem ExtVal.eval_ofSymVal (bases : Nat → BitVec 64) (sv : SymVal) :
    (ExtVal.ofSymVal sv).eval bases = sv.eval bases := by
  cases sv with | ptr _ o => cases o <;> rfl | _ => rfl

@[expose] def extValIsExact : ExtVal → Bool | .any => false | _ => true

@[expose] def extEnvAllExact : List ExtVal → Bool
  | [] => true
  | ev :: rest => extValIsExact ev && extEnvAllExact rest

theorem ExtVal.matches_of_exact {bases : Nat → BitVec 64} {ev : ExtVal}
    (hEx : extValIsExact ev = true) : ev.Matches bases (ev.eval bases) := by
  cases ev with
  | ptr i off => exact ExtVal.eval_ptr bases i off
  | any => cases hEx
  | _ => rfl

theorem ExtVal.eq_eval_of_matches {bases : Nat → BitVec 64} {ev : ExtVal} {v : Val}
    (hEx : extValIsExact ev = true) (hM : ev.Matches bases v) : v = ev.eval bases := by
  cases ev with
  | ptr i off => exact hM.trans (ExtVal.eval_ptr bases i off).symm
  | any => cases hEx
  | _ => exact hM

abbrev ExtEnvMatches (bases : Nat → BitVec 64) (senv : List ExtVal) (env : List Val) : Prop :=
  List.Forall₂ (ExtVal.Matches bases) senv env

theorem extEnvMatches_map_eval {bases : Nat → BitVec 64} :
    ∀ {senv : List ExtVal}, extEnvAllExact senv = true →
      ExtEnvMatches bases senv (senv.map (ExtVal.eval bases))
  | [], _ => .nil
  | ev :: rest, h => by
      simp only [extEnvAllExact, Bool.and_eq_true] at h
      exact .cons (ExtVal.matches_of_exact h.1) (extEnvMatches_map_eval h.2)

theorem extEnvMatches_eq_map_eval {bases : Nat → BitVec 64} :
    ∀ {senv : List ExtVal} {env : List Val},
      extEnvAllExact senv = true → ExtEnvMatches bases senv env → env = senv.map (ExtVal.eval bases)
  | [], [], _, _ => rfl
  | ev :: rest, v :: vs, hEx, .cons h1 h2 => by
      simp only [extEnvAllExact, Bool.and_eq_true] at hEx
      simp only [List.map_cons, ExtVal.eq_eval_of_matches hEx.1 h1, extEnvMatches_eq_map_eval hEx.2 h2]

@[expose] def extEnvGet (senv : List ExtVal) (v : VarId) : ExtVal :=
  senv.getD v (.val (.int .w64 0#64))

theorem extEnvGet_matches {bases : Nat → BitVec 64} {senv : List ExtVal} {env : List Val}
    (h : ExtEnvMatches bases senv env) (v : VarId) :
    (extEnvGet senv v).Matches bases (envGet env v) := by
  induction h generalizing v with
  | nil => rfl
  | cons h1 _ ih => cases v with | zero => exact h1 | succ n => exact ih n

theorem extEnvGetList_matches {bases : Nat → BitVec 64} {senv : List ExtVal} {env : List Val}
    (h : ExtEnvMatches bases senv env) (vs : List VarId) :
    ExtEnvMatches bases (vs.map (extEnvGet senv)) (envGetList env vs) := by
  induction vs with | nil => exact .nil | cons v _ ih => exact .cons (extEnvGet_matches h v) ih

@[expose] def extractExtVals : List ExtVal → Option (List Val)
  | [] => some []
  | .val v :: rest => (extractExtVals rest).map (v :: ·)
  | _ :: _ => none

private theorem extractExtVals_sound {bases : Nat → BitVec 64} :
    ∀ {sargs : List ExtVal} {args vals : List Val},
      ExtEnvMatches bases sargs args → extractExtVals sargs = some vals → args = vals
  | [], [], _, .nil, h => by cases h; rfl
  | .val v :: _, a :: _, _, .cons h1 h2, h => by
      simp only [extractExtVals, Option.map_eq_some_iff] at h
      rcases h with ⟨vs, hR, rfl⟩; rw [h1, extractExtVals_sound h2 hR]
  | .ptr _ _ :: _, _ :: _, _, _, h | .ptrPage _ _ :: _, _ :: _, _, _, h
  | .ptrPageOff _ _ :: _, _ :: _, _, _, h | .any :: _, _ :: _, _, _, h => by cases h

@[expose] def extValIsW64 : ExtVal → Bool
  | .val (.int .w64 _) | .ptr _ _ | .ptrPage _ _ | .ptrPageOff _ _ => true
  | _ => false

@[expose] def extValMatchesWidth : MemW → ExtVal → Bool
  | .w8, .val (.int .w8 _) | .w16, .val (.int .w16 _) | .w32, .val (.int .w32 _)
  | .w64, .val (.int .w64 _) | .w64, .ptr _ _ | .w64, .ptrPage _ _ | .w64, .ptrPageOff _ _
  | .w128, .val (.v128 _) => true
  | _, _ => false

private theorem extValMatchesWidth_ty {bases : Nat → BitVec 64} {w : MemW} {ev : ExtVal} {v : Val}
    (hW : extValMatchesWidth w ev = true) (hM : ev.Matches bases v) : v.ty = w.toTy := by
  cases w <;> cases ev <;> try (simp [extValMatchesWidth] at hW; done)
  case w8.val x => cases x with | int wi _ => cases wi <;> simp [extValMatchesWidth] at hW; subst hM; rfl | _ => simp [extValMatchesWidth] at hW
  case w16.val x => cases x with | int wi _ => cases wi <;> simp [extValMatchesWidth] at hW; subst hM; rfl | _ => simp [extValMatchesWidth] at hW
  case w32.val x => cases x with | int wi _ => cases wi <;> simp [extValMatchesWidth] at hW; subst hM; rfl | _ => simp [extValMatchesWidth] at hW
  case w64.val x => cases x with | int wi _ => cases wi <;> simp [extValMatchesWidth] at hW; subst hM; rfl | _ => simp [extValMatchesWidth] at hW
  case w64.ptr _ _ | w64.ptrPage _ _ | w64.ptrPageOff _ _ => subst hM; rfl
  case w128.val x => cases x with | v128 _ => subst hM; rfl | _ => simp [extValMatchesWidth] at hW

/-! ### 3a. Non-Destructive Multi-Width Buffer View (`ExtBuf`) -/

@[expose] def allDisjoint (clob : List (Nat × Nat)) (off len : Nat) : Bool :=
  clob.all fun p => disjointRange off len p.1 p.2

@[expose] def lookupSlot (off : Nat) (w : MemW) : List (Nat × MemW × ExtVal) → Option ExtVal
  | [] => none
  | (o, w', ev) :: rest =>
      if Nat.beq o off && (w' == w) then some ev else lookupSlot off w rest

theorem lookupSlot_mem {off : Nat} {w : MemW} {ev : ExtVal}
    {slots : List (Nat × MemW × ExtVal)} (h : lookupSlot off w slots = some ev) :
    (off, w, ev) ∈ slots := by
  induction slots with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨o, w', v⟩; simp only [lookupSlot] at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hC
        cases h; rcases hC with ⟨rfl, rfl⟩; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

@[expose] def dropOverlapSlots (off len : Nat) :
    List (Nat × MemW × ExtVal) → List (Nat × MemW × ExtVal)
  | [] => []
  | (o, w, ev) :: rest =>
      if disjointRange o w.bytes off len then (o, w, ev) :: dropOverlapSlots off len rest
      else dropOverlapSlots off len rest

private theorem mem_dropOverlapSlots {off len o : Nat} {w : MemW} {ev : ExtVal}
    {slots : List (Nat × MemW × ExtVal)}
    (h : (o, w, ev) ∈ dropOverlapSlots off len slots) :
    (o, w, ev) ∈ slots ∧ (o + w.bytes ≤ off ∨ off + len ≤ o) := by
  induction slots with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨o', w', v'⟩; simp only [dropOverlapSlots] at h; split at h
      · rename_i hD; rcases List.mem_cons.mp h with hEq | hTl
        · cases hEq; exact ⟨List.mem_cons_self .., (disjointRange_iff _ _ _ _).mp hD⟩
        · obtain ⟨hm, hd⟩ := ih hTl; exact ⟨List.mem_cons_of_mem _ hm, hd⟩
      · obtain ⟨hm, hd⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hd⟩

structure ExtBuf where
  base : BitVec 64
  len : Nat
  dq : Dfrac := .full
  constBytes : Option (List (BitVec 8)) := none
  readConst : Bool := true
  chunk16 : Option (Nat → BitVec 128) := none
  slots : List (Nat × MemW × ExtVal) := []
  clobbered : List (Nat × Nat) := []

@[expose] def extBases (ebufs : List ExtBuf) (i : Nat) : BitVec 64 :=
  match ebufs[i]? with | some eb => eb.base | none => 0#64

theorem extBases_agree (ebufs : List ExtBuf) :
    ∀ i eb, ebufs[i]? = some eb → eb.base = extBases ebufs i := fun i eb h => by simp [extBases, h]

@[expose] def ExtBuf.Matches (bases : Nat → BitVec 64) (eb : ExtBuf) (cell : BufCell) : Prop :=
  ∃ bs : List (BitVec 8),
    cell = .init eb.base eb.dq bs ∧ bs.length = eb.len ∧ eb.len ≤ 2 ^ 64 ∧
    (∀ cb qOff qLen, eb.constBytes = some cb → allDisjoint eb.clobbered qOff qLen = true →
      (bs.drop qOff).take qLen = (cb.drop qOff).take qLen) ∧
    (∀ f k, eb.chunk16 = some f → 16 * k + 16 ≤ eb.len →
      allDisjoint eb.clobbered (16 * k) 16 = true →
      (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k))) ∧
    (∀ off w ev, (off, w, ev) ∈ eb.slots →
      off + w.bytes ≤ eb.len ∧ ev.Matches bases (Val.decodeLE w ((bs.drop off).take w.bytes)))

@[expose] def ExtBufsMatch (bases : Nat → BitVec 64) (ebufs : List ExtBuf) (m : BufMem) : Prop :=
  m.length = ebufs.length ∧
  ∀ (i : Nat) (eb : ExtBuf), ebufs[i]? = some eb → ∃ c, m[i]? = some c ∧ eb.Matches bases c

theorem extBufsMatch_nil (bases : Nat → BitVec 64) : ExtBufsMatch bases [] [] :=
  ⟨rfl, fun _ _ h => nomatch h⟩

theorem extBufsMatch_cons {bases : Nat → BitVec 64} {eb : ExtBuf} {ebufs : List ExtBuf}
    {c : BufCell} {m : BufMem} (hHead : eb.Matches bases c) (hTail : ExtBufsMatch bases ebufs m) :
    ExtBufsMatch bases (eb :: ebufs) (c :: m) :=
  ⟨by simp [hTail.1], fun i eb' h => by cases i with
    | zero => simp at h; subst h; exact ⟨c, rfl, hHead⟩
    | succ n => exact hTail.2 n eb' h⟩

theorem extBufsMatch_nil_elim {bases : Nat → BitVec 64} {m : BufMem}
    (h : ExtBufsMatch bases [] m) : m = [] := List.eq_nil_of_length_eq_zero h.1

theorem extBufsMatch_cons_elim {bases : Nat → BitVec 64} {eb : ExtBuf} {ebufs : List ExtBuf}
    {m : BufMem} (h : ExtBufsMatch bases (eb :: ebufs) m) :
    ∃ c rest, m = c :: rest ∧ eb.Matches bases c ∧ ExtBufsMatch bases ebufs rest := by
  cases m with
  | nil => cases h.1
  | cons c rest =>
      have ⟨c0, h0, hM0⟩ := h.2 0 eb rfl; cases h0
      exact ⟨c, rest, rfl, hM0, Nat.succ.inj h.1, fun i eb' hi => h.2 (i + 1) eb' hi⟩

theorem ExtBuf.Matches.init_constBytes {bases : Nat → BitVec 64} {base : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hB : bs.length ≤ 2 ^ 64) (readConst : Bool := true) :
    ExtBuf.Matches bases
      { base := base, len := bs.length, dq := dq, constBytes := some bs, readConst := readConst }
      (.init base dq bs) :=
  ⟨bs, rfl, rfl, hB, fun _ _ _ h _ => (by cases h; rfl),
    fun _ _ h _ _ => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem ExtBuf.Matches.init_chunk16 {bases : Nat → BitVec 64} {base : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {f : Nat → BitVec 128} (hB : bs.length ≤ 2 ^ 64)
    (hC : ∀ k, 16 * k + 16 ≤ bs.length → (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k)))
    (readConst : Bool := true) :
    ExtBuf.Matches bases
      { base := base, len := bs.length, dq := dq, constBytes := some bs, readConst := readConst, chunk16 := some f }
      (.init base dq bs) :=
  ⟨bs, rfl, rfl, hB, fun _ _ _ h _ => (by cases h; rfl),
    fun _ k h hLt _ => (by cases h; exact hC k hLt), fun _ _ _ h => (by cases h)⟩

theorem ExtBuf.Matches.init_scratch {bases : Nat → BitVec 64} {base : BitVec 64}
    {bs : List (BitVec 8)} (hB : bs.length ≤ 2 ^ 64) :
    ExtBuf.Matches bases { base := base, len := bs.length } (.init base .full bs) :=
  ⟨bs, rfl, rfl, hB, fun _ _ _ h _ => (by cases h),
    fun _ _ h _ _ => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem ExtBuf.Matches.init_slots {bases : Nat → BitVec 64} {base : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {slots : List (Nat × MemW × ExtVal)} (hB : bs.length ≤ 2 ^ 64)
    (hSlots : ∀ off w ev, (off, w, ev) ∈ slots →
      off + w.bytes ≤ bs.length ∧ ev.Matches bases (Val.decodeLE w ((bs.drop off).take w.bytes)))
    (keepOrig : Bool := true) (readConst : Bool := false) :
    ExtBuf.Matches bases
      { base := base, len := bs.length, dq := dq,
        constBytes := if keepOrig then some bs else none, readConst := readConst, slots := slots }
      (.init base dq bs) :=
  ⟨bs, rfl, rfl, hB,
    fun _ _ _ h _ => (by cases keepOrig <;> simp at h; subst h; rfl),
    fun _ _ h _ _ => (by cases h), hSlots⟩

theorem ExtBuf.Matches.get_slot {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {w : MemW} {ev : ExtVal}
    (hM : eb.Matches bases (.init base dq bs)) (hLk : lookupSlot off w eb.slots = some ev) :
    off + w.bytes ≤ bs.length ∧ ev.Matches bases (Val.decodeLE w ((bs.drop off).take w.bytes)) := by
  rcases hM with ⟨_, hEq, hLen, _, _, _, hSlots⟩; cases hEq; rw [hLen]
  exact hSlots off w ev (lookupSlot_mem hLk)

theorem ExtBuf.Matches.get_slot128 {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hM : eb.Matches bases (.init base dq bs)) (hLk : lookupSlot off .w128 eb.slots = some (.val (.v128 v))) :
    off + 16 ≤ bs.length ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
  have ⟨hLe, hDec⟩ := hM.get_slot hLk
  dsimp only [MemW.bytes] at hLe
  refine ⟨hLe, ?_⟩
  have hSlLen : ((bs.drop off).take 16).length = 16 := by simp; omega
  exact (Val.encodeLE_decodeLE .w128 hSlLen).symm.trans (congrArg (Val.encodeLE .w128) hDec)

theorem ExtBuf.Matches.get_slot64 {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (hM : eb.Matches bases (.init base dq bs)) (hLk : lookupSlot off .w64 eb.slots = some (.val (.int .w64 v))) :
    off + 8 ≤ bs.length ∧ (bs.drop off).take 8 = Val.encodeLE .w64 (.int .w64 v) := by
  have ⟨hLe, hDec⟩ := hM.get_slot hLk
  dsimp only [MemW.bytes] at hLe
  refine ⟨hLe, ?_⟩
  have hSlLen : ((bs.drop off).take 8).length = 8 := by simp; omega
  exact (Val.encodeLE_decodeLE .w64 hSlLen).symm.trans (congrArg (Val.encodeLE .w64) hDec)

theorem ExtBuf.Matches.get_untouched {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {bs cb : List (BitVec 8)} {qOff qLen : Nat}
    (hM : eb.Matches bases (.init base dq bs)) (hCb : eb.constBytes = some cb)
    (hDisj : allDisjoint eb.clobbered qOff qLen = true) :
    (bs.drop qOff).take qLen = (cb.drop qOff).take qLen := by
  rcases hM with ⟨_, hEq, _, _, hConst, _, _⟩; cases hEq; exact hConst cb qOff qLen hCb hDisj

theorem ExtBuf.Matches.get_chunk16 {bases : Nat → BitVec 64} {eb : ExtBuf} {base : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {f : Nat → BitVec 128} {k : Nat}
    (hM : eb.Matches bases (.init base dq bs)) (hCh : eb.chunk16 = some f)
    (hLt : 16 * k + 16 ≤ eb.len) (hDisj : allDisjoint eb.clobbered (16 * k) 16 = true) :
    (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k)) := by
  rcases hM with ⟨_, hEq, _, _, _, hChunk, _⟩; cases hEq; exact hChunk f k hCh hLt hDisj

/-! ### 3b. Unified Op Stepper (`stepExtPure`, `stepExtOp`, `stepExtOpsFast`) -/

structure ExtCfg where
  align0 : Bool := true
  allowAny : Bool := false

@[expose] def addExtPtrInt : ExtVal → Int → Option ExtVal
  | .ptr i off, .ofNat n => some (.ptr i (off + n))
  | .ptr i off, .negSucc n => if Nat.ble (n + 1) off then some (.ptr i (off - (n + 1))) else none
  | .val (.int .w64 a), delta => some (.val (.int .w64 (a + BitVec.ofInt 64 delta)))
  | _, _ => none

@[expose] def addExtPtrU64 (i off : Nat) (k : BitVec 64) : ExtVal :=
  if Nat.ble 0x8000000000000000 k.toNat then
    let neg := 0x10000000000000000 - k.toNat
    if Nat.ble neg off then .ptr i (off - neg) else .ptr i (off + k.toNat)
  else .ptr i (off + k.toNat)

@[expose] def symMapOfBase (f : SymId → Option ExtVal) (s : SymId) (addend : Int) : Option ExtVal :=
  (f s).bind fun ev => addExtPtrInt ev addend

@[expose] def allocaMapOfBase (f : AllocaId → Option ExtVal) (slot : AllocaId) (off : Int) : Option ExtVal :=
  (f slot).bind fun ev => addExtPtrInt ev off

@[expose] def allocaSliceLookup (rawIdx : Nat) : List (Nat × Nat × Nat) → Nat → ExtVal
  | [], off => .ptr rawIdx off
  | (start, len, bufIdx) :: rest, off =>
      if Nat.ble start off && Nat.ble (off - start) len then .ptr bufIdx (off - start)
      else allocaSliceLookup rawIdx rest off

@[expose] def allocaMapOfRegions (rawIdx : Nat) (regions : List (Nat × Nat × Nat)) :
    AllocaId → Int → Option ExtVal
  | 0, .ofNat n => some (allocaSliceLookup rawIdx regions n)
  | _, _ => none

theorem allocaSliceLookup_matches {rawIdx : Nat} {regions : List (Nat × Nat × Nat)}
    {bases : Nat → BitVec 64} {ab0 : BitVec 64} {n : Nat}
    (hRaw : bases rawIdx = ab0)
    (hReg : ∀ start len bufIdx, (start, len, bufIdx) ∈ regions →
      bases bufIdx = ab0 + BitVec.ofNat 64 start) :
    (allocaSliceLookup rawIdx regions n).Matches bases (.int .w64 (ab0 + BitVec.ofNat 64 n)) := by
  induction regions with
  | nil => simp [allocaSliceLookup, ExtVal.Matches, hRaw]
  | cons hd tl ih =>
      rcases hd with ⟨start, len, bufIdx⟩; simp only [allocaSliceLookup]; split
      · rename_i hC; simp only [Bool.and_eq_true, Nat.ble_eq] at hC
        simp only [ExtVal.Matches, hReg start len bufIdx (List.mem_cons_self ..),
          bv64_add_ofNat_add, Nat.add_sub_of_le hC.1]
      · exact ih fun s l b hm => hReg s l b (List.mem_cons_of_mem _ hm)

@[expose] def extBufLoad (allowAny : Bool) (eb : ExtBuf) (w : MemW) (off : Nat) : Option ExtVal :=
  if Nat.ble (off + w.bytes) eb.len then
    match lookupSlot off w eb.slots with
    | some ev => some ev
    | none =>
        let fromConst :=
          if eb.readConst && allDisjoint eb.clobbered off w.bytes then
            eb.constBytes.map fun cb => .val (Val.decodeLE w ((cb.drop off).take w.bytes))
          else none
        let res :=
          match w with
          | .w128 =>
              if Nat.beq (off % 16) 0 && allDisjoint eb.clobbered off 16 then
                match eb.chunk16 with
                | some f => some (.val (.v128 (f (off / 16))))
                | none => fromConst
              else fromConst
          | _ => fromConst
        match res with
        | some ev => some ev
        | none => if allowAny then some .any else none
  else none

@[expose] def extBufStore (eb : ExtBuf) (w : MemW) (off : Nat) (sval : ExtVal) : Option ExtBuf :=
  if isDfracFull eb.dq && Nat.ble (off + w.bytes) eb.len then
    let filtered := dropOverlapSlots off w.bytes eb.slots
    let newSlots := if extValMatchesWidth w sval then (off, w, sval) :: filtered else filtered
    let newClob :=
      if eb.constBytes.isSome || eb.chunk16.isSome then (off, w.bytes) :: eb.clobbered
      else eb.clobbered
    some { eb with slots := newSlots, clobbered := newClob }
  else none

@[expose] def stepExtPureFallback (allowAny : Bool) (p : CorePureOp) (sargs : List ExtVal) : Option ExtVal :=
  match extractExtVals sargs with
  | some vals =>
      match p with
      | .symAddr _ _ | .allocaAddr _ _ | .tlsBase => if allowAny then some .any else none
      | _ => some (.val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 p vals))
  | none => if allowAny then some .any else none

@[expose] def stepExtPure (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (p : CorePureOp) (sargs : List ExtVal) : Option ExtVal :=
  match p with
  | .symAddr s addend =>
      match symMap s addend with
      | some ev => some ev
      | none => if ecfg.allowAny then some .any else none
  | .allocaAddr slot off =>
      match allocaMap slot off with
      | some ev => some ev
      | none => if ecfg.allowAny then some .any else none
  | .tlsBase => if ecfg.allowAny then some .any else none
  | .bin .add .w64 =>
      match sargs with
      | [.ptr i off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr i off] =>
          some (addExtPtrU64 i off k)
      | [.ptrPage i o1, .ptrPageOff j o2] | [.ptrPageOff j o2, .ptrPage i o1] =>
          if Nat.beq i j && Nat.beq o1 o2 then some (.ptr i o1)
          else stepExtPureFallback ecfg.allowAny p sargs
      | _ => stepExtPureFallback ecfg.allowAny p sargs
  | .bin .and .w64 =>
      match sargs with
      | [.ptr i off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr i off] =>
          if Nat.beq k.toNat 0xfffffffffffff000 then some (.ptrPage i off)
          else if Nat.beq k.toNat 0x0000000000000fff then some (.ptrPageOff i off)
          else stepExtPureFallback ecfg.allowAny p sargs
      | _ => stepExtPureFallback ecfg.allowAny p sargs
  | .bin .or .w64 =>
      match sargs with
      | [.val (.int .w64 0#64), sv] | [sv, .val (.int .w64 0#64)] =>
          if extValIsW64 sv then some sv else stepExtPureFallback ecfg.allowAny p sargs
      | [.ptr 0 off, .val (.int .w64 k)] | [.val (.int .w64 k), .ptr 0 off] =>
          if ecfg.align0 && Nat.beq (off % 16) 0 && Nat.blt k.toNat 16 then
            some (.ptr 0 (off + k.toNat))
          else stepExtPureFallback ecfg.allowAny p sargs
      | _ => stepExtPureFallback ecfg.allowAny p sargs
  | .bin .sub .w64 =>
      match sargs with
      | [.ptr i off, .val (.int .w64 k)] =>
          if Nat.ble k.toNat off then some (.ptr i (off - k.toNat))
          else stepExtPureFallback ecfg.allowAny p sargs
      | [.ptr i o1, .ptr j o2] =>
          if Nat.beq i j then some (.val (.int .w64 (BitVec.ofNat 64 o1 - BitVec.ofNat 64 o2)))
          else stepExtPureFallback ecfg.allowAny p sargs
      | _ => stepExtPureFallback ecfg.allowAny p sargs
  | .cmp .eq .w64 =>
      match sargs with
      | [.ptr i o1, .ptr j o2] =>
          if Nat.beq i j then some (.val (.bool (BitVec.ofNat 64 o1 == BitVec.ofNat 64 o2)))
          else stepExtPureFallback ecfg.allowAny p sargs
      | _ => stepExtPureFallback ecfg.allowAny p sargs
  | .cmp .ne .w64 =>
      match sargs with
      | [.ptr i o1, .ptr j o2] =>
          if Nat.beq i j then some (.val (.bool (BitVec.ofNat 64 o1 != BitVec.ofNat 64 o2)))
          else stepExtPureFallback ecfg.allowAny p sargs
      | _ => stepExtPureFallback ecfg.allowAny p sargs
  | _ => stepExtPureFallback ecfg.allowAny p sargs

@[expose] def stepExtOp (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (op : Op) (senv : List ExtVal) (ebufs : List ExtBuf) : Option (List ExtVal × List ExtBuf) :=
  match op with
  | .pure p argVars =>
      (stepExtPure ecfg symMap allocaMap p (argVars.map (extEnvGet senv))).map fun ev => (ev :: senv, ebufs)
  | .assert condVar =>
      match extEnvGet senv condVar with
      | .val (.bool true) => some (senv, ebufs)
      | _ => none
  | .isaRaw id argVars =>
      let anyRaw : Option (List ExtVal × List ExtBuf) :=
        if ecfg.allowAny then
          match arm64RawTable id with
          | some (_, _, retTys) => some (List.replicate retTys.length .any ++ senv, ebufs)
          | none => none
        else none
      match extractExtVals (argVars.map (extEnvGet senv)) with
      | some vals =>
          match evalMlKemRaw id vals with
          | some outs => some (outs.reverse.map .val ++ senv, ebufs)
          | none => anyRaw
      | none => anyRaw
  | .load w addrVar =>
      match extEnvGet senv addrVar with
      | .ptr i off =>
          (ebufs[i]?).bind fun eb =>
            (extBufLoad ecfg.allowAny eb w off).map fun ev => (ev :: senv, ebufs)
      | _ => none
  | .store w addrVar valVar =>
      match extEnvGet senv addrVar with
      | .ptr i off =>
          (ebufs[i]?).bind fun eb =>
            (extBufStore eb w off (extEnvGet senv valVar)).map fun eb' => (senv, ebufs.set i eb')
      | _ => none
  | _ => none

@[expose] def stepExtOps (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    List Op → List ExtVal → List ExtBuf → Option (List ExtVal × List ExtBuf)
  | [], senv, ebufs => some (senv, ebufs)
  | op :: rest, senv, ebufs =>
      (stepExtOp ecfg symMap allocaMap op senv ebufs).bind fun (senv', ebufs') =>
        stepExtOps ecfg symMap allocaMap rest senv' ebufs'

/-! ### 3c. CPS-Strict WHNF-Safe Forcing & Fast Block/Chain Steppers -/

@[expose] def strictExtVal {β : Type} (ev : ExtVal) (k : ExtVal → β) : β :=
  match ev with
  | .val v => k (.val v) | .ptr i o => k (.ptr i o)
  | .ptrPage i o => k (.ptrPage i o) | .ptrPageOff i o => k (.ptrPageOff i o) | .any => k .any

@[expose] def strictExtList {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => strictExtList xs fun xs' => k (x :: xs')

@[expose] def strictExtHead {β : Type} (senv : List ExtVal) (k : List ExtVal → β) : β :=
  match senv with | [] => k [] | ev :: r => strictExtVal ev fun ev' => k (ev' :: r)

@[expose] def strictExtValList {β : Type} : List ExtVal → (List ExtVal → β) → β
  | [], k => k []
  | ev :: rest, k => strictExtVal ev fun ev' => strictExtValList rest fun rest' => k (ev' :: rest')

@[expose] def strictExtBuf {β : Type} (eb : ExtBuf) (k : ExtBuf → β) : β :=
  match eb with
  | ⟨base, len, dq, cb, rc, ch, sl, cl⟩ =>
      strictExtList sl fun sl' => strictExtList cl fun cl' => k ⟨base, len, dq, cb, rc, ch, sl', cl'⟩

@[expose] def strictExtBufs {β : Type} : List ExtBuf → (List ExtBuf → β) → β
  | [], k => k []
  | eb :: rest, k => strictExtBuf eb fun eb' => strictExtBufs rest fun rest' => k (eb' :: rest')

@[expose] def stepExtOpsFast (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    List Op → List ExtVal → List ExtBuf → Option (List ExtVal × List ExtBuf)
  | [], senv, ebufs => some (senv, ebufs)
  | op :: rest, senv, ebufs =>
      match stepExtOp ecfg symMap allocaMap op senv ebufs with
      | none => none
      | some (senv', ebufs') =>
          match op with
          | .store _ _ _ => strictExtBufs ebufs' fun ebufs'' => stepExtOpsFast ecfg symMap allocaMap rest senv' ebufs''
          | _ => strictExtHead senv' fun senv'' => stepExtOpsFast ecfg symMap allocaMap rest senv'' ebufs'

@[expose] def stepExtBr (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (blk : V4Block) (sargs : List ExtVal) (ebufs : List ExtBuf) :
    Option (BlockId × List ExtVal × List ExtBuf) :=
  match blk.term with
  | .br nb na =>
      match stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
      | none => none
      | some (senv', ebufs') =>
          strictExtValList (na.map (extEnvGet senv')) fun na' =>
            strictExtBufs ebufs' fun ebufs'' => some (nb, na', ebufs'')
  | _ => none

@[expose] def stepExtCondBr (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (blk : V4Block) (sargs : List ExtVal) (ebufs : List ExtBuf) :
    Option (ExtVal × BlockId × List ExtVal × BlockId × List ExtVal × List ExtBuf) :=
  match blk.term with
  | .condBr cv tb ta eb ea =>
      match stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
      | none => none
      | some (senv', ebufs') =>
          strictExtVal (extEnvGet senv' cv) fun cv' =>
            strictExtValList (ta.map (extEnvGet senv')) fun ta' =>
              strictExtValList (ea.map (extEnvGet senv')) fun ea' =>
                strictExtBufs ebufs' fun ebufs'' => some (cv', tb, ta', eb, ea', ebufs'')
  | _ => none

@[expose] def runExtBrChain (ecfg : ExtCfg) (fn : V4Fn)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    Nat → BlockId → List ExtVal → List ExtBuf → Option (BlockId × List ExtVal × List ExtBuf)
  | 0, b, sargs, ebufs => some (b, sargs, ebufs)
  | n + 1, b, sargs, ebufs =>
      match fn.blocks[b]? with
      | none => none
      | some blk =>
          (stepExtBr ecfg symMap allocaMap blk sargs ebufs).bind fun (b', a', e') =>
            runExtBrChain ecfg fn symMap allocaMap n b' a' e'

theorem strictExtVal_eq {β : Type} (ev : ExtVal) (k : ExtVal → β) : strictExtVal ev k = k ev := by
  cases ev <;> rfl

theorem strictExtList_eq {α β : Type} : ∀ (l : List α) (k : List α → β), strictExtList l k = k l
  | [], _ => rfl
  | x :: xs, k => strictExtList_eq xs (fun xs' => k (x :: xs'))

theorem strictExtHead_eq {β : Type} (senv : List ExtVal) (k : List ExtVal → β) :
    strictExtHead senv k = k senv := by
  cases senv with | nil => rfl | cons ev r => exact strictExtVal_eq ev (fun ev' => k (ev' :: r))

theorem strictExtValList_eq {β : Type} :
    ∀ (vs : List ExtVal) (k : List ExtVal → β), strictExtValList vs k = k vs
  | [], _ => rfl
  | ev :: rest, k => by simp only [strictExtValList, strictExtVal_eq, strictExtValList_eq]

theorem strictExtBuf_eq {β : Type} (eb : ExtBuf) (k : ExtBuf → β) : strictExtBuf eb k = k eb := by
  cases eb; simp [strictExtBuf, strictExtList_eq]

theorem strictExtBufs_eq {β : Type} :
    ∀ (ebufs : List ExtBuf) (k : List ExtBuf → β), strictExtBufs ebufs k = k ebufs
  | [], _ => rfl
  | eb :: rest, k => by dsimp only [strictExtBufs]; rw [strictExtBuf_eq, strictExtBufs_eq]

theorem stepExtOpsFast_eq (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (ops : List Op) (senv : List ExtVal) (ebufs : List ExtBuf) :
    stepExtOpsFast ecfg symMap allocaMap ops senv ebufs =
      stepExtOps ecfg symMap allocaMap ops senv ebufs := by
  induction ops generalizing senv ebufs with
  | nil => rfl
  | cons op rest ih =>
      dsimp only [stepExtOpsFast, stepExtOps]
      cases h : stepExtOp ecfg symMap allocaMap op senv ebufs with
      | none => rfl
      | some p =>
          rcases p with ⟨e', b'⟩; dsimp only [Option.bind]
          cases op <;> simp only [strictExtBufs_eq, strictExtHead_eq] <;> exact ih _ _

theorem stepExtOps_append {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    (ops₁ ops₂ : List Op) (senv : List ExtVal) (ebufs : List ExtBuf) :
    stepExtOps ecfg symMap allocaMap (ops₁ ++ ops₂) senv ebufs =
      (stepExtOps ecfg symMap allocaMap ops₁ senv ebufs).bind fun (e₁, b₁) =>
        stepExtOps ecfg symMap allocaMap ops₂ e₁ b₁ := by
  induction ops₁ generalizing senv ebufs with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, stepExtOps]
      cases stepExtOp ecfg symMap allocaMap op senv ebufs with
      | none => rfl | some p => exact ih p.1 p.2

theorem stepExtOpsFast_append {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    (ops₁ ops₂ : List Op) (senv : List ExtVal) (ebufs : List ExtBuf) :
    stepExtOpsFast ecfg symMap allocaMap (ops₁ ++ ops₂) senv ebufs =
      (stepExtOpsFast ecfg symMap allocaMap ops₁ senv ebufs).bind fun (e₁, b₁) =>
        stepExtOpsFast ecfg symMap allocaMap ops₂ e₁ b₁ := by
  simp only [stepExtOpsFast_eq, stepExtOps_append]

/-! ### 3d. Soundness Proofs for `ExtVal` / `ExtBuf` / `stepExtOpsFast` -/

private theorem isDfracFull_eq_true {dq : Dfrac} (h : isDfracFull dq = true) : dq = .full := by
  unfold isDfracFull at h; split at h <;> first | rfl | cases h

private theorem if_allowAny_some {allowAny : Bool} {ev : ExtVal}
    (h : (if allowAny then some ExtVal.any else none) = some ev) : ev = .any := by
  cases allowAny <;> simp at h; exact h.symm

private theorem addExtPtrU64_matches (bases : Nat → BitVec 64) (i off : Nat) (k : BitVec 64) :
    (addExtPtrU64 i off k).Matches bases (.int .w64 ((bases i + BitVec.ofNat 64 off) + k)) := by
  unfold addExtPtrU64; have hk := k.isLt; split
  · rename_i hM; dsimp only; split <;>
      (rename_i hL; simp only [Nat.ble_eq] at hM hL; simp only [ExtVal.Matches]; congr 1
       apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · simp only [ExtVal.Matches]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addExtPtrInt_matches {bases : Nat → BitVec 64} {ev ev' : ExtVal}
    {a : BitVec 64} {delta : Int}
    (hEv : ev.Matches bases (.int .w64 a)) (hAdd : addExtPtrInt ev delta = some ev') :
    ev'.Matches bases (.int .w64 (a + BitVec.ofInt 64 delta)) := by
  cases ev with
  | ptr i off =>
      simp only [ExtVal.Matches, Val.int.injEq] at hEv; rcases hEv with ⟨_, hEq⟩; cases eq_of_heq hEq
      cases delta with
      | ofNat n =>
          simp only [addExtPtrInt, Option.some.injEq] at hAdd; subst hAdd
          simp only [ExtVal.Matches]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]
      | negSucc n =>
          simp only [addExtPtrInt] at hAdd; split at hAdd
          · rename_i hLe; simp only [Nat.ble_eq] at hLe; cases hAdd
            simp only [ExtVal.Matches]
            apply congrArg (Val.int .w64)
            have hNeg : Int.negSucc n = -((n + 1 : Nat) : Int) := Int.negSucc_eq n
            rw [hNeg, BitVec.ofInt_neg, BitVec.ofInt_natCast]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
          · cases hAdd
  | val v =>
      cases v with
      | int w x =>
          cases w
          case w64 =>
            simp only [ExtVal.Matches, Val.int.injEq] at hEv; rcases hEv with ⟨_, hEq⟩
            cases eq_of_heq hEq; cases hAdd; rfl
          all_goals simp [addExtPtrInt] at hAdd
      | _ => cases hAdd
  | ptrPage _ _ | ptrPageOff _ _ | any => cases hAdd

theorem symMapOfBase_sound {bases : Nat → BitVec 64} {symAddr : SymId → BitVec 64}
    {f : SymId → Option ExtVal}
    (hBase : ∀ s ev, f s = some ev → ev.Matches bases (.int .w64 (symAddr s))) :
    ∀ s addend ev, symMapOfBase f s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)) := by
  intro s addend ev h; simp only [symMapOfBase, Option.bind_eq_some_iff] at h
  rcases h with ⟨ev0, hf, hAdd⟩; exact addExtPtrInt_matches (hBase s ev0 hf) hAdd

theorem allocaMapOfBase_sound {bases : Nat → BitVec 64} {ab : AllocaId → BitVec 64}
    {f : AllocaId → Option ExtVal}
    (hBase : ∀ slot ev, f slot = some ev → ev.Matches bases (.int .w64 (ab slot))) :
    ∀ slot off ev, allocaMapOfBase f slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)) := by
  intro slot off ev h; simp only [allocaMapOfBase, Option.bind_eq_some_iff] at h
  rcases h with ⟨ev0, hf, hAdd⟩; exact addExtPtrInt_matches (hBase slot ev0 hf) hAdd

private theorem stepExtPureFallback_sound {allowAny : Bool}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {p : CorePureOp} {sargs : List ExtVal} {args : List Val} {ev' : ExtVal}
    (hArgs : ExtEnvMatches bases sargs args)
    (hFb : stepExtPureFallback allowAny p sargs = some ev') :
    ev'.Matches bases (evalCorePureOp symAddr ab tls p args) := by
  unfold stepExtPureFallback at hFb
  cases hEx : extractExtVals sargs with
  | none => rw [hEx] at hFb; rw [if_allowAny_some hFb]; trivial
  | some vals =>
      rw [hEx] at hFb; have hEq := extractExtVals_sound hArgs hEx; subst hEq
      cases p with
      | symAddr _ _ | allocaAddr _ _ | tlsBase => rw [if_allowAny_some hFb]; trivial
      | _ => cases hFb; rfl

private theorem extVal_or_zero_sound {bases : Nat → BitVec 64} {sv : ExtVal} {v : Val}
    (hW : extValIsW64 sv = true) (hM : sv.Matches bases v) :
    sv.Matches bases (.int .w64 (0#64 ||| v.asInt .w64)) ∧
    sv.Matches bases (.int .w64 (v.asInt .w64 ||| 0#64)) := by
  cases sv with
  | val x =>
      cases x with
      | int w n => cases w <;> simp [extValIsW64] at hW; subst hM; simp [ExtVal.Matches, Val.asInt]
      | _ => simp [extValIsW64] at hW
  | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ => subst hM; simp [ExtVal.Matches, Val.asInt]
  | any => simp [extValIsW64] at hW

private theorem stepExtPure_sound
    {ecfg : ExtCfg} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    {p : CorePureOp} {sargs : List ExtVal} {args : List Val} {ev' : ExtVal}
    (hArgs : ExtEnvMatches bases sargs args)
    (hStep : stepExtPure ecfg symMap allocaMap p sargs = some ev') :
    ev'.Matches bases (evalCorePureOp symAddr ab tls p args) := by
  have hCancel : ∀ (a b c : BitVec 64), (a + b == a + c) = (b == c) := fun a b c => by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg BitVec.toNat h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add] at this; omega,
           fun h => by rw [h]⟩
  cases p with
  | symAddr s addend =>
      dsimp only [stepExtPure] at hStep
      cases hM : symMap s addend with
      | some ev => rw [hM] at hStep; cases hStep; exact hSym s addend ev' hM
      | none => rw [hM] at hStep; rw [if_allowAny_some hStep]; trivial
  | allocaAddr slot off =>
      dsimp only [stepExtPure] at hStep
      cases hM : allocaMap slot off with
      | some ev => rw [hM] at hStep; cases hStep; exact hAlloca slot off ev' hM
      | none => rw [hM] at hStep; rw [if_allowAny_some hStep]; trivial
  | tlsBase =>
      dsimp only [stepExtPure] at hStep; rw [if_allowAny_some hStep]; trivial
  | bin op w =>
      cases op <;> cases w <;> try exact stepExtPureFallback_sound hArgs hStep
      · -- add w64
        dsimp only [stepExtPure] at hStep; split at hStep
        · cases hStep; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
          simpa [evalCorePureOp, evalBinOp, argAt, Val.asInt] using addExtPtrU64_matches bases _ _ _
        · cases hStep; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
          simpa [evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.add_comm] using addExtPtrU64_matches bases _ _ _
        · split at hStep
          · rename_i i o1 j o2 hEq; simp only [Bool.and_eq_true, Nat.beq_eq] at hEq; rcases hEq with ⟨rfl, rfl⟩
            cases hStep; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, ExtVal.Matches, bv64_page_add_off]
          · exact stepExtPureFallback_sound hArgs hStep
        · split at hStep
          · rename_i j o2 i o1 hEq; simp only [Bool.and_eq_true, Nat.beq_eq] at hEq; rcases hEq with ⟨rfl, rfl⟩
            cases hStep; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp only [evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, ExtVal.Matches]
            rw [BitVec.add_comm, bv64_page_add_off]
          · exact stepExtPureFallback_sound hArgs hStep
        · exact stepExtPureFallback_sound hArgs hStep
      · -- sub w64
        dsimp only [stepExtPure] at hStep; split at hStep
        · split at hStep
          · rename_i i off k hLe; simp only [Nat.ble_eq] at hLe; cases hStep
            rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp only [evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, ExtVal.Matches]
            apply congrArg (Val.int .w64)
            rw [← bv64_add_ofNat_sub (bases i) hLe, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          · exact stepExtPureFallback_sound hArgs hStep
        · split at hStep
          · rename_i i o1 j o2 hEq; simp only [Nat.beq_eq] at hEq; subst hEq; cases hStep
            rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp only [evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, ExtVal.Matches]
            apply congrArg (Val.int .w64)
            have hSub : ∀ a b c : BitVec 64, (a + b) - (a + c) = b - c := fun a b c => by bv_solve
            exact hSub _ _ _
          · exact stepExtPureFallback_sound hArgs hStep
        · exact stepExtPureFallback_sound hArgs hStep
      · -- and w64
        dsimp only [stepExtPure] at hStep; split at hStep
        · split at hStep
          · rename_i _ _ _ hk; have hk' : _ = 0xfffffffffffff000#64 := BitVec.eq_of_toNat_eq (Nat.beq_eq.mp hk); subst hk'; cases hStep
            rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2; rfl
          · split at hStep
            · rename_i _ _ _ _ hk; have hk' : _ = 0x0000000000000fff#64 := BitVec.eq_of_toNat_eq (Nat.beq_eq.mp hk); subst hk'; cases hStep
              rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2; rfl
            · exact stepExtPureFallback_sound hArgs hStep
        · split at hStep
          · rename_i _ _ _ hk; have hk' : _ = 0xfffffffffffff000#64 := BitVec.eq_of_toNat_eq (Nat.beq_eq.mp hk); subst hk'; cases hStep
            rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, ExtVal.Matches, BitVec.and_comm]
          · split at hStep
            · rename_i _ _ _ _ hk; have hk' : _ = 0x0000000000000fff#64 := BitVec.eq_of_toNat_eq (Nat.beq_eq.mp hk); subst hk'; cases hStep
              rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
              simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, ExtVal.Matches, BitVec.and_comm]
            · exact stepExtPureFallback_sound hArgs hStep
        · exact stepExtPureFallback_sound hArgs hStep
      · -- or w64
        dsimp only [stepExtPure] at hStep; split at hStep
        · split at hStep
          · rename_i sv hW; cases hStep; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1
            simpa [evalCorePureOp, evalBinOp, argAt, Val.asInt] using (extVal_or_zero_sound hW h2).1
          · exact stepExtPureFallback_sound hArgs hStep
        · split at hStep
          · rename_i sv _ _ hW; cases hStep; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h2
            simpa [evalCorePureOp, evalBinOp, argAt, Val.asInt] using (extVal_or_zero_sound hW h1).2
          · exact stepExtPureFallback_sound hArgs hStep
        · split at hStep
          · rename_i off k _ _ hC; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hC
            cases hStep; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp only [evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, ExtVal.Matches]
            congr 1; exact bv64_align16_or (hAlign hC.1.1) hC.1.2 hC.2
          · exact stepExtPureFallback_sound hArgs hStep
        · split at hStep
          · rename_i k off _ _ hC; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hC
            cases hStep; rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp only [evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, ExtVal.Matches]
            congr 1; rw [BitVec.or_comm]; exact bv64_align16_or (hAlign hC.1.1) hC.1.2 hC.2
          · exact stepExtPureFallback_sound hArgs hStep
        · exact stepExtPureFallback_sound hArgs hStep
  | cmp pred w =>
      cases pred <;> cases w <;> try exact stepExtPureFallback_sound hArgs hStep
      · -- eq w64
        dsimp only [stepExtPure] at hStep; split at hStep
        · split at hStep
          · rename_i i o1 j o2 hEq; simp only [Nat.beq_eq] at hEq; subst hEq; cases hStep
            rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp only [evalCorePureOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, ExtVal.Matches]
            exact congrArg Val.bool (hCancel (bases i) _ _)
          · exact stepExtPureFallback_sound hArgs hStep
        · exact stepExtPureFallback_sound hArgs hStep
      · -- ne w64
        dsimp only [stepExtPure] at hStep; split at hStep
        · split at hStep
          · rename_i i o1 j o2 hEq; simp only [Nat.beq_eq] at hEq; subst hEq; cases hStep
            rcases hArgs with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩; subst h1 h2
            simp only [evalCorePureOp, evalCmpPred, argAt, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, ExtVal.Matches]
            exact congrArg Val.bool (by simp only [bne, hCancel (bases i) _ _])
          · exact stepExtPureFallback_sound hArgs hStep
        · exact stepExtPureFallback_sound hArgs hStep
  | _ => exact stepExtPureFallback_sound hArgs hStep

private theorem extBufLoad_sound {bases : Nat → BitVec 64} {allowAny : Bool}
    {eb : ExtBuf} {c : BufCell} {w : MemW} {off : Nat} {ev : ExtVal}
    (hM : eb.Matches bases c) (hLoad : extBufLoad allowAny eb w off = some ev) :
    ∃ v, c.read (eb.base + BitVec.ofNat 64 off) w = some v ∧ ev.Matches bases v := by
  rcases hM with ⟨bs, rfl, hLen, hBound, hConst, hChunk, hSlots⟩
  unfold extBufLoad at hLoad; split at hLoad
  · rename_i hRange; simp only [Nat.ble_eq] at hRange
    refine ⟨Val.decodeLE w ((bs.drop off).take w.bytes),
      BufCell.read_init_at eb.base eb.dq bs off w (hLen ▸ hBound) (hLen ▸ hRange), ?_⟩
    cases hLk : lookupSlot off w eb.slots with
    | some ev0 =>
        rw [hLk] at hLoad; cases hLoad
        exact (hSlots off w ev (lookupSlot_mem hLk)).2
    | none =>
        rw [hLk] at hLoad; dsimp only at hLoad
        have hFC : ∀ ev0,
            (if eb.readConst && allDisjoint eb.clobbered off w.bytes then
              eb.constBytes.map fun cb => ExtVal.val (Val.decodeLE w ((cb.drop off).take w.bytes))
             else none) = some ev0 →
            ev0.Matches bases (Val.decodeLE w ((bs.drop off).take w.bytes)) := by
          intro ev0 hC; split at hC
          · rename_i hCond; simp only [Bool.and_eq_true] at hCond
            simp only [Option.map_eq_some_iff] at hC; rcases hC with ⟨cb, hCb, rfl⟩
            simp only [ExtVal.Matches, hConst cb off w.bytes hCb hCond.2]
          · cases hC
        have hRes : ∀ (opt : Option ExtVal),
            (∀ ev0, opt = some ev0 → ev0.Matches bases (Val.decodeLE w ((bs.drop off).take w.bytes))) →
            (match opt with | some ev0 => some ev0 | none => if allowAny then some .any else none) = some ev →
            ev.Matches bases (Val.decodeLE w ((bs.drop off).take w.bytes)) := by
          intro opt hOpt hMatch
          cases opt with
          | some ev0 => cases hMatch; exact hOpt ev rfl
          | none => rw [if_allowAny_some hMatch]; trivial
        refine hRes _ (fun ev0 hOpt => ?_) hLoad
        cases w with
        | w128 =>
            dsimp only [MemW.bytes] at hOpt hRange ⊢; split at hOpt
            · rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq] at hCond
              cases hCh : eb.chunk16 with
              | some f =>
                  rw [hCh] at hOpt; cases hOpt
                  have hMul : 16 * (off / 16) = off := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hCond.1)
                  have hSl := hChunk f (off / 16) hCh (by omega) (hMul.symm ▸ hCond.2)
                  rw [hMul] at hSl; rw [hSl]; exact Val.decodeLE_encodeLE .w128 rfl
              | none => rw [hCh] at hOpt; exact hFC ev0 hOpt
            · exact hFC ev0 hOpt
        | w8 | w16 | w32 | w64 => exact hFC ev0 hOpt
  · cases hLoad

private theorem extBufStore_sound {bases : Nat → BitVec 64} {eb eb' : ExtBuf} {c : BufCell}
    {w : MemW} {off : Nat} {sval : ExtVal} {v : Val}
    (hM : eb.Matches bases c) (hV : sval.Matches bases v)
    (hSt : extBufStore eb w off sval = some eb') :
    ∃ c', c.write (eb.base + BitVec.ofNat 64 off) w v = some [c'] ∧
      eb'.Matches bases c' ∧ eb'.base = eb.base := by
  rcases hM with ⟨bs, rfl, hLen, hBound, hConst, hChunk, hSlots⟩
  unfold extBufStore at hSt; split at hSt
  · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hFull, hRange⟩
    have hDq : eb.dq = .full := isDfracFull_eq_true hFull
    cases hSt
    let patch := Val.encodeLE w v
    have hPLen : patch.length = w.bytes := Val.encodeLE_length w v
    have hBsRange : off + patch.length ≤ bs.length := by omega
    let bs' := updateBytes bs off patch
    have hLen' : bs'.length = eb.len := (updateBytes_length hBsRange).trans hLen
    refine ⟨.init eb.base .full bs',
      by rw [hDq]; exact BufCell.write_init_at eb.base bs off w v (hLen ▸ hBound) (hLen ▸ hRange),
      ⟨bs', by rw [hDq], hLen', hBound, ?_, ?_, ?_⟩, rfl⟩
    · intro cb qOff qLen hCb hDisj
      have hIsSome : (eb.constBytes.isSome || eb.chunk16.isSome) = true := by rw [hCb]; rfl
      dsimp only at hDisj
      rw [hIsSome] at hDisj
      simp only [↓reduceIte, allDisjoint, List.all_cons, Bool.and_eq_true] at hDisj
      have hD1 := (disjointRange_iff qOff qLen off w.bytes).mp hDisj.1
      rw [updateBytes_slice_disjoint hBsRange (by omega)]
      exact hConst cb qOff qLen hCb hDisj.2
    · intro f k hCh hLt hDisj
      have hIsSome : (eb.constBytes.isSome || eb.chunk16.isSome) = true := by rw [hCh]; simp
      dsimp only at hDisj
      rw [hIsSome] at hDisj
      simp only [↓reduceIte, allDisjoint, List.all_cons, Bool.and_eq_true] at hDisj
      have hD1 := (disjointRange_iff (16 * k) 16 off w.bytes).mp hDisj.1
      rw [updateBytes_slice_disjoint hBsRange (by omega)]
      exact hChunk f k hCh hLt hDisj.2
    · intro o w' ev hMem
      have hOld : (o, w', ev) ∈ dropOverlapSlots off w.bytes eb.slots →
          o + w'.bytes ≤ eb.len ∧ ev.Matches bases (Val.decodeLE w' ((bs'.drop o).take w'.bytes)) := by
        intro hm; obtain ⟨hIn, hD⟩ := mem_dropOverlapSlots hm
        have ⟨hLe, hDec⟩ := hSlots o w' ev hIn
        refine ⟨hLe, ?_⟩; rw [updateBytes_slice_disjoint hBsRange (by omega)]; exact hDec
      dsimp only at hMem
      by_cases hMW : extValMatchesWidth w sval = true
      · simp only [hMW, ↓reduceIte, List.mem_cons] at hMem
        rcases hMem with hEq | hTl
        · cases hEq; refine ⟨hRange, ?_⟩
          rw [← hPLen, updateBytes_slice_eq hBsRange,
            Val.decodeLE_encodeLE w (extValMatchesWidth_ty hMW hV)]
          exact hV
        · exact hOld hTl
      · simp only [hMW, Bool.false_eq_true, ↓reduceIte] at hMem; exact hOld hMem
  · cases hSt

private theorem replaceAt_singleton_eq_set {m : BufMem} {i : Nat} {c c' : BufCell}
    (hAt : m[i]? = some c) : BufMem.replaceAt m i [c'] = m.set i c' := by
  induction m generalizing i with
  | nil => simp at hAt
  | cons _ _ ih => cases i with | zero => rfl | succ n => simp only [BufMem.replaceAt_singleton_succ, List.set_cons_succ, ih hAt]

private theorem forall₂_append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) : List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with | nil => exact h2 | cons ha _ ih => exact .cons ha ih

private theorem forall₂_reverse {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) : List.Forall₂ R l.reverse r.reverse := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => simp only [List.reverse_cons]; exact forall₂_append ih (.cons ha .nil)

private theorem map_eval_map_val (bases : Nat → BitVec 64) (vs : List Val) :
    (vs.map ExtVal.val).map (ExtVal.eval bases) = vs := by
  induction vs with | nil => rfl | cons _ _ ih => simp [ExtVal.eval, ih]

theorem stepExtOp_preserves_bases {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {op : Op} {senv senv' : List ExtVal} {ebufs ebufs' : List ExtBuf} {bases : Nat → BitVec 64}
    (hStep : stepExtOp ecfg symMap allocaMap op senv ebufs = some (senv', ebufs'))
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i) :
    ∀ i eb, ebufs'[i]? = some eb → eb.base = bases i := by
  cases op with
  | pure _ _ =>
      simp only [stepExtOp, Option.map_eq_some_iff] at hStep; rcases hStep with ⟨_, _, hEq⟩; cases hEq; exact hBases
  | assert condVar =>
      dsimp only [stepExtOp] at hStep
      cases hC : extEnvGet senv condVar with
      | val v => rw [hC] at hStep; cases v with | bool b => cases b <;> cases hStep; exact hBases | _ => cases hStep
      | _ => rw [hC] at hStep; cases hStep
  | isaRaw id argVars =>
      dsimp only [stepExtOp] at hStep
      have hAny : (if ecfg.allowAny then match arm64RawTable id with
            | some (_, _, retTys) => some (List.replicate retTys.length .any ++ senv, ebufs)
            | none => none else none) = some (senv', ebufs') → ebufs' = ebufs := by
        intro h; cases hA : ecfg.allowAny <;> simp only [hA, ↓reduceIte, Bool.false_eq_true] at h
        · cases h
        · cases hT : arm64RawTable id <;> simp only [hT] at h <;> cases h; rfl
      cases hEx : extractExtVals (argVars.map (extEnvGet senv)) with
      | none => simp only [hEx] at hStep; rw [hAny hStep]; exact hBases
      | some vals =>
          simp only [hEx] at hStep
          cases hRaw : evalMlKemRaw id vals with
          | none => simp only [hRaw] at hStep; rw [hAny hStep]; exact hBases
          | some outs => simp only [hRaw] at hStep; cases hStep; exact hBases
  | load _ addrVar =>
      dsimp only [stepExtOp] at hStep
      cases hA : extEnvGet senv addrVar <;> rw [hA] at hStep <;> try cases hStep
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨_, _, _, _, hEq⟩; cases hEq; exact hBases
  | store w addrVar valVar =>
      dsimp only [stepExtOp] at hStep
      cases hA : extEnvGet senv addrVar <;> rw [hA] at hStep <;> try cases hStep
      rename_i idx off
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨eb0, hGet, eb1, hSt, hEq⟩; cases hEq
      have hBaseEq : eb1.base = eb0.base := by unfold extBufStore at hSt; split at hSt <;> cases hSt; rfl
      intro i eb hi
      by_cases hEq : i = idx
      · subst hEq; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hGet).1] at hi
        cases hi; exact hBaseEq.trans (hBases i eb0 hGet)
      · rw [List.getElem?_set_ne (Ne.symm hEq)] at hi; exact hBases i eb hi
  | _ => cases hStep

theorem stepExtOpsFast_preserves_bases {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {ops : List Op} {senv senv' : List ExtVal} {ebufs ebufs' : List ExtBuf} {bases : Nat → BitVec 64}
    (hStep : stepExtOpsFast ecfg symMap allocaMap ops senv ebufs = some (senv', ebufs'))
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i) :
    ∀ i eb, ebufs'[i]? = some eb → eb.base = bases i := by
  rw [stepExtOpsFast_eq] at hStep
  induction ops generalizing senv ebufs with
  | nil => cases hStep; exact hBases
  | cons op rest ih =>
      simp only [stepExtOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨e1, b1⟩, h1, h2⟩; exact ih h2 (stepExtOp_preserves_bases h1 hBases)

private theorem forall2_replicate_any {bases : Nat → BitVec 64} :
    ∀ {n : Nat} {vs : List Val}, vs.length = n → List.Forall₂ (ExtVal.Matches bases) (List.replicate n .any) vs
  | 0, [], _ => .nil
  | _ + 1, _ :: _, h => .cons trivial (forall2_replicate_any (Nat.succ.inj h))

private theorem stepExtOp_sound {α : Type} {ecfg : ExtCfg}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {op : Op} {rest : List PromotedOp} {senv senv' : List ExtVal} {env : List Val}
    {ebufs ebufs' : List ExtBuf} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop} {m : BufMem}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hStep : stepExtOp ecfg symMap allocaMap op senv ebufs = some (senv', ebufs'))
    (hEnv : ExtEnvMatches bases senv env) (hMatch : ExtBufsMatch bases ebufs m)
    (hCont : ∀ env' m', ExtEnvMatches bases senv' env' → ExtBufsMatch bases ebufs' m' →
      (∀ i eb, ebufs'[i]? = some eb → eb.base = bases i) →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env' regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig op :: rest) env regs k) Q arm64BufRawSem := by
  cases op with
  | pure p argVars =>
      simp only [stepExtOp, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨ev, hP, hEq⟩; cases hEq
      have hEv := stepExtPure_sound (tls := tls) hAlign hSym hAlloca (extEnvGetList_matches hEnv argVars) hP
      exact hCont _ m (.cons hEv hEnv) hMatch hBases
  | assert condVar =>
      simp only [stepExtOp] at hStep
      cases hG : extEnvGet senv condVar with
      | val v =>
          rw [hG] at hStep
          cases v with
          | bool b =>
              cases b with
              | false => cases hStep
              | true =>
                  cases hStep; have hC := extEnvGet_matches hEnv condVar; rw [hG] at hC
                  dsimp only [ExtVal.Matches] at hC
                  dsimp only [evalPromotedOps]; rw [hC]; dsimp only [Val.asBool]
                  exact BufFuncMReaches.assert rfl (hCont env m hEnv hMatch hBases)
          | _ => cases hStep
      | _ => rw [hG] at hStep; cases hStep
  | isaRaw id argVars =>
      dsimp only [stepExtOp] at hStep
      have hAnyBranch :
          (if ecfg.allowAny then match arm64RawTable id with
            | some (_, _, retTys) => some (List.replicate retTys.length .any ++ senv, ebufs)
            | none => none else none) = some (senv', ebufs') →
          BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k)
            Q arm64BufRawSem := by
        intro hA; cases hAl : ecfg.allowAny <;> simp only [hAl, ↓reduceIte, Bool.false_eq_true] at hA
        · cases hA
        · cases hTab : arm64RawTable id with
          | none => simp only [hTab] at hA; cases hA
          | some t =>
              rcases t with ⟨eff, timing, retTys⟩; simp only [hTab] at hA; cases hA
              dsimp only [evalPromotedOps]
              refine BufFuncMReaches.isaRaw (raw := arm64BufRawSem) hTab fun outs' _ hLen => ?_
              have hRev : List.Forall₂ (ExtVal.Matches bases) (List.replicate retTys.length .any) outs'.reverse :=
                forall2_replicate_any (by simp [hLen])
              exact hCont (outs'.reverse ++ env) m (forall₂_append hRev hEnv) hMatch hBases
      cases hEx : extractExtVals (argVars.map (extEnvGet senv)) with
      | some vals =>
          simp only [hEx] at hStep
          cases hRaw : evalMlKemRaw id vals with
          | some outs =>
              simp only [hRaw] at hStep; cases hStep
              have hEqArgs := extractExtVals_sound (extEnvGetList_matches hEnv argVars) hEx
              have ⟨_, _, _, hTab, hDet⟩ := evalMlKemRaw_sound id vals outs hRaw
              simp only [evalPromotedOps, hEqArgs]
              refine BufFuncMReaches.isaRaw_det (raw := arm64BufRawSem) hTab
                (fun outs' ⟨c, hRel⟩ => hDet c outs' hRel) ?_
              have hOutM : ExtEnvMatches bases (outs.reverse.map .val) outs.reverse := by
                generalize outs.reverse = rs; induction rs with | nil => exact .nil | cons _ _ ih => exact .cons rfl ih
              exact hCont (outs.reverse ++ env) m (forall₂_append hOutM hEnv) hMatch hBases
          | none => simp only [hRaw] at hStep; exact hAnyBranch hStep
      | none => simp only [hEx] at hStep; exact hAnyBranch hStep
  | load w addrVar =>
      simp only [stepExtOp] at hStep
      cases hG : extEnvGet senv addrVar with
      | ptr i off =>
          simp only [hG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨eb, hEb, ev, hLd, hEq⟩; cases hEq
          have ⟨c, hAt, hM⟩ := hMatch.2 i eb hEb
          have ⟨v, hRd, hEvM⟩ := extBufLoad_sound hM hLd
          have hA := extEnvGet_matches hEnv addrVar; rw [hG] at hA; dsimp only [ExtVal.Matches] at hA
          dsimp only [evalPromotedOps]; rw [hA]; dsimp only [Val.as64]; rw [← hBases i eb hEb]
          exact BufFuncMReaches.load_at hAt hRd (hCont (v :: env) m (.cons hEvM hEnv) hMatch hBases)
      | _ => simp only [hG] at hStep; cases hStep
  | store w addrVar valVar =>
      simp only [stepExtOp] at hStep
      cases hG : extEnvGet senv addrVar with
      | ptr i off =>
          simp only [hG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨eb, hEb, eb', hSt, hEq⟩; cases hEq
          have ⟨c, hAt, hM⟩ := hMatch.2 i eb hEb
          have ⟨c', hWr, hM', hBase'⟩ := extBufStore_sound hM (extEnvGet_matches hEnv valVar) hSt
          have hA := extEnvGet_matches hEnv addrVar; rw [hG] at hA; dsimp only [ExtVal.Matches] at hA
          have hBase := hBases i eb hEb
          have hILtE : i < ebufs.length := (List.getElem?_eq_some_iff.mp hEb).1
          have hILtM : i < m.length := (List.getElem?_eq_some_iff.mp hAt).1
          dsimp only [evalPromotedOps]; rw [hA]; dsimp only [Val.as64]; rw [← hBase]
          refine BufFuncMReaches.store_at hAt hWr ?_; rw [replaceAt_singleton_eq_set hAt]
          refine hCont env (m.set i c') hEnv ⟨by simp [hMatch.1], fun j ebj hJ => ?_⟩ fun j ebj hJ => ?_
          · by_cases hEq : j = i
            · subst hEq; rw [List.getElem?_set_self hILtE] at hJ; cases hJ
              exact ⟨c', List.getElem?_set_self hILtM, hM'⟩
            · rw [List.getElem?_set_ne (Ne.symm hEq)] at hJ
              have ⟨cj, hAtj, hMj⟩ := hMatch.2 j ebj hJ
              exact ⟨cj, by rw [List.getElem?_set_ne (Ne.symm hEq)]; exact hAtj, hMj⟩
          · by_cases hEq : j = i
            · subst hEq; rw [List.getElem?_set_self hILtE] at hJ; cases hJ; exact hBase'.trans hBase
            · rw [List.getElem?_set_ne (Ne.symm hEq)] at hJ; exact hBases j ebj hJ
      | _ => simp only [hG] at hStep; cases hStep
  | _ => simp [stepExtOp] at hStep

/-! ### 3e. Master Soundness Theorems (Total `BufFuncMReaches` / `BufReaches` + Partial `arm64WpFuncM` / `wpOps`) -/

section ExtMaster

variable {ecfg : ExtCfg} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {bases : Nat → BitVec 64}
  {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}

theorem bufFuncMReaches_of_stepExtOpsFast_rel {α : Type}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List ExtVal} {env : List Val}
    {ebufs ebufs' : List ExtBuf} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop} {m : BufMem}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hStep : stepExtOpsFast ecfg symMap allocaMap ops senv ebufs = some (senv', ebufs'))
    (hEnv : ExtEnvMatches bases senv env) (hMatch : ExtBufsMatch bases ebufs m)
    (hCont : ∀ env' m', ExtEnvMatches bases senv' env' → ExtBufsMatch bases ebufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env' regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) env regs k) Q arm64BufRawSem := by
  rw [stepExtOpsFast_eq] at hStep
  induction ops generalizing senv env ebufs m with
  | nil => cases hStep; exact hCont env m hEnv hMatch
  | cons op ops ih =>
      simp only [stepExtOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨senv1, ebufs1⟩, h1, hRest⟩; simp only [List.map_cons, List.cons_append]
      exact stepExtOp_sound hAlign hBases hSym hAlloca h1 hEnv hMatch
        fun env1 m1 hE1 hM1 hB1 => ih hB1 hRest hE1 hM1

theorem bufFuncMReaches_of_stepExtOpsFast {α : Type}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List ExtVal}
    {ebufs ebufs' : List ExtBuf} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop} {m : BufMem}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hEx0 : extEnvAllExact senv = true) (hEx1 : extEnvAllExact senv' = true)
    (hStep : stepExtOpsFast ecfg symMap allocaMap ops senv ebufs = some (senv', ebufs'))
    (hMatch : ExtBufsMatch bases ebufs m)
    (hCont : ∀ m', ExtBufsMatch bases ebufs' m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest (senv'.map (ExtVal.eval bases)) regs k)
        Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (ExtVal.eval bases)) regs k)
      Q arm64BufRawSem :=
  bufFuncMReaches_of_stepExtOpsFast_rel hAlign hBases hSym hAlloca hStep
    (extEnvMatches_map_eval hEx0) hMatch fun env' m' hE' hM' => by
      rw [extEnvMatches_eq_map_eval hEx1 hE']; exact hCont m' hM'

theorem bufReaches_br_of_stepExtOpsFast_rel
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block}
    {sargs nextSArgs : List ExtVal} {args : List Val} {ebufs ebufs' : List ExtBuf}
    {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hStep : stepExtBr ecfg symMap allocaMap blk sargs ebufs = some (nextBlk, nextSArgs, ebufs'))
    (hArgs : ExtEnvMatches bases sargs args) (hMatch : ExtBufsMatch bases ebufs m)
    (hNext : ∀ nextArgs m', ExtEnvMatches bases nextSArgs nextArgs → ExtBufsMatch bases ebufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk nextArgs rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b args rs m arm64BufRawSem := by
  dsimp only [stepExtBr] at hStep; cases hT : blk.term with
  | br nb na =>
      rw [hT] at hStep
      cases hOps : stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
      | none => rw [hOps] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv', eb'⟩; rw [hOps] at hStep; dsimp only at hStep
          rw [strictExtValList_eq, strictExtBufs_eq] at hStep; cases hStep
          refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk
            (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
          rw [← List.append_nil (blk.ops.map PromotedOp.orig)]
          refine bufFuncMReaches_of_stepExtOpsFast_rel hAlign hBases hSym hAlloca hOps
            (forall₂_reverse hArgs) hMatch fun env' m' hE' hM' => ?_
          simp only [evalPromotedOps, hT, evalPromotedTerm]
          exact .ret (hNext (envGetList env' na) m' (extEnvGetList_matches hE' na) hM')
  | _ => rw [hT] at hStep; cases hStep

theorem bufReaches_br_of_stepExtOpsFast
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b nextBlk : BlockId} {blk : V4Block}
    {sargs nextSArgs : List ExtVal} {ebufs ebufs' : List ExtBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hEx0 : extEnvAllExact sargs = true) (hEx1 : extEnvAllExact nextSArgs = true)
    (hStep : stepExtBr ecfg symMap allocaMap blk sargs ebufs = some (nextBlk, nextSArgs, ebufs'))
    (hMatch : ExtBufsMatch bases ebufs m)
    (hNext : ∀ m', ExtBufsMatch bases ebufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk (nextSArgs.map (ExtVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (ExtVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_br_of_stepExtOpsFast_rel hBlk hAlign hBases hSym hAlloca hStep
    (extEnvMatches_map_eval hEx0) hMatch fun nextArgs m' hN hM' => by
      rw [extEnvMatches_eq_map_eval hEx1 hN]; exact hNext m' hM'

theorem bufReaches_condBr_of_stepExtOpsFast_rel
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block}
    {cv : ExtVal} {cond : Bool} {sargs tSArgs eSArgs : List ExtVal} {args : List Val}
    {ebufs ebufs' : List ExtBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hStep : stepExtCondBr ecfg symMap allocaMap blk sargs ebufs = some (cv, tb, tSArgs, eb, eSArgs, ebufs'))
    (hCond : ∀ v, cv.Matches bases v → v = .bool cond)
    (hArgs : ExtEnvMatches bases sargs args) (hMatch : ExtBufsMatch bases ebufs m)
    (hNext : ∀ tArgs eArgs m',
      ExtEnvMatches bases tSArgs tArgs → ExtEnvMatches bases eSArgs eArgs → ExtBufsMatch bases ebufs' m' →
      if cond then BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb tArgs rs m' arm64BufRawSem
      else BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb eArgs rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b args rs m arm64BufRawSem := by
  dsimp only [stepExtCondBr] at hStep; cases hT : blk.term with
  | condBr cvar tb' ta' eb' ea' =>
      rw [hT] at hStep
      cases hOps : stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
      | none => rw [hOps] at hStep; cases hStep
      | some p =>
          rcases p with ⟨senv', eb'⟩; rw [hOps] at hStep; dsimp only at hStep
          rw [strictExtVal_eq, strictExtValList_eq, strictExtValList_eq, strictExtBufs_eq] at hStep; cases hStep
          refine BufReaches.step_blk_eq (plan := Mem2RegPlan.empty) hBlk
            (promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl) ?_
          rw [← List.append_nil (blk.ops.map PromotedOp.orig)]
          refine bufFuncMReaches_of_stepExtOpsFast_rel hAlign hBases hSym hAlloca hOps
            (forall₂_reverse hArgs) hMatch fun env' m' hE' hM' => ?_
          have hCVal := hCond (envGet env' cvar) (extEnvGet_matches hE' cvar)
          simp only [evalPromotedOps, hT, evalPromotedTerm, hCVal, Val.asBool]
          have hN := hNext (envGetList env' ta') (envGetList env' ea') m'
            (extEnvGetList_matches hE' ta') (extEnvGetList_matches hE' ea') hM'
          cases cond <;> exact .ret (by simpa using hN)
  | _ => rw [hT] at hStep; cases hStep

theorem bufReaches_condBr_of_stepExtOpsFast
    {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {b tb eb : BlockId} {blk : V4Block}
    {cv : ExtVal} {cond : Bool} {sargs tSArgs eSArgs : List ExtVal}
    {ebufs ebufs' : List ExtBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk)
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hEx0 : extEnvAllExact sargs = true)
    (hExT : extEnvAllExact tSArgs = true) (hExE : extEnvAllExact eSArgs = true)
    (hStep : stepExtCondBr ecfg symMap allocaMap blk sargs ebufs = some (cv, tb, tSArgs, eb, eSArgs, ebufs'))
    (hCondEx : extValIsExact cv = true) (hCond : cv.eval bases = .bool cond)
    (hMatch : ExtBufsMatch bases ebufs m)
    (hNext : ∀ m', ExtBufsMatch bases ebufs' m' →
      if cond then BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        tb (tSArgs.map (ExtVal.eval bases)) rs m' arm64BufRawSem
      else BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        eb (eSArgs.map (ExtVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (ExtVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_condBr_of_stepExtOpsFast_rel hBlk hAlign hBases hSym hAlloca hStep
    (fun _ hM => (ExtVal.eq_eval_of_matches hCondEx hM).trans hCond)
    (extEnvMatches_map_eval hEx0) hMatch fun tA eA m' hT hE hM' => by
      rw [extEnvMatches_eq_map_eval hExT hT, extEnvMatches_eq_map_eval hExE hE]; exact hNext m' hM'

theorem bufReaches_runExtBrChain_rel {fn : V4Fn} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off))) :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List ExtVal} {args : List Val}
      {ebufs ebufsEnd : List ExtBuf} {m : BufMem},
      (∀ i eb, ebufs[i]? = some eb → eb.base = bases i) →
      runExtBrChain ecfg fn symMap allocaMap n b sargs ebufs = some (bEnd, sargsEnd, ebufsEnd) →
      ExtEnvMatches bases sargs args → ExtBufsMatch bases ebufs m →
      (∀ argsEnd m', ExtEnvMatches bases sargsEnd argsEnd → ExtBufsMatch bases ebufsEnd m' →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bEnd argsEnd rs m' arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b args rs m arm64BufRawSem
  | 0, _, _, _, _, args, _, _, m, _, hRun, hArgs, hMatch, hNext => by cases hRun; exact hNext args m hArgs hMatch
  | n + 1, b, _, sargs, _, args, ebufs, _, m, hBases, hRun, hArgs, hMatch, hNext => by
      simp only [runExtBrChain] at hRun
      cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at hRun; cases hRun
      | some blk =>
          rw [hBlk] at hRun; simp only [Option.bind_eq_some_iff] at hRun
          rcases hRun with ⟨⟨b1, sargs1, ebufs1⟩, hStep, hRest⟩
          have hBases1 : ∀ i eb, ebufs1[i]? = some eb → eb.base = bases i := by
            dsimp only [stepExtBr] at hStep; cases hT : blk.term <;> rw [hT] at hStep <;> try cases hStep
            cases hOps : stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs <;> rw [hOps] at hStep
            · cases hStep
            · dsimp only at hStep; rw [strictExtValList_eq, strictExtBufs_eq] at hStep; cases hStep
              exact stepExtOpsFast_preserves_bases hOps hBases
          exact bufReaches_br_of_stepExtOpsFast_rel hBlk hAlign hBases hSym hAlloca hStep hArgs hMatch
            fun args1 m1 hA1 hM1 => bufReaches_runExtBrChain_rel hAlign hSym hAlloca n hBases1 hRest hA1 hM1 hNext

theorem arm64WpFuncM_of_stepExtOpsFast_rel {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List ExtVal} {env : List Val}
    {ebufs ebufs' : List ExtBuf} {m : BufMem} {F : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hStep : stepExtOpsFast ecfg symMap allocaMap ops senv ebufs = some (senv', ebufs'))
    (hEnv : ExtEnvMatches bases senv env) (hMatch : ExtBufsMatch bases ebufs m)
    (hCont : ∀ env' m', ExtEnvMatches bases senv' env' → ExtBufsMatch bases ebufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest env' regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) env regs k) := by
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail]
  have hReach : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map PromotedOp.orig) env regs (fun e r => .ret (e, r)))
      (fun p m' => p.2 = regs ∧ ExtEnvMatches bases senv' p.1 ∧ ExtBufsMatch bases ebufs' m') arm64BufRawSem := by
    rw [show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
    exact bufFuncMReaches_of_stepExtOpsFast_rel hAlign hBases hSym hAlloca hStep hEnv hMatch
      fun env' m' hE' hM' => .ret ⟨rfl, hE', hM'⟩
  refine wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hReach ?_
  rintro ⟨e', r'⟩ m' ⟨hr, hE', hM'⟩; subst hr; exact hCont e' m' hE' hM'

theorem arm64WpFuncM_of_stepExtOpsFast {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List ExtVal}
    {ebufs ebufs' : List ExtBuf} {m : BufMem} {F : SepProp} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hEx0 : extEnvAllExact senv = true) (hEx1 : extEnvAllExact senv' = true)
    (hStep : stepExtOpsFast ecfg symMap allocaMap ops senv ebufs = some (senv', ebufs'))
    (hMatch : ExtBufsMatch bases ebufs m)
    (hCont : ∀ m', ExtBufsMatch bases ebufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (ExtVal.eval bases)) regs k)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (ExtVal.eval bases)) regs k) :=
  arm64WpFuncM_of_stepExtOpsFast_rel hAlign hBases hSym hAlloca hStep
    (extEnvMatches_map_eval hEx0) hMatch fun env' m' hE' hM' => by
      rw [extEnvMatches_eq_map_eval hEx1 hE']; exact hCont m' hM'

theorem wpOps_of_stepExtOpsFast_rel
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {senv senv' : List ExtVal} {env : List Val}
    {ebufs ebufs' : List ExtBuf} {m : BufMem} {F : SepProp} {k : List Val → SepProp}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hStep : stepExtOpsFast ecfg symMap allocaMap ops senv ebufs = some (senv', ebufs'))
    (hEnv : ExtEnvMatches bases senv env) (hMatch : ExtBufsMatch bases ebufs m)
    (hCont : ∀ env' m', ExtEnvMatches bases senv' env' → ExtBufsMatch bases ebufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops ++ rest) env k := by
  rw [ProofLib.V4.wpOps_append arm64V4Arch .erased envCtx cfg ab onExit ops rest]
  have hReach : BufFuncMReaches m
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig) env [] (fun e _ => .ret e))
      (fun env' m' => ExtEnvMatches bases senv' env' ∧ ExtBufsMatch bases ebufs' m') arm64BufRawSem := by
    rw [show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
    exact bufFuncMReaches_of_stepExtOpsFast_rel hAlign hBases hSym hAlloca hStep hEnv hMatch
      fun env' m' hE' hM' => .ret ⟨hE', hM'⟩
  exact wpOps_of_bufFuncMReaches hReach fun env' m' ⟨hE', hM'⟩ => hCont env' m' hE' hM'

theorem wpOps_of_stepExtOpsFast
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {senv senv' : List ExtVal}
    {ebufs ebufs' : List ExtBuf} {m : BufMem} {F : SepProp} {k : List Val → SepProp}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hBases : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hEx0 : extEnvAllExact senv = true) (hEx1 : extEnvAllExact senv' = true)
    (hStep : stepExtOpsFast ecfg symMap allocaMap ops senv ebufs = some (senv', ebufs'))
    (hMatch : ExtBufsMatch bases ebufs m)
    (hCont : ∀ m', ExtBufsMatch bases ebufs' m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (senv'.map (ExtVal.eval bases)) k) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops ++ rest) (senv.map (ExtVal.eval bases)) k :=
  wpOps_of_stepExtOpsFast_rel hAlign hBases hSym hAlloca hStep
    (extEnvMatches_map_eval hEx0) hMatch fun env' m' hE' hM' => by
      rw [extEnvMatches_eq_map_eval hEx1 hE']; exact hCont m' hM'

end ExtMaster

/-! ## Section 4: Mixed `.init` / `.zero` / `.uninit` Piecewise Stack Region Engine -/

inductive StackSeg where
  | uninit (off len : Nat)
  | zero (off len : Nat)
  | init (off len : Nat) (bs : List (BitVec 8))

abbrev StackPiece := StackSeg

@[expose] def StackSeg.startOff : StackSeg → Nat
  | .uninit off _ | .zero off _ | .init off _ _ => off

@[expose] def StackSeg.endOff : StackSeg → Nat
  | .uninit off len | .zero off len | .init off len _ => off + len

@[expose] def StackSeg.wf : StackSeg → Prop
  | .uninit _ len | .zero _ len => len ≤ 2 ^ 64
  | .init _ len bs => bs.length = len ∧ len ≤ 2 ^ 64

@[expose] def StackSeg.interp (base : BitVec 64) : StackSeg → SepProp
  | .uninit off len => ptsToUninit (base + BitVec.ofNat 64 off) len
  | .zero off len => ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate len 0#8)
  | .init off _ bs => ptsTo (base + BitVec.ofNat 64 off) .full bs

@[expose] def interpStackSegs (base : BitVec 64) : List StackSeg → SepProp
  | [] => emp
  | s :: rest => s.interp base ∗ interpStackSegs base rest

theorem interpStackSegs_append (base : BitVec 64) (s1 s2 : List StackSeg) :
    interpStackSegs base (s1 ++ s2) = (interpStackSegs base s1 ∗ interpStackSegs base s2) := by
  induction s1 with
  | nil => simp [interpStackSegs, AtomSep.emp_sepConj]
  | cons _ _ ih => simp [interpStackSegs, ih, AtomSep.sepConj_assoc]

@[expose] def stepSegStore (bases : Nat → BitVec 64) :
    List StackSeg → Nat → MemW → ExtVal → Option (List StackSeg)
  | [], _, _, _ => none
  | .uninit sOff sLen :: rest, off, w, ev =>
      if Nat.ble sOff off && Nat.ble (off + w.bytes) (sOff + sLen) then
        let pre := if Nat.beq sOff off then [] else [.uninit sOff (off - sOff)]
        let mid := StackSeg.init off w.bytes (Val.encodeLE w (ev.eval bases))
        let post := if Nat.beq (off + w.bytes) (sOff + sLen) then []
                    else [.uninit (off + w.bytes) (sOff + sLen - (off + w.bytes))]
        some (pre ++ [mid] ++ post ++ rest)
      else (stepSegStore bases rest off w ev).map (.uninit sOff sLen :: ·)
  | .zero sOff sLen :: rest, off, w, ev =>
      if Nat.ble sOff off && Nat.ble (off + w.bytes) (sOff + sLen) then
        let pre := if Nat.beq sOff off then [] else [.zero sOff (off - sOff)]
        let mid := StackSeg.init off w.bytes (Val.encodeLE w (ev.eval bases))
        let post := if Nat.beq (off + w.bytes) (sOff + sLen) then []
                    else [.zero (off + w.bytes) (sOff + sLen - (off + w.bytes))]
        some (pre ++ [mid] ++ post ++ rest)
      else (stepSegStore bases rest off w ev).map (.zero sOff sLen :: ·)
  | .init sOff sLen bs :: rest, off, w, ev =>
      if Nat.ble sOff off && Nat.ble (off + w.bytes) (sOff + sLen) then
        some (.init sOff sLen (updateBytes bs (off - sOff) (Val.encodeLE w (ev.eval bases))) :: rest)
      else (stepSegStore bases rest off w ev).map (.init sOff sLen bs :: ·)

@[expose] def stepSegLoad : List StackSeg → Nat → MemW → Option ExtVal
  | [], _, _ => none
  | .uninit _ _ :: rest, off, w => stepSegLoad rest off w
  | .zero sOff sLen :: rest, off, w =>
      if Nat.ble sOff off && Nat.ble (off + w.bytes) (sOff + sLen) then
        some (.val (Val.decodeLE w (List.replicate w.bytes 0#8)))
      else stepSegLoad rest off w
  | .init sOff sLen bs :: rest, off, w =>
      if Nat.ble sOff off && Nat.ble (off + w.bytes) (sOff + sLen) then
        some (.val (Val.decodeLE w ((bs.drop (off - sOff)).take w.bytes)))
      else stepSegLoad rest off w

@[expose] def stepUninitOp (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (op : Op) (senv : List ExtVal) (segs : List StackSeg) : Option (List ExtVal × List StackSeg) :=
  match op with
  | .pure p argVars =>
      match stepExtPure { ecfg with allowAny := false } symMap allocaMap p (argVars.map (extEnvGet senv)) with
      | some ev => if extValIsExact ev then some (ev :: senv, segs) else none
      | none => none
  | .isaRaw id argVars =>
      (extractExtVals (argVars.map (extEnvGet senv))).bind fun vals =>
        (evalMlKemRaw id vals).map fun outs => (outs.reverse.map .val ++ senv, segs)
  | .load w addrVar =>
      match extEnvGet senv addrVar with
      | .ptr 0 off => (stepSegLoad segs off w).map fun ev => (ev :: senv, segs)
      | _ => none
  | .store w addrVar valVar =>
      match extEnvGet senv addrVar with
      | .ptr 0 off =>
          let sv := extEnvGet senv valVar
          if extValIsExact sv then (stepSegStore bases segs off w sv).map fun segs' => (senv, segs')
          else none
      | _ => none
  | _ => none

@[expose] def stepUninitOps (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    List Op → List ExtVal → List StackSeg → Option (List ExtVal × List StackSeg)
  | [], senv, segs => some (senv, segs)
  | op :: rest, senv, segs =>
      (stepUninitOp ecfg bases symMap allocaMap op senv segs).bind fun (senv', segs') =>
        stepUninitOps ecfg bases symMap allocaMap rest senv' segs'

@[expose] def stepUninitOpsFast (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    List Op → List ExtVal → List StackSeg → Option (List ExtVal × List StackSeg)
  | [], senv, segs => some (senv, segs)
  | op :: rest, senv, segs =>
      match stepUninitOp ecfg bases symMap allocaMap op senv segs with
      | none => none
      | some (senv', segs') =>
          strictExtHead senv' fun senv'' => strictExtList segs' fun segs'' =>
            stepUninitOpsFast ecfg bases symMap allocaMap rest senv'' segs''

theorem stepUninitOpsFast_eq (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (ops : List Op) (senv : List ExtVal) (segs : List StackSeg) :
    stepUninitOpsFast ecfg bases symMap allocaMap ops senv segs =
      stepUninitOps ecfg bases symMap allocaMap ops senv segs := by
  induction ops generalizing senv segs with
  | nil => rfl
  | cons op rest ih =>
      dsimp only [stepUninitOpsFast, stepUninitOps]
      cases stepUninitOp ecfg bases symMap allocaMap op senv segs with
      | none => rfl
      | some p => simp only [Option.bind, strictExtHead_eq, strictExtList_eq]; exact ih p.1 p.2

private theorem stepSegStore_wf {bases : Nat → BitVec 64} {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {segs segs' : List StackSeg}, (∀ s ∈ segs, s.wf) →
      stepSegStore bases segs off w ev = some segs' → ∀ s ∈ segs', s.wf
  | [], _, _, hSt => by cases hSt
  | .uninit sOff sLen :: tl, _, hWf, hSt => by
      simp only [stepSegStore] at hSt; split at hSt
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; cases hSt
        have hLen := hWf (.uninit sOff sLen) (List.mem_cons_self ..)
        intro s hs; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with ((hPre | rfl) | hPost) | hTl
        · split at hPre <;> simp_all [StackSeg.wf]; omega
        · exact ⟨Val.encodeLE_length w _, by cases w <;> decide⟩
        · split at hPost <;> simp_all [StackSeg.wf]; omega
        · exact hWf s (List.mem_cons_of_mem _ hTl)
      · simp only [Option.map_eq_some_iff] at hSt; rcases hSt with ⟨tl', hTl, rfl⟩
        intro s hs; rcases List.mem_cons.mp hs with rfl | hmem
        · exact hWf _ (List.mem_cons_self ..)
        · exact stepSegStore_wf (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) hTl s hmem
  | .zero sOff sLen :: tl, _, hWf, hSt => by
      simp only [stepSegStore] at hSt; split at hSt
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; cases hSt
        have hLen := hWf (.zero sOff sLen) (List.mem_cons_self ..)
        intro s hs; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with ((hPre | rfl) | hPost) | hTl
        · split at hPre <;> simp_all [StackSeg.wf]; omega
        · exact ⟨Val.encodeLE_length w _, by cases w <;> decide⟩
        · split at hPost <;> simp_all [StackSeg.wf]; omega
        · exact hWf s (List.mem_cons_of_mem _ hTl)
      · simp only [Option.map_eq_some_iff] at hSt; rcases hSt with ⟨tl', hTl, rfl⟩
        intro s hs; rcases List.mem_cons.mp hs with rfl | hmem
        · exact hWf _ (List.mem_cons_self ..)
        · exact stepSegStore_wf (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) hTl s hmem
  | .init sOff sLen bs :: tl, _, hWf, hSt => by
      simp only [stepSegStore] at hSt; split at hSt
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; cases hSt
        have ⟨hBsLen, hLen⟩ := hWf (.init sOff sLen bs) (List.mem_cons_self ..)
        intro s hs; rcases List.mem_cons.mp hs with rfl | hTl
        · exact ⟨by rw [updateBytes_length (by rw [Val.encodeLE_length, hBsLen]; omega), hBsLen], hLen⟩
        · exact hWf s (List.mem_cons_of_mem _ hTl)
      · simp only [Option.map_eq_some_iff] at hSt; rcases hSt with ⟨tl', hTl, rfl⟩
        intro s hs; rcases List.mem_cons.mp hs with rfl | hmem
        · exact hWf _ (List.mem_cons_self ..)
        · exact stepSegStore_wf (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) hTl s hmem

section SegWp

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}

private theorem stepSegStore_wpOps {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : MemW} {addrVar valVar : VarId} {bases : Nat → BitVec 64} {off : Nat} {ev : ExtVal} {R : SepProp} :
    ∀ {segs segs' : List StackSeg},
      (∀ s ∈ segs, s.wf) → stepSegStore bases segs off w ev = some segs' →
      (envGet env addrVar).as64 = bases 0 + BitVec.ofNat 64 off → envGet env valVar = ev.eval bases →
      ((interpStackSegs (bases 0) segs' ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) →
      (interpStackSegs (bases 0) segs ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k
  | [], _, _, hSt, _, _, _ => by cases hSt
  | .uninit sOff sLen :: tl, _, hWf, hSt, hAddr, hVal, hCont => by
      simp only [stepSegStore] at hSt; split at hSt
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hLo, hHi⟩; cases hSt
        have hLenBnd : sLen ≤ 2 ^ 64 := hWf (.uninit sOff sLen) (List.mem_cons_self ..)
        have hSplit1 : ptsToUninit (bases 0 + BitVec.ofNat 64 sOff) sLen =
            (ptsToUninit (bases 0 + BitVec.ofNat 64 sOff) (off - sOff) ∗
              ptsToUninit (bases 0 + BitVec.ofNat 64 off) (sOff + sLen - off)) := by
          conv_lhs => rw [show sLen = (off - sOff) + (sOff + sLen - off) by omega]
          rw [AtomSep.ptsToUninit_split (bases 0 + BitVec.ofNat 64 sOff) (off - sOff) (sOff + sLen - off) (by omega),
            bv64_add_ofNat_add, Nat.add_sub_of_le hLo]
        have hSplit2 : ptsToUninit (bases 0 + BitVec.ofNat 64 off) (sOff + sLen - off) =
            (ptsToUninit (bases 0 + BitVec.ofNat 64 off) w.bytes ∗
              ptsToUninit (bases 0 + BitVec.ofNat 64 (off + w.bytes)) (sOff + sLen - (off + w.bytes))) := by
          conv_lhs => rw [show sOff + sLen - off = w.bytes + (sOff + sLen - (off + w.bytes)) by omega]
          rw [AtomSep.ptsToUninit_split (bases 0 + BitVec.ofNat 64 off) w.bytes (sOff + sLen - (off + w.bytes)) (by omega),
            bv64_add_ofNat_add]
        simp only [interpStackSegs, StackSeg.interp]; rw [hSplit1, hSplit2]
        refine Entails.trans (Q := ptsToUninit (bases 0 + BitVec.ofNat 64 off) w.bytes ∗
          (ptsToUninit (bases 0 + BitVec.ofNat 64 sOff) (off - sOff) ∗
            ptsToUninit (bases 0 + BitVec.ofNat 64 (off + w.bytes)) (sOff + sLen - (off + w.bytes)) ∗
            interpStackSegs (bases 0) tl ∗ R)) (by sep_perm) ?_
        refine wpOps_cons_store_uninit_erased hAddr ?_; rw [hVal]
        have hPreEq : interpStackSegs (bases 0) (if Nat.beq sOff off then [] else [.uninit sOff (off - sOff)]) =
            ptsToUninit (bases 0 + BitVec.ofNat 64 sOff) (off - sOff) := by
          by_cases h0 : sOff = off
          · subst h0; simp [interpStackSegs, AtomSep.ptsToUninit_zero]
          · simp [nat_beq_false h0, interpStackSegs, StackSeg.interp]
        have hPostEq : interpStackSegs (bases 0)
            (if Nat.beq (off + w.bytes) (sOff + sLen) then [] else [.uninit (off + w.bytes) (sOff + sLen - (off + w.bytes))]) =
            ptsToUninit (bases 0 + BitVec.ofNat 64 (off + w.bytes)) (sOff + sLen - (off + w.bytes)) := by
          by_cases h0 : off + w.bytes = sOff + sLen
          · simp [h0, interpStackSegs, AtomSep.ptsToUninit_zero]
          · simp [nat_beq_false h0, interpStackSegs, StackSeg.interp]
        simp only [interpStackSegs_append, hPreEq, hPostEq, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp] at hCont
        exact Entails.trans (by sep_perm) hCont
      · simp only [Option.map_eq_some_iff] at hSt; rcases hSt with ⟨tl', hTl, rfl⟩
        simp only [interpStackSegs]
        refine Entails.trans (Q := interpStackSegs (bases 0) tl ∗ (StackSeg.interp (bases 0) (.uninit sOff sLen) ∗ R))
          (by sep_perm) (stepSegStore_wpOps (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hTl hAddr hVal ?_)
        refine Entails.trans ?_ hCont; simp only [interpStackSegs]; sep_perm
  | .zero sOff sLen :: tl, _, hWf, hSt, hAddr, hVal, hCont => by
      simp only [stepSegStore] at hSt; split at hSt
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hLo, hHi⟩; cases hSt
        have hLenBnd : sLen ≤ 2 ^ 64 := hWf (.zero sOff sLen) (List.mem_cons_self ..)
        let bs := List.replicate sLen 0#8
        have hSp := ptsTo_split_slice (base := bases 0 + BitVec.ofNat 64 sOff) (dq := .full)
          (bs := bs) (off := off - sOff) (len := w.bytes) (by simp [bs]; omega) (by simp [bs]; exact hLenBnd)
        have hA1 : bases 0 + BitVec.ofNat 64 sOff + BitVec.ofNat 64 (off - sOff) = bases 0 + BitVec.ofNat 64 off := by
          rw [bv64_add_ofNat_add, Nat.add_sub_of_le hLo]
        have hA2 : bases 0 + BitVec.ofNat 64 sOff + BitVec.ofNat 64 (off - sOff + w.bytes) =
            bases 0 + BitVec.ofNat 64 (off + w.bytes) := by
          rw [bv64_add_ofNat_add, show sOff + (off - sOff + w.bytes) = off + w.bytes by omega]
        rw [hA1, hA2, show bs.take (off - sOff) = List.replicate (off - sOff) 0#8 by
              simp [bs, List.take_replicate, Nat.min_eq_left (by omega : off - sOff ≤ sLen)],
            show (bs.drop (off - sOff)).take w.bytes = List.replicate w.bytes 0#8 by
              simp [bs, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega : w.bytes ≤ sLen - (off - sOff))],
            show bs.drop (off - sOff + w.bytes) = List.replicate (sOff + sLen - (off + w.bytes)) 0#8 by
              simp [bs, List.drop_replicate, show sLen - (off - sOff + w.bytes) = sOff + sLen - (off + w.bytes) by omega]] at hSp
        simp only [interpStackSegs, StackSeg.interp]; change ((ptsTo _ .full bs ∗ _) ∗ R) ⊢ _; rw [hSp]
        refine Entails.trans (Q := ptsTo (bases 0 + BitVec.ofNat 64 off) .full (List.replicate w.bytes 0#8) ∗
          (ptsTo (bases 0 + BitVec.ofNat 64 sOff) .full (List.replicate (off - sOff) 0#8) ∗
            ptsTo (bases 0 + BitVec.ofNat 64 (off + w.bytes)) .full (List.replicate (sOff + sLen - (off + w.bytes)) 0#8) ∗
            interpStackSegs (bases 0) tl ∗ R)) (by sep_perm) ?_
        refine ProofLib.Arm64.V4.wpOps_cons_store_full_erased hAddr List.length_replicate ?_; rw [hVal]
        have hPreEq : interpStackSegs (bases 0) (if Nat.beq sOff off then [] else [.zero sOff (off - sOff)]) =
            ptsTo (bases 0 + BitVec.ofNat 64 sOff) .full (List.replicate (off - sOff) 0#8) := by
          by_cases h0 : sOff = off
          · subst h0; simp [interpStackSegs, AtomSep.ptsTo_nil]
          · simp [nat_beq_false h0, interpStackSegs, StackSeg.interp]
        have hPostEq : interpStackSegs (bases 0)
            (if Nat.beq (off + w.bytes) (sOff + sLen) then [] else [.zero (off + w.bytes) (sOff + sLen - (off + w.bytes))]) =
            ptsTo (bases 0 + BitVec.ofNat 64 (off + w.bytes)) .full (List.replicate (sOff + sLen - (off + w.bytes)) 0#8) := by
          by_cases h0 : off + w.bytes = sOff + sLen
          · simp [h0, interpStackSegs, AtomSep.ptsTo_nil]
          · simp [nat_beq_false h0, interpStackSegs, StackSeg.interp]
        simp only [interpStackSegs_append, hPreEq, hPostEq, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp] at hCont
        exact Entails.trans (by sep_perm) hCont
      · simp only [Option.map_eq_some_iff] at hSt; rcases hSt with ⟨tl', hTl, rfl⟩
        simp only [interpStackSegs]
        refine Entails.trans (Q := interpStackSegs (bases 0) tl ∗ (StackSeg.interp (bases 0) (.zero sOff sLen) ∗ R))
          (by sep_perm) (stepSegStore_wpOps (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hTl hAddr hVal ?_)
        refine Entails.trans ?_ hCont; simp only [interpStackSegs]; sep_perm
  | .init sOff sLen bs :: tl, _, hWf, hSt, hAddr, hVal, hCont => by
      simp only [stepSegStore] at hSt; split at hSt
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hLo, hHi⟩; cases hSt
        have ⟨hBsLen, hLenBnd⟩ := hWf (.init sOff sLen bs) (List.mem_cons_self ..)
        have hSp := ptsTo_split_slice (base := bases 0 + BitVec.ofNat 64 sOff) (dq := .full)
          (bs := bs) (off := off - sOff) (len := w.bytes) (by omega) (by omega)
        have hA1 : bases 0 + BitVec.ofNat 64 sOff + BitVec.ofNat 64 (off - sOff) = bases 0 + BitVec.ofNat 64 off := by
          rw [bv64_add_ofNat_add, Nat.add_sub_of_le hLo]
        simp only [interpStackSegs, StackSeg.interp]; rw [hSp, hA1]
        refine Entails.trans (Q := ptsTo (bases 0 + BitVec.ofNat 64 off) .full ((bs.drop (off - sOff)).take w.bytes) ∗
          (ptsTo (bases 0 + BitVec.ofNat 64 sOff) .full (bs.take (off - sOff)) ∗
            ptsTo (bases 0 + BitVec.ofNat 64 sOff + BitVec.ofNat 64 (off - sOff + w.bytes)) .full
              (bs.drop (off - sOff + w.bytes)) ∗ interpStackSegs (bases 0) tl ∗ R)) (by sep_perm) ?_
        refine ProofLib.Arm64.V4.wpOps_cons_store_full_erased hAddr (by simp; omega) ?_; rw [hVal]
        have hMg := ptsTo_merge_slice (base := bases 0 + BitVec.ofNat 64 sOff) (dq := .full)
          (bs := bs) (patch := Val.encodeLE w (ev.eval bases)) (off := off - sOff) (len := w.bytes)
          (by omega) (by omega) (Val.encodeLE_length w _)
        rw [hA1] at hMg; simp only [interpStackSegs, StackSeg.interp] at hCont
        refine Entails.trans ?_ hCont; rw [← hMg]; sep_perm
      · simp only [Option.map_eq_some_iff] at hSt; rcases hSt with ⟨tl', hTl, rfl⟩
        simp only [interpStackSegs]
        refine Entails.trans (Q := interpStackSegs (bases 0) tl ∗ (StackSeg.interp (bases 0) (.init sOff sLen bs) ∗ R))
          (by sep_perm) (stepSegStore_wpOps (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hTl hAddr hVal ?_)
        refine Entails.trans ?_ hCont; simp only [interpStackSegs]; sep_perm

private theorem stepSegLoad_wpOps {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : MemW} {addrVar : VarId} {bases : Nat → BitVec 64} {off : Nat} {ev : ExtVal} {R : SepProp} :
    ∀ {segs : List StackSeg},
      (∀ s ∈ segs, s.wf) → stepSegLoad segs off w = some ev →
      (envGet env addrVar).as64 = bases 0 + BitVec.ofNat 64 off →
      ((interpStackSegs (bases 0) segs ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (ev.eval bases :: env) k) →
      (interpStackSegs (bases 0) segs ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k
  | [], _, hLd, _, _ => by cases hLd
  | .uninit sOff sLen :: tl, hWf, hLd, hAddr, hCont => by
      simp only [stepSegLoad] at hLd; simp only [interpStackSegs]
      refine Entails.trans (Q := interpStackSegs (bases 0) tl ∗ (StackSeg.interp (bases 0) (.uninit sOff sLen) ∗ R))
        (by sep_perm) (stepSegLoad_wpOps (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hLd hAddr ?_)
      refine Entails.trans ?_ hCont; simp only [interpStackSegs]; sep_perm
  | .zero sOff sLen :: tl, hWf, hLd, hAddr, hCont => by
      simp only [stepSegLoad] at hLd; split at hLd
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hLo, hHi⟩; cases hLd
        have hLenBnd : sLen ≤ 2 ^ 64 := hWf (.zero sOff sLen) (List.mem_cons_self ..)
        let bs := List.replicate sLen 0#8
        have hSp := ptsTo_split_slice (base := bases 0 + BitVec.ofNat 64 sOff) (dq := .full)
          (bs := bs) (off := off - sOff) (len := w.bytes) (by simp [bs]; omega) (by simp [bs]; exact hLenBnd)
        have hA1 : bases 0 + BitVec.ofNat 64 sOff + BitVec.ofNat 64 (off - sOff) = bases 0 + BitVec.ofNat 64 off := by
          rw [bv64_add_ofNat_add, Nat.add_sub_of_le hLo]
        have hMid : (bs.drop (off - sOff)).take w.bytes = List.replicate w.bytes 0#8 := by
          simp [bs, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega : w.bytes ≤ sLen - (off - sOff))]
        simp only [interpStackSegs, StackSeg.interp]; change ((ptsTo _ .full bs ∗ _) ∗ R) ⊢ _
        conv_lhs => rw [hSp, hA1, hMid]
        refine Entails.trans (Q := ptsTo (bases 0 + BitVec.ofNat 64 off) .full (List.replicate w.bytes 0#8) ∗
          (ptsTo (bases 0 + BitVec.ofNat 64 sOff) .full (bs.take (off - sOff)) ∗
            ptsTo (bases 0 + BitVec.ofNat 64 sOff + BitVec.ofNat 64 (off - sOff + w.bytes)) .full
              (bs.drop (off - sOff + w.bytes)) ∗ interpStackSegs (bases 0) tl ∗ R)) (by sep_perm) ?_
        refine ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr List.length_replicate ?_
        refine Entails.trans ?_ hCont
        simp only [interpStackSegs, StackSeg.interp]; change _ ⊢ ((ptsTo _ .full bs ∗ _) ∗ R)
        rw [hSp, hA1, hMid]; sep_perm
      · simp only [interpStackSegs]
        refine Entails.trans (Q := interpStackSegs (bases 0) tl ∗ (StackSeg.interp (bases 0) (.zero sOff sLen) ∗ R))
          (by sep_perm) (stepSegLoad_wpOps (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hLd hAddr ?_)
        refine Entails.trans ?_ hCont; simp only [interpStackSegs]; sep_perm
  | .init sOff sLen bs :: tl, hWf, hLd, hAddr, hCont => by
      simp only [stepSegLoad] at hLd; split at hLd
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.ble_eq] at hCond; rcases hCond with ⟨hLo, hHi⟩; cases hLd
        have ⟨hBsLen, hLenBnd⟩ := hWf (.init sOff sLen bs) (List.mem_cons_self ..)
        have hSp := ptsTo_split_slice (base := bases 0 + BitVec.ofNat 64 sOff) (dq := .full)
          (bs := bs) (off := off - sOff) (len := w.bytes) (by omega) (by omega)
        have hA1 : bases 0 + BitVec.ofNat 64 sOff + BitVec.ofNat 64 (off - sOff) = bases 0 + BitVec.ofNat 64 off := by
          rw [bv64_add_ofNat_add, Nat.add_sub_of_le hLo]
        simp only [interpStackSegs, StackSeg.interp]; conv_lhs => rw [hSp, hA1]
        refine Entails.trans (Q := ptsTo (bases 0 + BitVec.ofNat 64 off) .full ((bs.drop (off - sOff)).take w.bytes) ∗
          (ptsTo (bases 0 + BitVec.ofNat 64 sOff) .full (bs.take (off - sOff)) ∗
            ptsTo (bases 0 + BitVec.ofNat 64 sOff + BitVec.ofNat 64 (off - sOff + w.bytes)) .full
              (bs.drop (off - sOff + w.bytes)) ∗ interpStackSegs (bases 0) tl ∗ R)) (by sep_perm) ?_
        refine ProofLib.Arm64.V4.wpOps_cons_load_erased hAddr (by simp; omega) ?_
        refine Entails.trans ?_ hCont; simp only [interpStackSegs, StackSeg.interp]; rw [hSp, hA1]; sep_perm
      · simp only [interpStackSegs]
        refine Entails.trans (Q := interpStackSegs (bases 0) tl ∗ (StackSeg.interp (bases 0) (.init sOff sLen bs) ∗ R))
          (by sep_perm) (stepSegLoad_wpOps (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) hLd hAddr ?_)
        refine Entails.trans ?_ hCont; simp only [interpStackSegs]; sep_perm

private theorem stepSegLoad_exact {segs : List StackSeg} {off : Nat} {w : MemW} {ev : ExtVal}
    (h : stepSegLoad segs off w = some ev) : extValIsExact ev = true := by
  induction segs with
  | nil => cases h
  | cons s _ ih =>
      cases s with
      | uninit _ _ => exact ih h
      | zero _ _ =>
          simp only [stepSegLoad] at h; split at h
          · cases h; rfl
          · exact ih h
      | init _ _ _ =>
          simp only [stepSegLoad] at h; split at h
          · cases h; rfl
          · exact ih h

private theorem extEnvAllExact_map_val_append {vs : List Val} {senv : List ExtVal}
    (hEx : extEnvAllExact senv = true) : extEnvAllExact (vs.map .val ++ senv) = true := by
  induction vs with | nil => exact hEx | cons _ _ ih => simp [extEnvAllExact, extValIsExact, ih]

theorem wpOps_of_stepUninitOps {k : List Val → SepProp}
    {ecfg : ExtCfg} {bases : Nat → BitVec 64}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off))) :
    ∀ {ops rest : List Op} {senv senv' : List ExtVal} {segs segs' : List StackSeg} {R : SepProp},
      extEnvAllExact senv = true → (∀ s ∈ segs, s.wf) →
      stepUninitOps ecfg bases symMap allocaMap ops senv segs = some (senv', segs') →
      ((interpStackSegs (bases 0) segs' ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (senv'.map (ExtVal.eval bases)) k) →
      (interpStackSegs (bases 0) segs ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops ++ rest) (senv.map (ExtVal.eval bases)) k
  | [], _, _, _, _, _, _, _, _, hStep, hCont => by cases hStep; exact hCont
  | op :: ops, rest, senv, senv', segs, segs', R, hEx, hWf, hStep, hCont => by
      simp only [stepUninitOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨senv1, segs1⟩, hOp, hRest⟩; simp only [List.cons_append]
      have hEnvM : ExtEnvMatches bases senv (senv.map (ExtVal.eval bases)) := extEnvMatches_map_eval hEx
      cases op with
      | pure p argVars =>
          dsimp only [stepUninitOp] at hOp
          cases hP : stepExtPure { ecfg with allowAny := false } symMap allocaMap p (argVars.map (extEnvGet senv)) with
          | none => rw [hP] at hOp; cases hOp
          | some ev =>
              rw [hP] at hOp; cases hEvEx : extValIsExact ev <;> simp only [hEvEx, ↓reduceIte] at hOp
              · cases hOp
              · cases hOp
                have hEvM := stepExtPure_sound (ecfg := { ecfg with allowAny := false }) (tls := cfg.tlsBase)
                  hAlign hSym hAlloca (extEnvGetList_matches hEnvM argVars) hP
                refine wpOps_cons_pure_val_arm64 (ev.eval bases) (ExtVal.eq_eval_of_matches hEvEx hEvM) ?_
                exact wpOps_of_stepUninitOps hAlign hSym hAlloca (by simp [extEnvAllExact, hEvEx, hEx]) hWf hRest hCont
      | isaRaw id argVars =>
          simp only [stepUninitOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
          rcases hOp with ⟨vals, hExV, outs, hRaw, hEq⟩; cases hEq
          have hEqArgs := extractExtVals_sound (extEnvGetList_matches hEnvM argVars) hExV
          have ⟨_, _, _, hTab, hDet⟩ := evalMlKemRaw_sound id vals outs hRaw
          refine ProofLib.Arm64.V4.wpOps_cons_isaRaw_erased hTab ?_
          intro outs' hRel _; rw [hEqArgs] at hRel; have hOutEq := hDet cfg outs' hRel; subst hOutEq
          have hMap : outs'.reverse ++ senv.map (ExtVal.eval bases) =
              (outs'.reverse.map ExtVal.val ++ senv).map (ExtVal.eval bases) := by
            rw [List.map_append, map_eval_map_val]
          rw [hMap]
          exact wpOps_of_stepUninitOps hAlign hSym hAlloca (extEnvAllExact_map_val_append hEx) hWf hRest hCont
      | load w addrVar =>
          dsimp only [stepUninitOp] at hOp
          cases hA : extEnvGet senv addrVar with
          | ptr i off =>
              simp only [hA] at hOp
              cases i with
              | zero =>
                  simp only [Option.map_eq_some_iff] at hOp
                  rcases hOp with ⟨ev, hLd, hEq⟩; cases hEq
                  have hAM := extEnvGet_matches hEnvM addrVar; rw [hA] at hAM; dsimp only [ExtVal.Matches] at hAM
                  refine stepSegLoad_wpOps hWf hLd (by rw [hAM]) ?_
                  exact wpOps_of_stepUninitOps hAlign hSym hAlloca
                    (by simp [extEnvAllExact, stepSegLoad_exact hLd, hEx]) hWf hRest hCont
              | succ _ => cases hOp
          | _ => simp only [hA] at hOp; cases hOp
      | store w addrVar valVar =>
          dsimp only [stepUninitOp] at hOp
          cases hA : extEnvGet senv addrVar with
          | ptr i off =>
              simp only [hA] at hOp
              cases i with
              | zero =>
                  cases hVEx : extValIsExact (extEnvGet senv valVar) <;> simp only [hVEx, ↓reduceIte] at hOp
                  · cases hOp
                  · simp only [Option.map_eq_some_iff] at hOp
                    rcases hOp with ⟨segs1', hSt, hEq⟩; cases hEq
                    have hAM := extEnvGet_matches hEnvM addrVar; rw [hA] at hAM; dsimp only [ExtVal.Matches] at hAM
                    have hVM := extEnvGet_matches hEnvM valVar
                    refine stepSegStore_wpOps hWf hSt (by rw [hAM]) (ExtVal.eq_eval_of_matches hVEx hVM) ?_
                    exact wpOps_of_stepUninitOps hAlign hSym hAlloca hEx (stepSegStore_wf hWf hSt) hRest hCont
              | succ _ => cases hOp
          | _ => simp only [hA] at hOp; cases hOp
      | _ => simp [stepUninitOp] at hOp

theorem wpOps_of_stepUninitOpsFast {k : List Val → SepProp}
    {ecfg : ExtCfg} {bases : Nat → BitVec 64}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {ops rest : List Op} {senv senv' : List ExtVal} {segs segs' : List StackSeg} {R : SepProp}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hEx : extEnvAllExact senv = true) (hWf : ∀ s ∈ segs, s.wf)
    (hStep : stepUninitOpsFast ecfg bases symMap allocaMap ops senv segs = some (senv', segs'))
    (hCont : (interpStackSegs (bases 0) segs' ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (senv'.map (ExtVal.eval bases)) k) :
    (interpStackSegs (bases 0) segs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops ++ rest) (senv.map (ExtVal.eval bases)) k :=
  wpOps_of_stepUninitOps hAlign hSym hAlloca hEx hWf
    (stepUninitOpsFast_eq ecfg bases symMap allocaMap ops senv segs ▸ hStep) hCont

end SegWp

/-! ### 4a. Segment Partitioning, Uninit Collapse, & Materialization -/

@[expose] def segsContig (lo : Nat) : List StackSeg → Nat → Prop
  | [], hi => lo = hi
  | .uninit sOff sLen :: rest, hi => sOff = lo ∧ sLen ≤ 2 ^ 64 ∧ segsContig (lo + sLen) rest hi
  | .zero sOff sLen :: rest, hi => sOff = lo ∧ sLen ≤ 2 ^ 64 ∧ segsContig (lo + sLen) rest hi
  | .init sOff sLen bs :: rest, hi => sOff = lo ∧ bs.length = sLen ∧ sLen ≤ 2 ^ 64 ∧ segsContig (lo + sLen) rest hi

theorem segsContig_end_le {lo hi : Nat} {segs : List StackSeg} (h : segsContig lo segs hi) : lo ≤ hi := by
  induction segs generalizing lo with
  | nil => exact Nat.le_of_eq h
  | cons s _ ih =>
      cases s with
      | uninit _ _ | zero _ _ => rcases h with ⟨_, _, hR⟩; have := ih hR; omega
      | init _ _ _ => rcases h with ⟨_, _, _, hR⟩; have := ih hR; omega

private theorem ptsTo_to_uninit_bupd {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hLen : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst hLen; exact arm64V4Arch.logic.ptsTo_uninit_of_full addr bs

theorem interpStackSegs_to_uninit (base : BitVec 64) :
    ∀ {lo hi : Nat} {segs : List StackSeg}, segsContig lo segs hi → hi - lo ≤ 2 ^ 64 →
      interpStackSegs base segs ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 lo) (hi - lo)
  | lo, hi, [], hC, _ => by
      subst hC; simp only [Nat.sub_self, interpStackSegs, AtomSep.ptsToUninit_zero]
      exact arm64V4Arch.logic.bupd_intro _
  | _, hi, .uninit sOff sLen :: rest, hC, hBnd => by
      rcases hC with ⟨rfl, _, hR⟩; have hLe := segsContig_end_le hR
      have ih := interpStackSegs_to_uninit base hR (by omega)
      simp only [interpStackSegs, StackSeg.interp]
      refine Entails.trans (AtomSep.sepConj_mono_right _ ih) ?_
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      have hSp := AtomSep.ptsToUninit_split (base + BitVec.ofNat 64 sOff) sLen (hi - (sOff + sLen)) (by omega)
      rw [bv64_add_ofNat_add, show sLen + (hi - (sOff + sLen)) = hi - sOff by omega] at hSp
      rw [← hSp]; exact Entails.refl _
  | _, hi, .zero sOff sLen :: rest, hC, hBnd => by
      rcases hC with ⟨rfl, _, hR⟩; have hLe := segsContig_end_le hR
      have ih := interpStackSegs_to_uninit base hR (by omega)
      simp only [interpStackSegs, StackSeg.interp]
      refine Entails.trans (AtomSep.sepConj_mono (ptsTo_to_uninit_bupd List.length_replicate) ih) ?_
      refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
      have hSp := AtomSep.ptsToUninit_split (base + BitVec.ofNat 64 sOff) sLen (hi - (sOff + sLen)) (by omega)
      rw [bv64_add_ofNat_add, show sLen + (hi - (sOff + sLen)) = hi - sOff by omega] at hSp
      rw [← hSp]; exact Entails.refl _
  | _, hi, .init sOff sLen bs :: rest, hC, hBnd => by
      rcases hC with ⟨rfl, hLen, _, hR⟩; have hLe := segsContig_end_le hR
      have ih := interpStackSegs_to_uninit base hR (by omega)
      simp only [interpStackSegs, StackSeg.interp]
      refine Entails.trans (AtomSep.sepConj_mono (ptsTo_to_uninit_bupd hLen) ih) ?_
      refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
      have hSp := AtomSep.ptsToUninit_split (base + BitVec.ofNat 64 sOff) sLen (hi - (sOff + sLen)) (by omega)
      rw [bv64_add_ofNat_add, show sLen + (hi - (sOff + sLen)) = hi - sOff by omega] at hSp
      rw [← hSp]; exact Entails.refl _

@[expose] def stackMatchesSegs (lo : Nat) (stack : List (BitVec 8)) : List StackSeg → Prop
  | [] => True
  | .uninit _ _ :: rest => stackMatchesSegs lo stack rest
  | .zero sOff sLen :: rest => (stack.drop (sOff - lo)).take sLen = List.replicate sLen 0#8 ∧ stackMatchesSegs lo stack rest
  | .init sOff sLen bs :: rest => (stack.drop (sOff - lo)).take sLen = bs ∧ stackMatchesSegs lo stack rest

private theorem stackMatchesSegs_shift {sOff sLen hi : Nat} {bs0 bs1 : List (BitVec 8)}
    (hBs0 : bs0.length = sLen) :
    ∀ {lo' : Nat} {segs' : List StackSeg}, sOff + sLen ≤ lo' → segsContig lo' segs' hi →
      stackMatchesSegs (sOff + sLen) bs1 segs' → stackMatchesSegs sOff (bs0 ++ bs1) segs'
  | _, [], _, _, _ => trivial
  | _, .uninit xO xL :: _, hGe, hC', hM' => by
      rcases hC' with ⟨rfl, _, hR'⟩; dsimp only [stackMatchesSegs] at hM' ⊢
      exact stackMatchesSegs_shift hBs0 (by omega) hR' hM'
  | _, .zero xO xL :: _, hGe, hC', hM' => by
      rcases hC' with ⟨rfl, _, hR'⟩; rcases hM' with ⟨hSl, hMR⟩
      refine ⟨?_, stackMatchesSegs_shift hBs0 (by omega) hR' hMR⟩
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hBs0,
        show xO - sOff - sLen = xO - (sOff + sLen) by omega]; exact hSl
  | _, .init xO xL _ :: _, hGe, hC', hM' => by
      rcases hC' with ⟨rfl, _, _, hR'⟩; rcases hM' with ⟨hSl, hMR⟩
      refine ⟨?_, stackMatchesSegs_shift hBs0 (by omega) hR' hMR⟩
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hBs0,
        show xO - sOff - sLen = xO - (sOff + sLen) by omega]; exact hSl

theorem materializeStackSegs {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (base : BitVec 64) :
    ∀ {lo hi : Nat} {segs : List StackSeg} {R : SepProp},
      segsContig lo segs hi → hi - lo ≤ 2 ^ 64 →
      (∀ bs : List (BitVec 8), bs.length = hi - lo → stackMatchesSegs lo bs segs →
        (ptsTo (base + BitVec.ofNat 64 lo) .full bs ∗ R) ⊢
          wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) →
      (interpStackSegs base segs ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k
  | lo, hi, [], R, hC, _, hCont => by
      subst hC; simp only [interpStackSegs]
      have h0 := hCont [] (by simp) trivial
      rwa [AtomSep.ptsTo_nil] at h0
  | _, hi, .uninit sOff sLen :: tl, R, hC, hBnd, hCont => by
      rcases hC with ⟨rfl, _, hR⟩; have hLe := segsContig_end_le hR
      simp only [interpStackSegs, StackSeg.interp]; rw [AtomSep.sepConj_assoc]
      refine wpOps_cons_load_materialize_arm64 fun bs0 hBs0 => ?_
      refine Entails.trans (Q := interpStackSegs base tl ∗ (ptsTo (base + BitVec.ofNat 64 sOff) .full bs0 ∗ R))
        (by sep_perm) (materializeStackSegs base hR (by omega) fun bs1 hBs1 hM1 => ?_)
      have hApp : (ptsTo (base + BitVec.ofNat 64 sOff) .full bs0 ∗
          ptsTo (base + BitVec.ofNat 64 (sOff + sLen)) .full bs1) =
          ptsTo (base + BitVec.ofNat 64 sOff) .full (bs0 ++ bs1) := by
        rw [AtomSep.ptsTo_append (by omega), hBs0, bv64_add_ofNat_add]
      refine Entails.trans ?_ (hCont (bs0 ++ bs1) (by simp [hBs0, hBs1]; omega)
        (by dsimp only [stackMatchesSegs]; exact stackMatchesSegs_shift hBs0 (Nat.le_refl _) hR hM1))
      rw [← hApp]; sep_perm
  | _, hi, .zero sOff sLen :: tl, R, hC, hBnd, hCont => by
      rcases hC with ⟨rfl, _, hR⟩; have hLe := segsContig_end_le hR
      simp only [interpStackSegs, StackSeg.interp]
      refine Entails.trans (Q := interpStackSegs base tl ∗
        (ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8) ∗ R)) (by sep_perm)
        (materializeStackSegs base hR (by omega) fun bs1 hBs1 hM1 => ?_)
      let bs0 := List.replicate sLen 0#8
      have hApp : (ptsTo (base + BitVec.ofNat 64 sOff) .full bs0 ∗
          ptsTo (base + BitVec.ofNat 64 (sOff + sLen)) .full bs1) =
          ptsTo (base + BitVec.ofNat 64 sOff) .full (bs0 ++ bs1) := by
        rw [AtomSep.ptsTo_append (by simp [bs0]; omega), List.length_replicate, bv64_add_ofNat_add]
      have hM : stackMatchesSegs sOff (bs0 ++ bs1) (.zero sOff sLen :: tl) :=
        ⟨by simp [bs0, List.take_left' (List.length_replicate)],
         stackMatchesSegs_shift List.length_replicate (Nat.le_refl _) hR hM1⟩
      refine Entails.trans ?_ (hCont (bs0 ++ bs1) (by simp [bs0, hBs1]; omega) hM)
      rw [← hApp]; sep_perm
  | _, hi, .init sOff sLen bs0 :: tl, R, hC, hBnd, hCont => by
      rcases hC with ⟨rfl, hBs0, _, hR⟩; have hLe := segsContig_end_le hR
      simp only [interpStackSegs, StackSeg.interp]
      refine Entails.trans (Q := interpStackSegs base tl ∗ (ptsTo (base + BitVec.ofNat 64 sOff) .full bs0 ∗ R))
        (by sep_perm) (materializeStackSegs base hR (by omega) fun bs1 hBs1 hM1 => ?_)
      have hApp : (ptsTo (base + BitVec.ofNat 64 sOff) .full bs0 ∗
          ptsTo (base + BitVec.ofNat 64 (sOff + sLen)) .full bs1) =
          ptsTo (base + BitVec.ofNat 64 sOff) .full (bs0 ++ bs1) := by
        rw [AtomSep.ptsTo_append (by omega), hBs0, bv64_add_ofNat_add]
      have hM : stackMatchesSegs sOff (bs0 ++ bs1) (.init sOff sLen bs0 :: tl) :=
        ⟨by simp [List.take_left' hBs0], stackMatchesSegs_shift hBs0 (Nat.le_refl _) hR hM1⟩
      refine Entails.trans ?_ (hCont (bs0 ++ bs1) (by simp [hBs0, hBs1]; omega) hM)
      rw [← hApp]; sep_perm

@[expose] def splitSegAt (cut : Nat) : List StackSeg → List StackSeg
  | [] => []
  | .uninit sOff sLen :: rest =>
      if Nat.blt sOff cut && Nat.blt cut (sOff + sLen) then
        .uninit sOff (cut - sOff) :: .uninit cut (sOff + sLen - cut) :: rest
      else .uninit sOff sLen :: splitSegAt cut rest
  | .zero sOff sLen :: rest =>
      if Nat.blt sOff cut && Nat.blt cut (sOff + sLen) then
        .zero sOff (cut - sOff) :: .zero cut (sOff + sLen - cut) :: rest
      else .zero sOff sLen :: splitSegAt cut rest
  | .init sOff sLen bs :: rest => .init sOff sLen bs :: splitSegAt cut rest

theorem splitSegAt_interp (base : BitVec 64) (cut : Nat) :
    ∀ {segs : List StackSeg}, (∀ s ∈ segs, s.wf) →
      interpStackSegs base (splitSegAt cut segs) = interpStackSegs base segs
  | [], _ => rfl
  | .init _ _ _ :: rest, hWf => by
      simp only [splitSegAt, interpStackSegs]
      rw [splitSegAt_interp base cut (fun s hs => hWf s (List.mem_cons_of_mem _ hs))]
  | .uninit sOff sLen :: rest, hWf => by
      simp only [splitSegAt]; split
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.blt_eq] at hCond
        have hLen : sLen ≤ 2 ^ 64 := hWf (.uninit sOff sLen) (List.mem_cons_self ..)
        simp only [interpStackSegs, StackSeg.interp, ← AtomSep.sepConj_assoc]
        have hSp := AtomSep.ptsToUninit_split (base + BitVec.ofNat 64 sOff) (cut - sOff) (sOff + sLen - cut) (by omega)
        rw [bv64_add_ofNat_add, Nat.add_sub_of_le (by omega), show cut - sOff + (sOff + sLen - cut) = sLen by omega] at hSp
        rw [← hSp]
      · simp only [interpStackSegs]; rw [splitSegAt_interp base cut (fun s hs => hWf s (List.mem_cons_of_mem _ hs))]
  | .zero sOff sLen :: rest, hWf => by
      simp only [splitSegAt]; split
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.blt_eq] at hCond
        have hLen : sLen ≤ 2 ^ 64 := hWf (.zero sOff sLen) (List.mem_cons_self ..)
        simp only [interpStackSegs, StackSeg.interp, ← AtomSep.sepConj_assoc]
        have hApp := AtomSep.ptsTo_append (addr := base + BitVec.ofNat 64 sOff) (dq := .full)
          (bs1 := List.replicate (cut - sOff) 0#8) (bs2 := List.replicate (sOff + sLen - cut) 0#8) (by simp; omega)
        rw [List.length_replicate, bv64_add_ofNat_add, Nat.add_sub_of_le (by omega),
          ← List.replicate_add, show cut - sOff + (sOff + sLen - cut) = sLen by omega] at hApp
        rw [← hApp]
      · simp only [interpStackSegs]; rw [splitSegAt_interp base cut (fun s hs => hWf s (List.mem_cons_of_mem _ hs))]

theorem splitSegAt_wf (cut : Nat) :
    ∀ {segs : List StackSeg}, (∀ s ∈ segs, s.wf) → ∀ s ∈ splitSegAt cut segs, s.wf
  | [], _ => fun _ h => nomatch h
  | .init _ _ _ :: rest, hWf => fun s hs => by
      rcases List.mem_cons.mp hs with rfl | hR
      · exact hWf _ (List.mem_cons_self ..)
      · exact splitSegAt_wf cut (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) s hR
  | .uninit sOff sLen :: rest, hWf => fun s hs => by
      simp only [splitSegAt] at hs; split at hs
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.blt_eq] at hCond
        have hLen : sLen ≤ 2 ^ 64 := hWf (.uninit sOff sLen) (List.mem_cons_self ..)
        rcases List.mem_cons.mp hs with rfl | hs1
        · dsimp [StackSeg.wf]; omega
        · rcases List.mem_cons.mp hs1 with rfl | hs2
          · dsimp [StackSeg.wf]; omega
          · exact hWf s (List.mem_cons_of_mem _ hs2)
      · rcases List.mem_cons.mp hs with rfl | hR
        · exact hWf _ (List.mem_cons_self ..)
        · exact splitSegAt_wf cut (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) s hR
  | .zero sOff sLen :: rest, hWf => fun s hs => by
      simp only [splitSegAt] at hs; split at hs
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.blt_eq] at hCond
        have hLen : sLen ≤ 2 ^ 64 := hWf (.zero sOff sLen) (List.mem_cons_self ..)
        rcases List.mem_cons.mp hs with rfl | hs1
        · dsimp [StackSeg.wf]; omega
        · rcases List.mem_cons.mp hs1 with rfl | hs2
          · dsimp [StackSeg.wf]; omega
          · exact hWf s (List.mem_cons_of_mem _ hs2)
      · rcases List.mem_cons.mp hs with rfl | hR
        · exact hWf _ (List.mem_cons_self ..)
        · exact splitSegAt_wf cut (fun x hx => hWf x (List.mem_cons_of_mem _ hx)) s hR

@[expose] def spanSegs (hi : Nat) : List StackSeg → List StackSeg × List StackSeg
  | [] => ([], [])
  | s :: rest =>
      if Nat.ble s.endOff hi then match spanSegs hi rest with | (ys, zs) => (s :: ys, zs)
      else ([], s :: rest)

private theorem spanSegs_append (hi : Nat) : ∀ l : List StackSeg, (spanSegs hi l).1 ++ (spanSegs hi l).2 = l
  | [] => rfl
  | s :: rest => by
      simp only [spanSegs]; split
      · have ih := spanSegs_append hi rest; cases h : spanSegs hi rest; simp_all
      · rfl

@[expose] def partitionSegs (lo hi : Nat) (segs : List StackSeg) :
    List StackSeg × List StackSeg × List StackSeg :=
  let s1 := splitSegAt hi (splitSegAt lo segs)
  let p1 := spanSegs lo s1
  let p2 := spanSegs hi p1.2
  (p1.1, p2.1, p2.2)

theorem partitionSegs_interp (base : BitVec 64) (lo hi : Nat) {segs : List StackSeg}
    (hWf : ∀ s ∈ segs, s.wf) :
    let p := partitionSegs lo hi segs
    interpStackSegs base segs =
      (interpStackSegs base p.1 ∗ interpStackSegs base p.2.1 ∗ interpStackSegs base p.2.2) := by
  dsimp only [partitionSegs]
  have h1 := splitSegAt_interp base lo hWf
  have h2 := splitSegAt_interp base hi (splitSegAt_wf lo hWf)
  rw [← h1, ← h2]
  set s1 := splitSegAt hi (splitSegAt lo segs)
  have ha1 := spanSegs_append lo s1
  have ha2 := spanSegs_append hi (spanSegs lo s1).2
  conv_lhs => rw [← ha1, ← ha2]
  simp only [interpStackSegs_append]

/-! ## Section 5: Exact Write-Log Symbolic Stepper (`WriteEntry` / `stepLogOpsFast`) -/

structure WriteEntry where
  off : Nat
  w : MemW
  sval : ExtVal

@[expose] def applyWritesRev (bases : Nat → BitVec 64) (bs : List (BitVec 8)) :
    List WriteEntry → List (BitVec 8)
  | [] => bs
  | e :: rest => updateBytes (applyWritesRev bases bs rest) e.off (Val.encodeLE e.w (e.sval.eval bases))

@[expose] def wlogValid (len : Nat) (wlog : List WriteEntry) : Bool :=
  wlog.all fun e => Nat.ble (e.off + e.w.bytes) len && extValIsExact e.sval

@[expose] def wlogDisjoint (off len : Nat) (wlog : List WriteEntry) : Bool :=
  wlog.all fun e => disjointRange off len e.off e.w.bytes

@[expose] def lookupWlog (off : Nat) (w : MemW) : List WriteEntry → Option ExtVal
  | [] => none
  | e :: rest =>
      if Nat.beq e.off off && (e.w == w) && extValMatchesWidth w e.sval then some e.sval
      else if disjointRange off w.bytes e.off e.w.bytes then lookupWlog off w rest
      else none

theorem applyWritesRev_length (bases : Nat → BitVec 64) (bs : List (BitVec 8)) :
    ∀ wlog : List WriteEntry, wlogValid bs.length wlog = true →
      (applyWritesRev bases bs wlog).length = bs.length
  | [], _ => rfl
  | e :: rest, hVal => by
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      have hRest := applyWritesRev_length bases bs rest hVal.2
      simp only [applyWritesRev]
      rw [updateBytes_length (by rw [Val.encodeLE_length, hRest]; exact hVal.1.1), hRest]

theorem applyWritesRev_disjoint (bases : Nat → BitVec 64) (bs : List (BitVec 8)) {off len : Nat} :
    ∀ wlog : List WriteEntry, wlogValid bs.length wlog = true → wlogDisjoint off len wlog = true →
      ((applyWritesRev bases bs wlog).drop off).take len = (bs.drop off).take len
  | [], _, _ => rfl
  | e :: rest, hVal, hDisj => by
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      simp only [wlogDisjoint, List.all_cons, Bool.and_eq_true] at hDisj
      have hRestLen := applyWritesRev_length bases bs rest hVal.2
      have hD := (disjointRange_iff off len e.off e.w.bytes).mp hDisj.1
      simp only [applyWritesRev]
      rw [updateBytes_slice_disjoint (by rw [Val.encodeLE_length, hRestLen]; exact hVal.1.1)
            (by rw [Val.encodeLE_length]; omega)]
      exact applyWritesRev_disjoint bases bs rest hVal.2 hDisj.2

theorem applyWritesRev_getElem?_outside (bases : Nat → BitVec 64) (bs : List (BitVec 8)) {idx : Nat} :
    ∀ wlog : List WriteEntry, wlogValid bs.length wlog = true → wlogDisjoint idx 1 wlog = true →
      (applyWritesRev bases bs wlog)[idx]? = bs[idx]?
  | [], _, _ => rfl
  | e :: rest, hVal, hDisj => by
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      simp only [wlogDisjoint, List.all_cons, Bool.and_eq_true] at hDisj
      have hRestLen := applyWritesRev_length bases bs rest hVal.2
      have hD := (disjointRange_iff idx 1 e.off e.w.bytes).mp hDisj.1
      simp only [applyWritesRev]
      rw [updateBytes_getElem?_outside (by rw [Val.encodeLE_length, hRestLen]; exact hVal.1.1)
            (by rw [Val.encodeLE_length]; omega)]
      exact applyWritesRev_getElem?_outside bases bs rest hVal.2 hDisj.2

private theorem lookupWlog_sound (bases : Nat → BitVec 64) (bs : List (BitVec 8)) {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {wlog : List WriteEntry}, wlogValid bs.length wlog = true → lookupWlog off w wlog = some ev →
      off + w.bytes ≤ bs.length ∧ extValIsExact ev = true ∧
      Val.decodeLE w (((applyWritesRev bases bs wlog).drop off).take w.bytes) = ev.eval bases
  | [], _, h => by cases h
  | e :: rest, hVal, h => by
      simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      have hRestLen := applyWritesRev_length bases bs rest hVal.2
      simp only [lookupWlog] at h; split at h
      · rename_i hCond; simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨rfl, rfl⟩, hMW⟩; cases h
        refine ⟨hVal.1.1, hVal.1.2, ?_⟩; simp only [applyWritesRev]
        have hPLen : (Val.encodeLE e.w (e.sval.eval bases)).length = e.w.bytes := Val.encodeLE_length _ _
        rw [← hPLen, updateBytes_slice_eq (by rw [hPLen, hRestLen]; exact hVal.1.1)]
        exact Val.decodeLE_encodeLE e.w (extValMatchesWidth_ty hMW (ExtVal.matches_of_exact hVal.1.2))
      · split at h
        · rename_i _ hDisj
          have ⟨hLe, hEx, hDec⟩ := lookupWlog_sound bases bs hVal.2 h
          have hD := (disjointRange_iff off w.bytes e.off e.w.bytes).mp hDisj
          refine ⟨hLe, hEx, ?_⟩; simp only [applyWritesRev]
          rw [updateBytes_slice_disjoint (by rw [Val.encodeLE_length, hRestLen]; exact hVal.1.1)
                (by rw [Val.encodeLE_length]; omega)]
          exact hDec
        · cases h

@[expose] def stepLogOp (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal)
    (op : Op) (senv : List ExtVal) (wlog : List WriteEntry) : Option (List ExtVal × List WriteEntry) :=
  match op with
  | .pure p argVars =>
      match stepExtPure { ecfg with allowAny := false } symMap allocaMap p (argVars.map (extEnvGet senv)) with
      | some ev => if extValIsExact ev then some (ev :: senv, wlog) else none
      | none => none
  | .isaRaw id argVars =>
      (extractExtVals (argVars.map (extEnvGet senv))).bind fun vals =>
        (evalMlKemRaw id vals).map fun outs => (outs.reverse.map .val ++ senv, wlog)
  | .load w addrVar =>
      match extEnvGet senv addrVar with
      | .ptr 0 off =>
          match lookupWlog off w wlog with
          | some ev => some (ev :: senv, wlog)
          | none =>
              if wlogDisjoint off w.bytes wlog then
                (rd 0 w off).bind fun ev => if extValIsExact ev then some (ev :: senv, wlog) else none
              else none
      | .ptr bi off =>
          (rd bi w off).bind fun ev => if extValIsExact ev then some (ev :: senv, wlog) else none
      | _ => none
  | .store w addrVar valVar =>
      match extEnvGet senv addrVar with
      | .ptr 0 off =>
          let sv := extEnvGet senv valVar
          if Nat.ble (off + w.bytes) stackLen && extValIsExact sv then
            some (senv, { off := off, w := w, sval := sv } :: wlog)
          else none
      | _ => none
  | _ => none

@[expose] def stepLogOps (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    List Op → List ExtVal → List WriteEntry → Option (List ExtVal × List WriteEntry)
  | [], senv, wlog => some (senv, wlog)
  | op :: rest, senv, wlog =>
      (stepLogOp ecfg stackLen symMap allocaMap rd op senv wlog).bind fun (senv', wlog') =>
        stepLogOps ecfg stackLen symMap allocaMap rd rest senv' wlog'

@[expose] def strictWlog {β : Type} (wlog : List WriteEntry) (k : List WriteEntry → β) : β :=
  match wlog with
  | [] => k []
  | ⟨off, w, sv⟩ :: rest => strictExtVal sv fun sv' => k (⟨off, w, sv'⟩ :: rest)

theorem strictWlog_eq {β : Type} (wlog : List WriteEntry) (k : List WriteEntry → β) :
    strictWlog wlog k = k wlog := by
  cases wlog with
  | nil => rfl
  | cons e rest => cases e with | mk off w sv => exact strictExtVal_eq sv (fun sv' => k (⟨off, w, sv'⟩ :: rest))

@[expose] def stepLogOpsFast (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal) :
    List Op → List ExtVal → List WriteEntry → Option (List ExtVal × List WriteEntry)
  | [], senv, wlog => some (senv, wlog)
  | op :: rest, senv, wlog =>
      match stepLogOp ecfg stackLen symMap allocaMap rd op senv wlog with
      | none => none
      | some (senv', wlog') =>
          strictExtHead senv' fun senv'' => strictWlog wlog' fun wlog'' =>
            stepLogOpsFast ecfg stackLen symMap allocaMap rd rest senv'' wlog''

theorem stepLogOpsFast_eq (ecfg : ExtCfg) (stackLen : Nat)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (rd : Nat → MemW → Nat → Option ExtVal)
    (ops : List Op) (senv : List ExtVal) (wlog : List WriteEntry) :
    stepLogOpsFast ecfg stackLen symMap allocaMap rd ops senv wlog =
      stepLogOps ecfg stackLen symMap allocaMap rd ops senv wlog := by
  induction ops generalizing senv wlog with
  | nil => rfl
  | cons op rest ih =>
      dsimp only [stepLogOpsFast, stepLogOps]
      cases stepLogOp ecfg stackLen symMap allocaMap rd op senv wlog with
      | none => rfl
      | some p => simp only [Option.bind, strictExtHead_eq, strictWlog_eq]; exact ih p.1 p.2

section WriteLogMaster

variable {ecfg : ExtCfg} {bases : Nat → BitVec 64} {stackLen : Nat}
  {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
  {rd : Nat → MemW → Nat → Option ExtVal} {stack0 : List (BitVec 8)} {mTail : BufMem}

theorem bufFuncMReaches_of_stepLogOpsFast {α : Type}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {ops : List Op} {rest : List PromotedOp} {senv senv' : List ExtVal} {wlog wlog' : List WriteEntry}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hLen0 : stack0.length = stackLen) (hBnd0 : stackLen ≤ 2 ^ 64)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev →
      off + w.bytes ≤ stackLen ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev →
      ∃ c, mTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases))
    (hEx : extEnvAllExact senv = true) (hVal0 : wlogValid stackLen wlog = true)
    (hStep : stepLogOpsFast ecfg stackLen symMap allocaMap rd ops senv wlog = some (senv', wlog'))
    (hCont : wlogValid stackLen wlog' = true →
      BufFuncMReaches (.init (bases 0) .full (applyWritesRev bases stack0 wlog') :: mTail)
        (evalPromotedOps symAddr ab tls rest (senv'.map (ExtVal.eval bases)) regs k) Q arm64BufRawSem) :
    BufFuncMReaches (.init (bases 0) .full (applyWritesRev bases stack0 wlog) :: mTail)
      (evalPromotedOps symAddr ab tls (ops.map .orig ++ rest) (senv.map (ExtVal.eval bases)) regs k)
      Q arm64BufRawSem := by
  rw [stepLogOpsFast_eq] at hStep
  induction ops generalizing senv wlog with
  | nil => cases hStep; exact hCont hVal0
  | cons op tail ih =>
      simp only [stepLogOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨senv1, wlog1⟩, h1, hTail⟩
      have hEnvM : ExtEnvMatches bases senv (senv.map (ExtVal.eval bases)) := extEnvMatches_map_eval hEx
      have hLenCur : (applyWritesRev bases stack0 wlog).length = stackLen :=
        (applyWritesRev_length bases stack0 wlog (hLen0.symm ▸ hVal0)).trans hLen0
      simp only [List.map_cons, List.cons_append]
      cases op with
      | pure p argVars =>
          dsimp only [stepLogOp] at h1
          cases hP : stepExtPure { ecfg with allowAny := false } symMap allocaMap p (argVars.map (extEnvGet senv)) with
          | none => rw [hP] at h1; cases h1
          | some ev =>
              rw [hP] at h1; cases hEvEx : extValIsExact ev <;> simp only [hEvEx, ↓reduceIte] at h1
              · cases h1
              · cases h1
                have hEvM := stepExtPure_sound (ecfg := { ecfg with allowAny := false }) (tls := tls)
                  hAlign hSym hAlloca (extEnvGetList_matches hEnvM argVars) hP
                dsimp only [evalPromotedOps]; rw [ExtVal.eq_eval_of_matches hEvEx hEvM]
                exact ih (by simp [extEnvAllExact, hEvEx, hEx]) hVal0 hTail
      | isaRaw id argVars =>
          simp only [stepLogOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
          rcases h1 with ⟨vals, hExV, outs, hRaw, hEq⟩; cases hEq
          have hEqArgs := extractExtVals_sound (extEnvGetList_matches hEnvM argVars) hExV
          have ⟨_, _, _, hTab, hDet⟩ := evalMlKemRaw_sound id vals outs hRaw
          simp only [evalPromotedOps, hEqArgs]
          refine BufFuncMReaches.isaRaw_det (raw := arm64BufRawSem) hTab
            (fun outs' ⟨c, hRel⟩ => hDet c outs' hRel) ?_
          have hMap : outs.reverse ++ senv.map (ExtVal.eval bases) =
              (outs.reverse.map ExtVal.val ++ senv).map (ExtVal.eval bases) := by
            rw [List.map_append, map_eval_map_val]
          rw [hMap]; exact ih (extEnvAllExact_map_val_append hEx) hVal0 hTail
      | load w addrVar =>
          dsimp only [stepLogOp] at h1
          cases hA : extEnvGet senv addrVar with
          | ptr bi off =>
              simp only [hA] at h1
              have hAM := extEnvGet_matches hEnvM addrVar; rw [hA] at hAM; dsimp only [ExtVal.Matches] at hAM
              cases bi with
              | zero =>
                  cases hLk : lookupWlog off w wlog with
                  | some ev =>
                      simp only [hLk] at h1; cases h1
                      have ⟨hOff, hEvEx, hDec⟩ := lookupWlog_sound bases stack0 (hLen0.symm ▸ hVal0) hLk
                      simp only [evalPromotedOps, hAM, Val.as64]
                      refine BufFuncMReaches.load_at (idx := 0) (v := ev.eval bases) rfl ?_ ?_
                      · rw [BufCell.read_init_at (bases 0) .full (applyWritesRev bases stack0 wlog) off w
                            (by omega) (by omega), hDec]
                      · exact ih (by simp [extEnvAllExact, hEvEx, hEx]) hVal0 hTail
                  | none =>
                      simp only [hLk] at h1
                      cases hDisj : wlogDisjoint off w.bytes wlog <;> simp only [hDisj, ↓reduceIte] at h1
                      · cases h1
                      · cases hR : rd 0 w off with
                        | none => simp only [hR, Option.bind_none] at h1; cases h1
                        | some ev =>
                            simp only [hR, Option.bind_some] at h1
                            cases hEvEx : extValIsExact ev <;> simp only [hEvEx, ↓reduceIte] at h1
                            · cases h1
                            · cases h1
                              have ⟨hOff, hDec⟩ := hRd0 w off ev hR
                              simp only [evalPromotedOps, hAM, Val.as64]
                              refine BufFuncMReaches.load_at (idx := 0) (v := ev.eval bases) rfl ?_ ?_
                              · rw [BufCell.read_init_at (bases 0) .full (applyWritesRev bases stack0 wlog) off w
                                    (by omega) (by omega),
                                  applyWritesRev_disjoint bases stack0 wlog (hLen0.symm ▸ hVal0) hDisj, hDec]
                              · exact ih (by simp [extEnvAllExact, hEvEx, hEx]) hVal0 hTail
              | succ bi' =>
                  cases hR : rd (bi' + 1) w off with
                  | none => simp only [hR, Option.bind_none] at h1; cases h1
                  | some ev =>
                      simp only [hR, Option.bind_some] at h1
                      cases hEvEx : extValIsExact ev <;> simp only [hEvEx, ↓reduceIte] at h1
                      · cases h1
                      · cases h1
                        obtain ⟨c, hAt, hRdC⟩ := hRdTail bi' w off ev hR
                        simp only [evalPromotedOps, hAM, Val.as64]
                        refine BufFuncMReaches.load_at (idx := bi' + 1) (v := ev.eval bases) hAt hRdC ?_
                        exact ih (by simp [extEnvAllExact, hEvEx, hEx]) hVal0 hTail
          | _ => simp only [hA] at h1; cases h1
      | store w addrVar valVar =>
          dsimp only [stepLogOp] at h1
          cases hA : extEnvGet senv addrVar with
          | ptr bi off =>
              simp only [hA] at h1
              cases bi with
              | zero =>
                  cases hC : (Nat.ble (off + w.bytes) stackLen && extValIsExact (extEnvGet senv valVar)) <;>
                    simp only [hC, ↓reduceIte] at h1
                  · cases h1
                  · cases h1
                    simp only [Bool.and_eq_true, Nat.ble_eq] at hC
                    have hAM := extEnvGet_matches hEnvM addrVar; rw [hA] at hAM; dsimp only [ExtVal.Matches] at hAM
                    have hValEq := ExtVal.eq_eval_of_matches hC.2 (extEnvGet_matches hEnvM valVar)
                    simp only [evalPromotedOps, hAM, Val.as64, hValEq]
                    refine BufFuncMReaches.store_at (idx := 0)
                      (cs' := [.init (bases 0) .full (applyWritesRev bases stack0
                        ({ off := off, w := w, sval := extEnvGet senv valVar } :: wlog))]) rfl ?_ ?_
                    · simpa [applyWritesRev] using BufCell.write_init_at (bases 0)
                        (applyWritesRev bases stack0 wlog) off w ((extEnvGet senv valVar).eval bases)
                        (by omega) (by omega)
                    · exact ih hEx (by
                        simp only [wlogValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq]
                        exact ⟨⟨hC.1, hC.2⟩, hVal0⟩) hTail
              | succ _ => cases h1
          | _ => simp only [hA] at h1; cases h1
      | _ => cases h1

theorem arm64WpFuncM_of_stepLogOpsFast {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List ExtVal} {wlog' : List WriteEntry}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hLen0 : stack0.length = stackLen) (hBnd0 : stackLen ≤ 2 ^ 64)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev →
      off + w.bytes ≤ stackLen ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev →
      ∃ c, mTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases))
    (hEx : extEnvAllExact senv = true)
    (hStep : stepLogOpsFast ecfg stackLen symMap allocaMap rd ops senv [] = some (senv', wlog'))
    (hCont : wlogValid stackLen wlog' = true →
      (ptsTo (bases 0) .full (applyWritesRev bases stack0 wlog') ∗ interpBufMem arm64V4Arch.logic mTail ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (ExtVal.eval bases)) regs k)) :
    (ptsTo (bases 0) .full stack0 ∗ interpBufMem arm64V4Arch.logic mTail ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (ExtVal.eval bases)) regs k) := by
  rw [evalPromotedOps_append_bind]; dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail]
  have hReach : BufFuncMReaches (.init (bases 0) .full stack0 :: mTail)
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map PromotedOp.orig) (senv.map (ExtVal.eval bases)) regs (fun e r => .ret (e, r)))
      (fun p m' => p = (senv'.map (ExtVal.eval bases), regs) ∧
        m' = .init (bases 0) .full (applyWritesRev bases stack0 wlog') :: mTail ∧
        wlogValid stackLen wlog' = true) arm64BufRawSem := by
    rw [show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
    exact bufFuncMReaches_of_stepLogOpsFast hAlign hLen0 hBnd0 hSym hAlloca hRd0 hRdTail hEx
      (by simp [wlogValid]) hStep fun hV => .ret ⟨rfl, rfl, hV⟩
  refine Entails.trans ?_ (wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) (F := F) hReach
    (fun p m' ⟨hP, hM', hV⟩ => by
      subst hP hM'; refine Entails.trans ?_ (hCont hV)
      simp only [interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]; sep_perm))
  simp only [interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]; sep_perm

theorem wpOps_of_stepLogOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {F : SepProp} {ops rest : List Op} {senv senv' : List ExtVal} {wlog' : List WriteEntry}
    {k : List Val → SepProp}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hLen0 : stack0.length = stackLen) (hBnd0 : stackLen ≤ 2 ^ 64)
    (hSym : ∀ s addend ev, symMap s addend = some ev →
      ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)))
    (hAlloca : ∀ slot off ev, allocaMap slot off = some ev →
      ev.Matches bases (.int .w64 (ab slot + BitVec.ofInt 64 off)))
    (hRd0 : ∀ w off ev, rd 0 w off = some ev →
      off + w.bytes ≤ stackLen ∧ Val.decodeLE w ((stack0.drop off).take w.bytes) = ev.eval bases)
    (hRdTail : ∀ bi w off ev, rd (bi + 1) w off = some ev →
      ∃ c, mTail[bi]? = some c ∧ c.read (bases (bi + 1) + BitVec.ofNat 64 off) w = some (ev.eval bases))
    (hEx : extEnvAllExact senv = true)
    (hStep : stepLogOpsFast ecfg stackLen symMap allocaMap rd ops senv [] = some (senv', wlog'))
    (hCont : wlogValid stackLen wlog' = true →
      (ptsTo (bases 0) .full (applyWritesRev bases stack0 wlog') ∗ interpBufMem arm64V4Arch.logic mTail ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (senv'.map (ExtVal.eval bases)) k) :
    (ptsTo (bases 0) .full stack0 ∗ interpBufMem arm64V4Arch.logic mTail ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (ops ++ rest) (senv.map (ExtVal.eval bases)) k := by
  rw [ProofLib.V4.wpOps_append arm64V4Arch .erased envCtx cfg ab onExit ops rest]
  have hReach : BufFuncMReaches (.init (bases 0) .full stack0 :: mTail)
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map PromotedOp.orig) (senv.map (ExtVal.eval bases)) [] (fun e _ => .ret e))
      (fun e' m' => e' = senv'.map (ExtVal.eval bases) ∧
        m' = .init (bases 0) .full (applyWritesRev bases stack0 wlog') :: mTail ∧
        wlogValid stackLen wlog' = true) arm64BufRawSem := by
    rw [show ops.map PromotedOp.orig = ops.map PromotedOp.orig ++ [] from (List.append_nil _).symm]
    exact bufFuncMReaches_of_stepLogOpsFast hAlign hLen0 hBnd0 hSym hAlloca hRd0 hRdTail hEx
      (by simp [wlogValid]) hStep fun hV => .ret ⟨rfl, rfl, hV⟩
  have hWp := wpOps_of_bufFuncMReaches (onExit := onExit) (F := F)
    (k := fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) hReach
    (fun e' m' ⟨hE', hM', hV⟩ => by
      subst hE' hM'; refine Entails.trans ?_ (hCont hV)
      simp only [interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]; sep_perm)
  refine Entails.trans ?_ hWp
  simp only [interpBufMem, interpBufCell, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]; sep_perm

end WriteLogMaster

end

end LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
