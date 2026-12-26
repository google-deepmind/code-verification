/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Defs
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove
public import VerifiedLibraries.CxxAbi.Proofs.Iface

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.InvFrame
import VerifiedLibraries.Libcxx.Generated.SplitBufPtrEmplaceFrontDecomp

/-!
# LLVM 22 `libc++` `std::__1::__split_buffer<T*>::emplace_front` Proofs

Placement-generic ProofLib V5 Tier 0 (`MidProg`) proofs for `splitBufPtrEmplaceFrontCanonAtom`
(`276` B / `69` insns, `isSplitBufPtrEmplaceFrontAtom`) covering all three execution paths:
1. Fast path (`0 < frontSpare`): `libcxx_splitBufPtr_emplace_front_fast_{fnSpecAt,abi_ok}`
   (`stackNeed := 80`, zero callee and zero veneer hypotheses).
2. In-place shift-right (`frontSpare = 0`, `blocks.length < mapCap`) via `memmoveInBufSpec`:
   `libcxx_splitBufPtr_emplace_front_noRealloc_{fnSpecAt,abi_ok}` (`stackNeed := 80 + memmoveStack`,
   `memmove` only, zero `_Znwm`/`_ZdlPvm` hypotheses).
3. Reallocation (`frontSpare = 0`, `blocks.length = mapCap`) via `dequeNewSpec`, inline 8-byte
   copy loop, and `dequeDeleteSizedSpec`:
   `libcxx_splitBufPtr_emplace_front_{fnSpecAt,abi_ok}` and turnkey `CxxAbiIface` specialization
   `libcxx_splitBufPtr_emplace_front_cxxAbi_{fnSpecAt,abi_ok}`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Deque

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx
open VerifiedLibraries.Libcxx.Generated.SplitBufPtrEmplaceFrontDecomp

/-! ## 1. Pure Arithmetic & Bitvector Helpers -/

private theorem bv64_add_ofNat_eq_left_iff (base : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    (base + BitVec.ofNat 64 n = base) ↔ n = 0 := by
  constructor
  · intro h
    have h0 : BitVec.ofNat 64 n = 0#64 := by bv_omega
    have hNat := congrArg BitVec.toNat h0
    simpa [Nat.mod_eq_of_lt hn] using hNat
  · intro h; subst h; simp

private theorem bv64_sub_add_cancel (a b c : BitVec 64) :
    (a + b) - (a + c) = b - c := by bv_omega

private theorem bv64_add_mul8_sub8 (base : BitVec 64) {n : Nat} (hpos : 0 < n) :
    base + BitVec.ofNat 64 (8 * n) + 0xfffffffffffffff8#64 =
      base + BitVec.ofNat 64 (8 * (n - 1)) := by
  have h1 : BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 (8 * (n - 1)) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hmul : 8 * n = 8 * (n - 1) + 8 := by omega
    rw [hmul, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64)]
  rw [h1, BitVec.add_assoc, BitVec.add_assoc]
  congr 1; bv_omega

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem bv64_sshiftRight3_mul8 {n : Nat} (hn : n < 2 ^ 59) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 3 = BitVec.ofNat 64 n := by
  have hmsb : (BitVec.ofNat 64 (8 * n)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem bv64_sshiftRight2_mul8 {n : Nat} (hn : n < 2 ^ 59) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 2 = BitVec.ofNat 64 (2 * n) := by
  have hmsb : (BitVec.ofNat 64 (8 * n)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]
  omega

private theorem bv64_shift_half_ceil {n : Nat} (hn : n < 2 ^ 59) :
    let x := BitVec.ofNat 64 n + 1#64
    (x + (x >>> 63)) >>> 1 = BitVec.ofNat 64 ((n + 1) / 2) := by
  intro x
  have hx : x = BitVec.ofNat 64 (n + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [x, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hshr : x >>> 63 = 0#64 := by
    rw [hx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)]
    omega
  rw [hshr, BitVec.add_zero, hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (n + 1) / 2 < 2 ^ 64)]
  omega

private theorem bv64_lsl3_ofNat {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
  omega

private theorem bv64_lsl1_ofNat {n : Nat} (hn : n < 2 ^ 62) :
    BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]
  omega

private theorem bv64_lsr61_eq_zero {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n >>> 61 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  omega

private theorem bv64_and_neg8_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff8#64).toNat = x.toNat - x.toNat % 8 := by
  have hmask : ∀ i : Fin 64, (0xfffffffffffffff8#64 : BitVec 64)[i.val] = decide (3 ≤ i.val) := by
    decide
  have h1 : x &&& 0xfffffffffffffff8#64 = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
    rw [hmask ⟨i, hi⟩]
    by_cases hlt : i < 3
    · have hnot : ¬ (3 ≤ i) := by omega
      simp [hlt, hnot]
    · have hge : 3 ≤ i := by omega
      have hsub : 3 + (i - 3) = i := by omega
      rw [hsub, BitVec.getLsbD_eq_getElem hi]
      simp [hlt, hge]
  rw [h1]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  omega

private theorem bv64_initFront_bytes {m : Nat} (hm : m < 2 ^ 60) :
    (BitVec.ofNat 64 (2 * m) + 6#64) &&& 0xfffffffffffffff8#64 =
      BitVec.ofNat 64 (8 * ((m + 3) / 4)) := by
  have hadd : BitVec.ofNat 64 (2 * m) + 6#64 = BitVec.ofNat 64 (2 * m + 6) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hadd]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and_neg8_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * m + 6 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * ((m + 3) / 4) < 2 ^ 64)]
  omega

private theorem splitBufGrowCap_bounds {mapCap : Nat} (hlt : mapCap < 2 ^ 59) :
    let m' := splitBufGrowCap mapCap
    0 < m' ∧ m' < 2 ^ 60 ∧ 0 < (m' + 3) / 4 ∧ (m' + 3) / 4 + mapCap ≤ m' := by
  unfold splitBufGrowCap; split <;> omega

private theorem flatMap_leBytes64_len (xs : List (BitVec 64)) :
    (xs.flatMap AsmCore.leBytes64).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, leBytes64_len]
      omega

private theorem splitBufEmplaceFrontNextFront_bounds {mapCap frontSpare numBlocks : Nat}
    (hfb : frontSpare + numBlocks ≤ mapCap) :
    splitBufEmplaceFrontNextFront mapCap frontSpare numBlocks + (numBlocks + 1) ≤
      splitBufEmplaceFrontNextCap mapCap numBlocks := by
  unfold splitBufEmplaceFrontNextFront splitBufEmplaceFrontNextCap splitBufGrowCap
  split
  · have hlt : numBlocks < mapCap := by omega
    simp only [hlt, ↓reduceIte]; omega
  · split
    · omega
    · split <;> omega

/-! ## 2. Live-Veneer Bridge & Fast-Path Veneer-Folding Placement Transport -/

private theorem splitBufPtrEmplaceFrontCanonAtom_relocs :
    splitBufPtrEmplaceFrontCanonAtom.relocs =
      [ ⟨0x64, .call26, .sym "memmove" false, 0⟩,
        ⟨0x94, .call26, .sym "_Znwm" false, 0⟩,
        ⟨0xe4, .call26, .sym "_ZdlPvm" false, 0⟩,
        ⟨0x110, .call26, .sym dequeThrowBadArrayNewLengthSym true, 0⟩ ] := by decide

private theorem splitBufPtrEmplaceFrontCanonAtom_id :
    splitBufPtrEmplaceFrontCanonAtom.id = canonSplitBufPtrEmplaceFrontId := rfl

private theorem not_isLiveAtomOffset_0x110 :
    ¬ isLiveAtomOffset splitBufPtrEmplaceFront_hints 0x110 := by
  rintro ⟨b, hb, hdead, hlo, hhi⟩
  have hchk : splitBufPtrEmplaceFront_hints.blocks.all
      (fun blk => blk.dead || decide (0x110 < blk.off) || decide (blk.off + blk.insnsLen * 4 ≤ 0x110)) = true := by
    decide
  have h1 := List.all_eq_true.mp hchk b hb
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · rw [hdead] at h1; cases h1
  · omega
  · omega

private theorem atomLiveVeneersLoaded_of_splitBufPtrEmplaceFrontLiveVeneersLoaded
    (pl' : LinkPlacement) :
    SplitBufPtrEmplaceFrontLiveVeneersLoaded splitBufPtrEmplaceFrontCanonAtom pl' ⊢
      AtomLiveVeneersLoaded splitBufPtrEmplaceFrontCanonAtom splitBufPtrEmplaceFront_hints pl' := by
  unfold AtomLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := _)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hlive, hven⟩ => ?_
  have hr : r.offset = 0x64 ∨ r.offset = 0x94 ∨ r.offset = 0xe4 ∨ r.offset = 0x110 := by
    have hchk : splitBufPtrEmplaceFrontCanonAtom.relocs.all
        (fun x => x.offset == 0x64 || x.offset == 0x94 || x.offset == 0xe4 || x.offset == 0x110) = true := by
      decide
    have h1 := List.all_eq_true.mp hchk r hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))
  rcases hr with hoff | hoff | hoff | hoff
  · exact SplitBufPtrEmplaceFrontLiveVeneersLoaded.get hmem hkind (Or.inl hoff) hven
  · exact SplitBufPtrEmplaceFrontLiveVeneersLoaded.get hmem hkind (Or.inr (Or.inl hoff)) hven
  · exact SplitBufPtrEmplaceFrontLiveVeneersLoaded.get hmem hkind (Or.inr (Or.inr hoff)) hven
  · exfalso; rw [hoff] at hlive; exact not_isLiveAtomOffset_0x110 hlive

/-- Fold every veneer on `canonSplitBufPtrEmplaceFrontId` into the corresponding canonical callee
    symbol address and clear `veneerAt` on the canonical atom. Because all 4 relocations are
    `.call26` with distinct symbols and zero relaxable pairs, `CodeAtomLoaded` is preserved
    identically while `AtomLiveVeneersLoaded` holds unconditionally from `emp`. -/
private def plFoldVeneers (pl' : LinkPlacement) : LinkPlacement :=
  { pl' with
    veneerAt := fun id off =>
      if id == canonSplitBufPtrEmplaceFrontId then none else pl'.veneerAt id off
    symAddr := fun s =>
      if s == "memmove" then
        (pl'.veneerAt canonSplitBufPtrEmplaceFrontId 0x64).getD (pl'.symAddr "memmove")
      else if s == "_Znwm" then
        (pl'.veneerAt canonSplitBufPtrEmplaceFrontId 0x94).getD (pl'.symAddr "_Znwm")
      else if s == "_ZdlPvm" then
        (pl'.veneerAt canonSplitBufPtrEmplaceFrontId 0xe4).getD (pl'.symAddr "_ZdlPvm")
      else if s == dequeThrowBadArrayNewLengthSym then
        (pl'.veneerAt canonSplitBufPtrEmplaceFrontId 0x110).getD
          (pl'.symAddr dequeThrowBadArrayNewLengthSym)
      else pl'.symAddr s }

private theorem codeAtomRealizesWords_foldVeneers (pl' : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords splitBufPtrEmplaceFrontCanonAtom pl' base n off atomRest sliceRest =
        codeAtomRealizesWords splitBufPtrEmplaceFrontCanonAtom (plFoldVeneers pl') base n off
          atomRest sliceRest := by
  intro n
  have hSingle : ∀ (pc : BitVec 64) (off : Nat) (w0 wElf0 : BitVec 32) (r : RelocSite),
      r ∈ splitBufPtrEmplaceFrontCanonAtom.relocs → r.offset = off →
      singleRelocRealizesWord splitBufPtrEmplaceFrontCanonAtom.id pl' pc off w0 wElf0 r =
        singleRelocRealizesWord splitBufPtrEmplaceFrontCanonAtom.id (plFoldVeneers pl') pc off w0 wElf0 r := by
    intro pc off w0 wElf0 r hr hoff
    rw [splitBufPtrEmplaceFrontCanonAtom_relocs] at hr
    rw [splitBufPtrEmplaceFrontCanonAtom_id]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      · subst hoff
        simp [singleRelocRealizesWord, plFoldVeneers, dequeThrowBadArrayNewLengthSym,
          LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
  have hNoAdrp : ∀ off, relaxableAdrpAddAt splitBufPtrEmplaceFrontCanonAtom off = none := by
    intro off; unfold relaxableAdrpAddAt
    cases h : relocSiteAt splitBufPtrEmplaceFrontCanonAtom.relocs off with
    | none => rfl
    | some r =>
      have hmem := (relocSiteAt_some h).1
      rw [splitBufPtrEmplaceFrontCanonAtom_relocs] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> rfl
  have hNoGot : ∀ off, relaxableGotPairAt splitBufPtrEmplaceFrontCanonAtom off = none := by
    intro off; unfold relaxableGotPairAt
    cases h : relocSiteAt splitBufPtrEmplaceFrontCanonAtom.relocs off with
    | none => rfl
    | some r =>
      have hmem := (relocSiteAt_some h).1
      rw [splitBufPtrEmplaceFrontCanonAtom_relocs] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> rfl
  have hNoTls : ∀ off, relaxableTlsIePairAt splitBufPtrEmplaceFrontCanonAtom off = none := by
    intro off; unfold relaxableTlsIePairAt
    cases h : relocSiteAt splitBufPtrEmplaceFrontCanonAtom.relocs off with
    | none => rfl
    | some r =>
      have hmem := (relocSiteAt_some h).1
      rw [splitBufPtrEmplaceFrontCanonAtom_relocs] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> rfl
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro off atomRest sliceRest
      simp only [codeAtomRealizesWords]
      cases hr : relocSiteAt splitBufPtrEmplaceFrontCanonAtom.relocs off with
      | none => rfl
      | some r =>
        obtain ⟨hmem, hoff⟩ := relocSiteAt_some hr
        exact hSingle _ off _ _ r hmem hoff
    | succ k' =>
      intro off atomRest sliceRest
      simp only [codeAtomRealizesWords, hNoAdrp, hNoGot, hNoTls]
      congr 1
      · cases hr : relocSiteAt splitBufPtrEmplaceFrontCanonAtom.relocs off with
        | none => rfl
        | some r =>
          obtain ⟨hmem, hoff⟩ := relocSiteAt_some hr
          exact hSingle _ off _ _ r hmem hoff
      · exact ih (off + 4) (atomRest.drop 4) (sliceRest.drop 4)

private theorem codeAtomLoaded_plFoldVeneers (pl' : LinkPlacement) :
    CodeAtomLoaded splitBufPtrEmplaceFrontCanonAtom pl' ⊢
      CodeAtomLoaded splitBufPtrEmplaceFrontCanonAtom (plFoldVeneers pl') := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  have haddr : (plFoldVeneers pl').atomAddr splitBufPtrEmplaceFrontCanonAtom.id =
      pl'.atomAddr splitBufPtrEmplaceFrontCanonAtom.id := rfl
  have hreal' : codeAtomRealizesSlice splitBufPtrEmplaceFrontCanonAtom (plFoldVeneers pl') slice = true := by
    dsimp only [codeAtomRealizesSlice] at hreal ⊢
    rw [haddr, ← codeAtomRealizesWords_foldVeneers]
    exact hreal
  rw [haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal' Entails.rfl)
    (sepExists_intro (fun s =>
      ⌜codeAtomRealizesSlice splitBufPtrEmplaceFrontCanonAtom (plFoldVeneers pl') s = true⌝ ∗
        codeAt (pl'.atomAddr splitBufPtrEmplaceFrontCanonAtom.id) s) slice)

/-! ## 3. V5 Tier-0 (`MidProg`) Core Proofs (Epilogue, Copy Loop, & 3 Execution Paths) -/

private def frontProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := splitBufPtrEmplaceFront_l2, cc := 0 }

private theorem front_cc0 :
    splitBufPtrEmplaceFront_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem front_cc1 :
    splitBufPtrEmplaceFront_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem front_cc2 :
    splitBufPtrEmplaceFront_ccTable.lookup 2 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem front_cc3 :
    splitBufPtrEmplaceFront_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem front_cc_eq :
    splitBufPtrEmplaceFront_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem front_frame_eq :
    splitBufPtrEmplaceFront_hints.frameSize = 80 := by decide

private def memmoveV4Spec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
          ⌜dst = base + BitVec.ofNat 64 dstOff ∧
            src = base + BitVec.ofNat 64 srcOff ∧
            dstOff + n.toNat ≤ bufBs.length ∧
            srcOff + n.toNat ≤ bufBs.length ∧
            n.toNat < 2 ^ 63 ∧
            base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
          ptsTo base .full bufBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, _, n], [r0] =>
          ptsTo base .full
            (AtomSep.Pure.writeSlice bufBs dstOff
              (AtomSep.Pure.readSlice bufBs srcOff n.toNat)) ∗
          ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def dequeNewV4Spec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (sz : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => match xs with
      | [a0] => ⌜a0 = BitVec.ofNat 64 sz⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ptr] =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat + sz ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr sz ∗
          block ptr sz ∗
          allocPost
      | _ => ⌜False⌝)

private def dequeDeleteSizedV4Spec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (sz : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun xs => match xs with
      | [a0, a1] =>
          ⌜a0 = ptr ∧ a1 = BitVec.ofNat 64 sz ∧ ptr ≠ 0#64⌝ ∗
          ptsToUninit ptr sz ∗
          block ptr sz ∗
          allocPre
      | _ => ⌜False⌝)
    (fun _ _ => allocPost)

/-- Shared epilogue (`+0xec`, block `10`): loads `newBlk` from `[valPtr]`, stores it into the
    uninitialized front slot `mapFirst + 8 * (midFront - 1)`, updates `sbPtr->__begin_`, and packs
    `CxxSplitBufferAt`. -/
private theorem wp_epilogue {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst sbPtr valPtr oldBeginVal : BitVec 64) (mapCap midFront : Nat)
    (blocks : List (BitVec 64)) (dqVal : Dfrac) (newBlk : BitVec 64) (R : SepProp)
    (hPos : 0 < midFront)
    (hsb : sbPtr ≠ 0#64 ∧ sbPtr.toNat % 8 = 0 ∧ sbPtr.toNat + 32 ≤ 2 ^ 64)
    (post : List Val → SepProp)
    (hPost : (CxxSplitBufferAt block sbPtr mapFirst mapCap (midFront - 1) (newBlk :: blocks) ∗
      ptsToU64 valPtr dqVal newBlk ∗ R) ⊢ post []) :
    (ptsToU64 sbPtr .full mapFirst ∗
     ptsToU64 (sbPtr + 8#64) .full oldBeginVal ∗
     ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (midFront + blocks.length))) ∗
     ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
     (|==> CxxSplitBufferPtrsAt block mapFirst mapCap midFront blocks) ∗
     ptsToU64 valPtr dqVal newBlk ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } splitBufPtrEmplaceFront_l2 ab post post (fun o _ => onExit o)
        10 [.int .w64 sbPtr, .int .w64 valPtr, .int .w64 (mapFirst + BitVec.ofNat 64 (8 * midFront))] := by
  have hPush := cxxSplitBufferPtrsAt_push_front_block (block := block) (mapFirst := mapFirst)
    (mapCap := mapCap) (frontSpare := midFront) (blocks := blocks) hPos
  prog_enter
  -- Block 10 starts with `ldr x8, [x20]`, whose `wpOps` absorbs `|==>` via `ElimBupd`.
  refine Entails.trans (by sep_perm : _ ⊢
    (|==> CxxSplitBufferPtrsAt block mapFirst mapCap midFront blocks) ∗
    (ptsToU64 sbPtr .full mapFirst ∗
     ptsToU64 (sbPtr + 8#64) .full oldBeginVal ∗
     ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (midFront + blocks.length))) ∗
     ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
     ptsToU64 valPtr dqVal newBlk ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_mono hPush)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_)
    (instElimBupdWpOpsLoad (progArch arm64V4Arch .erased frontProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o)) ext { tlsBase := 0#64 } ab (fun o _ => onExit o) _ _ _ _ _).elim_bupd
  prog_steps_block
  rw [bv64_add_mul8_sub8 mapFirst hPos]
  have hEndEq : midFront - 1 + (newBlk :: blocks).length = midFront + blocks.length := by
    simp only [List.length_cons]; omega
  change (ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * (midFront - 1))) ∗
    ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (midFront - 1))) .full newBlk ∗
    (∀ₛ x, ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (midFront - 1))) .full x -∗
      CxxSplitBufferPtrsAt block mapFirst mapCap (midFront - 1) (x :: blocks)) ∗
    ptsToU64 sbPtr .full mapFirst ∗
    ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (midFront + blocks.length))) ∗
    ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
    ptsToU64 valPtr dqVal newBlk ∗ R) ⊢ post []
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (midFront - 1))) .full newBlk ∗
      (∀ₛ x, ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (midFront - 1))) .full x -∗
        CxxSplitBufferPtrsAt block mapFirst mapCap (midFront - 1) (x :: blocks))) ∗
     (ptsToU64 sbPtr .full mapFirst ∗
      ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * (midFront - 1))) ∗
      ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (midFront + blocks.length))) ∗
      ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
      ptsToU64 valPtr dqVal newBlk ∗ R))) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (sepConj_mono_right _ (sepForall_elim _ newBlk)) (sepImp_mp_symm _ _))) ?_
  refine Entails.trans ?_ hPost
  unfold CxxSplitBufferAt
  rw [hEndEq]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 sbPtr .full mapFirst ∗
     ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * (midFront - 1))) ∗
     ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (midFront + blocks.length))) ∗
     ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
     CxxSplitBufferPtrsAt block mapFirst mapCap (midFront - 1) (newBlk :: blocks)) ∗
    ptsToU64 valPtr dqVal newBlk ∗ R) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left hsb Entails.rfl)

/-- Inline 8-byte pointer copy loop (`+0xc0..+0xcc`, block `7` → block `8`). -/
private theorem wp_copy_loop {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 : BitVec 64)
    (rest : List (BitVec 64)) (dst src : BitVec 64) (F : SepProp)
    (hNonEmpty : rest ≠ []) (hLenLt : rest.length < 2 ^ 60)
    (hCont : (ptsTo src .full (rest.flatMap leBytes64) ∗
              ptsTo dst .full (rest.flatMap leBytes64) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } splitBufPtrEmplaceFront_l2 ab post post (fun o _ => onExit o)
        8 [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4,
           .int .w64 a5, .int .w64 a6, .int .w64 a7, .int .w64 a8]) :
    (ptsTo src .full (rest.flatMap leBytes64) ∗
     ptsToUninit dst (8 * rest.length) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } splitBufPtrEmplaceFront_l2 ab post post (fun o _ => onExit o)
        7 [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4,
           .int .w64 a5, .int .w64 a6, .int .w64 a7, .int .w64 a8,
           .int .w64 (BitVec.ofNat 64 (8 * rest.length)), .int .w64 dst, .int .w64 src] := by
  induction rest generalizing dst src F with
  | nil => exact absurd rfl hNonEmpty
  | cons b tail ih =>
      simp only [List.length_cons] at hLenLt ⊢
      have hSrcSplit : ptsTo src .full ((b :: tail).flatMap leBytes64) =
          (ptsToU64 src .full b ∗ ptsTo (src + 8#64) .full (tail.flatMap leBytes64)) := by
        simp only [List.flatMap_cons]
        have h := ptsTo_append (addr := src) (dq := .full)
          (bs1 := leBytes64 b) (bs2 := tail.flatMap leBytes64)
          (by rw [leBytes64_len, flatMap_leBytes64_len]; omega)
        rw [leBytes64_len] at h; exact h
      have hDstSplit : ptsToUninit dst (8 * (tail.length + 1)) =
          (ptsToUninit dst 8 ∗ ptsToUninit (dst + 8#64) (8 * tail.length)) := by
        have h := AtomSep.ptsToUninit_split dst 8 (8 * tail.length) (by omega)
        have hsum : 8 + 8 * tail.length = 8 * (tail.length + 1) := by omega
        rw [hsum] at h; exact h
      have hSub : BitVec.ofNat 64 (8 * (tail.length + 1)) - 8#64 =
          BitVec.ofNat 64 (8 * tail.length) := by
        have := bv64_ofNat_sub (a := 8 * (tail.length + 1)) (b := 8) (by omega) (by omega)
        rw [show 8 * (tail.length + 1) - 8 = 8 * tail.length by omega] at this
        exact this
      rw [hSrcSplit, hDstSplit]
      prog_steps_block
      rw [hSub]
      cases tail with
      | nil =>
          simp only [List.length_nil, Nat.mul_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            ptsToUninit_zero]
          refine Entails.trans ?_ hCont
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ptsTo_nil, sepConj_emp]
          change (ptsToU64 dst .full b ∗ ptsToU64 src .full b ∗ emp ∗ F) ⊢ _
          sep_perm
      | cons b' tail' =>
          have hLenLt' : (b' :: tail').length < 2 ^ 60 := by omega
          have hNe8 : BitVec.ofNat 64 (8 * (tail'.length + 1 + 1)) ≠ 8#64 := by
            intro h8
            have hNat := congrArg BitVec.toNat h8
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by simp only [List.length_cons] at hLenLt'; omega : 8 * (tail'.length + 1 + 1) < 2 ^ 64)] at hNat
            omega
          simp only [List.length_cons]
          rw [bne_iff_ne.mpr hNe8]
          simp only [↓reduceIte]
          change (ptsToU64 dst .full b ∗
            (ptsToU64 src .full b ∗ ptsTo (src + 8#64) .full ((b' :: tail').flatMap leBytes64)) ∗
            ptsToUninit (dst + 8#64) (8 * (b' :: tail').length) ∗ F) ⊢ _
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo (src + 8#64) .full ((b' :: tail').flatMap leBytes64) ∗
            ptsToUninit (dst + 8#64) (8 * (b' :: tail').length) ∗
            (ptsToU64 src .full b ∗ ptsToU64 dst .full b ∗ F)) ?_
          have hStep := ih (dst + 8#64) (src + 8#64) (ptsToU64 src .full b ∗ ptsToU64 dst .full b ∗ F)
            (List.cons_ne_nil _ _) hLenLt' ?_
          · simpa only [List.length_cons] using hStep
          · refine Entails.trans ?_ hCont
            have hDstJoin : ptsTo dst .full ((b :: b' :: tail').flatMap leBytes64) =
                (ptsToU64 dst .full b ∗ ptsTo (dst + 8#64) .full ((b' :: tail').flatMap leBytes64)) := by
              simp only [List.flatMap_cons]
              have h := ptsTo_append (addr := dst) (dq := .full)
                (bs1 := leBytes64 b) (bs2 := leBytes64 b' ++ tail'.flatMap leBytes64)
                (by rw [leBytes64_len, List.length_append, leBytes64_len, flatMap_leBytes64_len]
                    simp only [List.length_cons] at hLenLt'; omega)
              rw [leBytes64_len] at h; exact h
            rw [hSrcSplit, hDstJoin]
            sep_perm

/-- Path 1 (`0 < frontSpare`): direct prepend with zero callees and zero arithmetic overflow risk. -/
private theorem wp_fast_path {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst sbPtr valPtr : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (R : SepProp) (post : List Val → SepProp)
    (hpos : 0 < frontSpare)
    (hPost : (CxxSplitBufferAt block sbPtr mapFirst mapCap (frontSpare - 1) (newBlk :: blocks) ∗
      ptsToU64 valPtr dqVal newBlk ∗ R) ⊢ post []) :
    (CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
      ptsToU64 valPtr dqVal newBlk ∗ R) ⊢
      wpProgCall arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        3 0 [.int .w64 sbPtr, .int .w64 valPtr] post := by
  unfold CxxSplitBufferAt
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hsb => ?_
  by_cases hcap0 : mapCap = 0
  · subst hcap0
    have hZero : CxxSplitBufferPtrsAt block mapFirst 0 frontSpare blocks ⊢ ⌜frontSpare = 0⌝ := by
      unfold CxxSplitBufferPtrsAt; simp only [↓reduceIte]
      exact pure_elim fun ⟨_, hf0, _⟩ => pure_intro hf0
    refine Entails.trans (by sep_perm : _ ⊢
      CxxSplitBufferPtrsAt block mapFirst 0 frontSpare blocks ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hZero) ?_
    exact pure_sepConj_elim_left fun hf0 => by omega
  · have hPtrsPure : CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
        ⌜mapFirst ≠ 0#64 ∧ frontSpare + blocks.length ≤ mapCap ∧
          mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗
        CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks := by
      unfold CxxSplitBufferPtrsAt; simp only [hcap0, ↓reduceIte]
      refine pure_sepConj_elim_left fun hp =>
        pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)
    refine Entails.trans (by sep_perm : _ ⊢
      CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ∗
      (ptsToU64 sbPtr .full mapFirst ∗
       ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
       ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
       ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
       ptsToU64 valPtr dqVal newBlk ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ hPtrsPure) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hmNe, hfb, hmBnd⟩ => ?_
    have h8fLt : 8 * frontSpare < 2 ^ 64 := by
      have : mapFirst.toNat ≠ 0 := fun h0 => hmNe (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    have hNe : mapFirst + BitVec.ofNat 64 (8 * frontSpare) ≠ mapFirst := by
      intro heq
      have := (bv64_add_ofNat_eq_left_iff mapFirst h8fLt).mp heq
      omega
    prog_inline
    intro ab _
    prog_steps_block
    have hBeqFalse : ((mapFirst + BitVec.ofNat 64 (8 * frontSpare)) == mapFirst) = false :=
      beq_false_of_ne hNe
    simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    refine Entails.trans ?_ (wp_epilogue ext ab block mapFirst sbPtr valPtr
      (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) mapCap frontSpare blocks dqVal newBlk R
      hpos hsb post hPost)
    refine Entails.trans (by sep_perm : _ ⊢
      CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_intro _)) ?_
    sep_perm

/-- Path 2 (`frontSpare = 0`, `blocks.length < mapCap`): in-place right shift via `memmove`
    followed by epilogue prepend. -/
private theorem wp_shift_right_path {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst sbPtr valPtr : BitVec 64) (mapCap : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (R : SepProp) (post : List Val → SepProp)
    (hLt : blocks.length < mapCap) (hCapLt : mapCap < 2 ^ 59)
    (hMemCall : ∀ (bufBs : List (BitVec 8)),
      ext.calls 0 1 (memmoveV4Spec mapFirst bufBs (8 * ((mapCap - blocks.length + 1) / 2)) 0))
    (hPost : (CxxSplitBufferAt block sbPtr mapFirst mapCap
        ((mapCap - blocks.length + 1) / 2 - 1) (newBlk :: blocks) ∗
      ptsToU64 valPtr dqVal newBlk ∗ R) ⊢ post []) :
    (CxxSplitBufferAt block sbPtr mapFirst mapCap 0 blocks ∗
      ptsToU64 valPtr dqVal newBlk ∗ R) ⊢
      wpProgCall arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        3 0 [.int .w64 sbPtr, .int .w64 valPtr] post := by
  unfold CxxSplitBufferAt
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hsb => ?_
  let shift := (mapCap - blocks.length + 1) / 2
  have hShiftPos : 0 < shift := by dsimp only [shift]; omega
  have hShiftLe : 0 + blocks.length + shift ≤ mapCap := by dsimp only [shift]; omega
  have hShift := cxxSplitBufferPtrsAt_shift_right (block := block) (mapFirst := mapFirst)
    (mapCap := mapCap) (frontSpare := 0) (shift := shift) (blocks := blocks) hShiftPos hShiftLe
  refine Entails.trans (by sep_perm : _ ⊢
    CxxSplitBufferPtrsAt block mapFirst mapCap 0 blocks ∗
    (ptsToU64 sbPtr .full mapFirst ∗
     ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * 0)) ∗
     ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (0 + blocks.length))) ∗
     ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
     ptsToU64 valPtr dqVal newBlk ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ hShift) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hmNe, _, hmBnd⟩ => ?_
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
  prog_inline
  intro ab _
  prog_steps_block
  simp only [beq_self_eq_true, ↓reduceIte]
  prog_steps_block
  have hCapNeEnd : mapFirst + BitVec.ofNat 64 (8 * mapCap) ≠ mapFirst + BitVec.ofNat 64 (8 * blocks.length) := by
    intro heq
    have hdiff : BitVec.ofNat 64 (8 * (mapCap - blocks.length)) = 0#64 := by
      have h1 : (mapFirst + BitVec.ofNat 64 (8 * mapCap)) - (mapFirst + BitVec.ofNat 64 (8 * blocks.length)) = 0#64 := by
        rw [heq]; bv_omega
      rw [bv64_sub_add_cancel, bv64_ofNat_sub (by omega) (by omega),
        show 8 * mapCap - 8 * blocks.length = 8 * (mapCap - blocks.length) by omega] at h1
      exact h1
    have hNat := congrArg BitVec.toNat hdiff
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (mapCap - blocks.length) < 2 ^ 64)] at hNat
    omega
  have hBeqFalse : ((mapFirst + BitVec.ofNat 64 (8 * mapCap)) ==
      (mapFirst + BitVec.ofNat 64 (8 * blocks.length))) = false := beq_false_of_ne hCapNeEnd
  simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hDiffCap : mapFirst + BitVec.ofNat 64 (8 * mapCap) -
      (mapFirst + BitVec.ofNat 64 (8 * blocks.length)) =
      BitVec.ofNat 64 (8 * (mapCap - blocks.length)) := by
    rw [bv64_sub_add_cancel, bv64_ofNat_sub (by omega) (by omega)]
    congr 1; omega
  have hDiffLen : mapFirst + BitVec.ofNat 64 (8 * blocks.length) - mapFirst =
      BitVec.ofNat 64 (8 * blocks.length) := by bv_omega
  have hShiftAsr : (BitVec.ofNat 64 (8 * (mapCap - blocks.length))).sshiftRight 3 =
      BitVec.ofNat 64 (mapCap - blocks.length) :=
    bv64_sshiftRight3_mul8 (by omega)
  have hShiftCalc :
      (BitVec.ofNat 64 (mapCap - blocks.length) + 1#64 +
        (BitVec.ofNat 64 (mapCap - blocks.length) + 1#64) >>> 63) >>> 1 =
      BitVec.ofNat 64 shift :=
    bv64_shift_half_ceil (by omega)
  have hShiftLsl : BitVec.ofNat 64 shift <<< 3 = BitVec.ofNat 64 (8 * shift) :=
    bv64_lsl3_ofNat (by dsimp only [shift]; omega)
  have hNewEnd : mapFirst + BitVec.ofNat 64 (8 * blocks.length) + BitVec.ofNat 64 (8 * shift) =
      mapFirst + BitVec.ofNat 64 (8 * (blocks.length + shift)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hNewBegin : mapFirst + BitVec.ofNat 64 (8 * (blocks.length + shift)) -
      BitVec.ofNat 64 (8 * blocks.length) = mapFirst + BitVec.ofNat 64 (8 * shift) := by
    rw [← hNewEnd]; bv_omega
  rw [hDiffCap, hDiffLen, hShiftAsr, hShiftCalc, hShiftLsl, hNewEnd, hNewBegin]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * blocks.length)) (8 * shift) ∗
    (ptsTo mapFirst .full (blocks.flatMap leBytes64) ∗
     (∀ₛ pad : List (BitVec 8), ⌜pad.length = 8 * shift⌝ -∗
       ptsTo mapFirst .full
         (AtomSep.Pure.writeSlice (blocks.flatMap leBytes64 ++ pad) (8 * shift)
           (AtomSep.Pure.readSlice (blocks.flatMap leBytes64 ++ pad) 0 (8 * blocks.length))) -∗
       |==> CxxSplitBufferPtrsAt block mapFirst mapCap shift blocks) ∗
     ptsToU64 sbPtr .full mapFirst ∗
     ptsToU64 (sbPtr + 8#64) .full mapFirst ∗
     ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * blocks.length)) ∗
     ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
     ptsToU64 valPtr dqVal newBlk ∗ R)) ?_
  prog_materialize (mapFirst + BitVec.ofNat 64 (8 * blocks.length))
  intro pad hPadLen
  have hFlatLen : (blocks.flatMap leBytes64).length = 8 * blocks.length := flatMap_leBytes64_len blocks
  have hJoin : ptsTo mapFirst .full (blocks.flatMap leBytes64 ++ pad) =
      (ptsTo mapFirst .full (blocks.flatMap leBytes64) ∗
       ptsTo (mapFirst + BitVec.ofNat 64 (8 * blocks.length)) .full pad) := by
    have h := ptsTo_append (addr := mapFirst) (dq := .full)
      (bs1 := blocks.flatMap leBytes64) (bs2 := pad) (by rw [hFlatLen, hPadLen]; omega)
    rw [hFlatLen] at h; exact h
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo mapFirst .full (blocks.flatMap leBytes64) ∗
     ptsTo (mapFirst + BitVec.ofNat 64 (8 * blocks.length)) .full pad) ∗ _) ?_
  rw [← hJoin]
  prog_ext_call! (hMemCall (blocks.flatMap leBytes64 ++ pad)) => r0
  · refine ⟨rfl, by simp, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hFlatLen, hPadLen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * blocks.length < 2 ^ 64)]; dsimp only [shift]; omega
    · rw [List.length_append, hFlatLen, hPadLen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * blocks.length < 2 ^ 64)]; dsimp only [shift]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * blocks.length < 2 ^ 64)]; omega
    · rw [List.length_append, hFlatLen, hPadLen]; dsimp only [shift]; omega
  have hLenToNat : (BitVec.ofNat 64 (8 * blocks.length)).toNat = 8 * blocks.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * blocks.length < 2 ^ 64)]
  rw [hLenToNat]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜r0 = mapFirst + BitVec.ofNat 64 (8 * shift)⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsTo mapFirst .full
        (AtomSep.Pure.writeSlice (blocks.flatMap leBytes64 ++ pad) (8 * shift)
          (AtomSep.Pure.readSlice (blocks.flatMap leBytes64 ++ pad) 0 (8 * blocks.length))) ∗
      (∀ₛ pad0 : List (BitVec 8), ⌜pad0.length = 8 * shift⌝ -∗
        ptsTo mapFirst .full
          (AtomSep.Pure.writeSlice (blocks.flatMap leBytes64 ++ pad0) (8 * shift)
            (AtomSep.Pure.readSlice (blocks.flatMap leBytes64 ++ pad0) 0 (8 * blocks.length))) -∗
        |==> CxxSplitBufferPtrsAt block mapFirst mapCap shift blocks)) ∗ _)) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (sepConj_mono_right _
      (Entails.trans (sepForall_elim _ pad)
        (Entails.trans (pure_sepConj_intro_left hPadLen Entails.rfl) (sepImp_mp_symm _ _))))
      (sepImp_mp_symm _ _))) ?_
  prog_steps_block
  have hComm : blocks.length + shift = shift + blocks.length := Nat.add_comm _ _
  refine Entails.trans ?_ (wp_epilogue ext ab block mapFirst sbPtr valPtr mapFirst mapCap shift
    blocks dqVal newBlk R hShiftPos hsb post hPost)
  change (ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (blocks.length + shift))) ∗ _) ⊢ _
  rw [hComm]
  sep_perm

/-- Path 3 (`frontSpare = 0`, `blocks.length = mapCap`): allocate `8 * splitBufGrowCap mapCap`,
    copy active pointers via inline loop (when `mapCap ≠ 0`), free old buffer (when `mapCap ≠ 0`),
    and finish epilogue. -/
private theorem wp_realloc_path {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (mapFirst sbPtr valPtr : BitVec 64) (mapCap : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (post : List Val → SepProp)
    (hEq : blocks.length = mapCap) (hCapLt : mapCap < 2 ^ 59)
    (hNewCall : ext.calls 1 2 (dequeNewV4Spec allocPre
      (if mapCap = 0 then allocPost else allocMid) block (8 * splitBufGrowCap mapCap)))
    (hDelCall : mapCap ≠ 0 → ext.calls 2 3
      (dequeDeleteSizedV4Spec allocMid allocPost block mapFirst (8 * mapCap)))
    (hPost : ∀ mapFirst' : BitVec 64,
      (CxxSplitBufferAt block sbPtr mapFirst' (splitBufGrowCap mapCap)
        ((splitBufGrowCap mapCap + 3) / 4 - 1) (newBlk :: blocks) ∗
      ptsToU64 valPtr dqVal newBlk ∗ allocPost) ⊢ post []) :
    (CxxSplitBufferAt block sbPtr mapFirst mapCap 0 blocks ∗
      ptsToU64 valPtr dqVal newBlk ∗ allocPre) ⊢
      wpProgCall arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        3 0 [.int .w64 sbPtr, .int .w64 valPtr] post := by
  unfold CxxSplitBufferAt
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hsb => ?_
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero, hEq]
  let mapCap' := splitBufGrowCap mapCap
  let initFront := (mapCap' + 3) / 4
  have ⟨hCap'Pos, hCap'Lt, hInitPos, hInitLe⟩ := splitBufGrowCap_bounds hCapLt
  have hDiffCap : mapFirst + BitVec.ofNat 64 (8 * mapCap) - mapFirst =
      BitVec.ofNat 64 (8 * mapCap) := by bv_omega
  have hGrowExpr :
      (if (mapFirst + BitVec.ofNat 64 (8 * mapCap) != mapFirst) = true then
          (mapFirst + BitVec.ofNat 64 (8 * mapCap) - mapFirst).sshiftRight 2
        else 1#64) = BitVec.ofNat 64 mapCap' := by
    rw [hDiffCap, bv64_sshiftRight2_mul8 hCapLt]
    by_cases h0 : mapCap = 0
    · subst h0; simp [mapCap', splitBufGrowCap]
    · have hne : mapFirst + BitVec.ofNat 64 (8 * mapCap) ≠ mapFirst := by
        intro heq
        have := (bv64_add_ofNat_eq_left_iff mapFirst (by omega : 8 * mapCap < 2 ^ 64)).mp heq
        omega
      have hneB : (mapFirst + BitVec.ofNat 64 (8 * mapCap) != mapFirst) = true := by
        simp [bne_iff_ne, hne]
      simp [hneB, mapCap', splitBufGrowCap, h0]
  have hLsrZero : BitVec.ofNat 64 mapCap' >>> 61 = 0#64 := bv64_lsr61_eq_zero (by omega)
  have hLsl3 : BitVec.ofNat 64 mapCap' <<< 3 = BitVec.ofNat 64 (8 * mapCap') :=
    bv64_lsl3_ofNat hCap'Lt
  have hLsl1 : BitVec.ofNat 64 mapCap' <<< 1 = BitVec.ofNat 64 (2 * mapCap') :=
    bv64_lsl1_ofNat (by omega)
  have hInitBytes : (BitVec.ofNat 64 (2 * mapCap') + 6#64) &&& 0xfffffffffffffff8#64 =
      BitVec.ofNat 64 (8 * initFront) := bv64_initFront_bytes hCap'Lt
  prog_inline
  intro ab _
  prog_steps_block
  simp only [beq_self_eq_true, ↓reduceIte]
  prog_steps_block
  simp only [beq_self_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hGrowExpr, hLsrZero]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hLsl3, hLsl1]
  prog_ext_call! hNewCall => newFirst
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hNewNe, hNewBnd⟩ => ?_
  prog_steps_block
  rw [hDiffCap, hInitBytes]
  by_cases h0 : mapCap = 0
  · subst h0
    simp only [Nat.mul_zero, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    have hZero : CxxSplitBufferPtrsAt block mapFirst 0 0 blocks ⊢
        ⌜mapFirst = 0#64 ∧ blocks = []⌝ := by
      unfold CxxSplitBufferPtrsAt; simp only [↓reduceIte]
      exact pure_elim fun ⟨hm0, _, hnil⟩ => pure_intro ⟨hm0, hnil⟩
    refine Entails.trans (by sep_perm : _ ⊢
      CxxSplitBufferPtrsAt block mapFirst 0 0 blocks ∗
      (ptsToUninit newFirst (8 * mapCap') ∗ block newFirst (8 * mapCap') ∗ allocPost ∗
       ptsToU64 sbPtr .full mapFirst ∗ ptsToU64 (sbPtr + 8#64) .full mapFirst ∗
       ptsToU64 (sbPtr + 16#64) .full mapFirst ∗ ptsToU64 (sbPtr + 24#64) .full mapFirst ∗
       ptsToU64 valPtr dqVal newBlk)) ?_
    refine Entails.trans (sepConj_mono_left _ hZero) ?_
    refine pure_sepConj_elim_left fun ⟨hm0, hnil⟩ => ?_
    subst hm0 hnil
    prog_steps_block
    have hFresh := cxxSplitBufferPtrsAt_fresh (block := block) (mapFirst := newFirst)
      (mapCap := mapCap') (frontSpare := initFront) (by omega) hNewNe (by omega) hNewBnd
    refine Entails.trans ?_ (wp_epilogue ext ab block newFirst sbPtr valPtr
      (newFirst + BitVec.ofNat 64 (8 * initFront)) mapCap' initFront [] dqVal newBlk allocPost
      hInitPos hsb post (hPost newFirst))
    simp only [List.length_nil, Nat.add_zero]
    change (ptsToU64 (sbPtr + 24#64) .full (newFirst + BitVec.ofNat 64 (8 * mapCap')) ∗
      ptsToU64 (sbPtr + 16#64) .full (newFirst + BitVec.ofNat 64 (8 * initFront)) ∗
      ptsToU64 (sbPtr + 8#64) .full (newFirst + BitVec.ofNat 64 (8 * initFront)) ∗
      ptsToU64 sbPtr .full newFirst ∗ _) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      (block newFirst (8 * mapCap') ∗ ptsToUninit newFirst (8 * mapCap')) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hFresh (bupd_intro _))) ?_
    sep_perm
  · have hNeEnd : mapFirst + BitVec.ofNat 64 (8 * mapCap) ≠ mapFirst := by
      intro heq
      have := (bv64_add_ofNat_eq_left_iff mapFirst (by omega : 8 * mapCap < 2 ^ 64)).mp heq
      omega
    have hBeqFalse : ((mapFirst + BitVec.ofNat 64 (8 * mapCap)) == mapFirst) = false :=
      beq_false_of_ne hNeEnd
    simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte, h0]
    prog_steps_block
    -- Unpack old `CxxSplitBufferPtrsAt` (when `frontSpare = 0`, `blocks.length = mapCap`, `mapCap ≠ 0`)
    have hOldUnpack : CxxSplitBufferPtrsAt block mapFirst mapCap 0 blocks ⊢
        ⌜mapFirst ≠ 0#64 ∧ mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗
        block mapFirst (8 * mapCap) ∗
        ptsTo mapFirst .full (blocks.flatMap leBytes64) := by
      unfold CxxSplitBufferPtrsAt
      have hSub0 : mapCap - 0 - blocks.length = 0 := by omega
      simp only [h0, ↓reduceIte, Nat.mul_zero, Nat.zero_add, BitVec.add_zero, hSub0,
        ptsToUninit_zero, emp_sepConj, sepConj_emp]
      refine pure_sepConj_elim_left fun ⟨hne, _, hbnd⟩ =>
        pure_sepConj_intro_left ⟨hne, hbnd⟩ Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      CxxSplitBufferPtrsAt block mapFirst mapCap 0 blocks ∗
      (ptsToUninit newFirst (8 * mapCap') ∗ block newFirst (8 * mapCap') ∗ allocMid ∗
       ptsToU64 sbPtr .full mapFirst ∗ ptsToU64 (sbPtr + 8#64) .full mapFirst ∗
       ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
       ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
       ptsToU64 valPtr dqVal newBlk)) ?_
    refine Entails.trans (sepConj_mono_left _ hOldUnpack) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hmNe, hmBnd⟩ => ?_
    -- Split newly allocated `ptsToUninit newFirst (8 * mapCap')` into prefix / copy-target / suffix
    have hSplitNew : ptsToUninit newFirst (8 * mapCap') =
        (ptsToUninit newFirst (8 * initFront) ∗
         ptsToUninit (newFirst + BitVec.ofNat 64 (8 * initFront)) (8 * mapCap) ∗
         ptsToUninit (newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap)))
           (8 * (mapCap' - initFront - mapCap))) := by
      have h := ptsToUninit_split_three (base := newFirst) (totalLen := 8 * mapCap')
        (off := 8 * initFront) (width := 8 * mapCap) (by omega) (by omega)
      have ha : 8 * initFront + 8 * mapCap = 8 * (initFront + mapCap) := by omega
      have hb : 8 * mapCap' - 8 * (initFront + mapCap) = 8 * (mapCap' - initFront - mapCap) := by omega
      rw [ha, hb] at h; exact h
    rw [hSplitNew]
    have hNonEmpty : blocks ≠ [] := fun hnil => by rw [hnil] at hEq; exact h0 hEq.symm
    have hNewEndEq : newFirst + BitVec.ofNat 64 (8 * initFront) + BitVec.ofNat 64 (8 * mapCap) =
        newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hNewEndEq]
    have hUninitLenEq : ptsToUninit (newFirst + BitVec.ofNat 64 (8 * initFront)) (8 * mapCap) =
        ptsToUninit (newFirst + BitVec.ofNat 64 (8 * initFront)) (8 * blocks.length) := by rw [hEq]
    rw [hUninitLenEq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo mapFirst .full (blocks.flatMap leBytes64) ∗
      ptsToUninit (newFirst + BitVec.ofNat 64 (8 * initFront)) (8 * blocks.length) ∗
      (block mapFirst (8 * mapCap) ∗
       ptsToUninit newFirst (8 * initFront) ∗
       ptsToUninit (newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap)))
         (8 * (mapCap' - initFront - mapCap)) ∗
       block newFirst (8 * mapCap') ∗ allocMid ∗
       ptsToU64 sbPtr .full mapFirst ∗ ptsToU64 (sbPtr + 8#64) .full mapFirst ∗
       ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
       ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
       ptsToU64 valPtr dqVal newBlk)) ?_
    have hBlkArgEq : BitVec.ofNat 64 (8 * mapCap) = BitVec.ofNat 64 (8 * blocks.length) := by rw [hEq]
    rw [hBlkArgEq]
    refine wp_copy_loop ext ab post newFirst sbPtr valPtr mapFirst mapFirst
      (newFirst + BitVec.ofNat 64 (8 * mapCap'))
      (newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap)))
      (newFirst + BitVec.ofNat 64 (8 * initFront))
      (BitVec.ofNat 64 (8 * blocks.length))
      blocks (newFirst + BitVec.ofNat 64 (8 * initFront)) mapFirst _
      hNonEmpty (by omega) ?_
    -- Block 8 (`0xd0`): store new 4 header pointers, `cbz mapFirst` (not taken), call `_ZdlPvm`
    prog_steps_block
    have hOldNeB : (mapFirst == 0#64) = false := beq_false_of_ne hmNe
    simp only [hOldNeB, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    -- Pack new `CxxSplitBufferPtrsAt` and reclaim old `mapFirst` buffer via `cxxSplitBufferPtrsAt_reclaim_full`
    have hNewPtrs : (block newFirst (8 * mapCap') ∗
        ptsToUninit newFirst (8 * initFront) ∗
        ptsTo (newFirst + BitVec.ofNat 64 (8 * initFront)) .full (blocks.flatMap leBytes64) ∗
        ptsToUninit (newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap)))
          (8 * (mapCap' - initFront - mapCap))) ⊢
        CxxSplitBufferPtrsAt block newFirst mapCap' initFront blocks := by
      unfold CxxSplitBufferPtrsAt
      have hCap'Ne : mapCap' ≠ 0 := by omega
      simp only [hCap'Ne, ↓reduceIte, hEq]
      exact pure_sepConj_intro_left ⟨hNewNe, by omega, hNewBnd⟩ Entails.rfl
    have hOldReclaim : (block mapFirst (8 * mapCap) ∗ ptsTo mapFirst .full (blocks.flatMap leBytes64)) ⊢
        |==> (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * mapCap)) := by
      refine Entails.trans ?_ (cxxSplitBufferPtrsAt_reclaim_full (block := block)
        (mapFirst := mapFirst) (mapCap := mapCap) (frontSpare := 0) (blocks := blocks) h0)
      unfold CxxSplitBufferPtrsAt
      have hSub0 : mapCap - 0 - blocks.length = 0 := by omega
      simp only [h0, ↓reduceIte, Nat.mul_zero, Nat.zero_add, BitVec.add_zero, hSub0,
        ptsToUninit_zero, emp_sepConj, sepConj_emp]
      exact pure_sepConj_intro_left ⟨hmNe, by omega, hmBnd⟩ Entails.rfl
    rw [← hBlkArgEq]
    refine Entails.trans (by sep_perm : _ ⊢
      (block mapFirst (8 * mapCap) ∗ ptsTo mapFirst .full (blocks.flatMap leBytes64)) ∗
      (block newFirst (8 * mapCap') ∗
       ptsToUninit newFirst (8 * initFront) ∗
       ptsTo (newFirst + BitVec.ofNat 64 (8 * initFront)) .full (blocks.flatMap leBytes64) ∗
       ptsToUninit (newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap)))
         (8 * (mapCap' - initFront - mapCap))) ∗
      (allocMid ∗
       ptsTo (sbPtr + 24#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (newFirst + BitVec.ofNat 64 (8 * mapCap')))) ∗
       ptsTo (sbPtr + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap))))) ∗
       ptsTo (sbPtr + 8#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (newFirst + BitVec.ofNat 64 (8 * initFront)))) ∗
       ptsTo sbPtr .full (Val.encodeLE MemW.w64 (Val.int W.w64 newFirst)) ∗
       ptsToU64 valPtr dqVal newBlk)) ?_
    refine wpProgOps_call_ext_bupd (A := arm64V4Arch)
      (hNone := rfl) (hExt := hDelCall h0)
      (F := CxxSplitBufferPtrsAt block newFirst mapCap' initFront blocks ∗
        ptsTo (sbPtr + 24#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (newFirst + BitVec.ofNat 64 (8 * mapCap')))) ∗
        ptsTo (sbPtr + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap))))) ∗
        ptsTo (sbPtr + 8#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (newFirst + BitVec.ofNat 64 (8 * initFront)))) ∗
        ptsTo sbPtr .full (Val.encodeLE MemW.w64 (Val.int W.w64 newFirst)) ∗
        ptsToU64 valPtr dqVal newBlk)
      ?_ ?_
    · change _ ⊢ |==> _
      refine Entails.trans (sepConj_mono hOldReclaim (sepConj_mono_left _ hNewPtrs)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      dsimp only [dequeDeleteSizedV4Spec, mkV4GprSpec, matchGprList, envGetList, envGet,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit mapFirst (8 * mapCap) ∗ block mapFirst (8 * mapCap) ∗ allocMid) ∗ _) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hmNe⟩ Entails.rfl)
    · intro rets
      change _ ⊢ _
      dsimp only [dequeDeleteSizedV4Spec, mkV4GprSpec, matchGprList, envGetList, envGet,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      cases rets with
      | nil =>
          prog_steps_block
          refine Entails.trans ?_ (wp_epilogue ext ab block newFirst sbPtr valPtr
            (newFirst + BitVec.ofNat 64 (8 * initFront)) mapCap' initFront blocks dqVal newBlk allocPost
            hInitPos hsb post (hPost newFirst))
          rw [hEq]
          refine Entails.trans (by sep_perm : _ ⊢
            CxxSplitBufferPtrsAt block newFirst mapCap' initFront blocks ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (bupd_intro _)) ?_
          dsimp only [matchGprList]
          change ((|==> CxxSplitBufferPtrsAt block newFirst mapCap' initFront blocks) ∗
            allocPost ∗
            ptsToU64 (sbPtr + 24#64) .full (newFirst + BitVec.ofNat 64 (8 * mapCap')) ∗
            ptsToU64 (sbPtr + 16#64) .full (newFirst + BitVec.ofNat 64 (8 * (initFront + mapCap))) ∗
            ptsToU64 (sbPtr + 8#64) .full (newFirst + BitVec.ofNat 64 (8 * initFront)) ∗
            ptsToU64 sbPtr .full newFirst ∗
            ptsToU64 valPtr dqVal newBlk) ⊢ _
          sep_perm
      | cons _ _ =>
          exact pure_sepConj_elim_left False.elim

/-! ## 4. Lowering Bridges & Public Exports -/

private theorem front_lower_liveVeneers {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {real : CodeAtom} {throwTarget : TargetRef}
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat) (stackOf : SymId → Nat)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl)
    (hLe0 : stackOf 0 ≤ maxCalleeStack)
    (hLe1 : stackOf 1 ≤ maxCalleeStack)
    (hLe2 : stackOf 2 ≤ maxCalleeStack)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
        (sp : V4CallSpec SepProp),
      splitBufPtrEmplaceFront_ccTable.lookup cId = some c →
      callConvToCallSig? c (stackOf s) .sysv = some sig' →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit
        (if s == 0 then pl.symAddr "memmove"
         else if s == 1 then pl.symAddr "_Znwm"
         else if s == 2 then pl.symAddr "_ZdlPvm"
         else pl.atomAddr real.id)
        (V4CallSpec.toCallSpec sig' sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 2 0 0 0 false) (80 + maxCalleeStack) .sysv splitBufPtrEmplaceFront_l2 := by
  let pl' := splitBufPtrPlacement pl canonSplitBufPtrEmplaceFrontId real.id throwTarget
  have hCode' : ctx ⊢ CodeAtomLoaded splitBufPtrEmplaceFrontCanonAtom pl' :=
    Entails.trans hCode (splitBufPtrEmplaceFront_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded splitBufPtrEmplaceFrontCanonAtom
      splitBufPtrEmplaceFront_hints pl' :=
    Entails.trans hVen (Entails.trans (splitBufPtrEmplaceFrontLiveVeneersLoaded_of_match hMatch)
      (atomLiveVeneersLoaded_of_splitBufPtrEmplaceFrontLiveVeneersLoaded pl'))
  have hStackLe : ∀ d ∈ splitBufPtrEmplaceFront_hints.callees, stackOf d.sym ≤ maxCalleeStack := by
    intro d hd
    have hchk : splitBufPtrEmplaceFront_hints.callees.all
        (fun x => x.sym == 0 || x.sym == 1 || x.sym == 2) = true := by decide
    have h1 := List.all_eq_true.mp hchk d hd
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (h1 | h1) | h1 <;> rw [h1] <;> assumption
  have hLo := (splitBufPtrEmplaceFront_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
    maxCalleeStack (fun d => stackOf d.sym) hCode' hVen' hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      have hchk : splitBufPtrEmplaceFront_hints.callees.all (fun x =>
          (x.sym == 0 && x.ccId == 1 && x.target == .sym "memmove" false && x.addend == 0 && x.flavor == .sysv) ||
          (x.sym == 1 && x.ccId == 2 && x.target == .sym "_Znwm" false && x.addend == 0 && x.flavor == .sysv) ||
          (x.sym == 2 && x.ccId == 3 && x.target == .sym "_ZdlPvm" false && x.addend == 0 && x.flavor == .sysv)) = true := by
        decide
      have h1 := List.all_eq_true.mp hchk desc hMem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with (⟨⟨⟨⟨hS, hC⟩, hT⟩, hA⟩, hF⟩ | ⟨⟨⟨⟨hS, hC⟩, hT⟩, hA⟩, hF⟩) | ⟨⟨⟨⟨hS, hC⟩, hT⟩, hA⟩, hF⟩
      · have hFl : desc.flavor = .sysv := by cases hf : desc.flavor <;> first | rfl | (rw [hf] at hF; cases hF)
        rw [hC] at hLk; rw [hS, hFl] at hSig; rw [hS, hC] at hCall; rw [hT, hA]
        refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        simpa [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSpec
      · have hFl : desc.flavor = .sysv := by cases hf : desc.flavor <;> first | rfl | (rw [hf] at hF; cases hF)
        rw [hC] at hLk; rw [hS, hFl] at hSig; rw [hS, hC] at hCall; rw [hT, hA]
        refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        simpa [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSpec
      · have hFl : desc.flavor = .sysv := by cases hf : desc.flavor <;> first | rfl | (rw [hf] at hF; cases hF)
        rw [hC] at hLk; rw [hS, hFl] at hSig; rw [hS, hC] at hCall; rw [hT, hA]
        refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        simpa [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSpec)).forget
  have hEntry : pl'.atomAddr splitBufPtrEmplaceFrontCanonAtom.id = pl.atomAddr real.id := by
    rw [splitBufPtrEmplaceFrontCanonAtom_id]; exact splitBufPtrPlacement_atomAddr ..
  simpa only [hEntry, front_cc_eq, front_frame_eq] using hLo

private theorem front_lower_noCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {real : CodeAtom} {throwTarget : TargetRef}
    (envCtx : Arm64EnvCtx)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hNoCalls : ∀ s cId sp, ¬ envCtx.calls s cId sp) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 2 0 0 0 false) 80 .sysv splitBufPtrEmplaceFront_l2 := by
  let pl' := plFoldVeneers (splitBufPtrPlacement pl canonSplitBufPtrEmplaceFrontId real.id throwTarget)
  have hCode' : ctx ⊢ CodeAtomLoaded splitBufPtrEmplaceFrontCanonAtom pl' :=
    Entails.trans hCode (Entails.trans (splitBufPtrEmplaceFront_atomCodeLoaded hMatch)
      (codeAtomLoaded_plFoldVeneers _))
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded splitBufPtrEmplaceFrontCanonAtom
      splitBufPtrEmplaceFront_hints pl' :=
    Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_noVeneers fun off => by
        simp [pl', plFoldVeneers, splitBufPtrEmplaceFrontCanonAtom_id])
  have hLo := (splitBufPtrEmplaceFront_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
    0 (fun _ => 0) hCode' hVen' (fun _ _ => Nat.le_refl _)
    (fun desc _ _ spec _ _ _ hCall => False.elim (hNoCalls desc.sym desc.ccId spec hCall))).forget
  have hEntry : pl'.atomAddr splitBufPtrEmplaceFrontCanonAtom.id = pl.atomAddr real.id := by
    change (splitBufPtrPlacement pl canonSplitBufPtrEmplaceFrontId real.id throwTarget).atomAddr
      canonSplitBufPtrEmplaceFrontId = pl.atomAddr real.id
    exact splitBufPtrPlacement_atomAddr ..
  simpa only [hEntry, front_cc_eq, front_frame_eq, Nat.add_zero] using hLo

private def frontSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64 :=
  fun s =>
    if s == 0 then pl.symAddr "memmove"
    else if s == 1 then pl.symAddr "_Znwm"
    else if s == 2 then pl.symAddr "_ZdlPvm"
    else entry

private theorem fnSpecAt_of_wp_helper {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {real : CodeAtom}
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (spec : CallSpec) (sn : Nat)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hSym : ext.symAddr 3 = pl.atomAddr real.id)
    (hCcTab : ext.callConvs = splitBufPtrEmplaceFront_ccTable)
    (hSigEq : spec.sig = CallSig.c 2 0 sn .sysv)
    (hStack : stackOf 3 ≤ sn)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 2 0 0 0 false) (stackOf 3) .sysv splitBufPtrEmplaceFront_l2)
    (hWp : ∀ args, (V4CallSpec.ofCallSpecExact 0 2 0 spec).pre args ⊢
      wpProgCall arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        3 0 args (fun rets => (V4CallSpec.ofCallSpecExact 0 2 0 spec).post args rets)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) spec := by
  rw [← hSym]
  exact fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := sn)
    (fn := splitBufPtrEmplaceFront_l2) (spec := spec)
    hExt (by rw [hCcTab]; exact front_cc0) hSigEq hStack hLower hWp

private theorem matchGpr0_post_eq (P : SepProp) :
    (fun rets => matchGprList 0 rets fun _ => P) =
      (fun rets => match rets with | [] => P | _ => ⌜False⌝) :=
  funext fun r => by cases r <;> rfl

private theorem cxxSplitBufferAt_extract_bound (block : BitVec 64 → Nat → SepProp)
    (sbPtr mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64)) :
    CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ⊢
      ⌜frontSpare + blocks.length ≤ mapCap⌝ ∗
      CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks := by
  unfold CxxSplitBufferAt CxxSplitBufferPtrsAt
  by_cases h0 : mapCap = 0
  · subst h0; simp only [↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜mapFirst = 0#64 ∧ frontSpare = 0 ∧ blocks = []⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hm0, hf0, hnil⟩ => ?_
    refine pure_sepConj_intro_left (by simp [hf0, hnil]) ?_
    refine Entails.trans (pure_sepConj_intro_left
      (⟨hm0, hf0, hnil⟩ : mapFirst = 0#64 ∧ frontSpare = 0 ∧ blocks = []) Entails.rfl) ?_
    sep_perm
  · simp only [h0, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜mapFirst ≠ 0#64 ∧ frontSpare + blocks.length ≤ mapCap ∧ mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hp =>
      pure_sepConj_intro_left hp.2.1
        (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm))

public section

/-! ### 4.1 Full 3-Path Theorems (`splitBufPtrEmplaceFrontSpec`) -/

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for LLVM 22 `libc++`
    `std::__1::__split_buffer<T*>::emplace_front` covering all 3 paths (fast prepend, in-place
    shift-right via `memmoveInBufSpec`, and reallocation via `dequeNewSpec` + copy loop +
    `dequeDeleteSizedSpec`). `hMemmove` is required only when `frontSpare = 0 ∧ blocks.length < mapCap`,
    and `hNew`/`hDel` only when `blocks.length = mapCap`. -/
theorem libcxx_splitBufPtr_emplace_front_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (memmoveStack newStack delStack : Nat)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl)
    (hNoAlloc : blocks.length < mapCap → (allocPre ⊢ allocPost))
    (hMemmove : frontSpare = 0 → blocks.length < mapCap →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (memmoveInBufSpec base bufBs dstOff srcOff))
    (hNew : blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre (if mapCap = 0 then allocPost else allocMid)
          block (8 * splitBufGrowCap mapCap) newStack))
    (hDel : blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid allocPost block mapFirst (8 * mapCap) delStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (splitBufPtrEmplaceFrontSpec block allocPre allocPost mapFirst mapCap frontSpare blocks
        dqVal newBlk memmoveStack newStack delStack) := by
  let entry := pl.atomAddr real.id
  let maxCallee := Nat.max memmoveStack (Nat.max newStack delStack)
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then memmoveStack
    else if s == 1 then newStack
    else if s == 2 then delStack
    else 80 + maxCallee
  let ext : Arm64EnvCtx :=
    { symAddr := frontSymAddr pl entry
      calls := fun s cId sp =>
        (s = 0 ∧ cId = 1 ∧ frontSpare = 0 ∧ blocks.length < mapCap ∧
          ∃ bufBs, sp = memmoveV4Spec mapFirst bufBs (8 * ((mapCap - blocks.length + 1) / 2)) 0) ∨
        (s = 1 ∧ cId = 2 ∧ blocks.length = mapCap ∧
          sp = dequeNewV4Spec allocPre (if mapCap = 0 then allocPost else allocMid)
            block (8 * splitBufGrowCap mapCap)) ∨
        (s = 2 ∧ cId = 3 ∧ blocks.length = mapCap ∧ mapCap ≠ 0 ∧
          sp = dequeDeleteSizedV4Spec allocMid allocPost block mapFirst (8 * mapCap))
      callsInd := fun _ _ _ => False
      callConvs := splitBufPtrEmplaceFront_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig' sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, hf0, hLt, bufBs, rfl⟩ |
      ⟨rfl, rfl, hEq, rfl⟩ | ⟨rfl, rfl, hEq, hNe0, rfl⟩
    · change splitBufPtrEmplaceFront_ccTable.lookup 1 = some c at hLk
      rw [front_cc1] at hLk; cases hLk
      have hSig1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) memmoveStack .sysv =
          some (.c 3 1 memmoveStack .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) memmoveStack .sysv = some sig' at hSig
      rw [hSig1] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 1)
        (stackNeed := memmoveStack) (Nat.zero_le _)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (hMemmove hf0 hLt mapFirst bufBs (8 * ((mapCap - blocks.length + 1) / 2)) 0)
    · change splitBufPtrEmplaceFront_ccTable.lookup 2 = some c at hLk
      rw [front_cc2] at hLk; cases hLk
      have hSig2 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) newStack .sysv =
          some (.c 1 1 newStack .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) newStack .sysv = some sig' at hSig
      rw [hSig2] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 1) (nRets := 1)
        (stackNeed := newStack) (Nat.le_refl _)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (hNew hEq)
    · change splitBufPtrEmplaceFront_ccTable.lookup 3 = some c at hLk
      rw [front_cc3] at hLk; cases hLk
      have hSig3 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) delStack .sysv =
          some (.c 2 0 delStack .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) delStack .sysv = some sig' at hSig
      rw [hSig3] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 2) (nRets := 0)
        (stackNeed := delStack) (Nat.le_refl _)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (hDel hEq hNe0)
  refine fnSpecAt_of_wp_helper ext stackOf _ (80 + maxCallee) hExt rfl rfl rfl (Nat.le_refl _)
    (fun envCtx _ _ _ hEnvCalls =>
      front_lower_liveVeneers envCtx maxCallee stackOf hMatch hCode hVen
        (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        hEnvCalls) ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, splitBufPtrEmplaceFrontSpec, CallSpec.fn2_void]
  refine matchGprList_elim 2 args _
    (fun a => wpProgCall arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
      3 0 a (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
        ∃ₛ mapFirst' : BitVec 64,
          ⌜splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length + (blocks.length + 1) ≤
            splitBufEmplaceFrontNextCap mapCap blocks.length ∧
            (blocks.length < mapCap → mapFirst' = mapFirst)⌝ ∗
          CxxSplitBufferAt block (CallSpec.a64 (xs.map AbiVal.gpr) 0) mapFirst'
            (splitBufEmplaceFrontNextCap mapCap blocks.length)
            (splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length) (newBlk :: blocks) ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 1) dqVal newBlk ∗ allocPost))
    fun vals hLen => ?_
  rcases vals with _ | ⟨sbPtr, _ | ⟨valPtr, _ | _⟩⟩ <;> try simp at hLen
  dsimp only [matchGprList, CallSpec.a64, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD, AbiVal.as64]
  rw [matchGpr0_post_eq]
  refine pure_sepConj_elim_left fun hCapLt => ?_
  refine Entails.trans (sepConj_mono_left _
    (cxxSplitBufferAt_extract_bound block sbPtr mapFirst mapCap frontSpare blocks)) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hfb => ?_
  have hPostBnd := splitBufEmplaceFrontNextFront_bounds hfb
  by_cases hPos : 0 < frontSpare
  · have hLt : blocks.length < mapCap := by omega
    refine wp_fast_path ext block mapFirst sbPtr valPtr mapCap frontSpare blocks dqVal newBlk
      allocPre _ hPos ?_
    have hCapEq : splitBufEmplaceFrontNextCap mapCap blocks.length = mapCap := by
      unfold splitBufEmplaceFrontNextCap; simp [hLt]
    have hFrontEq : splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length = frontSpare - 1 := by
      unfold splitBufEmplaceFrontNextFront; simp [hPos]
    rw [hCapEq, hFrontEq] at hPostBnd ⊢
    refine Entails.trans ?_ (sepExists_intro _ mapFirst)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (hNoAlloc hLt))) ?_
    exact pure_sepConj_intro_left ⟨hPostBnd, fun _ => rfl⟩ Entails.rfl
  · have hf0 : frontSpare = 0 := by omega
    subst hf0
    by_cases hLt : blocks.length < mapCap
    · refine wp_shift_right_path ext block mapFirst sbPtr valPtr mapCap blocks dqVal newBlk
        allocPre _ hLt hCapLt
        (fun bufBs => Or.inl ⟨rfl, rfl, rfl, hLt, bufBs, rfl⟩) ?_
      have hCapEq : splitBufEmplaceFrontNextCap mapCap blocks.length = mapCap := by
        unfold splitBufEmplaceFrontNextCap; simp [hLt]
      have hFrontEq : splitBufEmplaceFrontNextFront mapCap 0 blocks.length =
          (mapCap - blocks.length + 1) / 2 - 1 := by
        unfold splitBufEmplaceFrontNextFront; simp [hLt]
      rw [hCapEq, hFrontEq] at hPostBnd ⊢
      refine Entails.trans ?_ (sepExists_intro _ mapFirst)
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (hNoAlloc hLt))) ?_
      exact pure_sepConj_intro_left ⟨hPostBnd, fun _ => rfl⟩ Entails.rfl
    · have hEq : blocks.length = mapCap := by omega
      refine wp_realloc_path ext block allocPre allocMid allocPost mapFirst sbPtr valPtr mapCap
        blocks dqVal newBlk _ hEq hCapLt
        (Or.inr (Or.inl ⟨rfl, rfl, hEq, rfl⟩))
        (fun hNe0 => Or.inr (Or.inr ⟨rfl, rfl, hEq, hNe0, rfl⟩)) fun mapFirst' => ?_
      have hCapEq : splitBufEmplaceFrontNextCap mapCap blocks.length = splitBufGrowCap mapCap := by
        unfold splitBufEmplaceFrontNextCap; simp [hLt]
      have hFrontEq : splitBufEmplaceFrontNextFront mapCap 0 blocks.length =
          (splitBufGrowCap mapCap + 3) / 4 - 1 := by
        unfold splitBufEmplaceFrontNextFront; simp [hLt]
      rw [hCapEq, hFrontEq] at hPostBnd ⊢
      refine Entails.trans ?_ (sepExists_intro _ mapFirst')
      exact pure_sepConj_intro_left ⟨hPostBnd, fun h => absurd h hLt⟩ Entails.rfl

/-- Placement-generic `AbiCallOk` corollary of `libcxx_splitBufPtr_emplace_front_fnSpecAt`. -/
theorem libcxx_splitBufPtr_emplace_front_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (block : BitVec 64 → Nat → SepProp)
    (allocPre allocMid allocPost : SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (memmoveStack newStack delStack : Nat)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl)
    (hNoAlloc : blocks.length < mapCap → (allocPre ⊢ allocPost))
    (hMemmove : frontSpare = 0 → blocks.length < mapCap →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (memmoveInBufSpec base bufBs dstOff srcOff))
    (hNew : blocks.length = mapCap →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (dequeNewSpec allocPre (if mapCap = 0 then allocPost else allocMid)
          block (8 * splitBufGrowCap mapCap) newStack))
    (hDel : blocks.length = mapCap → mapCap ≠ 0 →
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (dequeDeleteSizedSpec allocMid allocPost block mapFirst (8 * mapCap) delStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (splitBufPtrEmplaceFrontSpec block allocPre allocPost mapFirst mapCap frontSpare blocks
        dqVal newBlk memmoveStack newStack delStack).toAbiSpec :=
  abiCallOk_of_fnSpecAt
    (libcxx_splitBufPtr_emplace_front_fnSpecAt block allocPre allocMid allocPost mapFirst mapCap
      frontSpare blocks dqVal newBlk memmoveStack newStack delStack
      hMatch hCode hVen hNoAlloc hMemmove hNew hDel)

/-! ### 4.2 Fast-Path Corollaries (0 Callees, 0 Veneers, `stackNeed := 80`) -/

/-- Lightweight fast-path `FnSpecAt` (`stackNeed := 80`, **zero** callee hypotheses and **zero**
    veneer hypotheses) for `std::__1::__split_buffer<T*>::emplace_front` when `0 < frontSpare`. -/
theorem libcxx_splitBufPtr_emplace_front_fast_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := splitBufPtrEmplaceFront_ccTable }
  have hLower := front_lower_noCalls (onExit := onExit) (pl := pl) (ctx := ctx) (real := real)
    (throwTarget := throwTarget) envCtx hMatch hCode (fun _ _ _ h => h)
  let cs := splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
  let v4Spec := V4CallSpec.ofCallSpecExact 0 2 0 cs
  have hSig : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false) 80 .sysv =
      some (CallSig.c 2 0 80 .sysv) := rfl
  have hFnV4 : ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (V4CallSpec.toCallSpec (CallSig.c 2 0 80 .sysv) v4Spec) := by
    refine fnSpecAt_of_abiLowerSoundTermNoTpidr hSig hLower fun args ab => ?_
    have hNoAlloc : allocaRes splitBufPtrEmplaceFront_l2.allocas ab = emp := rfl
    rw [hNoAlloc, sepConj_emp]
    dsimp only [v4Spec, cs, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      splitBufPtrEmplaceFrontFastSpec, CallSpec.fn2_void]
    refine matchGprList_elim 2 args _
      (fun a => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } splitBufPtrEmplaceFront_l2 ab
        (fun rets => |==> (emp ∗ matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
          CxxSplitBufferAt block (CallSpec.a64 (xs.map AbiVal.gpr) 0) mapFirst mapCap
            (frontSpare - 1) (newBlk :: blocks) ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 1) dqVal newBlk))
        (fun rets => |==> (emp ∗ matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
          CxxSplitBufferAt block (CallSpec.a64 (xs.map AbiVal.gpr) 0) mapFirst mapCap
            (frontSpare - 1) (newBlk :: blocks) ∗
          ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 1) dqVal newBlk))
        (fun out _ => onExit out) a)
      fun vals hLen => ?_
    rcases vals with _ | ⟨sbPtr, _ | ⟨valPtr, _ | _⟩⟩ <;> try simp at hLen
    dsimp only [matchGprList, CallSpec.a64, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD, AbiVal.as64]
    have hPostEq : (fun rets => |==> (emp ∗ matchGprList 0 rets fun _ =>
        CxxSplitBufferAt block sbPtr mapFirst mapCap (frontSpare - 1) (newBlk :: blocks) ∗
        ptsToU64 valPtr dqVal newBlk)) =
        (fun rets => |==> match rets with
          | [] => CxxSplitBufferAt block sbPtr mapFirst mapCap (frontSpare - 1) (newBlk :: blocks) ∗
                  ptsToU64 valPtr dqVal newBlk
          | _ => ⌜False⌝) := funext fun r => by cases r <;> simp [matchGprList]
    rw [hPostEq]
    refine pure_sepConj_elim_left fun hpos => ?_
    unfold CxxSplitBufferAt
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hsb => ?_
    by_cases hcap0 : mapCap = 0
    · subst hcap0
      have hZero : CxxSplitBufferPtrsAt block mapFirst 0 frontSpare blocks ⊢ ⌜frontSpare = 0⌝ := by
        unfold CxxSplitBufferPtrsAt; simp only [↓reduceIte]
        exact pure_elim fun ⟨_, hf0, _⟩ => pure_intro hf0
      refine Entails.trans (by sep_perm : _ ⊢
        CxxSplitBufferPtrsAt block mapFirst 0 frontSpare blocks ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hZero) ?_
      exact pure_sepConj_elim_left fun hf0 => by omega
    · have hPtrsPure : CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
          ⌜mapFirst ≠ 0#64 ∧ frontSpare + blocks.length ≤ mapCap ∧
            mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗
          CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks := by
        unfold CxxSplitBufferPtrsAt; simp only [hcap0, ↓reduceIte]
        refine pure_sepConj_elim_left fun hp =>
          pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)
      refine Entails.trans (by sep_perm : _ ⊢
        CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ∗
        (ptsToU64 sbPtr .full mapFirst ∗
         ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
         ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
         ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
         ptsToU64 valPtr dqVal newBlk)) ?_
      refine Entails.trans (sepConj_mono_left _ hPtrsPure) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hmNe, _, hmBnd⟩ => ?_
      have h8fLt : 8 * frontSpare < 2 ^ 64 := by
        have : mapFirst.toNat ≠ 0 := fun h0 => hmNe (BitVec.eq_of_toNat_eq (by simpa using h0))
        omega
      have hNe : mapFirst + BitVec.ofNat 64 (8 * frontSpare) ≠ mapFirst := by
        intro heq
        have := (bv64_add_ofNat_eq_left_iff mapFirst h8fLt).mp heq
        omega
      have hPush := cxxSplitBufferPtrsAt_push_front_block (block := block) (mapFirst := mapFirst)
        (mapCap := mapCap) (frontSpare := frontSpare) (blocks := blocks) hpos
      refine Entails.trans (sepConj_mono_left _ hPush) ?_
      prog_steps_block
      have hBeqFalse : ((mapFirst + BitVec.ofNat 64 (8 * frontSpare)) == mapFirst) = false :=
        beq_false_of_ne hNe
      simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      prog_steps_block
      rw [bv64_add_mul8_sub8 mapFirst hpos]
      dsimp only [emp_sepConj]
      have hEndEq : frontSpare - 1 + (newBlk :: blocks).length = frontSpare + blocks.length := by
        simp only [List.length_cons]; omega
      rw [hEndEq]
      change (ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) ∗
        ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full newBlk ∗
        (∀ₛ x, ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full x -∗
          CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - 1) (x :: blocks)) ∗
        ptsToU64 sbPtr .full mapFirst ∗
        ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
        ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
        ptsToU64 valPtr dqVal newBlk) ⊢ _
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full newBlk ∗
          (∀ₛ x, ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full x -∗
            CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - 1) (x :: blocks))) ∗
         (ptsToU64 sbPtr .full mapFirst ∗
          ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) ∗
          ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
          ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
          ptsToU64 valPtr dqVal newBlk))) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono_right _ (sepForall_elim _ newBlk)) (sepImp_mp_symm _ _))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 sbPtr .full mapFirst ∗
         ptsToU64 (sbPtr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) ∗
         ptsToU64 (sbPtr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
         ptsToU64 (sbPtr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
         CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - 1) (newBlk :: blocks)) ∗
        ptsToU64 valPtr dqVal newBlk) ?_
      exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hsb Entails.rfl))
        (bupd_intro _)
  have hOk := abiCallOk_of_fnSpecAt hFnV4
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun rb => ?_) (fun rb _ _ => ?_) hOk
  · dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, v4Spec, cs,
      V4CallSpec.ofCallSpecExact, mkV4GprSpec, splitBufPtrEmplaceFrontFastSpec, CallSpec.fn2_void,
      CallSig.readArgs, CallSig.c, RegLoc.gprs, List.map, RegLoc.read, AbiVal.as64,
      CallSpec.a64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      matchGprList]
    exact Entails.rfl
  · dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, v4Spec, cs,
      V4CallSpec.ofCallSpecExact, mkV4GprSpec, splitBufPtrEmplaceFrontFastSpec, CallSpec.fn2_void,
      CallSig.readArgs, CallSig.readRets, CallSig.c, RegLoc.gprs, List.map, RegLoc.read, AbiVal.as64,
      CallSpec.a64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      matchGprList]
    exact Entails.rfl

/-- Lightweight fast-path `AbiCallOk` (`stackNeed := 80`, zero callee and zero veneer hypotheses). -/
theorem libcxx_splitBufPtr_emplace_front_fast_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (splitBufPtrEmplaceFrontFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk).toAbiSpec :=
  abiCallOk_of_fnSpecAt
    (libcxx_splitBufPtr_emplace_front_fast_fnSpecAt block mapFirst mapCap frontSpare blocks
      dqVal newBlk hMatch hCode)

/-! ### 4.3 No-Reallocation Corollaries (`memmove` Only, 0 `_Znwm`/`_ZdlPvm`) -/

/-- Lightweight no-reallocation `FnSpecAt` (`stackNeed := 80 + memmoveStack`, `memmove` only,
    zero `_Znwm` and zero `_ZdlPvm` hypotheses) for `std::__1::__split_buffer<T*>::emplace_front`
    when `blocks.length < mapCap ∧ mapCap < 2 ^ 59`. -/
theorem libcxx_splitBufPtr_emplace_front_noRealloc_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (memmoveStack : Nat := 0)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl)
    (hMemmove : frontSpare = 0 → blocks.length < mapCap →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (memmoveInBufSpec base bufBs dstOff srcOff)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (splitBufPtrEmplaceFrontNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack) := by
  let entry := pl.atomAddr real.id
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then memmoveStack else if s == 3 then 80 + memmoveStack else 0
  let ext : Arm64EnvCtx :=
    { symAddr := frontSymAddr pl entry
      calls := fun s cId sp =>
        s = 0 ∧ cId = 1 ∧ frontSpare = 0 ∧ blocks.length < mapCap ∧
          ∃ bufBs, sp = memmoveV4Spec mapFirst bufBs (8 * ((mapCap - blocks.length + 1) / 2)) 0
      callsInd := fun _ _ _ => False
      callConvs := splitBufPtrEmplaceFront_ccTable }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig' sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, hf0, hLt, bufBs, rfl⟩
    change splitBufPtrEmplaceFront_ccTable.lookup 1 = some c at hLk
    rw [front_cc1] at hLk; cases hLk
    have hSig1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) memmoveStack .sysv =
        some (.c 3 1 memmoveStack .sysv) := rfl
    change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) memmoveStack .sysv = some sig' at hSig
    rw [hSig1] at hSig; cases hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 1)
      (stackNeed := memmoveStack) (Nat.zero_le _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (hMemmove hf0 hLt mapFirst bufBs (8 * ((mapCap - blocks.length + 1) / 2)) 0)
  refine fnSpecAt_of_wp_helper ext stackOf _ (80 + memmoveStack) hExt rfl rfl rfl (by simp [stackOf])
    (fun envCtx _ _ _ hEnvCalls =>
      front_lower_liveVeneers envCtx memmoveStack stackOf hMatch hCode hVen
        (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) hEnvCalls) ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, splitBufPtrEmplaceFrontNoReallocSpec,
    CallSpec.fn2_void]
  refine matchGprList_elim 2 args _
    (fun a => wpProgCall arm64V4Arch .erased frontProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
      3 0 a (fun rets => matchGprList 2 a fun xs => matchGprList 0 rets fun _ =>
        ⌜splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length + (blocks.length + 1) ≤ mapCap⌝ ∗
        CxxSplitBufferAt block (CallSpec.a64 (xs.map AbiVal.gpr) 0) mapFirst mapCap
          (splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length) (newBlk :: blocks) ∗
        ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 1) dqVal newBlk))
    fun vals hLen => ?_
  rcases vals with _ | ⟨sbPtr, _ | ⟨valPtr, _ | _⟩⟩ <;> try simp at hLen
  dsimp only [matchGprList, CallSpec.a64, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD, AbiVal.as64]
  rw [matchGpr0_post_eq]
  refine pure_sepConj_elim_left fun ⟨hLt, hCapLt⟩ => ?_
  refine Entails.trans (sepConj_mono_left _
    (cxxSplitBufferAt_extract_bound block sbPtr mapFirst mapCap frontSpare blocks)) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hfb => ?_
  have hPostBnd : splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length + (blocks.length + 1) ≤
      mapCap := by
    have h := splitBufEmplaceFrontNextFront_bounds hfb
    unfold splitBufEmplaceFrontNextCap at h
    simpa [hLt] using h
  refine Entails.trans (by sep_perm : _ ⊢
    CxxSplitBufferAt block sbPtr mapFirst mapCap frontSpare blocks ∗
    ptsToU64 valPtr dqVal newBlk ∗ emp) ?_
  by_cases hPos : 0 < frontSpare
  · refine wp_fast_path ext block mapFirst sbPtr valPtr mapCap frontSpare blocks dqVal newBlk emp _ hPos ?_
    have hFrontEq : splitBufEmplaceFrontNextFront mapCap frontSpare blocks.length = frontSpare - 1 := by
      unfold splitBufEmplaceFrontNextFront; simp [hPos]
    rw [hFrontEq] at hPostBnd ⊢
    rw [sepConj_emp]
    exact pure_sepConj_intro_left hPostBnd Entails.rfl
  · have hf0 : frontSpare = 0 := by omega
    subst hf0
    refine wp_shift_right_path ext block mapFirst sbPtr valPtr mapCap blocks dqVal newBlk emp _
      hLt hCapLt (fun bufBs => ⟨rfl, rfl, rfl, hLt, bufBs, rfl⟩) ?_
    have hFrontEq : splitBufEmplaceFrontNextFront mapCap 0 blocks.length =
        (mapCap - blocks.length + 1) / 2 - 1 := by
      unfold splitBufEmplaceFrontNextFront; simp [hLt]
    rw [hFrontEq] at hPostBnd ⊢
    rw [sepConj_emp]
    exact pure_sepConj_intro_left hPostBnd Entails.rfl

/-- Lightweight no-reallocation `AbiCallOk` (`stackNeed := 80 + memmoveStack`, `memmove` only). -/
theorem libcxx_splitBufPtr_emplace_front_noRealloc_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (memmoveStack : Nat := 0)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl)
    (hMemmove : frontSpare = 0 → blocks.length < mapCap →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (memmoveInBufSpec base bufBs dstOff srcOff)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (splitBufPtrEmplaceFrontNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack).toAbiSpec :=
  abiCallOk_of_fnSpecAt
    (libcxx_splitBufPtr_emplace_front_noRealloc_fnSpecAt block mapFirst mapCap frontSpare blocks
      dqVal newBlk memmoveStack hMatch hCode hVen hMemmove)

/-! ### 4.4 Turnkey `CxxAbiIface` Specialization -/

/-- Post-call `CxxAbiIface` heap state after `std::__1::__split_buffer<T*>::emplace_front`:
    unchanged when `numBlocks < mapCap`, debited by `8 * splitBufGrowCap mapCap` when `mapCap = 0`,
    and debited + refunded (`freePhysRefund (8 * mapCap)`) when `numBlocks = mapCap ≠ 0`. -/
@[expose] def splitBufEmplaceFrontCxxAbiPostHeap
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) (mapCap numBlocks physAvail slotsAvail : Nat) : SepProp :=
  if numBlocks < mapCap then
    cxx.Heap physAvail slotsAvail
  else
    let reqBytes := 8 * splitBufGrowCap mapCap
    let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
    let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
    if mapCap = 0 then
      cxx.Heap physMid slotsMid
    else
      cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (8 * mapCap)) slotsMid

end -- public section

private theorem cxxAbi_dequeNew_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (reqBytes physAvail slotsAvail : Nat)
    (hPos : 1 ≤ reqBytes)
    (hMax : reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (dequeNewSpec
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost reqBytes)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes))
        cxx.Block reqBytes cxx.newStackNeed) := by
  have hLt64 : reqBytes < 2 ^ 64 := by
    have : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [dequeNewSpec]
  sym_open_inv as ⟨hx0⟩
  have hReqEq : max rb0.x0.toNat 1 = reqBytes := by
    rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
    exact Nat.max_eq_left hPos
  have hCall := hNew rb0 cxx.newStackNeed hsp (Nat.le_refl _)
  dsimp only [cxxNewNonOomSpec] at hCall
  rw [hReqEq] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans ?_ (by sep_perm :
      (⌜reqBytes ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost reqBytes ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost reqBytes ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cxx.newStackNeed ∗
         cxx.Heap physAvail slotsAvail)) ⊢ _)
    exact pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine pure_sepConj_elim_left fun ⟨hne, _, _, hbnd⟩ =>
      pure_sepConj_intro_left ⟨hne, hbnd⟩ Entails.rfl

public section

/-- Turnkey `CxxAbiIface` `FnSpecAt` for LLVM 22 `libc++`
    `std::__1::__split_buffer<T*>::emplace_front`, discharging `_Znwm` and `_ZdlPvm` directly
    from `cxx : CxxAbiIface onExit pl`. -/
theorem libcxx_splitBufPtr_emplace_front_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (physAvail slotsAvail : Nat) (memmoveStack : Nat := 0)
    (hMax : blocks.length = mapCap →
      8 * splitBufGrowCap mapCap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : blocks.length = mapCap →
      Mallocng.Pure.mallocPhysCost (8 * splitBufGrowCap mapCap) ≤ physAvail)
    (hSlots : blocks.length = mapCap →
      Mallocng.Pure.mallocSlotsCost (8 * splitBufGrowCap mapCap) ≤ slotsAvail)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl)
    (hMemmove : frontSpare = 0 → blocks.length < mapCap →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (memmoveInBufSpec base bufBs dstOff srcOff)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (splitBufPtrEmplaceFrontSpec cxx.Block
        (cxx.Heap physAvail slotsAvail)
        (splitBufEmplaceFrontCxxAbiPostHeap cxx mapCap blocks.length physAvail slotsAvail)
        mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack cxx.newStackNeed cxx.deleteStackNeed) := by
  let reqBytes := 8 * splitBufGrowCap mapCap
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost reqBytes
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost reqBytes
  have hPos : 1 ≤ reqBytes := by
    dsimp only [reqBytes, splitBufGrowCap]; split <;> omega
  refine libcxx_splitBufPtr_emplace_front_fnSpecAt cxx.Block
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap physMid slotsMid)
    (splitBufEmplaceFrontCxxAbiPostHeap cxx mapCap blocks.length physAvail slotsAvail)
    mapFirst mapCap frontSpare blocks dqVal newBlk
    memmoveStack cxx.newStackNeed cxx.deleteStackNeed
    hMatch hCode hVen
    (fun hLt => by
      unfold splitBufEmplaceFrontCxxAbiPostHeap
      simp only [hLt, ↓reduceIte]; exact Entails.rfl)
    hMemmove
    (fun hEq => by
      have hMidEq : (if mapCap = 0 then
          splitBufEmplaceFrontCxxAbiPostHeap cxx mapCap blocks.length physAvail slotsAvail
        else cxx.Heap physMid slotsMid) = cxx.Heap physMid slotsMid := by
        split
        · rename_i h0
          dsimp only [splitBufEmplaceFrontCxxAbiPostHeap, reqBytes, physMid, slotsMid]
          simp only [h0, Nat.not_lt_zero, ↓reduceIte]
        · rfl
      rw [hMidEq]
      exact cxxAbi_dequeNew_ok cxx hCxx reqBytes physAvail slotsAvail hPos
        (hMax hEq) (hPhys hEq) (hSlots hEq))
    (fun hEq hNe0 => by
      have hPostEq : splitBufEmplaceFrontCxxAbiPostHeap cxx mapCap blocks.length physAvail slotsAvail =
          cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (8 * mapCap)) slotsMid := by
        dsimp only [splitBufEmplaceFrontCxxAbiPostHeap, reqBytes, physMid, slotsMid]
        have hNotLt : ¬ blocks.length < mapCap := by omega
        simp only [hNotLt, hNe0, ↓reduceIte]
      rw [hPostEq]
      have hDel := AbiCallOk.mono_ctx hCxx
        (cxx.delete_sized_block_ok mapFirst (8 * mapCap) physMid slotsMid)
      refine AbiCallOk.conseq
        (spec := freeBlockBudgetSpec cxx.Heap cxx.Block mapFirst (8 * mapCap) physMid slotsMid
          cxx.deleteStackNeed)
        (spec' := dequeDeleteSizedSpec (cxx.Heap physMid slotsMid)
          (cxx.Heap (physMid + Mallocng.Pure.freePhysRefund (8 * mapCap)) slotsMid)
          cxx.Block mapFirst (8 * mapCap) cxx.deleteStackNeed)
        (Nat.le_refl _) ?_ ?_ hDel
      · intro rb
        dsimp only [dequeDeleteSizedSpec, freeBlockBudgetSpec]
        exact pure_sepConj_elim_left fun ⟨hx0, _, hne⟩ =>
          pure_sepConj_intro_left ⟨hx0, hne⟩ Entails.rfl
      · intro _ _; exact Entails.rfl)

/-- Turnkey `CxxAbiIface` `AbiCallOk` corollary of `libcxx_splitBufPtr_emplace_front_cxxAbi_fnSpecAt`. -/
theorem libcxx_splitBufPtr_emplace_front_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (physAvail slotsAvail : Nat) (memmoveStack : Nat := 0)
    (hMax : blocks.length = mapCap →
      8 * splitBufGrowCap mapCap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : blocks.length = mapCap →
      Mallocng.Pure.mallocPhysCost (8 * splitBufGrowCap mapCap) ≤ physAvail)
    (hSlots : blocks.length = mapCap →
      Mallocng.Pure.mallocSlotsCost (8 * splitBufGrowCap mapCap) ≤ slotsAvail)
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl)
    (hMemmove : frontSpare = 0 → blocks.length < mapCap →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx
          (memmoveInBufSpec base bufBs dstOff srcOff)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (splitBufPtrEmplaceFrontSpec cxx.Block
        (cxx.Heap physAvail slotsAvail)
        (splitBufEmplaceFrontCxxAbiPostHeap cxx mapCap blocks.length physAvail slotsAvail)
        mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack cxx.newStackNeed cxx.deleteStackNeed).toAbiSpec :=
  abiCallOk_of_fnSpecAt
    (libcxx_splitBufPtr_emplace_front_cxxAbi_fnSpecAt cxx hCxx mapFirst mapCap frontSpare blocks
      dqVal newBlk physAvail slotsAvail memmoveStack hMax hPhys hSlots hMatch hCode hVen hMemmove)

end -- public section

end VerifiedLibraries.Libcxx.Deque
