/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Defs
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame
import VerifiedLibraries.Libcxx.Generated.SplitBufPtrEmplaceBackDecomp

/-!
# LLVM 22 `libc++` `std::__1::__split_buffer<T*>::emplace_back` Machine Proofs

Verified AArch64 contracts for the canonical `std::__1::__split_buffer<T*>::emplace_back` atom
(`splitBufPtrEmplaceBackCanonAtom`, `276` bytes, `69` instructions):

1. **Fast path** (`libcxx_splitBufPtr_emplace_back_fast_abi_ok`,
   `libcxx_splitBufPtr_emplace_back_fast_fnSpecAt`): `frontSpare + blocks.length < mapCap`,
   `stackNeed := 80`, zero callee hypotheses, zero veneer hypotheses.
2. **No-reallocation path** (`libcxx_splitBufPtr_emplace_back_noRealloc_fnSpecAt`,
   `libcxx_splitBufPtr_emplace_back_noRealloc_abi_ok`): `blocks.length < mapCap ∧ mapCap < 2 ^ 59`,
   `stackNeed := 80 + memmoveStack`, covering both the fast path and the in-place shift-left path
   via `memmove` (`memmoveInBufSpec`), with zero `_Znwm` / `_ZdlPvm` callee hypotheses.

## Upstream LLVM 22 `libc++` Reallocation-Path Bug Note

In LLVM 22.1.8 `include/c++/v1/__split_buffer` (`emplace_back`, lines 828-846), `pointer __end = end()`
is cached in `x24` before the `if (__back_spare() == 0)` branch. The in-place shift-left branch
updates `__end` (`sub x24, x24, x22`), whereas the reallocation branch (`blocks.length = mapCap`)
swaps in the new buffer and frees the old buffer without refreshing `__end`, so the epilogue
(`+0x0f8: str x8, [x24], #8`; `+0x0fc: str x24, [x19, #0x10]`) writes through the stale pre-swap
pointer (`0` when `mapCap = 0`, or one word past the freed old map when `mapCap > 0`).
`std::__1::deque<T>` never invokes `__split_buffer::emplace_back` when `size() == capacity()`, so
the fast and no-reallocation specs above cover 100% of `std::deque` call sites.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Deque

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.SplitBufPtrEmplaceBackDecomp
open VerifiedLibraries.MuslRust

/-! ## 1. Pure Bitvector & Split-Buffer Helpers -/

private theorem splitBufBack_add_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded splitBufPtrEmplaceBackCanonAtom pl)
    {pc : BitVec 64} {P : SepProp} {Q : BitVec 64 → SepProp}
    (h : Reaches onExit pc (CodeAtomLoaded splitBufPtrEmplaceBackCanonAtom pl ∗ P) Q) :
    Reaches onExit pc (ctx ∗ P) Q :=
  Reaches.conseq (sepConj_mono_left P hCode) (fun _ => Entails.rfl) h

private theorem bv64_add_ofNat_8_mul_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
      p + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; exact congrArg (BitVec.ofNat 64) (by omega)

private theorem bv64_add_ofNat_sub_cancel (p : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (p + BitVec.ofNat 64 a) - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  have h1 : p + BitVec.ofNat 64 a = (p + BitVec.ofNat 64 (a - b)) + BitVec.ofNat 64 b := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  rw [h1, BitVec.add_sub_cancel]

private theorem bv64_add_sub_add_nat (p : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (p + BitVec.ofNat 64 a) - (p + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  have h1 : p + BitVec.ofNat 64 a = (p + BitVec.ofNat 64 b) + BitVec.ofNat 64 (a - b) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  rw [h1, BitVec.add_comm (p + BitVec.ofNat 64 b), BitVec.add_sub_cancel]

private theorem bv64_ne_of_lt_bound (p : BitVec 64) (a b : Nat)
    (hne : p ≠ 0#64) (hlt : a < b) (hbnd : p.toNat + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 b ≠ p + BitVec.ofNat 64 a := by
  intro heq
  have hp : 0 < p.toNat := by
    cases h : p.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hne
    | succ _ => omega
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  have ha : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have hb : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb] at h1
  by_cases htop : p.toNat + b = 2 ^ 64
  · rw [htop, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

private theorem bv64_shift_expr (n : Nat) (hn : n < 2 ^ 59) :
    let d : BitVec 64 := BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3
    let d1 : BitVec 64 := d + 1#64
    let d2 : BitVec 64 := d1 + (d1 >>> 63)
    let sh : BitVec 64 := d2 >>> 1
    (sh <<< 3) = BitVec.ofNat 64 (8 * ((n + 1) / 2)) := by
  apply BitVec.eq_of_toNat_eq
  have hd : (BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3).toNat = n := by
    have hms : (BitVec.ofNat 64 (8 * n)).msb = false := by
      simp only [BitVec.msb_eq_decide, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have htoInt : (BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3).toInt = (n : Int) := by
      rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_of_msb hms, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      simp only [Int.shiftRight_eq_div_pow]
      omega
    have htoInt2 := BitVec.toInt_eq_toNat_cond (BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3)
    omega
  have hd1 : (BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 + 1#64).toNat = n + 1 := by
    rw [BitVec.toNat_add, hd]; simp; omega
  have hmsb : ((BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 + 1#64) >>> 63).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight, hd1]; omega
  have hd2 : ((BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 + 1#64) +
      ((BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 + 1#64) >>> 63)).toNat = n + 1 := by
    rw [BitVec.toNat_add, hd1, hmsb]; omega
  have hsh : (((BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 + 1#64) +
      ((BitVec.sshiftRight (BitVec.ofNat 64 (8 * n)) 3 + 1#64) >>> 63)) >>> 1).toNat =
      (n + 1) / 2 := by
    rw [BitVec.toNat_ushiftRight, hd2]; omega
  simp only [BitVec.toNat_shiftLeft, hsh, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem cxxSplitBufferPtrsAt_pure_of_ne {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    (hCapNz : mapCap ≠ 0) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      ⌜mapFirst ≠ 0#64 ∧ frontSpare + blocks.length ≤ mapCap ∧
        mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗
      CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks := by
  unfold CxxSplitBufferPtrsAt
  simp only [hCapNz, ↓reduceIte]
  exact pure_sepConj_elim_left fun hp =>
    pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)

private theorem len_flatMap_leBytes64 (bs : List (BitVec 64)) :
    (bs.flatMap AsmCore.leBytes64).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, AsmCore.leBytes64, ih]; omega

private theorem splitBufPtrsAt_close_push_back {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    (newBlk : BitVec 64) :
    (ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) .full newBlk ∗
      (∀ₛ (b : BitVec 64),
        ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) .full b -∗
          CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare (blocks ++ [b]))) ⊢
      CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare (blocks ++ [newBlk]) :=
  Entails.trans
    (sepConj_mono_right
      (ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) .full newBlk)
      (sepForall_elim _ newBlk))
    (sepImp_mp_symm _ _)

private theorem splitBufPtrsAt_close_shift_left {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare shift : Nat} {blocks : List (BitVec 64)}
    {pad : List (BitVec 8)} (hPadLen : pad.length = 8 * shift) :
    (ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift))) .full
        (AtomSep.Pure.writeSlice (pad ++ blocks.flatMap AsmCore.leBytes64) 0
          (AtomSep.Pure.readSlice (pad ++ blocks.flatMap AsmCore.leBytes64)
            (8 * shift) (8 * blocks.length))) ∗
      (∀ₛ (p : List (BitVec 8)), ⌜p.length = 8 * shift⌝ -∗
        ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift))) .full
          (AtomSep.Pure.writeSlice (p ++ blocks.flatMap AsmCore.leBytes64) 0
            (AtomSep.Pure.readSlice (p ++ blocks.flatMap AsmCore.leBytes64)
              (8 * shift) (8 * blocks.length))) -∗
        |==> CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - shift) blocks)) ⊢
      |==> CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - shift) blocks := by
  refine Entails.trans (sepConj_mono_right _ (sepForall_elim _ pad)) ?_
  refine Entails.trans (sepConj_mono_right _
    (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_mono_right _ (pure_intro hPadLen)) (sepImp_mp _ _)))) ?_
  exact sepImp_mp_symm _ _

/-! ## 2. Fast-Path Direct Machine Proof (Zero Callees, Zero Veneers) -/

public section

/-- Fast-path `AbiCallOk` contract (`stackNeed := 80`, zero callee/veneer hypotheses) for
    `std::__1::__split_buffer<T*>::emplace_back` when `frontSpare + blocks.length < mapCap`. -/
theorem libcxx_splitBufPtr_emplace_back_fast_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceBackAtom real throwTarget = true)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk).toAbiSpec
      .sysv := by
  let pl' := splitBufPtrPlacement pl canonSplitBufPtrEmplaceBackId real.id throwTarget
  have hCode' : ctx ⊢ CodeAtomLoaded splitBufPtrEmplaceBackCanonAtom pl' :=
    Entails.trans hCode (splitBufPtrEmplaceBack_atomCodeLoaded hMatch)
  have hEntryEq : pl.atomAddr real.id = pl'.atomAddr splitBufPtrEmplaceBackCanonAtom.id := by
    change pl.atomAddr real.id =
      (splitBufPtrPlacement pl canonSplitBufPtrEmplaceBackId real.id throwTarget).atomAddr
        canonSplitBufPtrEmplaceBackId
    simp [splitBufPtrPlacement, dequeIdMap1]
  rw [hEntryEq]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  refine splitBufBack_add_ctx hCode' ?_
  dsimp only [splitBufPtrEmplaceBackFastSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, CallSpec.fn2]
  have hArg0 : CallSpec.a64 ((CallSig.c 2 0 80).readArgs rb0) 0 = rb0.x0 := rfl
  have hArg1 : CallSpec.a64 ((CallSig.c 2 0 80).readArgs rb0) 1 = rb0.x1 := rfl
  rw [hArg0, hArg1]
  sym_open_inv as ⟨hSpare⟩
  unfold CxxSplitBufferAt
  sym_open_inv as ⟨hSbNe, hSbAl, hSbBnd⟩
  have hCapNz : mapCap ≠ 0 := by omega
  sym_bupd (Entails.trans (cxxSplitBufferPtrsAt_pure_of_ne hCapNz) (bupd_intro _))
  sym_open_inv
  sym_bupd (Entails.trans (cxxSplitBufferPtrsAt_push_back_block hSpare) (bupd_intro _))
  have hPair16 :
      (ptsToU64 (rb0.x0 + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
       ptsToU64 (rb0.x0 + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap))) =
      ptsTo (rb0.x0 + 16#64) .full
        (AsmCore.leBytes64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ++
         AsmCore.leBytes64 (mapFirst + BitVec.ofNat 64 (8 * mapCap))) := by
    have h := ptsTo_u64_pair_eq (rb0.x0 + 16#64) .full
      (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))
      (mapFirst + BitVec.ofNat 64 (8 * mapCap))
    have h24 : rb0.x0 + 16#64 + 8#64 = rb0.x0 + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [h24] at h
    exact h
  sep_rw [hPair16]
  sym_stack_alloc 80
  sym_block to 0x24
  have hNe :
      (mapFirst + BitVec.ofNat 64 (8 * mapCap) !=
        mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) = true :=
    bne_iff_ne.mpr (bv64_ne_of_lt_bound mapFirst (8 * (frontSpare + blocks.length)) (8 * mapCap)
      hinv (by omega) hinv_2)
  sym_branch hbr
  sep_rw [← hPair16]
  sym_block
  sym_stack_free
  have hNextEnd :
      8 * (frontSpare + blocks.length) + 8 =
        8 * (frontSpare + (blocks ++ [newBlk]).length) := by
    rw [List.length_append, List.length_singleton]; omega
  rw [hNextEnd]
  sym_ret
  · exact ⟨hSbNe, hSbAl, by omega⟩
  · refine Entails.trans (sepConj_elim_right _ _) (Entails.trans ?_ (bupd_intro _))
    exact splitBufPtrsAt_close_push_back newBlk

/-- Fast-path `FnSpecAt` contract (`stackNeed := 80`, zero callee/veneer hypotheses) for
    `std::__1::__split_buffer<T*>::emplace_back` when `frontSpare + blocks.length < mapCap`. -/
theorem libcxx_splitBufPtr_emplace_back_fast_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceBackAtom real throwTarget = true)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (splitBufPtrEmplaceBackFastSpec block mapFirst mapCap frontSpare blocks dqVal newBlk) :=
  fnSpecAt_iff_abiCallOk.mpr
    (libcxx_splitBufPtr_emplace_back_fast_abi_ok hMatch block mapFirst mapCap frontSpare blocks
      dqVal newBlk hCode)

end

/-! ## 3. ProofLib V5 Tier 0 `MidProg` Setup for No-Reallocation Path -/

private theorem splitBufBack_liveOffsets_check :
    splitBufPtrEmplaceBackCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if splitBufPtrEmplaceBack_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x58 || r.offset == 0x98 || r.offset == 0xe4
        else true
      else true) = true := by
  decide

private theorem splitBufBack_atomLiveVeneers_of_liveVeneers {pl : LinkPlacement} :
    SplitBufPtrEmplaceBackLiveVeneersLoaded splitBufPtrEmplaceBackCanonAtom pl ⊢
      AtomLiveVeneersLoaded splitBufPtrEmplaceBackCanonAtom splitBufPtrEmplaceBack_hints pl := by
  unfold AtomLiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, hlive, hven⟩
  have hAll := List.all_eq_true.mp splitBufBack_liveOffsets_check r hmem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h1 | h1 <;> simp [h1]
  have hl : splitBufPtrEmplaceBack_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hoff : r.offset = 0x58 ∨ r.offset = 0x98 ∨ r.offset = 0xe4 := by
    rcases hAll with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  ipm goal apply by (SplitBufPtrEmplaceBackLiveVeneersLoaded.get hmem hkind hoff hven)
  ipm goal exact hV

private theorem splitBufBack_cc_eq :
    splitBufPtrEmplaceBack_cc = aapcs64CallConv 2 0 0 0 false := by decide

private theorem splitBufBack_lk0 :
    splitBufPtrEmplaceBack_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem splitBufBack_lk1 :
    splitBufPtrEmplaceBack_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide

private theorem splitBufBack_frame_eq :
    splitBufPtrEmplaceBack_hints.frameSize = 80 := by decide

private def splitBufBackProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := splitBufPtrEmplaceBack_l2, cc := 0 }

private def splitBufBackSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64
  | 0 => pl.symAddr "memmove"
  | 1 => pl.symAddr "_Znwm"
  | 2 => pl.symAddr "_ZdlPvm"
  | _ => entry

private def splitBufBackStackOf (memmoveStack : Nat) : SymId → Nat
  | 0 => memmoveStack
  | 1 => 0
  | 2 => 0
  | _ => 80 + memmoveStack

private theorem splitBufBack_callees_mem :
    ∀ d ∈ splitBufPtrEmplaceBack_hints.callees,
      (d.sym = 0 ∧ d.target = .sym "memmove" false ∧ d.addend = 0 ∧ d.ccId = 1 ∧ d.flavor = .sysv) ∨
      (d.sym = 1 ∧ d.target = .sym "_Znwm" false ∧ d.addend = 0 ∧ d.ccId = 2 ∧ d.flavor = .sysv) ∨
      (d.sym = 2 ∧ d.target = .sym "_ZdlPvm" false ∧ d.addend = 0 ∧ d.ccId = 3 ∧ d.flavor = .sysv) := by
  decide

private theorem splitBufBack_callees_stack_le (memmoveStack : Nat) :
    ∀ d ∈ splitBufPtrEmplaceBack_hints.callees,
      splitBufBackStackOf memmoveStack d.sym ≤ memmoveStack := by
  intro d hd
  rcases splitBufBack_callees_mem d hd with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · simp [h0, splitBufBackStackOf]
  · simp [h1, splitBufBackStackOf]
  · simp [h2, splitBufBackStackOf]

private def v4MemmoveInBufSpec (base : BitVec 64) (bufBs : List (BitVec 8))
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
      | [dst, _, n], [ret] =>
        ptsTo base .full
          (AtomSep.Pure.writeSlice bufBs dstOff
            (AtomSep.Pure.readSlice bufBs srcOff n.toNat)) ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def splitBufBackNoReallocExt (pl : LinkPlacement) (entry : BitVec 64)
    (needMove : Prop) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (splitBufBackSymAddr pl entry) splitBufPtrEmplaceBack_ccTable).withCallFam
    0 1 (fun p : PLift needMove × BitVec 64 × List (BitVec 8) × Nat × Nat =>
      v4MemmoveInBufSpec p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

private theorem splitBufBackNoReallocExt_sound {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64} {needMove : Prop} {memmoveStack : Nat}
    (hMemmove : needMove → ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)) :
    Arm64ExtSound onExit ctx (splitBufBackNoReallocExt pl entry needMove)
      (splitBufBackStackOf memmoveStack) .sysv := by
  unfold splitBufBackNoReallocExt v4MemmoveInBufSpec
  refine arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : PLift needMove × BitVec 64 × List (BitVec 8) × Nat × Nat =>
      memmoveInBufSpec p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (arm64ExtSound_empty _ _ _) splitBufBack_lk1
    (fun _ => Nat.zero_le memmoveStack)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => hMemmove p.1.down p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

/-! ## 4. V5 `MidProg` Body Proof for Fast + Shift-Left Paths -/

private theorem splitBufBack_noRealloc_wpProgCall
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64}
    {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    {dqVal : Dfrac} {newBlk : BitVec 64} {memmoveStack : Nat}
    (args : List Val) :
    (V4CallSpec.ofCallSpecExact 0 2 0
      (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack)).pre args ⊢
    wpProgCall arm64V4Arch .erased splitBufBackProg
      (splitBufBackNoReallocExt pl entry (frontSpare + blocks.length = mapCap))
      { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 args
      ((V4CallSpec.ofCallSpecExact 0 2 0
        (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
          memmoveStack)).post args) := by
  dsimp only [V4CallSpec.ofCallSpecExact, splitBufPtrEmplaceBackNoReallocSpec,
    CallSpec.fn2_void, CallSpec.fn2, mkV4GprSpec]
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  · simp only [matchGprList]; exact pure_elim False.elim
  · cases a0 <;> try (simp only [matchGprList]; exact pure_elim False.elim)
    rename_i w0 _; cases w0 <;> (simp only [matchGprList]; exact pure_elim False.elim)
  · cases a0 <;> try (simp only [matchGprList]; exact pure_elim False.elim)
    rename_i w0 sbPtr
    cases w0 <;> try (simp only [matchGprList]; exact pure_elim False.elim)
    cases a1 <;> try (simp only [matchGprList]; exact pure_elim False.elim)
    rename_i w1 valPtr
    cases w1 <;> try (simp only [matchGprList]; exact pure_elim False.elim)
    dsimp only [matchGprList, CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hLenLt, hCapLt⟩ => ?_
    unfold CxxSplitBufferAt
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hSbNe, hSbAl, hSbBnd⟩ => ?_
    have hCapNz : mapCap ≠ 0 := by omega
    prog_inline
    intro ab _
    simp only [sepConj_assoc]
    ipm enter as [hSb0, hSb8, hSb16, hSb24, hPtrs, hVal]
    ipm have [pure hPtrsPure, hPtrs] consuming hPtrs by
      cxxSplitBufferPtrsAt_pure_of_ne hCapNz
    rcases hPtrsPure with ⟨hMapNe, hFrontLe, hMapBnd⟩
    ipm exit
    prog_steps_block
    by_cases hFast : frontSpare + blocks.length < mapCap
    · -- Fast path: `frontSpare + blocks.length < mapCap`
      have hNe : mapFirst + BitVec.ofNat 64 (8 * mapCap) ≠
          mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)) :=
        bv64_ne_of_lt_bound mapFirst (8 * (frontSpare + blocks.length)) (8 * mapCap)
          hMapNe (by omega) hMapBnd
      prog_branch_true by exact bne_iff_ne.mpr hNe
      ipm enter as [_hEmp, [[[[hSb0, hSb8], hSb16], hSb24], hVal], hPtrs]
      ipm have [hSlot, hWand] consuming hPtrs by
        cxxSplitBufferPtrsAt_push_back_block hFast
      ipm exit
      prog_steps_block
      have hNextEnd :
          mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)) + 8#64 =
            mapFirst + BitVec.ofNat 64 (8 * (frontSpare + (blocks ++ [newBlk]).length)) := by
        rw [List.length_append, List.length_singleton]
        have h1 := bv64_add_ofNat_8_mul_add mapFirst (frontSpare + blocks.length) 1
        simpa [Nat.add_assoc] using h1
      rw [hNextEnd]
      dsimp only [Val.encodeLE]
      simp only [splitBufEmplaceBackNextFront, hFast, ↓reduceIte, matchGprList]
      change (ptsToU64 (sbPtr + 16#64) .full _ ∗
        ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) .full newBlk ∗ _) ⊢ _
      ipm enter as [hSb16, hSlot, _hEmp1, [[[[_hEmp2, hSb0], hSb8], hSb24], hVal], hWand]
      ipm have hPtrs' consuming [hSlot, hWand] by splitBufPtrsAt_close_push_back newBlk
      ipm exit
      refine pure_sepConj_intro_left (by omega) ?_
      refine pure_sepConj_intro_left ⟨hSbNe, hSbAl, hSbBnd⟩ ?_
      sep_perm
    · -- Shift-left path: `frontSpare + blocks.length = mapCap` and `0 < frontSpare`
      have hFull : frontSpare + blocks.length = mapCap := by omega
      have hFrontPos : 0 < frontSpare := by omega
      have hEqEnd : mapFirst + BitVec.ofNat 64 (8 * mapCap) =
          mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)) := by
        rw [hFull]
      prog_branch_false by rw [hEqEnd]; simp
      prog_steps_block
      have hSubFront :
          (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) - mapFirst =
            BitVec.ofNat 64 (8 * frontSpare) := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hFrontNeMap : mapFirst + BitVec.ofNat 64 (8 * frontSpare) ≠ mapFirst := by
        have h := bv64_ne_of_lt_bound mapFirst 0 (8 * frontSpare) hMapNe (by omega) (by omega)
        simpa using h
      prog_branch_false by exact beq_false_of_ne hFrontNeMap
      prog_steps_block
      let shift := (frontSpare + 1) / 2
      have hShiftBnd := splitBuf_shift_left_bounds hFrontPos hFrontLe
      have hShiftPos : 0 < shift := by omega
      have hShiftLe : shift ≤ frontSpare := hShiftBnd.2.1
      have hBackSpare : frontSpare - shift + blocks.length < mapCap := hShiftBnd.2.2
      have hShiftExpr :
          (((BitVec.sshiftRight ((mapFirst + BitVec.ofNat 64 (8 * frontSpare)) - mapFirst) 3 + 1#64) +
            ((BitVec.sshiftRight ((mapFirst + BitVec.ofNat 64 (8 * frontSpare)) - mapFirst) 3 + 1#64) >>> 63)) >>> 1) <<< 3 =
            BitVec.ofNat 64 (8 * shift) := by
        rw [hSubFront]
        exact bv64_shift_expr frontSpare (by omega)
      have hDstAddr :
          (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) - BitVec.ofNat 64 (8 * shift) =
            mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift)) := by
        have h1 := bv64_add_ofNat_sub_cancel mapFirst (8 * frontSpare) (8 * shift) (by omega)
        simpa [Nat.mul_sub] using h1
      have hLenBytes :
          (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) -
            (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) =
            BitVec.ofNat 64 (8 * blocks.length) := by
        have h1 := bv64_add_sub_add_nat mapFirst (8 * (frontSpare + blocks.length)) (8 * frontSpare)
          (by omega)
        simpa [Nat.mul_add] using h1
      let base := mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift))
      ipm enter as [_hEmp, [[[[hSb0, hSb8], hSb16], hSb24], hVal], hPtrs]
      ipm have [pure _hShPure, hPadUninit, hBlkPts, hShiftWand] consuming hPtrs by
        cxxSplitBufferPtrsAt_shift_left hShiftPos hShiftLe
      ipm exit
      prog_materialize
      intro pad hPadLen
      have hMergeBuf :
          (ptsTo base .full pad ∗
            ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full
              (blocks.flatMap AsmCore.leBytes64)) ⊢
            ptsTo base .full (pad ++ blocks.flatMap AsmCore.leBytes64) := by
        have hAddrSrc : base + BitVec.ofNat 64 pad.length =
            mapFirst + BitVec.ofNat 64 (8 * frontSpare) := by
          rw [hPadLen]
          have h1 := bv64_add_ofNat_8_mul_add mapFirst (frontSpare - shift) shift
          have h2 : frontSpare - shift + shift = frontSpare := by omega
          simpa [base, h2] using h1
        rw [← hAddrSrc]
        exact Entails.of_eq (ptsTo_append (by rw [hPadLen, len_flatMap_leBytes64]; omega)).symm
      ipm enter as [hPad, _hEmp1, [[[[[[_hEmp2, hSb0], hSb8], hSb16], hSb24], hVal], hBlkPts], hShiftWand]
      ipm have hBuf consuming [hPad, hBlkPts] by hMergeBuf
      ipm exit
      have hCallMem :
          (splitBufBackNoReallocExt pl entry (frontSpare + blocks.length = mapCap)).calls 0 1
            (v4MemmoveInBufSpec base (pad ++ blocks.flatMap AsmCore.leBytes64) 0 (8 * shift)) :=
        Or.inl ⟨rfl, rfl, (⟨hFull⟩, base, pad ++ blocks.flatMap AsmCore.leBytes64, 0, 8 * shift), rfl⟩
      prog_ext_call! hCallMem => _ret
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [base, hShiftExpr, hDstAddr]
        · have h1 := bv64_add_ofNat_8_mul_add mapFirst (frontSpare - shift) shift
          have h2 : frontSpare - shift + shift = frontSpare := by omega
          simpa [base, h2] using h1.symm
        · rw [hLenBytes, BitVec.toNat_ofNat, List.length_append, hPadLen,
            len_flatMap_leBytes64, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [hLenBytes, BitVec.toNat_ofNat, List.length_append, hPadLen,
            len_flatMap_leBytes64, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [hLenBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [List.length_append, hPadLen, len_flatMap_leBytes64]
          have hBaseNat : base.toNat = mapFirst.toNat + 8 * (frontSpare - shift) := by
            simp only [base, BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hBaseNat]; omega
      · rw [hLenBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        ipm enter
        ipm update hPtrsMoved consuming [H, H111] by
          splitBufPtrsAt_close_shift_left hPadLen
        ipm have [hSlot, hWand] consuming hPtrsMoved by
          cxxSplitBufferPtrsAt_push_back_block hBackSpare
        ipm exit
        prog_steps_block
        have hNewBegin :
            (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) - BitVec.ofNat 64 (8 * shift) =
              mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift)) := hDstAddr
        have hNewEndPre :
            (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) - BitVec.ofNat 64 (8 * shift) =
              mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift + blocks.length)) := by
          have h1 := bv64_add_ofNat_sub_cancel mapFirst (8 * (frontSpare + blocks.length)) (8 * shift)
            (by omega)
          have h2 : 8 * (frontSpare + blocks.length) - 8 * shift =
              8 * (frontSpare - shift + blocks.length) := by omega
          rw [h2] at h1; exact h1
        rw [hShiftExpr, hNewBegin, hNewEndPre]
        prog_steps_block
        have hNextEnd :
            mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift + blocks.length)) + 8#64 =
              mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift + (blocks ++ [newBlk]).length)) := by
          rw [List.length_append, List.length_singleton]
          have h1 := bv64_add_ofNat_8_mul_add mapFirst (frontSpare - shift + blocks.length) 1
          simpa [Nat.add_assoc] using h1
        rw [hNextEnd]
        dsimp only [Val.encodeLE, Val.as64]
        simp only [splitBufEmplaceBackNextFront, hFast, hLenLt, ↓reduceIte, matchGprList]
        change (ptsToU64 (sbPtr + 16#64) .full _ ∗
          ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift + blocks.length))) .full newBlk ∗
          ptsToU64 (sbPtr + 8#64) .full _ ∗ _) ⊢ _
        ipm enter as [hSb16, hSlot, hSb8, _hPers, [[hVal, hSb24], hSb0], hWand]
        ipm have hPtrs' consuming [hSlot, hWand] by splitBufPtrsAt_close_push_back newBlk
        ipm exit
        refine pure_sepConj_intro_left (by omega) ?_
        refine pure_sepConj_intro_left ⟨hSbNe, hSbAl, hSbBnd⟩ ?_
        sep_perm
  · cases a0 <;> try (simp only [matchGprList]; exact pure_elim False.elim)
    rename_i w0 _; cases w0 <;> try (simp only [matchGprList]; exact pure_elim False.elim)
    cases a1 <;> try (simp only [matchGprList]; exact pure_elim False.elim)
    rename_i w1 _; cases w1 <;> (simp only [matchGprList]; exact pure_elim False.elim)

/-! ## 5. Public No-Reallocation Exports (`FnSpecAt` & `AbiCallOk`) -/

public section

/-- Placement-generic `FnSpecAt` contract (`stackNeed := 80 + memmoveStack`, `memmove` only,
    zero `_Znwm`/`_ZdlPvm` hypotheses) for `std::__1::__split_buffer<T*>::emplace_back` under
    `blocks.length < mapCap ∧ mapCap < 2 ^ 59`. -/
theorem libcxx_splitBufPtr_emplace_back_noRealloc_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceBackAtom real throwTarget = true)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (memmoveStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded real pl)
    (hMemmove : frontSpare + blocks.length = mapCap →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack) := by
  let pl' := splitBufPtrPlacement pl canonSplitBufPtrEmplaceBackId real.id throwTarget
  have hCode' : ctx ⊢ CodeAtomLoaded splitBufPtrEmplaceBackCanonAtom pl' :=
    Entails.trans hCode (splitBufPtrEmplaceBack_atomCodeLoaded hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded splitBufPtrEmplaceBackCanonAtom
      splitBufPtrEmplaceBack_hints pl' :=
    Entails.trans (Entails.trans hVen (splitBufPtrEmplaceBackLiveVeneersLoaded_of_match hMatch))
      splitBufBack_atomLiveVeneers_of_liveVeneers
  have hEntryEq : pl.atomAddr real.id = pl'.atomAddr splitBufPtrEmplaceBackCanonAtom.id := by
    change pl.atomAddr real.id =
      (splitBufPtrPlacement pl canonSplitBufPtrEmplaceBackId real.id throwTarget).atomAddr
        canonSplitBufPtrEmplaceBackId
    simp [splitBufPtrPlacement, dequeIdMap1]
  have hMemEq : pl'.symAddr "memmove" = pl.symAddr "memmove" :=
    splitBufPtrPlacement_symAddr_memmove pl canonSplitBufPtrEmplaceBackId real.id throwTarget
  let entry := pl'.atomAddr splitBufPtrEmplaceBackCanonAtom.id
  let ext := splitBufBackNoReallocExt pl' entry (frontSpare + blocks.length = mapCap)
  let stackOf := splitBufBackStackOf memmoveStack
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    splitBufBackNoReallocExt_sound (fun hFull base bufBs dstOff srcOff => by
      rw [hMemEq]; exact hMemmove hFull base bufBs dstOff srcOff)
  rw [hEntryEq]
  exact fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 0) (sn := 80 + memmoveStack)
    (fn := splitBufPtrEmplaceBack_l2)
    (spec := splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal
      newBlk memmoveStack)
    hExtSound splitBufBack_lk0 rfl (Nat.le_refl _)
    (fun envCtx hSymAddr _ hCallConvs hEnvCalls => by
      have hLowerRaw := splitBufPtrEmplaceBack_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
        memmoveStack (fun d => stackOf d.sym) hCode' hVen'
        (splitBufBack_callees_stack_le memmoveStack)
        (by
          intro desc calleeCc sig spec hMem hCc hSig hCall
          rcases splitBufBack_callees_mem desc hMem with
            ⟨hSymId, hTgt, hAdd, hCcId, hFl⟩ | ⟨hSymId, hTgt, hAdd, hCcId, hFl⟩ | ⟨hSymId, hTgt, hAdd, hCcId, hFl⟩
          · rw [hCcId] at hCc
            rw [hSymId, hFl] at hSig
            rw [hSymId, hCcId] at hCall
            rw [hTgt, hAdd]
            refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
            have hSym : pl'.resolveTarget (.sym "memmove" false) 0 = ext.symAddr 0 := by
              simp [ext, splitBufBackNoReallocExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty,
                splitBufBackSymAddr]
            rw [hSym]
            exact hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall
          · rw [hCcId] at hCc
            rw [hSymId, hFl] at hSig
            rw [hSymId, hCcId] at hCall
            rw [hTgt, hAdd]
            refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
            have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = ext.symAddr 1 := by
              simp [ext, splitBufBackNoReallocExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty,
                splitBufBackSymAddr]
            rw [hSym]
            exact hEnvCalls 1 2 calleeCc sig spec hCc hSig hCall
          · rw [hCcId] at hCc
            rw [hSymId, hFl] at hSig
            rw [hSymId, hCcId] at hCall
            rw [hTgt, hAdd]
            refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
            have hSym : pl'.resolveTarget (.sym "_ZdlPvm" false) 0 = ext.symAddr 2 := by
              simp [ext, splitBufBackNoReallocExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty,
                splitBufBackSymAddr]
            rw [hSym]
            exact hEnvCalls 2 3 calleeCc sig spec hCc hSig hCall)
      simpa [ext, entry, splitBufBackNoReallocExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty,
        splitBufBackSymAddr, stackOf, splitBufBackStackOf,
        splitBufBack_frame_eq, splitBufBack_cc_eq] using hLowerRaw.forget)
    (splitBufBack_noRealloc_wpProgCall (onExit := onExit) (pl := pl') (entry := entry)
      (block := block) (mapFirst := mapFirst) (mapCap := mapCap)
      (frontSpare := frontSpare) (blocks := blocks) (dqVal := dqVal) (newBlk := newBlk)
      (memmoveStack := memmoveStack))

/-- Placement-generic `AbiCallOk` contract (`stackNeed := 80 + memmoveStack`, `memmove` only,
    zero `_Znwm`/`_ZdlPvm` hypotheses) for `std::__1::__split_buffer<T*>::emplace_back` under
    `blocks.length < mapCap ∧ mapCap < 2 ^ 59`. -/
theorem libcxx_splitBufPtr_emplace_back_noRealloc_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceBackAtom real throwTarget = true)
    (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64))
    (dqVal : Dfrac) (newBlk : BitVec 64) (memmoveStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded real pl)
    (hMemmove : frontSpare + blocks.length = mapCap →
      ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
        AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (splitBufPtrEmplaceBackNoReallocSpec block mapFirst mapCap frontSpare blocks dqVal newBlk
        memmoveStack).toAbiSpec
      .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_splitBufPtr_emplace_back_noRealloc_fnSpecAt hMatch block mapFirst mapCap frontSpare
      blocks dqVal newBlk memmoveStack hCode hVen hMemmove)

end

end VerifiedLibraries.Libcxx.Deque
