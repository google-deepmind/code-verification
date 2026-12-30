/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.World
public import ProofLib.Arm64.IPM.Arm64
public import ProofLib.Core.BV.FlagsCore

import ProofLib.Core.Pure.BitOps.Arith
import ProofLib.Core.IPM.Memory

/-!
# Go Data Representations & Runtime Idiom Predicates (`ProofLib.Arm64.V5.GoRepr`)

- **Layer / Role**: Untrusted AArch64 ProofLib V5 Go ABI & runtime representation helpers
  (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Scope**:
  1. **Goroutine Stack-Split Guard (`x28 = g`, `+0x10 = g.stackguard0`)**: `GoStackGuard`,
     persistent `GoStackGuardRO`, and arithmetic lemmas discharging small-, medium-, and
     large-frame stack-split prologue branches (`B.LS` / `B.LO` / `subPState`).
  2. **`runtime.writeBarrier` Fast-Path Predicates**: `GoWriteBarrierOff`, persistent
     `GoWriteBarrierOffRO`.
  3. **Caller-Allocated `ABIInternal` Spill Area (`[sp + 8 .. sp + 8 + bytes)`)**: `GoAbiSpill`,
     split/merge helpers, and 8-byte slot reclamation (`ptsToU64_to_goAbiSpill8`).
  4. **2-Word Strings & 3-Word Slices**: `GoStringOwn`, persistent `GoStringRO`, `GoSliceOwn`,
     `GoByteSliceOwn`, `GoSlice64Own`, plus `flatMap leBytes64` length, `readSlice`, and
     `word64OfBytesLE` indexing lemmas.
  5. **Closures (`x26` `ctxt`) & Interfaces (`itab` + `data`)**: `GoClosureOwn`, `GoClosure1Own`,
     persistent `GoClosure1RO`, and persistent `GoIfaceMethod0RO` / `GoIfaceMethodRO`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.V5

open AsmCore AtomSep AtomSep.Pure AtomSep.IPM

/-! ## 1. Go Goroutine Stack-Split Guard (`x28 = g`, offset `+0x10 = g.stackguard0`) -/

/-- Exclusive ownership of `g.stackguard0` (`*(uint64*)(g + 0x10)`). -/
@[expose] def GoStackGuard (g guard : BitVec 64) : SepProp :=
  ptsToU64 (g + 0x10#64) .full guard

/-- Persistent read-only view of `g.stackguard0` (`*(uint64*)(g + 0x10)`). -/
@[expose] def GoStackGuardRO (g guard : BitVec 64) : SepProp :=
  ptsTo (g + 0x10#64) .discarded (leBytes64 guard)

instance instSepPersistentGoStackGuardRO (g guard : BitVec 64) :
    SepPersistent (GoStackGuardRO g guard) :=
  sepPersistent_ptsTo_discarded (g + 0x10#64) (leBytes64 guard)

instance instIsPersistentGoStackGuardRO (g guard : BitVec 64) :
    IsPersistent (GoStackGuardRO g guard) :=
  ⟨instSepPersistentGoStackGuardRO g guard⟩

instance instSepNoStopGoStackGuard (g guard : BitVec 64) :
    SepNoStop (GoStackGuard g guard) :=
  sepNoStop_ptsToU64 (g + 0x10#64) .full guard

instance instSepNoStopGoStackGuardRO (g guard : BitVec 64) :
    SepNoStop (GoStackGuardRO g guard) :=
  sepNoStop_ptsTo (g + 0x10#64) .discarded (leBytes64 guard)

/-- Small-frame stack-split branch (`CMP sp, x16; B.LS cold`): `sp ≤ guard` is false. -/
theorem goStackGuard_small_not_ls {sp guard : BitVec 64} (h : guard.toNat < sp.toNat) :
    BitVec.ule sp guard = false := by
  simp only [BitVec.ule, decide_eq_false_iff_not]; omega

/-- Prop-level `¬ (sp ≤ guard)` form of `goStackGuard_small_not_ls`. -/
theorem goStackGuard_small_not_le {sp guard : BitVec 64} (h : guard.toNat < sp.toNat) :
    ¬ (sp ≤ guard) := by
  rw [BitVec.le_def]; omega

/-- Strict-greater `BitVec.ult guard sp = true` form for inverted `B.HI` guards. -/
theorem goStackGuard_small_gt {sp guard : BitVec 64} (h : guard.toNat < sp.toNat) :
    BitVec.ult guard sp = true := by
  simp only [BitVec.ult, decide_eq_true_eq]; exact h

/-- Medium-frame stack-split branch (`SUB x17, sp, #adj; CMP x17, x16; B.LS cold`). -/
theorem goStackGuard_med_not_ls {sp adj guard : BitVec 64}
    (hadj : adj.toNat ≤ sp.toNat) (h : guard.toNat < sp.toNat - adj.toNat) :
    BitVec.ule (sp - adj) guard = false := by
  simp only [BitVec.ule, decide_eq_false_iff_not]
  have hsub : (sp - adj).toNat = sp.toNat - adj.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hadj)
  omega

/-- Prop-level `¬ (sp - adj ≤ guard)` form of `goStackGuard_med_not_ls`. -/
theorem goStackGuard_med_not_le {sp adj guard : BitVec 64}
    (hadj : adj.toNat ≤ sp.toNat) (h : guard.toNat < sp.toNat - adj.toNat) :
    ¬ (sp - adj ≤ guard) := by
  rw [BitVec.le_def]
  have hsub : (sp - adj).toNat = sp.toNat - adj.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hadj)
  omega

/-- Strict-greater `BitVec.ult guard (sp - adj) = true` form of `goStackGuard_med_not_ls`. -/
theorem goStackGuard_med_gt {sp adj guard : BitVec 64}
    (hadj : adj.toNat ≤ sp.toNat) (h : guard.toNat < sp.toNat - adj.toNat) :
    BitVec.ult guard (sp - adj) = true := by
  simp only [BitVec.ult, decide_eq_true_eq]
  have hsub : (sp - adj).toNat = sp.toNat - adj.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hadj)
  omega

/-- Large-frame underflow guard (`SUBS x17, sp, #adj; B.LO cold`): `sp < adj` is false. -/
theorem goStackGuard_large_not_lo {sp adj : BitVec 64} (hadj : adj.toNat ≤ sp.toNat) :
    BitVec.ult sp adj = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not]; omega

/-- Prop-level `¬ (sp < adj)` form of `goStackGuard_large_not_lo`. -/
theorem goStackGuard_large_not_lt {sp adj : BitVec 64} (hadj : adj.toNat ≤ sp.toNat) :
    ¬ (sp < adj) := by
  rw [BitVec.lt_def]; omega

/-- Flag-level carry-set (`C = 1`, no borrow) witness for `SUBS x17, sp, #adj`. -/
theorem goStackGuard_large_subPState_c {sp adj : BitVec 64} (hadj : adj.toNat ≤ sp.toNat) :
    (subPState sp adj).c = true := by
  rw [subPState_c, decide_eq_true_eq, BitVec.le_def]; exact hadj

/-- Large-frame second branch (`CMP x17, x16; B.LS cold`). -/
theorem goStackGuard_large_not_ls {sp adj guard : BitVec 64}
    (hadj : adj.toNat ≤ sp.toNat) (h : guard.toNat < sp.toNat - adj.toNat) :
    BitVec.ule (sp - adj) guard = false :=
  goStackGuard_med_not_ls hadj h

/-- Prop-level `¬ (sp - adj ≤ guard)` form of `goStackGuard_large_not_ls`. -/
theorem goStackGuard_large_not_le {sp adj guard : BitVec 64}
    (hadj : adj.toNat ≤ sp.toNat) (h : guard.toNat < sp.toNat - adj.toNat) :
    ¬ (sp - adj ≤ guard) :=
  goStackGuard_med_not_le hadj h

/-! ## 2. Go `runtime.writeBarrier` Fast-Path Predicates -/

/-- Exclusive ownership of `runtime.writeBarrier.enabled == 0`. -/
@[expose] def GoWriteBarrierOff (wbAddr : BitVec 64) : SepProp :=
  ptsToU32 wbAddr .full 0#32

/-- Persistent read-only view of `runtime.writeBarrier.enabled == 0`. -/
@[expose] def GoWriteBarrierOffRO (wbAddr : BitVec 64) : SepProp :=
  ptsTo wbAddr .discarded (leBytes32 0#32)

instance instSepPersistentGoWriteBarrierOffRO (wbAddr : BitVec 64) :
    SepPersistent (GoWriteBarrierOffRO wbAddr) :=
  sepPersistent_ptsTo_discarded wbAddr (leBytes32 0#32)

instance instIsPersistentGoWriteBarrierOffRO (wbAddr : BitVec 64) :
    IsPersistent (GoWriteBarrierOffRO wbAddr) :=
  ⟨instSepPersistentGoWriteBarrierOffRO wbAddr⟩

instance instSepNoStopGoWriteBarrierOff (wbAddr : BitVec 64) :
    SepNoStop (GoWriteBarrierOff wbAddr) :=
  sepNoStop_ptsToU32 wbAddr .full 0#32

instance instSepNoStopGoWriteBarrierOffRO (wbAddr : BitVec 64) :
    SepNoStop (GoWriteBarrierOffRO wbAddr) :=
  sepNoStop_ptsTo wbAddr .discarded (leBytes32 0#32)

/-! ## 3. Go `ABIInternal` Caller-Allocated Register-Arg Spill Area (`[sp + 8 .. sp + 8 + bytes)`) -/

/-- Uninitialized caller-allocated register-argument spill area `[sp + 8, sp + 8 + bytes)`. -/
@[expose] def GoAbiSpill (sp : BitVec 64) (bytes : Nat) : SepProp :=
  ptsToUninit (sp + 8#64) bytes

instance instSepNoStopGoAbiSpill (sp : BitVec 64) (bytes : Nat) :
    SepNoStop (GoAbiSpill sp bytes) :=
  sepNoStop_ptsToUninit (sp + 8#64) bytes

/-- A zero-byte spill area simplifies to `emp`. -/
@[simp] theorem GoAbiSpill.zero (sp : BitVec 64) : GoAbiSpill sp 0 = emp :=
  ptsToUninit_zero (sp + 8#64)

/-- Split `GoAbiSpill sp (m + n)` at byte offset `m`. -/
theorem GoAbiSpill.split_at (sp : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    GoAbiSpill sp (m + n) =
      (ptsToUninit (sp + 8#64) m ∗ ptsToUninit (sp + BitVec.ofNat 64 (8 + m)) n) := by
  unfold GoAbiSpill
  rw [ptsToUninit_split (sp + 8#64) m n h, AtomSep.Pure.bv64_add_ofNat sp 8 m]

/-- Split the first 8-byte spill slot `[sp + 8, sp + 16)` off `GoAbiSpill sp (8 + rest)`. -/
theorem GoAbiSpill.split_slot (sp : BitVec 64) (rest : Nat) (h : 8 + rest ≤ 2 ^ 64) :
    GoAbiSpill sp (8 + rest) =
      (ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 16#64) rest) :=
  GoAbiSpill.split_at sp 8 rest h

/-- Merge two adjacent spill slices back into `GoAbiSpill sp (m + n)`. -/
theorem GoAbiSpill.merge_at (sp : BitVec 64) (m n : Nat) :
    (ptsToUninit (sp + 8#64) m ∗ ptsToUninit (sp + BitVec.ofNat 64 (8 + m)) n) ⊢
      GoAbiSpill sp (m + n) := by
  unfold GoAbiSpill
  rw [(AtomSep.Pure.bv64_add_ofNat sp 8 m).symm]
  exact AtomSep.IPM.ptsToUninit_merge (L := instIpmLogicAtomSep)

/-- Merge `[sp + 8, sp + 16)` and `[sp + 16, sp + 16 + rest)` back into `GoAbiSpill sp (8 + rest)`. -/
theorem GoAbiSpill.merge_slot (sp : BitVec 64) (rest : Nat) :
    (ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 16#64) rest) ⊢
      GoAbiSpill sp (8 + rest) :=
  GoAbiSpill.merge_at sp 8 rest

/-- Reclaim a spilled 64-bit register argument at `[sp + 8]` (`STR x0, [sp, #8]`) into `GoAbiSpill sp 8`. -/
theorem ptsToU64_to_goAbiSpill8 (sp v : BitVec 64) :
    ptsToU64 (sp + 8#64) .full v ⊢ |==> GoAbiSpill sp 8 :=
  AtomSep.ptsToU64_to_uninit (sp + 8#64) v

/-! ## 4. Go 2-Word Strings & 3-Word Slices (Register Tuples) -/

/-- Exclusive ownership of a Go `string` `(ptr, len)` backed by `bs`. -/
@[expose] def GoStringOwn (ptr len : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length = len.toNat ∧ ptr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ptr .full bs

/-- Persistent read-only view of a Go `string` `(ptr, len)` backed by `bs`. -/
@[expose] def GoStringRO (ptr len : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length = len.toNat ∧ ptr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ptr .discarded bs

instance instSepPersistentGoStringRO (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (GoStringRO ptr len bs) := by
  unfold GoStringRO; infer_instance

instance instIsPersistentGoStringRO (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    IsPersistent (GoStringRO ptr len bs) :=
  ⟨instSepPersistentGoStringRO ptr len bs⟩

instance instSepNoStopGoStringOwn (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    SepNoStop (GoStringOwn ptr len bs) := by
  unfold GoStringOwn; infer_instance

instance instSepNoStopGoStringRO (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    SepNoStop (GoStringRO ptr len bs) := by
  unfold GoStringRO; infer_instance

/-- Freeze an exclusively owned Go string into persistent `GoStringRO`. -/
theorem GoStringOwn.freeze (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    GoStringOwn ptr len bs ⊢ |==> GoStringRO ptr len bs := by
  unfold GoStringOwn GoStringRO
  refine Entails.trans (sepConj_mono (Entails.refl _) (ptsTo_persist ptr .full bs)) ?_
  rw [sepConj_comm (⌜_⌝) (|==> _), sepConj_comm (⌜_⌝) (ptsTo ptr .discarded bs)]
  exact bupd_frame_r _ _

/-- Exclusive ownership of a Go 3-word slice `(ptr, len, cap)` with element size `elemSize`. -/
@[expose] def GoSliceOwn (ptr len cap : BitVec 64) (elemSize : Nat) (bs : List (BitVec 8)) :
    SepProp :=
  ⌜len.toNat ≤ cap.toNat ∧ bs.length = len.toNat * elemSize ∧
    ptr.toNat + cap.toNat * elemSize < 2 ^ 64⌝ ∗
  ptsTo ptr .full bs ∗
  ptsToUninit (ptr + BitVec.ofNat 64 (len.toNat * elemSize)) ((cap.toNat - len.toNat) * elemSize)

/-- Exclusive ownership of a Go `[]byte` slice `(ptr, len, cap)`. -/
@[expose] def GoByteSliceOwn (ptr len cap : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  GoSliceOwn ptr len cap 1 bs

/-- Exclusive ownership of a Go `[]uint64` / `[]int64` slice `(ptr, len, cap)`. -/
@[expose] def GoSlice64Own (ptr len cap : BitVec 64) (elems : List (BitVec 64)) : SepProp :=
  GoSliceOwn ptr len cap 8 (elems.flatMap leBytes64)

instance instSepNoStopGoSliceOwn (ptr len cap : BitVec 64) (elemSize : Nat) (bs : List (BitVec 8)) :
    SepNoStop (GoSliceOwn ptr len cap elemSize bs) := by
  unfold GoSliceOwn; infer_instance

instance instSepNoStopGoByteSliceOwn (ptr len cap : BitVec 64) (bs : List (BitVec 8)) :
    SepNoStop (GoByteSliceOwn ptr len cap bs) :=
  instSepNoStopGoSliceOwn ptr len cap 1 bs

instance instSepNoStopGoSlice64Own (ptr len cap : BitVec 64) (elems : List (BitVec 64)) :
    SepNoStop (GoSlice64Own ptr len cap elems) :=
  instSepNoStopGoSliceOwn ptr len cap 8 (elems.flatMap leBytes64)

/-- Byte length of `elems.flatMap leBytes64` is `elems.length * 8`. -/
@[simp] theorem flatMap_leBytes64_length (elems : List (BitVec 64)) :
    (elems.flatMap leBytes64).length = elems.length * 8 := by
  induction elems with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, leBytes64_length, ih, List.length_cons]
      omega

/-- Reading the 8-byte subslice at offset `i * 8` from `elems.flatMap leBytes64` yields `leBytes64 elems[i]`. -/
theorem readSlice_flatMap_leBytes64 (elems : List (BitVec 64)) (i : Nat) (hi : i < elems.length) :
    readSlice (elems.flatMap leBytes64) (i * 8) 8 = leBytes64 elems[i] := by
  induction elems generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [Nat.zero_mul, List.flatMap_cons, List.getElem_cons_zero, readSlice,
            List.drop_zero]
          simpa only [leBytes64_length] using
            List.take_append_length (l₁ := leBytes64 x) (l₂ := xs.flatMap leBytes64)
      | succ k =>
          have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
          have hdrop :
              (List.flatMap leBytes64 (x :: xs)).drop ((k + 1) * 8) =
                (xs.flatMap leBytes64).drop (k * 8) := by
            simp only [List.flatMap_cons, List.drop_append]
            rw [List.drop_eq_nil_of_le (by rw [leBytes64_length]; omega), List.nil_append]
            have hsub : (k + 1) * 8 - (leBytes64 x).length = k * 8 := by
              rw [leBytes64_length]; omega
            rw [hsub]
          unfold readSlice
          rw [hdrop]
          exact ih k hk

/-- Commuted-offset (`8 * i`) variant of `readSlice_flatMap_leBytes64`. -/
theorem readSlice_flatMap_leBytes64_comm (elems : List (BitVec 64)) (i : Nat)
    (hi : i < elems.length) :
    readSlice (elems.flatMap leBytes64) (8 * i) 8 = leBytes64 elems[i] := by
  rw [Nat.mul_comm]; exact readSlice_flatMap_leBytes64 elems i hi

/-- Decoding a little-endian 64-bit word at offset `i * 8` from `elems.flatMap leBytes64` yields `elems[i]`. -/
theorem word64OfBytesLE_flatMap_leBytes64 (elems : List (BitVec 64)) (i : Nat)
    (hi : i < elems.length) :
    word64OfBytesLE (elems.flatMap leBytes64) (i * 8) = elems[i] := by
  have hfit : i * 8 + 8 ≤ (elems.flatMap leBytes64).length := by
    rw [flatMap_leBytes64_length]; omega
  have hle : leBytes64 (word64OfBytesLE (elems.flatMap leBytes64) (i * 8)) = leBytes64 elems[i] := by
    rw [leBytes64_word64OfBytesLE_eq_readSlice hfit, readSlice_flatMap_leBytes64 elems i hi]
  simpa only [word64OfBytesLE_leBytes64] using congrArg (fun bs => word64OfBytesLE bs 0) hle

/-- Commuted-offset (`8 * i`) variant of `word64OfBytesLE_flatMap_leBytes64`. -/
theorem word64OfBytesLE_flatMap_leBytes64_comm (elems : List (BitVec 64)) (i : Nat)
    (hi : i < elems.length) :
    word64OfBytesLE (elems.flatMap leBytes64) (8 * i) = elems[i] := by
  rw [Nat.mul_comm]; exact word64OfBytesLE_flatMap_leBytes64 elems i hi

/-- Pure length and address-range invariants implied by `GoSlice64Own`. -/
theorem GoSlice64Own.pure_facts {ptr len cap : BitVec 64} {elems : List (BitVec 64)} :
    GoSlice64Own ptr len cap elems ⊢
      ⌜len.toNat ≤ cap.toNat ∧ elems.length = len.toNat ∧ ptr.toNat + cap.toNat * 8 < 2 ^ 64⌝ := by
  unfold GoSlice64Own GoSliceOwn
  refine pure_sepConj_elim_left fun h => Entails.trans (affine_elim _) (pure_intro ?_)
  have hlen : (elems.flatMap leBytes64).length = elems.length * 8 := flatMap_leBytes64_length elems
  omega

/-! ## 5. Go Closures (`x26` `ctxt`) & Interfaces (`itab` + `data`) -/

/-- Exclusive ownership of a Go closure object at `ctxt` (`x26`): `{fnPtr, captures...}`. -/
@[expose] def GoClosureOwn (ctxt fnPtr : BitVec 64) (captures : List (BitVec 8)) : SepProp :=
  ptsToU64 ctxt .full fnPtr ∗ ptsTo (ctxt + 8#64) .full captures

/-- Exclusive ownership of a single-capture 64-bit Go closure at `ctxt` (`{fnPtr, cap0}`). -/
@[expose] def GoClosure1Own (ctxt fnPtr cap0 : BitVec 64) : SepProp :=
  ptsToU64 ctxt .full fnPtr ∗ ptsToU64 (ctxt + 8#64) .full cap0

/-- Persistent read-only view of a single-capture 64-bit Go closure at `ctxt` (`{fnPtr, cap0}`). -/
@[expose] def GoClosure1RO (ctxt fnPtr cap0 : BitVec 64) : SepProp :=
  ptsTo ctxt .discarded (leBytes64 fnPtr) ∗ ptsTo (ctxt + 8#64) .discarded (leBytes64 cap0)

instance instSepPersistentGoClosure1RO (ctxt fnPtr cap0 : BitVec 64) :
    SepPersistent (GoClosure1RO ctxt fnPtr cap0) := by
  unfold GoClosure1RO; infer_instance

instance instIsPersistentGoClosure1RO (ctxt fnPtr cap0 : BitVec 64) :
    IsPersistent (GoClosure1RO ctxt fnPtr cap0) :=
  ⟨instSepPersistentGoClosure1RO ctxt fnPtr cap0⟩

instance instSepNoStopGoClosureOwn (ctxt fnPtr : BitVec 64) (captures : List (BitVec 8)) :
    SepNoStop (GoClosureOwn ctxt fnPtr captures) := by
  unfold GoClosureOwn; infer_instance

instance instSepNoStopGoClosure1Own (ctxt fnPtr cap0 : BitVec 64) :
    SepNoStop (GoClosure1Own ctxt fnPtr cap0) := by
  unfold GoClosure1Own; infer_instance

instance instSepNoStopGoClosure1RO (ctxt fnPtr cap0 : BitVec 64) :
    SepNoStop (GoClosure1RO ctxt fnPtr cap0) := by
  unfold GoClosure1RO; infer_instance

/-- Persistent read-only view of Go `runtime.itab.fun[0]` at offset `+24` (`0x18`). -/
@[expose] def GoIfaceMethod0RO (itab method0 : BitVec 64) : SepProp :=
  ptsTo (itab + 24#64) .discarded (leBytes64 method0)

instance instSepPersistentGoIfaceMethod0RO (itab method0 : BitVec 64) :
    SepPersistent (GoIfaceMethod0RO itab method0) :=
  sepPersistent_ptsTo_discarded (itab + 24#64) (leBytes64 method0)

instance instIsPersistentGoIfaceMethod0RO (itab method0 : BitVec 64) :
    IsPersistent (GoIfaceMethod0RO itab method0) :=
  ⟨instSepPersistentGoIfaceMethod0RO itab method0⟩

instance instSepNoStopGoIfaceMethod0RO (itab method0 : BitVec 64) :
    SepNoStop (GoIfaceMethod0RO itab method0) :=
  sepNoStop_ptsTo (itab + 24#64) .discarded (leBytes64 method0)

/-- Persistent read-only view of Go `runtime.itab.fun[idx]` at offset `+(24 + idx * 8)`. -/
@[expose] def GoIfaceMethodRO (itab : BitVec 64) (idx : Nat) (method : BitVec 64) : SepProp :=
  ptsTo (itab + BitVec.ofNat 64 (24 + idx * 8)) .discarded (leBytes64 method)

instance instSepPersistentGoIfaceMethodRO (itab : BitVec 64) (idx : Nat) (method : BitVec 64) :
    SepPersistent (GoIfaceMethodRO itab idx method) :=
  sepPersistent_ptsTo_discarded (itab + BitVec.ofNat 64 (24 + idx * 8)) (leBytes64 method)

instance instIsPersistentGoIfaceMethodRO (itab : BitVec 64) (idx : Nat) (method : BitVec 64) :
    IsPersistent (GoIfaceMethodRO itab idx method) :=
  ⟨instSepPersistentGoIfaceMethodRO itab idx method⟩

instance instSepNoStopGoIfaceMethodRO (itab : BitVec 64) (idx : Nat) (method : BitVec 64) :
    SepNoStop (GoIfaceMethodRO itab idx method) :=
  sepNoStop_ptsTo (itab + BitVec.ofNat 64 (24 + idx * 8)) .discarded (leBytes64 method)

/-- Index-0 specialization `GoIfaceMethodRO itab 0 method = GoIfaceMethod0RO itab method`. -/
@[simp] theorem GoIfaceMethodRO_zero (itab method : BitVec 64) :
    GoIfaceMethodRO itab 0 method = GoIfaceMethod0RO itab method := rfl

end ProofLib.Arm64.V5
