/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces

/-!
# Musl `memset` Proof (`VerifiedLibraries.Musl.Proofs.Memset`)

Verifies `memsetAtom` (`cbz`, byte-fill loop, `ret`) against `memsetUninitSpec` and `memsetSpec`,
and registers `@[fn_spec "memset"]` contracts.
-/

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

private theorem ofNat_succ_eq_add_one (k : Nat) :
    BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

private theorem add_one_add_ofNat (cur : BitVec 64) (k : Nat) :
    (cur + 1#64) + BitVec.ofNat 64 k = cur + BitVec.ofNat 64 (1 + k) := by
  have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
  rw [h1, Carbon.atomAddr_add_off_add]

private theorem toNat_add_one_eq {cur : BitVec 64} (h : cur.toNat + 1 < 2 ^ 64) :
    (cur + 1#64).toNat = cur.toNat + 1 := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt h]

private theorem ofNat_ne_zero_of_lt {k : Nat} (hk0 : 0 < k) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k ≠ 0#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.zero_mod] at ht
  omega

private theorem memset_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (extra : Nat) (cur : BitVec 64) (ps : PState) (rb : MachineRegs) (R : SepProp)
    (post : BitVec 64 → SepProp)
    (hcur : cur.toNat + (extra + 1) ≤ 2 ^ 64)
    (hcont : ∀ ps' : PState,
      Reaches onExit (pl.atomAddr memsetAtom.id + 28#64)
        (CodeAtomLoaded memsetAtom pl ∗
          regsOwn { rb with x2 := 0#64, x8 := cur + BitVec.ofNat 64 (extra + 1), pstate := ps' } ∗
          ptsTo cur .full (List.replicate (extra + 1) (rb.x1.truncate 8)) ∗ R)
        post) :
    Reaches onExit (pl.atomAddr memsetAtom.id + 16#64)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x2 := BitVec.ofNat 64 (extra + 1), x8 := cur, pstate := ps } ∗
        ptsToUninit cur (extra + 1) ∗ R)
      post := by
  induction extra generalizing cur ps R with
  | zero =>
    sym_steps 3
    exact hcont (subPState 1#64 1#64)
  | succ extra ih =>
    have h1 : 1 + (extra + 1) ≤ 2 ^ 64 :=
      Nat.le_trans (by omega : 1 + (extra + 1) ≤ cur.toNat + (extra + 1 + 1)) hcur
    have hsplit : ptsToUninit cur (extra + 1 + 1) =
        (ptsToUninit cur 1 ∗ ptsToUninit (cur + 1#64) (extra + 1)) := by
      have heq : extra + 1 + 1 = 1 + (extra + 1) := by omega
      rw [heq]
      exact ptsToUninit_add h1
    rw [hsplit, ofNat_succ_eq_add_one (extra + 1)]
    sym_steps 2
    sym_branch hne
    · have harr :
          (CodeAtomLoaded memsetAtom pl ∗
            regsOwn
              { rb with x2 := BitVec.ofNat 64 (extra + 1), x8 := cur + 1#64,
                        pstate := subPState (BitVec.ofNat 64 (extra + 1) + 1#64) 1#64 } ∗
            ptsTo cur .full [rb.x1.truncate 8] ∗
            ptsToUninit (cur + 1#64) (extra + 1) ∗ R) =
          (CodeAtomLoaded memsetAtom pl ∗
            regsOwn
              { rb with x2 := BitVec.ofNat 64 (extra + 1), x8 := cur + 1#64,
                        pstate := subPState (BitVec.ofNat 64 (extra + 1) + 1#64) 1#64 } ∗
            ptsToUninit (cur + 1#64) (extra + 1) ∗
            (ptsTo cur .full [rb.x1.truncate 8] ∗ R)) := by
        sep_perm
      rw [harr]
      have hcur_lt : cur.toNat + 1 < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by omega : cur.toNat + 1 < cur.toNat + (extra + 1 + 1)) hcur
      have hcur' : (cur + 1#64).toNat + (extra + 1) ≤ 2 ^ 64 := by
        rw [toNat_add_one_eq hcur_lt]
        exact Nat.le_trans (by omega : (cur.toNat + 1) + (extra + 1) ≤ cur.toNat + (extra + 1 + 1)) hcur
      refine ih (cur + 1#64) (subPState (BitVec.ofNat 64 (extra + 1) + 1#64) 1#64)
        (ptsTo cur .full [rb.x1.truncate 8] ∗ R) hcur' fun ps' => ?_
      have hlen_app : ([rb.x1.truncate 8]).length + (List.replicate (extra + 1) (rb.x1.truncate 8)).length ≤ 2 ^ 64 := by
        simpa [List.length_replicate] using h1
      have hcomb := ptsTo_append (addr := cur) (dq := .full)
        (bs1 := [rb.x1.truncate 8]) (bs2 := List.replicate (extra + 1) (rb.x1.truncate 8)) hlen_app
      have hrep : [rb.x1.truncate 8] ++ List.replicate (extra + 1) (rb.x1.truncate 8) =
          List.replicate (extra + 1 + 1) (rb.x1.truncate 8) := by
        rw [List.singleton_append, ← List.replicate_succ]
      have hadd_eq : 1 + (extra + 1) = extra + 1 + 1 := by omega
      have hpost_arr :
          (CodeAtomLoaded memsetAtom pl ∗
            regsOwn
              { rb with x2 := 0#64, x8 := (cur + 1#64) + BitVec.ofNat 64 (extra + 1),
                        pstate := ps' } ∗
            ptsTo (cur + 1#64) .full (List.replicate (extra + 1) (rb.x1.truncate 8)) ∗
            (ptsTo cur .full [rb.x1.truncate 8] ∗ R)) =
          (CodeAtomLoaded memsetAtom pl ∗
            regsOwn
              { rb with x2 := 0#64, x8 := cur + BitVec.ofNat 64 (extra + 1 + 1),
                        pstate := ps' } ∗
            ptsTo cur .full (List.replicate (extra + 1 + 1) (rb.x1.truncate 8)) ∗ R) := by
        rw [add_one_add_ofNat, hadd_eq]
        have hcomb' :
            (ptsTo cur .full [rb.x1.truncate 8] ∗
              ptsTo (cur + 1#64) .full (List.replicate (extra + 1) (rb.x1.truncate 8))) =
            ptsTo cur .full (List.replicate (extra + 1 + 1) (rb.x1.truncate 8)) := by
          simpa [hrep] using hcomb.symm
        rw [← hcomb']
        sep_perm
      rw [hpost_arr]
      exact hcont ps'
    · exfalso
      have heq1 : BitVec.ofNat 64 (extra + 1) + 1#64 = 1#64 := by
        simpa [bne_eq_false_iff_eq] using hne
      have heq0 : BitVec.ofNat 64 (extra + 1) = 0#64 := by
        have hsub := congrArg (fun v => v - 1#64) heq1
        simpa [BitVec.add_sub_cancel] using hsub
      have hlt64 : extra + 1 < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by omega : extra + 1 < cur.toNat + (extra + 1 + 1)) hcur
      exact ofNat_ne_zero_of_lt (by omega) hlt64 heq0

/-- `memsetAtom` satisfies `memsetUninitSpec`. -/
theorem memset_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [memsetUninitSpec]
  have hpre :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)) =
      (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
          ptsToUninit rb.x0 rb.x2.toNat)) := by
    sep_perm
  rw [hpre]
  refine Reaches.pure_left fun hbound => ?_
  sym_branch hzero
  · have hx2 : rb.x2 = 0#64 := LawfulBEq.eq_of_beq hzero
    rw [hx2]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero, ptsToUninit_zero, ptsTo_nil]
    sym_ret
  · have hpos : 0 < rb.x2.toNat := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hx2 : rb.x2 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hz)
      rw [hx2] at hzero
      contradiction
    obtain ⟨extra, hextra⟩ : ∃ extra, rb.x2.toNat = extra + 1 := ⟨rb.x2.toNat - 1, by omega⟩
    have hx2_eq : rb.x2 = BitVec.ofNat 64 (extra + 1) := by
      rw [← hextra, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    sym_stack_alloc 16
    sym_steps 3
    rw [hextra, hx2_eq]
    have hbound' : rb.x0.toNat + (extra + 1) ≤ 2 ^ 64 := by rwa [← hextra]
    let rbLoop : MachineRegs :=
      { rb with x2 := BitVec.ofNat 64 (extra + 1), x8 := rb.x0,
                x29 := rb.sp - 16#64,
                sp := rb.sp - 16#64 }
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rbLoop with x2 := BitVec.ofNat 64 (extra + 1), x8 := rb.x0, pstate := rb.pstate } ∗
        ptsToUninit rb.x0 (extra + 1) ∗
        (ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          StackBelow (rb.sp - 16#64) 0))
      (by dsimp only [rbLoop]; sep_cancel) ?_
    refine memset_loop onExit pl extra rb.x0 rb.pstate rbLoop
      (ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        StackBelow (rb.sp - 16#64) 0) _ hbound' fun ps' => ?_
    dsimp only [rbLoop]
    sym_steps 1
    sym_stack_free
    sym_ret

/-- `memsetAtom` satisfies `memsetSpec oldBs`. -/
theorem memset_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  intro rb cap hsp hcap
  dsimp only [memsetSpec]
  have hpre :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 .full oldBs)) =
      (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full oldBs)) := by
    sep_perm
  rw [hpre]
  refine Reaches.pure_left fun ⟨hlen, hbound⟩ => ?_
  have hupd :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full oldBs) ⊢
      |==> (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)) := by
    rw [← hlen]
    sep_frame
  exact Reaches.bupd_left hupd (memset_uninit_atom_ok onExit pl rb cap hsp hcap)

@[fn_spec "memset"]
theorem memset_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  rw [hsym]
  exact memset_uninit_atom_ok onExit pl

@[fn_spec "memset"]
theorem memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  rw [hsym]
  exact memset_atom_ok onExit pl oldBs

end VerifiedLibraries.Musl
