/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.Shared.Interfaces
public import CaseStudies.Ryu.Generated.RyuAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import CaseStudies.Ryu.Generated.MemmoveDecomp

/-!
# Verification of `memmove` (`CaseStudies.Ryu.Proofs.V2.Memmove`)

- **Role:** `Role::Proof` (untrusted).
- **Architecture:** Proves both the backward (`dst > src`) and forward (`dst ≤ src`) byte loops
  in ProofLib V5 Tier-1 `BufReaches` (`Mem2RegPlan.empty`, single `BufCell.init`) over `memmove_l2`,
  then exports `memmove_atom_ok` via `abiCallOk_of_funcIR_buf_noTpidr_conseq`.
- **Exports:**
  - `memmove_atom_ok`: `AbiCallOk` for `memmoveAtom` against `memmoveSpec`.
  - `memmove_sym_ok`: `@[fn_spec "memmove"]` wrapper derived via `#derive_fn_specs`.
  - `ryuMemmoveIface`: `RyuMemmoveIface` instance backed by `CodeAtomLoaded memmoveAtom pl`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open CaseStudies.Ryu.Generated.MemmoveDecomp

/-! ## 1. Pure List & BitVec Helpers -/

private theorem listMove_zero (bs : List (BitVec 8)) (dstOff srcOff : Nat) :
    listMove bs dstOff srcOff 0 = bs := by
  simp [listMove, AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice]

private theorem listMove_getElem {bs : List (BitVec 8)} {dstOff srcOff len i : Nat}
    (hdst : dstOff + len ≤ bs.length) (hsrc : srcOff + len ≤ bs.length)
    (hi : i < (listMove bs dstOff srcOff len).length) :
    (listMove bs dstOff srcOff len)[i] =
      if hlt : dstOff ≤ i ∧ i < dstOff + len then bs[srcOff + (i - dstOff)]'(by omega)
      else bs[i]'(by have := listMove_length hdst hsrc; omega) := by
  have hlen := listMove_length hdst hsrc
  have hrlen := AtomSep.Pure.readSlice_length hsrc
  have heq : (listMove bs dstOff srcOff len)[i] =
      ((bs.take dstOff ++ AtomSep.Pure.readSlice bs srcOff len) ++ bs.drop (dstOff + len))[i]'(by
        simp [hrlen]; omega) := by simp only [listMove, AtomSep.Pure.writeSlice, hrlen]
  rw [heq]
  by_cases h1 : i < dstOff
  · rw [dite_eq_right (by omega), List.getElem_append_left (by simp [hrlen]; omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
  · by_cases h2 : i < dstOff + len
    · rw [dite_eq_left (by omega), List.getElem_append_left (by simp [hrlen]; omega),
          List.getElem_append_right (by simp; omega)]
      simp [AtomSep.Pure.readSlice, Nat.min_eq_left (by omega : dstOff ≤ bs.length)]
    · rw [dite_eq_right (by omega), List.getElem_append_right (by simp [hrlen]; omega)]
      simp [hrlen, Nat.min_eq_left (by omega : dstOff ≤ bs.length),
            Nat.add_sub_cancel' (by omega : dstOff + len ≤ i)]

private theorem listMove_step_bwd {bs : List (BitVec 8)} {dstOff srcOff k : Nat}
    (hord : srcOff ≤ dstOff)
    (hdst : dstOff + (k + 1) ≤ bs.length) (hsrc : srcOff + (k + 1) ≤ bs.length) :
    listMove (bs.set (dstOff + k) (bs[srcOff + k]'(by omega)))
      dstOff srcOff k = listMove bs dstOff srcOff (k + 1) := by
  apply List.ext_getElem
  · rw [listMove_length (by simp; omega) (by simp; omega), listMove_length hdst hsrc, List.length_set]
  · intro i hi1 hi2
    have hibs : i < bs.length := by have := listMove_length hdst hsrc; omega
    rw [listMove_getElem (by simp; omega) (by simp; omega) hi1, listMove_getElem hdst hsrc hi2]
    by_cases hlt1 : dstOff ≤ i ∧ i < dstOff + k
    · rw [dite_eq_left hlt1, dite_eq_left (by omega), List.getElem_set_ne (by omega)]
    · by_cases heq : i = dstOff + k
      · rw [dite_eq_right hlt1, dite_eq_left (by omega)]; simp [heq]
      · rw [dite_eq_right hlt1, dite_eq_right (by omega), List.getElem_set_ne (by omega)]

private theorem listMove_step_fwd {bs : List (BitVec 8)} {dstOff srcOff k : Nat}
    (hord : dstOff ≤ srcOff)
    (hdst : dstOff + (k + 1) ≤ bs.length) (hsrc : srcOff + (k + 1) ≤ bs.length) :
    listMove (bs.set dstOff (bs[srcOff]'(by omega)))
      (dstOff + 1) (srcOff + 1) k = listMove bs dstOff srcOff (k + 1) := by
  apply List.ext_getElem
  · rw [listMove_length (by simp; omega) (by simp; omega), listMove_length hdst hsrc, List.length_set]
  · intro i hi1 hi2
    have hibs : i < bs.length := by have := listMove_length hdst hsrc; omega
    rw [listMove_getElem (by simp; omega) (by simp; omega) hi1, listMove_getElem hdst hsrc hi2]
    by_cases hlt1 : dstOff + 1 ≤ i ∧ i < dstOff + 1 + k
    · rw [dite_eq_left hlt1, dite_eq_left (by omega), List.getElem_set_ne (by omega)]
      congr 1; omega
    · by_cases heq : i = dstOff
      · rw [dite_eq_right hlt1, dite_eq_left (by omega)]; simp [heq]
      · rw [dite_eq_right hlt1, dite_eq_right (by omega), List.getElem_set_ne (by omega)]

private theorem bv64_sub_one_add_succ (buf : BitVec 64) (off k : Nat) :
    (buf + BitVec.ofNat 64 off - 1#64) + BitVec.ofNat 64 (k + 1) = buf + BitVec.ofNat 64 (off + k) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem bv64_ofNat_succ_sub_one (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-! ## 2. ProofLib V5 Tier-1 `BufReaches` Machine-Code Proof -/

/-- `memmoveAtom` satisfies `memmoveSpec buf bs dstOff srcOff` for arbitrary overlap. -/
theorem memmove_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (bs : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl) (memmoveSpec buf bs dstOff srcOff) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  have hVen : CodeAtomLoaded memmoveAtom pl ⊢ AtomVeneersLoaded memmoveAtom pl :=
    Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_elim_right _ _)
        (atomVeneersLoaded_of_relocs (atom := memmoveAtom) (pl := pl) fun _ hr _ => by cases hr))
  have hLower := memmove_lowerSound onExit pl (CodeAtomLoaded memmoveAtom pl) envCtx
    (Entails.refl _) hVen
  let v4Spec : V4CallSpec SepProp :=
    mkV4GprSpec memmove_l2.cc 3 1
      (fun xs => match xs with
        | [a0, a1, a2] => (memmoveSpec buf bs dstOff srcOff).pre { x0 := a0, x1 := a1, x2 := a2 }
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [a0, a1, a2], [r0] =>
            (memmoveSpec buf bs dstOff srcOff).post { x0 := a0, x1 := a1, x2 := a2 } { x0 := r0 }
        | _, _ => ⌜False⌝)
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty memmove_l2) rfl (Nat.le_refl _) hLower v4Spec
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun args ab => ?_
  refine matchGprList_elim3 (Q := fun vs => BufWitness (promoteFn memmove_l2 Mem2RegPlan.empty)
    envCtx.symAddr ab 0#64 memmove_l2.entry vs (initRegs Mem2RegPlan.empty) (v4Spec.post vs))
    fun a0 a1 a2 => ?_
  dsimp only [memmoveSpec]
  refine pure_sepConj_elim_left fun ⟨ha0, ha1, hdst, hsrc, hbuf⟩ => ?_
  let pfn := promoteFn memmove_l2 Mem2RegPlan.empty
  let finalBs := listMove bs dstOff srcOff a2.toNat
  let Exit : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 a0] nrs) ∧ m' = [.init buf .full finalBs]
  have htoNat : ∀ off, off < bs.length → (buf + BitVec.ofNat 64 off).toNat = buf.toNat + off := by
    intro off ho; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha2eq : a2 = BitVec.ofNat 64 a2.toNat := by apply BitVec.eq_of_toNat_eq; simp
  have ha2lt : a2.toNat < 2 ^ 64 := a2.isLt
  have hReach : BufReaches pfn envCtx.symAddr ab 0#64 Exit memmove_l2.entry
      [.int .w64 a0, .int .w64 a1, .int .w64 a2] (initRegs Mem2RegPlan.empty)
      [.init buf .full bs] := by
    buf_enter
    buf_pure
    buf_branch
    · -- Forward branch (`a0 ≤ a1` → Block 5)
      rename_i hle
      buf_enter; buf_pure; buf_branch
      · rename_i hz
        have ha20 : a2.toNat = 0 := by
          have h := beq_iff_eq.mp hz; simp [h]
        buf_enter; buf_ret
        exact ⟨⟨[], rfl⟩, by simp [finalBs, ha20, listMove_zero]⟩
      · rename_i hnz
        have hpos : 0 < a2.toNat :=
          Nat.pos_of_ne_zero fun h0 => hnz (by
            have ha20 : a2 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
            simp [ha20])
        have hord0 : dstOff ≤ srcOff := by
          have hnat : a0.toNat ≤ a1.toNat := by
            rw [BitVec.ule_eq_decide] at hle; exact of_decide_eq_true hle
          rw [ha0, ha1, htoNat dstOff (by omega), htoNat srcOff (by omega)] at hnat; omega
        buf_enter; buf_pure
        have hLoopFwd : ∀ (n : Nat) (vs : List Val) (rs : RegEnv) (m : BufMem),
            (∃ (curBs : List (BitVec 8)) (d s : Nat),
              0 < n ∧ n ≤ a2.toNat ∧ d ≤ s ∧ d + n ≤ curBs.length ∧ s + n ≤ curBs.length ∧
              curBs.length = bs.length ∧ listMove curBs d s n = finalBs ∧
              vs = [.int .w64 a0, .int .w64 (buf + BitVec.ofNat 64 s),
                    .int .w64 (BitVec.ofNat 64 n), .int .w64 (buf + BitVec.ofNat 64 d)] ∧
              m = [.init buf .full curBs]) →
            BufReaches pfn envCtx.symAddr ab 0#64 Exit 7 vs rs m := by
          refine BufReaches.loop_nat 7
            (fun n vs _ m => ∃ (curBs : List (BitVec 8)) (d s : Nat),
              0 < n ∧ n ≤ a2.toNat ∧ d ≤ s ∧ d + n ≤ curBs.length ∧ s + n ≤ curBs.length ∧
              curBs.length = bs.length ∧ listMove curBs d s n = finalBs ∧
              vs = [.int .w64 a0, .int .w64 (buf + BitVec.ofNat 64 s),
                    .int .w64 (BitVec.ofNat 64 n), .int .w64 (buf + BitVec.ofNat 64 d)] ∧
              m = [.init buf .full curBs])
            Exit fun n vs rs m ih hInv => ?_
          rcases hInv with ⟨curBs, d, s, hn_pos, hn_le, hord, hd, hs, hlen, hmove, rfl, rfl⟩
          rcases n with _ | k; · omega
          let b := curBs[s]'(by omega)
          buf_enter
          buf_pure
          buf_load 0
          · exact BufCell.read_init_w8 buf .full curBs s (by omega) (by omega)
          buf_pure
          buf_store 0
          · exact BufCell.write_init_w8 buf curBs d b (by omega) (by omega)
          buf_pure
          buf_branch
          · rename_i hcont
            have hk_ne0 : k ≠ 0 := by
              intro hk0; subst hk0; simp at hcont
            have hptr_d : buf + BitVec.ofNat 64 d + 1#64 = buf + BitVec.ofNat 64 (d + 1) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have hptr_s : buf + BitVec.ofNat 64 s + 1#64 = buf + BitVec.ofNat 64 (s + 1) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [hptr_d, hptr_s, bv64_ofNat_succ_sub_one]
            exact ih k (by omega) _ rs _
              ⟨curBs.set d b, d + 1, s + 1, by omega, by omega, by omega,
               by simp; omega, by simp; omega, by simp [hlen],
               by rw [listMove_step_fwd hord hd hs, hmove], rfl, rfl⟩
          · rename_i hdone
            have hk0 : k = 0 := Classical.byContradiction fun hne => by
              have hne1 : BitVec.ofNat 64 (k + 1) ≠ 1#64 := by
                intro h1
                have htn := congrArg BitVec.toNat h1
                simp only [BitVec.toNat_ofNat] at htn; omega
              exact hdone (by simp [hne1])
            subst hk0
            have hfin : curBs.set d b = finalBs := by
              rw [← listMove_zero (curBs.set d b) (d + 1) (s + 1),
                  listMove_step_fwd hord hd hs, hmove]
            buf_enter; buf_ret
            exact ⟨⟨rs, rfl⟩, by rw [hfin]⟩
        exact hLoopFwd a2.toNat _ [] _
          ⟨bs, dstOff, srcOff, hpos, Nat.le_refl _, hord0, hdst, hsrc, rfl, rfl,
           by simp [ha0, ha1, ← ha2eq], rfl⟩
    · -- Backward branch (`a1 < a0` → Block 1)
      rename_i hgt
      buf_enter; buf_pure; buf_branch
      · rename_i hz
        have ha20 : a2.toNat = 0 := by
          have h := beq_iff_eq.mp hz; simp [h]
        buf_enter; buf_ret
        exact ⟨⟨[], rfl⟩, by simp [finalBs, ha20, listMove_zero]⟩
      · rename_i hnz
        have hpos : 0 < a2.toNat :=
          Nat.pos_of_ne_zero fun h0 => hnz (by
            have ha20 : a2 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
            simp [ha20])
        have hord : srcOff ≤ dstOff := by
          have hnat : ¬ (a0.toNat ≤ a1.toNat) := by
            rw [BitVec.ule_eq_decide] at hgt; exact fun h => hgt (decide_eq_true h)
          rw [ha0, ha1, htoNat dstOff (by omega), htoNat srcOff (by omega)] at hnat; omega
        buf_enter; buf_pure
        have hLoopBwd : ∀ (n : Nat) (vs : List Val) (rs : RegEnv) (m : BufMem),
            (∃ (curBs : List (BitVec 8)),
              0 < n ∧ n ≤ a2.toNat ∧ curBs.length = bs.length ∧
              listMove curBs dstOff srcOff n = finalBs ∧
              vs = [.int .w64 a0, .int .w64 (BitVec.ofNat 64 n),
                    .int .w64 (buf + BitVec.ofNat 64 srcOff - 1#64),
                    .int .w64 (buf + BitVec.ofNat 64 dstOff - 1#64)] ∧
              m = [.init buf .full curBs]) →
            BufReaches pfn envCtx.symAddr ab 0#64 Exit 3 vs rs m := by
          refine BufReaches.loop_nat 3
            (fun n vs _ m => ∃ (curBs : List (BitVec 8)),
              0 < n ∧ n ≤ a2.toNat ∧ curBs.length = bs.length ∧
              listMove curBs dstOff srcOff n = finalBs ∧
              vs = [.int .w64 a0, .int .w64 (BitVec.ofNat 64 n),
                    .int .w64 (buf + BitVec.ofNat 64 srcOff - 1#64),
                    .int .w64 (buf + BitVec.ofNat 64 dstOff - 1#64)] ∧
              m = [.init buf .full curBs])
            Exit fun n vs rs m ih hInv => ?_
          rcases hInv with ⟨curBs, hn_pos, hn_le, hlen, hmove, rfl, rfl⟩
          rcases n with _ | k; · omega
          let b := curBs[srcOff + k]'(by omega)
          buf_enter
          buf_pure
          rw [bv64_sub_one_add_succ]
          buf_load 0
          · exact BufCell.read_init_w8 buf .full curBs (srcOff + k) (by omega) (by omega)
          buf_pure
          rw [bv64_sub_one_add_succ]
          buf_store 0
          · exact BufCell.write_init_w8 buf curBs (dstOff + k) b (by omega) (by omega)
          buf_pure
          buf_branch
          · rename_i hcont
            have hk_ne0 : k ≠ 0 := by
              intro hk0; subst hk0; simp at hcont
            rw [bv64_ofNat_succ_sub_one]
            exact ih k (by omega) _ rs _
              ⟨curBs.set (dstOff + k) b, by omega, by omega, by simp [hlen],
               by rw [listMove_step_bwd hord (by omega) (by omega), hmove], rfl, rfl⟩
          · rename_i hdone
            have hk0 : k = 0 := Classical.byContradiction fun hne => by
              have hne1 : BitVec.ofNat 64 (k + 1) ≠ 1#64 := by
                intro h1
                have htn := congrArg BitVec.toNat h1
                simp only [BitVec.toNat_ofNat] at htn; omega
              exact hdone (by simp [hne1])
            subst hk0
            have hfin : curBs.set (dstOff + 0) b = finalBs := by
              rw [← listMove_zero (curBs.set (dstOff + 0) b) dstOff srcOff,
                  listMove_step_bwd hord (by omega) (by omega), hmove]
            buf_enter; buf_pure; buf_enter; buf_ret
            exact ⟨⟨rs, rfl⟩, by rw [hfin]⟩
        exact hLoopBwd a2.toNat _ [] _
          ⟨bs, hpos, Nat.le_refl _, rfl, rfl, by simp [ha0, ha1, ← ha2eq], rfl⟩
  refine bufWitness_intro (m₀ := [.init buf .full bs]) (m₁ := [.init buf .full finalBs]) (F := emp)
    hReach ?_ ?_
  · dsimp only [interpBufMem, interpBufCell, arm64V4Arch, instIpmLogicAtomSep]
    exact Entails.of_eq (by sep_perm)
  · dsimp only [v4Spec, mkV4GprSpec, matchGprList, memmoveSpec, interpBufMem, interpBufCell,
      arm64V4Arch, instIpmLogicAtomSep]
    refine pure_sepConj_intro_left rfl ?_
    exact Entails.of_eq (by sep_perm)

#derive_fn_specs sym "memmove" from memmove_atom_ok

/-- Existential `RyuMemmoveIface` instance backed by `CodeAtomLoaded memmoveAtom pl`. -/
@[expose] def ryuMemmoveIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id := by rfl) :
    RyuMemmoveIface onExit (pl.symAddr "memmove") where
  Ctx := CodeAtomLoaded memmoveAtom pl
  memmove_ok := fun buf bs dstOff srcOff =>
    memmove_sym_ok buf bs dstOff srcOff hsym

end CaseStudies.Ryu.Proofs.V2

end
