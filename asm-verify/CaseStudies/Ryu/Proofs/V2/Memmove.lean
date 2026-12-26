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
import ProofLib.Arm64.VDec.V2
import CaseStudies.Ryu.Generated.MemmoveDecomp

/-!
# Verification of `memmove` (`CaseStudies.Ryu.Proofs.Memmove`)

- **Role:** `Role::Proof` (untrusted).
- **Architecture:** Proves both the backward (`dst > src`) and forward (`dst ≤ src`) byte loops
  directly in ProofLib V2 (`ProofLib.VDec.V2` + `ProofLib.IPM`) via `wpBlock_nat_loop` over
  `memmoveIR`, then exports `memmove_atom_ok` via `liftFn_abiCallOk_decompiled_noRelocs`.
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
open VDec.IR VDec.Lift VDec.V2
open CaseStudies.Ryu.Generated.MemmoveDecomp

/-! ## 1. Pure List, Slice, & BitVec Helpers -/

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
    listMove (AtomSep.Pure.writeSlice bs (dstOff + k) [bs[srcOff + k]'(by omega)])
      dstOff srcOff k = listMove bs dstOff srcOff (k + 1) := by
  rw [AtomSep.Pure.writeSlice_singleton_eq_set (by omega)]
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
    listMove (AtomSep.Pure.writeSlice bs dstOff [bs[srcOff]'(by omega)])
      (dstOff + 1) (srcOff + 1) k = listMove bs dstOff srcOff (k + 1) := by
  rw [AtomSep.Pure.writeSlice_singleton_eq_set (by omega)]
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

private theorem eq_zero_of_ofNat64_succ_eq_one {k : Nat} (hk : k + 1 < 2 ^ 64)
    (heq : BitVec.ofNat 64 (k + 1) = 1#64) : k = 0 := by
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h; omega

private theorem ptsTo_focus_byte (buf : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hoff : off < bs.length) :
    ptsTo buf .full bs ⊢
      ptsTo (buf + BitVec.ofNat 64 off) .full [bs[off]] ∗
      PtsToFocusedRest buf .full bs off 1 := by
  have hslice : AtomSep.Pure.readSlice bs off 1 = [bs[off]] := by
    rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hoff]; rfl
  exact Entails.of_eq (ptsTo_focus_eq_simplified rfl (by omega) hslice)

private theorem ptsTo_unfocus_byte_ro (buf : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hoff : off < bs.length) :
    (ptsTo (buf + BitVec.ofNat 64 off) .full [bs[off]] ∗ PtsToFocusedRest buf .full bs off 1) ⊢
      ptsTo buf .full bs := by
  have hslice : [bs[off]] = AtomSep.Pure.readSlice bs off 1 := by
    rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hoff]; rfl
  exact ptsTo_unfocus_ro rfl hslice

private theorem ptsTo_unfocus_byte_write (buf : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (b : BitVec 8) :
    (ptsTo (buf + BitVec.ofNat 64 off) .full [b] ∗ PtsToFocusedRest buf .full bs off 1) ⊢
      ptsTo buf .full (AtomSep.Pure.writeSlice bs off [b]) :=
  ptsTo_unfocus_write rfl rfl rfl

/-! ## 2. ProofLib V2 `CallSpec` & `memmove` Machine-Code Proof -/

private def memmoveCallSpec (buf : BitVec 64) (bs : List (BitVec 8)) (dstOff srcOff : Nat) :
    CallSpec :=
  .fn3 (stackNeed := 0)
    (pre := fun x0 x1 x2 =>
      ⌜x0 = buf + BitVec.ofNat 64 dstOff ∧
       x1 = buf + BitVec.ofNat 64 srcOff ∧
       dstOff + x2.toNat ≤ bs.length ∧
       srcOff + x2.toNat ≤ bs.length ∧
       buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo buf .full bs)
    (post := fun x0 _ x2 rx0 =>
      ⌜rx0 = x0⌝ ∗
      ptsTo buf .full (listMove bs dstOff srcOff x2.toNat))

/-- `memmoveAtom` satisfies `memmoveSpec buf bs dstOff srcOff` for arbitrary overlap. -/
theorem memmove_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (bs : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl) (memmoveSpec buf bs dstOff srcOff) := by
  refine liftFn_abiCallOk_decompiled_noRelocs memmoveAtom memmoveMachCFG memmoveHints
    memmoveIR (memmoveCallSpec buf bs dstOff srcOff) (Entails.refl _) memmove_decompiled ?_
    (hrel := memmove_relocs_eq)
    (hchkSpec := by dsimp only [memmoveCallSpec, CallSpec.fn3]; decide)
  dsimp only [memmoveCallSpec]
  v2_start
  ipm have pure hpure from hyp H1
  rcases hpure with ⟨ha0, ha1, hdst, hsrc, hbuf⟩
  have ha2lt : a2.toNat < 2 ^ 64 := a2.isLt
  have htoNat : ∀ off, off < bs.length → (buf + BitVec.ofNat 64 off).toNat = buf.toNat + off := by
    intro off ho; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha2eq : a2 = BitVec.ofNat 64 a2.toNat := by apply BitVec.eq_of_toNat_eq; simp
  wp_steps
  wp_branch
  · -- Forward branch (`a0 ≤ a1` → Block 5)
    intro hle_cond
    wp_branch
    · intro hz
      have ha2 : a2 = 0#64 := by simpa [evalCond, envGet, Val.as64, beq_iff_eq] using hz
      rw [show a2.toNat = 0 by simp [ha2], listMove_zero]; wp_ret
    · intro hnz
      have ha2_ne : a2 ≠ 0#64 := fun h => by simp [evalCond, Val.as64, h] at hnz
      have hpos : 0 < a2.toNat :=
        Nat.pos_of_ne_zero fun h0 => ha2_ne (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hord0 : dstOff ≤ srcOff := by
        have hnat : a0.toNat ≤ a1.toNat := by
          simpa [evalCond, envGet, Val.asFlags, BitVec.le_def] using hle_cond
        rw [ha0, ha1, htoNat dstOff (by omega), htoNat srcOff (by omega)] at hnat; omega
      wp_steps; wp_jump
      let InvFwd : Nat → BlockId → List Val → SepProp := fun rem bid bargs =>
        if bid = 7 then
          ∃ₛ (curBs : List (BitVec 8)) (d s : Nat),
            ⌜0 < rem ∧ rem ≤ a2.toNat ∧ d ≤ s ∧ d + rem ≤ curBs.length ∧ s + rem ≤ curBs.length ∧
              curBs.length = bs.length ∧
              listMove curBs d s rem = listMove bs dstOff srcOff a2.toNat ∧
              bargs = [.i64 (buf + BitVec.ofNat 64 s), .i64 (BitVec.ofNat 64 rem),
                       .i64 (buf + BitVec.ofNat 64 d), .i64 a0]⌝ ∗
            ptsTo buf .full curBs
        else ⌜False⌝
      ipm exit
      refine Entails.trans ?_ (VDec.V2.wpBlock_nat_loop InvFwd ?_ a2.toNat 7 _)
      · simp only [InvFwd, ↓reduceIte]
        ipm enter; ipm goal exists bs, dstOff, srcOff; ipm goal split
        · exact ⟨hpos, Nat.le_refl _, hord0, hdst, hsrc, rfl, rfl, by simp [ha0, ha1, ← ha2eq]⟩
        · ipm frame
      · intro rem bid bargs ih
        ipm enter; dsimp only [InvFwd]; split
        · rename_i hbid; subst hbid
          ipm have exists curBs, exists d, exists s, [pure hinv, hmem] from hyp H
          rcases hinv with ⟨hrem_pos, hrem_le, hord, hd, hs, hlen, hmove, rfl⟩
          rcases rem with _ | k; · omega
          let b := curBs[s]'(by omega)
          wp_steps
          ipm have [hbyte, hrest] by ptsTo_focus_byte buf curBs s (by omega)
          wp_step
          ipm have hpair := combine [hbyte, hrest]
          ipm have hmem by ptsTo_unfocus_byte_ro buf curBs s (by omega)
          wp_steps
          ipm have [hdstByte, hdstRest] by ptsTo_focus_byte buf curBs d (by omega)
          wp_step
          ipm have hpair2 := combine [hdstByte, hdstRest]
          ipm have hmem by ptsTo_unfocus_byte_write buf curBs d b
          wp_branch
          · intro hcont
            have hk_ne0 : k ≠ 0 := fun h0 => by subst h0; simp [evalCond, Val.asFlags] at hcont
            have hbs'len : (AtomSep.Pure.writeSlice curBs d [b]).length = curBs.length :=
              AtomSep.Pure.writeSlice_length (by simp; omega)
            have hmove' : listMove (AtomSep.Pure.writeSlice curBs d [b]) (d + 1) (s + 1) k =
                listMove bs dstOff srcOff a2.toNat := by rw [listMove_step_fwd hord hd hs, hmove]
            dsimp only [envGetList, envGet]; rw [bv64_ofNat_succ_sub_one]
            ipm goal apply by ih k (by omega) 7
              [.i64 (buf + BitVec.ofNat 64 (s + 1)), .i64 (BitVec.ofNat 64 k),
               .i64 (buf + BitVec.ofNat 64 (d + 1)), .i64 a0]
            simp only [InvFwd, ↓reduceIte]
            ipm goal exists (AtomSep.Pure.writeSlice curBs d [b]), (d + 1), (s + 1); ipm goal split
            · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hmove', rfl⟩
            · ipm frame
          · intro hdone
            have hk0 : k = 0 := eq_zero_of_ofNat64_succ_eq_one (by omega)
              (by simpa [evalCond, Val.asFlags] using hdone)
            subst hk0
            have hfin : AtomSep.Pure.writeSlice curBs d [b] = listMove bs dstOff srcOff a2.toNat := by
              rw [← listMove_zero (AtomSep.Pure.writeSlice curBs d [b]) (d + 1) (s + 1),
                  listMove_step_fwd hord hd hs, hmove]
            rw [hfin]; wp_ret
        · ipm have pure hf from hyp H; cases hf
  · -- Backward branch (`a1 < a0` → Block 1)
    intro hgt_cond
    wp_branch
    · intro hz
      have ha2 : a2 = 0#64 := by simpa [evalCond, envGet, Val.as64, beq_iff_eq] using hz
      rw [show a2.toNat = 0 by simp [ha2], listMove_zero]; wp_ret
    · intro hnz
      have ha2_ne : a2 ≠ 0#64 := fun h => by simp [evalCond, Val.as64, h] at hnz
      have hpos : 0 < a2.toNat :=
        Nat.pos_of_ne_zero fun h0 => ha2_ne (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hord : srcOff ≤ dstOff := by
        have hnat : a1.toNat < a0.toNat := by
          simpa [evalCond, envGet, Val.asFlags, BitVec.lt_def] using hgt_cond
        rw [ha0, ha1, htoNat dstOff (by omega), htoNat srcOff (by omega)] at hnat; omega
      wp_steps; wp_jump
      let InvBwd : Nat → BlockId → List Val → SepProp := fun rem bid bargs =>
        if bid = 3 then
          ∃ₛ (curBs : List (BitVec 8)),
            ⌜0 < rem ∧ rem ≤ a2.toNat ∧ curBs.length = bs.length ∧
              listMove curBs dstOff srcOff rem = listMove bs dstOff srcOff a2.toNat ∧
              bargs = [.i64 (BitVec.ofNat 64 rem),
                       .i64 (buf + BitVec.ofNat 64 srcOff - 1#64),
                       .i64 (buf + BitVec.ofNat 64 dstOff - 1#64),
                       .i64 a0]⌝ ∗
            ptsTo buf .full curBs
        else ⌜False⌝
      ipm exit
      refine Entails.trans ?_ (VDec.V2.wpBlock_nat_loop InvBwd ?_ a2.toNat 3 _)
      · simp only [InvBwd, ↓reduceIte]
        ipm enter; ipm goal exists bs; ipm goal split
        · exact ⟨hpos, Nat.le_refl _, rfl, rfl, by simp [ha0, ha1, ← ha2eq]⟩
        · ipm frame
      · intro rem bid bargs ih
        ipm enter; dsimp only [InvBwd]; split
        · rename_i hbid; subst hbid
          ipm have exists curBs, [pure hinv, hmem] from hyp H
          rcases hinv with ⟨hrem_pos, hrem_le, hlen, hmove, rfl⟩
          rcases rem with _ | k; · omega
          let b := curBs[srcOff + k]'(by omega)
          wp_steps
          rw [bv64_sub_one_add_succ]
          ipm have [hbyte, hrest] by ptsTo_focus_byte buf curBs (srcOff + k) (by omega)
          wp_step
          ipm have hpair := combine [hbyte, hrest]
          ipm have hmem by ptsTo_unfocus_byte_ro buf curBs (srcOff + k) (by omega)
          wp_steps
          rw [bv64_sub_one_add_succ]
          ipm have [hdstByte, hdstRest] by ptsTo_focus_byte buf curBs (dstOff + k) (by omega)
          wp_step
          ipm have hpair2 := combine [hdstByte, hdstRest]
          ipm have hmem by ptsTo_unfocus_byte_write buf curBs (dstOff + k) b
          wp_branch
          · intro hcont
            have hk_ne0 : k ≠ 0 := fun h0 => by subst h0; simp [evalCond, Val.asFlags] at hcont
            have hbs'len : (AtomSep.Pure.writeSlice curBs (dstOff + k) [b]).length = curBs.length :=
              AtomSep.Pure.writeSlice_length (by simp; omega)
            have hmove' : listMove (AtomSep.Pure.writeSlice curBs (dstOff + k) [b]) dstOff srcOff k =
                listMove bs dstOff srcOff a2.toNat := by
              rw [listMove_step_bwd hord (by omega) (by omega), hmove]
            dsimp only [envGetList, envGet]; rw [bv64_ofNat_succ_sub_one]
            ipm goal apply by ih k (by omega) 3
              [.i64 (BitVec.ofNat 64 k),
               .i64 (buf + BitVec.ofNat 64 srcOff - 1#64),
               .i64 (buf + BitVec.ofNat 64 dstOff - 1#64),
               .i64 a0]
            simp only [InvBwd, ↓reduceIte]
            ipm goal exists (AtomSep.Pure.writeSlice curBs (dstOff + k) [b]); ipm goal split
            · exact ⟨by omega, by omega, by omega, hmove', trivial⟩
            · ipm frame
          · intro hdone
            have hk0 : k = 0 := eq_zero_of_ofNat64_succ_eq_one (by omega)
              (by simpa [evalCond, Val.asFlags] using hdone)
            subst hk0
            have hfin : AtomSep.Pure.writeSlice curBs (dstOff + 0) [b] =
                listMove bs dstOff srcOff a2.toNat := by
              rw [← listMove_zero (AtomSep.Pure.writeSlice curBs (dstOff + 0) [b]) dstOff srcOff,
                  listMove_step_bwd hord (by omega) (by omega), hmove]
            rw [hfin]; wp_jump; wp_ret
        · ipm have pure hf from hyp H; cases hf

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
