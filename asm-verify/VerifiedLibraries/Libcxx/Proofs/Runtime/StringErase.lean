/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StringEraseExtMoveDecomp
import VerifiedLibraries.Libcxx.Generated.StringEraseDecomp

/-!
# LLVM `libc++` `std::__1::basic_string<char>::erase` Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StringErase`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`FnSpecAt`, `AbiCallOk`,
and `@[fn_spec]` symbol theorems) for the two `string.cpp` erase atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms`:

1. `std::__1::basic_string<char>::__erase_external_with_move(size_t, size_t)`
   (`std_1_basic_string_erase_external_with_moveAtom`, `136` B / `34` insns), composing with
   `MuslRust` overlapping `memmoveInBufSpec` when `pos + n < bs.length`.
2. `std::__1::basic_string<char>::erase(size_t, size_t)`
   (`std_1_basic_string_eraseAtom`, `112` B / `28` insns), handling both the `n = npos` (`-1#64`)
   in-place truncation fast path and delegation to `__erase_external_with_move`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringEraseExtMoveDecomp
open VerifiedLibraries.Libcxx.Generated.StringEraseDecomp

/-! ## 1. Pure Byte-Slice, Bitvector, & Memory Helpers -/

private theorem writeSlice_erase_take (bs rest : List (BitVec 8)) (pos n : Nat)
    (hpos : pos + n ≤ bs.length) :
    let moved := AtomSep.Pure.writeSlice (bs ++ rest) pos
      (AtomSep.Pure.readSlice (bs ++ rest) (pos + n) (bs.length - (pos + n)))
    moved.take (bs.length - n) = Pure.strErase bs pos n ∧
    moved.length = (bs ++ rest).length := by
  intro moved
  have hread : AtomSep.Pure.readSlice (bs ++ rest) (pos + n) (bs.length - (pos + n)) =
      bs.drop (pos + n) := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_append_of_le_length hpos, List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  have hmlen : moved.length = (bs ++ rest).length := by
    simp [moved, AtomSep.Pure.writeSlice, hread]; omega
  refine ⟨?_, hmlen⟩
  simp only [moved, AtomSep.Pure.writeSlice, hread, Pure.strErase]
  have h1 : (bs ++ rest).take pos = bs.take pos :=
    List.take_append_of_le_length (by omega)
  rw [h1]
  have h2 : (bs.take pos ++ bs.drop (pos + n)).length = bs.length - n := by simp; omega
  rw [List.take_append_of_le_length (by omega), ← h2, List.take_length]

private theorem ptsTo_split_at_byte (base : BitVec 64) (xs : List (BitVec 8)) (k : Nat)
    (hk : k < xs.length) (h64 : xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs =
      (ptsTo base .full (xs.take k) ∗
       ptsToU8 (base + BitVec.ofNat 64 k) .full (xs[k]'hk) ∗
       ptsTo (base + BitVec.ofNat 64 (k + 1)) .full (xs.drop (k + 1))) := by
  have hx : xs = xs.take k ++ ([xs[k]'hk] ++ xs.drop (k + 1)) := by
    have h1 : xs.drop k = xs[k]'hk :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
    calc xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
      _ = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by rw [h1]
      _ = _ := by simp
  have hp1 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := xs.take k) (bs2 := [xs[k]'hk] ++ xs.drop (k + 1)) (by simp; omega)
  have hl1 : (xs.take k).length = k := by simp; omega
  rw [hl1] at hp1
  have hp2 := ptsTo_append (addr := base + BitVec.ofNat 64 k) (dq := .full)
    (bs1 := [xs[k]'hk]) (bs2 := xs.drop (k + 1)) (by simp; omega)
  have ha : base + BitVec.ofNat 64 k + BitVec.ofNat 64 [xs[k]'hk].length =
      base + BitVec.ofNat 64 (k + 1) := by
    simp only [List.length_singleton]
    bv_omega
  rw [ha] at hp2
  calc ptsTo base .full xs
      = ptsTo base .full (xs.take k ++ ([xs[k]'hk] ++ xs.drop (k + 1))) := by rw [← hx]
    _ = ptsTo base .full (xs.take k) ∗
        ptsTo (base + BitVec.ofNat 64 k) .full ([xs[k]'hk] ++ xs.drop (k + 1)) := hp1
    _ = _ := by rw [hp2]; rfl

private theorem sso_buf_join (sPtr : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsTo (sPtr + 1#64) .full bs ∗
     ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
      ptsTo (sPtr + 1#64) .full (bs ++ [0#8] ++ slack) := by
  have ha1 : sPtr + 1#64 + BitVec.ofNat 64 bs.length =
      sPtr + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
  have ha2 : sPtr + 1#64 + BitVec.ofNat 64 (bs ++ [0#8]).length =
      sPtr + BitVec.ofNat 64 (bs.length + 2) := by
    simp only [List.length_append, List.length_singleton]
    bv_omega
  have hp1 := ptsTo_append (addr := sPtr + 1#64) (dq := .full)
    (bs1 := bs ++ [0#8]) (bs2 := slack) (by simp [hslack]; omega)
  have hp2 := ptsTo_append (addr := sPtr + 1#64) (dq := .full)
    (bs1 := bs) (bs2 := [0#8]) (by simp; omega)
  rw [hp1, hp2, ha1, ha2]
  change (ptsTo (sPtr + 1#64) .full bs ∗
      ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
      ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
    ((ptsTo (sPtr + 1#64) .full bs ∗
      ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) ∗
      ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack)
  sep_perm

private theorem sso_buf_split_words (sPtr : BitVec 64) (buf : List (BitVec 8))
    (hlen : buf.length = 23) :
    ptsTo (sPtr + 1#64) .full buf =
      (ptsTo (sPtr + 1#64) .full (buf.take 7) ∗
       ptsToU64 (sPtr + 8#64) .full (Arm64.word64OfBytesLE buf 7) ∗
       ptsToU64 (sPtr + 16#64) .full (Arm64.word64OfBytesLE buf 15)) := by
  have h1 : buf = buf.take 7 ++ buf.drop 7 := (List.take_append_drop 7 buf).symm
  have h2 : buf.drop 7 = (buf.drop 7).take 8 ++ (buf.drop 7).drop 8 :=
    (List.take_append_drop 8 (buf.drop 7)).symm
  have hd : (buf.drop 7).drop 8 = buf.drop 15 := by rw [List.drop_drop]
  have hw7 : Arm64.leBytes64 (Arm64.word64OfBytesLE buf 7) = (buf.drop 7).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := buf) (off := 7) (by omega)
  have hw15 : Arm64.leBytes64 (Arm64.word64OfBytesLE buf 15) = buf.drop 15 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := buf) (off := 15) (by omega)
    rw [List.take_of_length_le (by simp [hlen])] at h
    exact h
  have hp1 := ptsTo_append (addr := sPtr + 1#64) (dq := .full)
    (bs1 := buf.take 7) (bs2 := buf.drop 7) (by simp [hlen])
  have hl1 : (buf.take 7).length = 7 := by simp [hlen]
  rw [← h1, hl1] at hp1
  have ha8 : sPtr + 1#64 + BitVec.ofNat 64 7 = sPtr + 8#64 := by bv_omega
  rw [ha8] at hp1
  have hp2 := ptsTo_append (addr := sPtr + 8#64) (dq := .full)
    (bs1 := (buf.drop 7).take 8) (bs2 := buf.drop 15) (by simp [hlen])
  have hl2 : ((buf.drop 7).take 8).length = 8 := by simp [hlen]
  rw [← hd, ← h2, hl2] at hp2
  have ha16 : sPtr + 8#64 + BitVec.ofNat 64 8 = sPtr + 16#64 := by bv_omega
  rw [ha16] at hp2
  rw [hp1, hp2]
  unfold ptsToU64
  rw [hw7, hw15, hd]

private theorem sso_buf_repack {sPtr : BitVec 64} {newBs rest : List (BitVec 8)}
    (hlen : newBs.length ≤ 22) (hrest : rest.length = 22 - newBs.length) :
    (ptsToU8 sPtr .full (BitVec.ofNat 8 (newBs.length * 2)) ∗
     ptsTo (sPtr + 1#64) .full newBs ∗
     ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full 0#8 ∗
     ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (newBs.length + 1)) .full rest) ⊢
      |==> LibcxxStringSsoAt sPtr newBs := by
  have ha1 : sPtr + 1#64 + BitVec.ofNat 64 newBs.length =
      sPtr + BitVec.ofNat 64 (newBs.length + 1) := by bv_omega
  have ha2 : sPtr + 1#64 + BitVec.ofNat 64 (newBs.length + 1) =
      sPtr + BitVec.ofNat 64 (newBs.length + 2) := by bv_omega
  rw [ha1, ha2]
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 sPtr .full (BitVec.ofNat 8 (newBs.length * 2)) ∗
           ptsTo (sPtr + 1#64) .full newBs ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 (newBs.length + 1)) .full 0#8) ∗
          ptsTo (sPtr + BitVec.ofNat 64 (newBs.length + 2)) .full rest) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (ptsTo_uninit_of_full _ rest)) ?_
  rw [hrest]
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  unfold LibcxxStringSsoAt
  exact pure_sepConj_intro_left hlen (by sep_perm)

private theorem long_buf_repack {block : BitVec 64 → Nat → SepProp}
    {sPtr dataPtr : BitVec 64} {newBs rest : List (BitVec 8)} {oldLen cap : Nat}
    (heven : cap % 2 = 0) (hcap : 24 ≤ cap) (hlen : newBs.length ≤ oldLen)
    (hold : oldLen < cap) (hne : dataPtr ≠ 0#64)
    (hva : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hrest : rest.length = oldLen - newBs.length) :
    (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
     ptsToU64 (sPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full newBs ∗
     ptsToU8 (dataPtr + BitVec.ofNat 64 newBs.length) .full 0#8 ∗
     ptsTo (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) .full rest ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + 1)) (cap - (oldLen + 1)) ∗
     block dataPtr cap) ⊢
      |==> LibcxxStringLongAt block sPtr newBs cap dataPtr := by
  have hcap64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hjoin : ptsTo dataPtr .full newBs ∗
      ptsToU8 (dataPtr + BitVec.ofNat 64 newBs.length) .full 0#8 =
      ptsTo dataPtr .full (newBs ++ [0#8]) := by
    rw [ptsTo_append (by simp; omega)]
    rfl
  have hmerge : (ptsTo (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) .full rest ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + 1)) (cap - (oldLen + 1))) ⊢
      |==> ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)) := by
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ rest) (Entails.refl _)) ?_
    rw [hrest]
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have ha : dataPtr + BitVec.ofNat 64 (newBs.length + 1) +
        BitVec.ofNat 64 (oldLen - newBs.length) =
        dataPtr + BitVec.ofNat 64 (oldLen + 1) := by bv_omega
    rw [← ha, ← ptsToUninit_add (by omega)]
    have hsum : oldLen - newBs.length + (cap - (oldLen + 1)) = cap - (newBs.length + 1) := by omega
    rw [hsum]
    exact Entails.refl _
  refine Entails.trans (by
    rw [← hjoin]
    sep_perm :
      _ ⊢ (ptsTo (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) .full rest ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + 1)) (cap - (oldLen + 1))) ∗
          (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
           ptsToU64 (sPtr + 16#64) .full dataPtr ∗
           ptsTo dataPtr .full (newBs ++ [0#8]) ∗
           block dataPtr cap)) ?_
  refine Entails.trans (sepConj_mono hmerge (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  unfold LibcxxStringLongAt
  exact pure_sepConj_intro_left ⟨heven, hcap, by omega, hne, hva⟩ (by sep_perm)

private theorem sso_tag_zext32_and1_eq_zero {len : Nat} (_hle : len ≤ 22) :
    (BitVec.zeroExtend 32 (BitVec.ofNat 8 (len * 2)) &&& 1#32 == 0#32) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.and_one_is_mod]

private theorem sso_tag_zext64_lsr1 {len : Nat} (hle : len ≤ 22) :
    BitVec.zeroExtend 64 (BitVec.ofNat 8 (len * 2)) >>> 1 = BitVec.ofNat 64 len := by
  bv_omega

private theorem sso_tag_zext64_and1_ne_zero {len : Nat} (_hle : len ≤ 22) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 8 (len * 2)) &&& 1#64 != 0#64) = false := by
  rw [bne_eq_false_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.and_one_is_mod]

private theorem long_tag_zext32_and1_ne_zero (cap : Nat) :
    (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 cap ||| 1#64)) &&& 1#32 == 0#32) =
      false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have h0 := congrArg (fun v => v.getLsbD 0) h
  simp at h0

private theorem long_tag_zext64_and1_ne_zero (cap : Nat) :
    (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 cap ||| 1#64)) &&& 1#64 != 0#64) =
      true := by
  rw [bne_iff_ne]
  intro h
  have h0 := congrArg (fun v => v.getLsbD 0) h
  simp at h0

private theorem bv32_lsl1_trunc8 (k : Nat) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 k) <<< 1) =
      BitVec.ofNat 8 (k * 2) := by
  bv_omega

private theorem matchGprList_elim0_sep {rets : List Val} {P F : SepProp}
    {Q : List Val → SepProp}
    (h : (P ∗ F) ⊢ Q []) :
    (matchGprList 0 rets (fun _ => P) ∗ F) ⊢ Q rets := by
  cases rets with
  | nil =>
    dsimp only [matchGprList]
    exact h
  | cons _ _ =>
    dsimp only [matchGprList]
    exact pure_sepConj_elim_left False.elim

private theorem matchGprList_elim1_sep {rets : List Val} {P : BitVec 64 → SepProp} {F : SepProp}
    {Q : List Val → SepProp}
    (h : ∀ r0 : BitVec 64, (P r0 ∗ F) ⊢ Q [.int .w64 r0]) :
    (matchGprList 1 rets (fun | [r0] => P r0 | _ => ⌜False⌝) ∗ F) ⊢ Q rets := by
  cases rets with
  | nil =>
    dsimp only [matchGprList]
    exact pure_sepConj_elim_left False.elim
  | cons v vs =>
    cases v with
    | int w x =>
      cases w with
      | w64 =>
        cases vs with
        | nil =>
          dsimp only [matchGprList]
          exact h x
        | cons _ _ =>
          dsimp only [matchGprList]
          exact pure_sepConj_elim_left False.elim
      | w8 | w16 | w32 =>
        dsimp only [matchGprList]
        exact pure_sepConj_elim_left False.elim
    | v128 _ | bool _ =>
      dsimp only [matchGprList]
      exact pure_sepConj_elim_left False.elim

/-! ## 2. Public Specifications -/

public section

/-- AAPCS64 contract for `std::__1::basic_string<char>::__erase_external_with_move(size_t pos, size_t n)`
    (`stackNeed := 48 + memmoveStack`, default `48` with `MuslRust` `memmoveInBufSpec`). -/
@[expose] def stringEraseExtMoveSpec (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := 48 + memmoveStack
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = pos ∧ rb.x2 = n ∧ pos.toNat ≤ bs.length⌝ ∗
    LibcxxStringAt block sPtr bs
  post := fun _ _ =>
    LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)

#derive_abi_frames stringEraseExtMoveSpec

/-- AAPCS64 contract for `std::__1::basic_string<char>::erase(size_t pos, size_t n)`
    (`stackNeed := 80 + memmoveStack`, default `80` = `32` frame + `48` `__erase_external_with_move`). -/
@[expose] def stringEraseSpec (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := 80 + memmoveStack
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = pos ∧ rb.x2 = n ∧ pos.toNat ≤ bs.length⌝ ∗
    LibcxxStringAt block sPtr bs
  post := fun _ rb' =>
    ⌜rb'.x0 = sPtr⌝ ∗
    LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)

#derive_abi_frames stringEraseSpec

end -- public section

/-! ## 3. V5 Tier-0 (`MidProg`) Proof of `__erase_external_with_move` -/

private def memmoveInBufV4Spec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun
      | [x0, x1, x2] =>
        ⌜x0 = base + BitVec.ofNat 64 dstOff ∧
          x1 = base + BitVec.ofNat 64 srcOff ∧
          dstOff + x2.toNat ≤ bufBs.length ∧
          srcOff + x2.toNat ≤ bufBs.length ∧
          x2.toNat < 2 ^ 63 ∧
          base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo base .full bufBs
      | _ => ⌜False⌝)
    (fun
      | [x0, _, x2] => fun
        | [r0] =>
          ptsTo base .full
            (AtomSep.Pure.writeSlice bufBs dstOff
              (AtomSep.Pure.readSlice bufBs srcOff x2.toNat)) ∗
          ⌜r0 = x0⌝
        | _ => ⌜False⌝
      | _ => fun _ => ⌜False⌝)

private def extMoveEnv (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    if s == 0 then pl.symAddr "memmove"
    else pl.atomAddr std_1_basic_string_erase_external_with_moveAtom.id
  calls := fun s cId sp =>
    s = 0 ∧ cId = 1 ∧ ∃ base bufBs dstOff srcOff, sp = memmoveInBufV4Spec base bufBs dstOff srcOff
  callsInd := fun _ _ _ => False
  callConvs := stringEraseExtMove_ccTable

private def extMoveProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := stringEraseExtMove_l2, cc := 0 }

private def extMoveV4Spec (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 0 3 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = sPtr ∧ xs.getD 1 0#64 = pos ∧ xs.getD 2 0#64 = n ∧
        pos.toNat ≤ bs.length⌝ ∗
      LibcxxStringAt block sPtr bs)
    (fun _ _ =>
      LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat))

private theorem extMove_atomVeneers {ctx : SepProp} {pl : LinkPlacement}
    (hven : pl.veneerAt std_1_basic_string_erase_external_with_moveAtom.id 0x50 = none) :
    ctx ⊢ AtomVeneersLoaded std_1_basic_string_erase_external_with_moveAtom pl := by
  have hEmp : emp ⊢ AtomVeneersLoaded std_1_basic_string_erase_external_with_moveAtom pl :=
    atomVeneersLoaded_of_relocs fun r hr _ => by
      have h50 : r.offset = 0x50 := by
        have hall : std_1_basic_string_erase_external_with_moveAtom.relocs.all
            (fun r => r.offset == 0x50) = true := by decide
        have := List.all_eq_true.mp hall r hr
        simpa [beq_iff_eq] using this
      rw [h50]; exact hven
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem extMove_wp_sso {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8))
    (hpos : pos.toNat ≤ bs.length) (hn : n ≠ 0#64) :
    LibcxxStringSsoAt sPtr bs ⊢
      wpProgCall arm64V4Arch .erased extMoveProg (extMoveEnv pl)
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        [.int .w64 sPtr, .int .w64 pos, .int .w64 n]
        (fun rets => matchGprList 0 rets fun _ =>
          LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)) := by
  unfold LibcxxStringSsoAt
  refine pure_sepConj_elim_left fun hlen => ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
          (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (sPtr + 1#64) .full bs ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) ?_
  refine wpProgCall_materialize_uninit arm64V4Arch _ _ _ _ _ _ _ _ _ _ _ _ fun slack hslack => ?_
  change (ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
      (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (sPtr + 1#64) .full bs ∗
       ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) ⊢ _
  let buf : List (BitVec 8) := bs ++ [0#8] ++ slack
  have hBufLen : buf.length = 23 := by simp [buf, hslack]; omega
  have hJoin := sso_buf_join sPtr bs slack hlen hslack
  refine Entails.trans (by rw [← hJoin]; sep_perm :
      _ ⊢ ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (sPtr + 1#64) .full buf) ?_
  have hVa : ptsTo (sPtr + 1#64) .full buf ⊢
      ⌜(sPtr + 1#64).toNat + buf.length ≤ USER_VA_LIMIT⌝ ∗
      ptsTo (sPtr + 1#64) .full buf := by
    rw [← pers_and_eq_sepConj]
    exact sepAnd_intro (ptsTo_va_bound (by simp [buf])) (Entails.refl _)
  refine Entails.trans (sepConj_mono (Entails.refl _) hVa) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(sPtr + 1#64).toNat + buf.length ≤ USER_VA_LIMIT⌝ ∗
          (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (sPtr + 1#64) .full buf))
    (pure_sepConj_elim_left fun hVaBnd => ?_)
  have hSplit := sso_buf_split_words sPtr buf hBufLen
  refine Entails.trans (by rw [hSplit]; exact Entails.refl _) ?_
  refine wpProgCall_enter (A := arm64V4Arch) (P := extMoveProg)
    (mf := { fn := stringEraseExtMove_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  change (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      (ptsTo (sPtr + 1#64) .full (buf.take 7) ∗
       ptsToU64 (sPtr + 8#64) .full (Arm64.word64OfBytesLE buf 7) ∗
       ptsToU64 (sPtr + 16#64) .full (Arm64.word64OfBytesLE buf 15))) ∗ emp ⊢ _
  rw [sepConj_emp]
  prog_steps_block
  simp only [beq_iff_eq, hn, ↓reduceIte]
  prog_steps_block
  refine Entails.trans (by rw [← hSplit]; exact Entails.refl _) ?_
  have hTag := sso_tag_zext32_and1_eq_zero hlen
  have hLenEq := sso_tag_zext64_lsr1 hlen
  have hTagNe : (BitVec.zeroExtend 32 (BitVec.ofNat 8 (bs.length * 2)) &&& 1#32 != 0#32) = false := by
    simp only [bne_eq_false_iff_eq]; exact eq_of_beq hTag
  simp only [hTag, hTagNe, hLenEq, ↓reduceIte, Bool.false_eq_true]
  by_cases hUle : (BitVec.ofNat 64 bs.length - pos).ule n = true
  · -- Truncation case: `bs.length - pos ≤ n` (`bs.length ≤ pos + n`), skip `memmove`
    have hGe : bs.length ≤ pos.toNat + n.toNat := by
      rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hUle
      have hSub : (BitVec.ofNat 64 bs.length - pos).toNat = bs.length - pos.toNat := by
        bv_omega
      omega
    have hEraseEq : Pure.strErase bs pos.toNat n.toNat = bs.take pos.toNat :=
      Pure.strErase_suffix hGe
    have hNewSz : BitVec.ofNat 64 bs.length -
        (if (BitVec.ofNat 64 bs.length - pos).ult n = true then
          BitVec.ofNat 64 bs.length - pos else n) = pos := by
      by_cases hlt : (BitVec.ofNat 64 bs.length - pos).ult n = true
      · simp only [hlt, ↓reduceIte]; bv_omega
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hUle
        rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hlt
        have hEq : BitVec.ofNat 64 bs.length - pos = n := by
          apply BitVec.eq_of_toNat_eq; omega
        rw [← hEq]; bv_omega
    simp only [hUle, ↓reduceIte]
    prog_steps_block
    have hTagZero := sso_tag_zext64_and1_ne_zero hlen
    simp only [hTagZero, Bool.false_eq_true, ↓reduceIte]
    have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by bv_omega
    have hBufSplit := ptsTo_split_at_byte (sPtr + 1#64) buf pos.toNat (by omega) (by omega)
    refine Entails.trans (by rw [hBufSplit]; exact Entails.refl _) ?_
    rw [hNewSz]
    rw [show Val.int W.w64 pos = Val.int W.w64 (BitVec.ofNat 64 pos.toNat) from congrArg _ hPosBv]
    prog_steps
    dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
    change _ ⊢ |==> (emp ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat))
    rw [emp_sepConj]
    have hTagNew : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 pos.toNat) <<< 1) =
        BitVec.ofNat 8 (pos.toNat * 2) := bv32_lsl1_trunc8 pos.toNat
    rw [hTagNew]
    have hTakeEq : buf.take pos.toNat = Pure.strErase bs pos.toNat n.toNat := by
      rw [hEraseEq]
      simp only [buf, List.append_assoc]
      exact List.take_append_of_le_length hpos
    have hNewLen : (Pure.strErase bs pos.toNat n.toNat).length = pos.toNat := by
      rw [hEraseEq, List.length_take]; omega
    rw [hTakeEq]
    refine Entails.trans ?_ (bupd_mono (libcxxStringAt_of_sso block sPtr _))
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU8 sPtr .full (BitVec.ofNat 8 (pos.toNat * 2)) ∗
            ptsTo (sPtr + 1#64) .full (Pure.strErase bs pos.toNat n.toNat) ∗
            ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) .full 0#8 ∗
            ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + 1)) .full (buf.drop (pos.toNat + 1))) ?_
    simpa only [hNewLen] using sso_buf_repack (sPtr := sPtr)
      (newBs := Pure.strErase bs pos.toNat n.toNat) (rest := buf.drop (pos.toNat + 1))
      (by omega) (by simp [hBufLen]; omega)
  · -- Move case: `pos + n < bs.length`, call `memmove`
    have hLt : pos.toNat + n.toNat < bs.length := by
      have hSub : (BitVec.ofNat 64 bs.length - pos).toNat = bs.length - pos.toNat := by bv_omega
      rw [Bool.not_eq_true, BitVec.ule_eq_decide, decide_eq_false_iff_not] at hUle
      omega
    have hUltFalse : (BitVec.ofNat 64 bs.length - pos).ult n = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
      have hSub : (BitVec.ofNat 64 bs.length - pos).toNat = bs.length - pos.toNat := by bv_omega
      omega
    simp only [hUle, Bool.false_eq_true, ↓reduceIte, hUltFalse]
    prog_steps_block
    have hCallExt : arm64V4Arch.hasCall (extMoveEnv pl) 0 1
        (memmoveInBufV4Spec (sPtr + 1#64) buf pos.toNat (pos.toNat + n.toNat)) :=
      ⟨rfl, rfl, sPtr + 1#64, buf, pos.toNat, pos.toNat + n.toNat, rfl⟩
    refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := extMoveProg) (ext := extMoveEnv pl)
      (spec := memmoveInBufV4Spec (sPtr + 1#64) buf pos.toNat (pos.toNat + n.toNat))
      (F := ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)))
      rfl hCallExt ?_ ?_
    · refine Entails.trans ?_ (bupd_intro _)
      dsimp only [memmoveInBufV4Spec, mkV4GprSpec, envGetList, envGet, matchGprList]
      refine Entails.trans (by sep_perm :
          ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗ ptsTo (sPtr + 1#64) .full buf ⊢
          ptsTo (sPtr + 1#64) .full buf ∗ ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2))) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _))
      have hRemToNat : (BitVec.ofNat 64 bs.length - pos - n).toNat = bs.length - (pos.toNat + n.toNat) := by
        bv_omega
      have hVa64 : (sPtr + 1#64).toNat + buf.length ≤ 2 ^ 64 := by
        unfold USER_VA_LIMIT at hVaBnd; omega
      refine ⟨by bv_omega, by bv_omega, by omega, by omega, by omega, hVa64⟩
    · intro rets
      dsimp only [memmoveInBufV4Spec, mkV4GprSpec, envGetList, envGet, matchGprList]
      let movedRaw := AtomSep.Pure.writeSlice buf pos.toNat
        (AtomSep.Pure.readSlice buf (pos.toNat + n.toNat)
          (BitVec.ofNat 64 bs.length - pos - n).toNat)
      refine matchGprList_elim1_sep (P := fun r0 =>
          ptsTo (sPtr + 1#64) .full movedRaw ∗ ⌜r0 = sPtr + 1#64 + pos⌝)
        (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _) fun r0 => ?_
      refine Entails.trans (by sep_perm :
          (ptsTo (sPtr + 1#64) .full movedRaw ∗ ⌜r0 = sPtr + 1#64 + pos⌝) ∗
            ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ⊢
          ⌜r0 = sPtr + 1#64 + pos⌝ ∗ (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (sPtr + 1#64) .full movedRaw))
        (pure_sepConj_elim_left fun _ => ?_)
      prog_steps_block; prog_steps_block
      have hTagZero := sso_tag_zext64_and1_ne_zero hlen
      simp only [hTagZero, Bool.false_eq_true, ↓reduceIte]
      have hRemEq : (BitVec.ofNat 64 bs.length - pos - n).toNat = bs.length - (pos.toNat + n.toNat) := by
        bv_omega
      have hNewLenEq : BitVec.ofNat 64 bs.length - n = BitVec.ofNat 64 (bs.length - n.toNat) := by
        bv_omega
      rw [hNewLenEq]
      dsimp only [movedRaw]
      rw [hRemEq]
      let moved := AtomSep.Pure.writeSlice buf pos.toNat
        (AtomSep.Pure.readSlice buf (pos.toNat + n.toNat) (bs.length - (pos.toNat + n.toNat)))
      have hMoveProps : moved.take (bs.length - n.toNat) = Pure.strErase bs pos.toNat n.toNat ∧
          moved.length = 23 := by
        have h := writeSlice_erase_take bs ([0#8] ++ slack) pos.toNat n.toNat (by omega)
        have hAssoc : bs ++ ([0#8] ++ slack) = buf := by simp [buf, List.append_assoc]
        rw [hAssoc] at h
        exact ⟨h.1, h.2.trans hBufLen⟩
      have hMovedSplit := ptsTo_split_at_byte (sPtr + 1#64) moved (bs.length - n.toNat)
        (by omega) (by omega)
      refine Entails.trans (by rw [hMovedSplit]; exact Entails.refl _) ?_
      prog_steps
      dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
      change _ ⊢ |==> (emp ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat))
      rw [emp_sepConj]
      have hTagNew : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 (bs.length - n.toNat)) <<< 1) =
          BitVec.ofNat 8 ((bs.length - n.toNat) * 2) := bv32_lsl1_trunc8 (bs.length - n.toNat)
      rw [hTagNew, hMoveProps.1]
      have hNewLen : (Pure.strErase bs pos.toNat n.toNat).length = bs.length - n.toNat := by
        rw [Pure.strErase_length hpos]; omega
      refine Entails.trans ?_ (bupd_mono (libcxxStringAt_of_sso block sPtr _))
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length - n.toNat) * 2)) ∗
              ptsTo (sPtr + 1#64) .full (Pure.strErase bs pos.toNat n.toNat) ∗
              ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length - n.toNat)) .full 0#8 ∗
              ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (bs.length - n.toNat + 1)) .full
                (moved.drop (bs.length - n.toNat + 1))) ?_
      simpa only [hNewLen] using sso_buf_repack (sPtr := sPtr)
        (newBs := Pure.strErase bs pos.toNat n.toNat) (rest := moved.drop (bs.length - n.toNat + 1))
        (by omega) (by simp [hMoveProps.2]; omega)

private theorem extMove_wp_long {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64)
    (hpos : pos.toNat ≤ bs.length) (hn : n ≠ 0#64) :
    LibcxxStringLongAt block sPtr bs cap dataPtr ⊢
      wpProgCall arm64V4Arch .erased extMoveProg (extMoveEnv pl)
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        [.int .w64 sPtr, .int .w64 pos, .int .w64 n]
        (fun rets => matchGprList 0 rets fun _ =>
          LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)) := by
  unfold LibcxxStringLongAt
  refine pure_sepConj_elim_left fun ⟨heven, hcap, hlen, hne, hva⟩ => ?_
  have hCapLt64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hBsLt64 : bs.length < 2 ^ 64 := by omega
  refine wpProgCall_enter (A := arm64V4Arch) (P := extMoveProg)
    (mf := { fn := stringEraseExtMove_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  change (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (sPtr + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block dataPtr cap) ∗ emp ⊢ _
  rw [sepConj_emp]
  prog_steps_block
  simp only [beq_iff_eq, hn, ↓reduceIte]
  prog_steps_block
  have hLongTag := long_tag_zext32_and1_ne_zero cap
  have hLongTagNe : (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 cap ||| 1#64)) &&& 1#32 != 0#32) = true := by
    simp only [bne_iff_ne]
    intro hEq
    exact Bool.false_ne_true (hLongTag.symm.trans (beq_iff_eq.mpr hEq))
  simp only [hLongTag, hLongTagNe, Bool.false_eq_true, ↓reduceIte]
  by_cases hUle : (BitVec.ofNat 64 bs.length - pos).ule n = true
  · -- Truncation case
    have hGe : bs.length ≤ pos.toNat + n.toNat := by
      rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hUle
      have hSub : (BitVec.ofNat 64 bs.length - pos).toNat = bs.length - pos.toNat := by bv_omega
      omega
    have hEraseEq : Pure.strErase bs pos.toNat n.toNat = bs.take pos.toNat :=
      Pure.strErase_suffix hGe
    have hNewSz : BitVec.ofNat 64 bs.length -
        (if (BitVec.ofNat 64 bs.length - pos).ult n = true then
          BitVec.ofNat 64 bs.length - pos else n) = pos := by
      by_cases hlt : (BitVec.ofNat 64 bs.length - pos).ult n = true
      · simp only [hlt, ↓reduceIte]; bv_omega
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hUle
        rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hlt
        have hEq : BitVec.ofNat 64 bs.length - pos = n := by
          apply BitVec.eq_of_toNat_eq; omega
        rw [← hEq]; bv_omega
    simp only [hUle, ↓reduceIte]
    prog_steps_block
    have hLongZero := long_tag_zext64_and1_ne_zero cap
    simp only [hLongZero, ↓reduceIte]
    have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by bv_omega
    have hBufSplit := ptsTo_split_at_byte dataPtr (bs ++ [0#8]) pos.toNat (by simp; omega) (by simp; omega)
    refine Entails.trans (by rw [hBufSplit]; exact Entails.refl _) ?_
    rw [hNewSz]
    rw [show Val.int W.w64 pos = Val.int W.w64 (BitVec.ofNat 64 pos.toNat) from congrArg _ hPosBv]
    prog_steps
    dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
    change _ ⊢ |==> (emp ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat))
    rw [emp_sepConj]
    have hTakeEq : (bs ++ [0#8]).take pos.toNat = Pure.strErase bs pos.toNat n.toNat := by
      rw [hEraseEq]
      exact List.take_append_of_le_length hpos
    have hNewLen : (Pure.strErase bs pos.toNat n.toNat).length = pos.toNat := by
      rw [hEraseEq, List.length_take]; omega
    rw [hTakeEq]
    refine Entails.trans ?_ (bupd_mono (libcxxStringAt_of_long block sPtr _ cap dataPtr))
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 pos.toNat) ∗
            ptsToU64 (sPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full (Pure.strErase bs pos.toNat n.toNat) ∗
            ptsToU8 (dataPtr + BitVec.ofNat 64 pos.toNat) .full 0#8 ∗
            ptsTo (dataPtr + BitVec.ofNat 64 (pos.toNat + 1)) .full ((bs ++ [0#8]).drop (pos.toNat + 1)) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap) ?_
    simpa only [hNewLen] using long_buf_repack (block := block) (sPtr := sPtr) (dataPtr := dataPtr)
      (newBs := Pure.strErase bs pos.toNat n.toNat) (rest := (bs ++ [0#8]).drop (pos.toNat + 1))
      (oldLen := bs.length) (cap := cap)
      heven hcap (by omega) hlen hne hva (by simp; omega)
  · -- Move case: call `memmove`
    have hLt : pos.toNat + n.toNat < bs.length := by
      have hSub : (BitVec.ofNat 64 bs.length - pos).toNat = bs.length - pos.toNat := by bv_omega
      rw [Bool.not_eq_true, BitVec.ule_eq_decide, decide_eq_false_iff_not] at hUle
      omega
    have hUltFalse : (BitVec.ofNat 64 bs.length - pos).ult n = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
      have hSub : (BitVec.ofNat 64 bs.length - pos).toNat = bs.length - pos.toNat := by bv_omega
      omega
    simp only [hUle, Bool.false_eq_true, ↓reduceIte, hUltFalse]
    prog_steps_block
    have hCallExt : arm64V4Arch.hasCall (extMoveEnv pl) 0 1
        (memmoveInBufV4Spec dataPtr (bs ++ [0#8]) pos.toNat (pos.toNat + n.toNat)) :=
      ⟨rfl, rfl, dataPtr, bs ++ [0#8], pos.toNat, pos.toNat + n.toNat, rfl⟩
    refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := extMoveProg) (ext := extMoveEnv pl)
      (spec := memmoveInBufV4Spec dataPtr (bs ++ [0#8]) pos.toNat (pos.toNat + n.toNat))
      (F := ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (sPtr + 16#64) .full dataPtr ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap)
      rfl hCallExt ?_ ?_
    · refine Entails.trans ?_ (bupd_intro _)
      dsimp only [memmoveInBufV4Spec, mkV4GprSpec, envGetList, envGet, matchGprList]
      refine Entails.trans (by sep_perm :
          ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (sPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          block dataPtr cap ⊢
          ptsTo dataPtr .full (bs ++ [0#8]) ∗
          (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (sPtr + 16#64) .full dataPtr ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           block dataPtr cap)) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _))
      have hRemToNat : (BitVec.ofNat 64 bs.length - pos - n).toNat = bs.length - (pos.toNat + n.toNat) := by
        bv_omega
      have hVa64 : dataPtr.toNat + (bs ++ [0#8]).length ≤ 2 ^ 64 := by
        unfold USER_VA_LIMIT at hva; simp; omega
      have hLt63 : (BitVec.ofNat 64 bs.length - pos - n).toNat < 2 ^ 63 := by
        unfold USER_VA_LIMIT at hva; omega
      refine ⟨by bv_omega, by bv_omega, by simp; omega, by simp; omega, hLt63, hVa64⟩
    · intro rets
      dsimp only [memmoveInBufV4Spec, mkV4GprSpec, envGetList, envGet, matchGprList]
      let movedRaw := AtomSep.Pure.writeSlice (bs ++ [0#8]) pos.toNat
        (AtomSep.Pure.readSlice (bs ++ [0#8]) (pos.toNat + n.toNat)
          (BitVec.ofNat 64 bs.length - pos - n).toNat)
      refine matchGprList_elim1_sep (P := fun r0 =>
          ptsTo dataPtr .full movedRaw ∗ ⌜r0 = dataPtr + pos⌝)
        (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _) fun r0 => ?_
      refine Entails.trans (by sep_perm :
          (ptsTo dataPtr .full movedRaw ∗ ⌜r0 = dataPtr + pos⌝) ∗
            (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
             ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (sPtr + 16#64) .full dataPtr ∗
             ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
             block dataPtr cap) ⊢
          ⌜r0 = dataPtr + pos⌝ ∗ (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (sPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full movedRaw ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap))
        (pure_sepConj_elim_left fun _ => ?_)
      prog_steps_block; prog_steps_block
      have hLongZero := long_tag_zext64_and1_ne_zero cap
      simp only [hLongZero, ↓reduceIte]
      have hRemEq : (BitVec.ofNat 64 bs.length - pos - n).toNat = bs.length - (pos.toNat + n.toNat) := by
        bv_omega
      have hNewLenEq : BitVec.ofNat 64 bs.length - n = BitVec.ofNat 64 (bs.length - n.toNat) := by
        bv_omega
      rw [hNewLenEq]
      dsimp only [movedRaw]
      rw [hRemEq]
      let moved := AtomSep.Pure.writeSlice (bs ++ [0#8]) pos.toNat
        (AtomSep.Pure.readSlice (bs ++ [0#8]) (pos.toNat + n.toNat) (bs.length - (pos.toNat + n.toNat)))
      have hMoveProps : moved.take (bs.length - n.toNat) = Pure.strErase bs pos.toNat n.toNat ∧
          moved.length = bs.length + 1 := by
        have h := writeSlice_erase_take bs [0#8] pos.toNat n.toNat (by omega)
        dsimp only at h
        exact ⟨h.1, by rw [h.2]; simp⟩
      have hMovedSplit := ptsTo_split_at_byte dataPtr moved (bs.length - n.toNat)
        (by omega) (by omega)
      refine Entails.trans (by rw [hMovedSplit]; exact Entails.refl _) ?_
      prog_steps
      dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
      change _ ⊢ |==> (emp ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat))
      rw [emp_sepConj]
      rw [hMoveProps.1]
      have hNewLen : (Pure.strErase bs pos.toNat n.toNat).length = bs.length - n.toNat := by
        rw [Pure.strErase_length hpos]; omega
      refine Entails.trans ?_ (bupd_mono (libcxxStringAt_of_long block sPtr _ cap dataPtr))
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
              ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 (bs.length - n.toNat)) ∗
              ptsToU64 (sPtr + 16#64) .full dataPtr ∗
              ptsTo dataPtr .full (Pure.strErase bs pos.toNat n.toNat) ∗
              ptsToU8 (dataPtr + BitVec.ofNat 64 (bs.length - n.toNat)) .full 0#8 ∗
              ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - n.toNat + 1)) .full
                (moved.drop (bs.length - n.toNat + 1)) ∗
              ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
              block dataPtr cap) ?_
      simpa only [hNewLen] using long_buf_repack (block := block) (sPtr := sPtr) (dataPtr := dataPtr)
        (newBs := Pure.strErase bs pos.toNat n.toNat) (rest := moved.drop (bs.length - n.toNat + 1))
        (oldLen := bs.length) (cap := cap)
        heven hcap (by omega) hlen hne hva (by simp [hMoveProps.2]; omega)

public section

/-- Placement-generic `AbiCallOk` contract for
    `std::__1::basic_string<char>::__erase_external_with_move(size_t, size_t)`
    (`std_1_basic_string_erase_external_with_moveAtom`, `136` B / `34` insns),
    proved on ProofLib V5 Tier 0 (`MidProg`). -/
theorem string_erase_external_with_move_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_erase_external_with_moveAtom pl)
    (hven : pl.veneerAt std_1_basic_string_erase_external_with_moveAtom.id 0x50 = none)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec base bufBs dstOff srcOff)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_erase_external_with_moveAtom.id) ctx
      (stringEraseExtMoveSpec block sPtr pos n bs memmoveStack) := by
  let ext := extMoveEnv pl
  let stackOf : SymId → Nat := fun s => if s == 0 then memmoveStack else 48 + memmoveStack
  have hLookup0 : stringEraseExtMove_ccTable.lookup 0 = some (aapcs64CallConv 3 0 0 0 false) := by decide
  have hLookup1 : stringEraseExtMove_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hSig0 : callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) (stackOf 1) .sysv =
      some (.c 3 0 (48 + memmoveStack) .sysv) := rfl
  have hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) .sysv = some sig' →
      ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp) := by
    intro s cId c sig' sp ⟨hs, hcId, base, bufBs, dstOff, srcOff, hsp⟩ hLk hSig
    subst hs hcId hsp
    change stringEraseExtMove_ccTable.lookup 1 = some c at hLk
    rw [hLookup1] at hLk
    cases hLk
    have hSig1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) memmoveStack .sysv =
        some (.c 3 1 memmoveStack .sysv) := rfl
    change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) memmoveStack .sysv = some sig' at hSig
    rw [hSig1] at hSig
    cases hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 1)
      (stackNeed := memmoveStack) (Nat.zero_le _)
      (fun rb => Entails.refl _)
      (fun rb rb' => Entails.refl _)
      (hmemmove base bufBs dstOff srcOff)
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 3 0 0 0 false) (stackOf 1) .sysv stringEraseExtMove_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hVen := extMove_atomVeneers (ctx := ctx) hven
    have hLo := stringEraseExtMove_lowerSoundWith onExit pl ctx envCtx memmoveStack
      (fun _ => memmoveStack) hcode hVen (fun _ _ => Nat.le_refl _)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stringEraseExtMove_hints, List.mem_singleton] at hMem
        subst hMem
        refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        simpa [ext, extMoveEnv, LinkPlacement.resolveTarget] using hSpec)
    have hCcEq : stringEraseExtMove_cc = aapcs64CallConv 3 0 0 0 false := by decide
    have hSnEq : stringEraseExtMove_hints.frameSize + memmoveStack = stackOf 1 := by
      simp [stringEraseExtMove_hints, stackOf]
    simpa [ext, extMoveEnv, hCcEq, hSnEq] using hLo.forget
  have hOk := abiCallOk_of_singleMidFn_noTpidr
    (sym := 1) (ccId := 0) (fn := stringEraseExtMove_l2)
    (spec := extMoveV4Spec block sPtr pos n bs)
    hExt hLookup0 hSig0 hLower ?_
  · exact hOk
  · intro args
    dsimp only [extMoveV4Spec, mkV4GprSpec]
    refine matchGprList_elim3 (Q := fun a =>
        wpProgCall arm64V4Arch .erased extMoveProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 a
          (fun rets => matchGprList 3 a fun _ => matchGprList 0 rets fun _ =>
            LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)))
      fun a0 a1 a2 => ?_
    dsimp only [matchGprList]
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, hpos⟩ => ?_
    subst a0 a1 a2
    by_cases hn0 : n = 0#64
    · prog_inline
      intro ab _
      prog_steps_block
      simp only [hn0, beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      dsimp only [matchGprList]
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Pure.strErase_zero_count]
      exact Entails.refl _
    · exact libcxxStringAt_cases
        (extMove_wp_sso block sPtr pos n bs hpos hn0)
        (fun cap dataPtr => extMove_wp_long block sPtr pos n bs cap dataPtr hpos hn0)

/-- Placement-generic `FnSpecAt` contract for
    `std::__1::basic_string<char>::__erase_external_with_move(size_t, size_t)`. -/
theorem string_erase_external_with_move_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_erase_external_with_moveAtom pl)
    (hven : pl.veneerAt std_1_basic_string_erase_external_with_moveAtom.id 0x50 = none)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec base bufBs dstOff srcOff)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_basic_string_erase_external_with_moveAtom.id)
      (CallSpec.ofAbiSpec (.c 3 0 (48 + memmoveStack))
        (stringEraseExtMoveSpec block sPtr pos n bs memmoveStack)) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (string_erase_external_with_move_abi_ok block sPtr pos n bs memmoveStack hcode hven hmemmove)

/-- Symbol-addressed `@[fn_spec]` theorem for
    `std::__1::basic_string<char>::__erase_external_with_move(size_t, size_t)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm"]
theorem string_erase_external_with_move_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm" =
      pl.atomAddr std_1_basic_string_erase_external_with_moveAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_erase_external_with_moveAtom pl)
    (hven : pl.veneerAt std_1_basic_string_erase_external_with_moveAtom.id 0x50 = none)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec base bufBs dstOff srcOff)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm")
      ctx (stringEraseExtMoveSpec block sPtr pos n bs memmoveStack) :=
  hsym ▸ string_erase_external_with_move_abi_ok block sPtr pos n bs memmoveStack hcode hven hmemmove

end -- public section

/-! ## 4. V5 Tier-0 (`MidProg`) Proof of `basic_string<char>::erase(size_t, size_t)` -/

private def eraseExtSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm"

private def eraseExtV4Spec (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun
      | [x0, x1, x2] =>
        ⌜x0 = sPtr ∧ x1 = pos ∧ x2 = n ∧ pos.toNat ≤ bs.length⌝ ∗
        LibcxxStringAt block sPtr bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat))

private def eraseSymAddr (pl : LinkPlacement) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr eraseExtSym
  else pl.atomAddr std_1_basic_string_eraseAtom.id

private def eraseEnv (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) : Arm64EnvCtx :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (Arm64EnvCtx.empty (eraseSymAddr pl) stringErase_ccTable)
    0 1 (eraseExtV4Spec block sPtr pos n bs)

private def eraseProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := stringErase_l2, cc := 0 }

private def eraseV4Spec (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 0 3 1
    (fun
      | [x0, x1, x2] =>
        ⌜x0 = sPtr ∧ x1 = pos ∧ x2 = n ∧ pos.toNat ≤ bs.length⌝ ∗
        LibcxxStringAt block sPtr bs
      | _ => ⌜False⌝)
    (fun _ => fun
      | [r0] =>
        ⌜r0 = sPtr⌝ ∗
        LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)
      | _ => ⌜False⌝)

private theorem erase_liveVeneers {ctx : SepProp} {pl : LinkPlacement}
    (hven : pl.veneerAt std_1_basic_string_eraseAtom.id 0x34 = none) :
    ctx ⊢ AtomLiveVeneersLoaded std_1_basic_string_eraseAtom stringErase_hints pl := by
  have hEmp : emp ⊢ AtomLiveVeneersLoaded std_1_basic_string_eraseAtom stringErase_hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      have hOffs : r.offset = 0x34 ∨ r.offset = 0x6c := by
        have hall : std_1_basic_string_eraseAtom.relocs.all
            (fun r => r.offset == 0x34 || r.offset == 0x6c) = true := by decide
        have := List.all_eq_true.mp hall r hr
        simpa [Bool.or_eq_true, beq_iff_eq] using this
      rcases hOffs with h34 | h6c
      · rw [h34]; exact hven
      · rw [h6c] at hLive
        have hDead : ¬ isLiveAtomOffset stringErase_hints 0x6c := by
          unfold isLiveAtomOffset; decide
        exact (hDead hLive).elim
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem erase_lower_l2_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (extStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_eraseAtom pl)
    (hven : pl.veneerAt std_1_basic_string_eraseAtom.id 0x34 = none)
    (hndef : pl.undefWeak eraseExtSym = false)
    (hExtCall : ∀ (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      stringErase_ccTable.lookup 1 = some calleeCc →
      callConvToCallSig? calleeCc extStack .sysv = some sig →
      envCtx.calls 0 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr eraseExtSym) (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_eraseAtom.id) ctx envCtx
      stringErase_cc (32 + extStack) .sysv stringErase_l2 := by
  have hVen := erase_liveVeneers (ctx := ctx) hven
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    std_1_basic_string_eraseAtom pl ctx stringErase_ccTable stringErase_cc
    stringErase_hints stringErase_l1 envCtx extStack (fun _ => extStack)
    (by decide) (fun _ h => h) (by decide) hcode hVen stringErase_atom_ok
    (fun _ _ => Nat.le_refl _)
    (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [stringErase_hints, List.mem_singleton] at hMem
      subst hMem
      refine ⟨?_, ?_⟩
      · simpa [LinkPlacement.isUndefWeakTarget, eraseExtSym] using hndef
      · have hSpec := hExtCall calleeCc sig spec hLk hSig hCall
        simpa [LinkPlacement.resolveTarget, eraseExtSym] using hSpec)
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp
      (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic) stringErase_l2 stringErase_l1 :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp
      (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
      stringErase_l1 (ProofLib.V4.L2.L2Hints.canonical .erased [] [])
      (by simp [ProofLib.V4.L2.RodataCtxOk, ProofLib.V4.L2.L2Hints.canonical])
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup,
        ProofLib.V4.L2.L2Hints.canonical])
  have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := stringErase_l2)
    (fnLo := stringErase_l1) rfl (affine_elim ctx) hRef hLo1
  have hSn : stringErase_hints.frameSize + extStack = 32 + extStack := by
    simp [stringErase_hints]
  simpa [hSn] using hLo2.forget

private theorem bv64_add1_eq_zero_iff (n : BitVec 64) :
    (n + 1#64 == 0#64) = true ↔ n = -1#64 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have : n = n + 1#64 - 1#64 := by bv_omega
    rw [h] at this; simpa using this
  · intro h; subst h; decide

private theorem erase_wp_sso {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8))
    (hpos : pos.toNat ≤ bs.length) :
    LibcxxStringSsoAt sPtr bs ⊢
      wpProgCall arm64V4Arch .erased eraseProg (eraseEnv pl block sPtr pos n bs)
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        [.int .w64 sPtr, .int .w64 pos, .int .w64 n]
        (fun rets => matchGprList 1 rets fun
          | [r0] => ⌜r0 = sPtr⌝ ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)
          | _ => ⌜False⌝) := by
  unfold LibcxxStringSsoAt
  refine pure_sepConj_elim_left fun hlen => ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
          (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (sPtr + 1#64) .full bs ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) ?_
  refine wpProgCall_materialize_uninit arm64V4Arch _ _ _ _ _ _ _ _ _ _ _ _ fun slack hslack => ?_
  change (ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
      (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (sPtr + 1#64) .full bs ∗
       ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8)) ⊢ _
  let buf : List (BitVec 8) := bs ++ [0#8] ++ slack
  have hBufLen : buf.length = 23 := by simp [buf, hslack]; omega
  have hJoin := sso_buf_join sPtr bs slack hlen hslack
  refine Entails.trans (by rw [← hJoin]; sep_perm :
      _ ⊢ ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (sPtr + 1#64) .full buf) ?_
  have hSplit := sso_buf_split_words sPtr buf hBufLen
  refine Entails.trans (by rw [hSplit]; exact Entails.refl _) ?_
  refine wpProgCall_enter (A := arm64V4Arch) (P := eraseProg)
    (mf := { fn := stringErase_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  change (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      (ptsTo (sPtr + 1#64) .full (buf.take 7) ∗
       ptsToU64 (sPtr + 8#64) .full (Arm64.word64OfBytesLE buf 7) ∗
       ptsToU64 (sPtr + 16#64) .full (Arm64.word64OfBytesLE buf 15))) ∗ emp ⊢ _
  rw [sepConj_emp]
  prog_steps_block
  refine Entails.trans (by rw [← hSplit]; exact Entails.refl _) ?_
  have hTag := sso_tag_zext32_and1_eq_zero hlen
  have hLenEq := sso_tag_zext64_lsr1 hlen
  have hNotHi : ((BitVec.ofNat 64 bs.length).ult pos) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; bv_omega
  simp only [hTag, hLenEq, hNotHi, ↓reduceIte, Bool.false_eq_true]
  prog_steps_block
  by_cases hnPos : n = -1#64
  · -- Fast truncation path (`n = npos = -1#64`)
    have hCmn : (n + 1#64 == 0#64) = true := (bv64_add1_eq_zero_iff n).mpr hnPos
    simp only [hCmn, ↓reduceIte]
    prog_steps_block
    have hTagZero := sso_tag_zext64_and1_ne_zero hlen
    simp only [hTagZero, Bool.false_eq_true, ↓reduceIte]
    have hEraseEq : Pure.strErase bs pos.toNat n.toNat = bs.take pos.toNat := by
      apply Pure.strErase_suffix
      rw [hnPos]
      have hNeg1 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      omega
    have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by bv_omega
    have hBufSplit := ptsTo_split_at_byte (sPtr + 1#64) buf pos.toNat (by omega) (by omega)
    refine Entails.trans (by rw [hBufSplit]; exact Entails.refl _) ?_
    rw [show Val.int W.w64 pos = Val.int W.w64 (BitVec.ofNat 64 pos.toNat) from congrArg _ hPosBv]
    prog_steps
    dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
    change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)))
    rw [emp_sepConj]
    have hTagNew : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 pos.toNat) <<< 1) =
        BitVec.ofNat 8 (pos.toNat * 2) := bv32_lsl1_trunc8 pos.toNat
    rw [hTagNew]
    have hTakeEq : buf.take pos.toNat = Pure.strErase bs pos.toNat n.toNat := by
      rw [hEraseEq]
      simp only [buf, List.append_assoc]
      exact List.take_append_of_le_length hpos
    have hNewLen : (Pure.strErase bs pos.toNat n.toNat).length = pos.toNat := by
      rw [hEraseEq, List.length_take]; omega
    rw [hTakeEq]
    refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left rfl (libcxxStringAt_of_sso block sPtr _)))
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU8 sPtr .full (BitVec.ofNat 8 (pos.toNat * 2)) ∗
            ptsTo (sPtr + 1#64) .full (Pure.strErase bs pos.toNat n.toNat) ∗
            ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) .full 0#8 ∗
            ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + 1)) .full (buf.drop (pos.toNat + 1))) ?_
    simpa only [hNewLen] using sso_buf_repack (sPtr := sPtr)
      (newBs := Pure.strErase bs pos.toNat n.toNat) (rest := buf.drop (pos.toNat + 1))
      (by omega) (by simp [hBufLen]; omega)
  · -- Delegate to `__erase_external_with_move` (`n ≠ -1#64`)
    have hCmn : (n + 1#64 == 0#64) = false := by
      cases h : (n + 1#64 == 0#64) with
      | false => rfl
      | true => exact absurd ((bv64_add1_eq_zero_iff n).mp h) hnPos
    simp only [hCmn, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hCallExt : arm64V4Arch.hasCall (eraseEnv pl block sPtr pos n bs) 0 1
        (eraseExtV4Spec block sPtr pos n bs) := Or.inl ⟨rfl, rfl, rfl⟩
    refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := eraseProg)
      (ext := eraseEnv pl block sPtr pos n bs)
      (spec := eraseExtV4Spec block sPtr pos n bs)
      (F := emp) rfl hCallExt ?_ ?_
    · dsimp only [eraseExtV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
      change _ ⊢ |==> ((⌜sPtr = sPtr ∧ pos = pos ∧ n = n ∧ pos.toNat ≤ bs.length⌝ ∗
        LibcxxStringAt block sPtr bs) ∗ emp)
      rw [sepConj_emp, ← hJoin]
      refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
               ptsTo (sPtr + 1#64) .full bs ∗
               ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8) ∗
              ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _) (ptsTo_uninit_of_full _ slack)) ?_
      rw [hslack]
      refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, hpos⟩ ?_
      refine Entails.trans ?_ (libcxxStringAt_of_sso block sPtr bs)
      unfold LibcxxStringSsoAt
      exact pure_sepConj_intro_left hlen (by sep_perm)
    · intro rets
      dsimp only [eraseExtV4Spec, mkV4GprSpec, envGetList, envGet, matchGprList]
      refine matchGprList_elim0_sep (P := LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat))
        (F := emp) (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _) ?_
      rw [sepConj_emp]
      prog_steps
      dsimp only [matchGprList, midAllocaRes]
      change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)))
      rw [emp_sepConj]
      exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _)

private theorem erase_wp_long {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (dataPtr : BitVec 64)
    (hpos : pos.toNat ≤ bs.length) :
    LibcxxStringLongAt block sPtr bs cap dataPtr ⊢
      wpProgCall arm64V4Arch .erased eraseProg (eraseEnv pl block sPtr pos n bs)
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        [.int .w64 sPtr, .int .w64 pos, .int .w64 n]
        (fun rets => matchGprList 1 rets fun
          | [r0] => ⌜r0 = sPtr⌝ ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)
          | _ => ⌜False⌝) := by
  unfold LibcxxStringLongAt
  refine pure_sepConj_elim_left fun ⟨heven, hcap, hlen, hne, hva⟩ => ?_
  have hCapLt64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  have hBsLt64 : bs.length < 2 ^ 64 := by omega
  refine wpProgCall_enter (A := arm64V4Arch) (P := eraseProg)
    (mf := { fn := stringErase_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  change (ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (sPtr + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block dataPtr cap) ∗ emp ⊢ _
  rw [sepConj_emp]
  prog_steps_block
  have hLongTag := long_tag_zext32_and1_ne_zero cap
  have hNotHi : ((BitVec.ofNat 64 bs.length).ult pos) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; bv_omega
  simp only [hLongTag, hNotHi, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  by_cases hnPos : n = -1#64
  · -- Fast truncation path (`n = npos = -1#64`)
    have hCmn : (n + 1#64 == 0#64) = true := (bv64_add1_eq_zero_iff n).mpr hnPos
    simp only [hCmn, ↓reduceIte]
    prog_steps_block
    have hLongZero := long_tag_zext64_and1_ne_zero cap
    simp only [hLongZero, ↓reduceIte]
    have hEraseEq : Pure.strErase bs pos.toNat n.toNat = bs.take pos.toNat := by
      apply Pure.strErase_suffix
      rw [hnPos]
      have hNeg1 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      unfold USER_VA_LIMIT at hva
      omega
    have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by bv_omega
    have hBufSplit := ptsTo_split_at_byte dataPtr (bs ++ [0#8]) pos.toNat (by simp; omega) (by simp; omega)
    refine Entails.trans (by rw [hBufSplit]; exact Entails.refl _) ?_
    rw [show Val.int W.w64 pos = Val.int W.w64 (BitVec.ofNat 64 pos.toNat) from congrArg _ hPosBv]
    prog_steps
    dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
    change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)))
    rw [emp_sepConj]
    have hTakeEq : (bs ++ [0#8]).take pos.toNat = Pure.strErase bs pos.toNat n.toNat := by
      rw [hEraseEq]
      exact List.take_append_of_le_length hpos
    have hNewLen : (Pure.strErase bs pos.toNat n.toNat).length = pos.toNat := by
      rw [hEraseEq, List.length_take]; omega
    rw [hTakeEq]
    refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left rfl (libcxxStringAt_of_long block sPtr _ cap dataPtr)))
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 sPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 pos.toNat) ∗
            ptsToU64 (sPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full (Pure.strErase bs pos.toNat n.toNat) ∗
            ptsToU8 (dataPtr + BitVec.ofNat 64 pos.toNat) .full 0#8 ∗
            ptsTo (dataPtr + BitVec.ofNat 64 (pos.toNat + 1)) .full ((bs ++ [0#8]).drop (pos.toNat + 1)) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap) ?_
    simpa only [hNewLen] using long_buf_repack (block := block) (sPtr := sPtr) (dataPtr := dataPtr)
      (newBs := Pure.strErase bs pos.toNat n.toNat) (rest := (bs ++ [0#8]).drop (pos.toNat + 1))
      (oldLen := bs.length) (cap := cap)
      heven hcap (by omega) hlen hne hva (by simp; omega)
  · -- Delegate to `__erase_external_with_move` (`n ≠ -1#64`)
    have hCmn : (n + 1#64 == 0#64) = false := by
      cases h : (n + 1#64 == 0#64) with
      | false => rfl
      | true => exact absurd ((bv64_add1_eq_zero_iff n).mp h) hnPos
    simp only [hCmn, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hCallExt : arm64V4Arch.hasCall (eraseEnv pl block sPtr pos n bs) 0 1
        (eraseExtV4Spec block sPtr pos n bs) := Or.inl ⟨rfl, rfl, rfl⟩
    refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := eraseProg)
      (ext := eraseEnv pl block sPtr pos n bs)
      (spec := eraseExtV4Spec block sPtr pos n bs)
      (F := emp) rfl hCallExt ?_ ?_
    · refine Entails.trans ?_ (bupd_intro _)
      dsimp only [eraseExtV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
      change _ ⊢ ((⌜sPtr = sPtr ∧ pos = pos ∧ n = n ∧ pos.toNat ≤ bs.length⌝ ∗
        LibcxxStringAt block sPtr bs) ∗ emp)
      rw [sepConj_emp]
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, hpos⟩ ?_
      refine Entails.trans ?_ (libcxxStringAt_of_long block sPtr bs cap dataPtr)
      unfold LibcxxStringLongAt
      exact pure_sepConj_intro_left ⟨heven, hcap, hlen, hne, hva⟩ (by sep_perm)
    · intro rets
      dsimp only [eraseExtV4Spec, mkV4GprSpec, envGetList, envGet, matchGprList]
      refine matchGprList_elim0_sep (P := LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat))
        (F := emp) (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _) ?_
      rw [sepConj_emp]
      prog_steps
      dsimp only [matchGprList, midAllocaRes]
      change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)))
      rw [emp_sepConj]
      exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _)

public section

/-- Placement-generic `AbiCallOk` contract for
    `std::__1::basic_string<char>::erase(size_t, size_t)`
    (`std_1_basic_string_eraseAtom`, `112` B / `28` insns),
    proved on ProofLib V5 Tier 0 (`MidProg`). -/
theorem string_erase_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_eraseAtom pl)
    (hven : pl.veneerAt std_1_basic_string_eraseAtom.id 0x34 = none)
    (hndef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm" = false)
    (hext : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm")
      ctx (stringEraseExtMoveSpec block sPtr pos n bs memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_eraseAtom.id) ctx
      (stringEraseSpec block sPtr pos n bs memmoveStack) := by
  let ext := eraseEnv pl block sPtr pos n bs
  let stackOf : SymId → Nat := fun s => if s == 0 then 48 + memmoveStack else 80 + memmoveStack
  have hLookup0 : stringErase_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hLookup1 : stringErase_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
  have hSig0 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv =
      some (.c 3 1 (80 + memmoveStack) .sysv) := rfl
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty (eraseSymAddr pl) stringErase_ccTable stackOf)
      hLookup1 (Nat.le_refl _)
      (fun rb => Entails.refl _)
      (fun rb rb' => Entails.refl _)
      hext
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 1) .sysv stringErase_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hLo := erase_lower_l2_liveVeneers (onExit := onExit) (pl := pl) (ctx := ctx)
      envCtx (48 + memmoveStack) hcode hven hndef
      (fun calleeCc sig spec hLk hSig hCall => by
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        simpa [ext, eraseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
          eraseSymAddr] using hSpec)
    have hCcEq : stringErase_cc = aapcs64CallConv 3 1 0 0 false := by decide
    have hSnEq : 32 + (48 + memmoveStack) = stackOf 1 := by
      change 32 + (48 + memmoveStack) = 80 + memmoveStack; omega
    simpa [ext, eraseEnv, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
      eraseSymAddr, hCcEq, hSnEq] using hLo
  have hOk := abiCallOk_of_singleMidFn_noTpidr
    (sym := 1) (ccId := 0) (fn := stringErase_l2)
    (spec := eraseV4Spec block sPtr pos n bs)
    hExt hLookup0 hSig0 hLower ?_
  · exact hOk
  · intro args
    dsimp only [eraseV4Spec, mkV4GprSpec]
    refine matchGprList_elim3 (Q := fun a =>
        wpProgCall arm64V4Arch .erased eraseProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 a
          (fun rets => matchGprList 3 a fun _ => matchGprList 1 rets fun
            | [r0] => ⌜r0 = sPtr⌝ ∗ LibcxxStringAt block sPtr (Pure.strErase bs pos.toNat n.toNat)
            | _ => ⌜False⌝))
      fun a0 a1 a2 => ?_
    dsimp only [matchGprList]
    refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, hpos⟩ => ?_
    subst a0 a1 a2
    exact libcxxStringAt_cases
      (erase_wp_sso block sPtr pos n bs hpos)
      (fun cap dataPtr => erase_wp_long block sPtr pos n bs cap dataPtr hpos)

/-- Placement-generic `FnSpecAt` contract for
    `std::__1::basic_string<char>::erase(size_t, size_t)`. -/
theorem string_erase_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_eraseAtom pl)
    (hven : pl.veneerAt std_1_basic_string_eraseAtom.id 0x34 = none)
    (hndef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm" = false)
    (hext : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm")
      ctx (stringEraseExtMoveSpec block sPtr pos n bs memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_basic_string_eraseAtom.id)
      (CallSpec.ofAbiSpec (.c 3 1 (80 + memmoveStack))
        (stringEraseSpec block sPtr pos n bs memmoveStack)) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (string_erase_abi_ok block sPtr pos n bs memmoveStack hcode hven hndef hext)

/-- Symbol-addressed `@[fn_spec]` theorem for
    `std::__1::basic_string<char>::erase(size_t, size_t)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE5eraseEmm"]
theorem string_erase_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE5eraseEmm" =
      pl.atomAddr std_1_basic_string_eraseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_eraseAtom pl)
    (hven : pl.veneerAt std_1_basic_string_eraseAtom.id 0x34 = none)
    (hndef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm" = false)
    (hext : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm")
      ctx (stringEraseExtMoveSpec block sPtr pos n bs memmoveStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE5eraseEmm")
      ctx (stringEraseSpec block sPtr pos n bs memmoveStack) :=
  hsym ▸ string_erase_abi_ok block sPtr pos n bs memmoveStack hcode hven hndef hext

end -- public section

end VerifiedLibraries.Libcxx
