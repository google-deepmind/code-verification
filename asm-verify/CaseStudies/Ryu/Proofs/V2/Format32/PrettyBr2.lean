/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyEpi
import CaseStudies.Ryu.Proofs.V2.Format32.PrettyWm

/-!
# `ryu::pretty::format32` Output Stage: Branch 2 (`CaseStudies.Ryu.Proofs.Format32.PrettyBr2`)

- **Role:** `Role::Proof` (untrusted).
- **Key Exports** (namespace `CaseStudies.Ryu.Format32Pretty`):
  - `f32_branch2`: Layout 2 (`k < 0 ∧ 0 < decimalLength d + k ≤ 13`), from `+0x73c` through
    inlined `write_mantissa` (copy B), `bl memmove` at `+0x924`, `'.'` store (`+0x92c`),
    and epilogue (`+0x934..+0x940`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format32Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure `listMove` + `'.'` Lemma and Post-`write_mantissa` `memmove` Tail (`+0x914`) -/

private theorem writeSlice_getElem? (bs src : List (BitVec 8)) (o j : Nat)
    (h : o + src.length ≤ bs.length) :
    (writeSlice bs o src)[j]? =
      if o ≤ j ∧ j < o + src.length then src[j - o]? else bs[j]? := by
  have hget := getD_writeSlice bs src o j 0#8 h
  have hlen := writeSlice_length (bs := bs) (off := o) (patch := src) h
  by_cases hj : j < bs.length
  · have h1 : (writeSlice bs o src)[j]? = some ((writeSlice bs o src).getD j 0#8) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h1, hget]
    split
    · next hcond =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  · rw [List.getElem?_eq_none (by omega)]
    split
    · omega
    · rw [List.getElem?_eq_none (by omega)]

private theorem readSlice_getElem? (bs : List (BitVec 8)) (off len j : Nat)
    (_h : off + len ≤ bs.length) :
    (readSlice bs off len)[j]? = if j < len then bs[off + j]? else none := by
  simp only [readSlice, List.getElem?_take, List.getElem?_drop]

private theorem listMove_getElem? (bs : List (BitVec 8)) (dstOff srcOff len j : Nat)
    (hdst : dstOff + len ≤ bs.length) (hsrc : srcOff + len ≤ bs.length) :
    (listMove bs dstOff srcOff len)[j]? =
      if dstOff ≤ j ∧ j < dstOff + len then bs[srcOff + (j - dstOff)]? else bs[j]? := by
  unfold listMove
  have hrl : (readSlice bs srcOff len).length = len := by simp [readSlice]; omega
  rw [writeSlice_getElem? bs _ dstOff j (by omega), hrl]
  split
  · next hcond =>
    rw [readSlice_getElem? bs srcOff len (j - dstOff) hsrc,
      ite_eq_left_iff.mpr (by intro h; exfalso; omega)]
  · rfl

/-- `memmove(buf + o, buf + o + 1, kk)` then `buf[o + kk] := '.'` turns `A` at `buf[o+1..]`
    into `A.take kk ++ "." ++ A.drop kk` at `buf[o..]`. -/
private theorem move_dot (bs A : List (BitVec 8)) (o kk : Nat) (hkk : kk ≤ A.length)
    (hb : o + 1 + A.length ≤ bs.length) :
    writeSlice (listMove (writeSlice bs (o + 1) A) o (o + 1) kk) (o + kk) [46#8] =
      writeSlice bs o (A.take kk ++ ascii!"." ++ A.drop kk) := by
  have hw : (writeSlice bs (o + 1) A).length = bs.length := writeSlice_length (by omega)
  have hm : (listMove (writeSlice bs (o + 1) A) o (o + 1) kk).length = bs.length := by
    rw [listMove_length (by omega) (by omega), hw]
  apply List.ext_getElem?
  intro j
  rw [writeSlice_getElem? _ [46#8] (o + kk) j (by simp [hm]; omega),
      listMove_getElem? _ o (o + 1) kk j (by omega) (by omega),
      writeSlice_getElem? bs (A.take kk ++ ascii!"." ++ A.drop kk) o j (by simp; omega),
      writeSlice_getElem? bs A (o + 1) _ (by omega),
      writeSlice_getElem? bs A (o + 1) _ (by omega)]
  simp only [List.getElem?_append, List.length_append, List.length_take, List.length_cons,
    List.length_nil, List.getElem?_take, List.getElem?_drop, List.length_drop]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega) |
    (rw [show j - o - min kk A.length = 0 by omega]; rfl)

private theorem br2_memmove (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hven : pl.veneerAt format32AtomId 0x924 = none)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int) (kk : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hk0 : k < 0)
    (hkk_eq : (decimalLength d : Int) + k = kk)
    (hkk1 : 0 < (decimalLength d : Int) + k)
    (hkk2 : (decimalLength d : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx19 : rb.x19 = BitVec.ofNat 64 kk)
    (hx21 : rb.x21 = BitVec.ofNat 64 (sign.toNat + decimalLength d + 1)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x914#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs (sign.toNat + 1) (asc d)))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hbuf_va : buf.toNat + 24 ≤ 2 ^ 64 := hbuf.2.1
  have hsg : sign.toNat ≤ 1 := by cases sign <;> simp
  have hal : (asc d).length = decimalLength d := asc_length d
  have hlay := layout_case2 sign d k hk0 hkk1 hkk2
  rw [hkk_eq, Int.toNat_natCast] at hlay
  have hll : (ryuLayout32 sign d k).length = sign.toNat + decimalLength d + 1 := by
    rw [hlay, List.length_append, List.length_append, List.length_append, signBytes_length,
      List.length_take, List.length_drop, hal]; simp; omega
  have hbd : sign.toNat + 1 + decimalLength d ≤ 24 := by
    have : ryuMaxF32Len = 16 := rfl; omega
  have hwl1 : (writeSlice bs (sign.toNat + 1) (asc d)).length = 24 := by
    rw [writeSlice_length (by rw [hal]; omega), hlen]
  have hsp_sub_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
    rw [BitVec.toNat_sub, h48]; omega
  dsimp only [Format32Ctx, f32Frame]
  norm_regs
  rw [hsp, hx0, hx8, hx19, hx21]
  have hven' : pl.veneerAt format32Atom.id 0x924 = none := hven
  sym_steps! to 0x924
  sym_call (mm.memmove_ok buf (writeSlice bs (sign.toNat + 1) (asc d)) sign.toNat (sign.toNat + 1))
  have hkk_toNat : (BitVec.ofNat 64 kk).toNat = kk := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlm_len : (listMove (writeSlice bs (sign.toNat + 1) (asc d))
      sign.toNat (sign.toNat + 1) (BitVec.ofNat 64 kk).toNat).length = 24 := by
    rw [hkk_toNat, listMove_length (by omega) (by omega), hwl1]
  set_option atomsep.stepper.symWriteSlice true in
  sym_steps! to 0x934
  have hwr : writeSlice
      (listMove (writeSlice bs (sign.toNat + 1) (asc d))
        sign.toNat (sign.toNat + 1) (BitVec.ofNat 64 kk).toNat)
      (sign.toNat + kk)
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64))] =
      writeSlice bs sign.toNat ((asc d).take kk ++ ascii!"." ++ (asc d).drop kk) := by
    rw [hkk_toNat,
        show [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64))] =
          [46#8] from rfl]
    exact move_dot bs (asc d) sign.toNat kk (by omega) (by omega)
  sym_generalize_regs rb1 keeping [sp, x0, x22, x23, x24, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15]
  refine Reaches.mono_pre ?_
    (f32_epi onExit pl mm rb0 rb1 buf bs ((asc d).take kk ++ ascii!"." ++ (asc d).drop kk)
      sign d k 0x934#64 (Or.inr (Or.inl rfl)) hsp0 (by assumption) ?_ ?_ hbuf hlay.symm hmax)
  · dsimp only [Format32Ctx, f32Frame]; rw [hwr]; sep_perm
  · exact ⟨by rw [‹rb1.x22 = _›]; exact hhi.1,
      by rw [‹rb1.x23 = _›]; exact hhi.2.1,
      by rw [‹rb1.x24 = _›]; exact hhi.2.2.1,
      by rw [‹rb1.x25 = _›]; exact hhi.2.2.2.1,
      by rw [‹rb1.x26 = _›]; exact hhi.2.2.2.2.1,
      by rw [‹rb1.x27 = _›]; exact hhi.2.2.2.2.2.1,
      by rw [‹rb1.x28 = _›]; exact hhi.2.2.2.2.2.2.1,
      by rw [‹rb1.simd.v8 = _›]; exact hcs.d8_eq.trans hhi.2.2.2.2.2.2.2.1,
      by rw [‹rb1.simd.v9 = _›]; exact hcs.d9_eq.trans hhi.2.2.2.2.2.2.2.2.1,
      by rw [‹rb1.simd.v10 = _›]; exact hcs.d10_eq.trans hhi.2.2.2.2.2.2.2.2.2.1,
      by rw [‹rb1.simd.v11 = _›]; exact hcs.d11_eq.trans hhi.2.2.2.2.2.2.2.2.2.2.1,
      by rw [‹rb1.simd.v12 = _›]; exact hcs.d12_eq.trans hhi.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [‹rb1.simd.v13 = _›]; exact hcs.d13_eq.trans hhi.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [‹rb1.simd.v14 = _›]; exact hcs.d14_eq.trans hhi.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [‹rb1.simd.v15 = _›]; exact hcs.d15_eq.trans hhi.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · rw [‹rb1.x0 = _›]
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
      List.length_nil, hal]
    congr 1; omega

/-! ## 2. Inlined `write_mantissa` Copy B (`+0x73c..+0x7fc, +0x900..+0x910`) -/

private theorem wmB_tail10 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hven : pl.veneerAt format32AtomId 0x924 = none)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs0 bsCur : List (BitVec 8))
    (sign : Bool) (d0 d : Nat) (k : Int) (kk endOff : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs0 sign)
    (hk0 : k < 0)
    (hkk_eq : (decimalLength d0 : Int) + k = kk)
    (hkk1 : 0 < (decimalLength d0 : Int) + k)
    (hkk2 : (decimalLength d0 : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len)
    (hd1 : 1 ≤ d) (hd2 : d < 100)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ 24)
    (hbsCur : bsCur.length = 24)
    (hmerge : writeSlice bsCur (endOff - decimalLength d) (asc d) =
              writeSlice bs0 (sign.toNat + 1) (asc d0))
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = buf + BitVec.ofNat 64 endOff)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx19 : rb.x19 = BitVec.ofNat 64 kk)
    (hx21 : rb.x21 = BitVec.ofNat 64 (sign.toNat + decimalLength d0 + 1)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x7e4#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
      (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx9, hx11, hx19, hx21]
  sym_steps! to 0x7e8
  sym_branch hbr10
  · -- 1-digit at `+0x90c`, falls through to `+0x914`
    have hlt10 : d < 10 := by simp [BitVec.truncate] at hbr10; omega
    have hdl1 : decimalLength d = 1 := dl_lt10 hlt10
    ptsTo_focus buf (endOff - 1) 1
    have hrl : (readSlice bsCur (endOff - 1) 1).length = 1 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 1) = p := ⟨_, rfl⟩
    rw [buf_split_sub1 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x914
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 1)
        [BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) |||
                206158430256#64)))] =
        writeSlice bs0 (sign.toNat + 1) (asc d0) := by
      rw [orr48_raw hlt10, ← asc_lt10 hlt10,
        show endOff - 1 = endOff - decimalLength d by omega, hmerge]
    sym_generalize_regs rb1 keeping [sp, x0, x8, x19, x21, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (br2_memmove onExit pl mm hven rb0 rb1 buf bs0 sign d0 k kk hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hk0 hkk_eq hkk1 hkk2 hmax (by assumption) (by assumption) (by assumption)
        (by assumption))
  · -- 2-digit at `+0x7ec..+0x7fc`, branches to `+0x914`
    have hge10 : 10 ≤ d := by simp [BitVec.truncate] at hbr10; omega
    have hdl2 : decimalLength d = 2 := dl_2 hge10 hd2
    have hdt_off : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) <<< 1).toNat =
        2 * d := dt_uxtw1_toNat hd2
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    ptsTo_focus buf (endOff - 2) 2
    have hrl : (readSlice bsCur (endOff - 2) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 2) = p := ⟨_, rfl⟩
    rw [buf_split_sub2 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x914
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 2)
        (Arm64.leBytes16 (BitVec.truncate 16
          (BitVec.zeroExtend 64
            (Arm64.word16OfBytesLE
              (readSlice digitTableBytes
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) <<< 1).toNat 2) 0)))) =
        writeSlice bs0 (sign.toNat + 1) (asc d0) := by
      rw [hdt_off, digitTable_readSlice d hd2, leBytes16_trunc_zext_word16,
        ← hdl2, ← hmerge, asc_2 hge10 hd2]
    sym_generalize_regs rb1 keeping [sp, x0, x8, x19, x21, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (br2_memmove onExit pl mm hven rb0 rb1 buf bs0 sign d0 k kk hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hk0 hkk_eq hkk1 hkk2 hmax (by assumption) (by assumption) (by assumption)
        (by assumption))

private theorem wmB_tail100_body (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hven : pl.veneerAt format32AtomId 0x924 = none)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs0 bsCur : List (BitVec 8))
    (sign : Bool) (d0 d : Nat) (k : Int) (kk endOff : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs0 sign)
    (hk0 : k < 0)
    (hkk_eq : (decimalLength d0 : Int) + k = kk)
    (hkk1 : 0 < (decimalLength d0 : Int) + k)
    (hkk2 : (decimalLength d0 : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len)
    (hge100 : 100 ≤ d) (hd2 : d < 10000)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ 24)
    (hbsCur : bsCur.length = 24)
    (hmerge : writeSlice bsCur (endOff - decimalLength d) (asc d) =
              writeSlice bs0 (sign.toNat + 1) (asc d0))
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = buf + BitVec.ofNat 64 endOff)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx19 : rb.x19 = BitVec.ofNat 64 kk)
    (hx21 : rb.x21 = BitVec.ofNat 64 (sign.toNat + decimalLength d0 + 1)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x7b4#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
      (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  have hdl : decimalLength d = decimalLength (d / 100) + 2 := dl_ge100 hge100
  have hdt_off : (BitVec.ofNat 64 (d % 100) <<< 1).toNat = 2 * (d % 100) :=
    dt_lsl1_toNat (by omega)
  have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx9, hx11, hx19, hx21]
  sym_steps! to 0x7d8
  rw [wm_tail100_quot_raw hd2, wm_tail100_rem_raw hd2]
  ptsTo_focus buf (endOff - 2) 2
  have hrl : (readSlice bsCur (endOff - 2) 2).length = 2 := by simp [readSlice, hbsCur]; omega
  obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 2) = p := ⟨_, rfl⟩
  rw [buf_split_sub2 buf (off := endOff) (by omega), hp]
  sym_steps! to 0x7e4
  rw [← hp]
  ptsTo_unfocus buf
  have hwr : writeSlice bsCur (endOff - 2)
      (Arm64.leBytes16 (BitVec.truncate 16
        (BitVec.zeroExtend 64
          (Arm64.word16OfBytesLE
            (readSlice digitTableBytes (BitVec.ofNat 64 (d % 100) <<< 1).toNat 2) 0)))) =
      writeSlice bsCur (endOff - 2) (pr (d % 100)) := by
    rw [hdt_off, digitTable_readSlice (d % 100) (by omega), leBytes16_trunc_zext_word16]
  have hmerge' : writeSlice (writeSlice bsCur (endOff - 2) (pr (d % 100)))
      ((endOff - 2) - decimalLength (d / 100)) (asc (d / 100)) =
      writeSlice bs0 (sign.toNat + 1) (asc d0) := by
    rw [show endOff - 2 - decimalLength (d / 100) = endOff - decimalLength d by omega,
      comb100 bsCur d endOff hge100 hoff (by omega), hmerge]
  sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x19, x21, x22, x23, x24,
    x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
  refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
    (wmB_tail10 onExit pl mm hven rb0 rb1 buf bs0 (writeSlice bsCur (endOff - 2) (pr (d % 100)))
      sign d0 (d / 100) k kk (endOff - 2) hsp0 (by assumption)
      (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption))
      hbuf hk0 hkk_eq hkk1 hkk2 hmax (by omega) (by omega) (by omega) (by omega)
      (by rw [writeSlice_length (by simp; omega), hbsCur]) hmerge'
      (by assumption) (by assumption) (by assumption)
      (by rw [‹rb1.x11 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
      (by assumption) (by assumption))

private theorem wmB_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hven : pl.veneerAt format32AtomId 0x924 = none)
    (rb0 : MachineRegs) (buf : BitVec 64) (bs0 : List (BitVec 8))
    (sign : Bool) (d0 : Nat) (k : Int) (kk : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hbuf : F32Buf buf bs0 sign)
    (hk0 : k < 0)
    (hkk_eq : (decimalLength d0 : Int) + k = kk)
    (hkk1 : 0 < (decimalLength d0 : Int) + k)
    (hkk2 : (decimalLength d0 : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len) :
    ∀ (iters : Nat) (rb : MachineRegs) (bsCur : List (BitVec 8)) (d endOff : Nat),
      rb.sp = rb0.sp - 48#64 →
      F32Hi rb0 rb →
      10000 ≤ d → d < 10000 * 10000 ^ iters → d < 10 ^ 9 →
      decimalLength d ≤ endOff → endOff ≤ 24 →
      bsCur.length = 24 →
      writeSlice bsCur (endOff - decimalLength d) (asc d) =
        writeSlice bs0 (sign.toNat + 1) (asc d0) →
      rb.x0 = buf →
      rb.x8 = BitVec.ofNat 64 sign.toNat →
      rb.x9 = buf + BitVec.ofNat 64 endOff →
      rb.x10 = 99999999#64 →
      rb.x11 = BitVec.ofNat 64 d →
      rb.x12 = 0xd1b71759#64 →
      rb.x13 = 0xffffd8f0#64 →
      rb.x14 = 0x51eb851f#64 →
      rb.x15 = 100#64 →
      rb.x16 = pl.atomAddr digitTableAtomId →
      rb.x19 = BitVec.ofNat 64 kk →
      rb.x21 = BitVec.ofNat 64 (sign.toNat + decimalLength d0 + 1) →
      Reaches onExit (pl.atomAddr format32AtomId + 0x778#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
        (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  intro iters
  induction iters with
  | zero => intro _ _ d _ _ _ hd1 hd2; simp at hd2; omega
  | succ m ih =>
    intro rb bsCur d endOff hsp hhi hd1 hdit hd9 hoff hbound hbsCur hmerge
      hx0 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx19 hx21
    have hdl : decimalLength d = decimalLength (d / 10000) + 4 := dl_ge1e4 hd1
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    have hdt_hi : (BitVec.ofNat 64 (d % 10000 / 100) <<< 1).toNat = 2 * (d % 10000 / 100) :=
      dt_lsl1_toNat (by omega)
    have hdt_lo : (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 (d % 10000 % 100))) <<< 1).toNat =
        2 * (d % 10000 % 100) := dt_uxtw1_toNat (by omega)
    dsimp only [Format32Ctx]
    set_option atomsep.stepper.symWriteSlice true in
    norm_regs
    rw [hsp, hx0, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx19, hx21]
    sym_steps! to 0x798
    rw [wm_orr_wzr (by omega : d < 2 ^ 32), wm_div1e4_mul hd9, wm_loop_rem1e4_raw hd9,
      wm_div100_mul_ofNat (by omega : d % 10000 < 10000),
      wm_loop_rem100_madd_raw hd9]
    ptsTo_focus buf (endOff - 4) 2
    have hrl : (readSlice bsCur (endOff - 4) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 4) = p := ⟨_, rfl⟩
    rw [buf_split_sub4 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x7a4
    rw [← hp]
    ptsTo_unfocus buf
    have hhi_val : Arm64.leBytes16 (BitVec.truncate 16
        (BitVec.zeroExtend 64
          (Arm64.word16OfBytesLE
            (readSlice digitTableBytes
              (BitVec.ofNat 64 (d % 10000 / 100) <<< 1).toNat 2) 0))) =
        pr (d % 10000 / 100) := by
      rw [hdt_hi, digitTable_readSlice _ (by omega), leBytes16_trunc_zext_word16]
    rw [hhi_val]
    have hlen_mid : (writeSlice bsCur (endOff - 4) (pr (d % 10000 / 100))).length = 24 := by
      rw [writeSlice_length (by simp; omega), hbsCur]
    sym_steps! to 0x7a8
    have hwr : writeSlice
        (writeSlice bsCur (endOff - 4) (pr (d % 10000 / 100)))
        (endOff - 4 + 2)
        (Arm64.leBytes16 (BitVec.truncate 16
          (BitVec.zeroExtend 64
            (Arm64.word16OfBytesLE
              (readSlice digitTableBytes
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32 (BitVec.ofNat 64 (d % 10000 % 100))) <<< 1).toNat 2) 0)))) =
        writeSlice (writeSlice bsCur (endOff - 4) (pr (d % 10000 / 100)))
          (endOff - 2) (pr (d % 10000 % 100)) := by
      rw [hdt_lo, digitTable_readSlice _ (by omega), leBytes16_trunc_zext_word16,
        show endOff - 4 + 2 = endOff - 2 by omega]
    let bsNext := writeSlice (writeSlice bsCur (endOff - 4) (pr (d % 10000 / 100)))
      (endOff - 2) (pr (d % 10000 % 100))
    have hbsNext : bsNext.length = 24 := by
      rw [writeSlice_length (by rw [hlen_mid]; simp; omega), hlen_mid]
    have hmerge' : writeSlice bsNext ((endOff - 4) - decimalLength (d / 10000)) (asc (d / 10000)) =
        writeSlice bs0 (sign.toNat + 1) (asc d0) := by
      rw [show endOff - 4 - decimalLength (d / 10000) = endOff - decimalLength d by omega,
        comb1e4 bsCur d endOff hd1 hoff (by omega), hmerge]
    sym_branch hbr
    · -- d ≥ 10^8 -> loop back to `+0x778`
      have hge1e8 : 100000000 ≤ d := by simp [BitVec.truncate] at hbr; omega
      have hdiv_it : d / 10000 < 10000 * 10000 ^ m := by rw [Nat.pow_succ] at hdit; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x16, x19,
        x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (ih rb1 bsNext (d / 10000) (endOff - 4) (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          (by omega) hdiv_it (by omega) (by omega) (by omega) hbsNext hmerge'
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption))
    · -- d < 10^8 -> `+0x7ac`: `cmp w11, #99; b.ls 0x7e4`
      have hlt1e8 : d < 100000000 := by simp [BitVec.truncate] at hbr; omega
      sym_steps! to 0x7b0
      sym_branch hbr99
      · have hlt100 : d / 10000 < 100 := by simp [BitVec.truncate] at hbr99; omega
        sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x19, x21, x22, x23, x24,
          x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
          (wmB_tail10 onExit pl mm hven rb0 rb1 buf bs0 bsNext sign d0 (d / 10000) k kk
            (endOff - 4) hsp0 (by assumption)
            (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
              (by assumption))
            hbuf hk0 hkk_eq hkk1 hkk2 hmax (by omega) hlt100 (by omega) (by omega) hbsNext
            hmerge' (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption))
      · have hge100 : 100 ≤ d / 10000 := by simp [BitVec.truncate] at hbr99; omega
        sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x19, x21, x22, x23, x24,
          x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
          (wmB_tail100_body onExit pl mm hven rb0 rb1 buf bs0 bsNext sign d0 (d / 10000) k kk
            (endOff - 4) hsp0 (by assumption)
            (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
              (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
              (by assumption))
            hbuf hk0 hkk_eq hkk1 hkk2 hmax hge100 (by omega) (by omega) (by omega) hbsNext
            hmerge' (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption))

/-! ## 3. Branch 2 Entry (`+0x73c`) -/

/-- Layout 2 (`k < 0 ∧ 0 < decimalLength d + k ≤ 13`): write mantissa at `sign + 1`, `memmove`
    the integer prefix down by 1, store `'.'`, and return. -/
theorem f32_branch2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hven : pl.veneerAt format32AtomId 0x924 = none)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9)
    (hk0 : k < 0)
    (hkk1 : 0 < (decimalLength d : Int) + k)
    (hkk2 : (decimalLength d : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx10 : rb.x10 = 99999999#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d))
    (hx19 : rb.x19 = BitVec.ofNat 64 ((decimalLength d : Int) + k).toNat) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x73c#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hsg : sign.toNat ≤ 1 := by cases sign <;> simp
  have hdl := dl_pos d
  have hdl9 := dl_le9 hd2
  let kk : Nat := ((decimalLength d : Int) + k).toNat
  have hkk_eq : (decimalLength d : Int) + k = kk := by omega
  dsimp only [Format32Ctx]
  norm_regs
  rw [hsp, hx0, hx8, hx10, hx11, hx12, hx19]
  sym_steps! to 0x754
  sym_branch hbr
  · -- d < 10000 -> `+0x900`: `cmp w11, #99; b.hi 0x7b4; b 0x7e4`
    have hlt1e4 : d < 10000 := by
      rw [wm_lsr4_trunc32 hd2] at hbr
      simp [BitVec.truncate] at hbr; omega
    sym_steps! to 0x904
    sym_branch hbr99
    · have hge100 : 100 ≤ d := by simp [BitVec.truncate] at hbr99; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x19, x21, x22, x23, x24,
        x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
        (wmB_tail100_body onExit pl mm hven rb0 rb1 buf bs bs sign d d k kk
          (sign.toNat + decimalLength d + 1) hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hk0 hkk_eq hkk1 hkk2 hmax hge100 hlt1e4 (by omega) (by omega) hlen
          (by rw [show sign.toNat + decimalLength d + 1 - decimalLength d = sign.toNat + 1 by omega])
          (by assumption) (by assumption)
          (by rw [‹rb1.x9 = _›]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by assumption) (by assumption)
          (by rw [‹rb1.x21 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    · have hlt100 : d < 100 := by simp [BitVec.truncate] at hbr99; omega
      sym_steps! to 0x7e4
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x19, x21, x22, x23, x24,
        x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
        (wmB_tail10 onExit pl mm hven rb0 rb1 buf bs bs sign d d k kk
          (sign.toNat + decimalLength d + 1) hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hk0 hkk_eq hkk1 hkk2 hmax hd1 hlt100 (by omega) (by omega) hlen
          (by rw [show sign.toNat + decimalLength d + 1 - decimalLength d = sign.toNat + 1 by omega])
          (by assumption) (by assumption)
          (by rw [‹rb1.x9 = _›]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by assumption) (by assumption)
          (by rw [‹rb1.x21 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  · -- 10000 ≤ d < 10^9 -> setup `0x758..0x774` then `wmB_loop`
    have hge1e4 : 10000 ≤ d := by
      rw [wm_lsr4_trunc32 hd2] at hbr
      simp [BitVec.truncate] at hbr; omega
    sym_steps! to 0x778
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15, x16, x19,
      x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmB_loop onExit pl mm hven rb0 buf bs sign d k kk hsp0 hbuf hk0 hkk_eq hkk1 hkk2 hmax
        2 rb1 bs d (sign.toNat + decimalLength d + 1) (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hge1e4 (by omega) hd2 (by omega) (by omega) hlen
        (by rw [show sign.toNat + decimalLength d + 1 - decimalLength d = sign.toNat + 1 by omega])
        (by assumption) (by assumption)
        (by rw [‹rb1.x9 = _›]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by assumption) (by assumption)
        (by rw [‹rb1.x12 = _›]; exact wm_const_div1e4)
        (by rw [‹rb1.x13 = _›]; decide)
        (by rw [‹rb1.x14 = _›]; exact wm_const_div100)
        (by rw [‹rb1.x15 = _›]; decide)
        (by assumption) (by assumption)
        (by rw [‹rb1.x21 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

end CaseStudies.Ryu.Proofs.V2.Format32Pretty

end
