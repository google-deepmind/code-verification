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
# `ryu::pretty::format32` Output Stage: Branch 1 (`CaseStudies.Ryu.Proofs.Format32.PrettyBr1`)

- **Role:** `Role::Proof` (untrusted).
- **Key Exports** (namespace `CaseStudies.Ryu.Format32Pretty`):
  - `f32_branch1`: Layout 1 (`0 ≤ k ∧ decimalLength d + k ≤ 13`, plain integer `d * 10^k . 0`),
    from `+0x670` through inlined `write_mantissa` (copy A), trailing zeros (`+0x8c8..+0x8dc`),
    `".0"` (`+0x8e0..+0x8ec`), and epilogue (`+0x8f0..+0x8fc`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format32Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Branch 1 Suffix: `".0"` (`+0x8e0`) and Trailing-Zeros Loop (`+0x8c8`) -/

private theorem br1_dot0 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs pre : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hlay : signBytes sign ++ (pre ++ ascii!".0") = ryuLayout32 sign d k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx19 : rb.x19 = BitVec.ofNat 64 pre.length) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x8e0#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat pre))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hll : (ryuLayout32 sign d k).length = sign.toNat + pre.length + 2 := by
    rw [← hlay, List.length_append, List.length_append, signBytes_length]; simp; omega
  have hbd : sign.toNat + pre.length + 2 ≤ 24 := by
    have : ryuMaxF32Len = 16 := rfl; omega
  have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
    rw [writeSlice_length (by omega), hlen]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx19]
  sym_steps! to 0x8f0
  have hoff_eq : (BitVec.ofNat 64 pre.length + BitVec.ofNat 64 sign.toNat).toNat =
      sign.toNat + pre.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hwr : writeSlice (writeSlice bs sign.toNat pre)
      (BitVec.ofNat 64 pre.length + BitVec.ofNat 64 sign.toNat).toNat
      (Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 12334#64)))) =
      writeSlice bs sign.toNat (pre ++ ascii!".0") := by
    rw [hoff_eq,
        show Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 12334#64))) =
          ascii!".0" from by decide,
        write_append' _ _ _ _ (by simp; omega)]
  sym_generalize_regs rb1 keeping [sp, x0, x22, x23, x24, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15]
  refine Reaches.mono_pre (by rw [hwr]; sep_perm)
    (f32_epi onExit pl mm rb0 rb1 buf bs (pre ++ ascii!".0") sign d k 0x8f0#64
      (Or.inl rfl) hsp0 (by assumption)
      (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption))
      ?_ hbuf hlay hmax)
  rw [‹rb1.x0 = _›]
  simp only [List.length_append, List.length_cons, List.length_nil]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem br1_zeros (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hbuf : F32Buf buf bs sign)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len) :
    ∀ (rem : Nat) (rb : MachineRegs) (pre : List (BitVec 8)),
      rb.sp = rb0.sp - 48#64 →
      F32Hi rb0 rb →
      signBytes sign ++ ((pre ++ List.replicate (rem + 1) 48#8) ++ ascii!".0") =
        ryuLayout32 sign d k →
      rb.x0 = buf →
      rb.x8 = BitVec.ofNat 64 sign.toNat →
      rb.x12 = BitVec.ofNat 64 pre.length →
      rb.x13 = buf + BitVec.ofNat 64 sign.toNat →
      rb.x19 = BitVec.ofNat 64 (pre.length + rem + 1) →
      Reaches onExit (pl.atomAddr format32AtomId + 0x8c8#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
          ptsTo buf .full (writeSlice bs sign.toNat pre))
        (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  intro rem
  induction rem with
  | zero =>
    intro rb pre hsp hhi hlay hx0 hx8 hx12 hx13 hx19
    have hlen : bs.length = 24 := hbuf.1
    have hll : (ryuLayout32 sign d k).length = sign.toNat + pre.length + 3 := by
      rw [← hlay, List.length_append, List.length_append, List.length_append,
        signBytes_length, List.length_replicate]; simp; omega
    have hbd : sign.toNat + pre.length + 3 ≤ 24 := by
      have : ryuMaxF32Len = 16 := rfl; omega
    have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
      rw [writeSlice_length (by omega), hlen]
    set_option atomsep.stepper.symWriteSlice true in
    norm_regs
    rw [hsp, hx0, hx8, hx12, hx13, hx19]
    sym_steps! to 0x8dc
    have hwr : writeSlice (writeSlice bs sign.toNat pre) (sign.toNat + pre.length)
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))] =
        writeSlice bs sign.toNat (pre ++ List.replicate 1 48#8) := by
      rw [show [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))] =
          List.replicate 1 48#8 from rfl, write_append' _ _ _ _ (by simp; omega)]
    sym_branch hbr
    · exfalso
      have heq : BitVec.ofNat 64 pre.length + 1#64 = BitVec.ofNat 64 (pre.length + 0 + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [heq] at hbr
      simp [BitVec.slt] at hbr
    · sym_generalize_regs rb1 keeping [sp, x0, x8, x19, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by rw [hwr]; sep_perm)
        (br1_dot0 onExit pl mm rb0 rb1 buf bs (pre ++ List.replicate 1 48#8) sign d k hsp0
          (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hlay hmax (by assumption) (by assumption) (by rw [‹rb1.x19 = _›]; simp))
  | succ m ih =>
    intro rb pre hsp hhi hlay hx0 hx8 hx12 hx13 hx19
    have hlen : bs.length = 24 := hbuf.1
    have hll : (ryuLayout32 sign d k).length = sign.toNat + pre.length + m + 4 := by
      rw [← hlay, List.length_append, List.length_append, List.length_append,
        signBytes_length, List.length_replicate]; simp; omega
    have hbd : sign.toNat + pre.length + m + 4 ≤ 24 := by
      have : ryuMaxF32Len = 16 := rfl; omega
    have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
      rw [writeSlice_length (by omega), hlen]
    have hlay' : signBytes sign ++ (((pre ++ [48#8]) ++ List.replicate (m + 1) 48#8) ++ ascii!".0") =
        ryuLayout32 sign d k := by
      rw [← hlay]
      congr 1; congr 1
      rw [List.append_assoc, show [48#8] ++ List.replicate (m + 1) 48#8 =
        List.replicate (m + 1 + 1) 48#8 from rfl]
    set_option atomsep.stepper.symWriteSlice true in
    norm_regs
    rw [hsp, hx0, hx8, hx12, hx13, hx19]
    sym_steps! to 0x8dc
    have hwr : writeSlice (writeSlice bs sign.toNat pre) (sign.toNat + pre.length)
        [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))] =
        writeSlice bs sign.toNat (pre ++ [48#8]) := by
      rw [show [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64))] =
          [48#8] from rfl, write_append' _ _ _ _ (by simp; omega)]
    sym_branch hbr
    · sym_generalize_regs rb1 keeping [sp, x0, x8, x12, x13, x19, x22, x23, x24, x25, x26, x27,
        x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by rw [hwr]; sep_perm)
        (ih rb1 (pre ++ [48#8]) (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hlay' (by assumption) (by assumption)
          (by rw [‹rb1.x12 = _›]; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat])
          (by assumption)
          (by rw [‹rb1.x19 = _›]; simp; congr 1; omega))
    · exfalso
      have heq1 : BitVec.ofNat 64 pre.length + 1#64 = BitVec.ofNat 64 (pre.length + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [heq1, slt_ofNat64_iff (by omega) (by omega)] at hbr
      simp at hbr

/-! ## 2. Inlined `write_mantissa` Copy A (`+0x670..+0x72c, +0x8bc..+0x8c4`) -/

private theorem wmA_tail10 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs0 bsCur : List (BitVec 8))
    (sign : Bool) (d0 d : Nat) (k : Int) (endOff : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs0 sign)
    (hk0 : 0 ≤ k) (hkk : (decimalLength d0 : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len)
    (hd1 : 1 ≤ d) (hd2 : d < 100)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ 24)
    (hbsCur : bsCur.length = 24)
    (hmerge : writeSlice bsCur (endOff - decimalLength d) (asc d) =
              writeSlice bs0 sign.toNat (asc d0))
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9.truncate 32 = BitVec.ofNat 32 k.toNat)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d0))
    (hx13 : rb.x13 = buf + BitVec.ofNat 64 sign.toNat)
    (hx14 : rb.x14 = buf + BitVec.ofNat 64 endOff)
    (hx19 : rb.x19 = BitVec.ofNat 64 (decimalLength d0 + k.toNat)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x710#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
      (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  have hlay := layout_case1 sign d0 k hk0 hkk
  have hdl0 : (asc d0).length = decimalLength d0 := asc_length d0
  have hsg : sign.toNat ≤ 1 := by cases sign <;> simp
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx11, hx12, hx13, hx14, hx19]
  sym_steps! to 0x714
  sym_branch hbr10
  · -- 1-digit (`1 ≤ d ≤ 9`) at `+0x8bc`
    have hlt10 : d < 10 := by simp [BitVec.truncate] at hbr10; omega
    have hdl1 : decimalLength d = 1 := dl_lt10 hlt10
    ptsTo_focus buf (endOff - 1) 1
    have hrl : (readSlice bsCur (endOff - 1) 1).length = 1 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 1) = p := ⟨_, rfl⟩
    rw [buf_split_sub1 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x8c4
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 1)
        [BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) |||
                206158430256#64)))] =
        writeSlice bs0 sign.toNat (asc d0) := by
      rw [orr48_raw hlt10, ← asc_lt10 hlt10, ← hdl1, hmerge]
    sym_branch hbrk
    · -- k = 0 -> `+0x8e0`
      have hk_zero : k.toNat = 0 := by
        have hz : rb.x9.truncate 32 = 0#32 := beq_iff_eq.mp hbrk
        rw [hx9] at hz
        have := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat] at this; omega
      have hlay0 : signBytes sign ++ (asc d0 ++ ascii!".0") = ryuLayout32 sign d0 k := by
        rw [hlay, hk_zero]; simp
      sym_generalize_regs rb1 keeping [sp, x0, x8, x19, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (br1_dot0 onExit pl mm rb0 rb1 buf bs0 (asc d0) sign d0 k hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hlay0 hmax (by assumption) (by assumption)
          (by rw [‹rb1.x19 = _›, hk_zero, hdl0]; simp))
    · -- k > 0 -> `+0x8c8`
      have hk_pos : 1 ≤ k.toNat := by
        have hnz : rb.x9.truncate 32 ≠ 0#32 := beq_eq_false_iff_ne.mp hbrk
        rw [hx9] at hnz
        by_cases h0 : k.toNat = 0
        · rw [h0] at hnz; exact False.elim (hnz rfl)
        · omega
      have hlay_z : signBytes sign ++
          ((asc d0 ++ List.replicate ((k.toNat - 1) + 1) 48#8) ++ ascii!".0") =
          ryuLayout32 sign d0 k := by
        rw [hlay, show k.toNat - 1 + 1 = k.toNat by omega]
      sym_generalize_regs rb1 keeping [sp, x0, x8, x12, x13, x19, x22, x23, x24, x25, x26, x27,
        x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (br1_zeros onExit pl mm rb0 buf bs0 sign d0 k hsp0 hbuf hmax (k.toNat - 1) rb1 (asc d0)
          (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hlay_z (by assumption) (by assumption)
          (by rw [‹rb1.x12 = _›, hdl0])
          (by assumption)
          (by rw [‹rb1.x19 = _›, hdl0]; congr 1; omega))
  · -- 2-digit (`10 ≤ d < 100`) at `+0x718`
    have hge10 : 10 ≤ d := by simp [BitVec.truncate] at hbr10; omega
    have hdl2 : decimalLength d = 2 := dl_2 hge10 hd2
    have hdt_off : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) <<< 1).toNat =
        2 * d := dt_uxtw1_toNat hd2
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    ptsTo_focus buf (endOff - 2) 2
    have hrl : (readSlice bsCur (endOff - 2) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 2) = p := ⟨_, rfl⟩
    rw [buf_split_sub2 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x728
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 2)
        (Arm64.leBytes16 (BitVec.truncate 16
          (BitVec.zeroExtend 64
            (Arm64.word16OfBytesLE
              (readSlice digitTableBytes
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) <<< 1).toNat 2) 0)))) =
        writeSlice bs0 sign.toNat (asc d0) := by
      rw [hdt_off, digitTable_readSlice d hd2, leBytes16_trunc_zext_word16,
        ← hdl2, ← hmerge, asc_2 hge10 hd2]
    sym_branch hbrk
    · -- k > 0 -> `+0x8c8`
      have hk_pos : 1 ≤ k.toNat := by
        have hnz : rb.x9.truncate 32 ≠ 0#32 := bne_iff_ne.mp hbrk
        rw [hx9] at hnz
        by_cases h0 : k.toNat = 0
        · rw [h0] at hnz; exact False.elim (hnz rfl)
        · omega
      have hlay_z : signBytes sign ++
          ((asc d0 ++ List.replicate ((k.toNat - 1) + 1) 48#8) ++ ascii!".0") =
          ryuLayout32 sign d0 k := by
        rw [hlay, show k.toNat - 1 + 1 = k.toNat by omega]
      sym_generalize_regs rb1 keeping [sp, x0, x8, x12, x13, x19, x22, x23, x24, x25, x26, x27,
        x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (br1_zeros onExit pl mm rb0 buf bs0 sign d0 k hsp0 hbuf hmax (k.toNat - 1) rb1 (asc d0)
          (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hlay_z (by assumption) (by assumption)
          (by rw [‹rb1.x12 = _›, hdl0])
          (by assumption)
          (by rw [‹rb1.x19 = _›, hdl0]; congr 1; omega))
    · -- k = 0 -> `+0x72c -> +0x8e0`
      have hk_zero : k.toNat = 0 := by
        have hz : rb.x9.truncate 32 = 0#32 := by simpa using hbrk
        rw [hx9] at hz
        have := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat] at this; omega
      have hlay0 : signBytes sign ++ (asc d0 ++ ascii!".0") = ryuLayout32 sign d0 k := by
        rw [hlay, hk_zero]; simp
      sym_steps! to 0x8e0
      sym_generalize_regs rb1 keeping [sp, x0, x8, x19, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (br1_dot0 onExit pl mm rb0 rb1 buf bs0 (asc d0) sign d0 k hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hlay0 hmax (by assumption) (by assumption)
          (by rw [‹rb1.x19 = _›, hk_zero, hdl0]; simp))

private theorem wmA_tail100 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs0 bsCur : List (BitVec 8))
    (sign : Bool) (d0 d : Nat) (k : Int) (endOff : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs0 sign)
    (hk0 : 0 ≤ k) (hkk : (decimalLength d0 : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len)
    (hd1 : 1 ≤ d) (hd2 : d < 10000)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ 24)
    (hbsCur : bsCur.length = 24)
    (hmerge : writeSlice bsCur (endOff - decimalLength d) (asc d) =
              writeSlice bs0 sign.toNat (asc d0))
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9.truncate 32 = BitVec.ofNat 32 k.toNat)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d0))
    (hx13 : rb.x13 = buf + BitVec.ofNat 64 sign.toNat)
    (hx14 : rb.x14 = buf + BitVec.ofNat 64 endOff)
    (hx19 : rb.x19 = BitVec.ofNat 64 (decimalLength d0 + k.toNat)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x6d8#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
      (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx11, hx12, hx13, hx14, hx19]
  sym_steps! to 0x6dc
  sym_branch hbr
  · -- d ≤ 99 -> `+0x710`
    have hlt100 : d < 100 := by simp [BitVec.truncate] at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14, x19, x22, x23, x24,
      x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmA_tail10 onExit pl mm rb0 rb1 buf bs0 bsCur sign d0 d k endOff hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hk0 hkk hmax hd1 hlt100 hoff hbound hbsCur hmerge
        (by assumption) (by assumption) (by rw [‹rb1.x9 = _›]; exact hx9)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
  · -- 100 ≤ d < 10000: write 2 digits at `endOff - 2`, divide by 100, fall through to `+0x710`
    have hge100 : 100 ≤ d := by simp [BitVec.truncate] at hbr; omega
    have hdl : decimalLength d = decimalLength (d / 100) + 2 := dl_ge100 hge100
    have hdt_off : (BitVec.ofNat 64 (d % 100) <<< 1).toNat = 2 * (d % 100) :=
      dt_lsl1_toNat (by omega)
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    sym_steps! to 0x704
    rw [wm_tail100_quot_raw hd2, wm_tail100_rem_raw hd2]
    ptsTo_focus buf (endOff - 2) 2
    have hrl : (readSlice bsCur (endOff - 2) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 2) = p := ⟨_, rfl⟩
    rw [buf_split_sub2 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x710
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
        writeSlice bs0 sign.toNat (asc d0) := by
      rw [show endOff - 2 - decimalLength (d / 100) = endOff - decimalLength d by omega,
        comb100 bsCur d endOff hge100 hoff (by omega), hmerge]
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14, x19, x22, x23, x24,
      x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (wmA_tail10 onExit pl mm rb0 rb1 buf bs0 (writeSlice bsCur (endOff - 2) (pr (d % 100)))
        sign d0 (d / 100) k (endOff - 2) hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hk0 hkk hmax (by omega) (by omega) (by omega) (by omega)
        (by rw [writeSlice_length (by simp; omega), hbsCur]) hmerge'
        (by assumption) (by assumption) (by rw [‹rb1.x9 = _›]; exact hx9)
        (by rw [‹rb1.x11 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
        (by assumption) (by assumption) (by assumption) (by assumption))

private theorem wmA_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs0 : List (BitVec 8))
    (sign : Bool) (d0 : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hbuf : F32Buf buf bs0 sign)
    (hk0 : 0 ≤ k) (hkk : (decimalLength d0 : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len) :
    ∀ (iters : Nat) (rb : MachineRegs) (bsCur : List (BitVec 8)) (d endOff : Nat),
      rb.sp = rb0.sp - 48#64 →
      F32Hi rb0 rb →
      10000 ≤ d → d < 10000 * 10000 ^ iters → d < 10 ^ 9 →
      decimalLength d ≤ endOff → endOff ≤ 24 →
      bsCur.length = 24 →
      writeSlice bsCur (endOff - decimalLength d) (asc d) =
        writeSlice bs0 sign.toNat (asc d0) →
      rb.x0 = buf →
      rb.x1 = pl.atomAddr digitTableAtomId →
      rb.x8 = BitVec.ofNat 64 sign.toNat →
      rb.x9.truncate 32 = BitVec.ofNat 32 k.toNat →
      rb.x10 = 99999999#64 →
      rb.x11 = BitVec.ofNat 64 d →
      rb.x12 = BitVec.ofNat 64 (decimalLength d0) →
      rb.x13 = buf + BitVec.ofNat 64 sign.toNat →
      rb.x14 = buf + BitVec.ofNat 64 endOff →
      rb.x15 = 0xd1b71759#64 →
      rb.x16 = 0xffffd8f0#64 →
      rb.x17 = 0x51eb851f#64 →
      rb.x18 = 100#64 →
      rb.x19 = BitVec.ofNat 64 (decimalLength d0 + k.toNat) →
      Reaches onExit (pl.atomAddr format32AtomId + 0x6a4#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
        (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  intro iters
  induction iters with
  | zero =>
    intro _ _ d _ _ _ hd1 hd2; simp at hd2; omega
  | succ m ih =>
    intro rb bsCur d endOff hsp hhi hd1 hdit hd9 hoff hbound hbsCur hmerge
      hx0 hx1 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx19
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
    rw [hsp, hx0, hx1, hx8, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19]
    sym_steps! to 0x6c4
    rw [wm_orr_wzr (by omega : d < 2 ^ 32), wm_div1e4_mul hd9, wm_loop_rem1e4_raw hd9,
      wm_div100_mul_ofNat (by omega : d % 10000 < 10000),
      wm_loop_rem100_madd_raw hd9]
    ptsTo_focus buf (endOff - 4) 2
    have hrl : (readSlice bsCur (endOff - 4) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 4) = p := ⟨_, rfl⟩
    rw [buf_split_sub4 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x6d0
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
    sym_steps! to 0x6d4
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
        writeSlice bs0 sign.toNat (asc d0) := by
      rw [show endOff - 4 - decimalLength (d / 10000) = endOff - decimalLength d by omega,
        comb1e4 bsCur d endOff hd1 hoff (by omega), hmerge]
    sym_branch hbr
    · -- d > 99999999 (i.e. d ≥ 10^8 -> d / 10000 ≥ 10000): loop back to `+0x6a4`
      have hge1e8 : 100000000 ≤ d := by simp [BitVec.truncate] at hbr; omega
      have hdiv_it : d / 10000 < 10000 * 10000 ^ m := by
        rw [Nat.pow_succ] at hdit; omega
      sym_generalize_regs rb1 keeping [sp, x0, x1, x8, x9, x10, x11, x12, x13, x14, x15, x16,
        x17, x18, x19, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (ih rb1 bsNext (d / 10000) (endOff - 4) (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          (by omega) hdiv_it (by omega) (by omega) (by omega) hbsNext hmerge'
          (by assumption) (by assumption) (by assumption)
          (by rw [‹rb1.x9 = _›]; exact hx9) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption))
    · -- d ≤ 99999999 (i.e. d / 10000 < 10000): fall through to `+0x6d8` (`wmA_tail100`)
      have hlt1e8 : d < 100000000 := by simp [BitVec.truncate] at hbr; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14, x19, x22, x23, x24,
        x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (wmA_tail100 onExit pl mm rb0 rb1 buf bs0 bsNext sign d0 (d / 10000) k (endOff - 4)
          hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hk0 hkk hmax (by omega) (by omega) (by omega) (by omega) hbsNext hmerge'
          (by assumption) (by assumption) (by rw [‹rb1.x9 = _›]; exact hx9)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))

/-! ## 3. Branch 1 Entry (`+0x670`) -/

/-- Layout 1 (`0 ≤ k ∧ decimalLength d + k ≤ 13`): write mantissa, trailing zeros, `".0"`, return. -/
theorem f32_branch1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9)
    (hk0 : 0 ≤ k) (hkk : (decimalLength d : Int) + k ≤ 13)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9.truncate 32 = BitVec.ofNat 32 k.toNat)
    (hx10 : rb.x10 = 99999999#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d))
    (hx19 : rb.x19 = BitVec.ofNat 64 (decimalLength d + k.toNat)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x670#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hsg : sign.toNat ≤ 1 := by cases sign <;> simp
  have hdl := dl_pos d
  have hdl9 := dl_le9 hd2
  dsimp only [Format32Ctx]
  norm_regs
  rw [hsp, hx0, hx8, hx10, hx11, hx12, hx19]
  sym_steps! to 0x680
  sym_branch hbr
  · -- d < 10000 -> `+0x6d8`
    have hlt1e4 : d < 10000 := by
      rw [wm_lsr4_trunc32 hd2] at hbr
      simp [BitVec.truncate] at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x11, x12, x13, x14, x19, x22, x23, x24,
      x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmA_tail100 onExit pl mm rb0 rb1 buf bs bs sign d d k (sign.toNat + decimalLength d)
        hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hk0 hkk hmax hd1 hlt1e4 (by omega) (by omega) hlen
        (by rw [show sign.toNat + decimalLength d - decimalLength d = sign.toNat by omega])
        (by assumption) (by assumption) (by rw [‹rb1.x9 = _›]; exact hx9)
        (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption))
  · -- 10000 ≤ d < 10^9 -> setup `0x684..0x6a0` then `wmA_loop` (`iters := 2`)
    have hge1e4 : 10000 ≤ d := by
      rw [wm_lsr4_trunc32 hd2] at hbr
      simp [BitVec.truncate] at hbr; omega
    sym_steps! to 0x6a4
    sym_generalize_regs rb1 keeping [sp, x0, x1, x8, x9, x10, x11, x12, x13, x14, x15, x16,
      x17, x18, x19, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmA_loop onExit pl mm rb0 buf bs sign d k hsp0 hbuf hk0 hkk hmax 2 rb1 bs d
        (sign.toNat + decimalLength d) (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hge1e4 (by omega) hd2 (by omega) (by omega) hlen
        (by rw [show sign.toNat + decimalLength d - decimalLength d = sign.toNat by omega])
        (by assumption) (by assumption) (by assumption)
        (by rw [‹rb1.x9 = _›]; exact hx9) (by assumption) (by assumption) (by assumption)
        (by assumption) (by assumption)
        (by rw [‹rb1.x15 = _›]; exact wm_const_div1e4)
        (by rw [‹rb1.x16 = _›]; decide)
        (by rw [‹rb1.x17 = _›]; exact wm_const_div100)
        (by rw [‹rb1.x18 = _›]; decide)
        (by assumption))

end CaseStudies.Ryu.Proofs.V2.Format32Pretty

end
