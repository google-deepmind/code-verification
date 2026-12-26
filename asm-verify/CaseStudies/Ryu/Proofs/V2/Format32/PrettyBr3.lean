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
# `ryu::pretty::format32` Output Stage: Branch 3 (`CaseStudies.Ryu.Proofs.Format32.PrettyBr3`)

- **Role:** `Role::Proof` (untrusted).
- **Key Exports** (namespace `CaseStudies.Ryu.Format32Pretty`):
  - `f32_branch3`: Layout 3 (`-5 ≤ decimalLength d + k ≤ 0`, `"0.000ddd"`), from `+0x80c`
    through `"0."`, leading-zeros loop (`+0x83c..+0x844`), inlined `write_mantissa` (copy C),
    and epilogues (`+0x9fc` / `+0xa88`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Pretty
open CaseStudies.Ryu CaseStudies.Ryu.Format32Pretty CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Inlined `write_mantissa` Copy C (`+0x848..+0x8b8, +0x9ac..+0xa08, +0xa80..+0xa94`) -/

private theorem wmC_tail10 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs0 bsCur : List (BitVec 8))
    (pre : List (BitVec 8)) (sign : Bool) (d0 d : Nat) (k : Int) (endOff : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs0 sign)
    (hlay : signBytes sign ++ (pre ++ asc d0) = ryuLayout32 sign d0 k)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len)
    (hd1 : 1 ≤ d) (hd2 : d < 100)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ 24)
    (hbsCur : bsCur.length = 24)
    (hmerge : writeSlice bsCur (endOff - decimalLength d) (asc d) =
              writeSlice bs0 sign.toNat (pre ++ asc d0))
    (hx0 : rb.x0 = BitVec.ofNat 64 (sign.toNat + (pre ++ asc d0).length))
    (hx8 : rb.x8 = buf + BitVec.ofNat 64 endOff)
    (hx11 : rb.x11 = BitVec.ofNat 64 d) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x9e4#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
      (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx11]
  sym_steps! to 0x9e8
  sym_branch hbr10
  · -- 1-digit (`1 ≤ d ≤ 9`) at `+0xa80..+0xa84`, then `f32_epi 0xa88`
    have hlt10 : d < 10 := by simp [BitVec.truncate] at hbr10; omega
    have hdl1 : decimalLength d = 1 := dl_lt10 hlt10
    ptsTo_focus buf (endOff - 1) 1
    have hrl : (readSlice bsCur (endOff - 1) 1).length = 1 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 1) = p := ⟨_, rfl⟩
    rw [buf_split_sub1 buf (off := endOff) (by omega), hp]
    sym_steps! to 0xa88
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 1)
        [BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) |||
                206158430256#64)))] =
        writeSlice bs0 sign.toNat (pre ++ asc d0) := by
      rw [orr48_raw hlt10, ← asc_lt10 hlt10, ← hdl1, hmerge]
    sym_generalize_regs rb1 keeping [sp, x0, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (f32_epi onExit pl mm rb0 rb1 buf bs0 (pre ++ asc d0) sign d0 k 0xa88#64
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        (by simpa [List.length_append] using ‹rb1.x0 = _›) hbuf hlay hmax)
  · -- 2-digit (`10 ≤ d < 100`) at `+0x9ec..+0x9f8`, then `f32_epi 0x9fc`
    have hge10 : 10 ≤ d := by simp [BitVec.truncate] at hbr10; omega
    have hdl2 : decimalLength d = 2 := dl_2 hge10 hd2
    have hdt_off : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) <<< 1).toNat =
        2 * d := dt_uxtw1_toNat hd2
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    ptsTo_focus buf (endOff - 2) 2
    have hrl : (readSlice bsCur (endOff - 2) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 2) = p := ⟨_, rfl⟩
    rw [buf_split_sub2 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x9fc
    rw [← hp]
    ptsTo_unfocus buf
    have hwr : writeSlice bsCur (endOff - 2)
        (Arm64.leBytes16 (BitVec.truncate 16
          (BitVec.zeroExtend 64
            (Arm64.word16OfBytesLE
              (readSlice digitTableBytes
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) <<< 1).toNat 2) 0)))) =
        writeSlice bs0 sign.toNat (pre ++ asc d0) := by
      rw [hdt_off, digitTable_readSlice d hd2, leBytes16_trunc_zext_word16,
        ← hdl2, ← hmerge, asc_2 hge10 hd2]
    sym_generalize_regs rb1 keeping [sp, x0, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (f32_epi onExit pl mm rb0 rb1 buf bs0 (pre ++ asc d0) sign d0 k 0x9fc#64
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        (by simpa [List.length_append] using ‹rb1.x0 = _›) hbuf hlay hmax)

private theorem wmC_tail100 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs0 bsCur : List (BitVec 8))
    (pre : List (BitVec 8)) (sign : Bool) (d0 d : Nat) (k : Int) (endOff : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs0 sign)
    (hlay : signBytes sign ++ (pre ++ asc d0) = ryuLayout32 sign d0 k)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len)
    (hd1 : 1 ≤ d) (hd2 : d < 10000)
    (hoff : decimalLength d ≤ endOff) (hbound : endOff ≤ 24)
    (hbsCur : bsCur.length = 24)
    (hmerge : writeSlice bsCur (endOff - decimalLength d) (asc d) =
              writeSlice bs0 sign.toNat (pre ++ asc d0))
    (hx0 : rb.x0 = BitVec.ofNat 64 (sign.toNat + (pre ++ asc d0).length))
    (hx8 : rb.x8 = buf + BitVec.ofNat 64 endOff)
    (hx11 : rb.x11 = BitVec.ofNat 64 d) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x9ac#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
      (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  dsimp only [Format32Ctx]
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx11]
  sym_steps! to 0x9b0
  sym_branch hbr
  · have hlt100 : d < 100 := by simp [BitVec.truncate] at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x0, x8, x11, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmC_tail10 onExit pl mm rb0 rb1 buf bs0 bsCur pre sign d0 d k endOff hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hlay hmax hd1 hlt100 hoff hbound hbsCur hmerge
        (by simpa [List.length_append] using ‹rb1.x0 = _›) (by assumption) (by assumption))
  · have hge100 : 100 ≤ d := by simp [BitVec.truncate] at hbr; omega
    have hdl : decimalLength d = decimalLength (d / 100) + 2 := dl_ge100 hge100
    have hdt_off : (BitVec.ofNat 64 (d % 100) <<< 1).toNat = 2 * (d % 100) :=
      dt_lsl1_toNat (by omega)
    have hdt_len : digitTableBytes.length = 200 := digitTableBytes_length
    sym_steps! to 0x9d8
    rw [wm_tail100_quot_raw hd2, wm_tail100_rem_raw hd2]
    ptsTo_focus buf (endOff - 2) 2
    have hrl : (readSlice bsCur (endOff - 2) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 2) = p := ⟨_, rfl⟩
    rw [buf_split_sub2 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x9e4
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
        writeSlice bs0 sign.toNat (pre ++ asc d0) := by
      rw [show endOff - 2 - decimalLength (d / 100) = endOff - decimalLength d by omega,
        comb100 bsCur d endOff hge100 hoff (by omega), hmerge]
    sym_generalize_regs rb1 keeping [sp, x0, x8, x11, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
      (wmC_tail10 onExit pl mm rb0 rb1 buf bs0 (writeSlice bsCur (endOff - 2) (pr (d % 100)))
        pre sign d0 (d / 100) k (endOff - 2) hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hlay hmax (by omega) (by omega) (by omega) (by omega)
        (by rw [writeSlice_length (by simp; omega), hbsCur]) hmerge'
        (by simpa [List.length_append] using ‹rb1.x0 = _›) (by assumption)
        (by rw [‹rb1.x11 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega))

private theorem wmC_loop (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs0 pre : List (BitVec 8))
    (sign : Bool) (d0 : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hbuf : F32Buf buf bs0 sign)
    (hlay : signBytes sign ++ (pre ++ asc d0) = ryuLayout32 sign d0 k)
    (hmax : (ryuLayout32 sign d0 k).length ≤ ryuMaxF32Len) :
    ∀ (iters : Nat) (rb : MachineRegs) (bsCur : List (BitVec 8)) (d endOff : Nat),
      rb.sp = rb0.sp - 48#64 →
      F32Hi rb0 rb →
      10000 ≤ d → d < 10000 * 10000 ^ iters → d < 10 ^ 9 →
      decimalLength d ≤ endOff → endOff ≤ 24 →
      bsCur.length = 24 →
      writeSlice bsCur (endOff - decimalLength d) (asc d) =
        writeSlice bs0 sign.toNat (pre ++ asc d0) →
      rb.x0 = BitVec.ofNat 64 (sign.toNat + (pre ++ asc d0).length) →
      rb.x8 = buf + BitVec.ofNat 64 endOff →
      rb.x9 = 0xd1b71759#64 →
      rb.x10 = 99999999#64 →
      rb.x11 = BitVec.ofNat 64 d →
      rb.x12 = 0xffffd8f0#64 →
      rb.x13 = 0x51eb851f#64 →
      rb.x14 = 100#64 →
      rb.x15 = pl.atomAddr digitTableAtomId →
      Reaches onExit (pl.atomAddr format32AtomId + 0x884#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bsCur)
        (f32ExitPost rb0 buf (ryuLayout32 sign d0 k)) := by
  intro iters
  induction iters with
  | zero => intro _ _ d _ _ _ hd1 hd2; simp at hd2; omega
  | succ m ih =>
    intro rb bsCur d endOff hsp hhi hd1 hdit hd9 hoff hbound hbsCur hmerge
      hx0 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15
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
    rw [hsp, hx0, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15]
    sym_steps! to 0x8a4
    rw [wm_orr_wzr (by omega : d < 2 ^ 32), wm_div1e4_mul hd9, wm_loop_rem1e4_raw hd9,
      wm_div100_mul_ofNat (by omega : d % 10000 < 10000),
      wm_loop_rem100_madd_raw hd9]
    ptsTo_focus buf (endOff - 4) 2
    have hrl : (readSlice bsCur (endOff - 4) 2).length = 2 := by simp [readSlice, hbsCur]; omega
    obtain ⟨p, hp⟩ : ∃ p, buf + BitVec.ofNat 64 (endOff - 4) = p := ⟨_, rfl⟩
    rw [buf_split_sub4 buf (off := endOff) (by omega), hp]
    sym_steps! to 0x8b0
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
    sym_steps! to 0x8b4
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
        writeSlice bs0 sign.toNat (pre ++ asc d0) := by
      rw [show endOff - 4 - decimalLength (d / 10000) = endOff - decimalLength d by omega,
        comb1e4 bsCur d endOff hd1 hoff (by omega), hmerge]
    sym_branch hbr
    · have hge1e8 : 100000000 ≤ d := by simp [BitVec.truncate] at hbr; omega
      have hdiv_it : d / 10000 < 10000 * 10000 ^ m := by rw [Nat.pow_succ] at hdit; omega
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (ih rb1 bsNext (d / 10000) (endOff - 4) (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          (by omega) hdiv_it (by omega) (by omega) (by omega) hbsNext hmerge'
          (by simpa [List.length_append] using ‹rb1.x0 = _›) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption))
    · have hlt1e8 : d < 100000000 := by simp [BitVec.truncate] at hbr; omega
      sym_steps! to 0x9ac
      sym_generalize_regs rb1 keeping [sp, x0, x8, x11, x22, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by dsimp only [Format32Ctx]; rw [hwr]; sep_perm)
        (wmC_tail100 onExit pl mm rb0 rb1 buf bs0 bsNext pre sign d0 (d / 10000) k (endOff - 4)
          hsp0 (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hlay hmax (by omega) (by omega) (by omega) (by omega) hbsNext hmerge'
          (by simpa [List.length_append] using ‹rb1.x0 = _›) (by assumption) (by assumption))

private theorem br3_tail (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs pre : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9)
    (hlay : signBytes sign ++ (pre ++ asc d) = ryuLayout32 sign d k)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx9 : rb.x9 = BitVec.ofNat 64 pre.length)
    (hx10 : rb.x10 = 99999999#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x848#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
        ptsTo buf .full (writeSlice bs sign.toNat pre))
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hal : (asc d).length = decimalLength d := asc_length d
  have hll : (ryuLayout32 sign d k).length = sign.toNat + pre.length + decimalLength d := by
    rw [← hlay, List.length_append, List.length_append, signBytes_length, hal]; omega
  have hbd : sign.toNat + pre.length + decimalLength d ≤ 24 := by
    have : ryuMaxF32Len = 16 := rfl; omega
  have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
    rw [writeSlice_length (by omega), hlen]
  have hmerge0 : writeSlice (writeSlice bs sign.toNat pre)
      ((sign.toNat + pre.length + decimalLength d) - decimalLength d) (asc d) =
      writeSlice bs sign.toNat (pre ++ asc d) := by
    rw [show sign.toNat + pre.length + decimalLength d - decimalLength d =
        sign.toNat + pre.length by omega, write_append' _ _ _ _ (by rw [hal]; omega)]
  have htot : BitVec.ofNat 64 sign.toNat + BitVec.ofNat 64 (decimalLength d) +
      BitVec.ofNat 64 pre.length =
      BitVec.ofNat 64 (sign.toNat + (pre ++ asc d).length) := by
    simp only [List.length_append, hal]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  dsimp only [Format32Ctx]
  norm_regs
  rw [hsp, hx0, hx8, hx9, hx10, hx11, hx12]
  sym_steps! to 0x860
  sym_branch hbr
  · have hlt1e4 : d < 10000 := by
      rw [wm_lsr4_trunc32 hd2] at hbr
      simp [BitVec.truncate] at hbr; omega
    sym_generalize_regs rb1 keeping [sp, x0, x8, x11, x22, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmC_tail100 onExit pl mm rb0 rb1 buf bs (writeSlice bs sign.toNat pre) pre sign d d k
        (sign.toNat + pre.length + decimalLength d) hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hlay hmax hd1 hlt1e4 (by omega) (by omega) hwl hmerge0
        (by rw [‹rb1.x0 = _›]; simp only [List.length_append, hal]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x8 = _›]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by assumption))
  · have hge1e4 : 10000 ≤ d := by
      rw [wm_lsr4_trunc32 hd2] at hbr
      simp [BitVec.truncate] at hbr; omega
    sym_steps! to 0x884
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15,
      x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by dsimp only [Format32Ctx]; sep_perm)
      (wmC_loop onExit pl mm rb0 buf bs pre sign d k hsp0 hbuf hlay hmax 2 rb1
        (writeSlice bs sign.toNat pre) d (sign.toNat + pre.length + decimalLength d)
        (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hge1e4 (by omega) hd2 (by omega) (by omega) hwl hmerge0
        (by rw [‹rb1.x0 = _›]; simp only [List.length_append, hal]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x8 = _›]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [‹rb1.x9 = _›]; exact wm_const_div1e4)
        (by assumption) (by assumption)
        (by rw [‹rb1.x12 = _›]; decide)
        (by rw [‹rb1.x13 = _›]; exact wm_const_div100)
        (by rw [‹rb1.x14 = _›]; decide)
        (by assumption))

/-! ## 2. Leading-Zeros Loop (`+0x83c`) and Branch 3 Entry (`+0x80c`) -/

private theorem br3_zeros (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hbuf : F32Buf buf bs sign)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len) :
    ∀ (rem : Nat) (rb : MachineRegs) (pre : List (BitVec 8)),
      rb.sp = rb0.sp - 48#64 →
      F32Hi rb0 rb →
      signBytes sign ++ ((pre ++ List.replicate (rem + 1) 48#8) ++ asc d) = ryuLayout32 sign d k →
      rb.x0 = buf →
      rb.x8 = BitVec.ofNat 64 sign.toNat →
      rb.x9 = BitVec.ofNat 64 (pre.length + rem + 1) →
      rb.x10 = 99999999#64 →
      rb.x11 = BitVec.ofNat 64 d →
      rb.x12 = BitVec.ofNat 64 (decimalLength d) →
      rb.x13 = BitVec.ofNat 64 (rem + 1) →
      rb.x14 = buf + BitVec.ofNat 64 (sign.toNat + pre.length) →
      rb.x15 = 48#64 →
      Reaches onExit (pl.atomAddr format32AtomId + 0x83c#64)
        (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗
          ptsTo buf .full (writeSlice bs sign.toNat pre))
        (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  intro rem
  induction rem with
  | zero =>
    intro rb pre hsp hhi hlay hx0 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15
    have hlen : bs.length = 24 := hbuf.1
    have hll : (ryuLayout32 sign d k).length = sign.toNat + pre.length + 1 + decimalLength d := by
      rw [← hlay, List.length_append, List.length_append, List.length_append,
        signBytes_length, List.length_replicate, asc_length]; omega
    have hbd : sign.toNat + pre.length + 1 ≤ 24 := by
      have : ryuMaxF32Len = 16 := rfl; omega
    have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
      rw [writeSlice_length (by omega), hlen]
    set_option atomsep.stepper.symWriteSlice true in
    norm_regs
    rw [hsp, hx0, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15]
    sym_steps! to 0x844
    have hwr : writeSlice (writeSlice bs sign.toNat pre) (sign.toNat + pre.length)
        [BitVec.truncate 8 48#64] =
        writeSlice bs sign.toNat (pre ++ List.replicate 1 48#8) := by
      rw [show [BitVec.truncate 8 48#64] = List.replicate 1 48#8 from rfl,
        write_append' _ _ _ _ (by simp; omega)]
    sym_branch hbr
    · sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x22, x23, x24, x25, x26,
        x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by rw [hwr]; sep_perm)
        (br3_tail onExit pl mm rb0 rb1 buf bs (pre ++ List.replicate 1 48#8) sign d k hsp0
          (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hbuf hd1 hd2 hlay hmax (by assumption) (by assumption)
          (by rw [‹rb1.x9 = _›]; simp) (by assumption) (by assumption) (by assumption))
  | succ m ih =>
    intro rb pre hsp hhi hlay hx0 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15
    have hlen : bs.length = 24 := hbuf.1
    have hll : (ryuLayout32 sign d k).length = sign.toNat + pre.length + m + 2 + decimalLength d := by
      rw [← hlay, List.length_append, List.length_append, List.length_append,
        signBytes_length, List.length_replicate, asc_length]; omega
    have hbd : sign.toNat + pre.length + m + 2 ≤ 24 := by
      have : ryuMaxF32Len = 16 := rfl; omega
    have hwl : (writeSlice bs sign.toNat pre).length = 24 := by
      rw [writeSlice_length (by omega), hlen]
    have hlay' : signBytes sign ++ (((pre ++ [48#8]) ++ List.replicate (m + 1) 48#8) ++ asc d) =
        ryuLayout32 sign d k := by
      rw [← hlay]; congr 1; congr 1
      rw [List.append_assoc, show [48#8] ++ List.replicate (m + 1) 48#8 =
        List.replicate (m + 1 + 1) 48#8 from rfl]
    set_option atomsep.stepper.symWriteSlice true in
    norm_regs
    rw [hsp, hx0, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15]
    sym_steps! to 0x844
    have hwr : writeSlice (writeSlice bs sign.toNat pre) (sign.toNat + pre.length)
        [BitVec.truncate 8 48#64] =
        writeSlice bs sign.toNat (pre ++ [48#8]) := by
      rw [show [BitVec.truncate 8 48#64] = [48#8] from rfl,
        write_append' _ _ _ _ (by simp; omega)]
    sym_branch hbr
    · sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by rw [hwr]; sep_perm)
        (ih rb1 (pre ++ [48#8]) (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hlay' (by assumption) (by assumption)
          (by rw [‹rb1.x9 = _›]; simp; congr 1; omega) (by assumption) (by assumption)
          (by assumption)
          (by rw [‹rb1.x13 = _›]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
          (by rw [‹rb1.x14 = _›]; simp [Nat.add_assoc])
          (by assumption))
    · exfalso
      simp at hbr
      have htn := congrArg BitVec.toNat hbr
      simp only [BitVec.toNat_ofNat] at htn
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      omega

/-- Layout 3 (`-5 ≤ decimalLength d + k ≤ 0`, `"0.000ddd"`): write `"0."`, leading zeros,
    then mantissa via copy C, and return. -/
theorem f32_branch3 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 48#64)
    (hhi : F32Hi rb0 rb)
    (hbuf : F32Buf buf bs sign)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9)
    (hkk1 : -5 ≤ (decimalLength d : Int) + k)
    (hkk2 : (decimalLength d : Int) + k ≤ 0)
    (hmax : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hx0 : rb.x0 = buf)
    (hx8 : rb.x8 = BitVec.ofNat 64 sign.toNat)
    (hx10 : rb.x10 = 99999999#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 d)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d))
    (hx19 : rb.x19 = BitVec.ofInt 64 ((decimalLength d : Int) + k)) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x80c#64)
      (Format32Ctx onExit pl mm ∗ regsOwn rb ∗ f32Frame rb0 ∗ ptsTo buf .full bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hlen : bs.length = 24 := hbuf.1
  have hsg : sign.toNat ≤ 1 := by cases sign <;> simp
  have hlay := layout_case3 sign d k hkk1 hkk2
  obtain ⟨z, hz_eq⟩ : ∃ z : Nat, (decimalLength d : Int) + k = -(z : Int) :=
    ⟨(-((decimalLength d : Int) + k)).toNat, by omega⟩
  have hz5 : z ≤ 5 := by omega
  have hx19z : rb.x19 = -BitVec.ofNat 64 z := by
    rw [hx19, hz_eq, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  have h0dot : Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 11824#64))) =
      ascii!"0." := by decide
  set_option atomsep.stepper.symWriteSlice true in
  norm_regs
  rw [hsp, hx0, hx8, hx10, hx11, hx12, hx19z]
  sym_steps! to 0x81c
  have hwr : writeSlice bs sign.toNat
      (Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 11824#64)))) =
      writeSlice bs sign.toNat ascii!"0." := by rw [h0dot]
  by_cases hz0 : z = 0
  · subst hz0
    -- z = 0: `tbz x19, #63` taken -> `+0x848` (`br3_tail`)
    have hlay0 : signBytes sign ++ (ascii!"0." ++ asc d) = ryuLayout32 sign d k := by
      rw [hlay, hz_eq]; simp
    sym_branch hbr
    sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x22, x23, x24, x25, x26,
      x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre (by rw [hwr]; sep_perm)
      (br3_tail onExit pl mm rb0 rb1 buf bs ascii!"0." sign d k hsp0 (by assumption)
        (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption))
        hbuf hd1 hd2 hlay0 hmax (by assumption) (by assumption)
        (by rw [‹rb1.x9 = _›]; decide) (by assumption) (by assumption) (by assumption))
  · -- z ∈ {1, 2, 3, 4, 5}: `tbz x19, #63` not taken -> `0x820..0x838` -> `br3_zeros`
    obtain ⟨m, rfl⟩ : ∃ m, z = m + 1 := Nat.exists_eq_succ_of_ne_zero hz0
    have hlayz : signBytes sign ++ ((ascii!"0." ++ List.replicate (m + 1) 48#8) ++ asc d) =
        ryuLayout32 sign d k := by
      rw [hlay, hz_eq]; simp
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl
    all_goals (
      sym_branch hbr
      sym_steps! to 0x83c
      sym_generalize_regs rb1 keeping [sp, x0, x8, x9, x10, x11, x12, x13, x14, x15,
        x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre (by rw [hwr]; sep_perm)
        (br3_zeros onExit pl mm rb0 buf bs sign d k hsp0 hbuf hd1 hd2 hmax _ rb1 ascii!"0."
          (by assumption)
          (f32Hi_refl_step hhi (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
            (by assumption))
          hlayz (by assumption) (by assumption)
          (by rw [‹rb1.x9 = _›]; decide) (by assumption) (by assumption) (by assumption)
          (by rw [‹rb1.x13 = _›]; decide)
          (by rw [‹rb1.x14 = _›]; change _ = buf + BitVec.ofNat 64 (sign.toNat + 2); cases sign <;> bv_omega)
          (by rw [‹rb1.x15 = _›]; decide))
    )

end CaseStudies.Ryu.Proofs.V2.Format32Pretty

end
