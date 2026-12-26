/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.V2.Format32.Join
import CaseStudies.Ryu.Proofs.Shared.Format32.Step4Lemmas

/-!
# Digit-Count Cascade of `ryu::pretty::format32` (`CaseStudies.Ryu.Proofs.Format32.Step4Cascade`)

- **Role:** `Role::Proof` (untrusted).
- **Coverage:** `format32Atom` offsets `+0x5d0..+0x65c` (1–8 digit comparison cascade) and
  `+0x504..+0x508` (9-digit exit), handing off to `Format32PrettyOk` at J2 (`+0x65c`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2.Format32Step4
open CaseStudies.Ryu CaseStudies.Ryu.Format32Step4 CaseStudies.Ryu.Proofs.V2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Everything in the `format32` join precondition except `CodeAtomLoaded format32Atom pl` and
    `regsOwn rb` (untouched throughout Step 4 and the digit-count cascade). -/
@[expose] def Format32Rest (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (rb0 : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  RODataAtomLoaded digitTableAtom pl ∗
  RODataAtomLoaded pow5SplitAtom pl ∗
  RODataAtomLoaded invPow5SplitAtom pl ∗
  mm.Ctx ∗
  f32Frame rb0 ∗
  ptsTo buf .full bs

/-- Register facts at J2 (`Format32J2Regs`) except `x12`. -/
@[expose] def F32CascadeRegs (rb0 rb : MachineRegs) (buf : BitVec 64) (sign : Bool)
    (d : Nat) (k : Int) : Prop :=
  rb.sp = rb0.sp - 48#64 ∧
  rb.x0 = buf ∧
  rb.x8 = (if sign then 1#64 else 0#64) ∧
  rb.x9.setWidth 32 = BitVec.ofInt 32 k ∧
  rb.x10 = 99999999#64 ∧
  rb.x11 = BitVec.ofNat 64 d ∧
  F32Hi rb0 rb

/-- Repack the Step 4 spatial state into `Format32PrettyOk` at J2 (`+0x65c`). -/
theorem f32_cascade_leaf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hc : F32CascadeRegs rb0 rb buf sign d k)
    (hx12 : rb.x12 = BitVec.ofNat 64 (decimalLength d))
    (hd1 : 1 ≤ d) (hd : d < 10 ^ 9) (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hlen : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format32AtomId + f32J2Off)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
  refine Reaches.mono_pre ?_
    (hpretty rb0 rb buf bs sign d k hsp ⟨h1, h2, h3, h4, h5, h6, hx12, h7⟩
      hd1 hd hk1 hk2 hlen hbuf)
  dsimp only [Format32Ctx, Format32Rest]
  sep_perm

private theorem casc_c9999999 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 38527#64) &&& 18446744069414649855#64 |||
        9961472#64) = 9999999#32 := by decide

private theorem casc_c999999 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 16959#64) &&& 18446744069414649855#64 |||
        983040#64) = 999999#32 := by decide

private theorem casc_ubfm_ite {α : Type} (a b : α) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then a else b) = a := rfl

private theorem casc_le_eq {d : Nat} (hd : d < 2 ^ 32) (c : BitVec 32) :
    decide (BitVec.truncate 32 (BitVec.ofNat 64 d) ≤ c) = decide (d ≤ c.toNat) := by
  have h : (BitVec.truncate 32 (BitVec.ofNat 64 d)).toNat = d := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt hd]
  simp only [BitVec.le_def, h]

private theorem casc_shr_le_eq {d : Nat} (hd : d < 2 ^ 32) (k : Nat) (c : BitVec 32) :
    decide (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> k))) ≤ c) =
      decide (d / 2 ^ k ≤ c.toNat) := by
  have h : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> k)))).toNat =
      d / 2 ^ k := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt hd,
      Nat.shiftRight_eq_div_pow]
    have hdiv : d / 2 ^ k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hd
    rw [Nat.mod_eq_of_lt hdiv, Nat.mod_eq_of_lt (by omega : d / 2 ^ k < 2 ^ 64),
      Nat.mod_eq_of_lt hdiv]
  simp only [BitVec.le_def, h]

/-- The comparison cascade (`+0x5d0`) for `1 ≤ d ≤ 99999999`. -/
theorem f32_cascade_lo {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hc : F32CascadeRegs rb0 rb buf sign d k)
    (hd1 : 1 ≤ d) (hd : d ≤ 99999999) (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hlen : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x5d0#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have hd32 : d < 2 ^ 32 := by omega
  have hx11 : rb.x11 = BitVec.ofNat 64 d := hc.2.2.2.2.2.1
  have hdl := decimalLength_cascade d (by omega)
  sym_steps
  sym_branch h1
  · rw [hx11, casc_c9999999, casc_le_eq hd32] at h1
    have h1' : d ≤ 9999999 := by simpa using h1
    sym_steps
    sym_branch h2
    · rw [hx11, casc_c999999, casc_le_eq hd32] at h2
      have h2' : d ≤ 999999 := by simpa using h2
      sym_steps
      sym_branch h3
      · rw [hx11, casc_ubfm_ite, casc_shr_le_eq hd32 5] at h3
        have h3' : d / 32 ≤ 3124 := by simpa using h3
        sym_steps
        sym_branch h4
        · rw [hx11, casc_ubfm_ite, casc_shr_le_eq hd32 4] at h4
          have h4' : d / 16 ≤ 624 := by simpa using h4
          sym_steps
          sym_branch h5
          · rw [hx11, casc_le_eq hd32] at h5
            have h5' : d ≤ 999 := by simpa using h5
            sym_steps
            sym_branch h6
            · rw [hx11, casc_le_eq hd32] at h6
              have h6' : d ≤ 99 := by simpa using h6
              sym_steps to 0x65c
              by_cases h7 : d ≤ 9
              · have e : decimalLength d = 1 := by rw [hdl]; (repeat' split); all_goals omega
                exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc
                  (by
                    have hle : BitVec.setWidth 32 rb.x11 ≤ 9#32 := by
                      rw [hx11, BitVec.le_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt hd32]
                      simpa using h7
                    simp [e, hle])
                  hd1 (by omega) hk1 hk2 hlen hbuf
              · have e : decimalLength d = 2 := by rw [hdl]; (repeat' split); all_goals omega
                exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc
                  (by
                    have hle : ¬ BitVec.setWidth 32 rb.x11 ≤ 9#32 := by
                      rw [hx11, BitVec.le_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt hd32]
                      simpa using h7
                    simp [e, hle])
                  hd1 (by omega) hk1 hk2 hlen hbuf
            · rw [hx11, casc_le_eq hd32] at h6
              have h6' : 99 < d := by simp at h6; omega
              sym_steps to 0x65c
              have e : decimalLength d = 3 := by rw [hdl]; (repeat' split); all_goals omega
              exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc (by simp [e])
                hd1 (by omega) hk1 hk2 hlen hbuf
          · rw [hx11, casc_le_eq hd32] at h5
            have h5' : 999 < d := by simp at h5; omega
            sym_steps to 0x65c
            have e : decimalLength d = 4 := by rw [hdl]; (repeat' split); all_goals omega
            exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc (by simp [e])
              hd1 (by omega) hk1 hk2 hlen hbuf
        · rw [hx11, casc_ubfm_ite, casc_shr_le_eq hd32 4] at h4
          have h4' : 624 < d / 16 := by simp at h4; omega
          sym_steps to 0x65c
          have e : decimalLength d = 5 := by rw [hdl]; (repeat' split); all_goals omega
          exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc (by simp [e])
            hd1 (by omega) hk1 hk2 hlen hbuf
      · rw [hx11, casc_ubfm_ite, casc_shr_le_eq hd32 5] at h3
        have h3' : 3124 < d / 32 := by simp at h3; omega
        sym_steps to 0x65c
        have e : decimalLength d = 6 := by rw [hdl]; (repeat' split); all_goals omega
        exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc (by simp [e])
          hd1 (by omega) hk1 hk2 hlen hbuf
    · rw [hx11, casc_c999999, casc_le_eq hd32] at h2
      have h2' : 999999 < d := by simp at h2; omega
      sym_steps to 0x65c
      have e : decimalLength d = 7 := by rw [hdl]; (repeat' split); all_goals omega
      exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc (by simp [e])
        hd1 (by omega) hk1 hk2 hlen hbuf
  · rw [hx11, casc_c9999999, casc_le_eq hd32] at h1
    have h1' : 9999999 < d := by simp at h1; omega
    sym_steps to 0x65c
    have e : decimalLength d = 8 := by rw [hdl]; (repeat' split); all_goals omega
    exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc (by simp [e])
      hd1 (by omega) hk1 hk2 hlen hbuf

/-- The 9-digit exit of the cascade (`+0x504`: `mov w12, #9; b +0x65c`). -/
theorem f32_cascade_hi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mm : RyuMemmoveIface onExit (pl.symAddr "memmove")}
    (hpretty : Format32PrettyOk onExit pl mm)
    (rb0 rb : MachineRegs) (buf : BitVec 64) (bs : List (BitVec 8))
    (sign : Bool) (d : Nat) (k : Int)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hc : F32CascadeRegs rb0 rb buf sign d k)
    (hd1 : 99999999 < d) (hd : d < 10 ^ 9) (hk1 : -45 ≤ k) (hk2 : k ≤ 38)
    (hlen : (ryuLayout32 sign d k).length ≤ ryuMaxF32Len)
    (hbuf : F32Buf buf bs sign) :
    Reaches onExit (pl.atomAddr format32AtomId + 0x504#64)
      (CodeAtomLoaded format32Atom pl ∗ regsOwn rb ∗ Format32Rest onExit pl mm rb0 buf bs)
      (f32ExitPost rb0 buf (ryuLayout32 sign d k)) := by
  have e : decimalLength d = 9 := by
    rw [decimalLength_cascade d (by omega)]; (repeat' split); all_goals omega
  sym_steps to 0x65c
  exact f32_cascade_leaf hpretty rb0 _ buf bs sign d k hsp hc (by simp [e])
    (by omega) hd hk1 hk2 hlen hbuf

end CaseStudies.Ryu.Proofs.V2.Format32Step4

end
