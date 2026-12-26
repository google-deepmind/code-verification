/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format32.Common

import CaseStudies.Ryu.Proofs.X86.Format32.PrettyArith
import CaseStudies.Ryu.Proofs.X86.Format32.PrettyPlain
import CaseStudies.Ryu.Proofs.Shared.Format32.Step4Lemmas

/-!
# `format32` Step 4 (Shortest Decimal Reduction & `decimalLength` Cascade)

Proves `B50`–`B57` (`decimalLength` cascade into `fmt32_pretty_b58`), `B35`–`B39`
(`d2dCommonLoop`), and `B42`–`B49` (`d2dGeneralLoop1`, `d2dGeneralLoop2`, tie-break rounding).
All blocks are pure arithmetic with zero memory operations.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format32

open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Program
open CaseStudies.Ryu.Generated.RyuX86Format32Certs
open CaseStudies.Ryu.Format32Pretty
open CaseStudies.Ryu.Format32Step4
open scoped X86.SepNotation

local macro "step1_l2" : tactic =>
  `(tactic| ((try dsimp only [fmt32WpL2, fmt32Arch]); wp_erased_enter_l2; (repeat (first | prog_pure_n 200 | prog_load | prog_store)); prog_term; prog_term))

/-! ## Pure Bit-Vector Arithmetic Helpers -/

private theorem div10_magic_trunc {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) * 0x00000000cccccccd#64) >>> 35 = BitVec.ofNat 64 (n / 10) := by
  rw [bv32_trunc_ofNat64 hn]; exact div10_magic hn

private theorem mul10_32_s4 {q : Nat} (hq : q < 2 ^ 32 / 10 + 1) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 q + BitVec.ofNat 64 q)) +
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 q + BitVec.ofNat 64 q)) <<< 2) = BitVec.ofNat 32 (10 * q) := by
  rw [← BitVec.ofNat_add, bv32_trunc_ofNat64 (by omega), BitVec.ofNat_add]; exact mul10_32 (by omega)

private theorem sub_mul10_32_s4 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n - BitVec.ofNat 32 (10 * (n / 10))) = BitVec.ofNat 64 (n % 10) := by
  rw [sub_mul10_32 hn, bv64_zext32_ofNat32 (by omega)]

private theorem ror1_mul_magic10_iff {n : Nat} (hn : n < 2 ^ 32) :
    ((BitVec.ofNat 32 n * 0xcccccccd#32).rotateRight 1).toNat ≤ 0x19999999 ↔ n % 10 = 0 := by
  let x : BitVec 32 := BitVec.ofNat 32 n * 0xcccccccd#32
  have hxDef : x.toNat = (n * 3435973837) % 2 ^ 32 := by
    change (BitVec.ofNat 32 n * BitVec.ofNat 32 3435973837).toNat = _
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 3435973837 < 2 ^ 32)]
  have hRor : (x.rotateRight 1).toNat = (x.toNat % 2) * 2 ^ 31 + x.toNat / 2 := by
    rw [BitVec.toNat_rotateRight_eq_add]; have hxLt := x.isLt
    rw [show (1 % 32 : Nat) = 1 from rfl, show (32 - 1 % 32 : Nat) = 31 from rfl, Nat.pow_one,
      show x.toNat / 2 + x.toNat * 2 ^ 31 = (x.toNat / 2) * 2 ^ 32 + ((x.toNat % 2) * 2 ^ 31 + x.toNat / 2) by omega, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h5x : (5 * x.toNat) % 2 ^ 32 = n := by
    rw [hxDef, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show 5 * (n * 3435973837) = n * (5 * 3435973837) by rw [Nat.mul_left_comm],
      show 5 * 3435973837 = 4 * 2 ^ 32 + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_mod, show n * (4 * 2 ^ 32) = (n * 4) * 2 ^ 32 by rw [Nat.mul_assoc],
      Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn]
  have hPar : x.toNat % 2 = n % 2 := by
    rw [hxDef, show (2 ^ 32 : Nat) = 2 ^ 31 * 2 by omega, Nat.mod_mul_left_mod, Nat.mul_mod, show 3435973837 % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod]
  constructor
  · intro hLe; clear hxDef; rw [hRor] at hLe; rw [Nat.mod_eq_of_lt (by omega : 5 * x.toNat < 2 ^ 32)] at h5x; omega
  · intro hDiv10
    have hEq : n * 3435973837 = (8 * (n / 10)) * 2 ^ 32 + 2 * (n / 10) := by
      conv => lhs; rw [show n = 10 * (n / 10) by omega]
      rw [Nat.mul_right_comm, show 10 * 3435973837 = 8 * 2 ^ 32 + 2 by omega, Nat.add_mul, Nat.mul_comm (8 * 2 ^ 32), ← Nat.mul_assoc, Nat.mul_comm (n / 10) 8]
    rw [hEq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 2 * (n / 10) < 2 ^ 32)] at hxDef
    rw [hRor, hxDef]; omega

private theorem ror32_1_ugt_iff {n : Nat} (hn : n < 2 ^ 32) : (BitVec.ofNat 32 0x19999999).ult ((BitVec.ofNat 32 n * 0xcccccccd#32).rotateRight 1) = true ↔ n % 10 ≠ 0 := by
  rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x19999999 < 2 ^ 32)]; have := ror1_mul_magic10_iff hn; omega
private theorem ror32_1_ult_iff {n : Nat} (hn : n < 2 ^ 32) : ((BitVec.ofNat 32 n * 0xcccccccd#32).rotateRight 1).ult 0x1999999a#32 = true ↔ n % 10 = 0 := by
  rw [show (0x1999999a#32 : BitVec 32) = BitVec.ofNat 32 0x1999999a from rfl, BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x1999999a < 2 ^ 32)]; have := ror1_mul_magic10_iff hn; omega
private theorem bv32_add_ofNat_ofInt (r : Nat) (e : Int) : BitVec.ofNat 32 r + BitVec.ofInt 32 e = BitVec.ofInt 32 (e + r) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
private theorem bv32_rem_inc (r : Nat) : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 r + 1#32)) = BitVec.ofNat 32 (r + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#32 : BitVec 32).toNat = 1 by decide]
  rw [Nat.mod_eq_of_lt (by omega : (r % 2 ^ 32 + 1) % 2 ^ 32 < 2 ^ 64)]; omega
private theorem bv8_uge5_iff {r : Nat} (hr : r < 10) : (5#8 : BitVec 8).ule (BitVec.ofNat 8 r) = decide (5 ≤ r) :=
  (by decide : ∀ n < 10, (5#8 : BitVec 8).ule (BitVec.ofNat 8 n) = decide (5 ≤ n)) r hr
private theorem bv8_eq_zero_iff {r : Nat} (hr : r < 10) : (BitVec.ofNat 8 r &&& BitVec.ofNat 8 r == 0#8) = decide (r = 0) :=
  (by decide : ∀ n < 10, (BitVec.ofNat 8 n &&& BitVec.ofNat 8 n == 0#8) = decide (n = 0)) r hr
private theorem bv8_trunc_ofNat32_and1 {n : Nat} (hn : n < 2 ^ 32) : BitVec.truncate 8 (BitVec.ofNat 32 n) &&& 1#8 = if n % 2 = 0 then 0#8 else 1#8 := by
  by_cases h0 : n % 2 = 0 <;> (simp only [h0, ↓reduceIte]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (1#8 : BitVec 8).toNat = 1 by decide, show (0#8 : BitVec 8).toNat = 0 by decide, Nat.mod_eq_of_lt hn, Nat.and_one_is_mod]; omega)
private theorem bv8_tz_and (raw : BitVec 64) (tz c : Bool) :
    BitVec.truncate 8 (bvInsertBits 0 8 raw (BitVec.zeroExtend 64 ((if tz then 1#8 else 0#8) &&& BitVec.truncate 8 (if c = true then 1#64 else 0#64)))) = if (tz && c) then 1#8 else 0#8 := by
  rw [trunc_w8_insertBits_low8]; cases tz <;> cases c <;> decide
private theorem bv8_b49_combine (eq acc vmTz ge5 : Bool) :
    (((BitVec.truncate 8 (if acc = true then 1#64 else 0#64) &&& (if vmTz = true then 1#8 else 0#8)) ^^^ 1#8) &&& BitVec.truncate 8 (if eq = true then 1#64 else 0#64)) |||
      BitVec.truncate 8 (if ge5 = true then 1#64 else 0#64) = if ((eq && (!acc || !vmTz)) || ge5) = true then 1#8 else 0#8 := by
  cases eq <;> cases acc <;> cases vmTz <;> cases ge5 <;> decide
private theorem bv8_b49_lrd3 (vrTz : Bool) (lrd vr : Nat) (hlrd : lrd < 10) :
    BitVec.truncate 8 (if ((if vrTz then 1#8 else 0#8) &&& 1#8 == 0#8) = true then BitVec.zeroExtend 32 (BitVec.ofNat 8 lrd)
       else if (BitVec.ofNat 8 lrd != 5#8) = true then BitVec.zeroExtend 32 (BitVec.ofNat 8 lrd)
       else BitVec.zeroExtend 32 ((if vr % 2 = 0 then 0#8 else 1#8) ||| 4#8)) = BitVec.ofNat 8 (if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd) := by
  have hMod : vr % 2 = 0 ∨ vr % 2 = 1 := by omega
  rcases hMod with h | h <;> rw [h] <;> exact (by decide : ∀ (b : Bool) (n : Nat), n < 10 →
    BitVec.truncate 8 (if ((if b then 1#8 else 0#8) &&& 1#8 == 0#8) = true then BitVec.zeroExtend 32 (BitVec.ofNat 8 n)
      else if (BitVec.ofNat 8 n != 5#8) = true then BitVec.zeroExtend 32 (BitVec.ofNat 8 n)
      else BitVec.zeroExtend 32 ((if _ = 0 then 0#8 else 1#8) ||| 4#8)) = BitVec.ofNat 8 (if b && n == 5 && _ == 0 then 4 else n)) vrTz lrd hlrd
private theorem bv64_zext32_sbb10 {d : Nat} (hd : d ≤ 99) :
    BitVec.zeroExtend 64 (evalSbb W.w32 0x00000001#32 0xffffffff#32 ((BitVec.ofNat 32 d).ult 0x0000000a#32)) = BitVec.ofNat 64 (if d ≤ 9 then 1 else 2) := by
  rw [show (0x0000000a#32 : BitVec 32) = BitVec.ofNat 32 10 from rfl, bv32_ult_iff (by omega) (by decide), show decide (d < 10) = decide (d ≤ 9) by by_cases h : d ≤ 9 <;> simp [h] <;> omega]
  by_cases h : d ≤ 9 <;> simp [h] <;> decide
private theorem dl_eq_of_bounds {d : Nat} (hd : d < 10 ^ 9) :
    (99999999 < d → decimalLength d = 9) ∧ (9999999 < d → d ≤ 99999999 → decimalLength d = 8) ∧
    (999999 < d → d ≤ 9999999 → decimalLength d = 7) ∧ (99999 < d → d ≤ 999999 → decimalLength d = 6) ∧
    (9999 < d → d ≤ 99999 → decimalLength d = 5) ∧ (999 < d → d ≤ 9999 → decimalLength d = 4) ∧
    (99 < d → d ≤ 999 → decimalLength d = 3) ∧ (d ≤ 99 → decimalLength d = if d ≤ 9 then 1 else 2) := by
  have h := decimalLength_cascade d hd
  refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> (rw [h]; repeat (split <;> try omega))

/-! ## Compact Step 4 Result Projections -/

private def commonFinal (e10 : Int) (vr vp vm removed : Nat) (ru : Bool) : Nat × Int :=
  let res := d2dCommonLoop vr vp vm removed ru; ((res.1 + if res.1 == res.2.2.1 || res.2.2.2.2 then 1 else 0) % 2 ^ 32, e10 + (res.2.2.2.1 : Int))
private theorem commonFinal_stop {e10 : Int} {vr vp vm rem : Nat} {ru : Bool} (h : vp / 10 ≤ vm / 10) :
    commonFinal e10 vr vp vm rem ru = ((vr + if vr == vm || ru then 1 else 0) % 2 ^ 32, e10 + (rem : Int)) := by
  simp only [commonFinal, show d2dCommonLoop vr vp vm rem ru = (vr, vp, vm, rem, ru) by conv => lhs; rw [d2dCommonLoop]; simp only [h, ↓reduceDIte]]
private theorem commonFinal_step {e10 : Int} {vr vp vm rem : Nat} {ru : Bool} (h : ¬ vp / 10 ≤ vm / 10) :
    commonFinal e10 vr vp vm rem ru = commonFinal e10 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (decide (5 ≤ vr % 10)) := by
  simp only [commonFinal, show d2dCommonLoop vr vp vm rem ru = d2dCommonLoop (vr / 10) (vp / 10) (vm / 10) (rem + 1) (decide (5 ≤ vr % 10)) by conv => lhs; rw [d2dCommonLoop]; simp only [h, ↓reduceDIte]]

private def genLoop2Final (e10 : Int) (acceptBounds : Bool) (vr vp vm removed lrd : Nat) (vmTz vrTz : Bool) : Nat × Int :=
  let r2 := if vmTz then d2dGeneralLoop2 vr vp vm removed lrd vrTz else (vr, vp, vm, removed, lrd, vrTz)
  let lrd3 := if r2.2.2.2.2.2 && r2.2.2.2.2.1 == 5 && r2.1 % 2 == 0 then 4 else r2.2.2.2.2.1
  ((r2.1 + if (r2.1 == r2.2.2.1 && (!acceptBounds || !vmTz)) || decide (5 ≤ lrd3) then 1 else 0) % 2 ^ 32, e10 + (r2.2.2.2.1 : Int))
private theorem genLoop2Final_false {e10 : Int} {acc : Bool} {vr vp vm rem lrd : Nat} {vrTz : Bool} :
    genLoop2Final e10 acc vr vp vm rem lrd false vrTz =
      ((vr + if (vr == vm && (!acc || !false)) || decide (5 ≤ if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd) then 1 else 0) % 2 ^ 32, e10 + (rem : Int)) := by
  simp only [genLoop2Final, Bool.false_eq_true, ↓reduceIte]
private theorem genLoop2Final_stop {e10 : Int} {acc : Bool} {vr vp vm rem lrd : Nat} {vmTz vrTz : Bool} (h : vm % 10 ≠ 0 ∨ vm = 0) :
    genLoop2Final e10 acc vr vp vm rem lrd vmTz vrTz =
      ((vr + if (vr == vm && (!acc || !vmTz)) || decide (5 ≤ if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd) then 1 else 0) % 2 ^ 32, e10 + (rem : Int)) := by
  have hL : d2dGeneralLoop2 vr vp vm rem lrd vrTz = (vr, vp, vm, rem, lrd, vrTz) := by conv => lhs; rw [d2dGeneralLoop2]; simp only [h, ↓reduceDIte]
  cases vmTz <;> simp only [genLoop2Final, hL, Bool.false_eq_true, ↓reduceIte]
private theorem genLoop2Final_step {e10 : Int} {acc : Bool} {vr vp vm rem lrd : Nat} {vrTz : Bool} (h : ¬ (vm % 10 ≠ 0 ∨ vm = 0)) :
    genLoop2Final e10 acc vr vp vm rem lrd true vrTz = genLoop2Final e10 acc (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) true (vrTz && lrd == 0) := by
  simp only [genLoop2Final, show d2dGeneralLoop2 vr vp vm rem lrd vrTz = d2dGeneralLoop2 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (vrTz && lrd == 0) by conv => lhs; rw [d2dGeneralLoop2]; simp only [h, ↓reduceDIte], ↓reduceIte]

private def genLoop1Final (e10 : Int) (acceptBounds : Bool) (vr vp vm removed lrd : Nat) (vmTz vrTz : Bool) : Nat × Int :=
  let r1 := d2dGeneralLoop1 vr vp vm removed lrd vmTz vrTz
  genLoop2Final e10 acceptBounds r1.1 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2.1 r1.2.2.2.2.2.1 r1.2.2.2.2.2.2
private theorem genLoop1Final_stop {e10 : Int} {acc : Bool} {vr vp vm rem lrd : Nat} {vmTz vrTz : Bool} (h : vp / 10 ≤ vm / 10) :
    genLoop1Final e10 acc vr vp vm rem lrd vmTz vrTz = genLoop2Final e10 acc vr vp vm rem lrd vmTz vrTz := by
  simp only [genLoop1Final, show d2dGeneralLoop1 vr vp vm rem lrd vmTz vrTz = (vr, vp, vm, rem, lrd, vmTz, vrTz) by conv => lhs; rw [d2dGeneralLoop1]; simp only [h, ↓reduceDIte]]
private theorem genLoop1Final_step {e10 : Int} {acc : Bool} {vr vp vm rem lrd : Nat} {vmTz vrTz : Bool} (h : ¬ vp / 10 ≤ vm / 10) :
    genLoop1Final e10 acc vr vp vm rem lrd vmTz vrTz = genLoop1Final e10 acc (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (vmTz && vm % 10 == 0) (vrTz && lrd == 0) := by
  simp only [genLoop1Final, show d2dGeneralLoop1 vr vp vm rem lrd vmTz vrTz = d2dGeneralLoop1 (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (vmTz && vm % 10 == 0) (vrTz && lrd == 0) by conv => lhs; rw [d2dGeneralLoop1]; simp only [h, ↓reduceDIte]]

/-! ## `decimalLength` Cascade (`B50`–`B57`) and Step 4 Loops (`B35`–`B39`, `B42`–`B49`) -/

public section

section Step4Proofs

variable {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement}
  {ctx : X86.SepProp} [X86.SepPersistent ctx] {x : BitVec 32} {p : BitVec 64}
  {ab : AllocaId → BitVec 64} {s1 s2 : BitVec 64} {sign : Bool} {buf : List (BitVec 8)}

private theorem fmt32_cascade_b51 {u4 u5 : BitVec 64} {d : Nat} {k : Int} (hOut : Fmt32OutSpec x ab sign buf d k) (hd2 : d ≤ 99999999) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 51 [.int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 k)), .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  have hDl := dl_eq_of_bounds (by omega : d < 10 ^ 9)
  have hClose : ∀ n, decimalLength d = n → (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 58 [.int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 k)), .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 (BitVec.ofNat 64 sign.toNat)] :=
    fun n hn => by rw [← hn]; exact fmt32_wp_from_l2 (fmt32_pretty_b58 hOut)
  step1_l2; split
  · rename_i h; rw [show (0x0098967f#32 : BitVec 32) = BitVec.ofNat 32 9999999 from rfl, bv32_ult_c (by decide) (by omega)] at h; exact hClose 8 (hDl.2.1 h hd2)
  · rename_i h; rw [show (0x0098967f#32 : BitVec 32) = BitVec.ofNat 32 9999999 from rfl, bv32_ult_c (by decide) (by omega)] at h; step1_l2; split
    · rename_i h2; rw [show (0x000f423f#32 : BitVec 32) = BitVec.ofNat 32 999999 from rfl, bv32_ult_c (by decide) (by omega)] at h2; exact hClose 7 (hDl.2.2.1 h2 (by omega))
    · rename_i h2; rw [show (0x000f423f#32 : BitVec 32) = BitVec.ofNat 32 999999 from rfl, bv32_ult_c (by decide) (by omega)] at h2; step1_l2; split
      · rename_i h3; rw [show (0x0001869f#32 : BitVec 32) = BitVec.ofNat 32 99999 from rfl, bv32_ult_c (by decide) (by omega)] at h3; exact hClose 6 (hDl.2.2.2.1 h3 (by omega))
      · rename_i h3; rw [show (0x0001869f#32 : BitVec 32) = BitVec.ofNat 32 99999 from rfl, bv32_ult_c (by decide) (by omega)] at h3; step1_l2; split
        · rename_i h4; rw [show (0x0000270f#32 : BitVec 32) = BitVec.ofNat 32 9999 from rfl, bv32_ult_c (by decide) (by omega)] at h4; exact hClose 5 (hDl.2.2.2.2.1 h4 (by omega))
        · rename_i h4; rw [show (0x0000270f#32 : BitVec 32) = BitVec.ofNat 32 9999 from rfl, bv32_ult_c (by decide) (by omega)] at h4; step1_l2; split
          · rename_i h5; rw [show (0x000003e7#32 : BitVec 32) = BitVec.ofNat 32 999 from rfl, bv32_ult_c (by decide) (by omega)] at h5; exact hClose 4 (hDl.2.2.2.2.2.1 h5 (by omega))
          · rename_i h5; rw [show (0x000003e7#32 : BitVec 32) = BitVec.ofNat 32 999 from rfl, bv32_ult_c (by decide) (by omega)] at h5; step1_l2; split
            · rename_i h6; rw [show (0x00000063#32 : BitVec 32) = BitVec.ofNat 32 99 from rfl, bv32_ult_c (by decide) (by omega)] at h6; exact hClose 3 (hDl.2.2.2.2.2.2.1 h6 (by omega))
            · rename_i h6; rw [show (0x00000063#32 : BitVec 32) = BitVec.ofNat 32 99 from rfl, bv32_ult_c (by decide) (by omega)] at h6; step1_l2
              rw [bv32_trunc_ofNat64 (by omega), bv64_zext32_sbb10 (by omega)]; exact hClose (if d ≤ 9 then 1 else 2) (hDl.2.2.2.2.2.2.2 (by omega))

private theorem fmt32_cascade_b50 {upRaw remRaw vrRaw u4 u5 e10Raw : BitVec 64} {up : Bool} {removed vr d : Nat} {e10 k : Int}
    (hvr : vr < 2 ^ 32) (hUp : BitVec.truncate 8 upRaw = if up then 1#8 else 0#8) (hRem : BitVec.truncate 32 remRaw = BitVec.ofNat 32 removed)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr) (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 e10)
    (hRes : ((vr + if up then 1 else 0) % 2 ^ 32, e10 + (removed : Int)) = (d, k)) (hOut : Fmt32OutSpec x ab sign buf d k) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 50 [.int .w64 upRaw, .int .w64 remRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 u4, .int .w64 u5, .int .w64 e10Raw, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  have hd2 := hOut.hd2; have ⟨hdEq, hkEq⟩ := Prod.mk.inj hRes
  have hAdd32 : BitVec.zeroExtend 32 (if up then 1#8 else 0#8) + BitVec.ofNat 32 vr = BitVec.ofNat 32 d := by
    rw [← hdEq]; cases up <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (1#8 : BitVec 8).toNat = 1 by decide, show (0#8 : BitVec 8).toNat = 0 by decide, Nat.mod_eq_of_lt hvr] <;> omega
  step1_l2; rw [hUp, hRem, hVr, hE10, bv32_add_ofNat_ofInt, hkEq, hAdd32, bv64_zext32_ofNat32 (by omega)]; split
  · rename_i h; rw [show (0x05f5e0ff#32 : BitVec 32) = BitVec.ofNat 32 99999999 from rfl, bv32_ult_iff (by omega) (by omega), decide_eq_true_iff] at h
    rw [show (9#64 : BitVec 64) = BitVec.ofNat 64 (decimalLength d) by rw [(dl_eq_of_bounds hd2).1 h]]; exact fmt32_wp_from_l2 (fmt32_pretty_b58 hOut)
  · rename_i h; rw [show (0x05f5e0ff#32 : BitVec 32) = BitVec.ofNat 32 99999999 from rfl, bv32_ult_iff (by omega) (by omega), decide_eq_true_iff] at h
    exact fmt32_cascade_b51 hOut (by omega)

private theorem fmt32_common_b39 {u0 u1 remRaw vrRaw vmRaw u6 e10Raw lrdRaw : BitVec 64} {removed vr vm lrd d : Nat} {e10 k : Int}
    (hvr : vr < 2 ^ 32) (hvm : vm < 2 ^ 32) (hlrd : lrd < 10) (hRem : BitVec.truncate 32 remRaw = BitVec.ofNat 32 removed)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr) (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 vm)
    (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 e10) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd)
    (hRes : ((vr + if vr == vm || decide (5 ≤ lrd) then 1 else 0) % 2 ^ 32, e10 + (removed : Int)) = (d, k)) (hOut : Fmt32OutSpec x ab sign buf d k) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 39 [.int .w64 u0, .int .w64 u1, .int .w64 remRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 u6, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  step1_l2; rw [hVr, hVm, hLrd, bv32_eq_iff hvr hvm, bv8_uge5_iff hlrd]
  refine fmt32_cascade_b50 (up := vr == vm || decide (5 ≤ lrd)) hvr ?_ hRem hVr hE10 hRes hOut
  rw [trunc_w8_insertBits_low8]; by_cases h1 : vr = vm <;> by_cases h2 : 5 ≤ lrd <;> simp [h1, h2] <;> decide

set_option maxRecDepth 2048 in
private theorem fmt32_common_b37 {e10Raw : BitVec 64} {e10 k : Int} {d : Nat} (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 e10) (hOut : Fmt32OutSpec x ab sign buf d k) :
    ∀ (vp' vrOld vm' removed : Nat) (vrOldRaw remRaw : BitVec 64), vrOld < 2 ^ 32 → vp' < 2 ^ 32 → vm' < 2 ^ 32 →
      BitVec.truncate 32 vrOldRaw = BitVec.ofNat 32 vrOld → BitVec.truncate 32 remRaw = BitVec.ofNat 32 removed →
      commonFinal e10 (vrOld / 10) vp' vm' (removed + 1) (decide (5 ≤ vrOld % 10)) = (d, k) →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32WpL2 runCfg pl ctx tls x p ab 37 [.int .w64 (BitVec.ofNat 64 vp'), .int .w64 0x00000000cccccccd#64, .int .w64 remRaw, .int .w64 vrOldRaw, .int .w64 p, .int .w64 (BitVec.ofNat 64 vm'), .int .w64 e10Raw, .int .w64 (BitVec.ofNat 64 sign.toNat)] := by
  intro vp'; induction vp' using Nat.strongRecOn with
  | ind vp' ih =>
    intro vrOld vm' removed vrOldRaw remRaw hvr hvp hvm hVr hRem hRes; step1_l2
    rw [hVr, hRem, div10_magic hvr, div10_magic_trunc hvp, div10_magic_trunc hvm, bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 (by omega)]; split
    · rename_i hGt; rw [bv32_ult_iff (by omega) (by omega), decide_eq_true_iff] at hGt; rw [commonFinal_step (show ¬ vp' / 10 ≤ vm' / 10 by omega)] at hRes
      exact ih (vp' / 10) (by omega) (vrOld / 10) (vm' / 10) (removed + 1) _ _ (by omega) (by omega) (by omega) (bv32_trunc_ofNat64 (by omega)) (bv32_rem_inc removed) hRes
    · rename_i hLe; rw [bv32_ult_iff (by omega) (by omega), decide_eq_true_iff] at hLe; rw [commonFinal_stop (show vp' / 10 ≤ vm' / 10 by omega)] at hRes; step1_l2
      rw [mul10_32_s4 (by omega), sub_mul10_32_s4 hvr, bv32_trunc_ofNat64 hvm, bv64_zext32_ofNat32 hvm]
      exact fmt32_common_b39 (removed := removed + 1) (vr := vrOld / 10) (vm := vm') (lrd := vrOld % 10) (by omega) hvm (by omega)
        (bv32_rem_inc removed) (bv32_trunc_ofNat64 (by omega)) (bv32_trunc_ofNat64 hvm) hE10 (bv8_trunc_ofNat64 (by omega)) hRes hOut

set_option maxRecDepth 2048 in
/-- Step 4 common branch (`B35`–`B39` -> `B50`) when `s.vmTz = false` and `s.vrTz = false`. -/
theorem fmt32_common_b35 {vrRaw vmRaw e10Raw lrdRaw vpRaw : BitVec 64} {s : F2DStep3} {acceptBounds : Bool}
    (hNoTz : s.vmTz = false ∧ s.vrTz = false) (hvr : s.vr < 2 ^ 32) (hvp : s.vp < 2 ^ 32) (hvm : s.vm < 2 ^ 32) (hlrd : s.lrd < 10)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 s.vr) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp) (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 s.vm)
    (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 s.e10) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 s.lrd)
    (hOut : Fmt32OutSpec x ab sign buf (f2dStep4 s acceptBounds).1 (f2dStep4 s acceptBounds).2) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 35 [.int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw] := by
  have hCf : commonFinal s.e10 s.vr s.vp s.vm 0 (decide (5 ≤ s.lrd)) = ((f2dStep4 s acceptBounds).1, (f2dStep4 s acceptBounds).2) := by
    simp only [f2dStep4, commonFinal, hNoTz.1, hNoTz.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  apply fmt32_wp_to_l2; step1_l2; rw [hVp, hVm, div10_magic hvp, div10_magic hvm, bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 (by omega)]; split
  · rename_i hLe; rw [bv32_ule_iff (by omega) (by omega), decide_eq_true_iff] at hLe; rw [commonFinal_stop hLe] at hCf
    exact fmt32_common_b39 (removed := 0) (vr := s.vr) (vm := s.vm) (lrd := s.lrd) hvr hvm hlrd rfl hVr hVm hE10 hLrd hCf hOut
  · rename_i hGt; rw [bv32_ule_iff (by omega) (by omega), decide_eq_true_iff] at hGt; rw [commonFinal_step hGt] at hCf; step1_l2
    exact fmt32_common_b37 hE10 hOut (s.vp / 10) s.vr (s.vm / 10) 0 vrRaw 0#64 hvr (by omega) (by omega) hVr rfl hCf

set_option maxRecDepth 2048 in
private theorem fmt32_general_b49 {u0 vrTzRaw remRaw vmTzRaw vrRaw vmRaw e10Raw lrdRaw notAccRaw : BitVec 64} {removed vr vm lrd d : Nat} {e10 k : Int} {vrTz vmTz acceptBounds : Bool}
    (hvr : vr < 2 ^ 32) (hvm : vm < 2 ^ 32) (hlrd : lrd < 10) (hVrTz : BitVec.truncate 8 vrTzRaw = if vrTz then 1#8 else 0#8) (hRem : BitVec.truncate 32 remRaw = BitVec.ofNat 32 removed)
    (hVmTz : BitVec.truncate 8 vmTzRaw = if vmTz then 1#8 else 0#8) (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr) (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 vm)
    (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 e10) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd) (hAcc : ((BitVec.truncate 8 notAccRaw &&& 1#8) == 0#8) = acceptBounds)
    (hRes : ((vr + if (vr == vm && (!acceptBounds || !vmTz)) || decide (5 ≤ if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd) then 1 else 0) % 2 ^ 32, e10 + (removed : Int)) = (d, k)) (hOut : Fmt32OutSpec x ab sign buf d k) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 49 [.int .w64 u0, .int .w64 vrTzRaw, .int .w64 remRaw, .int .w64 vmTzRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 notAccRaw] := by
  step1_l2; rw [hAcc, hVr, hVm, hLrd, hVrTz, hVmTz, bv8_trunc_ofNat32_and1 hvr, bv32_eq_iff hvr hvm]
  refine fmt32_cascade_b50 (up := (vr == vm && (!acceptBounds || !vmTz)) || decide (5 ≤ if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd)) hvr ?_ hRem hVr hE10 hRes hOut
  rw [trunc_w8_insertBits_low8, bv8_b49_lrd3 vrTz lrd vr hlrd, bv8_uge5_iff (by split <;> omega), bv8_b49_combine]; rfl

set_option maxRecDepth 2048 in
private theorem fmt32_general_b48 {vmTzRaw e10Raw notAccRaw : BitVec 64} {e10 k : Int} {d : Nat} {acceptBounds : Bool}
    (hVmTz : BitVec.truncate 8 vmTzRaw = 1#8) (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 e10) (hAcc : ((BitVec.truncate 8 notAccRaw &&& 1#8) == 0#8) = acceptBounds) (hOut : Fmt32OutSpec x ab sign buf d k) :
    ∀ (vm vr vp removed lrd : Nat) (vrTz : Bool) (vrTzRaw remRaw vrRaw vmRaw lrdRaw : BitVec 64), vr < 2 ^ 32 → vm < 2 ^ 32 → 1 ≤ vm → vm % 10 = 0 → lrd < 10 →
      BitVec.truncate 8 vrTzRaw = (if vrTz then 1#8 else 0#8) → BitVec.truncate 32 remRaw = BitVec.ofNat 32 removed → BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr →
      BitVec.truncate 32 vmRaw = BitVec.ofNat 32 vm → BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd → genLoop2Final e10 acceptBounds vr vp vm removed lrd true vrTz = (d, k) →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32WpL2 runCfg pl ctx tls x p ab 48 [.int .w64 0x00000000cccccccd#64, .int .w64 vrTzRaw, .int .w64 remRaw, .int .w64 vmTzRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 notAccRaw] := by
  intro vm; induction vm using Nat.strongRecOn with
  | ind vm ih =>
    intro vr vp removed lrd vrTz vrTzRaw remRaw vrRaw vmRaw lrdRaw hvr hvm hvmPos hvmDiv hlrd hVrTz hRem hVr hVm hLrd hRes
    rw [genLoop2Final_step (show ¬ (vm % 10 ≠ 0 ∨ vm = 0) by omega)] at hRes; step1_l2
    rw [hLrd, bv8_eq_zero_iff hlrd, hVr, hVrTz, div10_magic hvr, mul10_32_s4 (by omega), sub_mul10_32_s4 hvr, hVm, div10_magic hvm, hRem, bv32_trunc_ofNat64 (by omega)]; split
    · rename_i hDiv10; rw [ror32_1_ult_iff (by omega)] at hDiv10
      exact ih (vm / 10) (by omega) (vr / 10) (vp / 10) (removed + 1) (vr % 10) (vrTz && lrd == 0) _ _ _ _ _ (by omega) (by omega) (by omega) hDiv10 (by omega)
        (bv8_tz_and vrTzRaw vrTz (lrd == 0)) (bv32_rem_inc removed) (bv32_trunc_ofNat64 (by omega)) (bv32_trunc_ofNat64 (by omega)) (bv8_trunc_ofNat64 (by omega)) hRes
    · rename_i hNotDiv10; rw [ror32_1_ult_iff (by omega)] at hNotDiv10; rw [genLoop2Final_stop (Or.inl hNotDiv10)] at hRes
      exact fmt32_general_b49 (vmTz := true) (vrTz := vrTz && lrd == 0) (removed := removed + 1) (vr := vr / 10) (vm := vm / 10) (lrd := vr % 10) (by omega) (by omega) (by omega)
        (bv8_tz_and vrTzRaw vrTz (lrd == 0)) (bv32_rem_inc removed) hVmTz (bv32_trunc_ofNat64 (by omega)) (bv32_trunc_ofNat64 (by omega)) hE10 (bv8_trunc_ofNat64 (by omega)) hAcc hRes hOut

private theorem fmt32_general_b45 {vrTzRaw remRaw vmTzRaw vrRaw vmRaw e10Raw lrdRaw notAccRaw : BitVec 64} {vr vp vm removed lrd d : Nat} {e10 k : Int} {vrTz vmTz acceptBounds : Bool}
    (hvr : vr < 2 ^ 32) (hvm : vm < 2 ^ 32) (hlrd : lrd < 10) (hSane : vmTz = true → 1 ≤ vm) (hVrTz : BitVec.truncate 8 vrTzRaw = if vrTz then 1#8 else 0#8)
    (hRem : BitVec.truncate 32 remRaw = BitVec.ofNat 32 removed) (hVmTz : BitVec.truncate 8 vmTzRaw = if vmTz then 1#8 else 0#8) (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr)
    (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 vm) (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 e10) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd)
    (hAcc : ((BitVec.truncate 8 notAccRaw &&& 1#8) == 0#8) = acceptBounds) (hRes : genLoop2Final e10 acceptBounds vr vp vm removed lrd vmTz vrTz = (d, k)) (hOut : Fmt32OutSpec x ab sign buf d k) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 45 [.int .w64 vrTzRaw, .int .w64 remRaw, .int .w64 vmTzRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 notAccRaw] := by
  step1_l2; rw [hVm]; split
  · rename_i hNotDiv10; rw [show (0x19999999#32 : BitVec 32) = BitVec.ofNat 32 0x19999999 from rfl, ror32_1_ugt_iff hvm] at hNotDiv10
    rw [genLoop2Final_stop (Or.inl hNotDiv10)] at hRes; exact fmt32_general_b49 hvr hvm hlrd hVrTz hRem hVmTz hVr hVm hE10 hLrd hAcc hRes hOut
  · rename_i hDiv10; rw [show (0x19999999#32 : BitVec 32) = BitVec.ofNat 32 0x19999999 from rfl, ror32_1_ugt_iff hvm] at hDiv10
    have hDiv : vm % 10 = 0 := Decidable.not_not.mp hDiv10; step1_l2; split
    · rename_i hVmTzF; rw [hVmTz] at hVmTzF; cases vmTz
      · rw [genLoop2Final_false] at hRes; exact fmt32_general_b49 (vmTz := false) hvr hvm hlrd hVrTz hRem hVmTz hVr hVm hE10 hLrd hAcc hRes hOut
      · exfalso; simp at hVmTzF
    · rename_i hVmTzT; rw [hVmTz] at hVmTzT; cases vmTz
      · exfalso; simp at hVmTzT
      · step1_l2; exact fmt32_general_b48 hVmTz hE10 hAcc hOut vm vr vp removed lrd vrTz vrTzRaw remRaw vrRaw vmRaw lrdRaw hvr hvm (hSane rfl) hDiv hlrd hVrTz hRem hVr hVm hLrd hRes

set_option maxRecDepth 2048 in
private theorem fmt32_general_b44 {e10Raw notAccRaw : BitVec 64} {e10 k : Int} {d : Nat} {acceptBounds : Bool}
    (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 e10) (hAcc : ((BitVec.truncate 8 notAccRaw &&& 1#8) == 0#8) = acceptBounds) (hOut : Fmt32OutSpec x ab sign buf d k) :
    ∀ (vp' vr vp vm removed lrd : Nat) (vrTz vmTz : Bool) (vrTzRaw remRaw vmTzRaw vrRaw vmRaw lrdRaw : BitVec 64), vr < 2 ^ 32 → vp < 2 ^ 32 → vm < 2 ^ 32 → lrd < 10 →
      vp' = vp / 10 → vm / 10 < vp' → (vmTz = true → 1 ≤ vm) → BitVec.truncate 8 vrTzRaw = (if vrTz then 1#8 else 0#8) → BitVec.truncate 32 remRaw = BitVec.ofNat 32 removed →
      BitVec.truncate 8 vmTzRaw = (if vmTz then 1#8 else 0#8) → BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr → BitVec.truncate 32 vmRaw = BitVec.ofNat 32 vm →
      BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd → genLoop1Final e10 acceptBounds vr vp vm removed lrd vmTz vrTz = (d, k) →
      (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32WpL2 runCfg pl ctx tls x p ab 44 [.int .w64 (BitVec.ofNat 64 vp'), .int .w64 vrTzRaw, .int .w64 remRaw, .int .w64 vmTzRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 0x00000000cccccccd#64, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 (vm / 10)), .int .w64 notAccRaw] := by
  intro vp'; induction vp' using Nat.strongRecOn with
  | ind vp' ih =>
    intro vr vp vm removed lrd vrTz vmTz vrTzRaw remRaw vmTzRaw vrRaw vmRaw lrdRaw hvr hvp hvm hlrd hVp' hGt hSane hVrTz hRem hVmTz hVr hVm hLrd hRes
    rw [genLoop1Final_step (show ¬ vp / 10 ≤ vm / 10 by omega), ← hVp'] at hRes
    have hVmDivEq : (BitVec.ofNat 32 (10 * (vm / 10)) == BitVec.ofNat 32 vm) = decide (vm % 10 = 0) := by rw [bv32_eq_iff (by omega) hvm]; by_cases h : vm % 10 = 0 <;> simp [h] <;> omega
    have hSane' : (vmTz && vm % 10 == 0) = true → 1 ≤ vm / 10 := fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; have := hSane h.1; omega
    step1_l2
    rw [hVm, bv32_trunc_ofNat64 (by omega), bv64_zext32_ofNat32 (by omega), mul10_32_s4 (by omega), hVmDivEq, hVmTz, hLrd, bv8_eq_zero_iff hlrd, hVr, hVrTz,
      div10_magic hvr, mul10_32_s4 (by omega), sub_mul10_32_s4 hvr, hRem, div10_magic_trunc (by omega : vp' < 2 ^ 32), div10_magic64 (by omega : vm / 10 < 2 ^ 32),
      bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 (by omega)]; split
    · rename_i hNextGt; rw [bv32_ult_iff (by omega) (by omega), decide_eq_true_iff] at hNextGt
      exact ih (vp' / 10) (by omega) (vr / 10) vp' (vm / 10) (removed + 1) (vr % 10) (vrTz && lrd == 0) (vmTz && vm % 10 == 0) _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        rfl hNextGt hSane' (bv8_tz_and vrTzRaw vrTz (lrd == 0)) (bv32_rem_inc removed) (bv8_tz_and vmTzRaw vmTz (vm % 10 == 0)) (bv32_trunc_ofNat64 (by omega)) (bv32_trunc_ofNat64 (by omega)) (bv8_trunc_ofNat64 (by omega)) hRes
    · rename_i hNextLe; rw [bv32_ult_iff (by omega) (by omega), decide_eq_true_iff] at hNextLe; rw [genLoop1Final_stop (show vp' / 10 ≤ vm / 10 / 10 by omega)] at hRes
      exact fmt32_general_b45 (by omega) (by omega) (by omega) hSane' (bv8_tz_and vrTzRaw vrTz (lrd == 0)) (bv32_rem_inc removed)
        (bv8_tz_and vmTzRaw vmTz (vm % 10 == 0)) (bv32_trunc_ofNat64 (by omega)) (bv32_trunc_ofNat64 (by omega)) hE10 (bv8_trunc_ofNat64 (by omega)) hAcc hRes hOut

set_option maxRecDepth 2048 in
/-- Step 4 general branch (`B42`–`B49` -> `B50`) when `s.vmTz = true ∨ s.vrTz = true`. -/
theorem fmt32_general_b42 {vrTzRaw vmTzRaw vrRaw vmRaw e10Raw lrdRaw vpRaw notAccRaw : BitVec 64} {s : F2DStep3} {acceptBounds : Bool}
    (hTz : s.vmTz = true ∨ s.vrTz = true) (hSane : s.Sane) (hvr : s.vr < 2 ^ 32) (hvp : s.vp < 2 ^ 32) (hvm : s.vm < 2 ^ 32) (hlrd : s.lrd < 10)
    (hVrTz : BitVec.truncate 8 vrTzRaw = if s.vrTz then 1#8 else 0#8) (hVmTz : BitVec.truncate 8 vmTzRaw = if s.vmTz then 1#8 else 0#8)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 s.vr) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp) (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 s.vm)
    (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 s.e10) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 s.lrd) (hAcc : ((BitVec.truncate 8 notAccRaw &&& 1#8) == 0#8) = acceptBounds)
    (hOut : Fmt32OutSpec x ab sign buf (f2dStep4 s acceptBounds).1 (f2dStep4 s acceptBounds).2) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 42 [.int .w64 vrTzRaw, .int .w64 vmTzRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw, .int .w64 notAccRaw] := by
  have hOrTrue : (s.vmTz || s.vrTz) = true := by rcases hTz with h | h <;> simp [h]
  have hGf : genLoop1Final s.e10 acceptBounds s.vr s.vp s.vm 0 s.lrd s.vmTz s.vrTz = ((f2dStep4 s acceptBounds).1, (f2dStep4 s acceptBounds).2) := by simp only [f2dStep4, genLoop1Final, genLoop2Final, hOrTrue, ↓reduceIte]
  apply fmt32_wp_to_l2; step1_l2; rw [hVp, hVm, div10_magic hvp, div10_magic hvm, bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 (by omega)]; split
  · rename_i hLe; rw [bv32_ule_iff (by omega) (by omega), decide_eq_true_iff] at hLe; rw [genLoop1Final_stop hLe] at hGf
    exact fmt32_general_b45 hvr hvm hlrd hSane hVrTz rfl hVmTz hVr hVm hE10 hLrd hAcc hGf hOut
  · rename_i hGt; rw [bv32_ule_iff (by omega) (by omega), decide_eq_true_iff] at hGt; step1_l2
    exact fmt32_general_b44 hE10 hAcc hOut (s.vp / 10) s.vr s.vp s.vm 0 s.lrd s.vrTz s.vmTz vrTzRaw 0#64 vmTzRaw vrRaw vmRaw lrdRaw hvr hvp hvm hlrd rfl (by omega) hSane hVrTz rfl hVmTz hVr hVm hLrd hGf

end Step4Proofs

end

end CaseStudies.Ryu.X86.Format32
