/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format32.Common

import CaseStudies.Ryu.Proofs.X86.Format32.PrettyArith
import CaseStudies.Ryu.Proofs.Shared.Format32.Step3Arith
import CaseStudies.Ryu.Proofs.Shared.Format32.Step4Lemmas

/-!
# `format32` Step 3 Positive Exponent Branch (`e2 ≥ 0`)

Proves blocks `B3`–`B6`, `B14`–`B21`, `B26`–`B34`, bridging entry to `B3` (`e2 ≥ 0`)
into `Fmt32CommonCont` and `Fmt32GeneralCont`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format32

open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Program
open CaseStudies.Ryu.Generated.RyuX86Format32Certs
open CaseStudies.Ryu.Format32Pretty
open CaseStudies.Ryu.Format32Step4
open scoped X86.SepNotation

local macro "prog_finish_block" : tactic =>
  `(tactic| ((repeat (first | prog_pure_n 200 | prog_load | prog_store)); try (prog_term; prog_term)))

local macro "step1_l2" : tactic =>
  `(tactic| ((try dsimp only [fmt32WpL2, fmt32Arch]); prog_steps_block 1; prog_finish_block))

/-! ## `pow5Factor` & Per-Exponent Certificate (`e2 ≤ 102`) -/

private theorem evalAdc_wsub32 {a : Nat} (ha : a < 2 ^ 32) (c : Bool) : evalAdc .w32 (BitVec.ofNat 32 a) 0xffffffff#32 c = BitVec.ofNat 32 (wsub32 a (if !c then 1 else 0)) := by
  have hM1 : (0xffffffff#32 : BitVec 32) = -1#32 := by decide
  cases c
  · change BitVec.ofNat 32 a + 0xffffffff#32 + 0#32 = _; rw [hM1, BitVec.add_zero, ← BitVec.sub_eq_add_neg]; exact bv32_sub1_wsub32 ha
  · change BitVec.ofNat 32 a + 0xffffffff#32 + 1#32 = _; rw [hM1, ← BitVec.sub_eq_add_neg, BitVec.sub_add_cancel]; apply BitVec.eq_of_toNat_eq; simp only [wsub32, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; omega
private theorem inv5_ult_iff (v : Nat) (hv : v < 2 ^ 32) : (BitVec.ofNat 32 v * 0xcccccccd#32).ult 0x33333334#32 = decide (v % 5 = 0) := by
  rw [← f32_inv5_ule v hv, show (0xcccccccd#32 : BitVec 32) = 3435973837#32 from rfl]
  simp only [BitVec.ult, BitVec.ule, show (0x33333334#32 : BitVec 32).toNat = 858993460 by decide, show (858993459#32 : BitVec 32).toNat = 858993459 by decide]
  generalize (BitVec.ofNat 32 v * 3435973837#32).toNat = k; by_cases h : k ≤ 858993459 <;> simp only [h, decide_true, decide_false, show k < 858993460 ↔ k ≤ 858993459 by omega]
private theorem inv5_ugt_iff (v : Nat) (hv : v < 2 ^ 32) : (0x33333333#32 : BitVec 32).ult (BitVec.ofNat 32 v * 0xcccccccd#32) = decide (v % 5 ≠ 0) := by
  have h := f32_inv5_ule v hv; simp only [BitVec.ult, BitVec.ule] at h ⊢
  generalize (BitVec.ofNat 32 v * 0xcccccccd#32).toNat = k at h ⊢; generalize (0x33333333#32 : BitVec 32).toNat = c at h ⊢
  by_cases hle : k ≤ c
  · simp only [of_decide_eq_true (by simpa [hle] using h.symm), ne_eq, not_true_eq_false, decide_false, show ¬ c < k by omega]
  · simp only [show v % 5 ≠ 0 from fun hc => by simp [hle, hc] at h, ne_eq, not_false_eq_true, decide_true, show c < k by omega]
private theorem zext_trunc32_insertBits_low8_mod64 (x : BitVec 64) (b : BitVec 8) : (BitVec.zeroExtend 64 (BitVec.truncate 32 (bvInsertBits 0 8 x (BitVec.zeroExtend 64 b)))).toNat % 64 = b.toNat % 64 := by
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  have hlt : (bvInsertBits 0 8 x (BitVec.zeroExtend 64 b)).toNat % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_mod_of_dvd _ ⟨2 ^ 26, by omega⟩]; exact insertBits_low8_mod64 x b
private theorem trunc_w8_insertBits_bool (x : BitVec 64) (b : Bool) : BitVec.truncate 8 (bvInsertBits 0 8 x (if b = true then 1#64 else 0#64)) = if b then 1#8 else 0#8 := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact trunc_w8_insertBits_low8 x 0#8
  · exact trunc_w8_insertBits_low8 x 1#8
private theorem bv8_and_self_ne_zero (b : Bool) : (((if b then 1#8 else 0#8) &&& (if b then 1#8 else 0#8)) != 0#8) = b := by cases b <;> decide
private theorem bv8_and_self_eq_zero (b : Bool) : (((if b then 1#8 else 0#8) &&& (if b then 1#8 else 0#8)) == 0#8) = !b := by cases b <;> decide
private def pow5Factor : Nat → Nat | 0 => 0 | n + 1 => if (n + 1) % 5 = 0 then 1 + pow5Factor ((n + 1) / 5) else 0
private theorem pow5Factor_step {v : Nat} (hv : 1 ≤ v) (h5 : v % 5 = 0) : pow5Factor v = 1 + pow5Factor (v / 5) := by cases v with | zero => omega | succ _ => simp [pow5Factor, h5]
private theorem pow5Factor_zero {v : Nat} (h5 : v % 5 ≠ 0) : pow5Factor v = 0 := by cases v with | zero => simp [pow5Factor] | succ _ => simp [pow5Factor, h5]
private theorem pow5Factor_le (v : Nat) : pow5Factor v ≤ v := by
  induction v using Nat.strongRecOn with | ind v ih => cases v with | zero => simp [pow5Factor] | succ n =>
    by_cases h5 : (n + 1) % 5 = 0
    · rw [pow5Factor_step (by omega) h5]; have := ih ((n + 1) / 5) (by omega); omega
    · rw [pow5Factor_zero h5]; omega
private theorem pow5Factor_ge_iff (p : Nat) : ∀ {v : Nat}, 1 ≤ v → decide (p ≤ pow5Factor v) = multipleOfPowerOf5 v p := by
  induction p with
  | zero => intro v _; simp [multipleOfPowerOf5, Nat.mod_one]
  | succ p ih =>
    intro v hv; by_cases h5 : v % 5 = 0
    · rw [pow5Factor_step hv h5]; have hsub := ih (show 1 ≤ v / 5 by omega); simp only [multipleOfPowerOf5] at hsub ⊢
      have hmod : v % (5 ^ (p + 1)) = 0 ↔ (v / 5) % 5 ^ p = 0 := by
        rw [Nat.pow_succ, Nat.mul_comm]; conv => lhs; rw [show v = 5 * (v / 5) by omega]
        rw [Nat.mul_mod_mul_left]; exact ⟨fun h => (Nat.mul_eq_zero.mp h).resolve_left (by omega), fun h => by simp [h]⟩
      by_cases hp : p ≤ pow5Factor (v / 5)
      · simp only [hp, decide_true] at hsub; simp only [show p + 1 ≤ 1 + pow5Factor (v / 5) by omega, decide_true, hmod.mpr (beq_iff_eq.mp hsub.symm), beq_self_eq_true]
      · simp only [hp, decide_false] at hsub; simp only [show ¬ (p + 1 ≤ 1 + pow5Factor (v / 5)) by omega, decide_false, beq_false_of_ne (fun hc => ne_of_beq_false hsub.symm (hmod.mp hc))]
    · rw [pow5Factor_zero h5]
      have hnd : v % 5 ^ (p + 1) ≠ 0 := fun hc => by rw [Nat.pow_succ, Nat.mul_comm] at hc; exact h5 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right 5 (5 ^ p)) (Nat.dvd_of_mod_eq_zero hc)))
      simp only [multipleOfPowerOf5, show ¬ (p + 1 ≤ 0) by omega, decide_false, beq_false_of_ne hnd]
private theorem bv8_xor32_toNat {k : Nat} (h1 : 32 ≤ k) (h2 : k < 64) : (BitVec.ofNat 8 k ^^^ 0x20#8).toNat = k - 32 := (by decide : ∀ n < 64, 32 ≤ n → (BitVec.ofNat 8 n ^^^ 0x20#8).toNat = n - 32) k h2 h1
private theorem mod64_collapse (a b c : Nat) : ((a + b % 2 ^ 32) % 2 ^ 32 % 2 ^ 8 + c) % 2 ^ 8 % 64 = (a + b + c) % 64 := by
  simp only [Nat.mod_mod_of_dvd _ (⟨4, by decide⟩ : 64 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (⟨2 ^ 26, by decide⟩ : 64 ∣ 2 ^ 32), Nat.add_mod, Nat.mod_mod]
private theorem x86_pos_p5 {k : Nat} (hk : k ≤ 31) : ((BitVec.ofNat 32 k * 0x0012934f#32) >>> 19).toNat = pow5bits k - 1 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x0012934f < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k * 0x0012934f < 2 ^ 32)]; unfold pow5bits; omega
private theorem x86_pos_q {e2 : Nat} (he2 : e2 ≤ 102) : (BitVec.ofNat 32 e2 * 0x00013441#32) >>> 18 = BitVec.ofNat 32 (log10Pow2 e2) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e2 < 2 ^ 32), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x00013441 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : e2 * 0x00013441 < 2 ^ 32), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold log10Pow2; omega : log10Pow2 e2 < 2 ^ 32)]; unfold log10Pow2; omega
private theorem x86_pos_sh0 {e2 : Nat} (he2 : e2 ≤ 102) (hqLe : log10Pow2 e2 ≤ 31) (hiLo : 32 ≤ f32PosI e2) (hiHi : f32PosI e2 < 64) :
    (((BitVec.truncate 8 (((BitVec.ofNat 32 (log10Pow2 e2) * 0x0012934f#32) >>> 19) + (BitVec.ofNat 32 (log10Pow2 e2) - BitVec.ofNat 32 e2)) + 0x3d#8) &&& 0x3f#8) ^^^ 0x20#8).toNat % 64 = f32PosI e2 - 32 := by
  have hAnd : (BitVec.truncate 8 (((BitVec.ofNat 32 (log10Pow2 e2) * 0x0012934f#32) >>> 19) + (BitVec.ofNat 32 (log10Pow2 e2) - BitVec.ofNat 32 e2)) + 0x3d#8) &&& 0x3f#8 = BitVec.ofNat 8 (f32PosI e2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x3f#8 : BitVec 8).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, x86_pos_p5 hqLe, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e2 < 2 ^ 32), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : log10Pow2 e2 < 2 ^ 32), show (0x3d#8 : BitVec 8).toNat = 61 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : f32PosI e2 < 2 ^ 8), show (2 ^ 6 : Nat) = 64 from rfl, mod64_collapse]
    have h1 : 1 ≤ pow5bits (log10Pow2 e2) := by unfold pow5bits; omega
    dsimp only [f32PosI] at hiLo hiHi ⊢; rw [show pow5bits (log10Pow2 e2) - 1 + (2 ^ 32 - e2 + log10Pow2 e2) + 61 = (61 + pow5bits (log10Pow2 e2) - 1 + log10Pow2 e2 - e2) + 64 * 2 ^ 26 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hAnd, bv8_xor32_toNat hiLo hiHi, Nat.mod_eq_of_lt (by omega)]
private theorem x86_pos_sh1 {e2 : Nat} (he2 : e2 ≤ 102) (hqLe : log10Pow2 e2 ≤ 31) (hi1Lo : 32 ≤ f32PosI1 e2) (hi1Hi : f32PosI1 e2 < 64) :
    (BitVec.truncate 8 ((BitVec.ofNat 32 (log10Pow2 e2) - BitVec.ofNat 32 e2) + ((BitVec.ofNat 32 (log10Pow2 e2 - 1) * 0x0012934f#32) >>> 19)) + 0x1c#8).toNat % 64 = f32PosI1 e2 - 32 := by
  rw [BitVec.toNat_add, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e2 < 2 ^ 32), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : log10Pow2 e2 < 2 ^ 32), x86_pos_p5 (by omega : log10Pow2 e2 - 1 ≤ 31), show (0x1c#8 : BitVec 8).toNat = 28 from rfl, Nat.add_comm ((2 ^ 32 - e2 + log10Pow2 e2) % 2 ^ 32), mod64_collapse]
  have h1 : 1 ≤ pow5bits (log10Pow2 e2 - 1) := by unfold pow5bits; omega
  dsimp only [f32PosI1] at hi1Lo hi1Hi ⊢; rw [show pow5bits (log10Pow2 e2 - 1) - 1 + (2 ^ 32 - e2 + log10Pow2 e2) + 28 = (61 + pow5bits (log10Pow2 e2 - 1) - 1 + log10Pow2 e2 - 1 - e2 - 32) + 64 * 2 ^ 26 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
private theorem x86PosCert_spec {e2 : Nat} (he2 : e2 ≤ 102) :
    let q := log10Pow2 e2; let w := BitVec.ofNat 32 e2; let qe := BitVec.ofNat 32 q - w
    let sh0 := ((BitVec.truncate 8 (((BitVec.ofNat 32 q * 0x0012934f#32) >>> 19) + qe) + 0x3d#8) &&& 0x3f#8) ^^^ 0x20#8
    let sh1 := BitVec.truncate 8 (qe + ((BitVec.ofNat 32 (q - 1) * 0x0012934f#32) >>> 19)) + 0x1c#8
    (w * 0x00013441#32) >>> 18 = BitVec.ofNat 32 q ∧ sh0.toNat % 64 = f32PosI e2 - 32 ∧ (q ≠ 0 → sh1.toNat % 64 = f32PosI1 e2 - 32) := by
  obtain ⟨hqLe, hiLo, hiHi, _, _, _, _, hI1⟩ := f32PosCert_spec he2; exact ⟨x86_pos_q he2, x86_pos_sh0 he2 hqLe hiLo hiHi, fun hqNe => x86_pos_sh1 he2 hqLe (hI1 hqNe).1 (hI1 hqNe).2.1⟩
private theorem bv64_cnt_inc {cnt : Nat} (h : cnt + 1 < 2 ^ 32) : BitVec.zeroExtend 64 (BitVec.ofNat 32 cnt + 1#32) = BitVec.ofNat 64 (cnt + 1) := by rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add, bv64_zext32_ofNat32 h]
private theorem pow5Inv_plus1_toNat {n : Nat} (hLt : n + 1 < 2 ^ 64) : (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.mod_eq_of_lt hLt]
private theorem pos_s_bounds {vr vp vm q lrd m2 mmShift : Nat} (hvr : vr < 2 ^ 32) (hvp : vp < 2 ^ 32) (hvm : vm < 2 ^ 32) {s : F2DStep3}
    (hS : s = if 4 * m2 % 5 = 0 then ⟨vr, vp, vm, q, false, multipleOfPowerOf5 (4 * m2) q, lrd⟩ else if (m2 % 2 == 0) then ⟨vr, vp, vm, q, multipleOfPowerOf5 (4 * m2 - 1 - mmShift) q, false, lrd⟩ else ⟨vr, wsub32 vp (if multipleOfPowerOf5 (4 * m2 + 2) q then 1 else 0), vm, q, false, false, lrd⟩) :
    s.vr < 2 ^ 32 ∧ s.vp < 2 ^ 32 ∧ s.vm < 2 ^ 32 := by
  rw [hS]; split
  · exact ⟨hvr, hvp, hvm⟩
  · split
    · exact ⟨hvr, hvp, hvm⟩
    · exact ⟨hvr, by unfold wsub32; exact Nat.mod_lt _ (by omega), hvm⟩

/-! ## Block Proofs (`B34` down to `B3`) -/

private structure S3Base (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (tls : Option (BitVec 64)) (x : BitVec 32) (p : BitVec 64) (ab : AllocaId → BitVec 64)
    (s1 s2 : BitVec 64) (sign : Bool) (buf : List (BitVec 8)) (vrRaw vmRaw lrdRaw : BitVec 64) (s : F2DStep3) (acc : Bool) : Prop where
  sane : s.Sane
  vrLt : s.vr < 2 ^ 32
  vpLt : s.vp < 2 ^ 32
  vmLt : s.vm < 2 ^ 32
  lrdLt : s.lrd < 10
  hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 s.vr
  hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 s.vm
  hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 s.lrd
  hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab s1 s2 sign buf s
  hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab s1 s2 sign buf s acc

local macro "step_pow5_loop" mv:ident " => " exitTac:tactic : tactic =>
  `(tactic| (intro v; induction v using Nat.strongRecOn with | ind v ih =>
      intro cnt hv1 hv hv5 hInv; have hStep := pow5Factor_step hv1 hv5; have hCntLt : cnt + 1 < 2 ^ 32 := by have := pow5Factor_le $mv; omega
      step1_l2; rw [bv32_trunc_ofNat64 hv, div5_magic hv, bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 (by omega), inv5_ult_iff (v / 5) (by omega), bv64_cnt_inc hCntLt]; split
      · rename_i h5; exact ih (v / 5) (by omega) (cnt + 1) (by omega) (by omega) (of_decide_eq_true h5) (by omega)
      · rename_i hN5; have hZ : pow5Factor (v / 5) = 0 := pow5Factor_zero (fun hc => by simp [hc] at hN5); rw [show cnt + 1 = pow5Factor $mv by rw [hZ] at hStep; omega]; $exitTac))

section Step3PosProofs

variable {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
  {tls : Option (BitVec 64)} {x : BitVec 32} {p : BitVec 64} {ab : AllocaId → BitVec 64}
  {s1 s2 : BitVec 64} {buf : List (BitVec 8)} {sign : Bool}

private theorem fmt32_b34 {vrTzRaw vmTzRaw vrRaw vmRaw e10Raw lrdRaw vpRaw notAccRaw : BitVec 64} {s : F2DStep3} {acc : Bool}
    (hVmTzF : s.vmTz = false) (hs : S3Base runCfg pl ctx tls x p ab s1 s2 sign buf vrRaw vmRaw lrdRaw s acc) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp)
    (hVrTz : BitVec.truncate 8 vrTzRaw = if s.vrTz then 1#8 else 0#8) (hVmTz : BitVec.truncate 8 vmTzRaw = 0#8)
    (hE10 : BitVec.truncate 32 e10Raw = BitVec.ofInt 32 s.e10) (hAcc : ((BitVec.truncate 8 notAccRaw &&& 1#8) == 0#8) = acc) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 34 [.int .w64 vrTzRaw, .int .w64 vmTzRaw, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 e10Raw, .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw, .int .w64 notAccRaw] := by
  step1_l2; rw [hVrTz, bv8_and_self_ne_zero]; split
  · rename_i hT; exact fmt32_wp_from_l2 (hs.hGeneral (Or.inr hT) hs.sane hs.vrLt hs.vpLt hs.vmLt hs.lrdLt hVrTz (by rw [hVmTzF]; exact hVmTz) hs.hVr hVp hs.hVm hE10 hs.hLrd hAcc)
  · rename_i hF; exact fmt32_wp_from_l2 (hs.hCommon ⟨hVmTzF, by cases h : s.vrTz <;> simp_all⟩ hs.vrLt hs.vpLt hs.vmLt hs.lrdLt hs.hVr hVp hs.hVm hE10 hs.hLrd)

private theorem fmt32_b28 {vrRaw vmRaw lrdRaw vpRaw magic : BitVec 64} {q mv m2 : Nat} {s : F2DStep3} (hq : q ≤ 31) (hmv1 : 1 ≤ mv) (hmv : mv < 2 ^ 32)
    (hS : s = ⟨s.vr, s.vp, s.vm, (q : Int), false, multipleOfPowerOf5 mv q, s.lrd⟩) (hs : S3Base runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf vrRaw vmRaw lrdRaw s (m2 % 2 == 0)) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 28 [.int .w64 (BitVec.ofNat 64 (pow5Factor mv)), .int .w64 magic, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 q), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw] := by
  step1_l2; refine wp_load_spill1 (by rfl) ?_; dsimp only [fmt32Arch]; prog_finish_block
  have hCntLt : pow5Factor mv < 2 ^ 32 := Nat.lt_of_le_of_lt (pow5Factor_le mv) hmv
  rw [bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 hCntLt, bv32_ule_iff (by omega) hCntLt, pow5Factor_ge_iff q hmv1]
  exact fmt32_b34 (by rw [hS]) hs hVp (by rw [hS]; exact trunc_w8_insertBits_bool magic _) rfl (by rw [bv32_trunc_ofNat64 (by omega), bv32_ofNat_eq_ofInt, hS]) (bv8_m2_even m2)

private theorem fmt32_b27 {vrRaw vmRaw lrdRaw vpRaw : BitVec 64} {q mv m2 : Nat} {s : F2DStep3} (hq : q ≤ 31) (hmv1 : 1 ≤ mv) (hmv : mv < 2 ^ 32)
    (hS : s = ⟨s.vr, s.vp, s.vm, (q : Int), false, multipleOfPowerOf5 mv q, s.lrd⟩) (hs : S3Base runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf vrRaw vmRaw lrdRaw s (m2 % 2 == 0)) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp) :
    ∀ (v cnt : Nat), 1 ≤ v → v < 2 ^ 32 → v % 5 = 0 → cnt + pow5Factor v = pow5Factor mv →
      (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32WpL2 runCfg pl ctx tls x p ab 27 [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 0x00000000cccccccd#64, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 q), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 v)] := by
  step_pow5_loop mv => exact fmt32_b28 hq hmv1 hmv hS hs hVp

private theorem fmt32_b20 {junk vrRaw vmRaw lrdRaw vpRaw : BitVec 64} {q mm m2 : Nat} {s : F2DStep3} (hq : q ≤ 31) (hmm1 : 1 ≤ mm) (hmm : mm < 2 ^ 32)
    (hS : s = ⟨s.vr, s.vp, s.vm, (q : Int), multipleOfPowerOf5 mm q, false, s.lrd⟩) (hs : S3Base runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf vrRaw vmRaw lrdRaw s (m2 % 2 == 0)) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 20 [.int .w64 (BitVec.ofNat 64 (pow5Factor mm)), .int .w64 junk, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 q), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 m2)] := by
  step1_l2; have hCntLt : pow5Factor mm < 2 ^ 32 := Nat.lt_of_le_of_lt (pow5Factor_le mm) hmm
  rw [bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 hCntLt, bv32_ule_iff (by omega) hCntLt, pow5Factor_ge_iff q hmm1]
  have hVmTz : BitVec.truncate 8 (bvInsertBits 0 8 junk (if multipleOfPowerOf5 mm q = true then 1#64 else 0#64)) = if s.vmTz then 1#8 else 0#8 := by rw [hS]; exact trunc_w8_insertBits_bool junk _
  rw [show BitVec.truncate 8 (if multipleOfPowerOf5 mm q = true then 1#64 else 0#64) = if s.vmTz then 1#8 else 0#8 by rw [hS]; dsimp only; cases multipleOfPowerOf5 mm q <;> rfl, bv8_and_self_eq_zero]; split
  · rename_i hVmF; have hF : s.vmTz = false := by cases h : s.vmTz <;> simp [h] at hVmF ⊢
    exact fmt32_b34 hF hs hVp (by rw [hS]; rfl) (by rw [hVmTz, hF]; rfl) (by rw [bv32_trunc_ofNat64 (by omega), bv32_ofNat_eq_ofInt, hS]) (bv8_m2_even m2)
  · rename_i hVmT; step1_l2
    exact fmt32_wp_from_l2 (hs.hGeneral (Or.inl (by cases h : s.vmTz <;> simp [h] at hVmT ⊢)) hs.sane hs.vrLt hs.vpLt hs.vmLt hs.lrdLt (by rw [hS]; rfl) hVmTz hs.hVr hVp hs.hVm (by rw [bv32_trunc_ofNat64 (by omega), bv32_ofNat_eq_ofInt, hS]) hs.hLrd (bv8_m2_even m2))

private theorem fmt32_b19 {junk vrRaw vmRaw lrdRaw vpRaw : BitVec 64} {q mm m2 : Nat} {s : F2DStep3} (hq : q ≤ 31) (hmm1 : 1 ≤ mm) (hmm : mm < 2 ^ 32)
    (hS : s = ⟨s.vr, s.vp, s.vm, (q : Int), multipleOfPowerOf5 mm q, false, s.lrd⟩) (hs : S3Base runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf vrRaw vmRaw lrdRaw s (m2 % 2 == 0)) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp) :
    ∀ (v cnt : Nat), 1 ≤ v → v < 2 ^ 32 → v % 5 = 0 → cnt + pow5Factor v = pow5Factor mm →
      (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32WpL2 runCfg pl ctx tls x p ab 19 [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 0x00000000cccccccd#64, .int .w64 junk, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 v), .int .w64 (BitVec.ofNat 64 q), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 m2)] := by
  step_pow5_loop mm => exact fmt32_b20 hq hmm1 hmm hS hs hVp

private theorem fmt32_b33 {vrRaw vmRaw lrdRaw vpRaw : BitVec 64} {q mp m2 vp : Nat} {s : F2DStep3} (hq : q ≤ 31) (hmp1 : 1 ≤ mp) (hmp : mp < 2 ^ 32) (hvp0 : vp < 2 ^ 32)
    (hS : s = ⟨s.vr, wsub32 vp (if multipleOfPowerOf5 mp q then 1 else 0), s.vm, (q : Int), false, false, s.lrd⟩) (hs : S3Base runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf vrRaw vmRaw lrdRaw s (m2 % 2 == 0)) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 vp) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 33 [.int .w64 (BitVec.ofNat 64 (pow5Factor mp)), .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 q), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 m2)] := by
  step1_l2; have hCntLt : pow5Factor mp < 2 ^ 32 := Nat.lt_of_le_of_lt (pow5Factor_le mp) hmp
  rw [bv32_trunc_ofNat64 hCntLt, bv32_trunc_ofNat64 (by omega), bv32_ult_iff hCntLt (by omega), hVp, evalAdc_wsub32 hvp0,
    show (!decide (pow5Factor mp < q)) = multipleOfPowerOf5 mp q by rw [← pow5Factor_ge_iff q hmp1]; by_cases h : q ≤ pow5Factor mp <;> simp [h] <;> omega]
  have hVp' : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (wsub32 vp (if multipleOfPowerOf5 mp q then 1 else 0)))) = BitVec.ofNat 32 s.vp := by
    have hlt : wsub32 vp (if multipleOfPowerOf5 mp q then 1 else 0) < 2 ^ 32 := by unfold wsub32; exact Nat.mod_lt _ (by omega)
    rw [bv64_zext32_ofNat32 hlt, bv32_trunc_ofNat64 hlt, hS]
  exact fmt32_b34 (by rw [hS]) hs hVp' (by rw [hS]; rfl) rfl (by rw [bv32_trunc_ofNat64 (by omega), bv32_ofNat_eq_ofInt, hS]) (bv8_m2_even m2)

private theorem fmt32_b32 {vrRaw vmRaw lrdRaw vpRaw : BitVec 64} {q mp m2 vp : Nat} {s : F2DStep3} (hq : q ≤ 31) (hmp1 : 1 ≤ mp) (hmp : mp < 2 ^ 32) (hvp0 : vp < 2 ^ 32)
    (hS : s = ⟨s.vr, wsub32 vp (if multipleOfPowerOf5 mp q then 1 else 0), s.vm, (q : Int), false, false, s.lrd⟩) (hs : S3Base runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf vrRaw vmRaw lrdRaw s (m2 % 2 == 0)) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 vp) :
    ∀ (v cnt : Nat), 1 ≤ v → v < 2 ^ 32 → v % 5 = 0 → cnt + pow5Factor v = pow5Factor mp →
      (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
        fmt32WpL2 runCfg pl ctx tls x p ab 32 [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 0x00000000cccccccd#64, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 q), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 v), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 m2)] := by
  step_pow5_loop mp => exact fmt32_b33 hq hmp1 hmp hvp0 hS hs hVp

private theorem fmt32_b15 {junk vrRaw vmRaw lrdRaw vpRaw : BitVec 64} {q m2 mmShift vr vp vm lrd : Nat} {s : F2DStep3}
    (hq : q ≤ 9) (hm2_1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hmmShift : mmShift ≤ 1) (hvr0 : vr < 2 ^ 32) (hvp0 : vp < 2 ^ 32) (hvm0 : vm < 2 ^ 32) (hlrd0 : lrd < 10)
    (hS : s = if 4 * m2 % 5 = 0 then ⟨vr, vp, vm, q, false, multipleOfPowerOf5 (4 * m2) q, lrd⟩
              else if (m2 % 2 == 0) then ⟨vr, vp, vm, q, multipleOfPowerOf5 (4 * m2 - 1 - mmShift) q, false, lrd⟩
              else ⟨vr, wsub32 vp (if multipleOfPowerOf5 (4 * m2 + 2) q then 1 else 0), vm, q, false, false, lrd⟩)
    (hSane : s.Sane) (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 vr) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 vp)
    (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 vm) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd)
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf s)
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf s (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 15 [.int .w64 junk, .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 (4 * m2 - 1 - mmShift)), .int .w64 (BitVec.ofNat 64 q), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 (BitVec.ofNat 64 (4 * m2 + 2)), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 (4 * m2))] := by
  obtain ⟨hvr, hvp, hvm⟩ := pos_s_bounds hvr0 hvp0 hvm0 hS
  have mkB : s.vr = vr → s.vm = vm → s.lrd = lrd → S3Base runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) s2 sign buf vrRaw vmRaw lrdRaw s (m2 % 2 == 0) :=
    fun h1 h2 h3 => ⟨hSane, hvr, hvp, hvm, h3 ▸ hlrd0, h1 ▸ hVr, h2 ▸ hVm, h3 ▸ hLrd, hCommon, hGeneral⟩
  step1_l2; rw [bv32_trunc_ofNat64 (by omega), f32_inv5_ule (4 * m2) (by omega)]; split
  · rename_i hMv5; have hMv5' := of_decide_eq_true hMv5
    have hS1 : s = ⟨vr, vp, vm, q, false, multipleOfPowerOf5 (4 * m2) q, lrd⟩ := by rw [hS]; simp [hMv5']
    step1_l2; exact fmt32_b27 (mv := 4 * m2) (by omega) (by omega) (by omega) (by rw [hS1]) (mkB (by rw [hS1]) (by rw [hS1]) (by rw [hS1])) (by rw [hS1]; exact hVp) (4 * m2) 0 (by omega) (by omega) hMv5' (by omega)
  · rename_i hMvNot5; have hMvNot5' : 4 * m2 % 5 ≠ 0 := fun hc => by simp [hc] at hMvNot5
    wp_erased_enter_l2; prog_finish_block; refine wp_load_spill1 (by rfl) ?_; dsimp only [fmt32Arch]; prog_finish_block; rw [bv8_m2_odd m2]; split
    · rename_i hOdd
      have hS1 : s = ⟨vr, wsub32 vp (if multipleOfPowerOf5 (4 * m2 + 2) q then 1 else 0), vm, q, false, false, lrd⟩ := by rw [hS]; simp [hMvNot5', show (m2 % 2 == 0) = false by cases h : (m2 % 2 == 0) <;> simp_all]
      have hs := mkB (by rw [hS1]) (by rw [hS1]) (by rw [hS1])
      step1_l2; rw [bv32_trunc_ofNat64 (by omega), inv5_ugt_iff (4 * m2 + 2) (by omega)]; split
      · rename_i hN5; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (pow5Factor (4 * m2 + 2)) by rw [pow5Factor_zero (of_decide_eq_true hN5)]]
        exact fmt32_b33 (mp := 4 * m2 + 2) (by omega) (by omega) (by omega) hvp0 (by rw [hS1]) hs hVp
      · rename_i h5; step1_l2; exact fmt32_b32 (mp := 4 * m2 + 2) (by omega) (by omega) (by omega) hvp0 (by rw [hS1]) hs hVp (4 * m2 + 2) 0 (by omega) (by omega) (Decidable.byContradiction fun hc => by simp [hc] at h5) (by omega)
    · rename_i hEven
      have hS1 : s = ⟨vr, vp, vm, q, multipleOfPowerOf5 (4 * m2 - 1 - mmShift) q, false, lrd⟩ := by rw [hS]; simp [hMvNot5', show (m2 % 2 == 0) = true by cases h : (m2 % 2 == 0) <;> simp_all]
      have hs := mkB (by rw [hS1]) (by rw [hS1]) (by rw [hS1])
      step1_l2; rw [bv32_trunc_ofNat64 (by omega), inv5_ugt_iff (4 * m2 - 1 - mmShift) (by omega)]; split
      · rename_i hN5; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (pow5Factor (4 * m2 - 1 - mmShift)) by rw [pow5Factor_zero (of_decide_eq_true hN5)]]
        exact fmt32_b20 (mm := 4 * m2 - 1 - mmShift) (by omega) (by omega) (by omega) (by rw [hS1]) hs (by rw [hS1]; exact hVp)
      · rename_i h5; step1_l2; exact fmt32_b19 (mm := 4 * m2 - 1 - mmShift) (by omega) (by omega) (by omega) (by rw [hS1]) hs (by rw [hS1]; exact hVp) (4 * m2 - 1 - mmShift) 0 (by omega) (by omega) (Decidable.byContradiction fun hc => by simp [hc] at h5) (by omega)

private theorem fmt32_pos_common {vrRaw vmRaw vpRaw lrdRaw : BitVec 64} {q lrd : Nat} {s : F2DStep3}
    (hq : q ≤ 31) (hlrd : lrd < 10)
    (hS : s = ⟨s.vr, s.vp, s.vm, q, false, false, lrd⟩)
    (hvr : s.vr < 2 ^ 32) (hvp : s.vp < 2 ^ 32) (hvm : s.vm < 2 ^ 32)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 s.vr) (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 s.vp)
    (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 s.vm) (hLrd : BitVec.truncate 8 lrdRaw = BitVec.ofNat 8 lrd)
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab s1 s2 sign buf s) :
    (fmt32RoTables pl ∗ fmt32Spill ab s1 s2 ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 35 [.int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 q), .int .w64 lrdRaw, .int .w64 (BitVec.ofNat 64 sign.toNat), .int .w64 vpRaw] :=
  fmt32_wp_from_l2 (hCommon (by rw [hS]; exact ⟨rfl, rfl⟩) hvr hvp hvm (by rw [hS]; exact hlrd)
    hVr hVp hVm (by rw [bv32_trunc_ofNat64 (by omega), bv32_ofNat_eq_ofInt, hS]) (by rw [hS]; exact hLrd))

private theorem fmt32_b5 {junk vrRaw vmRaw vpRaw : BitVec 64} {e2 m2 mmShift : Nat}
    (he2 : e2 ≤ 102) (hm2_1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hmmShift : mmShift ≤ 1)
    (hLrd0 : ¬ (log10Pow2 e2 ≠ 0 ∧
      wsub32 (mulPow5InvDivPow2 (4 * m2 + 2) (log10Pow2 e2) (f32PosI e2)) 1 / 10 ≤ mulPow5InvDivPow2 (4 * m2 - 1 - mmShift) (log10Pow2 e2) (f32PosI e2) / 10))
    (hSane : (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)).Sane)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2) (log10Pow2 e2) (f32PosI e2)))
    (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2 + 2) (log10Pow2 e2) (f32PosI e2)))
    (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2 - 1 - mmShift) (log10Pow2 e2) (f32PosI e2)))
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)))
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 5 [.int .w64 junk, .int .w64 (BitVec.ofNat 64 e2), .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw,
        .int .w64 (BitVec.ofNat 64 (4 * m2 - 1 - mmShift)), .int .w64 (BitVec.ofNat 64 (log10Pow2 e2)), .int .w64 (BitVec.ofNat 64 (4 * m2 + 2)), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 (4 * m2))] := by
  obtain ⟨hqLe, _, _, _, _, _, hQ9, _⟩ := f32PosCert_spec he2; let s := f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)
  step1_l2; refine wp_load_spill2 (by rfl) ?_; dsimp only [fmt32Arch]; prog_finish_block
  rw [bv32_trunc_ofNat64 (by omega), show (0x00000022#32 : BitVec 32) = BitVec.ofNat 32 34 from rfl, bv32_ult_iff (by omega) (by omega)]; split
  · rename_i hLt; have hq9 := hQ9.mp (of_decide_eq_true hLt)
    exact fmt32_b15 (lrd := 0) (s := s) hq9 hm2_1 hm2 hmmShift (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (by omega)
      (by dsimp only [f32PosI] at hLrd0; simp only [s, f2dStep3Pos, f32PosI, hLrd0, hq9, ↓reduceIte]; rfl) hSane hVr hVp hVm rfl hCommon hGeneral
  · rename_i hGe; have hqGt9 : ¬ log10Pow2 e2 ≤ 9 := fun h => by have := hQ9.mpr h; simp [this] at hGe
    have hS1 : s = ⟨mulPow5InvDivPow2 (4 * m2) (log10Pow2 e2) (f32PosI e2), mulPow5InvDivPow2 (4 * m2 + 2) (log10Pow2 e2) (f32PosI e2),
        mulPow5InvDivPow2 (4 * m2 - 1 - mmShift) (log10Pow2 e2) (f32PosI e2), log10Pow2 e2, false, false, 0⟩ := by
      dsimp only [f32PosI] at hLrd0; simp only [s, f2dStep3Pos, f32PosI, hLrd0, hqGt9, ↓reduceIte]
    step1_l2; exact fmt32_pos_common (s := s) hqLe (by decide) (by rw [hS1]; rfl) (by rw [hS1]; exact mulShift32_lt _ _ _) (by rw [hS1]; exact mulShift32_lt _ _ _)
      (by rw [hS1]; exact mulShift32_lt _ _ _) (by rw [hS1]; exact hVr) (by rw [hS1]; exact hVp) (by rw [hS1]; exact hVm) rfl hCommon

private theorem fmt32_b14 {vrRaw vmRaw vpRaw : BitVec 64} {e2 m2 mmShift : Nat}
    (he2 : e2 ≤ 102) (hm2_1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hmmShift : mmShift ≤ 1) (hqNe : log10Pow2 e2 ≠ 0)
    (hLrdCond : wsub32 (mulPow5InvDivPow2 (4 * m2 + 2) (log10Pow2 e2) (f32PosI e2)) 1 / 10 ≤ mulPow5InvDivPow2 (4 * m2 - 1 - mmShift) (log10Pow2 e2) (f32PosI e2) / 10)
    (hSane : (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)).Sane)
    (hVr : BitVec.truncate 32 vrRaw = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2) (log10Pow2 e2) (f32PosI e2)))
    (hVp : BitVec.truncate 32 vpRaw = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2 + 2) (log10Pow2 e2) (f32PosI e2)))
    (hVm : BitVec.truncate 32 vmRaw = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2 - 1 - mmShift) (log10Pow2 e2) (f32PosI e2)))
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)))
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full buf) ⊢
      fmt32WpL2 runCfg pl ctx tls x p ab 14 [.int .w64 0x00000000cccccccd#64, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (log10Pow2 e2) - BitVec.ofNat 32 e2)),
        .int .w64 (BitVec.ofNat 64 e2), .int .w64 vrRaw, .int .w64 p, .int .w64 vmRaw, .int .w64 (BitVec.ofNat 64 (4 * m2 - 1 - mmShift)),
        .int .w64 (BitVec.ofNat 64 (log10Pow2 e2)), .int .w64 (BitVec.ofNat 64 (4 * m2)), .int .w64 (BitVec.ofNat 64 (4 * m2 + 2)), .int .w64 vpRaw, .int .w64 (BitVec.ofNat 64 (4 * m2))] := by
  obtain ⟨hqLe, _, _, _, _, _, hQ9, hI1⟩ := f32PosCert_spec he2; obtain ⟨hi1Lo, hi1Hi, hF1Lt⟩ := hI1 hqNe; obtain ⟨_, _, hX1⟩ := x86PosCert_spec he2
  let q := log10Pow2 e2; let i1 := f32PosI1 e2; let val1 := mulPow5InvDivPow2 (4 * m2) (q - 1) i1; let lrd := val1 % 10; have hVal1Lt : val1 < 2 ^ 32 := mulShift32_lt _ _ _
  have hQm1 : BitVec.truncate 32 (BitVec.ofNat 64 q + 0xffffffffffffffff#64) = BitVec.ofNat 32 (q - 1) := by rw [wsub32_raw (by omega) (bv32_trunc_ofNat64 (by omega))]; unfold wsub32; congr 1; omega
  step1_l2; refine wp_load_invPow5_hi (q := q - 1) (by omega) ?_ ?_
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, fmt32_symAddr_1]
    rw [hQm1, bv64_zext32_ofNat32 (by omega), bv64_shl4_ofNat (by omega), BitVec.add_comm, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 2; omega
  dsimp only [fmt32Arch]; prog_finish_block; refine wp_load_spill2 (by rfl) ?_; dsimp only [fmt32Arch]; prog_finish_block
  have hLane1 := x86_lane_trunc32 (BitVec.ofNat 64 (pow5InvSplit (q - 1)).2 + 1#64) ((pow5InvSplit (q - 1)).2 + 1) (4 * m2) (i1 - 32) (pow5Inv_plus1_toNat hF1Lt) (by omega)
  rw [show i1 - 32 + 32 = i1 by omega] at hLane1; change _ = BitVec.ofNat 32 val1 at hLane1
  rw [zext_trunc32_insertBits_low8_mod64, hQm1, hX1 hqNe, hLane1, div10_magic hVal1Lt, bv32_trunc_ofNat64 (show val1 / 10 < 2 ^ 32 by omega), mul10_32 (by omega), sub_mul10_32 hVal1Lt,
    bv32_trunc_ofNat64 (by omega), show (0x00000022#32 : BitVec 32) = BitVec.ofNat 32 34 from rfl, bv32_ule_iff (by omega) (by omega)]
  let s := f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)
  have hLrdTrunc : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.ofNat 32 lrd)) = BitVec.ofNat 8 lrd := by rw [bv64_zext32_ofNat32 (by omega), bv8_trunc_ofNat64 (by omega)]
  split
  · rename_i hGe; have hGe' := of_decide_eq_true hGe; have hqGt9 : ¬ q ≤ 9 := fun h => by have := hQ9.mpr h; omega
    have hS1 : s = ⟨mulPow5InvDivPow2 (4 * m2) q (f32PosI e2), mulPow5InvDivPow2 (4 * m2 + 2) q (f32PosI e2),
        mulPow5InvDivPow2 (4 * m2 - 1 - mmShift) q (f32PosI e2), q, false, false, lrd⟩ := by
      dsimp only [f32PosI] at hLrdCond; simp only [s, f2dStep3Pos, f32PosI, f32PosI1, q, i1, val1, lrd, hqNe, hLrdCond, hqGt9, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact fmt32_pos_common (s := s) hqLe (by omega) (by rw [hS1]) (by rw [hS1]; exact mulShift32_lt _ _ _) (by rw [hS1]; exact mulShift32_lt _ _ _)
      (by rw [hS1]; exact mulShift32_lt _ _ _) (by rw [hS1]; exact hVr) (by rw [hS1]; exact hVp) (by rw [hS1]; exact hVm) hLrdTrunc hCommon
  · rename_i hLt; have hq9 : q ≤ 9 := hQ9.mp (Decidable.byContradiction fun hc => by simp [show 34 ≤ e2 by omega] at hLt)
    exact fmt32_b15 (s := s) hq9 hm2_1 hm2 hmmShift (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (mulShift32_lt _ _ _) (by omega)
      (by dsimp only [f32PosI] at hLrdCond; simp only [s, f2dStep3Pos, f32PosI, f32PosI1, q, i1, val1, lrd, hqNe, hLrdCond, hq9, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; rfl)
      hSane hVr hVp hVm hLrdTrunc hCommon hGeneral

/-- `B3`: Step 3 positive exponent (`e2 ≥ 0`) entry, bridging `B3` -> `B4`/`B5`/`B14`/`B15` -> Step 4. -/
public theorem fmt32_step3_pos_b3 {e2 m2 mmShift : Nat} (he2 : e2 ≤ 102) (hm2_1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 24) (hmmShift : mmShift ≤ 1)
    (hSane : (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)).Sane)
    (hCommon : Fmt32CommonCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)))
    (hGeneral : Fmt32GeneralCont runCfg pl ctx tls x p ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) sign buf (f2dStep3Pos e2 m2 mmShift (m2 % 2 == 0)) (m2 % 2 == 0)) :
    (fmt32RoTables pl ∗ fmt32Spill ab (BitVec.ofNat 64 m2) (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full buf) ⊢
      fmt32Wp runCfg pl ctx tls x p ab 3 [.int .w64 (BitVec.ofNat 64 (4 * m2 + 2)), .int .w64 (BitVec.ofNat 64 e2), .int .w64 p, .int .w64 (BitVec.ofNat 64 (4 * m2 - 1 - mmShift)),
        .int .w64 (BitVec.ofNat 64 (4 * m2 - 1 - mmShift)), .int .w64 (BitVec.ofNat 64 (4 * m2)), .int .w64 (BitVec.ofNat 64 (4 * m2 + 2)), .int .w64 (BitVec.ofNat 64 (4 * m2))] := by
  obtain ⟨hqLe, hiLo, hiHi, hFLt, _, _, _, _⟩ := f32PosCert_spec he2; obtain ⟨hQ32, hSh0, _⟩ := x86PosCert_spec he2
  let q := log10Pow2 e2; let i := f32PosI e2; apply fmt32_wp_to_l2; step1_l2; refine wp_load_invPow5_hi (q := q) (by omega) ?_ ?_
  · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, fmt32_symAddr_1]
    rw [bv32_trunc_ofNat64 (by omega), hQ32, bv64_zext_shl4_ofNat32 (by omega), BitVec.add_comm, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 2; omega
  dsimp only [fmt32Arch]; prog_finish_block; have hF := pow5Inv_plus1_toNat hFLt
  rw [bv32_trunc_ofNat64 (by omega), hQ32, bv64_zext32_ofNat32 (by omega), insertBits_low8_mod64, hSh0, show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl, bv32_eq_iff (by omega) (by omega)]
  have hVr := x86_lane_trunc32 (BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64) ((pow5InvSplit q).2 + 1) (4 * m2) (i - 32) hF (by omega)
  have hVp := x86_lane_trunc32_comm (BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64) ((pow5InvSplit q).2 + 1) (4 * m2 + 2) (i - 32) hF (by omega)
  have hVm := x86_lane_trunc32 (BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64) ((pow5InvSplit q).2 + 1) (4 * m2 - 1 - mmShift) (i - 32) hF (by omega)
  rw [show i - 32 + 32 = i by omega] at hVr hVp hVm
  change _ = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2) q i) at hVr; change _ = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2 + 2) q i) at hVp; change _ = BitVec.ofNat 32 (mulPow5InvDivPow2 (4 * m2 - 1 - mmShift) q i) at hVm
  generalize (((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64)) * BitVec.ofNat 64 (4 * m2)) >>> 32 + ((BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64) >>> 32) * BitVec.ofNat 64 (4 * m2))) >>> (i - 32) = vrRaw at hVr ⊢
  generalize (((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64)) * BitVec.ofNat 64 (4 * m2 + 2)) >>> 32 + BitVec.ofNat 64 (4 * m2 + 2) * ((BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64) >>> 32))) >>> (i - 32) = vpRaw at hVp ⊢
  generalize (((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64)) * BitVec.ofNat 64 (4 * m2 - 1 - mmShift)) >>> 32 + ((BitVec.ofNat 64 (pow5InvSplit q).2 + 1#64) >>> 32) * BitVec.ofNat 64 (4 * m2 - 1 - mmShift))) >>> (i - 32) = vmRaw at hVm ⊢
  split
  · rename_i hQ0; exact fmt32_b5 he2 hm2_1 hm2 hmmShift (fun h => h.1 (of_decide_eq_true hQ0)) hSane hVr hVp hVm hCommon hGeneral
  · rename_i hQNe; have hQNe' : q ≠ 0 := fun hc => hQNe (decide_eq_true hc); step1_l2
    have hVpLt : mulPow5InvDivPow2 (4 * m2 + 2) q i < 2 ^ 32 := mulShift32_lt _ _ _; have hVmLt : mulPow5InvDivPow2 (4 * m2 - 1 - mmShift) q i < 2 ^ 32 := mulShift32_lt _ _ _
    have hWsubLt : wsub32 (mulPow5InvDivPow2 (4 * m2 + 2) q i) 1 < 2 ^ 32 := by unfold wsub32; exact Nat.mod_lt _ (by omega)
    rw [wsub32_raw hVpLt hVp, div10_magic hWsubLt, hVm, div10_magic hVmLt, bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 (by omega), bv32_ule_iff (by omega) (by omega)]; split
    · rename_i hLe; exact fmt32_b14 he2 hm2_1 hm2 hmmShift hQNe' (of_decide_eq_true hLe) hSane hVr hVp hVm hCommon hGeneral
    · rename_i hGt; exact fmt32_b5 he2 hm2_1 hm2 hmmShift (fun h => hGt (decide_eq_true h.2)) hSane hVr hVp hVm hCommon hGeneral

end Step3PosProofs

end CaseStudies.Ryu.X86.Format32
