/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.Frame.Checker
public import ProofLib.Arm64.Effects.Hoare
import ProofLib.Arm64.Core.Model
import ProofLib.Core.Pure.Bytes

/-!
# ISA-Level Soundness of Certified ABI Frame & Stack-Bound Inference (`ProofLib.Arm64.ABI.Frame.IsaSound`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`ProofLib`, `Role::Proof`, `0` TCB).
- **Purpose**: Proves one-time ISA-level soundness theorems directly against `Arm64.execInstPure`,
  `evalPureInstr?`, `evalMemReadAddr?`/`evalMemReadFinish?`, `evalMemWrite?`, and
  `evalMem{Read,Write}Eff?`:
  1. Register preservation & restoration algebra (`writeReg_preserves_unmasked`,
     `writeVReg128_preserves_bit`, `savedReg_restoreFrom_preserves`,
     `savedReg_readBytes_eq_of_regsMatchMask`).
  2. Exact pure/memory/CT-effect soundness of `isPcIndepPureNoSp`, `classifyPrologueInstr`, and
     `classifyEpilogueInstr`.
  3. Whole-function CFG operational soundness (`AbsFrameMatches`, `CfgExecStep`, `CfgExecReach`,
     `checkCfgAbiBytes_reach_sound`) certifying exact per-PC `SP` delta, maximum stack frame
     depth, callee-saved register preservation (`X19..X30`, `X18`, `D8..D15`), and `SP`/`PC`
     restoration at every `RET`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.ABI.Frame

open _root_.Arm64
open _root_.Arm64.Process
open AtomSep
open AtomSep.Effects

/-! ## 1. BitVec & Register-Bank Preservation Helpers -/

@[elab_as_elim]
private theorem bv5_elim {P : BitVec 5 → Prop}
    (h0  : P 0#5)  (h1  : P 1#5)  (h2  : P 2#5)  (h3  : P 3#5)
    (h4  : P 4#5)  (h5  : P 5#5)  (h6  : P 6#5)  (h7  : P 7#5)
    (h8  : P 8#5)  (h9  : P 9#5)  (h10 : P 10#5) (h11 : P 11#5)
    (h12 : P 12#5) (h13 : P 13#5) (h14 : P 14#5) (h15 : P 15#5)
    (h16 : P 16#5) (h17 : P 17#5) (h18 : P 18#5) (h19 : P 19#5)
    (h20 : P 20#5) (h21 : P 21#5) (h22 : P 22#5) (h23 : P 23#5)
    (h24 : P 24#5) (h25 : P 25#5) (h26 : P 26#5) (h27 : P 27#5)
    (h28 : P 28#5) (h29 : P 29#5) (h30 : P 30#5) (h31 : P 31#5)
    (idx : BitVec 5) : P idx := by
  rcases idx with ⟨⟨n, hn⟩⟩
  match n with
  | 0  => exact h0  | 1  => exact h1  | 2  => exact h2  | 3  => exact h3
  | 4  => exact h4  | 5  => exact h5  | 6  => exact h6  | 7  => exact h7
  | 8  => exact h8  | 9  => exact h9  | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
  | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
  | 28 => exact h28 | 29 => exact h29 | 30 => exact h30 | 31 => exact h31
  | _ + 32 => omega

private theorem bv64_add_neg_self (x : BitVec 64) : x + (-x) = 0#64 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

theorem sp_sub_add_frame_eq (sp0 : BitVec 64) {cur frame off : Nat} (hle : cur ≤ frame) :
    (sp0 - BitVec.ofNat 64 cur) + BitVec.ofNat 64 off =
      (sp0 - BitVec.ofNat 64 frame) + BitVec.ofNat 64 (frame - cur + off) := by
  have hfc : BitVec.ofNat 64 frame = BitVec.ofNat 64 (frame - cur) + BitVec.ofNat 64 cur := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [hfc, BitVec.ofNat_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  congr 1
  rw [BitVec.add_comm (-BitVec.ofNat 64 cur) (BitVec.ofNat 64 (frame - cur) + BitVec.ofNat 64 off),
    ← BitVec.add_assoc (-BitVec.ofNat 64 (frame - cur)) (BitVec.ofNat 64 (frame - cur) + BitVec.ofNat 64 off),
    ← BitVec.add_assoc (-BitVec.ofNat 64 (frame - cur)) (BitVec.ofNat 64 (frame - cur)),
    BitVec.add_comm (-BitVec.ofNat 64 (frame - cur)) (BitVec.ofNat 64 (frame - cur)),
    bv64_add_neg_self, BitVec.zero_add, BitVec.add_comm]

theorem sp_sub_neg_eq (sp0 : BitVec 64) {cur k : Nat} :
    (sp0 - BitVec.ofNat 64 cur) + (-BitVec.ofNat 64 k) =
      sp0 - BitVec.ofNat 64 (cur + k) := by
  rw [BitVec.ofNat_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]

theorem sp_sub_add_eq (sp0 : BitVec 64) {cur k : Nat} (hk : k ≤ cur) :
    (sp0 - BitVec.ofNat 64 cur) + BitVec.ofNat 64 k =
      sp0 - BitVec.ofNat 64 (cur - k) := by
  have hc : BitVec.ofNat 64 cur = BitVec.ofNat 64 (cur - k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hk]
  rw [hc]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [BitVec.add_comm (-BitVec.ofNat 64 k) (BitVec.ofNat 64 k), bv64_add_neg_self, BitVec.add_zero]

theorem mod16_sub_ofNat {sp : BitVec 64} {k : Nat}
    (hsp : sp.toNat % 16 = 0) (hk : k % 16 = 0) :
    (sp - BitVec.ofNat 64 k).toNat % 16 = 0 := by
  have h16 : ((BitVec.ofNat 64 k &&& 0b1111#64) == 0#64) = true := by
    rw [bv64_aligned16_iff_mod16, BitVec.toNat_ofNat]
    have hdiv : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
    rw [Nat.mod_mod_of_dvd k hdiv]
    exact hk
  exact mod16_sub_aligned hsp h16

theorem mod16_add_ofNat {sp : BitVec 64} {k : Nat}
    (hsp : sp.toNat % 16 = 0) (hk : k % 16 = 0) :
    (sp + BitVec.ofNat 64 k).toNat % 16 = 0 := by
  have h16 : ((BitVec.ofNat 64 k &&& 0b1111#64) == 0#64) = true := by
    rw [bv64_aligned16_iff_mod16, BitVec.toNat_ofNat]
    have hdiv : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
    rw [Nat.mod_mod_of_dvd k hdiv]
    exact hk
  exact mod16_add_aligned hsp h16

@[simp] theorem spAligned_of_mod16 {rb : MachineRegs} (h : rb.sp.toNat % 16 = 0) :
    rb.spAligned = true :=
  (spAligned_iff_mod16 rb).mpr h

theorem bitMask_getLsbD (a b : Nat) (ha : a < 24) (hb : b < 24) :
    (bitMask a).getLsbD b = decide (b = a) := by
  unfold bitMask
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hba : b = a
  · subst hba
    have hge : ¬ b < b := Nat.lt_irrefl b
    simp [hb, hge]
  · simp only [decide_eq_false hba]
    by_cases hlt : b < a
    · simp [hb, hlt]
    · have hpos : b - a ≠ 0 := by omega
      have h1 : (1#24 : BitVec 24).getLsbD (b - a) = false := by
        rw [BitVec.getLsbD_one]; simp [hpos]
      simp [hb, hlt, h1]

private theorem regMatchesBit_refl {b : Nat} (hb : b < 22) (rb : MachineRegs) :
    RegMatchesBit b rb rb := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => rfl
  | _ + 22 => omega

private theorem regMatchesBit_trans {b : Nat} (hb : b < 22) {rb0 rb1 rb2 : MachineRegs}
    (h1 : RegMatchesBit b rb0 rb1) (h2 : RegMatchesBit b rb1 rb2) :
    RegMatchesBit b rb0 rb2 := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => exact h2.trans h1
  | _ + 22 => omega

private theorem regMatchesBit_with_sp {b : Nat} (hb : b < 22) (hb12 : b ≠ 12)
    {rb0 rb : MachineRegs} (sp' : BitVec 64) (h : RegMatchesBit b rb0 rb) :
    RegMatchesBit b rb0 { rb with sp := sp' } := by
  match b, hb, hb12, h with
  | 0, _, _, h | 1, _, _, h | 2, _, _, h | 3, _, _, h | 4, _, _, h
  | 5, _, _, h | 6, _, _, h | 7, _, _, h | 8, _, _, h | 9, _, _, h
  | 10, _, _, h | 11, _, _, h | 13, _, _, h | 14, _, _, h | 15, _, _, h
  | 16, _, _, h | 17, _, _, h | 18, _, _, h | 19, _, _, h | 20, _, _, h
  | 21, _, _, h => exact h
  | 12, _, hb12, _ => exact absurd rfl hb12
  | _ + 22, hb, _, _ => omega

private theorem regMatchesBit_with_sp_mp {b : Nat} (hb : b < 22) (hb12 : b ≠ 12)
    {rb0 rb : MachineRegs} {sp' : BitVec 64} (h : RegMatchesBit b rb0 { rb with sp := sp' }) :
    RegMatchesBit b rb0 rb := by
  match b, hb, hb12, h with
  | 0, _, _, h | 1, _, _, h | 2, _, _, h | 3, _, _, h | 4, _, _, h
  | 5, _, _, h | 6, _, _, h | 7, _, _, h | 8, _, _, h | 9, _, _, h
  | 10, _, _, h | 11, _, _, h | 13, _, _, h | 14, _, _, h | 15, _, _, h
  | 16, _, _, h | 17, _, _, h | 18, _, _, h | 19, _, _, h | 20, _, _, h
  | 21, _, _, h => exact h
  | 12, _, hb12, _ => exact absurd rfl hb12
  | _ + 22, hb, _, _ => omega

private theorem regMatchesBit_gpr_fields {b : Nat} (hb : b < 14) {rb0 rb : MachineRegs}
    (h0  : b = 0  → rb.x19 = rb0.x19) (h1  : b = 1  → rb.x20 = rb0.x20)
    (h2  : b = 2  → rb.x21 = rb0.x21) (h3  : b = 3  → rb.x22 = rb0.x22)
    (h4  : b = 4  → rb.x23 = rb0.x23) (h5  : b = 5  → rb.x24 = rb0.x24)
    (h6  : b = 6  → rb.x25 = rb0.x25) (h7  : b = 7  → rb.x26 = rb0.x26)
    (h8  : b = 8  → rb.x27 = rb0.x27) (h9  : b = 9  → rb.x28 = rb0.x28)
    (h10 : b = 10 → rb.x29 = rb0.x29) (h11 : b = 11 → rb.x30 = rb0.x30)
    (h12 : b = 12 → rb.sp  = rb0.sp)  (h13 : b = 13 → rb.x18 = rb0.x18) :
    RegMatchesBit b rb0 rb := by
  match b with
  | 0 => exact h0 rfl | 1 => exact h1 rfl | 2 => exact h2 rfl | 3 => exact h3 rfl
  | 4 => exact h4 rfl | 5 => exact h5 rfl | 6 => exact h6 rfl | 7 => exact h7 rfl
  | 8 => exact h8 rfl | 9 => exact h9 rfl | 10 => exact h10 rfl | 11 => exact h11 rfl
  | 12 => exact h12 rfl | 13 => exact h13 rfl | _ + 14 => omega

private theorem regMatchesBit_simd_eq {b : Nat} (hb14 : 14 ≤ b) (hb : b < 22)
    {rb0 rb : MachineRegs} (hsimd : rb.simd = rb0.simd) : RegMatchesBit b rb0 rb := by
  match b with
  | 14 => exact congrArg (fun s => s.v8.truncate 64) hsimd
  | 15 => exact congrArg (fun s => s.v9.truncate 64) hsimd
  | 16 => exact congrArg (fun s => s.v10.truncate 64) hsimd
  | 17 => exact congrArg (fun s => s.v11.truncate 64) hsimd
  | 18 => exact congrArg (fun s => s.v12.truncate 64) hsimd
  | 19 => exact congrArg (fun s => s.v13.truncate 64) hsimd
  | 20 => exact congrArg (fun s => s.v14.truncate 64) hsimd
  | 21 => exact congrArg (fun s => s.v15.truncate 64) hsimd
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => omega
  | _ + 22 => omega

private theorem regMatchesBit_simd_fields {b : Nat} (hb14 : 14 ≤ b) (hb : b < 22)
    {rb0 rb : MachineRegs}
    (h14 : b = 14 → rb.simd.v8.truncate 64  = rb0.simd.v8.truncate 64)
    (h15 : b = 15 → rb.simd.v9.truncate 64  = rb0.simd.v9.truncate 64)
    (h16 : b = 16 → rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64)
    (h17 : b = 17 → rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64)
    (h18 : b = 18 → rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64)
    (h19 : b = 19 → rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64)
    (h20 : b = 20 → rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64)
    (h21 : b = 21 → rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64) :
    RegMatchesBit b rb0 rb := by
  match b with
  | 14 => exact h14 rfl | 15 => exact h15 rfl | 16 => exact h16 rfl | 17 => exact h17 rfl
  | 18 => exact h18 rfl | 19 => exact h19 rfl | 20 => exact h20 rfl | 21 => exact h21 rfl
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => omega
  | _ + 22 => omega

private theorem writeGpr_simd (rb : MachineRegs) (i : BitVec 5) (v : BitVec 64) :
    (rb.writeGpr i v).simd = rb.simd := by
  cases i using bv5_elim <;> rfl

/-- Writing register `r` preserves every tracked ABI register bit not set in `regMask r`. -/
theorem writeReg_preserves_bit (rb : MachineRegs) (w : RegWidth) (r : Reg) (val : BitVec 64)
    (b : Nat) (hb : b < 22) (hmask : (regMask r).getLsbD b = false) :
    RegMatchesBit b rb (rb.writeReg w r val) := by
  cases r with
  | xzr =>
    have heq : rb.writeReg w .xzr val = rb := by cases w <;> rfl
    rw [heq]
    exact regMatchesBit_refl hb rb
  | sp =>
    have hne12 : b ≠ 12 := by intro h; subst h; exact absurd hmask (by decide)
    have heq : rb.writeReg w .sp val =
        { rb with sp := match w with | .W32 => (val.truncate 32).zeroExtend 64 | .W64 => val } := by
      cases w <;> rfl
    rw [heq]
    exact regMatchesBit_with_sp hb hne12 _ (regMatchesBit_refl hb rb)
  | gpr idx =>
    have hw : ∃ v, rb.writeReg w (.gpr idx) val = rb.writeGpr idx v := by
      cases w <;> exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hw
    rw [hv]
    by_cases hb14 : b < 14
    · have hall : ∀ (rb' : MachineRegs),
          rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
          rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
          rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 → rb'.x30 = rb.x30 →
          rb'.sp = rb.sp → rb'.x18 = rb.x18 → RegMatchesBit b rb rb' :=
        fun _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
          regMatchesBit_gpr_fields hb14 (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun _ => h3)
            (fun _ => h4) (fun _ => h5) (fun _ => h6) (fun _ => h7) (fun _ => h8) (fun _ => h9)
            (fun _ => h10) (fun _ => h11) (fun _ => h12) (fun _ => h13)
      cases idx using bv5_elim with
      | h18 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide))
      | h19 =>
        exact regMatchesBit_gpr_fields hb14 (fun h => absurd (h ▸ hmask) (by decide))
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h20 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide))
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h21 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl)
          (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h22 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h23 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h24 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h25 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide))
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h26 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h27 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h28 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h29 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | h30 =>
        exact regMatchesBit_gpr_fields hb14 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl)
      | _ => exact hall _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact regMatchesBit_simd_eq (by omega) hb (writeGpr_simd rb idx v)

/-- Writing SIMD register `vt` preserves every tracked ABI register bit not set in `vregMask vt`. -/
theorem writeVReg128_preserves_bit (rb : MachineRegs) (vt : VReg) (val : BitVec 128)
    (b : Nat) (hb : b < 22) (hmask : (vregMask vt).getLsbD b = false) :
    RegMatchesBit b rb (rb.writeVReg128 vt val) := by
  by_cases hb14 : b < 14
  · exact regMatchesBit_gpr_fields hb14
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · have hb14' : 14 ≤ b := by omega
    cases vt using bv5_elim with
    | h8 =>
      exact regMatchesBit_simd_fields hb14' hb (fun h => absurd (h ▸ hmask) (by decide))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | h9 =>
      exact regMatchesBit_simd_fields hb14' hb (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | h10 =>
      exact regMatchesBit_simd_fields hb14' hb (fun _ => rfl) (fun _ => rfl)
        (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | h11 =>
      exact regMatchesBit_simd_fields hb14' hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | h12 =>
      exact regMatchesBit_simd_fields hb14' hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    | h13 =>
      exact regMatchesBit_simd_fields hb14' hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl) (fun _ => rfl)
    | h14 =>
      exact regMatchesBit_simd_fields hb14' hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide)) (fun _ => rfl)
    | h15 =>
      exact regMatchesBit_simd_fields hb14' hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => absurd (h ▸ hmask) (by decide))
    | _ =>
      exact regMatchesBit_simd_fields hb14' hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem writeReg_preserves_unmasked (rb : MachineRegs) (w : RegWidth) (r : Reg) (val : BitVec 64) :
    RegsMatchMask (~~~regMask r) rb (rb.writeReg w r val) := by
  intro b hb hm
  rw [BitVec.getLsbD_not] at hm
  have hlt : b < 24 := by omega
  simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_true'] at hm
  exact writeReg_preserves_bit rb w r val b hb hm

@[simp] theorem writeReg_simd (rb : MachineRegs) (w : RegWidth) (r : Reg) (val : BitVec 64) :
    (rb.writeReg w r val).simd = rb.simd := by
  cases r with
  | sp => cases w <;> rfl
  | xzr => cases w <;> rfl
  | gpr idx => cases idx using bv5_elim <;> cases w <;> rfl

@[simp] theorem writeReg_sp_of_ne_sp (rb : MachineRegs) (w : RegWidth) {r : Reg} (hne : r ≠ .sp)
    (val : BitVec 64) :
    (rb.writeReg w r val).sp = rb.sp := by
  cases r with
  | sp => exact absurd rfl hne
  | xzr => cases w <;> rfl
  | gpr idx => cases idx using bv5_elim <;> cases w <;> rfl

@[simp] theorem savedReg_restoreFrom_sp (rb rb0 : MachineRegs) (r : SavedReg) :
    (r.restoreFrom rb rb0).sp = rb.sp := by
  cases r with
  | gpr idx => cases idx using bv5_elim <;> rfl
  | dreg _ => rfl
  | qreg _ => rfl

private theorem savedReg_mask_getLsbD_eq_some {r : SavedReg} {b : Nat} (hb : b < 22)
    (h : r.mask.getLsbD b = true) : r.bitIdx? = some b := by
  unfold SavedReg.mask at h
  cases hidx : r.bitIdx? with
  | none => rw [hidx] at h; simp at h
  | some b0 =>
    rw [hidx] at h
    have hb0 : b0 < 24 := by
      cases r with
      | gpr idx =>
        cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hidx <;> omega
      | dreg idx =>
        cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hidx <;> omega
      | qreg idx =>
        cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hidx <;> omega
    have hbit : (bitMask b0).getLsbD b = true := h
    rw [bitMask_getLsbD b0 b hb0 (by omega)] at hbit
    simp only [decide_eq_true_eq] at hbit
    subst hbit; rfl

private theorem writeReg_gpr64_eq_writeGpr (rb : MachineRegs) (i : BitVec 5) (v : BitVec 64) :
    rb.writeReg .W64 (.gpr i) v = rb.writeGpr i v := rfl

private theorem writeGpr_with_sp (rb : MachineRegs) (i : BitVec 5) (v sp' : BitVec 64) :
    ({ rb with sp := sp' }).writeGpr i v = { rb.writeGpr i v with sp := sp' } := by
  cases i using bv5_elim <;> rfl

private theorem writeGpr_sp (rb : MachineRegs) (i : BitVec 5) (v : BitVec 64) :
    (rb.writeGpr i v).sp = rb.sp := by
  cases i using bv5_elim <;> rfl

private theorem writeVReg128_with_sp (rb : MachineRegs) (i : BitVec 5) (v : BitVec 128)
    (sp' : BitVec 64) :
    ({ rb with sp := sp' }).writeVReg128 i v =
      { rb.writeVReg128 i v with sp := sp' } := rfl

private theorem writeReg64_sp (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 .sp v = { rb with sp := v } := rfl

private theorem writeVReg128_sp (rb : MachineRegs) (i : BitVec 5) (v : BitVec 128) :
    (rb.writeVReg128 i v).sp = rb.sp := rfl

/-- Restoring `r` from `rb0` establishes `RegsMatchMask r.mask rb0` and preserves all other
    tracked bits from `rb`. -/
theorem savedReg_restoreFrom_preserves (rb rb0 : MachineRegs) (r : SavedReg)
    {m : AbiRegMask} (hm : RegsMatchMask m rb0 rb) :
    RegsMatchMask (m ||| r.mask) rb0 (r.restoreFrom rb rb0) := by
  intro b hb hor
  rw [BitVec.getLsbD_or, Bool.or_eq_true] at hor
  by_cases hrm : r.mask.getLsbD b = true
  · have hidx := savedReg_mask_getLsbD_eq_some hb hrm
    have htrunc (v : BitVec 128) : ((v.truncate 64).zeroExtend 128).truncate 64 = v.truncate 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h128 : i < 128 := by omega
      simp [BitVec.truncate, BitVec.zeroExtend, hi, h128]
    cases r with
    | gpr idx =>
      cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hidx <;> (subst hidx; rfl)
    | dreg idx =>
      cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hidx <;> (subst hidx; exact htrunc _)
    | qreg idx =>
      cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hidx <;> (subst hidx; rfl)
  · have hrmf : r.mask.getLsbD b = false := Bool.eq_false_iff.mpr hrm
    have hmb : m.getLsbD b = true := hor.resolve_right hrm
    have hprev := hm b hb hmb
    have hstep : RegMatchesBit b rb (r.restoreFrom rb rb0) := by
      cases r with
      | gpr idx =>
        have hrg : (regMask (.gpr idx)).getLsbD b = false := by
          cases idx using bv5_elim <;> (try exact hrmf) <;> simp [SavedReg.mask, SavedReg.bitIdx?, regMask, bitMask] at hrmf ⊢
        exact writeReg_preserves_bit rb .W64 (.gpr idx) (rb0.readGpr idx) b hb hrg
      | dreg idx =>
        have hvg : (vregMask idx).getLsbD b = false := by
          cases idx using bv5_elim <;> (try exact hrmf) <;> simp [SavedReg.mask, SavedReg.bitIdx?, vregMask, bitMask] at hrmf ⊢
        exact writeVReg128_preserves_bit rb idx ((rb0.readVReg128 idx).truncate 64 |>.zeroExtend 128) b hb hvg
      | qreg idx =>
        have hvg : (vregMask idx).getLsbD b = false := by
          cases idx using bv5_elim <;> (try exact hrmf) <;> simp [SavedReg.mask, SavedReg.bitIdx?, vregMask, bitMask] at hrmf ⊢
        exact writeVReg128_preserves_bit rb idx (rb0.readVReg128 idx) b hb hvg
    exact regMatchesBit_trans hb hprev hstep

/-- If `rb` agrees with `rb0` on `r.mask` (and `rb.simd = rb0.simd` for `.qreg`), then
    `r.readBytes rb = r.readBytes rb0`. -/
theorem savedReg_readBytes_eq_of_regsMatchMask {rb0 rb : MachineRegs} {r : SavedReg}
    (hr : r.mask ≠ 0#24) (hm : RegsMatchMask r.mask rb0 rb)
    (hsimd : rb.simd = rb0.simd) :
    r.readBytes rb = r.readBytes rb0 := by
  cases r with
  | qreg idx =>
    dsimp only [SavedReg.readBytes, MachineRegs.readVReg128]; rw [hsimd]
  | dreg idx =>
    dsimp only [SavedReg.readBytes, MachineRegs.readVReg128]; rw [hsimd]
  | gpr idx =>
    cases idx using bv5_elim
    all_goals first
      | exact absurd rfl hr
      | exact congrArg leBytes64 (hm 13 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 0 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 1 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 2 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 3 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 4 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 5 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 6 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 7 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 8 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 9 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 10 (by omega) (by decide))
      | exact congrArg leBytes64 (hm 11 (by omega) (by decide))

/-! ## 2. Soundness of `isPcIndepPureNoSp`, `classifyPrologueInstr`, & `classifyEpilogueInstr` -/

private theorem regsMatchMask_with_pstate {m : AbiRegMask} {rb0 rb : MachineRegs} (ps : PState)
    (h : RegsMatchMask m rb0 rb) :
    RegsMatchMask m rb0 { rb with pstate := ps } := by
  intro b hb hm
  have hprev := h b hb hm
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => exact hprev
  | _ + 22 => omega

@[simp] private theorem applyOptPState_sp (rb : MachineRegs) (ps : Option PState) :
    (applyOptPState rb ps).sp = rb.sp := by cases ps <;> rfl

@[simp] private theorem applyOptPState_simd (rb : MachineRegs) (ps : Option PState) :
    (applyOptPState rb ps).simd = rb.simd := by cases ps <;> rfl

private theorem regsMatchMask_applyOptPState {m : AbiRegMask} {rb0 rb : MachineRegs}
    (ps : Option PState) (h : RegsMatchMask m rb0 rb) :
    RegsMatchMask m rb0 (applyOptPState rb ps) := by
  cases ps with
  | none => exact h
  | some p => exact regsMatchMask_with_pstate p h

private theorem reg_bne_sp_ne {rd : Reg} (h : (rd != .sp) = true) : rd ≠ .sp := by
  intro heq; subst heq; cases h

/-- Every `isPcIndepPureNoSp` instruction is a pure PC-independent ALU/NOP step that preserves `sp`,
    preserves `simd`, and preserves all tracked registers outside `instrWriteMask inst`. -/
theorem evalPureInstr?_of_isPcIndepPureNoSp {inst : Instr} (h : isPcIndepPureNoSp inst = true)
    (rb : MachineRegs) :
    ∃ rb',
      evalPureInstr? 0#64 inst rb = some (4#64, rb') ∧
      (∀ pc, evalPureInstr? pc inst rb = some (pc + 4#64, rb')) ∧
      RegsMatchMask (~~~instrWriteMask inst) rb rb' ∧
      rb'.sp = rb.sp ∧
      rb'.simd = rb.simd := by
  cases inst with
  | addSubImm w op rd rn imm12 shift12 =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl,
      regsMatchMask_applyOptPState _ (writeReg_preserves_unmasked _ _ _ _),
      by rw [applyOptPState_sp, writeReg_sp_of_ne_sp _ _ hne _],
      by rw [applyOptPState_simd, writeReg_simd]⟩
  | logicalImm w op rd rn mask =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl,
      regsMatchMask_applyOptPState _ (writeReg_preserves_unmasked _ _ _ _),
      by rw [applyOptPState_sp, writeReg_sp_of_ne_sp _ _ hne _],
      by rw [applyOptPState_simd, writeReg_simd]⟩
  | moveWide w op rd imm16 hw =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl, writeReg_preserves_unmasked _ _ _ _,
      writeReg_sp_of_ne_sp _ _ hne _, writeReg_simd _ _ _ _⟩
  | bitfield w op rd rn immr imms =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl, writeReg_preserves_unmasked _ _ _ _,
      writeReg_sp_of_ne_sp _ _ hne _, writeReg_simd _ _ _ _⟩
  | extr w rd rn rm lsb =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl, writeReg_preserves_unmasked _ _ _ _,
      writeReg_sp_of_ne_sp _ _ hne _, writeReg_simd _ _ _ _⟩
  | logicalShift w op rd rn rm shift amount =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl,
      regsMatchMask_applyOptPState _ (writeReg_preserves_unmasked _ _ _ _),
      by rw [applyOptPState_sp, writeReg_sp_of_ne_sp _ _ hne _],
      by rw [applyOptPState_simd, writeReg_simd]⟩
  | addSubShift w op rd rn rm shift amount =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl,
      regsMatchMask_applyOptPState _ (writeReg_preserves_unmasked _ _ _ _),
      by rw [applyOptPState_sp, writeReg_sp_of_ne_sp _ _ hne _],
      by rw [applyOptPState_simd, writeReg_simd]⟩
  | addSubExt w op rd rn rm ext amount =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl,
      regsMatchMask_applyOptPState _ (writeReg_preserves_unmasked _ _ _ _),
      by rw [applyOptPState_sp, writeReg_sp_of_ne_sp _ _ hne _],
      by rw [applyOptPState_simd, writeReg_simd]⟩
  | addSubCarry w op rd rn rm =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl,
      regsMatchMask_applyOptPState _ (writeReg_preserves_unmasked _ _ _ _),
      by rw [applyOptPState_sp, writeReg_sp_of_ne_sp _ _ hne _],
      by rw [applyOptPState_simd, writeReg_simd]⟩
  | condCompareReg w isSub rn rm nzcv cond =>
    by_cases hc : ConditionHolds cond rb.pstate = true
    · let ps := (evalAddSubNoCarry w (if isSub then .SUBS else .ADDS)
        (rb.readReg w rn) (rb.readReg w rm)).2
      refine ⟨applyOptPState rb ps, ?_, fun _ => ?_,
        regsMatchMask_applyOptPState ps (regsMatchMask_refl _ rb),
        applyOptPState_sp rb ps, applyOptPState_simd rb ps⟩
      · dsimp only [evalPureInstr?, evalCondComparePure]; simp only [hc, ↓reduceIte, ps]; try rfl
      · dsimp only [evalPureInstr?, evalCondComparePure]; simp only [hc, ↓reduceIte, ps]; try rfl
    · refine ⟨rb.setPState (PState.ofBits4 nzcv), ?_, fun _ => ?_,
        regsMatchMask_with_pstate _ (regsMatchMask_refl _ rb), rfl, rfl⟩
      · dsimp only [evalPureInstr?, evalCondComparePure]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
      · dsimp only [evalPureInstr?, evalCondComparePure]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
  | condCompareImm w isSub rn imm5 nzcv cond =>
    by_cases hc : ConditionHolds cond rb.pstate = true
    · let ps := (evalAddSubNoCarry w (if isSub then .SUBS else .ADDS)
        (rb.readReg w rn) (imm5.zeroExtend 64)).2
      refine ⟨applyOptPState rb ps, ?_, fun _ => ?_,
        regsMatchMask_applyOptPState ps (regsMatchMask_refl _ rb),
        applyOptPState_sp rb ps, applyOptPState_simd rb ps⟩
      · dsimp only [evalPureInstr?, evalCondComparePure]; simp only [hc, ↓reduceIte, ps]; try rfl
      · dsimp only [evalPureInstr?, evalCondComparePure]; simp only [hc, ↓reduceIte, ps]; try rfl
    · refine ⟨rb.setPState (PState.ofBits4 nzcv), ?_, fun _ => ?_,
        regsMatchMask_with_pstate _ (regsMatchMask_refl _ rb), rfl, rfl⟩
      · dsimp only [evalPureInstr?, evalCondComparePure]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
      · dsimp only [evalPureInstr?, evalCondComparePure]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
  | condSelect w op rd rn rm cond =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl, writeReg_preserves_unmasked _ _ _ _,
      writeReg_sp_of_ne_sp _ _ hne _, writeReg_simd _ _ _ _⟩
  | dataProc1 w op rd rn =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl, writeReg_preserves_unmasked _ _ _ _,
      writeReg_sp_of_ne_sp _ _ hne _, writeReg_simd _ _ _ _⟩
  | dataProc2 w op rd rn rm =>
    have hne : rd ≠ .sp := reg_bne_sp_ne (Bool.and_eq_true _ _ |>.mp h).2
    exact ⟨_, rfl, fun _ => rfl, writeReg_preserves_unmasked _ _ _ _,
      writeReg_sp_of_ne_sp _ _ hne _, writeReg_simd _ _ _ _⟩
  | dataProc3 w op rd rn rm ra =>
    have hne : rd ≠ .sp := reg_bne_sp_ne h
    exact ⟨_, rfl, fun _ => rfl, writeReg_preserves_unmasked _ _ _ _,
      writeReg_sp_of_ne_sp _ _ hne _, writeReg_simd _ _ _ _⟩
  | nop =>
    exact ⟨rb, rfl, fun _ => rfl, regsMatchMask_refl _ rb, rfl, rfl⟩
  | _ => cases h

theorem isPureAluBranch_of_isPcIndepPureNoSp {inst : Instr} (h : isPcIndepPureNoSp inst = true) :
    isPureAluBranch inst = true := by
  cases inst <;> first | rfl | cases h

theorem isCtPureNoEff_of_isPcIndepPureNoSp {inst : Instr} (h : isPcIndepPureNoSp inst = true) :
    isCtPureNoEff inst = true := by
  cases inst with
  | dataProc2 _ op _ _ _ =>
    cases op
    · cases h
    · cases h
    all_goals rfl
  | _ =>
    first | rfl | cases h

theorem instrSupportedBy_of_isPcIndepPureNoSp {inst : Instr} (h : isPcIndepPureNoSp inst = true) :
    instrSupportedBy .baseline inst = true := by
  cases inst <;> first | rfl | cases h

private theorem decodeNegSpImm?_eq {off : BitVec 64} {k : Nat}
    (h : decodeNegSpImm? off = some k) :
    off = -BitVec.ofNat 64 k ∧ 0 < k ∧ k ≤ 4096 ∧ k % 16 = 0 := by
  unfold decodeNegSpImm? at h
  dsimp only at h
  split at h
  · rename_i hc
    injection h with hk; subst hk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.2, hc.1.1.1, hc.1.1.2, hc.1.2⟩
  · cases h

private theorem decodePosOff?_eq {off : BitVec 64} {k : Nat}
    (h : decodePosOff? off = some k) :
    off = BitVec.ofNat 64 k ∧ k ≤ 65536 := by
  unfold decodePosOff? at h
  dsimp only at h
  split at h
  · rename_i hc
    injection h with hk; subst hk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.2, hc.1⟩
  · cases h

private theorem decodeNegSpImm_sound {off : BitVec 64} {k : Nat}
    (h : decodeNegSpImm? off = some k) :
    k % 16 = 0 ∧ 0 < k ∧ off = -BitVec.ofNat 64 k :=
  let ⟨h1, h2, _, h4⟩ := decodeNegSpImm?_eq h; ⟨h4, h2, h1⟩

private theorem decodePosOff_sound {off : BitVec 64} {k : Nat}
    (h : decodePosOff? off = some k) : off = BitVec.ofNat 64 k :=
  (decodePosOff?_eq h).1

private theorem decodePosSpImm?_eq {off : BitVec 64} {k : Nat}
    (h : decodePosSpImm? off = some k) :
    off = BitVec.ofNat 64 k ∧ 0 < k ∧ k ≤ 4096 ∧ k % 16 = 0 := by
  unfold decodePosSpImm? at h
  dsimp only at h
  split at h
  · rename_i hc
    injection h with hk; subst hk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.2, hc.1.1.1, hc.1.1.2, hc.1.2⟩
  · cases h

private theorem decodePosSpImm_sound {off : BitVec 64} {k : Nat}
    (h : decodePosSpImm? off = some k) :
    k % 16 = 0 ∧ 0 < k ∧ off = BitVec.ofNat 64 k :=
  let ⟨h1, h2, _, h4⟩ := decodePosSpImm?_eq h; ⟨h4, h2, h1⟩

private theorem addSubImm_immVal_eq (imm12 : BitVec 12) (shift12 : Bool) :
    (if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) =
      BitVec.ofNat 64 (addSubImmVal imm12 shift12) := by
  have hlt : imm12.toNat < 2 ^ 12 := imm12.isLt
  have hz : (imm12.zeroExtend 64).toNat = imm12.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  cases shift12 <;> apply BitVec.eq_of_toNat_eq
  · simp [addSubImmVal, hz]
  · simp only [addSubImmVal, ↓reduceIte, BitVec.toNat_shiftLeft, hz, BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]

private inductive ClassifyPrologueWitness (inst : Instr) : PrologueOp → Prop
  | subSp (imm12 : BitVec 12) (shift12 : Bool) :
      inst = .addSubImm .W64 .SUB .sp .sp imm12 shift12 →
      ClassifyPrologueWitness inst (.subSp (addSubImmVal imm12 shift12))
  | stpPreGpr (i1 i2 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .stp .W64 (.gpr i1) (.gpr i2) (.PreIndex .sp off) →
      decodeNegSpImm? off = some k →
      ClassifyPrologueWitness inst (.stpPre (.gpr i1) (.gpr i2) k)
  | stpOffGpr (i1 i2 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .stp .W64 (.gpr i1) (.gpr i2) (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyPrologueWitness inst (.stpOff (.gpr i1) (.gpr i2) k)
  | strPreGpr (i1 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .str .X64 (.gpr i1) (.PreIndex .sp off) →
      decodeNegSpImm? off = some k →
      ClassifyPrologueWitness inst (.strPre (.gpr i1) k)
  | strOffGpr (i1 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .str .X64 (.gpr i1) (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyPrologueWitness inst (.strOff (.gpr i1) k)
  | strUnscGpr (i1 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .str .X64 (.gpr i1) (.UnscaledOffset .sp off) →
      decodePosOff? off = some k →
      ClassifyPrologueWitness inst (.strOff (.gpr i1) k)
  | stpPreD (v1 v2 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .stpSimd .D64 v1 v2 (.PreIndex .sp off) →
      decodeNegSpImm? off = some k →
      ClassifyPrologueWitness inst (.stpPre (.dreg v1) (.dreg v2) k)
  | stpOffD (v1 v2 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .stpSimd .D64 v1 v2 (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyPrologueWitness inst (.stpOff (.dreg v1) (.dreg v2) k)
  | stpPreQ (v1 v2 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .stpSimd .Q128 v1 v2 (.PreIndex .sp off) →
      decodeNegSpImm? off = some k →
      ClassifyPrologueWitness inst (.stpPre (.qreg v1) (.qreg v2) k)
  | stpOffQ (v1 v2 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .stpSimd .Q128 v1 v2 (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyPrologueWitness inst (.stpOff (.qreg v1) (.qreg v2) k)
  | strPreD (v1 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .strSimd .D64 v1 (.PreIndex .sp off) →
      decodeNegSpImm? off = some k →
      ClassifyPrologueWitness inst (.strPre (.dreg v1) k)
  | strOffD (v1 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .strSimd .D64 v1 (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyPrologueWitness inst (.strOff (.dreg v1) k)
  | strPreQ (v1 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .strSimd .Q128 v1 (.PreIndex .sp off) →
      decodeNegSpImm? off = some k →
      ClassifyPrologueWitness inst (.strPre (.qreg v1) k)
  | strOffQ (v1 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .strSimd .Q128 v1 (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyPrologueWitness inst (.strOff (.qreg v1) k)
  | pureInstr :
      isPcIndepPureNoSp inst = true →
      ClassifyPrologueWitness inst (.pureInstr inst)

private theorem classifyPrologueInstr_witness {inst : Instr} {op : PrologueOp}
    (h : classifyPrologueInstr inst = some op) : ClassifyPrologueWitness inst op := by
  have hpure (i : Instr) (hp : (if isPcIndepPureNoSp i then some (.pureInstr i) else none) = some op) :
      ClassifyPrologueWitness i op := by
    split at hp
    · injection hp with heq; subst heq; exact .pureInstr ‹_›
    · cases hp
  cases inst with
  | addSubImm w aop rd rn imm12 shift12 =>
    cases w with
    | W32 => exact hpure _ h
    | W64 =>
      cases aop with
      | ADD | ADDS | SUBS => exact hpure _ h
      | SUB =>
        cases rd with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          cases rn with
          | gpr _ | xzr => exact hpure _ h
          | sp =>
            dsimp only [classifyPrologueInstr] at h
            split at h
            · injection h with heq; subst heq; exact .subSp imm12 shift12 rfl
            · cases h
  | stp w rt1 rt2 addr =>
    cases w with
    | W32 => exact hpure _ h
    | W64 =>
      cases rt1 with
      | sp | xzr => exact hpure _ h
      | gpr i1 =>
        cases rt2 with
        | sp | xzr => exact hpure _ h
        | gpr i2 =>
          cases addr with
          | PreIndex base off =>
            cases base with
            | gpr _ | xzr => exact hpure _ h
            | sp =>
              dsimp only [classifyPrologueInstr] at h
              split at h; · cases h
              cases hd : decodeNegSpImm? off with
              | none => rw [hd] at h; cases h
              | some k => rw [hd] at h; injection h with heq; subst heq; exact .stpPreGpr i1 i2 off k rfl hd
          | Offset base off =>
            cases base with
            | gpr _ | xzr => exact hpure _ h
            | sp =>
              dsimp only [classifyPrologueInstr] at h
              split at h; · cases h
              cases hd : decodePosOff? off with
              | none => rw [hd] at h; cases h
              | some k => rw [hd] at h; injection h with heq; subst heq; exact .stpOffGpr i1 i2 off k rfl hd
          | _ => exact hpure _ h
  | str sz rt addr =>
    cases sz with
    | B8 | H16 | W32 => exact hpure _ h
    | X64 =>
      cases rt with
      | sp | xzr => exact hpure _ h
      | gpr i1 =>
        cases addr with
        | PreIndex base off =>
          cases base with
          | gpr _ | xzr => exact hpure _ h
          | sp =>
            dsimp only [classifyPrologueInstr] at h
            cases hd : decodeNegSpImm? off with
            | none => rw [hd] at h; cases h
            | some k => rw [hd] at h; injection h with heq; subst heq; exact .strPreGpr i1 off k rfl hd
        | Offset base off =>
          cases base with
          | gpr _ | xzr => exact hpure _ h
          | sp =>
            dsimp only [classifyPrologueInstr] at h
            cases hd : decodePosOff? off with
            | none => rw [hd] at h; cases h
            | some k => rw [hd] at h; injection h with heq; subst heq; exact .strOffGpr i1 off k rfl hd
        | UnscaledOffset base off =>
          cases base with
          | gpr _ | xzr => exact hpure _ h
          | sp =>
            dsimp only [classifyPrologueInstr] at h
            cases hd : decodePosOff? off with
            | none => rw [hd] at h; cases h
            | some k => rw [hd] at h; injection h with heq; subst heq; exact .strUnscGpr i1 off k rfl hd
        | _ => exact hpure _ h
  | stpSimd sz v1 v2 addr =>
    cases sz with
    | B8 | H16 | S32 => exact hpure _ h
    | D64 =>
      cases addr with
      | PreIndex base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyPrologueInstr] at h
          split at h; · cases h
          cases hd : decodeNegSpImm? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .stpPreD v1 v2 off k rfl hd
      | Offset base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyPrologueInstr] at h
          split at h; · cases h
          cases hd : decodePosOff? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .stpOffD v1 v2 off k rfl hd
      | _ => exact hpure _ h
    | Q128 =>
      cases addr with
      | PreIndex base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyPrologueInstr] at h
          split at h; · cases h
          cases hd : decodeNegSpImm? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .stpPreQ v1 v2 off k rfl hd
      | Offset base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyPrologueInstr] at h
          split at h; · cases h
          cases hd : decodePosOff? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .stpOffQ v1 v2 off k rfl hd
      | _ => exact hpure _ h
  | strSimd sz v1 addr =>
    cases sz with
    | B8 | H16 | S32 => exact hpure _ h
    | D64 =>
      cases addr with
      | PreIndex base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyPrologueInstr] at h
          cases hd : decodeNegSpImm? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .strPreD v1 off k rfl hd
      | Offset base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyPrologueInstr] at h
          cases hd : decodePosOff? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .strOffD v1 off k rfl hd
      | _ => exact hpure _ h
    | Q128 =>
      cases addr with
      | PreIndex base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyPrologueInstr] at h
          cases hd : decodeNegSpImm? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .strPreQ v1 off k rfl hd
      | Offset base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyPrologueInstr] at h
          cases hd : decodePosOff? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .strOffQ v1 off k rfl hd
      | _ => exact hpure _ h
  | _ => exact hpure _ h

/-- Exact semantics of a classified `PrologueOp.subSp k` instruction. -/
theorem classifyPrologue_subSp_sound {inst : Instr} {k : Nat}
    (h : classifyPrologueInstr inst = some (.subSp k)) (pc : BitVec 64) (rb : MachineRegs) :
    evalPureInstr? pc inst rb = some (pc + 4#64, { rb with sp := rb.sp - BitVec.ofNat 64 k }) ∧
    isCtPureNoEff inst = true ∧ isPureAluBranch inst = true := by
  cases classifyPrologueInstr_witness h with
  | subSp imm12 shift12 hinst =>
    subst hinst
    refine ⟨?_, rfl, rfl⟩
    dsimp only [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
      MachineRegs.readReg, MachineRegs.writeReg]
    rw [addSubImm_immVal_eq]; rfl

/-- Exact semantics of a classified `PrologueOp.pureInstr pinst` instruction. -/
theorem classifyPrologue_pure_sound {inst pinst : Instr}
    (h : classifyPrologueInstr inst = some (.pureInstr pinst)) :
    inst = pinst ∧ isPcIndepPureNoSp inst = true := by
  cases classifyPrologueInstr_witness h with
  | pureInstr hp => exact ⟨rfl, hp⟩

theorem classifyPrologue_stpPre_sound {inst : Instr} {r1 r2 : SavedReg} {k : Nat}
    (h : classifyPrologueInstr inst = some (.stpPre r1 r2 k))
    (pc : BitVec 64) {rb : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned inst rb = true ∧
    evalMemWrite? pc inst rb =
      some (rb.sp - BitVec.ofNat 64 k, r1.readBytes rb ++ r2.readBytes rb,
            pc + 4#64, { rb with sp := rb.sp - BitVec.ofNat 64 k }) ∧
    evalMemWriteEff? inst rb =
      some [.memWrite (rb.sp - BitVec.ofNat 64 k) r1.byteWidth,
            .memWrite ((rb.sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth] := by
  have hsp16 : rb.spAligned = true := (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  have hneg (off : BitVec 64) (heq : off = -BitVec.ofNat 64 k) :
      rb.sp + off = rb.sp - BitVec.ofNat 64 k := by rw [heq, BitVec.sub_eq_add_neg]
  cases classifyPrologueInstr_witness h with
  | stpPreGpr i1 i2 off _ hinst hd | stpPreD i1 i2 off _ hinst hd | stpPreQ i1 i2 off _ hinst hd =>
    subst hinst
    obtain ⟨hoff, _, _, _⟩ := decodeNegSpImm?_eq hd
    refine ⟨by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg]; exact hsp16, ?_, ?_⟩
    · dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
        encodeSimdSizedPure, SavedReg.readBytes, MachineRegs.readReg64]
      simp only [writeReg64_sp, hneg _ hoff]
    · dsimp only [evalMemWriteEff?, evalAddrModePure, pairMemWidth, SavedReg.byteWidth,
        MachineRegs.readReg64]
      simp only [hneg _ hoff]; try rfl

theorem classifyPrologue_strPre_sound {inst : Instr} {r : SavedReg} {k : Nat}
    (h : classifyPrologueInstr inst = some (.strPre r k))
    (pc : BitVec 64) {rb : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned inst rb = true ∧
    evalMemWrite? pc inst rb =
      some (rb.sp - BitVec.ofNat 64 k, r.readBytes rb,
            pc + 4#64, { rb with sp := rb.sp - BitVec.ofNat 64 k }) ∧
    evalMemWriteEff? inst rb =
      some [.memWrite (rb.sp - BitVec.ofNat 64 k) r.byteWidth] := by
  have hsp16 : rb.spAligned = true := (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  have hneg (off : BitVec 64) (heq : off = -BitVec.ofNat 64 k) :
      rb.sp + off = rb.sp - BitVec.ofNat 64 k := by rw [heq, BitVec.sub_eq_add_neg]
  cases classifyPrologueInstr_witness h with
  | strPreGpr i1 off _ hinst hd | strPreD i1 off _ hinst hd | strPreQ i1 off _ hinst hd =>
    subst hinst
    obtain ⟨hoff, _, _, _⟩ := decodeNegSpImm?_eq hd
    refine ⟨by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg]; exact hsp16, ?_, ?_⟩
    · dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
        encodeSimdSizedPure, SavedReg.readBytes, MachineRegs.readReg64]
      simp only [writeReg64_sp, hneg _ hoff]
    · dsimp only [evalMemWriteEff?, evalAddrModePure, SavedReg.byteWidth, MachineRegs.readReg64]
      simp only [hneg _ hoff]

theorem classifyPrologue_stpOff_sound {inst : Instr} {r1 r2 : SavedReg} {so : Nat}
    (h : classifyPrologueInstr inst = some (.stpOff r1 r2 so))
    (pc : BitVec 64) {rb : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned inst rb = true ∧
    evalMemWrite? pc inst rb =
      some (rb.sp + BitVec.ofNat 64 so, r1.readBytes rb ++ r2.readBytes rb, pc + 4#64, rb) ∧
    evalMemWriteEff? inst rb =
      some [.memWrite (rb.sp + BitVec.ofNat 64 so) r1.byteWidth,
            .memWrite ((rb.sp + BitVec.ofNat 64 so) + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth] := by
  have hsp16 : rb.spAligned = true := (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases classifyPrologueInstr_witness h with
  | stpOffGpr i1 i2 off _ hinst hd | stpOffD i1 i2 off _ hinst hd | stpOffQ i1 i2 off _ hinst hd =>
    subst hinst
    obtain ⟨hoff, _⟩ := decodePosOff?_eq hd
    refine ⟨by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg]; exact hsp16, ?_, ?_⟩
    · dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
        encodeSimdSizedPure, SavedReg.readBytes, MachineRegs.readReg64]
      simp only [hoff]
    · dsimp only [evalMemWriteEff?, evalAddrModePure, pairMemWidth, SavedReg.byteWidth,
        MachineRegs.readReg64]
      simp only [hoff]; try rfl

theorem classifyPrologue_strOff_sound {inst : Instr} {r : SavedReg} {so : Nat}
    (h : classifyPrologueInstr inst = some (.strOff r so))
    (pc : BitVec 64) {rb : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned inst rb = true ∧
    evalMemWrite? pc inst rb =
      some (rb.sp + BitVec.ofNat 64 so, r.readBytes rb, pc + 4#64, rb) ∧
    evalMemWriteEff? inst rb =
      some [.memWrite (rb.sp + BitVec.ofNat 64 so) r.byteWidth] := by
  have hsp16 : rb.spAligned = true := (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases classifyPrologueInstr_witness h with
  | strOffGpr i1 off _ hinst hd | strUnscGpr i1 off _ hinst hd
  | strOffD i1 off _ hinst hd | strOffQ i1 off _ hinst hd =>
    subst hinst
    obtain ⟨hoff, _⟩ := decodePosOff?_eq hd
    refine ⟨by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg]; exact hsp16, ?_, ?_⟩
    · dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
        encodeSimdSizedPure, SavedReg.readBytes, MachineRegs.readReg64]
      rw [hoff]
    · dsimp only [evalMemWriteEff?, evalAddrModePure, SavedReg.byteWidth, MachineRegs.readReg64]
      rw [hoff]

theorem instrSupportedBy_of_classifyPrologue {inst : Instr} {op : PrologueOp}
    (h : classifyPrologueInstr inst = some op) :
    instrSupportedBy .baseline inst = true := by
  cases classifyPrologueInstr_witness h with
  | pureInstr hp => exact instrSupportedBy_of_isPcIndepPureNoSp hp
  | _ => subst_vars; rfl

/-! ### Epilogue Instruction Classification Soundness -/

private inductive ClassifyEpilogueWitness (inst : Instr) : EpilogueOp → Prop
  | addSp (imm12 : BitVec 12) (shift12 : Bool) :
      inst = .addSubImm .W64 .ADD .sp .sp imm12 shift12 →
      ClassifyEpilogueWitness inst (.addSp (addSubImmVal imm12 shift12))
  | ldpPostGpr (i1 i2 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .ldp .W64 false (.gpr i1) (.gpr i2) (.PostIndex .sp off) →
      decodePosSpImm? off = some k →
      ClassifyEpilogueWitness inst (.ldpPost (.gpr i1) (.gpr i2) k)
  | ldpOffGpr (i1 i2 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .ldp .W64 false (.gpr i1) (.gpr i2) (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyEpilogueWitness inst (.ldpOff (.gpr i1) (.gpr i2) k)
  | ldrPostGpr (i1 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .ldr .W64 .X64 false (.gpr i1) (.PostIndex .sp off) →
      decodePosSpImm? off = some k →
      ClassifyEpilogueWitness inst (.ldrPost (.gpr i1) k)
  | ldrOffGpr (i1 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .ldr .W64 .X64 false (.gpr i1) (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyEpilogueWitness inst (.ldrOff (.gpr i1) k)
  | ldrUnscGpr (i1 : BitVec 5) (off : BitVec 64) (k : Nat) :
      inst = .ldr .W64 .X64 false (.gpr i1) (.UnscaledOffset .sp off) →
      decodePosOff? off = some k →
      ClassifyEpilogueWitness inst (.ldrOff (.gpr i1) k)
  | ldpPostD (v1 v2 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .ldpSimd .D64 v1 v2 (.PostIndex .sp off) →
      decodePosSpImm? off = some k →
      ClassifyEpilogueWitness inst (.ldpPost (.dreg v1) (.dreg v2) k)
  | ldpOffD (v1 v2 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .ldpSimd .D64 v1 v2 (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyEpilogueWitness inst (.ldpOff (.dreg v1) (.dreg v2) k)
  | ldpPostQ (v1 v2 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .ldpSimd .Q128 v1 v2 (.PostIndex .sp off) →
      decodePosSpImm? off = some k →
      ClassifyEpilogueWitness inst (.ldpPost (.qreg v1) (.qreg v2) k)
  | ldpOffQ (v1 v2 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .ldpSimd .Q128 v1 v2 (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyEpilogueWitness inst (.ldpOff (.qreg v1) (.qreg v2) k)
  | ldrPostD (v1 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .ldrSimd .D64 v1 (.PostIndex .sp off) →
      decodePosSpImm? off = some k →
      ClassifyEpilogueWitness inst (.ldrPost (.dreg v1) k)
  | ldrOffD (v1 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .ldrSimd .D64 v1 (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyEpilogueWitness inst (.ldrOff (.dreg v1) k)
  | ldrPostQ (v1 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .ldrSimd .Q128 v1 (.PostIndex .sp off) →
      decodePosSpImm? off = some k →
      ClassifyEpilogueWitness inst (.ldrPost (.qreg v1) k)
  | ldrOffQ (v1 : VReg) (off : BitVec 64) (k : Nat) :
      inst = .ldrSimd .Q128 v1 (.Offset .sp off) →
      decodePosOff? off = some k →
      ClassifyEpilogueWitness inst (.ldrOff (.qreg v1) k)
  | pureInstr :
      isPcIndepPureNoSp inst = true →
      ClassifyEpilogueWitness inst (.pureInstr inst)

private theorem classifyEpilogueInstr_witness {inst : Instr} {op : EpilogueOp}
    (h : classifyEpilogueInstr inst = some op) : ClassifyEpilogueWitness inst op := by
  have hpure (i : Instr) (hp : (if isPcIndepPureNoSp i then some (.pureInstr i) else none) = some op) :
      ClassifyEpilogueWitness i op := by
    split at hp
    · injection hp with heq; subst heq; exact .pureInstr ‹_›
    · cases hp
  cases inst with
  | addSubImm w aop rd rn imm12 shift12 =>
    cases w with
    | W32 => exact hpure _ h
    | W64 =>
      cases aop with
      | SUB | ADDS | SUBS => exact hpure _ h
      | ADD =>
        cases rd with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          cases rn with
          | gpr _ | xzr => exact hpure _ h
          | sp =>
            dsimp only [classifyEpilogueInstr] at h
            split at h
            · injection h with heq; subst heq; exact .addSp imm12 shift12 rfl
            · cases h
  | ldp w signed rt1 rt2 addr =>
    cases w with
    | W32 => exact hpure _ h
    | W64 =>
      cases signed with
      | true => exact hpure _ h
      | false =>
        cases rt1 with
        | sp | xzr => exact hpure _ h
        | gpr i1 =>
          cases rt2 with
          | sp | xzr => exact hpure _ h
          | gpr i2 =>
            cases addr with
            | PostIndex base off =>
              cases base with
              | gpr _ | xzr => exact hpure _ h
              | sp =>
                dsimp only [classifyEpilogueInstr] at h
                split at h; · cases h
                cases hd : decodePosSpImm? off with
                | none => rw [hd] at h; cases h
                | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldpPostGpr i1 i2 off k rfl hd
            | Offset base off =>
              cases base with
              | gpr _ | xzr => exact hpure _ h
              | sp =>
                dsimp only [classifyEpilogueInstr] at h
                split at h; · cases h
                cases hd : decodePosOff? off with
                | none => rw [hd] at h; cases h
                | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldpOffGpr i1 i2 off k rfl hd
            | _ => exact hpure _ h
  | ldr w sz signed rt addr =>
    cases w with
    | W32 => exact hpure _ h
    | W64 =>
      cases sz with
      | B8 | H16 | W32 => exact hpure _ h
      | X64 =>
        cases signed with
        | true => exact hpure _ h
        | false =>
          cases rt with
          | sp | xzr => exact hpure _ h
          | gpr i1 =>
            cases addr with
            | PostIndex base off =>
              cases base with
              | gpr _ | xzr => exact hpure _ h
              | sp =>
                dsimp only [classifyEpilogueInstr] at h
                cases hd : decodePosSpImm? off with
                | none => rw [hd] at h; cases h
                | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldrPostGpr i1 off k rfl hd
            | Offset base off =>
              cases base with
              | gpr _ | xzr => exact hpure _ h
              | sp =>
                dsimp only [classifyEpilogueInstr] at h
                cases hd : decodePosOff? off with
                | none => rw [hd] at h; cases h
                | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldrOffGpr i1 off k rfl hd
            | UnscaledOffset base off =>
              cases base with
              | gpr _ | xzr => exact hpure _ h
              | sp =>
                dsimp only [classifyEpilogueInstr] at h
                cases hd : decodePosOff? off with
                | none => rw [hd] at h; cases h
                | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldrUnscGpr i1 off k rfl hd
            | _ => exact hpure _ h
  | ldpSimd sz v1 v2 addr =>
    cases sz with
    | B8 | H16 | S32 => exact hpure _ h
    | D64 =>
      cases addr with
      | PostIndex base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyEpilogueInstr] at h
          split at h; · cases h
          cases hd : decodePosSpImm? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldpPostD v1 v2 off k rfl hd
      | Offset base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyEpilogueInstr] at h
          split at h; · cases h
          cases hd : decodePosOff? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldpOffD v1 v2 off k rfl hd
      | _ => exact hpure _ h
    | Q128 =>
      cases addr with
      | PostIndex base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyEpilogueInstr] at h
          split at h; · cases h
          cases hd : decodePosSpImm? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldpPostQ v1 v2 off k rfl hd
      | Offset base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyEpilogueInstr] at h
          split at h; · cases h
          cases hd : decodePosOff? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldpOffQ v1 v2 off k rfl hd
      | _ => exact hpure _ h
  | ldrSimd sz v1 addr =>
    cases sz with
    | B8 | H16 | S32 => exact hpure _ h
    | D64 =>
      cases addr with
      | PostIndex base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyEpilogueInstr] at h
          cases hd : decodePosSpImm? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldrPostD v1 off k rfl hd
      | Offset base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyEpilogueInstr] at h
          cases hd : decodePosOff? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldrOffD v1 off k rfl hd
      | _ => exact hpure _ h
    | Q128 =>
      cases addr with
      | PostIndex base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyEpilogueInstr] at h
          cases hd : decodePosSpImm? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldrPostQ v1 off k rfl hd
      | Offset base off =>
        cases base with
        | gpr _ | xzr => exact hpure _ h
        | sp =>
          dsimp only [classifyEpilogueInstr] at h
          cases hd : decodePosOff? off with
          | none => rw [hd] at h; cases h
          | some k => rw [hd] at h; injection h with heq; subst heq; exact .ldrOffQ v1 off k rfl hd
      | _ => exact hpure _ h
  | _ => exact hpure _ h

theorem classifyEpilogue_addSp_sound {inst : Instr} {k : Nat}
    (h : classifyEpilogueInstr inst = some (.addSp k)) (pc : BitVec 64) (rb : MachineRegs) :
    evalPureInstr? pc inst rb = some (pc + 4#64, { rb with sp := rb.sp + BitVec.ofNat 64 k }) ∧
    isCtPureNoEff inst = true ∧ isPureAluBranch inst = true := by
  cases classifyEpilogueInstr_witness h with
  | addSp imm12 shift12 hinst =>
    subst hinst
    refine ⟨?_, rfl, rfl⟩
    dsimp only [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
      MachineRegs.readReg, MachineRegs.writeReg]
    rw [addSubImm_immVal_eq]; rfl

theorem classifyEpilogue_pure_sound {inst pinst : Instr}
    (h : classifyEpilogueInstr inst = some (.pureInstr pinst)) :
    inst = pinst ∧ isPcIndepPureNoSp inst = true := by
  cases classifyEpilogueInstr_witness h with
  | pureInstr hp => exact ⟨rfl, hp⟩

theorem classifyEpilogue_ldpPost_sound {inst : Instr} {r1 r2 : SavedReg} {k : Nat}
    (h : classifyEpilogueInstr inst = some (.ldpPost r1 r2 k))
    (pc : BitVec 64) {rb rb0 : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned inst rb = true ∧
    isDitCovered inst = true ∧
    evalMemReadAddr? pc inst rb = some (rb.sp, r1.byteWidth + r2.byteWidth) ∧
    evalMemReadFinish? pc inst rb (r1.readBytes rb0 ++ r2.readBytes rb0) =
      some (pc + 4#64, applyEpilogueOpRegs rb0 (.ldpPost r1 r2 k) rb) ∧
    evalMemReadEff? pc inst rb =
      some [.memRead rb.sp r1.byteWidth,
            .memRead (rb.sp + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth] := by
  have hsp16 : rb.spAligned = true := (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases classifyEpilogueInstr_witness h with
  | ldpPostGpr i1 i2 off _ hinst hd | ldpPostD i1 i2 off _ hinst hd | ldpPostQ i1 i2 off _ hinst hd =>
    subst hinst
    obtain ⟨hoff, _, _, _⟩ := decodePosSpImm?_eq hd
    refine ⟨by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg]; exact hsp16,
      rfl, ?_, ?_, ?_⟩
    · dsimp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, SavedReg.byteWidth]; try rfl
    · dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
        decodeSimdSizedPure, applyEpilogueOpRegs, SavedReg.readBytes, SavedReg.restoreFrom,
        MachineRegs.readReg64, MemWidth.bytes, SimdMemSize.bytes]
      simp only [Bool.false_eq_true, ↓reduceIte, hoff, writeReg64_sp, writeReg_gpr64_eq_writeGpr,
        word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
        word64OfBytesLE_leBytes64, word128OfBytesLE_append_leBytes128_zero,
        word128OfBytesLE_append_leBytes128_sixteen, word128OfBytesLE_leBytes128,
        writeGpr_with_sp, writeVReg128_with_sp]
    · dsimp only [evalMemReadEff?, evalAddrModePure, pairMemWidth, SavedReg.byteWidth,
        MachineRegs.readReg64]; try rfl

theorem classifyEpilogue_ldrPost_sound {inst : Instr} {r : SavedReg} {k : Nat}
    (h : classifyEpilogueInstr inst = some (.ldrPost r k))
    (pc : BitVec 64) {rb rb0 : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned inst rb = true ∧
    isDitCovered inst = true ∧
    evalMemReadAddr? pc inst rb = some (rb.sp, r.byteWidth) ∧
    evalMemReadFinish? pc inst rb (r.readBytes rb0) =
      some (pc + 4#64, applyEpilogueOpRegs rb0 (.ldrPost r k) rb) ∧
    evalMemReadEff? pc inst rb = some [.memRead rb.sp r.byteWidth] := by
  have hsp16 : rb.spAligned = true := (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases classifyEpilogueInstr_witness h with
  | ldrPostGpr i1 off _ hinst hd | ldrPostD i1 off _ hinst hd | ldrPostQ i1 off _ hinst hd =>
    subst hinst
    obtain ⟨hoff, _, _, _⟩ := decodePosSpImm?_eq hd
    refine ⟨by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg]; exact hsp16,
      rfl, ?_, ?_, ?_⟩
    · dsimp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, SavedReg.byteWidth]; try rfl
    · dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
        decodeSimdSizedPure, applyEpilogueOpRegs, SavedReg.readBytes, SavedReg.restoreFrom,
        MachineRegs.readReg64]
      simp only [hoff, writeReg64_sp, writeReg_gpr64_eq_writeGpr,
        word64OfBytesLE_leBytes64, word128OfBytesLE_leBytes128,
        writeGpr_with_sp, writeVReg128_with_sp]
    · dsimp only [evalMemReadEff?, evalAddrModePure, SavedReg.byteWidth, MachineRegs.readReg64]; try rfl

theorem classifyEpilogue_ldpOff_sound {inst : Instr} {r1 r2 : SavedReg} {so : Nat}
    (h : classifyEpilogueInstr inst = some (.ldpOff r1 r2 so))
    (pc : BitVec 64) {rb rb0 : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned inst rb = true ∧
    isDitCovered inst = true ∧
    evalMemReadAddr? pc inst rb = some (rb.sp + BitVec.ofNat 64 so, r1.byteWidth + r2.byteWidth) ∧
    evalMemReadFinish? pc inst rb (r1.readBytes rb0 ++ r2.readBytes rb0) =
      some (pc + 4#64, applyEpilogueOpRegs rb0 (.ldpOff r1 r2 so) rb) ∧
    evalMemReadEff? pc inst rb =
      some [.memRead (rb.sp + BitVec.ofNat 64 so) r1.byteWidth,
            .memRead ((rb.sp + BitVec.ofNat 64 so) + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth] := by
  have hsp16 : rb.spAligned = true := (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases classifyEpilogueInstr_witness h with
  | ldpOffGpr i1 i2 off _ hinst hd | ldpOffD i1 i2 off _ hinst hd | ldpOffQ i1 i2 off _ hinst hd =>
    subst hinst
    obtain ⟨hoff, _⟩ := decodePosOff?_eq hd
    refine ⟨by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg]; exact hsp16,
      rfl, ?_, ?_, ?_⟩
    · dsimp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, SavedReg.byteWidth]; simp only [hoff]; try rfl
    · dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
        decodeSimdSizedPure, applyEpilogueOpRegs, SavedReg.readBytes, SavedReg.restoreFrom,
        MachineRegs.readReg64, MemWidth.bytes, SimdMemSize.bytes]
      simp only [Bool.false_eq_true, ↓reduceIte, writeReg_gpr64_eq_writeGpr,
        word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
        word64OfBytesLE_leBytes64, word128OfBytesLE_append_leBytes128_zero,
        word128OfBytesLE_append_leBytes128_sixteen, word128OfBytesLE_leBytes128]
    · dsimp only [evalMemReadEff?, evalAddrModePure, pairMemWidth, SavedReg.byteWidth,
        MachineRegs.readReg64]; simp only [hoff]; try rfl

theorem classifyEpilogue_ldrOff_sound {inst : Instr} {r : SavedReg} {so : Nat}
    (h : classifyEpilogueInstr inst = some (.ldrOff r so))
    (pc : BitVec 64) {rb rb0 : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned inst rb = true ∧
    isDitCovered inst = true ∧
    evalMemReadAddr? pc inst rb = some (rb.sp + BitVec.ofNat 64 so, r.byteWidth) ∧
    evalMemReadFinish? pc inst rb (r.readBytes rb0) =
      some (pc + 4#64, applyEpilogueOpRegs rb0 (.ldrOff r so) rb) ∧
    evalMemReadEff? pc inst rb = some [.memRead (rb.sp + BitVec.ofNat 64 so) r.byteWidth] := by
  have hsp16 : rb.spAligned = true := (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  cases classifyEpilogueInstr_witness h with
  | ldrOffGpr i1 off _ hinst hd | ldrUnscGpr i1 off _ hinst hd
  | ldrOffD i1 off _ hinst hd | ldrOffQ i1 off _ hinst hd =>
    subst hinst
    obtain ⟨hoff, _⟩ := decodePosOff?_eq hd
    refine ⟨by dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, checkRegSPAlignedPure, AddrMode.baseReg]; exact hsp16,
      rfl, ?_, ?_, ?_⟩
    · dsimp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, SavedReg.byteWidth]; rw [hoff]
    · dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
        decodeSimdSizedPure, applyEpilogueOpRegs, SavedReg.readBytes, SavedReg.restoreFrom,
        MachineRegs.readReg64]
      simp only [writeReg_gpr64_eq_writeGpr, word64OfBytesLE_leBytes64, word128OfBytesLE_leBytes128]
    · dsimp only [evalMemReadEff?, evalAddrModePure, SavedReg.byteWidth, MachineRegs.readReg64]; rw [hoff]

theorem instrSupportedBy_of_classifyEpilogue {inst : Instr} {op : EpilogueOp}
    (h : classifyEpilogueInstr inst = some op) :
    instrSupportedBy .baseline inst = true := by
  cases classifyEpilogueInstr_witness h with
  | pureInstr hp => exact instrSupportedBy_of_isPcIndepPureNoSp hp
  | _ => subst_vars; rfl

/-! ## 3. Whole-Function CFG Operational Soundness (`checkCfgAbiBytes`) -/

/-- Canonical 64-bit value of tracked ABI register bit `b < 22` in `rb`. -/
@[expose] def readTrackedBit64 (b : Nat) (rb : MachineRegs) : BitVec 64 :=
  match b with
  | 0  => rb.x19 | 1  => rb.x20 | 2  => rb.x21 | 3  => rb.x22 | 4  => rb.x23
  | 5  => rb.x24 | 6  => rb.x25 | 7  => rb.x26 | 8  => rb.x27 | 9  => rb.x28
  | 10 => rb.x29 | 11 => rb.x30 | 12 => rb.sp  | 13 => rb.x18
  | 14 => rb.simd.v8.truncate 64  | 15 => rb.simd.v9.truncate 64
  | 16 => rb.simd.v10.truncate 64 | 17 => rb.simd.v11.truncate 64
  | 18 => rb.simd.v12.truncate 64 | 19 => rb.simd.v13.truncate 64
  | 20 => rb.simd.v14.truncate 64 | 21 => rb.simd.v15.truncate 64
  | _  => 0#64

/-- Memory holds the 8-byte little-endian encoding of tracked bit `b` from `rb0` at `addr`. -/
@[expose] def MemHasTrackedBit (mem : Memory) (addr : BitVec 64) (b : Nat) (rb0 : MachineRegs) :
    Prop :=
  ∀ i : Nat, (hi : i < 8) →
    mem.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 (readTrackedBit64 b rb0))[i]'(by simp; omega)

/-- Concrete operational meaning of an abstract `AbsFrameState` relative to entry `(sp0, rb0)`.
    Note: bit `12` (`sp`) is tracked exactly by `s.sp = sp0 - BitVec.ofNat 64 st.spDelta`, while
    all other tracked callee-saved/LR bits `b < 22, b ≠ 12` are tracked in `st.regs[b]`. -/
@[expose] def AbsFrameMatches (sp0 : BitVec 64) (rb0 : MachineRegs) (st : AbsFrameState)
    (s : State) : Prop :=
  st.regs.length = 22 ∧
  s.sp = sp0 - BitVec.ofNat 64 st.spDelta ∧
  ∀ b : Nat, b < 22 → b ≠ 12 →
    ((st.getBit b).isOrig = true → RegMatchesBit b rb0 (MachineRegs.ofState s)) ∧
    (∀ negOff, (st.getBit b).savedNegOff? = some negOff →
      8 ≤ negOff ∧ negOff ≤ st.spDelta ∧ MemHasTrackedBit s.mem (sp0 - BitVec.ofNat 64 negOff) b rb0)

private theorem absRegStatus_le_isOrig {a b : AbsRegStatus}
    (hle : AbsRegStatus.le a b = true) (hb : b.isOrig = true) : a.isOrig = true := by
  cases a <;> cases b <;>
    simp [AbsRegStatus.le, AbsRegStatus.join, AbsRegStatus.isOrig] at hle hb ⊢
  · split at hle <;> cases hle

private theorem absRegStatus_le_savedNegOff {a b : AbsRegStatus} {negOff : Nat}
    (hle : AbsRegStatus.le a b = true) (hb : b.savedNegOff? = some negOff) :
    a.savedNegOff? = some negOff := by
  cases a <;> cases b <;>
    simp [AbsRegStatus.le, AbsRegStatus.join, AbsRegStatus.savedNegOff?] at hle hb ⊢
  all_goals
    subst hb
    split at hle
    · assumption
    · cases hle

/-- Lattice monotonicity: weakening `st1 ⊑ st2` preserves `AbsFrameMatches`. -/
theorem absFrameMatches_mono {sp0 : BitVec 64} {rb0 : MachineRegs} {st1 st2 : AbsFrameState}
    {s : State} (hle : AbsFrameState.le st1 st2 = true) (hm : AbsFrameMatches sp0 rb0 st1 s) :
    AbsFrameMatches sp0 rb0 st2 s := by
  unfold AbsFrameState.le at hle
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, id_eq] at hle
  obtain ⟨⟨⟨hsp, hl1⟩, hl2⟩, hall⟩ := hle
  rcases hm with ⟨_, hspEq, hregs⟩
  refine ⟨hl2, hsp ▸ hspEq, fun b hb hb12 => ?_⟩
  have hble : AbsRegStatus.le (st1.getBit b) (st2.getBit b) = true := by
    have hb1 : b < st1.regs.length := by omega
    have hb2 : b < st2.regs.length := by omega
    have hmem : AbsRegStatus.le st1.regs[b] st2.regs[b] ∈
        List.zipWith AbsRegStatus.le st1.regs st2.regs := by
      rw [List.mem_iff_getElem]
      exact ⟨b, by rw [List.length_zipWith]; omega, by simp⟩
    have h1 := hall _ hmem
    simpa [AbsFrameState.getBit, List.getD_eq_getElem?_getD, hb1, hb2] using h1
  obtain ⟨horig1, hsave1⟩ := hregs b hb hb12
  exact ⟨fun ho2 => horig1 (absRegStatus_le_isOrig hble ho2),
    fun negOff hs2 => hsp ▸ hsave1 negOff (absRegStatus_le_savedNegOff hble hs2)⟩

/-- Entry state `s0` satisfies `AbsFrameMatches s0.sp (MachineRegs.ofState s0) AbsFrameState.entry s0`. -/
theorem absFrameMatches_entry (s0 : State) :
    AbsFrameMatches s0.sp (MachineRegs.ofState s0) AbsFrameState.entry s0 := by
  refine ⟨by decide, by simp [AbsFrameState.entry], fun b hb _ => ⟨fun _ => ?_, fun _ hs => ?_⟩⟩
  · match b with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
    | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => rfl
    | _ + 22 => omega
  · have hget : AbsFrameState.entry.getBit b = .orig := by
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
      | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => rfl
      | _ + 22 => omega
    rw [hget] at hs; cases hs

/-- At a `RET x30` instruction, `st.retOk flavor = true` combined with `AbsFrameMatches` directly
    certifies `s'.pc = rb0.x30`, `s'.sp = sp0`, and `CalleeSavedPreservedFor flavor rb0 (ofState s')`. -/
theorem ret_sound_of_absFrameMatches {flavor : AbiFlavor} {sp0 : BitVec 64}
    {rb0 : MachineRegs} {st : AbsFrameState} {s : State}
    (hsp0 : rb0.sp = sp0)
    (hret : st.retOk flavor = true)
    (hm : AbsFrameMatches sp0 rb0 st s) :
    let s' := execInstPure (.ret (.gpr 30#5)) s
    s'.pc = rb0.x30 ∧
    s'.sp = sp0 ∧
    CalleeSavedPreservedFor flavor rb0 (MachineRegs.ofState s') := by
  unfold AbsFrameState.retOk at hret
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hret
  obtain ⟨⟨hspDelta, _⟩, hall⟩ := hret
  rcases hm with ⟨_, hspEq, hregs⟩
  have hsp : s.sp = sp0 := by simpa [hspDelta] using hspEq
  have hrb_eq : MachineRegs.ofState (execInstPure (.ret (.gpr 30#5)) s) = MachineRegs.ofState s := by
    cases s; rfl
  have hpc_eq : (execInstPure (.ret (.gpr 30#5)) s).pc = (MachineRegs.ofState s).x30 := rfl
  have hmask : RegsMatchMask (flavorRetMask flavor) rb0 (MachineRegs.ofState s) := by
    intro b hb hbit
    by_cases hb12 : b = 12
    · subst hb12; show s.sp = rb0.sp; rw [hsp, hsp0]
    · have hreq : ((flavorRetMask flavor &&& (~~~spMask)).getLsbD b) = true := by
        rw [BitVec.getLsbD_and, hbit, BitVec.getLsbD_not]
        have hlt : b < 24 := by omega
        have hspb : spMask.getLsbD b = false := by
          simpa [spMask, bitMask_getLsbD 12 b (by omega) hlt] using hb12
        simp [hlt]
        exact hspb
      have horig := (hall b hb).resolve_left (by simp [hreq])
      exact (hregs b hb hb12).1 horig
  have hx30 : (MachineRegs.ofState s).x30 = rb0.x30 :=
    hmask 11 (by omega) (by cases flavor <;> decide)
  have hcs : CalleeSavedPreservedFor flavor rb0 (MachineRegs.ofState s) :=
    calleeSavedPreservedFor_of_regsMatchMask
      (regsMatchMask_mono (by cases flavor <;> decide) hmask)
  dsimp only
  refine ⟨by rw [hpc_eq, hx30], hsp, by rw [hrb_eq]; exact hcs⟩

/-- Concrete AArch64 intra-function execution step for `checkCfgAbiBytes_reach_sound`:
    - `exec`: a single real `Arm64.execInstPure inst s` transition fetched from `bytes` at `off`,
      requiring `s.pc = base + off`, non-faulting (`status = .Running`), and—only when
      `cfgIsNonSpMemWrite inst = true`—disjointness of the store from the active frame
      `[sp0 - (sp0 - s.sp), sp0)`.
    - `call`: a `BL`/`BLR` call summary returning to `base + (off + 4)` whose callee preserves
      `CalleeSavedPreservedFor flavor` and leaves the caller's active frame `[sp0 - (sp0 - s.sp), sp0)`
      unchanged. -/
inductive CfgExecStep (base : BitVec 64) (bytes : List (BitVec 8)) (flavor : AbiFlavor)
    (sp0 : BitVec 64) : (Nat × State) → (Nat × State) → Prop where
  | exec {off nextOff : Nat} {inst : Instr} {s : State}
      (hdec : decodeAtBytes bytes off = some inst)
      (hpc : s.pc = base + BitVec.ofNat 64 off)
      (hrun : s.status = .Running)
      (hnotCall : ∀ d, inst ≠ .bl d)
      (hnotCallR : ∀ r, inst ≠ .blr r)
      (hnotRet : ∀ r, inst ≠ .ret r)
      (hnextOk : (execInstPure inst s).status = .Running)
      (hnextPc : (execInstPure inst s).pc = base + BitVec.ofNat 64 nextOff)
      (hnextLt : nextOff < bytes.length)
      (hframeDisj : cfgIsNonSpMemWrite inst = true →
        ∀ a : BitVec 64,
          (∃ k : Nat, k < (sp0 - s.sp).toNat ∧ a = sp0 - BitVec.ofNat 64 (k + 1)) →
          (execInstPure inst s).mem.read8 a = s.mem.read8 a) :
      CfgExecStep base bytes flavor sp0 (off, s) (nextOff, execInstPure inst s)
  | call {off : Nat} {inst : Instr} {s s' : State}
      (hdec : decodeAtBytes bytes off = some inst)
      (hisCall : (∃ d, inst = .bl d) ∨ (∃ r, inst = .blr r))
      (hpc : s.pc = base + BitVec.ofNat 64 off)
      (hrun : s.status = .Running)
      (hrun' : s'.status = .Running)
      (hpc' : s'.pc = base + BitVec.ofNat 64 (off + 4))
      (hcs : CalleeSavedPreservedFor flavor (MachineRegs.ofState s) (MachineRegs.ofState s'))
      (hmem : ∀ a : BitVec 64,
        (∃ k : Nat, k < (sp0 - s.sp).toNat ∧ a = sp0 - BitVec.ofNat 64 (k + 1)) →
        s'.mem.read8 a = s.mem.read8 a) :
      CfgExecStep base bytes flavor sp0 (off, s) (off + 4, s')

/-- Reflexive-transitive closure of `CfgExecStep` directly over concrete AArch64 `State`s. -/
inductive CfgExecReach (base : BitVec 64) (bytes : List (BitVec 8)) (flavor : AbiFlavor)
    (sp0 : BitVec 64) : Nat → State → Nat → State → Prop where
  | refl (off : Nat) (s : State) : CfgExecReach base bytes flavor sp0 off s off s
  | step {off midOff endOff : Nat} {s s1 s2 : State}
      (hstep : CfgExecStep base bytes flavor sp0 (off, s) (midOff, s1))
      (hrest : CfgExecReach base bytes flavor sp0 midOff s1 endOff s2) :
      CfgExecReach base bytes flavor sp0 off s endOff s2

/-! ### ISA-Level Transfer Soundness Helpers for `cfgTransferInstr` -/

private theorem untagDataAddr_eq_of_lt55 (s : State) {addr : BitVec 64}
    (h : addr.toNat < 2 ^ 55) : s.untagDataAddr addr = addr := by
  unfold CpuState.untagDataAddr
  split
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h56 : i < 56
    · have hmask : (0x00ffffffffffffff#64).getLsbD i = true := by
        have hlt : i < 64 := hi
        rw [BitVec.getLsbD_ofNat]
        simp only [hlt, decide_true, Bool.true_and, Nat.testBit]
        have : i < 56 := h56
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
        | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
        | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 => decide
        | _ + 56 => omega
      rw [hmask, Bool.and_true]
    · have hzero : addr.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        apply Nat.testBit_lt_two_pow
        have : 2 ^ 55 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hzero, Bool.false_and]
  · rfl

private theorem sub_toNat_lt55 {sp0 : BitVec 64} {n : Nat}
    (hlo : n ≤ sp0.toNat) (hhi : sp0.toNat < 2 ^ 48) :
    (sp0 - BitVec.ofNat 64 n).toNat < 2 ^ 55 := by
  have h1 : (sp0 - BitVec.ofNat 64 n).toNat = sp0.toNat - n := by
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat]; omega
    · simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega
  omega

private theorem frame_addr_lt55 {sp0 : BitVec 64} {d so : Nat}
    (hlo : d ≤ sp0.toNat) (hhi : sp0.toNat < 2 ^ 48) (hso : so ≤ d) :
    ((sp0 - BitVec.ofNat 64 d) + BitVec.ofNat 64 so).toNat < 2 ^ 55 := by
  have heq : (sp0 - BitVec.ofNat 64 d) + BitVec.ofNat 64 so = sp0 - BitVec.ofNat 64 (d - so) := by
    have := sp_sub_add_frame_eq sp0 (cur := d) (frame := d) (off := so) (Nat.le_refl d)
    simp only [Nat.sub_self, Nat.zero_add] at this
    have h2 : sp0 - BitVec.ofNat 64 (d - so) = (sp0 - BitVec.ofNat 64 d) + BitVec.ofNat 64 so := by
      have hsub := sp_sub_add_frame_eq sp0 (cur := d - so) (frame := d) (off := 0) (by omega)
      simp only [BitVec.add_zero, Nat.add_zero] at hsub
      have hds : d - (d - so) = so := by omega
      rwa [hds] at hsub
    exact h2.symm
  rw [heq]
  exact sub_toNat_lt55 (by omega) hhi

private theorem sp_sub_add_eq_sub {sp0 : BitVec 64} {d so : Nat} (hso : so ≤ d) :
    (sp0 - BitVec.ofNat 64 d) + BitVec.ofNat 64 so = sp0 - BitVec.ofNat 64 (d - so) := by
  have hsub := sp_sub_add_frame_eq sp0 (cur := d - so) (frame := d) (off := 0) (by omega)
  simp only [BitVec.add_zero, Nat.add_zero] at hsub
  have hds : d - (d - so) = so := by omega
  rw [hds] at hsub
  exact hsub.symm

private theorem bv64_sub_sub_cancel (a b : BitVec 64) : a - (a - b) = b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  rw [BitVec.add_comm (-a) b, ← BitVec.add_assoc, BitVec.add_comm a b,
    BitVec.add_assoc, bv64_add_neg_self, BitVec.add_zero]

private theorem bv64_add_sub_cancel (a b : BitVec 64) : (a + b) - a = b := by
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_comm a b, BitVec.add_assoc, bv64_add_neg_self, BitVec.add_zero]

private theorem frame_byte_in_active {sp0 : BitVec 64} {d negOff i : Nat}
    (hd_lt : d < 2 ^ 48) (h8 : 8 ≤ negOff) (hle : negOff ≤ d) (hi : i < 8) :
    ∃ k : Nat, k < (sp0 - (sp0 - BitVec.ofNat 64 d)).toNat ∧
      (sp0 - BitVec.ofNat 64 negOff) + BitVec.ofNat 64 i = sp0 - BitVec.ofNat 64 (k + 1) := by
  have hsp : sp0 - (sp0 - BitVec.ofNat 64 d) = BitVec.ofNat 64 d :=
    bv64_sub_sub_cancel sp0 (BitVec.ofNat 64 d)
  rw [hsp]
  have hd_toNat : (BitVec.ofNat 64 d).toNat = d := by
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨negOff - i - 1, by omega, ?_⟩
  have heq := sp_sub_add_eq_sub (sp0 := sp0) (d := negOff) (so := i) (by omega)
  rw [heq]
  congr 1; congr 1; omega

private theorem mem_read64_eq_of_memHasTrackedBit {mem : Memory} {addr : BitVec 64}
    {b : Nat} {rb0 : MachineRegs} (h : MemHasTrackedBit mem addr b rb0) :
    mem.read64 addr = readTrackedBit64 b rb0 := by
  have h1 := mem_readSized_zero mem addr (leBytes64 (readTrackedBit64 b rb0))
    (fun i hi => by
      have hi8 : i < 8 := by simp [leBytes64] at hi; exact hi
      exact h i hi8)
    .X64 false (by simp [leBytes64])
  simpa [Arm64.Mem.readSized, decodeMemSizedPure, AtomSep.Pure.word64OfBytesLE_leBytes64] using h1

private theorem memHasTrackedBit_writeBytes_self (mem : Memory) (addr : BitVec 64)
    (b : Nat) (rb0 : MachineRegs) :
    MemHasTrackedBit (mem.writeBytes addr (leBytes64 (readTrackedBit64 b rb0))) addr b rb0 := by
  intro i hi
  have hpt := AtomSep.writeBytes_pointwise mem addr (leBytes64 (readTrackedBit64 b rb0))
    (by simp [leBytes64]) (addr + BitVec.ofNat 64 i)
  have hdiff : (addr + BitVec.ofNat 64 i - addr) = BitVec.ofNat 64 i :=
    bv64_add_sub_cancel addr (BitVec.ofNat 64 i)
  have hidx : (addr + BitVec.ofNat 64 i - addr).toNat = i := by
    rw [hdiff]; simp only [BitVec.toNat_ofNat]; omega
  have hlt : (addr + BitVec.ofNat 64 i - addr).toNat < (leBytes64 (readTrackedBit64 b rb0)).length := by
    rw [hidx]; simp [leBytes64]; omega
  simp only [hlt, ↓reduceDIte] at hpt
  simpa [hidx] using hpt.1

private theorem memHasTrackedBit_writeBytes_disj (mem : Memory) {waddr saddr : BitVec 64}
    {bs : List (BitVec 8)} {b : Nat} {rb0 : MachineRegs}
    (hlen : bs.length ≤ 2 ^ 64)
    (hdisj : ∀ i < 8, ¬ (saddr + BitVec.ofNat 64 i - waddr).toNat < bs.length)
    (h : MemHasTrackedBit mem saddr b rb0) :
    MemHasTrackedBit (mem.writeBytes waddr bs) saddr b rb0 := by
  intro i hi
  have hpt := AtomSep.writeBytes_pointwise mem waddr bs hlen (saddr + BitVec.ofNat 64 i)
  have hnd : ¬ (saddr + BitVec.ofNat 64 i - waddr).toNat < bs.length := hdisj i hi
  simp only [hnd, ↓reduceDIte] at hpt
  have hr : (mem.writeBytes waddr bs).read8 (saddr + BitVec.ofNat 64 i) =
      mem.read8 (saddr + BitVec.ofNat 64 i) := by
    unfold AsmCore.Mem.read8; rw [hpt]
  rw [hr]; exact h i hi

private theorem slot_disj_of_negOff {sp0 : BitVec 64} {negOff width o : Nat}
    (hw : width ≤ negOff) (ho8 : 8 ≤ o) (hhi : negOff < 2 ^ 48) (ho_hi : o < 2 ^ 48)
    (hsep : o ≤ negOff - width ∨ negOff ≤ o - 8) :
    ∀ i < 8, ¬ ((sp0 - BitVec.ofNat 64 o) + BitVec.ofNat 64 i - (sp0 - BitVec.ofNat 64 negOff)).toNat < width := by
  intro i hi
  have hdiff :
      (sp0 - BitVec.ofNat 64 o) + BitVec.ofNat 64 i - (sp0 - BitVec.ofNat 64 negOff) =
      BitVec.ofNat 64 (negOff + i) - BitVec.ofNat 64 o := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.ofNat_add]
    rw [BitVec.add_comm sp0 (-BitVec.ofNat 64 o)]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm (BitVec.ofNat 64 i) (-sp0 + BitVec.ofNat 64 negOff)]
    rw [BitVec.add_assoc (-sp0), ← BitVec.add_assoc sp0 (-sp0), bv64_add_neg_self, BitVec.zero_add]
    rw [BitVec.add_comm (-BitVec.ofNat 64 o), BitVec.add_assoc]
  rw [hdiff]
  rcases hsep with hle | hge
  · have hge_ni : o ≤ negOff + i := by omega
    have hto : (BitVec.ofNat 64 (negOff + i) - BitVec.ofNat 64 o).toNat = negOff + i - o := by
      rw [BitVec.toNat_sub_of_le]
      · simp only [BitVec.toNat_ofNat]; omega
      · simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega
    omega
  · have hlt_ni : negOff + i < o := by omega
    have hto : (BitVec.ofNat 64 (negOff + i) - BitVec.ofNat 64 o).toNat =
        2 ^ 64 - (o - (negOff + i)) := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have h1 : (negOff + i) % 2 ^ 64 = negOff + i := Nat.mod_eq_of_lt (by omega)
      have h2 : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
    omega

private theorem ofState_advancePC (s : State) :
    MachineRegs.ofState s.advancePC = MachineRegs.ofState s := by
  cases s; rfl

private theorem ofState_setPC (s : State) (pc : BitVec 64) :
    MachineRegs.ofState (s.setPC pc) = MachineRegs.ofState s := by
  cases s; rfl

private theorem ofState_storeMem (s : State) (m : Memory) :
    MachineRegs.ofState (s.storeMem m) = MachineRegs.ofState s := by
  cases s; rfl

private theorem ofState_setPState (s : State) (ps : PState) :
    MachineRegs.ofState (s.setPState ps) = { MachineRegs.ofState s with pstate := ps } := by
  cases s; rfl

private theorem ofState_setDit (s : State) (d : Bool) :
    MachineRegs.ofState (s.setDit d) = MachineRegs.ofState s := by
  cases s; rfl

private theorem ofState_setFpcr (s : State) (v : BitVec 32) :
    MachineRegs.ofState (s.setFpcr v) = MachineRegs.ofState s := by
  cases s; rfl

private theorem ofState_setFpsr (s : State) (v : BitVec 32) :
    MachineRegs.ofState (s.setFpsr v) = { MachineRegs.ofState s with fpsr := v } := by
  cases s; rfl

private theorem ofState_writeReg (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    MachineRegs.ofState (s.writeReg w r v) = (MachineRegs.ofState s).writeReg w r v := by
  cases s; cases w <;> cases r with
  | gpr idx => cases idx using bv5_elim <;> rfl
  | sp | xzr => rfl

private theorem ofState_writeReg64 (s : State) (r : Reg) (v : BitVec 64) :
    MachineRegs.ofState (s.writeReg64 r v) = (MachineRegs.ofState s).writeReg64 r v :=
  ofState_writeReg s .W64 r v

private theorem ofState_writeVReg128 (s : State) (i : BitVec 5) (v : BitVec 128) :
    MachineRegs.ofState (s.writeVReg128 i v) = (MachineRegs.ofState s).writeVReg128 i v := by
  cases s; cases i using bv5_elim <;> rfl

private theorem readGpr_ofState (s : State) (idx : BitVec 5) :
    s.readReg64 (.gpr idx) = (MachineRegs.ofState s).readGpr idx := by
  cases s; cases idx using bv5_elim <;> rfl

private theorem readVReg128_ofState (s : State) (idx : BitVec 5) :
    s.readVReg128 idx = (MachineRegs.ofState s).readVReg128 idx := by
  cases s; cases idx using bv5_elim <;> rfl

private theorem readTrackedBit64_eq_of_regMatchesBit {b : Nat} {rb0 rb : MachineRegs}
    (hb : b < 22) (h : RegMatchesBit b rb0 rb) :
    readTrackedBit64 b rb = readTrackedBit64 b rb0 := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => exact h
  | _ + 22 => omega

private theorem readGpr_eq_readTrackedBit64 {idx : BitVec 5} {b : Nat} (rb : MachineRegs)
    (hb : SavedReg.bitIdx? (.gpr idx) = some b) :
    rb.readGpr idx = readTrackedBit64 b rb := by
  cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hb <;> (subst hb; rfl)

private theorem readVReg64_eq_readTrackedBit64 {idx : BitVec 5} {b : Nat} (rb : MachineRegs)
    (hb : SavedReg.bitIdx? (.dreg idx) = some b) :
    (rb.readVReg128 idx).truncate 64 = readTrackedBit64 b rb := by
  cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hb <;> (subst hb; rfl)

private theorem savedReg_bitIdx_lt22 {r : SavedReg} {b : Nat} (h : r.bitIdx? = some b) : b < 22 := by
  cases r with
  | gpr idx => cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at h <;> omega
  | dreg idx | qreg idx => cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at h <;> omega

private theorem savedReg_bitIdx_ne12 {r : SavedReg} {b : Nat} (h : r.bitIdx? = some b) : b ≠ 12 := by
  cases r with
  | gpr idx => cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at h <;> omega
  | dreg idx | qreg idx => cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at h <;> omega

private theorem state_writeReg_pc (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).pc = s.pc := by
  cases s; cases w <;> cases r with
  | gpr idx => cases idx using bv5_elim <;> rfl
  | sp | xzr => rfl

private theorem state_writeReg_mem (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  cases s; cases w <;> cases r with
  | gpr idx => cases idx using bv5_elim <;> rfl
  | sp | xzr => rfl

private theorem state_writeReg64_pc (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).pc = s.pc := state_writeReg_pc s .W64 r v

private theorem state_writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := state_writeReg_mem s .W64 r v

private theorem state_writeReg32_pc (s : State) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).pc = s.pc := state_writeReg_pc s .W64 r (v.zeroExtend 64)

private theorem state_writeReg32_mem (s : State) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := state_writeReg_mem s .W64 r (v.zeroExtend 64)

private theorem state_writeVReg128_pc (s : State) (v : VReg) (val : BitVec 128) :
    (s.writeVReg128 v val).pc = s.pc := by
  cases s; cases v using bv5_elim <;> rfl

private theorem state_writeVReg128_sp (s : State) (v : VReg) (val : BitVec 128) :
    (s.writeVReg128 v val).sp = s.sp := by
  cases s; cases v using bv5_elim <;> rfl

private theorem state_writeVReg128_mem (s : State) (v : VReg) (val : BitVec 128) :
    (s.writeVReg128 v val).mem = s.mem := by
  cases s; cases v using bv5_elim <;> rfl

private theorem state_writeReg_comm_sp (s : State) (r : BitVec 5) (v spv : BitVec 64) :
    (s.writeReg64 .sp spv).writeReg .W64 (.gpr r) v =
    (s.writeReg .W64 (.gpr r) v).writeReg64 .sp spv := by
  cases s; cases r using bv5_elim <;> rfl

private theorem absFrameState_getBit_setBit (st : AbsFrameState) (hlen : st.regs.length = 22)
    (b b' : Nat) (hb : b < 22) (v : AbsRegStatus) :
    (st.setBit b v).getBit b' = if b' = b then v else st.getBit b' := by
  unfold AbsFrameState.getBit AbsFrameState.setBit
  by_cases heq : b' = b
  · subst heq
    simp [List.getD_eq_getElem?_getD, hlen, hb]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq), heq]

private theorem absFrameState_setBit_length (st : AbsFrameState) (b : Nat) (v : AbsRegStatus) :
    (st.setBit b v).regs.length = st.regs.length := by
  simp [AbsFrameState.setBit]

private theorem absFrameState_clobberMask_length (st : AbsFrameState) (wm : AbiRegMask) :
    (st.clobberMask wm).regs.length = st.regs.length := by
  simp [AbsFrameState.clobberMask]

private theorem absFrameState_clobberMask_getBit (st : AbsFrameState) (hlen : st.regs.length = 22)
    (wm : AbiRegMask) (b : Nat) (hb : b < 22) :
    (st.clobberMask wm).getBit b =
      if wm.getLsbD b then
        match st.getBit b with
        | .orig => .clobbered
        | .both o => .savedAt o
        | s => s
      else st.getBit b := by
  unfold AbsFrameState.clobberMask AbsFrameState.getBit
  have hb' : b < st.regs.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hb',
    Option.map_some, Option.getD_some]
  cases st.regs[b] <;> simp

private theorem absFrameMatches_clobberMask {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s s' : State} {wm : AbiRegMask}
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hsp : s'.sp = s.sp)
    (hregs : RegsMatchMask (~~~wm) (MachineRegs.ofState s) (MachineRegs.ofState s'))
    (hmem : ∀ b negOff, b < 22 → b ≠ 12 → (st.getBit b).savedNegOff? = some negOff →
      MemHasTrackedBit s'.mem (sp0 - BitVec.ofNat 64 negOff) b rb0) :
    AbsFrameMatches sp0 rb0 (st.clobberMask wm) s' := by
  rcases hm with ⟨hlen, hspEq, hbits⟩
  refine ⟨by rw [absFrameState_clobberMask_length, hlen], by rw [hsp, hspEq]; rfl, fun b hb hb12 => ?_⟩
  rw [absFrameState_clobberMask_getBit st hlen wm b hb]
  obtain ⟨horig, hsave⟩ := hbits b hb hb12
  constructor
  · intro ho
    by_cases hw : wm.getLsbD b = true
    · simp only [hw, ↓reduceIte] at ho
      cases hget : st.getBit b <;> simp [hget, AbsRegStatus.isOrig] at ho
    · have hwf : wm.getLsbD b = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.false_eq_true, ↓reduceIte] at ho
      have h1 := horig ho
      have hnot : (~~~wm).getLsbD b = true := by
        rw [BitVec.getLsbD_not, hwf]; simp [show b < 24 by omega]
      have h2 := hregs b hb hnot
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
      | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => exact h2.trans h1
      | _ + 22 => omega
  · intro negOff hs
    have hsOld : (st.getBit b).savedNegOff? = some negOff := by
      by_cases hw : wm.getLsbD b = true
      · simp only [hw, ↓reduceIte] at hs
        cases hget : st.getBit b <;> simp [hget, AbsRegStatus.savedNegOff?] at hs ⊢ <;> exact hs
      · have hwf : wm.getLsbD b = false := Bool.eq_false_iff.mpr hw
        simpa [hwf] using hs
    obtain ⟨h8, hle, _⟩ := hsave negOff hsOld
    exact ⟨h8, hle, hmem b negOff hb hb12 hsOld⟩

private theorem absFrameMatches_invalidateSlotRange {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s : State} {negOff width : Nat} {bs : List (BitVec 8)}
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hlen_bs : bs.length = width)
    (hw : width ≤ negOff) (hhi : negOff < 2 ^ 48) (hd_hi : st.spDelta < 2 ^ 48) :
    AbsFrameMatches sp0 rb0 (st.invalidateSlotRange negOff width)
      (s.storeMem (s.mem.writeBytes (sp0 - BitVec.ofNat 64 negOff) bs)) := by
  rcases hm with ⟨hlen, hspEq, hbits⟩
  refine ⟨by simp [AbsFrameState.invalidateSlotRange, hlen], hspEq, fun b hb hb12 => ?_⟩
  have hget : (st.invalidateSlotRange negOff width).getBit b =
      match st.getBit b with
      | .savedAt o => if o ≤ negOff - width || negOff ≤ o - 8 then .savedAt o else .clobbered
      | .both o => if o ≤ negOff - width || negOff ≤ o - 8 then .both o else .orig
      | x => x := by
    unfold AbsFrameState.invalidateSlotRange AbsFrameState.getBit
    have hb' : b < st.regs.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb',
      Option.map_some, Option.getD_some]
    rfl
  rw [hget]
  obtain ⟨horig, hsave⟩ := hbits b hb hb12
  constructor
  · intro ho
    rw [ofState_storeMem]
    cases hst : st.getBit b with
    | orig => exact horig (by simp [hst, AbsRegStatus.isOrig])
    | both o => exact horig (by simp [hst, AbsRegStatus.isOrig])
    | savedAt o =>
      rw [hst] at ho; dsimp only at ho; split at ho <;> simp [AbsRegStatus.isOrig] at ho
    | clobbered => rw [hst] at ho; simp [AbsRegStatus.isOrig] at ho
  · intro o hs
    have hok : (st.getBit b).savedNegOff? = some o ∧ (o ≤ negOff - width ∨ negOff ≤ o - 8) := by
      cases hst : st.getBit b with
      | savedAt o' =>
        rw [hst] at hs; dsimp only at hs
        split at hs
        · rename_i hcond
          simp only [AbsRegStatus.savedNegOff?, Option.some.injEq] at hs
          subst hs
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          exact ⟨by simp [AbsRegStatus.savedNegOff?], hcond⟩
        · simp [AbsRegStatus.savedNegOff?] at hs
      | both o' =>
        rw [hst] at hs; dsimp only at hs
        split at hs
        · rename_i hcond
          simp only [AbsRegStatus.savedNegOff?, Option.some.injEq] at hs
          subst hs
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          exact ⟨by simp [AbsRegStatus.savedNegOff?], hcond⟩
        · simp [AbsRegStatus.savedNegOff?] at hs
      | orig => rw [hst] at hs; simp [AbsRegStatus.savedNegOff?] at hs
      | clobbered => rw [hst] at hs; simp [AbsRegStatus.savedNegOff?] at hs
    obtain ⟨h8, hle, hmem⟩ := hsave o hok.1
    refine ⟨h8, hle, ?_⟩
    exact memHasTrackedBit_writeBytes_disj s.mem (by omega)
      (fun i hi => by
        rw [hlen_bs]
        exact slot_disj_of_negOff hw h8 hhi (by omega) hok.2 i hi)
      hmem

private theorem absFrameMatches_recordSave {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s : State} {b negOff : Nat}
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hb : b < 22) (h8 : 8 ≤ negOff) (hle : negOff ≤ st.spDelta)
    (hmem : (st.getBit b).isOrig = true → MemHasTrackedBit s.mem (sp0 - BitVec.ofNat 64 negOff) b rb0) :
    AbsFrameMatches sp0 rb0 (st.recordSave b negOff) s := by
  unfold AbsFrameState.recordSave
  dsimp only
  split
  · rename_i horig
    rcases hm with ⟨hlen, hspEq, hbits⟩
    refine ⟨by rw [absFrameState_setBit_length, hlen], hspEq, fun b' hb' hb'12 => ?_⟩
    rw [absFrameState_getBit_setBit st hlen b b' hb]
    by_cases heq : b' = b
    · subst heq; simp only [↓reduceIte, AbsRegStatus.isOrig, AbsRegStatus.savedNegOff?, Option.some.injEq]
      exact ⟨fun _ => (hbits b' hb' hb'12).1 horig, fun o ho => by subst ho; exact ⟨h8, hle, hmem horig⟩⟩
    · simp only [heq, ↓reduceIte]
      exact hbits b' hb' hb'12
  · exact hm

private theorem absFrameMatches_recordRestore_aux {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s s' : State} {b negOff : Nat}
    (hm : AbsFrameMatches sp0 rb0 st s) (hb : b < 22)
    (hsp' : s'.sp = s.sp) (hmem' : s'.mem = s.mem)
    (hother : ∀ b' < 22, b' ≠ b → RegMatchesBit b' (MachineRegs.ofState s) (MachineRegs.ofState s'))
    (hself : MemHasTrackedBit s.mem (sp0 - BitVec.ofNat 64 negOff) b rb0 →
      RegMatchesBit b rb0 (MachineRegs.ofState s')) :
    AbsFrameMatches sp0 rb0 (st.recordRestore b negOff) s' := by
  rcases hm with ⟨hlen, hspEq, hbits⟩
  have hstep (v : AbsRegStatus)
      (hv : b ≠ 12 → (v.isOrig = true → RegMatchesBit b rb0 (MachineRegs.ofState s')) ∧
        (∀ o, v.savedNegOff? = some o → 8 ≤ o ∧ o ≤ st.spDelta ∧
          MemHasTrackedBit s'.mem (sp0 - BitVec.ofNat 64 o) b rb0)) :
      AbsFrameMatches sp0 rb0 (st.setBit b v) s' := by
    refine ⟨by rw [absFrameState_setBit_length, hlen], by rw [hsp', hspEq]; rfl, fun b' hb' hb'12 => ?_⟩
    rw [absFrameState_getBit_setBit st hlen b b' hb]
    by_cases heq : b' = b
    · subst heq; simp only [↓reduceIte]; exact hv hb'12
    · simp only [heq, ↓reduceIte]
      obtain ⟨horig, hsave⟩ := hbits b' hb' hb'12
      exact ⟨fun ho => regMatchesBit_trans hb' (horig ho) (hother b' hb' heq),
        fun o' hs' => by rw [hmem']; exact hsave o' hs'⟩
  unfold AbsFrameState.recordRestore
  cases hst : st.getBit b with
  | savedAt o =>
    by_cases ho : o = negOff
    · subst ho
      simp only [beq_self_eq_true, ↓reduceIte]
      exact hstep (.both o) fun hb12 => by
        obtain ⟨h8, hle, hmb⟩ := (hbits b hb hb12).2 o (by simp [hst, AbsRegStatus.savedNegOff?])
        exact ⟨fun _ => hself hmb, fun o' ho' => by
          simp only [AbsRegStatus.savedNegOff?, Option.some.injEq] at ho'
          subst ho'; rw [hmem']; exact ⟨h8, hle, hmb⟩⟩
    · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
      exact hstep .clobbered fun _ => by simp [AbsRegStatus.isOrig, AbsRegStatus.savedNegOff?]
  | both o =>
    by_cases ho : o = negOff
    · subst ho
      simp only [beq_self_eq_true, ↓reduceIte]
      exact hstep (.both o) fun hb12 => by
        obtain ⟨h8, hle, hmb⟩ := (hbits b hb hb12).2 o (by simp [hst, AbsRegStatus.savedNegOff?])
        exact ⟨fun _ => hself hmb, fun o' ho' => by
          simp only [AbsRegStatus.savedNegOff?, Option.some.injEq] at ho'
          subst ho'; rw [hmem']; exact ⟨h8, hle, hmb⟩⟩
    · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]
      exact hstep (.savedAt o) fun hb12 => by
        obtain ⟨h8, hle, hmb⟩ := (hbits b hb hb12).2 o (by simp [hst, AbsRegStatus.savedNegOff?])
        exact ⟨fun h => (by cases h), fun o' ho' => by
          simp only [AbsRegStatus.savedNegOff?, Option.some.injEq] at ho'
          subst ho'; rw [hmem']; exact ⟨h8, hle, hmb⟩⟩
  | orig | clobbered =>
    exact hstep .clobbered fun _ => by simp [AbsRegStatus.isOrig, AbsRegStatus.savedNegOff?]

private theorem absFrameMatches_recordRestore_gpr {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s : State} {idx : BitVec 5} {b negOff : Nat} {val : BitVec 64}
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hbi : SavedReg.bitIdx? (.gpr idx) = some b)
    (hval : MemHasTrackedBit s.mem (sp0 - BitVec.ofNat 64 negOff) b rb0 → val = readTrackedBit64 b rb0) :
    AbsFrameMatches sp0 rb0 (st.recordRestore b negOff) (s.writeReg .W64 (.gpr idx) val) := by
  have hb : b < 22 := savedReg_bitIdx_lt22 hbi
  have hsp' : (s.writeReg .W64 (.gpr idx) val).sp = s.sp := by
    have := writeReg_sp_of_ne_sp (MachineRegs.ofState s) .W64 (by simp : Reg.gpr idx ≠ .sp) val
    rw [← ofState_writeReg] at this; exact this
  have hrmEq : regMask (.gpr idx) = bitMask b := by
    cases idx using bv5_elim <;> simp [SavedReg.bitIdx?, regMask] at hbi ⊢ <;> (subst hbi; rfl)
  refine absFrameMatches_recordRestore_aux hm hb hsp' (state_writeReg_mem s .W64 (.gpr idx) val)
    (fun b' hb' hne => by
      rw [ofState_writeReg]
      have hf : (regMask (.gpr idx)).getLsbD b' = false := by
        rw [hrmEq, bitMask_getLsbD b b' (by omega) (by omega)]; simp [hne]
      exact writeReg_preserves_bit (MachineRegs.ofState s) .W64 (.gpr idx) val b' hb' hf)
    (fun hmb => by
      have hv := hval hmb
      rw [ofState_writeReg]
      cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hbi <;> (subst hbi; exact hv))

private theorem absFrameMatches_recordRestore_dreg {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s : State} {idx : BitVec 5} {b negOff : Nat} {val : BitVec 64}
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hbi : SavedReg.bitIdx? (.dreg idx) = some b)
    (hval : MemHasTrackedBit s.mem (sp0 - BitVec.ofNat 64 negOff) b rb0 → val = readTrackedBit64 b rb0) :
    AbsFrameMatches sp0 rb0 (st.recordRestore b negOff) (s.writeVReg128 idx (val.zeroExtend 128)) := by
  have hb : b < 22 := savedReg_bitIdx_lt22 hbi
  have hvmEq : vregMask idx = bitMask b := by
    cases idx using bv5_elim <;> simp [SavedReg.bitIdx?, vregMask] at hbi ⊢ <;> (subst hbi; rfl)
  have htrunc (v : BitVec 64) : (v.zeroExtend 128).truncate 64 = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : i < 128 := by omega
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, h128,
      decide_true, Bool.true_and]
  refine absFrameMatches_recordRestore_aux hm hb (state_writeVReg128_sp s idx _) (state_writeVReg128_mem s idx _)
    (fun b' hb' hne => by
      rw [ofState_writeVReg128]
      have hf : (vregMask idx).getLsbD b' = false := by
        rw [hvmEq, bitMask_getLsbD b b' (by omega) (by omega)]; simp [hne]
      exact writeVReg128_preserves_bit (MachineRegs.ofState s) idx _ b' hb' hf)
    (fun hmb => by
      have hv := hval hmb
      rw [ofState_writeVReg128]
      cases idx using bv5_elim <;> simp [SavedReg.bitIdx?] at hbi <;>
        (subst hbi; exact (htrunc val).trans hv))

private theorem absFrameMatches_writeGpr_untracked {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s : State} {idx : BitVec 5} {val : BitVec 64}
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hnone : SavedReg.bitIdx? (.gpr idx) = none) :
    AbsFrameMatches sp0 rb0 st (s.writeReg .W64 (.gpr idx) val) := by
  rcases hm with ⟨hlen, hspEq, hbits⟩
  have hsp' : (s.writeReg .W64 (.gpr idx) val).sp = s.sp := by
    have := writeReg_sp_of_ne_sp (MachineRegs.ofState s) .W64 (by simp : Reg.gpr idx ≠ .sp) val
    rw [← ofState_writeReg] at this; exact this
  have hrm : regMask (.gpr idx) = 0#24 := by
    cases idx using bv5_elim <;> simp [SavedReg.bitIdx?, regMask] at hnone ⊢
  refine ⟨hlen, by rw [hsp', hspEq], fun b hb hb12 => ?_⟩
  obtain ⟨horig, hsave⟩ := hbits b hb hb12
  refine ⟨fun ho => regMatchesBit_trans hb (horig ho) ?_, fun o hs => by rw [state_writeReg_mem]; exact hsave o hs⟩
  rw [ofState_writeReg]
  exact writeReg_preserves_bit (MachineRegs.ofState s) .W64 (.gpr idx) val b hb (by rw [hrm]; exact BitVec.getLsbD_zero)

private theorem absFrameMatches_writeVReg_untracked {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s : State} {idx : BitVec 5} {val : BitVec 128}
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hnone : SavedReg.bitIdx? (.dreg idx) = none) :
    AbsFrameMatches sp0 rb0 st (s.writeVReg128 idx val) := by
  rcases hm with ⟨hlen, hspEq, hbits⟩
  have hvm : vregMask idx = 0#24 := by
    cases idx using bv5_elim <;> simp [SavedReg.bitIdx?, vregMask] at hnone ⊢
  refine ⟨hlen, by rw [state_writeVReg128_sp, hspEq], fun b hb hb12 => ?_⟩
  obtain ⟨horig, hsave⟩ := hbits b hb hb12
  refine ⟨fun ho => regMatchesBit_trans hb (horig ho) ?_, fun o hs => by rw [state_writeVReg128_mem]; exact hsave o hs⟩
  rw [ofState_writeVReg128]
  exact writeVReg128_preserves_bit (MachineRegs.ofState s) idx val b hb (by rw [hvm]; exact BitVec.getLsbD_zero)

private theorem not_mask_le_not_of_or_left (m1 m2 : AbiRegMask) (b : Nat)
    (h : (~~~(m1 ||| m2)).getLsbD b = true) : (~~~m1).getLsbD b = true := by
  by_cases h24 : b < 24
  · rw [BitVec.getLsbD_not, BitVec.getLsbD_or] at h
    rw [BitVec.getLsbD_not]
    simp only [h24, decide_true, Bool.true_and, Bool.not_eq_true'] at h ⊢
    exact (Bool.or_eq_false_iff.mp h).1
  · rw [BitVec.getLsbD_not] at h; simp [h24] at h

private theorem not_mask_le_not_of_or_right (m1 m2 : AbiRegMask) (b : Nat)
    (h : (~~~(m1 ||| m2)).getLsbD b = true) : (~~~m2).getLsbD b = true := by
  rw [BitVec.or_comm] at h
  exact not_mask_le_not_of_or_left m2 m1 b h

private theorem reg_ne_sp_of_mask_disj {r : Reg} (h : (regMask r &&& spMask) = 0#24) : r ≠ .sp := by
  intro heq; subst heq; exact absurd h (by decide)

private theorem addrWriteback_preserves {s : State} {addr : AddrMode}
    (hsp : (addrWritebackMask addr &&& spMask) = 0#24) :
    let (_, wb) := evalAddrMode s addr
    let s1 := match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s
    s1.sp = s.sp ∧ s1.mem = s.mem ∧ s1.pc = s.pc ∧
    RegsMatchMask (~~~addrWritebackMask addr) (MachineRegs.ofState s) (MachineRegs.ofState s1) := by
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
    exact ⟨rfl, rfl, rfl, regsMatchMask_refl _ _⟩
  | PreIndex base off =>
    dsimp only [evalAddrMode, addrWritebackMask] at hsp ⊢
    have hne : base ≠ .sp := reg_ne_sp_of_mask_disj hsp
    have hsp' : (s.writeReg64 base (s.readReg64 base + off)).sp = s.sp := by
      have := writeReg_sp_of_ne_sp (MachineRegs.ofState s) .W64 hne (s.readReg64 base + off)
      rw [← ofState_writeReg] at this; exact this
    refine ⟨hsp', by cases s; cases base with | gpr idx => (cases idx using bv5_elim <;> rfl) | sp => rfl | xzr => rfl,
      by cases s; cases base with | gpr idx => (cases idx using bv5_elim <;> rfl) | sp => rfl | xzr => rfl, ?_⟩
    rw [ofState_writeReg64]
    exact writeReg_preserves_unmasked (MachineRegs.ofState s) .W64 base _
  | PostIndex base off =>
    dsimp only [evalAddrMode, addrWritebackMask] at hsp ⊢
    have hne : base ≠ .sp := reg_ne_sp_of_mask_disj hsp
    have hsp' : (s.writeReg64 base (s.readReg64 base + off)).sp = s.sp := by
      have := writeReg_sp_of_ne_sp (MachineRegs.ofState s) .W64 hne (s.readReg64 base + off)
      rw [← ofState_writeReg] at this; exact this
    refine ⟨hsp', by cases s; cases base with | gpr idx => (cases idx using bv5_elim <;> rfl) | sp => rfl | xzr => rfl,
      by cases s; cases base with | gpr idx => (cases idx using bv5_elim <;> rfl) | sp => rfl | xzr => rfl, ?_⟩
    rw [ofState_writeReg64]
    exact writeReg_preserves_unmasked (MachineRegs.ofState s) .W64 base _

private theorem fb_disj_or_left {m1 m2 : AbiRegMask} (h : ((m1 ||| m2) &&& spMask) = 0#24) :
    (m1 &&& spMask) = 0#24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hz := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hz ⊢
  cases hm1 : m1.getLsbD i <;> cases hsp : spMask.getLsbD i <;> simp_all

private theorem fb_disj_or_right {m1 m2 : AbiRegMask} (h : ((m1 ||| m2) &&& spMask) = 0#24) :
    (m2 &&& spMask) = 0#24 := by
  rw [BitVec.or_comm] at h; exact fb_disj_or_left h

private theorem fb_sp_of_reg {r : Reg} (h : (regMask r &&& spMask) = 0#24) (w : Width)
    (v : BitVec 64) (s0 : State) : (s0.writeReg w r v).sp = s0.sp := by
  have := writeReg_sp_of_ne_sp (MachineRegs.ofState s0) w (reg_ne_sp_of_mask_disj h) v
  rw [← ofState_writeReg] at this; exact this

private theorem fb_rm_vreg (v : VReg) (val : BitVec 128) (s0 : State) :
    RegsMatchMask (~~~vregMask v) (MachineRegs.ofState s0) (MachineRegs.ofState (s0.writeVReg128 v val)) := by
  rw [ofState_writeVReg128]
  intro b hb hnot
  rw [BitVec.getLsbD_not] at hnot
  have hlt24 : b < 24 := by omega
  simp only [hlt24, decide_true, Bool.true_and, Bool.not_eq_true'] at hnot
  exact writeVReg128_preserves_bit (MachineRegs.ofState s0) v val b hb hnot

private theorem fb_guard1 {s s' : State} {c1 : Bool} {msg1 : String}
    {m : AbiRegMask} {ns : Bool}
    (hrun : (if c1 then s.setStatus (.Exception msg1) else s').status = .Running)
    (hp : s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
      RegsMatchMask (~~~m) (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
      (ns = false → s'.mem = s.mem)) :
    let res := if c1 then s.setStatus (.Exception msg1) else s'
    res.pc = s.pc + 4#64 ∧ res.sp = s.sp ∧
    RegsMatchMask (~~~m) (MachineRegs.ofState s) (MachineRegs.ofState res) ∧
    (ns = false → res.mem = s.mem) := by
  cases c1
  · exact hp
  · cases s; cases hrun

private theorem fb_guard2 {s s' : State} {c1 c2 : Bool} {msg1 msg2 : String}
    {m : AbiRegMask} {ns : Bool}
    (hrun : (if c1 then s.setStatus (.Exception msg1) else if c2 then s.setStatus (.Exception msg2) else s').status = .Running)
    (hp : s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
      RegsMatchMask (~~~m) (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
      (ns = false → s'.mem = s.mem)) :
    let res := if c1 then s.setStatus (.Exception msg1) else if c2 then s.setStatus (.Exception msg2) else s'
    res.pc = s.pc + 4#64 ∧ res.sp = s.sp ∧
    RegsMatchMask (~~~m) (MachineRegs.ofState s) (MachineRegs.ofState res) ∧
    (ns = false → res.mem = s.mem) := by
  cases c1
  · cases c2
    · exact hp
    · cases s; cases hrun
  · cases s; cases hrun

private theorem fb_post_reg {s : State} {w : Width} {r : Reg} {v : BitVec 64}
    (hsp : (regMask r &&& spMask) = 0#24) :
    ((s.writeReg w r v).advancePC).pc = s.pc + 4#64 ∧
    ((s.writeReg w r v).advancePC).sp = s.sp ∧
    RegsMatchMask (~~~regMask r) (MachineRegs.ofState s) (MachineRegs.ofState (s.writeReg w r v).advancePC) ∧
    (false = false → ((s.writeReg w r v).advancePC).mem = s.mem) :=
  ⟨congrArg (· + 4#64) (state_writeReg_pc s w r v),
   fb_sp_of_reg hsp w v s,
   by rw [ofState_advancePC, ofState_writeReg]; exact writeReg_preserves_unmasked _ w r v,
   fun _ => state_writeReg_mem s w r v⟩

private theorem fb_post_optPs {s s1 : State} {optPs : Option PState} {m : AbiRegMask}
    (hpc1 : s1.pc = s.pc) (hsp1 : s1.sp = s.sp)
    (hrm1 : RegsMatchMask m (MachineRegs.ofState s) (MachineRegs.ofState s1))
    (hmem1 : s1.mem = s.mem) :
    let s' := (match optPs with | some ps => s1.setPState ps | none => s1).advancePC
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
    RegsMatchMask m (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
    (false = false → s'.mem = s.mem) := by
  cases optPs with
  | none =>
    exact ⟨congrArg (· + 4#64) hpc1, hsp1, by rw [ofState_advancePC]; exact hrm1, fun _ => hmem1⟩
  | some ps =>
    exact ⟨congrArg (· + 4#64) (by cases s1; exact hpc1),
      by cases s1; exact hsp1,
      by rw [ofState_advancePC, ofState_setPState]
         exact regsMatchMask_trans hrm1 (regsMatchMask_with_pstate ps (regsMatchMask_refl m _)),
      fun _ => by cases s1; exact hmem1⟩

private theorem fb_post_reg_optPs {s : State} {w : Width} {r : Reg} {v : BitVec 64}
    {optPs : Option PState} (hsp : (regMask r &&& spMask) = 0#24) :
    let s1 := s.writeReg w r v
    let s' := (match optPs with | some ps => s1.setPState ps | none => s1).advancePC
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
    RegsMatchMask (~~~regMask r) (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
    (false = false → s'.mem = s.mem) :=
  fb_post_optPs (state_writeReg_pc s w r v) (fb_sp_of_reg hsp w v s)
    (by rw [ofState_writeReg]; exact writeReg_preserves_unmasked _ w r v) (state_writeReg_mem s w r v)

private theorem fb_post_ldr_wb {s : State} {w : Width} {rt : Reg} {addr : AddrMode} {v : BitVec 64}
    (hsp : ((regMask rt ||| addrWritebackMask addr) &&& spMask) = 0#24) :
    let s1 := match (evalAddrMode s addr).2 with | some (base, newBase) => s.writeReg64 base newBase | none => s
    let s' := (s1.writeReg w rt v).advancePC
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
    RegsMatchMask (~~~(regMask rt ||| addrWritebackMask addr)) (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
    (false = false → s'.mem = s.mem) := by
  have hrt := fb_disj_or_left hsp
  have hwb := addrWriteback_preserves (s := s) (addr := addr) (fb_disj_or_right hsp)
  obtain ⟨hwb_sp, hwb_mem, hwb_pc, hwb_rm⟩ := hwb
  dsimp only
  refine ⟨congrArg (· + 4#64) ((state_writeReg_pc _ w rt v).trans hwb_pc),
    (fb_sp_of_reg hrt w v _).trans hwb_sp, ?_,
    fun _ => (state_writeReg_mem _ w rt v).trans hwb_mem⟩
  rw [ofState_advancePC, ofState_writeReg]
  exact regsMatchMask_trans
    (fun b hb hm => hwb_rm b hb (not_mask_le_not_of_or_right _ _ b hm))
    (fun b hb hm => writeReg_preserves_unmasked _ w rt v b hb (not_mask_le_not_of_or_left _ _ b hm))

private theorem fb_post_ldp_wb {s : State} {w : Width} {rt1 rt2 : Reg} {addr : AddrMode}
    {v1 v2 : BitVec 64}
    (hsp : (((regMask rt1 ||| regMask rt2) ||| addrWritebackMask addr) &&& spMask) = 0#24) :
    let s1 := match (evalAddrMode s addr).2 with | some (base, newBase) => s.writeReg64 base newBase | none => s
    let s' := ((s1.writeReg w rt1 v1).writeReg w rt2 v2).advancePC
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
    RegsMatchMask (~~~((regMask rt1 ||| regMask rt2) ||| addrWritebackMask addr)) (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
    (false = false → s'.mem = s.mem) := by
  have h12 := fb_disj_or_left hsp
  have hrt1 := fb_disj_or_left h12
  have hrt2 := fb_disj_or_right h12
  obtain ⟨hwb_sp, hwb_mem, hwb_pc, hwb_rm⟩ := addrWriteback_preserves (s := s) (addr := addr) (fb_disj_or_right hsp)
  dsimp only
  refine ⟨congrArg (· + 4#64) ((state_writeReg_pc _ w rt2 v2).trans ((state_writeReg_pc _ w rt1 v1).trans hwb_pc)),
    (fb_sp_of_reg hrt2 w v2 _).trans ((fb_sp_of_reg hrt1 w v1 _).trans hwb_sp), ?_,
    fun _ => (state_writeReg_mem _ w rt2 v2).trans ((state_writeReg_mem _ w rt1 v1).trans hwb_mem)⟩
  rw [ofState_advancePC, ofState_writeReg, ofState_writeReg]
  exact regsMatchMask_trans
    (fun b hb hm => hwb_rm b hb (not_mask_le_not_of_or_right _ _ b hm))
    (regsMatchMask_trans
      (fun b hb hm => writeReg_preserves_unmasked _ w rt1 v1 b hb
        (not_mask_le_not_of_or_left _ _ b (not_mask_le_not_of_or_left _ _ b hm)))
      (fun b hb hm => writeReg_preserves_unmasked _ w rt2 v2 b hb
        (not_mask_le_not_of_or_right _ _ b (not_mask_le_not_of_or_left _ _ b hm))))

private theorem fb_post_ldnp {s : State} {w : Width} {rt1 rt2 : Reg} {v1 v2 : BitVec 64}
    (hsp : ((regMask rt1 ||| regMask rt2) &&& spMask) = 0#24) :
    let s' := ((s.writeReg w rt1 v1).writeReg w rt2 v2).advancePC
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
    RegsMatchMask (~~~(regMask rt1 ||| regMask rt2)) (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
    (false = false → s'.mem = s.mem) := by
  have hrt1 := fb_disj_or_left hsp
  have hrt2 := fb_disj_or_right hsp
  refine ⟨congrArg (· + 4#64) ((state_writeReg_pc _ w rt2 v2).trans (state_writeReg_pc s w rt1 v1)),
    (fb_sp_of_reg hrt2 w v2 _).trans (fb_sp_of_reg hrt1 w v1 s), ?_,
    fun _ => (state_writeReg_mem _ w rt2 v2).trans (state_writeReg_mem s w rt1 v1)⟩
  rw [ofState_advancePC, ofState_writeReg, ofState_writeReg]
  exact regsMatchMask_trans
    (fun b hb hm => writeReg_preserves_unmasked _ w rt1 v1 b hb (not_mask_le_not_of_or_left _ _ b hm))
    (fun b hb hm => writeReg_preserves_unmasked _ w rt2 v2 b hb (not_mask_le_not_of_or_right _ _ b hm))

private theorem fb_post_ldrSimd_wb {s : State} {vt : VReg} {addr : AddrMode} {v : BitVec 128}
    (hsp : ((vregMask vt ||| addrWritebackMask addr) &&& spMask) = 0#24) :
    let s1 := match (evalAddrMode s addr).2 with | some (base, newBase) => s.writeReg64 base newBase | none => s
    let s' := (s1.writeVReg128 vt v).advancePC
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
    RegsMatchMask (~~~(vregMask vt ||| addrWritebackMask addr)) (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
    (false = false → s'.mem = s.mem) := by
  obtain ⟨hwb_sp, hwb_mem, hwb_pc, hwb_rm⟩ := addrWriteback_preserves (s := s) (addr := addr) (fb_disj_or_right hsp)
  dsimp only
  refine ⟨congrArg (· + 4#64) ((state_writeVReg128_pc _ vt v).trans hwb_pc),
    (state_writeVReg128_sp _ vt v).trans hwb_sp, ?_,
    fun _ => (state_writeVReg128_mem _ vt v).trans hwb_mem⟩
  rw [ofState_advancePC]
  exact regsMatchMask_trans
    (fun b hb hm => hwb_rm b hb (not_mask_le_not_of_or_right _ _ b hm))
    (fun b hb hm => fb_rm_vreg vt v _ b hb (not_mask_le_not_of_or_left _ _ b hm))

private theorem fb_post_ldpSimd_wb {s : State} {vt1 vt2 : VReg} {addr : AddrMode} {v1 v2 : BitVec 128}
    (hsp : (((vregMask vt1 ||| vregMask vt2) ||| addrWritebackMask addr) &&& spMask) = 0#24) :
    let s1 := match (evalAddrMode s addr).2 with | some (base, newBase) => s.writeReg64 base newBase | none => s
    let s' := ((s1.writeVReg128 vt1 v1).writeVReg128 vt2 v2).advancePC
    s'.pc = s.pc + 4#64 ∧ s'.sp = s.sp ∧
    RegsMatchMask (~~~((vregMask vt1 ||| vregMask vt2) ||| addrWritebackMask addr)) (MachineRegs.ofState s) (MachineRegs.ofState s') ∧
    (false = false → s'.mem = s.mem) := by
  obtain ⟨hwb_sp, hwb_mem, hwb_pc, hwb_rm⟩ := addrWriteback_preserves (s := s) (addr := addr) (fb_disj_or_right hsp)
  dsimp only
  refine ⟨congrArg (· + 4#64) ((state_writeVReg128_pc _ vt2 v2).trans ((state_writeVReg128_pc _ vt1 v1).trans hwb_pc)),
    (state_writeVReg128_sp _ vt2 v2).trans ((state_writeVReg128_sp _ vt1 v1).trans hwb_sp), ?_,
    fun _ => (state_writeVReg128_mem _ vt2 v2).trans ((state_writeVReg128_mem _ vt1 v1).trans hwb_mem)⟩
  rw [ofState_advancePC]
  exact regsMatchMask_trans
    (fun b hb hm => hwb_rm b hb (not_mask_le_not_of_or_right _ _ b hm))
    (regsMatchMask_trans
      (fun b hb hm => fb_rm_vreg vt1 v1 _ b hb
        (not_mask_le_not_of_or_left _ _ b (not_mask_le_not_of_or_left _ _ b hm)))
      (fun b hb hm => fb_rm_vreg vt2 v2 _ b hb
        (not_mask_le_not_of_or_right _ _ b (not_mask_le_not_of_or_left _ _ b hm))))

private theorem fb_post_store_wb {s : State} {addr : AddrMode} {m : Memory} {ns : Bool}
    (hsp : (addrWritebackMask addr &&& spMask) = 0#24) (hns : ns = true) :
    let s1 := s.storeMem m
    let s2 := match (evalAddrMode s addr).2 with | some (base, newBase) => s1.writeReg64 base newBase | none => s1
    s2.advancePC.pc = s.pc + 4#64 ∧
    s2.advancePC.sp = s.sp ∧
    RegsMatchMask (~~~addrWritebackMask addr) (MachineRegs.ofState s) (MachineRegs.ofState s2.advancePC) ∧
    (ns = false → s2.advancePC.mem = s.mem) := by
  have heq : (evalAddrMode s addr).2 = (evalAddrMode (s.storeMem m) addr).2 := by
    cases addr <;> cases s <;> rfl
  obtain ⟨hwb_sp, _, hwb_pc, hwb_rm⟩ := addrWriteback_preserves (s := s.storeMem m) (addr := addr) hsp
  dsimp only
  rw [heq]
  have hpc0 : (s.storeMem m).pc = s.pc := by cases s; rfl
  have hsp0 : (s.storeMem m).sp = s.sp := by cases s; rfl
  refine ⟨congrArg (· + 4#64) (hwb_pc.trans hpc0), hwb_sp.trans hsp0, ?_,
    fun hf => absurd (hns.symm.trans hf) (by decide)⟩
  rw [ofState_advancePC]
  rw [ofState_storeMem] at hwb_rm
  exact hwb_rm

private theorem execInstPure_fallback_sound {inst : Instr} {s : State}
    (hfb : cfgIsNonSpMemWrite inst = true ∨ cfgIsPureOrLoadFallback inst = true)
    (hspDisj : (instrWriteMask inst &&& spMask) = 0#24)
    (hrun' : (execInstPure inst s).status = .Running) :
    (execInstPure inst s).pc = s.pc + 4#64 ∧
    (execInstPure inst s).sp = s.sp ∧
    RegsMatchMask (~~~instrWriteMask inst) (MachineRegs.ofState s) (MachineRegs.ofState (execInstPure inst s)) ∧
    (cfgIsNonSpMemWrite inst = false → (execInstPure inst s).mem = s.mem) := by
  cases inst with
  | adr page rd offset =>
    exact fb_post_reg (w := .W64) hspDisj
  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only [execInstPure, execAddSubImm, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg_optPs hspDisj
  | logicalImm w op rd rn mask =>
    dsimp only [execInstPure, execLogicalImm, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg_optPs hspDisj
  | moveWide w op rd imm16 hw =>
    dsimp only [execInstPure, execMoveWide, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg hspDisj
  | bitfield w op rd rn immr imms =>
    dsimp only [execInstPure, execBitfield, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg hspDisj
  | extr w rd rn rm lsb =>
    dsimp only [execInstPure, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg hspDisj
  | logicalShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execLogicalShift, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg_optPs hspDisj
  | addSubShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execAddSubShift, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg_optPs hspDisj
  | addSubExt w op rd rn rm ext amount =>
    dsimp only [execInstPure, execAddSubExt, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg_optPs hspDisj
  | addSubCarry w op rd rn rm =>
    dsimp only [execInstPure, execAddSubCarry, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg_optPs hspDisj
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only [execInstPure, execCondCompare, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    split
    · exact fb_post_optPs rfl rfl (regsMatchMask_refl _ _) rfl
    · exact ⟨by cases s; rfl, by cases s; rfl,
        by rw [ofState_advancePC, ofState_setPState]; exact regsMatchMask_with_pstate _ (regsMatchMask_refl _ _),
        fun _ => by cases s; rfl⟩
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only [execInstPure, execCondCompare, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    split
    · exact fb_post_optPs rfl rfl (regsMatchMask_refl _ _) rfl
    · exact ⟨by cases s; rfl, by cases s; rfl,
        by rw [ofState_advancePC, ofState_setPState]; exact regsMatchMask_with_pstate _ (regsMatchMask_refl _ _),
        fun _ => by cases s; rfl⟩
  | condSelect w op rd rn rm cond =>
    dsimp only [execInstPure, execCondSelect, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg hspDisj
  | dataProc1 w op rd rn =>
    dsimp only [execInstPure, execDataProc1, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg hspDisj
  | dataProc2 w op rd rn rm =>
    dsimp only [execInstPure, execDataProc2, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg hspDisj
  | dataProc3 w op rd rn rm ra =>
    dsimp only [execInstPure, execDataProc3, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj ⊢
    exact fb_post_reg hspDisj
  | crc32 c sz rd rn rm =>
    dsimp only [execInstPure, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    exact fb_guard1 hrun' (fb_post_reg (w := .W64) hspDisj)
  | nop | prfm _ _ | prfmLit _ _ =>
    exact ⟨rfl, rfl, regsMatchMask_refl _ _, fun _ => rfl⟩
  | hint imm =>
    dsimp only [execInstPure] at hrun' ⊢
    split at hrun'
    · rename_i hh; simp only [hh, ↓reduceIte]
      exact ⟨rfl, rfl, regsMatchMask_refl _ _, fun _ => rfl⟩
    · exact absurd hrun' (by cases s; simp [CpuState.setStatus])
  | msrDitImm _ =>
    dsimp only [execInstPure] at hrun' ⊢
    exact fb_guard1 hrun' ⟨by cases s; rfl, by cases s; rfl,
      by rw [ofState_advancePC, ofState_setDit]; exact regsMatchMask_refl _ _,
      fun _ => by cases s; rfl⟩
  | barrier crm op2 =>
    dsimp only [execInstPure]
    split
    · exact ⟨by cases s; rfl, by cases s; rfl, by cases s; exact regsMatchMask_refl _ _, fun _ => by cases s; rfl⟩
    · split
      · exact ⟨by cases s; rfl, by cases s; rfl, by cases s; exact regsMatchMask_refl _ _, fun _ => by cases s; rfl⟩
      · split
        · exact ⟨by cases s; rfl, by cases s; rfl, by cases s; exact regsMatchMask_refl _ _, fun _ => by cases s; rfl⟩
        · exact ⟨rfl, rfl, regsMatchMask_refl _ _, fun _ => rfl⟩
  | dcCvau rt =>
    dsimp only [execInstPure] at hrun' ⊢
    exact fb_guard1 hrun' ⟨by cases s; rfl, by cases s; rfl, by cases s; exact regsMatchMask_refl _ _, fun _ => by cases s; rfl⟩
  | icIvau rt =>
    dsimp only [execInstPure] at hrun' ⊢
    exact fb_guard1 hrun' ⟨by cases s; rfl, by cases s; rfl, by cases s; exact regsMatchMask_refl _ _, fun _ => by cases s; rfl⟩
  | sysReg isRead sysreg rt =>
    dsimp only [execInstPure, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    cases isRead with
    | true =>
      simp only [↓reduceIte] at hspDisj hrun' ⊢
      have hreadOk (v : BitVec 64) :
          (s.writeReg64 rt v).advancePC.pc = s.pc + 4#64 ∧
          (s.writeReg64 rt v).advancePC.sp = s.sp ∧
          RegsMatchMask (~~~regMask rt) (MachineRegs.ofState s) (MachineRegs.ofState (s.writeReg64 rt v).advancePC) ∧
          (True → (s.writeReg64 rt v).advancePC.mem = s.mem) :=
        let h := fb_post_reg (s := s) (w := .W64) (r := rt) (v := v) hspDisj
        ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2 rfl⟩
      split at hrun'
      · rename_i h1; simp only [h1, ↓reduceIte]; exact hreadOk _
      · rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
        split at hrun'
        · rename_i h2; simp only [h2, ↓reduceIte]; exact hreadOk _
        · rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
          split at hrun'
          · rename_i h3; simp only [h3, ↓reduceIte]; exact hreadOk _
          · rename_i h3; simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
            split at hrun'
            · rename_i h4; simp only [h4, ↓reduceIte]; exact hreadOk _
            · rename_i h4; simp only [h4, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
              split at hrun'
              · rename_i h5; simp only [h5, ↓reduceIte]; exact hreadOk _
              · rename_i h5; simp only [h5, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
                split at hrun'
                · rename_i h6; simp only [h6, ↓reduceIte]; exact hreadOk _
                · rename_i h6; simp only [h6, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
                  split at hrun'
                  · rename_i h7; simp only [h7, ↓reduceIte]
                    split at hrun'
                    · exact absurd hrun' (by cases s; simp [CpuState.setStatus])
                    · rename_i hdit; simp only [hdit, Bool.false_eq_true, ↓reduceIte]; exact hreadOk _
                  · cases hrun'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      split at hrun'
      · rename_i h1; simp only [h1, ↓reduceIte]
        exact ⟨by cases s; rfl, by cases s; rfl, by cases s; exact regsMatchMask_refl _ _, fun _ => by cases s; rfl⟩
      · rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
        split at hrun'
        · rename_i h2; simp only [h2, ↓reduceIte]
          exact ⟨by cases s; rfl, by cases s; rfl,
            by rw [ofState_advancePC, ofState_setPState]; exact regsMatchMask_with_pstate _ (regsMatchMask_refl _ _),
            fun _ => by cases s; rfl⟩
        · rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
          split at hrun'
          · rename_i h3; simp only [h3, ↓reduceIte] at hrun' ⊢
            split at hrun'
            · exact absurd hrun' (by cases s; simp [CpuState.setStatus])
            · rename_i hfp; simp only [hfp, Bool.false_eq_true, ↓reduceIte]
              exact ⟨by cases s; rfl, by cases s; rfl,
                by rw [ofState_advancePC, ofState_setFpcr]; exact regsMatchMask_refl _ _,
                fun _ => by cases s; rfl⟩
          · rename_i h3; simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
            split at hrun'
            · rename_i h4; simp only [h4, ↓reduceIte]
              exact ⟨by cases s; rfl, by cases s; rfl,
                by rw [ofState_advancePC, ofState_setFpsr]; intro b hb _; exact regMatchesBit_refl hb _,
                fun _ => by cases s; rfl⟩
            · rename_i h4; simp only [h4, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
              split at hrun'
              · cases hrun'
              · rename_i h5; simp only [h5, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
                split at hrun'
                · cases hrun'
                · rename_i h6; simp only [h6, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
                  split at hrun'
                  · rename_i h7; simp only [h7, ↓reduceIte]
                    split at hrun'
                    · exact absurd hrun' (by cases s; simp [CpuState.setStatus])
                    · rename_i hdit; simp only [hdit, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨by cases s; rfl, by cases s; rfl,
                        by rw [ofState_advancePC, ofState_setDit]; exact regsMatchMask_refl _ _,
                        fun _ => by cases s; rfl⟩
                  · cases hrun'
  | ldr w sz signed rt addr =>
    dsimp only [execInstPure, execLdr, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_ldr_wb hspDisj)
  | ldrLit w signed rt offset =>
    dsimp only [execInstPure, execLdrLit, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    exact fb_guard1 hrun' (fb_post_reg hspDisj)
  | ldp w signed rt1 rt2 addr =>
    dsimp only [execInstPure, execLdp, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_ldp_wb hspDisj)
  | ldnp sz rn rt rt2 offset =>
    dsimp only [execInstPure, execLdp, evalAddrMode, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_ldnp hspDisj)
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_ldrSimd_wb hspDisj)
  | ldrSimdLit sz vt offset =>
    dsimp only [execInstPure, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    apply fb_guard1 hrun'
    let v := s.mem.readSimdSized sz (s.untagDataAddr (s.pc + offset))
    exact ⟨congrArg (· + 4#64) (state_writeVReg128_pc s vt v),
      state_writeVReg128_sp s vt v,
      by rw [ofState_advancePC]; exact fb_rm_vreg vt v s,
      fun _ => state_writeVReg128_mem s vt v⟩
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_ldpSimd_wb hspDisj)
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure, instrWriteMask, cfgIsNonSpMemWrite] at hspDisj hrun' ⊢
    apply fb_guard2 hrun'
    let v1 := s.mem.readSimdSized sz (s.untagDataAddr (s.readReg64 rn + offset))
    let v2 := s.mem.readSimdSized sz (s.untagDataAddr (s.readReg64 rn + offset + BitVec.ofNat 64 sz.bytes))
    exact ⟨congrArg (· + 4#64) ((state_writeVReg128_pc _ vt2 v2).trans (state_writeVReg128_pc s vt1 v1)),
      (state_writeVReg128_sp _ vt2 v2).trans (state_writeVReg128_sp s vt1 v1),
      by rw [ofState_advancePC]
         exact regsMatchMask_trans
           (fun b hb hm => fb_rm_vreg vt1 v1 s b hb (not_mask_le_not_of_or_left _ _ b hm))
           (fun b hb hm => fb_rm_vreg vt2 v2 _ b hb (not_mask_le_not_of_or_right _ _ b hm)),
      fun _ => (state_writeVReg128_mem _ vt2 v2).trans (state_writeVReg128_mem s vt1 v1)⟩
  | str sz rt addr =>
    have hnonSp : cfgIsNonSpMemWrite (.str sz rt addr) = true := hfb.elim id (fun h => by cases h)
    dsimp only [execInstPure, execStr, instrWriteMask] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_store_wb hspDisj hnonSp)
  | stp w rt1 rt2 addr =>
    have hnonSp : cfgIsNonSpMemWrite (.stp w rt1 rt2 addr) = true := hfb.elim id (fun h => by cases h)
    dsimp only [execInstPure, execStp, instrWriteMask] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_store_wb hspDisj hnonSp)
  | stnp sz rn rt rt2 offset =>
    have hnonSp : cfgIsNonSpMemWrite (.stnp sz rn rt rt2 offset) = true := hfb.elim id (fun h => by cases h)
    dsimp only [execInstPure, execStp, evalAddrMode, instrWriteMask] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' ⟨by cases s; rfl, by cases s; rfl,
      by rw [ofState_advancePC, ofState_storeMem]; exact regsMatchMask_refl _ _,
      fun hf => absurd (hnonSp.symm.trans hf) (by decide)⟩
  | strSimd sz vt addr =>
    have hnonSp : cfgIsNonSpMemWrite (.strSimd sz vt addr) = true := hfb.elim id (fun h => by cases h)
    dsimp only [execInstPure, instrWriteMask] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_store_wb hspDisj hnonSp)
  | stpSimd sz vt1 vt2 addr =>
    have hnonSp : cfgIsNonSpMemWrite (.stpSimd sz vt1 vt2 addr) = true := hfb.elim id (fun h => by cases h)
    dsimp only [execInstPure, instrWriteMask] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' (fb_post_store_wb hspDisj hnonSp)
  | stnpSimd sz vt1 vt2 rn offset =>
    have hnonSp : cfgIsNonSpMemWrite (.stnpSimd sz vt1 vt2 rn offset) = true := hfb.elim id (fun h => by cases h)
    dsimp only [execInstPure, instrWriteMask] at hspDisj hrun' ⊢
    exact fb_guard2 hrun' ⟨by cases s; rfl, by cases s; rfl,
      by rw [ofState_advancePC, ofState_storeMem]; exact regsMatchMask_refl _ _,
      fun hf => absurd (hnonSp.symm.trans hf) (by decide)⟩
  | _ =>
    rcases hfb with h | h <;> cases h

private theorem nextOff_eq_of_pc {base : BitVec 64} {off nextOff codeLen : Nat} {delta : BitVec 64}
    (hcode : codeLen < 2 ^ 48) (hnextLt : nextOff < codeLen)
    (hpc : base + BitVec.ofNat 64 off + delta = base + BitVec.ofNat 64 nextOff) :
    (BitVec.ofNat 64 off + delta).toNat = nextOff := by
  rw [BitVec.add_assoc] at hpc
  have hcancel : BitVec.ofNat 64 off + delta = BitVec.ofNat 64 nextOff := by
    have := congrArg (fun x => x - base) hpc
    rw [bv64_add_sub_cancel, bv64_add_sub_cancel] at this; exact this
  rw [hcancel]; simp only [BitVec.toNat_ofNat]; omega

private theorem nextOff_eq_add4 {base : BitVec 64} {off nextOff codeLen : Nat}
    (hcode : codeLen < 2 ^ 48) (hoffLt : off + 4 < codeLen) (hnextLt : nextOff < codeLen)
    (hpc : base + BitVec.ofNat 64 off + 4#64 = base + BitVec.ofNat 64 nextOff) :
    nextOff = off + 4 := by
  have h := nextOff_eq_of_pc (delta := 4#64) hcode hnextLt hpc
  have h4 : (BitVec.ofNat 64 off + 4#64).toNat = off + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

private theorem mem_writeSized_eq_writeBytes_any (m : Memory) (sz : MemWidth)
    (ea val : BitVec 64) :
    m.writeSized sz ea val = m.writeBytes ea (encodeMemSizedPure sz val) :=
  mem_writeSized_eq_writeBytes m ea sz val

private theorem mem_writeSimdSized_eq_writeBytes_any (m : Memory) (sz : SimdMemSize)
    (ea : BitVec 64) (val : BitVec 128) :
    m.writeSimdSized sz ea val = m.writeBytes ea (encodeSimdSizedPure sz val) := by
  cases sz with
  | B8 => rfl
  | H16 => exact write16_eq_writeBytes m ea (val.truncate 16)
  | S32 => exact write32_eq_writeBytes m ea (val.truncate 32)
  | D64 => exact write64_eq_writeBytes m ea (val.truncate 64)
  | Q128 => exact write128_eq_writeBytes m ea val

/-- Soundness of the fallback transfer `cfgTransferFallback` directly against `Arm64.execInstPure`. -/
private theorem cfgFallback_exec_sound {base sp0 : BitVec 64} {bytes : List (BitVec 8)}
    {rb0 : MachineRegs} {off nextOff maxStack : Nat}
    {inst : Instr} {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool} {s : State}
    (hbytes : bytes.length < 2 ^ 48)
    (hsp0_lo : maxStack ≤ sp0.toNat)
    (hsp0_hi : sp0.toNat < 2 ^ 48)
    (hspDelta_le : st.spDelta ≤ maxStack)
    (htr : cfgTransferFallback bytes.length off inst st = some (st', succs, isCall))
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnextOk : (execInstPure inst s).status = .Running)
    (hnextPc : (execInstPure inst s).pc = base + BitVec.ofNat 64 nextOff)
    (hnextLt : nextOff < bytes.length)
    (hframeDisj : cfgIsNonSpMemWrite inst = true →
      ∀ a : BitVec 64,
        (∃ k : Nat, k < (sp0 - s.sp).toNat ∧ a = sp0 - BitVec.ofNat 64 (k + 1)) →
        (execInstPure inst s).mem.read8 a = s.mem.read8 a) :
    nextOff ∈ succs ∧ nextOff % 4 = 0 ∧ AbsFrameMatches sp0 rb0 st' (execInstPure inst s) := by
  have hfail (msg : String) (s0 : State) : (s0.setStatus (.Exception msg)).status ≠ .Running := by
    cases s0; simp [CpuState.setStatus]
  have hsp_eq : s.sp = sp0 - BitVec.ofNat 64 st.spDelta := hm.2.1
  have hsp_sp0_lo : st.spDelta ≤ sp0.toNat := Nat.le_trans hspDelta_le hsp0_lo
  have hpc_of_add4 {s' : State} (hs'pc : s'.pc = s.pc + 4#64) (hin : (off + 4) % 4 = 0 ∧ off + 4 < bytes.length)
      (hn : s'.pc = base + BitVec.ofNat 64 nextOff) :
      nextOff = off + 4 := by
    rw [hs'pc, hpc] at hn
    exact nextOff_eq_add4 hbytes hin.2 hnextLt hn
  unfold cfgTransferFallback at htr
  dsimp only at htr
  split at htr; · cases htr
  rename_i hcond
  have hcondF : (((instrWriteMask inst &&& spMask) != 0#24) || !((off + 4) % 4 == 0 && off + 4 < bytes.length)) = false :=
    Bool.eq_false_iff.mpr hcond
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcondF
  obtain ⟨hspDisj, hin⟩ := hcondF
  have hsp_store_str (sz : MemWidth) (rt : Reg) (disp : BitVec 64)
      (so : Nat) (hso : decodePosOff? disp = some so) (hbnd : so + sz.bytes ≤ st.spDelta)
      (hst' : st' = (st.invalidateSlotRange (st.spDelta - so) sz.bytes).clobberMask 0#24)
      (hsu : succs = [off + 4])
      (hs'eq : execInstPure inst s =
        (s.storeMem (s.mem.writeSized sz (s.untagDataAddr (s.sp + disp)) (s.readReg64 rt))).advancePC) :
      nextOff ∈ succs ∧ nextOff % 4 = 0 ∧ AbsFrameMatches sp0 rb0 st' (execInstPure inst s) := by
    have hdisp : disp = BitVec.ofNat 64 so := decodePosOff_sound hso
    have hea_eq : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
      rw [hsp_eq, hdisp]
      rw [untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
      exact sp_sub_add_eq_sub (by omega)
    have hpc' : (execInstPure inst s).pc = s.pc + 4#64 := by rw [hs'eq]; cases s; rfl
    have hno := hpc_of_add4 hpc' hin hnextPc
    refine ⟨by rw [hsu, hno]; simp, by rw [hno]; exact hin.1, ?_⟩
    rw [hst', hs'eq, hea_eq, mem_writeSized_eq_writeBytes_any]
    have hinv := absFrameMatches_invalidateSlotRange hm (negOff := st.spDelta - so)
      (length_encodeMemSizedPure sz (s.readReg64 rt)) (by omega) (by omega) (by omega)
    exact absFrameMatches_clobberMask hinv rfl
      (by rw [ofState_advancePC]; exact regsMatchMask_refl _ _)
      (fun b o hb hb12 hs => (hinv.2.2 b hb hb12).2 o hs |>.2.2)
  have hsp_store_stp (w : Width) (rt1 rt2 : Reg) (disp : BitVec 64)
      (so : Nat) (hso : decodePosOff? disp = some so)
      (hbnd : so + (match w with | .W32 => 8 | .W64 => 16) ≤ st.spDelta)
      (hst' : st' = (st.invalidateSlotRange (st.spDelta - so) (match w with | .W32 => 8 | .W64 => 16)).clobberMask 0#24)
      (hsu : succs = [off + 4])
      (hs'eq : execInstPure inst s =
        let stepBytes : BitVec 64 := match w with | .W32 => 4#64 | .W64 => 8#64
        let sz : MemWidth := match w with | .W32 => .W32 | .W64 => .X64
        let m1 := s.mem.writeSized sz (s.untagDataAddr (s.sp + disp)) (s.readReg64 rt1)
        let m2 := m1.writeSized sz (s.untagDataAddr (s.sp + disp + stepBytes)) (s.readReg64 rt2)
        (s.storeMem m2).advancePC) :
      nextOff ∈ succs ∧ nextOff % 4 = 0 ∧ AbsFrameMatches sp0 rb0 st' (execInstPure inst s) := by
    have hdisp : disp = BitVec.ofNat 64 so := decodePosOff_sound hso
    have hpc' : (execInstPure inst s).pc = s.pc + 4#64 := by rw [hs'eq]; cases s; rfl
    have hno := hpc_of_add4 hpc' hin hnextPc
    refine ⟨by rw [hsu, hno]; simp, by rw [hno]; exact hin.1, ?_⟩
    cases w with
    | W32 =>
      dsimp only at hbnd hst' hs'eq
      rw [hst', hs'eq]
      have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
        rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
        exact sp_sub_add_eq_sub (by omega)
      have hea2 : s.untagDataAddr (s.sp + disp + 4#64) =
          (sp0 - BitVec.ofNat 64 (st.spDelta - so)) + BitVec.ofNat 64 (encodeMemSizedPure .W32 (s.readReg64 rt1)).length := by
        rw [length_encodeMemSizedPure, hsp_eq, hdisp, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
        dsimp only [MemWidth.bytes]
        rw [sp_sub_add_eq_sub (by omega), sp_sub_add_eq_sub (by omega)]
        exact congrArg (sp0 - BitVec.ofNat 64 ·) (by omega)
      rw [hea1, mem_writeSized_eq_writeBytes_any, hea2, mem_writeSized_eq_writeBytes_any, writeBytes_append]
      have hlen : (encodeMemSizedPure .W32 (s.readReg64 rt1) ++ encodeMemSizedPure .W32 (s.readReg64 rt2)).length = 8 := by simp
      have hinv := absFrameMatches_invalidateSlotRange hm (negOff := st.spDelta - so) hlen (by omega) (by omega) (by omega)
      exact absFrameMatches_clobberMask hinv rfl
        (by rw [ofState_advancePC]; exact regsMatchMask_refl _ _)
        (fun b o hb hb12 hs => (hinv.2.2 b hb hb12).2 o hs |>.2.2)
    | W64 =>
      dsimp only at hbnd hst' hs'eq
      rw [hst', hs'eq]
      have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
        rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
        exact sp_sub_add_eq_sub (by omega)
      have hea2 : s.untagDataAddr (s.sp + disp + 8#64) =
          (sp0 - BitVec.ofNat 64 (st.spDelta - so)) + BitVec.ofNat 64 (encodeMemSizedPure .X64 (s.readReg64 rt1)).length := by
        rw [length_encodeMemSizedPure, hsp_eq, hdisp, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
        dsimp only [MemWidth.bytes]
        rw [sp_sub_add_eq_sub (by omega), sp_sub_add_eq_sub (by omega)]
        exact congrArg (sp0 - BitVec.ofNat 64 ·) (by omega)
      rw [hea1, mem_writeSized_eq_writeBytes_any, hea2, mem_writeSized_eq_writeBytes_any, writeBytes_append]
      have hlen : (encodeMemSizedPure .X64 (s.readReg64 rt1) ++ encodeMemSizedPure .X64 (s.readReg64 rt2)).length = 16 := by simp
      have hinv := absFrameMatches_invalidateSlotRange hm (negOff := st.spDelta - so) hlen (by omega) (by omega) (by omega)
      exact absFrameMatches_clobberMask hinv rfl
        (by rw [ofState_advancePC]; exact regsMatchMask_refl _ _)
        (fun b o hb hb12 hs => (hinv.2.2 b hb hb12).2 o hs |>.2.2)
  have hsp_store_strSimd (sz : SimdMemSize) (vt : VReg) (disp : BitVec 64)
      (so : Nat) (hso : decodePosOff? disp = some so) (hbnd : so + sz.bytes ≤ st.spDelta)
      (hst' : st' = (st.invalidateSlotRange (st.spDelta - so) sz.bytes).clobberMask 0#24)
      (hsu : succs = [off + 4])
      (hs'eq : execInstPure inst s =
        (s.storeMem (s.mem.writeSimdSized sz (s.untagDataAddr (s.sp + disp)) (s.readVReg128 vt))).advancePC) :
      nextOff ∈ succs ∧ nextOff % 4 = 0 ∧ AbsFrameMatches sp0 rb0 st' (execInstPure inst s) := by
    have hdisp : disp = BitVec.ofNat 64 so := decodePosOff_sound hso
    have hea_eq : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
      rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
      exact sp_sub_add_eq_sub (by omega)
    have hpc' : (execInstPure inst s).pc = s.pc + 4#64 := by rw [hs'eq]; cases s; rfl
    have hno := hpc_of_add4 hpc' hin hnextPc
    refine ⟨by rw [hsu, hno]; simp, by rw [hno]; exact hin.1, ?_⟩
    rw [hst', hs'eq, hea_eq, mem_writeSimdSized_eq_writeBytes_any]
    have hinv := absFrameMatches_invalidateSlotRange hm (negOff := st.spDelta - so)
      (length_encodeSimdSizedPure sz (s.readVReg128 vt)) (by omega) (by omega) (by omega)
    exact absFrameMatches_clobberMask hinv rfl
      (by rw [ofState_advancePC]; exact regsMatchMask_refl _ _)
      (fun b o hb hb12 hs => (hinv.2.2 b hb hb12).2 o hs |>.2.2)
  have hsp_store_stpSimd (sz : SimdMemSize) (vt1 vt2 : VReg) (disp : BitVec 64)
      (so : Nat) (hso : decodePosOff? disp = some so) (hbnd : so + (sz.bytes + sz.bytes) ≤ st.spDelta)
      (hst' : st' = (st.invalidateSlotRange (st.spDelta - so) (sz.bytes + sz.bytes)).clobberMask 0#24)
      (hsu : succs = [off + 4])
      (hs'eq : execInstPure inst s =
        let m1 := s.mem.writeSimdSized sz (s.untagDataAddr (s.sp + disp)) (s.readVReg128 vt1)
        let m2 := m1.writeSimdSized sz (s.untagDataAddr (s.sp + disp + BitVec.ofNat 64 sz.bytes)) (s.readVReg128 vt2)
        (s.storeMem m2).advancePC) :
      nextOff ∈ succs ∧ nextOff % 4 = 0 ∧ AbsFrameMatches sp0 rb0 st' (execInstPure inst s) := by
    have hdisp : disp = BitVec.ofNat 64 so := decodePosOff_sound hso
    have hpc' : (execInstPure inst s).pc = s.pc + 4#64 := by rw [hs'eq]; cases s; rfl
    have hno := hpc_of_add4 hpc' hin hnextPc
    refine ⟨by rw [hsu, hno]; simp, by rw [hno]; exact hin.1, ?_⟩
    rw [hst', hs'eq]
    have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
      rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
      exact sp_sub_add_eq_sub (by omega)
    have hea2 : s.untagDataAddr (s.sp + disp + BitVec.ofNat 64 sz.bytes) =
        (sp0 - BitVec.ofNat 64 (st.spDelta - so)) + BitVec.ofNat 64 (encodeSimdSizedPure sz (s.readVReg128 vt1)).length := by
      rw [length_encodeSimdSizedPure, hsp_eq, hdisp, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
      rw [sp_sub_add_eq_sub (by omega), sp_sub_add_eq_sub (by omega)]
      exact congrArg (sp0 - BitVec.ofNat 64 ·) (by omega)
    dsimp only
    rw [hea1, mem_writeSimdSized_eq_writeBytes_any, hea2, mem_writeSimdSized_eq_writeBytes_any, writeBytes_append]
    have hlen : (encodeSimdSizedPure sz (s.readVReg128 vt1) ++ encodeSimdSizedPure sz (s.readVReg128 vt2)).length =
        sz.bytes + sz.bytes := by simp
    have hinv := absFrameMatches_invalidateSlotRange hm (negOff := st.spDelta - so) hlen (by omega) (by omega) (by omega)
    exact absFrameMatches_clobberMask hinv rfl
      (by rw [ofState_advancePC]; exact regsMatchMask_refl _ _)
      (fun b o hb hb12 hs => (hinv.2.2 b hb hb12).2 o hs |>.2.2)
  have hgen (hfb : (if cfgIsNonSpMemWrite inst || cfgIsPureOrLoadFallback inst then
        some (st.clobberMask (instrWriteMask inst), [off + 4], false) else none) = some (st', succs, isCall)) :
      nextOff ∈ succs ∧ nextOff % 4 = 0 ∧ AbsFrameMatches sp0 rb0 st' (execInstPure inst s) := by
    split at hfb; rotate_left; · cases hfb
    rename_i hok
    injection hfb with h; rcases h with ⟨rfl, rfl, rfl⟩
    obtain ⟨hpc', hsp', hrm, hmemEq⟩ :=
      execInstPure_fallback_sound (Bool.or_eq_true _ _ |>.mp hok) hspDisj hnextOk
    have hno := hpc_of_add4 hpc' hin hnextPc
    refine ⟨by rw [hno]; simp, by rw [hno]; exact hin.1, ?_⟩
    refine absFrameMatches_clobberMask hm hsp' hrm fun b o hb hb12 hs => ?_
    obtain ⟨h8, hle, hmb⟩ := (hm.2.2 b hb hb12).2 o hs
    cases hns : cfgIsNonSpMemWrite inst with
    | false => rw [hmemEq hns]; exact hmb
    | true =>
      intro i hi
      have hdisj := hframeDisj hns ((sp0 - BitVec.ofNat 64 o) + BitVec.ofNat 64 i)
        (by rw [hsp_eq]; exact frame_byte_in_active (by omega) h8 hle hi)
      rw [hdisj]; exact hmb i hi
  have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
  cases inst with
  | str sz rt addr =>
    cases addr with
    | Offset base disp =>
      cases base with
      | sp =>
        dsimp only at htr
        cases hso : decodePosOff? disp with
        | none => rw [hso] at htr; cases htr
        | some so =>
          rw [hso] at htr; dsimp only at htr
          split at htr; · cases htr
          rename_i hbnd; injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
          have hs'eq : execInstPure (.str sz rt (.Offset .sp disp)) s =
              (s.storeMem (s.mem.writeSized sz (s.untagDataAddr (s.sp + disp)) (s.readReg64 rt))).advancePC := by
            dsimp only [execInstPure, execStr, evalAddrMode] at hnextOk ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h1; simp only [h1] at hnextOk ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h2; simp only [h2]; rw [hspR]; rfl
          exact hsp_store_str sz rt disp so hso (Nat.le_of_not_lt hbnd) rfl rfl hs'eq
      | gpr _ | xzr => exact hgen htr
    | UnscaledOffset base disp =>
      cases base with
      | sp =>
        dsimp only at htr
        cases hso : decodePosOff? disp with
        | none => rw [hso] at htr; cases htr
        | some so =>
          rw [hso] at htr; dsimp only at htr
          split at htr; · cases htr
          rename_i hbnd; injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
          have hs'eq : execInstPure (.str sz rt (.UnscaledOffset .sp disp)) s =
              (s.storeMem (s.mem.writeSized sz (s.untagDataAddr (s.sp + disp)) (s.readReg64 rt))).advancePC := by
            dsimp only [execInstPure, execStr, evalAddrMode] at hnextOk ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h1; simp only [h1] at hnextOk ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h2; simp only [h2]; rw [hspR]; rfl
          exact hsp_store_str sz rt disp so hso (Nat.le_of_not_lt hbnd) rfl rfl hs'eq
      | gpr _ | xzr => exact hgen htr
    | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ => exact hgen htr
  | stp w rt1 rt2 addr =>
    cases addr with
    | Offset base disp =>
      cases base with
      | sp =>
        cases w with
        | W32 =>
          dsimp only at htr
          cases hso : decodePosOff? disp with
          | none => rw [hso] at htr; cases htr
          | some so =>
            rw [hso] at htr; dsimp only at htr
            split at htr; · cases htr
            rename_i hbnd; injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
            have hs'eq : execInstPure (.stp .W32 rt1 rt2 (.Offset .sp disp)) s =
                let m1 := s.mem.writeSized .W32 (s.untagDataAddr (s.sp + disp)) (s.readReg64 rt1)
                let m2 := m1.writeSized .W32 (s.untagDataAddr (s.sp + disp + 4#64)) (s.readReg64 rt2)
                (s.storeMem m2).advancePC := by
              dsimp only [execInstPure, execStp, evalAddrMode] at hnextOk ⊢
              split at hnextOk; · exact absurd hnextOk (hfail _ _)
              rename_i h1; simp only [h1] at hnextOk ⊢
              split at hnextOk; · exact absurd hnextOk (hfail _ _)
              rename_i h2; simp only [h2]; rw [hspR]; rfl
            exact hsp_store_stp .W32 rt1 rt2 disp so hso (Nat.le_of_not_lt hbnd) rfl rfl hs'eq
        | W64 =>
          dsimp only at htr
          cases hso : decodePosOff? disp with
          | none => rw [hso] at htr; cases htr
          | some so =>
            rw [hso] at htr; dsimp only at htr
            split at htr; · cases htr
            rename_i hbnd; injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
            have hs'eq : execInstPure (.stp .W64 rt1 rt2 (.Offset .sp disp)) s =
                let m1 := s.mem.writeSized .X64 (s.untagDataAddr (s.sp + disp)) (s.readReg64 rt1)
                let m2 := m1.writeSized .X64 (s.untagDataAddr (s.sp + disp + 8#64)) (s.readReg64 rt2)
                (s.storeMem m2).advancePC := by
              dsimp only [execInstPure, execStp, evalAddrMode] at hnextOk ⊢
              split at hnextOk; · exact absurd hnextOk (hfail _ _)
              rename_i h1; simp only [h1] at hnextOk ⊢
              split at hnextOk; · exact absurd hnextOk (hfail _ _)
              rename_i h2; simp only [h2]; rw [hspR]; rfl
            exact hsp_store_stp .W64 rt1 rt2 disp so hso (Nat.le_of_not_lt hbnd) rfl rfl hs'eq
      | gpr _ | xzr => exact hgen htr
    | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ => exact hgen htr
  | strSimd sz vt addr =>
    cases addr with
    | Offset base disp =>
      cases base with
      | sp =>
        dsimp only at htr
        cases hso : decodePosOff? disp with
        | none => rw [hso] at htr; cases htr
        | some so =>
          rw [hso] at htr; dsimp only at htr
          split at htr; · cases htr
          rename_i hbnd; injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
          have hs'eq : execInstPure (.strSimd sz vt (.Offset .sp disp)) s =
              (s.storeMem (s.mem.writeSimdSized sz (s.untagDataAddr (s.sp + disp)) (s.readVReg128 vt))).advancePC := by
            dsimp only [execInstPure, evalAddrMode] at hnextOk ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h1; simp only [h1] at hnextOk ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h2; simp only [h2]; rw [hspR]; rfl
          exact hsp_store_strSimd sz vt disp so hso (Nat.le_of_not_lt hbnd) rfl rfl hs'eq
      | gpr _ | xzr => exact hgen htr
    | UnscaledOffset base disp =>
      cases base with
      | sp =>
        dsimp only at htr
        cases hso : decodePosOff? disp with
        | none => rw [hso] at htr; cases htr
        | some so =>
          rw [hso] at htr; dsimp only at htr
          split at htr; · cases htr
          rename_i hbnd; injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
          have hs'eq : execInstPure (.strSimd sz vt (.UnscaledOffset .sp disp)) s =
              (s.storeMem (s.mem.writeSimdSized sz (s.untagDataAddr (s.sp + disp)) (s.readVReg128 vt))).advancePC := by
            dsimp only [execInstPure, evalAddrMode] at hnextOk ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h1; simp only [h1] at hnextOk ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h2; simp only [h2]; rw [hspR]; rfl
          exact hsp_store_strSimd sz vt disp so hso (Nat.le_of_not_lt hbnd) rfl rfl hs'eq
      | gpr _ | xzr => exact hgen htr
    | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ => exact hgen htr
  | stpSimd sz vt1 vt2 addr =>
    cases addr with
    | Offset base disp =>
      cases base with
      | sp =>
        dsimp only at htr
        cases hso : decodePosOff? disp with
        | none => rw [hso] at htr; cases htr
        | some so =>
          rw [hso] at htr; dsimp only at htr
          split at htr; · cases htr
          rename_i hbnd; injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
          have hs'eq : execInstPure (.stpSimd sz vt1 vt2 (.Offset .sp disp)) s =
              let m1 := s.mem.writeSimdSized sz (s.untagDataAddr (s.sp + disp)) (s.readVReg128 vt1)
              let m2 := m1.writeSimdSized sz (s.untagDataAddr (s.sp + disp + BitVec.ofNat 64 sz.bytes)) (s.readVReg128 vt2)
              (s.storeMem m2).advancePC := by
            cases sz <;> (
              dsimp only [execInstPure, evalAddrMode, SimdMemSize.bytes] at hnextOk ⊢
              split at hnextOk; · exact absurd hnextOk (hfail _ _)
              rename_i h1; simp only [h1] at hnextOk ⊢
              split at hnextOk; · exact absurd hnextOk (hfail _ _)
              rename_i h2; simp only [h2]; rw [hspR]; rfl)
          exact hsp_store_stpSimd sz vt1 vt2 disp so hso (Nat.le_of_not_lt hbnd) rfl rfl hs'eq
      | gpr _ | xzr => exact hgen htr
    | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ => exact hgen htr
  | _ => exact hgen htr

private theorem cfg_shrinkSp {sp0 : BitVec 64} {rb0 : MachineRegs}
    (st0 : AbsFrameState) (s0 : State) (sp' : Nat)
    (hm0 : AbsFrameMatches sp0 rb0 st0 s0) :
    AbsFrameMatches sp0 rb0
      { spDelta := sp'
        regs := st0.regs.map fun r =>
          match r with
          | .savedAt o => if o ≤ sp' then .savedAt o else .clobbered
          | .both o => if o ≤ sp' then .both o else .orig
          | x => x }
      (s0.writeReg64 .sp (sp0 - BitVec.ofNat 64 sp')) := by
  rcases hm0 with ⟨hlen0, _, hbits0⟩
  refine ⟨by simp [hlen0], by cases s0; rfl, fun b hb hb12 => ?_⟩
  have hget :
      ({ spDelta := sp'
         regs := st0.regs.map fun r =>
           match r with
           | .savedAt o => if o ≤ sp' then .savedAt o else .clobbered
           | .both o => if o ≤ sp' then .both o else .orig
           | x => x } : AbsFrameState).getBit b =
        match st0.getBit b with
        | .savedAt o => if o ≤ sp' then .savedAt o else .clobbered
        | .both o => if o ≤ sp' then .both o else .orig
        | x => x := by
    unfold AbsFrameState.getBit
    have hb' : b < st0.regs.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb',
      Option.map_some, Option.getD_some]
  rw [hget]
  obtain ⟨horig, hsave⟩ := hbits0 b hb hb12
  have hrb_eq : MachineRegs.ofState (s0.writeReg64 .sp (sp0 - BitVec.ofNat 64 sp')) =
      { MachineRegs.ofState s0 with sp := sp0 - BitVec.ofNat 64 sp' } := by cases s0; rfl
  have hmem_eq : (s0.writeReg64 .sp (sp0 - BitVec.ofNat 64 sp')).mem = s0.mem := by cases s0; rfl
  constructor
  · intro ho
    rw [hrb_eq]
    have ho0 : (st0.getBit b).isOrig = true := by
      cases hst : st0.getBit b with
      | orig => rfl
      | both o => rfl
      | savedAt o => rw [hst] at ho; dsimp only at ho; split at ho <;> simp [AbsRegStatus.isOrig] at ho
      | clobbered => rw [hst] at ho; simp [AbsRegStatus.isOrig] at ho
    exact regMatchesBit_with_sp hb hb12 _ (horig ho0)
  · intro o hs
    have hok : (st0.getBit b).savedNegOff? = some o ∧ o ≤ sp' := by
      cases hst : st0.getBit b with
      | savedAt o' =>
        rw [hst] at hs; dsimp only at hs; split at hs
        · rename_i hc; simp only [AbsRegStatus.savedNegOff?, Option.some.injEq] at hs
          subst hs; exact ⟨by simp [AbsRegStatus.savedNegOff?], hc⟩
        · simp [AbsRegStatus.savedNegOff?] at hs
      | both o' =>
        rw [hst] at hs; dsimp only at hs; split at hs
        · rename_i hc; simp only [AbsRegStatus.savedNegOff?, Option.some.injEq] at hs
          subst hs; exact ⟨by simp [AbsRegStatus.savedNegOff?], hc⟩
        · simp [AbsRegStatus.savedNegOff?] at hs
      | orig | clobbered => rw [hst] at hs; simp [AbsRegStatus.savedNegOff?] at hs
    obtain ⟨h8, _, hmb⟩ := hsave o hok.1
    rw [hmem_eq]; exact ⟨h8, hok.2, hmb⟩

private theorem cfg_saveGprOpt {sp0 : BitVec 64} {rb0 : MachineRegs}
    (st0 : AbsFrameState) (s0 : State) (idx : BitVec 5) (negOff : Nat)
    (hm0 : AbsFrameMatches sp0 rb0 st0 s0)
    (h8 : 8 ≤ negOff) (hle : negOff ≤ st0.spDelta)
    (hmem : ∀ b, SavedReg.bitIdx? (.gpr idx) = some b → (st0.getBit b).isOrig = true →
      MemHasTrackedBit s0.mem (sp0 - BitVec.ofNat 64 negOff) b rb0) :
    AbsFrameMatches sp0 rb0
      (match SavedReg.bitIdx? (.gpr idx) with | some b => st0.recordSave b negOff | none => st0) s0 := by
  cases hbi : SavedReg.bitIdx? (.gpr idx) with
  | none => exact hm0
  | some b => exact absFrameMatches_recordSave hm0 (savedReg_bitIdx_lt22 hbi) h8 hle (hmem b hbi)

private theorem cfg_saveDregOpt {sp0 : BitVec 64} {rb0 : MachineRegs}
    (st0 : AbsFrameState) (s0 : State) (idx : BitVec 5) (negOff : Nat)
    (hm0 : AbsFrameMatches sp0 rb0 st0 s0)
    (h8 : 8 ≤ negOff) (hle : negOff ≤ st0.spDelta)
    (hmem : ∀ b, SavedReg.bitIdx? (.dreg idx) = some b → (st0.getBit b).isOrig = true →
      MemHasTrackedBit s0.mem (sp0 - BitVec.ofNat 64 negOff) b rb0) :
    AbsFrameMatches sp0 rb0
      (match SavedReg.bitIdx? (.dreg idx) with | some b => st0.recordSave b negOff | none => st0) s0 := by
  cases hbi : SavedReg.bitIdx? (.dreg idx) with
  | none => exact hm0
  | some b => exact absFrameMatches_recordSave hm0 (savedReg_bitIdx_lt22 hbi) h8 hle (hmem b hbi)

private theorem cfg_restoreGprOpt {sp0 : BitVec 64} {rb0 : MachineRegs}
    (st0 : AbsFrameState) (s0 : State) (idx : BitVec 5) (negOff : Nat) (val : BitVec 64)
    (hm0 : AbsFrameMatches sp0 rb0 st0 s0)
    (hval : ∀ b, SavedReg.bitIdx? (.gpr idx) = some b →
      MemHasTrackedBit s0.mem (sp0 - BitVec.ofNat 64 negOff) b rb0 → val = readTrackedBit64 b rb0) :
    AbsFrameMatches sp0 rb0
      (match SavedReg.bitIdx? (.gpr idx) with | some b => st0.recordRestore b negOff | none => st0)
      (s0.writeReg .W64 (.gpr idx) val) := by
  cases hbi : SavedReg.bitIdx? (.gpr idx) with
  | none => exact absFrameMatches_writeGpr_untracked hm0 hbi
  | some b => exact absFrameMatches_recordRestore_gpr hm0 hbi (hval b hbi)

private theorem cfg_restoreDregOpt {sp0 : BitVec 64} {rb0 : MachineRegs}
    (st0 : AbsFrameState) (s0 : State) (idx : BitVec 5) (negOff : Nat) (val : BitVec 64)
    (hm0 : AbsFrameMatches sp0 rb0 st0 s0)
    (hval : ∀ b, SavedReg.bitIdx? (.dreg idx) = some b →
      MemHasTrackedBit s0.mem (sp0 - BitVec.ofNat 64 negOff) b rb0 → val = readTrackedBit64 b rb0) :
    AbsFrameMatches sp0 rb0
      (match SavedReg.bitIdx? (.dreg idx) with | some b => st0.recordRestore b negOff | none => st0)
      (s0.writeVReg128 idx (val.zeroExtend 128)) := by
  cases hbi : SavedReg.bitIdx? (.dreg idx) with
  | none => exact absFrameMatches_writeVReg_untracked hm0 hbi
  | some b => exact absFrameMatches_recordRestore_dreg hm0 hbi (hval b hbi)

private theorem cfg_sp_recSave (st0 : AbsFrameState) (b o : Nat) :
    (st0.recordSave b o).spDelta = st0.spDelta := by
  unfold AbsFrameState.recordSave; dsimp only; split <;> rfl

private theorem cfg_sp_recRest (st0 : AbsFrameState) (b o : Nat) :
    (st0.recordRestore b o).spDelta = st0.spDelta := by
  unfold AbsFrameState.recordRestore; split <;> (try split) <;> rfl

private theorem cfg_sp_inv (st0 : AbsFrameState) (o n : Nat) :
    (st0.invalidateSlotRange o n).spDelta = st0.spDelta := rfl

private theorem cfg_absFrameMatches_advancePC {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s : State} (hm : AbsFrameMatches sp0 rb0 st s) :
    AbsFrameMatches sp0 rb0 st s.advancePC := by
  rcases hm with ⟨hl, hsp', hbits'⟩
  exact ⟨hl, by cases s; exact hsp', fun b hb hb12 => by
    obtain ⟨ho, hs⟩ := hbits' b hb hb12
    exact ⟨fun h => by rw [ofState_advancePC]; exact ho h, fun o ho' => by cases s; exact hs o ho'⟩⟩

private theorem cfg_absFrameMatches_setPC {sp0 : BitVec 64} {rb0 : MachineRegs}
    {st : AbsFrameState} {s : State} {pc' : BitVec 64} (hm : AbsFrameMatches sp0 rb0 st s) :
    AbsFrameMatches sp0 rb0 st (s.setPC pc') := by
  rcases hm with ⟨hl, hsp', hbits'⟩
  exact ⟨hl, by cases s; exact hsp', fun b hb hb12 => by
    obtain ⟨ho, hs⟩ := hbits' b hb hb12
    exact ⟨fun h => by rw [ofState_setPC]; exact ho h, fun o ho' => by cases s; exact hs o ho'⟩⟩

private theorem cfg_exec_stpPre {base sp0 : BitVec 64} {bytes : List (BitVec 8)}
    {flavor : AbiFlavor} {rb0 : MachineRegs} {off nextOff maxStack : Nat}
    {i1 i2 : BitVec 5} {disp : BitVec 64}
    {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool} {s : State}
    (hbytes : bytes.length < 2 ^ 48)
    (hsp0_lo : maxStack ≤ sp0.toNat) (hsp0_hi : sp0.toNat < 2 ^ 48)
    (hspDelta_le : st.spDelta ≤ maxStack) (hspDelta_next : st'.spDelta ≤ maxStack)
    (htr : cfgTransferInstr flavor bytes.length off (.stp .W64 (.gpr i1) (.gpr i2) (.PreIndex .sp disp)) st = some (st', succs, isCall))
    (hm : AbsFrameMatches sp0 rb0 st s) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnextOk : (execInstPure (.stp .W64 (.gpr i1) (.gpr i2) (.PreIndex .sp disp)) s).status = .Running)
    (hnextPc : (execInstPure (.stp .W64 (.gpr i1) (.gpr i2) (.PreIndex .sp disp)) s).pc = base + BitVec.ofNat 64 nextOff)
    (hnextLt : nextOff < bytes.length) :
    nextOff ∈ succs ∧ nextOff % 4 = 0 ∧
      AbsFrameMatches sp0 rb0 st' (execInstPure (.stp .W64 (.gpr i1) (.gpr i2) (.PreIndex .sp disp)) s) := by
  have hfail (msg : String) (s0 : State) : (s0.setStatus (.Exception msg)).status ≠ .Running := by cases s0; simp [CpuState.setStatus]
  have hsp_eq : s.sp = sp0 - BitVec.ofNat 64 st.spDelta := hm.2.1
  dsimp only [cfgTransferInstr] at htr
  cases hk : decodeNegSpImm? disp with
  | none => rw [hk] at htr; cases htr
  | some k =>
    rw [hk] at htr; dsimp only at htr
    split at htr; · cases htr
    rename_i hin
    have hinF := Bool.eq_false_iff.mpr hin
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hinF
    obtain ⟨hmod, hlt'⟩ := hinF
    injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
    obtain ⟨hk16, hkpos, hdisp⟩ := decodeNegSpImm_sound hk
    have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
    dsimp only [execInstPure, execStp, evalAddrMode] at hnextOk hnextPc ⊢
    split at hnextOk; · exact absurd hnextOk (hfail _ _)
    rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
    split at hnextOk; · exact absurd hnextOk (hfail _ _)
    rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
    rw [hspR] at hnextPc ⊢
    have hpc' (m : Memory) : ((s.storeMem m).writeReg64 .sp (s.sp + disp)).advancePC.pc = s.pc + 4#64 := by cases s; rfl
    rw [hpc' _, hpc] at hnextPc
    have hno := nextOff_eq_add4 hbytes hlt' hnextLt hnextPc
    refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
    have hsp'le : st.spDelta + k ≤ maxStack := by
      have hsd : (match SavedReg.bitIdx? (.gpr i2) with
        | some b2 => if st.spDelta + k ≥ 8 then (match SavedReg.bitIdx? (.gpr i1) with
            | some b1 => ({ st with spDelta := st.spDelta + k }).recordSave b1 (st.spDelta + k)
            | none => { st with spDelta := st.spDelta + k }).recordSave b2 (st.spDelta + k - 8)
          else (match SavedReg.bitIdx? (.gpr i1) with
            | some b1 => ({ st with spDelta := st.spDelta + k }).recordSave b1 (st.spDelta + k)
            | none => { st with spDelta := st.spDelta + k })
        | none => (match SavedReg.bitIdx? (.gpr i1) with
            | some b1 => ({ st with spDelta := st.spDelta + k }).recordSave b1 (st.spDelta + k)
            | none => { st with spDelta := st.spDelta + k })).spDelta = st.spDelta + k := by
        cases SavedReg.bitIdx? (.gpr i1) <;> cases SavedReg.bitIdx? (.gpr i2) <;>
          simp only [cfg_sp_recSave] <;> (try (split <;> simp only [cfg_sp_recSave]))
      rw [← hsd]; exact hspDelta_next
    have hsp'_val : s.sp + disp = sp0 - BitVec.ofNat 64 (st.spDelta + k) := by
      rw [hsp_eq, hdisp, sp_sub_neg_eq]
    have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta + k) := by
      rw [hsp'_val]; exact untagDataAddr_eq_of_lt55 s (sub_toNat_lt55 (by omega) hsp0_hi)
    have hea2 : s.untagDataAddr (s.sp + disp + 8#64) = sp0 - BitVec.ofNat 64 (st.spDelta + k - 8) := by
      rw [hsp'_val, sp_sub_add_eq_sub (sp0 := sp0) (d := st.spDelta + k) (so := 8) (by omega)]
      exact untagDataAddr_eq_of_lt55 s (sub_toNat_lt55 (by omega) hsp0_hi)
    rw [hea1, hea2, hsp'_val, mem_writeSized_eq_writeBytes_any, mem_writeSized_eq_writeBytes_any]
    let m1 := s.mem.writeBytes (sp0 - BitVec.ofNat 64 (st.spDelta + k)) (leBytes64 (s.readReg64 (.gpr i1)))
    let m2 := m1.writeBytes (sp0 - BitVec.ofNat 64 (st.spDelta + k - 8)) (leBytes64 (s.readReg64 (.gpr i2)))
    let sEnd := ((s.storeMem m2).writeReg64 .sp (sp0 - BitVec.ofNat 64 (st.spDelta + k))).advancePC
    change AbsFrameMatches sp0 rb0 _ sEnd
    have hm1 : AbsFrameMatches sp0 rb0 { st with spDelta := st.spDelta + k } sEnd := by
      rcases hm with ⟨hlen, _, hbits⟩
      refine ⟨hlen, by cases s; rfl, fun b hb hb12 => ?_⟩
      obtain ⟨horig, hsave⟩ := hbits b hb hb12
      constructor
      · intro ho
        have hrb : MachineRegs.ofState sEnd = { MachineRegs.ofState s with sp := sp0 - BitVec.ofNat 64 (st.spDelta + k) } := by cases s; rfl
        rw [hrb]; exact regMatchesBit_with_sp hb hb12 _ (horig ho)
      · intro o hs
        obtain ⟨h8, hle, hmb⟩ := hsave o hs
        refine ⟨h8, Nat.le_trans hle (Nat.le_add_right _ _), ?_⟩
        have hmemEnd : sEnd.mem = m2 := by cases s; rfl
        rw [hmemEnd]
        have hm1_pres : MemHasTrackedBit m1 (sp0 - BitVec.ofNat 64 o) b rb0 :=
          memHasTrackedBit_writeBytes_disj s.mem (by simp [leBytes64])
            (fun i hi => by
              simp only [leBytes64, List.length_cons, List.length_nil]
              exact slot_disj_of_negOff (by omega) h8 (by omega) (by omega) (Or.inl (by omega)) i hi)
            hmb
        exact memHasTrackedBit_writeBytes_disj m1 (by simp [leBytes64])
          (fun i hi => by
            simp only [leBytes64, List.length_cons, List.length_nil]
            exact slot_disj_of_negOff (by omega) h8 (by omega) (by omega) (Or.inl (by omega)) i hi)
          hm1_pres
    have hge8 : st.spDelta + k ≥ 8 := by omega
    simp only [hge8, ↓reduceIte]
    have hm2 := cfg_saveGprOpt { st with spDelta := st.spDelta + k } sEnd i1 (st.spDelta + k) hm1
      (by omega) (Nat.le_refl _) (fun b1 hbi1 horig1 => by
        have hb1 : b1 < 22 := savedReg_bitIdx_lt22 hbi1
        have hb1_ne12 : b1 ≠ 12 := savedReg_bitIdx_ne12 hbi1
        have hmatch1 := (hm.2.2 b1 hb1 hb1_ne12).1 horig1
        have hval1 : s.readReg64 (.gpr i1) = readTrackedBit64 b1 rb0 := by
          rw [readGpr_ofState, readGpr_eq_readTrackedBit64 _ hbi1]
          exact readTrackedBit64_eq_of_regMatchesBit hb1 hmatch1
        have hmemEnd : sEnd.mem = m2 := by cases s; rfl
        rw [hmemEnd]
        have hself1 : MemHasTrackedBit m1 (sp0 - BitVec.ofNat 64 (st.spDelta + k)) b1 rb0 := by
          dsimp [m1]; rw [hval1]; exact memHasTrackedBit_writeBytes_self s.mem _ b1 rb0
        exact memHasTrackedBit_writeBytes_disj m1 (by simp [leBytes64])
          (fun i hi => by
            simp only [leBytes64, List.length_cons, List.length_nil]
            exact slot_disj_of_negOff (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) i hi)
          hself1)
    exact cfg_saveGprOpt _ sEnd i2 (st.spDelta + k - 8) hm2 (by omega)
      (by cases SavedReg.bitIdx? (.gpr i1) <;> simp only [cfg_sp_recSave] <;> omega)
      (fun b2 hbi2 horig2 => by
        have hb2 : b2 < 22 := savedReg_bitIdx_lt22 hbi2
        have hb2_ne12 : b2 ≠ 12 := savedReg_bitIdx_ne12 hbi2
        have hmatch2 := (hm2.2.2 b2 hb2 hb2_ne12).1 horig2
        have hrb_eq : MachineRegs.ofState sEnd = { MachineRegs.ofState s with sp := sp0 - BitVec.ofNat 64 (st.spDelta + k) } := by cases s; rfl
        have hval2 : s.readReg64 (.gpr i2) = readTrackedBit64 b2 rb0 := by
          rw [readGpr_ofState, readGpr_eq_readTrackedBit64 _ hbi2]
          rw [hrb_eq] at hmatch2
          exact readTrackedBit64_eq_of_regMatchesBit hb2 (regMatchesBit_with_sp_mp hb2 hb2_ne12 hmatch2)
        have hmemEnd : sEnd.mem = m2 := by cases s; rfl
        rw [hmemEnd]; dsimp [m2]; rw [hval2]
        exact memHasTrackedBit_writeBytes_self m1 _ b2 rb0)

private theorem cfg_exec_stpOff {base sp0 : BitVec 64} {bytes : List (BitVec 8)}
    {flavor : AbiFlavor} {rb0 : MachineRegs} {off nextOff maxStack : Nat}
    {i1 i2 : BitVec 5} {disp : BitVec 64}
    {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool} {s : State}
    (hbytes : bytes.length < 2 ^ 48)
    (hsp0_lo : maxStack ≤ sp0.toNat) (hsp0_hi : sp0.toNat < 2 ^ 48)
    (hspDelta_le : st.spDelta ≤ maxStack)
    (htr : cfgTransferInstr flavor bytes.length off (.stp .W64 (.gpr i1) (.gpr i2) (.Offset .sp disp)) st = some (st', succs, isCall))
    (hm : AbsFrameMatches sp0 rb0 st s) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnextOk : (execInstPure (.stp .W64 (.gpr i1) (.gpr i2) (.Offset .sp disp)) s).status = .Running)
    (hnextPc : (execInstPure (.stp .W64 (.gpr i1) (.gpr i2) (.Offset .sp disp)) s).pc = base + BitVec.ofNat 64 nextOff)
    (hnextLt : nextOff < bytes.length) :
    nextOff ∈ succs ∧ nextOff % 4 = 0 ∧
      AbsFrameMatches sp0 rb0 st' (execInstPure (.stp .W64 (.gpr i1) (.gpr i2) (.Offset .sp disp)) s) := by
  have hfail (msg : String) (s0 : State) : (s0.setStatus (.Exception msg)).status ≠ .Running := by cases s0; simp [CpuState.setStatus]
  have hsp_eq : s.sp = sp0 - BitVec.ofNat 64 st.spDelta := hm.2.1
  have hsp_sp0_lo : st.spDelta ≤ sp0.toNat := Nat.le_trans hspDelta_le hsp0_lo
  dsimp only [cfgTransferInstr] at htr
  cases hso : decodePosOff? disp with
  | none => rw [hso] at htr; cases htr
  | some so =>
    rw [hso] at htr; dsimp only at htr
    split at htr; · cases htr
    rename_i hc
    have hcF := Bool.eq_false_iff.mpr hc
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hcF
    obtain ⟨⟨hmod, hlt'⟩, hbnd'⟩ := hcF
    injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
    have hdisp := decodePosOff_sound hso
    have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
    dsimp only [execInstPure, execStp, evalAddrMode] at hnextOk hnextPc ⊢
    split at hnextOk; · exact absurd hnextOk (hfail _ _)
    rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
    split at hnextOk; · exact absurd hnextOk (hfail _ _)
    rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
    rw [hspR] at hnextPc ⊢
    have hpc' (m : Memory) : (s.storeMem m).advancePC.pc = s.pc + 4#64 := by cases s; rfl
    rw [hpc' _, hpc] at hnextPc
    have hno := nextOff_eq_add4 hbytes hlt' hnextLt hnextPc
    refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
    have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
      rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
      exact sp_sub_add_eq_sub (by omega)
    have hea2 : s.untagDataAddr (s.sp + disp + 8#64) = sp0 - BitVec.ofNat 64 (st.spDelta - so - 8) := by
      rw [hsp_eq, hdisp, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
      rw [sp_sub_add_eq_sub (by omega), Nat.sub_add_eq]
    have hea2_off : sp0 - BitVec.ofNat 64 (st.spDelta - so - 8) =
        (sp0 - BitVec.ofNat 64 (st.spDelta - so)) + BitVec.ofNat 64 (leBytes64 (s.readReg64 (.gpr i1))).length := by
      simp only [leBytes64, List.length_cons, List.length_nil]
      rw [sp_sub_add_eq_sub (by omega)]
    rw [hea1, hea2, mem_writeSized_eq_writeBytes_any, mem_writeSized_eq_writeBytes_any]
    let m1 := s.mem.writeBytes (sp0 - BitVec.ofNat 64 (st.spDelta - so)) (leBytes64 (s.readReg64 (.gpr i1)))
    let m2 := m1.writeBytes (sp0 - BitVec.ofNat 64 (st.spDelta - so - 8)) (leBytes64 (s.readReg64 (.gpr i2)))
    change AbsFrameMatches sp0 rb0 _ (s.storeMem m2).advancePC
    have hm2_eq : m2 = s.mem.writeBytes (sp0 - BitVec.ofNat 64 (st.spDelta - so))
        (leBytes64 (s.readReg64 (.gpr i1)) ++ leBytes64 (s.readReg64 (.gpr i2))) := by
      dsimp [m2, m1]; rw [hea2_off, writeBytes_append]
    have hinv := absFrameMatches_invalidateSlotRange hm (negOff := st.spDelta - so) (width := 16)
      (bs := leBytes64 (s.readReg64 (.gpr i1)) ++ leBytes64 (s.readReg64 (.gpr i2)))
      (by simp [leBytes64]) (by omega) (by omega) (by omega)
    rw [← hm2_eq] at hinv
    have hinv_pc := cfg_absFrameMatches_advancePC hinv
    have hm2 := cfg_saveGprOpt _ (s.storeMem m2).advancePC i1 (st.spDelta - so) hinv_pc (by omega)
      (by rw [cfg_sp_inv]; omega) (fun b1 hbi1 horig1 => by
        have hb1 : b1 < 22 := savedReg_bitIdx_lt22 hbi1
        have hb1_ne12 : b1 ≠ 12 := savedReg_bitIdx_ne12 hbi1
        have hmatch1 := (hinv_pc.2.2 b1 hb1 hb1_ne12).1 horig1
        rw [ofState_advancePC, ofState_storeMem] at hmatch1
        have hval1 : s.readReg64 (.gpr i1) = readTrackedBit64 b1 rb0 := by
          rw [readGpr_ofState, readGpr_eq_readTrackedBit64 _ hbi1]
          exact readTrackedBit64_eq_of_regMatchesBit hb1 hmatch1
        have hself1 : MemHasTrackedBit m1 (sp0 - BitVec.ofNat 64 (st.spDelta - so)) b1 rb0 := by
          dsimp only [m1]; rw [hval1]; exact memHasTrackedBit_writeBytes_self s.mem _ b1 rb0
        exact memHasTrackedBit_writeBytes_disj m1 (by simp [leBytes64])
          (fun i hi => by
            simp only [leBytes64, List.length_cons, List.length_nil]
            exact slot_disj_of_negOff (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) i hi)
          hself1)
    exact cfg_saveGprOpt _ (s.storeMem m2).advancePC i2 (st.spDelta - so - 8) hm2 (by omega)
      (by cases SavedReg.bitIdx? (.gpr i1) <;> simp only [cfg_sp_recSave, cfg_sp_inv] <;> omega) (fun b2 hbi2 horig2 => by
        have hb2 : b2 < 22 := savedReg_bitIdx_lt22 hbi2
        have hb2_ne12 : b2 ≠ 12 := savedReg_bitIdx_ne12 hbi2
        have hmatch2 := (hm2.2.2 b2 hb2 hb2_ne12).1 horig2
        rw [ofState_advancePC, ofState_storeMem] at hmatch2
        have hval2 : s.readReg64 (.gpr i2) = readTrackedBit64 b2 rb0 := by
          rw [readGpr_ofState, readGpr_eq_readTrackedBit64 _ hbi2]
          exact readTrackedBit64_eq_of_regMatchesBit hb2 hmatch2
        dsimp only [m2]; rw [hval2]; exact memHasTrackedBit_writeBytes_self m1 _ b2 rb0)

private theorem cfg_exec_stpSimdOff {base sp0 : BitVec 64} {bytes : List (BitVec 8)}
    {flavor : AbiFlavor} {rb0 : MachineRegs} {off nextOff maxStack : Nat}
    {v1 v2 : VReg} {disp : BitVec 64}
    {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool} {s : State}
    (hbytes : bytes.length < 2 ^ 48)
    (hsp0_lo : maxStack ≤ sp0.toNat) (hsp0_hi : sp0.toNat < 2 ^ 48)
    (hspDelta_le : st.spDelta ≤ maxStack)
    (htr : cfgTransferInstr flavor bytes.length off (.stpSimd .D64 v1 v2 (.Offset .sp disp)) st = some (st', succs, isCall))
    (hm : AbsFrameMatches sp0 rb0 st s) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnextOk : (execInstPure (.stpSimd .D64 v1 v2 (.Offset .sp disp)) s).status = .Running)
    (hnextPc : (execInstPure (.stpSimd .D64 v1 v2 (.Offset .sp disp)) s).pc = base + BitVec.ofNat 64 nextOff)
    (hnextLt : nextOff < bytes.length) :
    nextOff ∈ succs ∧ nextOff % 4 = 0 ∧
      AbsFrameMatches sp0 rb0 st' (execInstPure (.stpSimd .D64 v1 v2 (.Offset .sp disp)) s) := by
  have hfail (msg : String) (s0 : State) : (s0.setStatus (.Exception msg)).status ≠ .Running := by cases s0; simp [CpuState.setStatus]
  have hsp_eq : s.sp = sp0 - BitVec.ofNat 64 st.spDelta := hm.2.1
  have hsp_sp0_lo : st.spDelta ≤ sp0.toNat := Nat.le_trans hspDelta_le hsp0_lo
  dsimp only [cfgTransferInstr] at htr
  cases hso : decodePosOff? disp with
  | none => rw [hso] at htr; cases htr
  | some so =>
    rw [hso] at htr; dsimp only at htr
    split at htr; · cases htr
    rename_i hc
    have hcF := Bool.eq_false_iff.mpr hc
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hcF
    obtain ⟨⟨hmod, hlt'⟩, hbnd'⟩ := hcF
    injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
    have hdisp := decodePosOff_sound hso
    have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
    dsimp only [execInstPure, evalAddrMode] at hnextOk hnextPc ⊢
    split at hnextOk; · exact absurd hnextOk (hfail _ _)
    rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
    split at hnextOk; · exact absurd hnextOk (hfail _ _)
    rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
    rw [hspR] at hnextPc ⊢
    have hpc' (m : Memory) : (s.storeMem m).advancePC.pc = s.pc + 4#64 := by cases s; rfl
    rw [hpc' _, hpc] at hnextPc
    have hno := nextOff_eq_add4 hbytes hlt' hnextLt hnextPc
    refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
    have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
      rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
      exact sp_sub_add_eq_sub (by omega)
    have hea2 : s.untagDataAddr (s.sp + disp + 8#64) = sp0 - BitVec.ofNat 64 (st.spDelta - so - 8) := by
      rw [hsp_eq, hdisp, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
      rw [sp_sub_add_eq_sub (by omega), Nat.sub_add_eq]
    have hea2_off : sp0 - BitVec.ofNat 64 (st.spDelta - so - 8) =
        (sp0 - BitVec.ofNat 64 (st.spDelta - so)) + BitVec.ofNat 64 (leBytes64 ((s.readVReg128 v1).truncate 64)).length := by
      simp only [leBytes64, List.length_cons, List.length_nil]
      rw [sp_sub_add_eq_sub (by omega)]
    rw [hea1, hea2, mem_writeSimdSized_eq_writeBytes_any, mem_writeSimdSized_eq_writeBytes_any]
    let m1 := s.mem.writeBytes (sp0 - BitVec.ofNat 64 (st.spDelta - so)) (leBytes64 ((s.readVReg128 v1).truncate 64))
    let m2 := m1.writeBytes (sp0 - BitVec.ofNat 64 (st.spDelta - so - 8)) (leBytes64 ((s.readVReg128 v2).truncate 64))
    change AbsFrameMatches sp0 rb0 _ (s.storeMem m2).advancePC
    have hm2_eq : m2 = s.mem.writeBytes (sp0 - BitVec.ofNat 64 (st.spDelta - so))
        (leBytes64 ((s.readVReg128 v1).truncate 64) ++ leBytes64 ((s.readVReg128 v2).truncate 64)) := by
      dsimp [m2, m1]; rw [hea2_off, writeBytes_append]
    have hinv := absFrameMatches_invalidateSlotRange hm (negOff := st.spDelta - so) (width := 16)
      (bs := leBytes64 ((s.readVReg128 v1).truncate 64) ++ leBytes64 ((s.readVReg128 v2).truncate 64))
      (by simp [leBytes64]) (by omega) (by omega) (by omega)
    rw [← hm2_eq] at hinv
    have hinv_pc := cfg_absFrameMatches_advancePC hinv
    have hm2 := cfg_saveDregOpt _ (s.storeMem m2).advancePC v1 (st.spDelta - so) hinv_pc (by omega)
      (by rw [cfg_sp_inv]; omega) (fun b1 hbi1 horig1 => by
        have hb1 : b1 < 22 := savedReg_bitIdx_lt22 hbi1
        have hb1_ne12 : b1 ≠ 12 := savedReg_bitIdx_ne12 hbi1
        have hmatch1 := (hinv_pc.2.2 b1 hb1 hb1_ne12).1 horig1
        rw [ofState_advancePC, ofState_storeMem] at hmatch1
        have hval1 : (s.readVReg128 v1).truncate 64 = readTrackedBit64 b1 rb0 := by
          rw [readVReg128_ofState, readVReg64_eq_readTrackedBit64 _ hbi1]
          exact readTrackedBit64_eq_of_regMatchesBit hb1 hmatch1
        have hself1 : MemHasTrackedBit m1 (sp0 - BitVec.ofNat 64 (st.spDelta - so)) b1 rb0 := by
          dsimp only [m1]; rw [hval1]; exact memHasTrackedBit_writeBytes_self s.mem _ b1 rb0
        exact memHasTrackedBit_writeBytes_disj m1 (by simp [leBytes64])
          (fun i hi => by
            simp only [leBytes64, List.length_cons, List.length_nil]
            exact slot_disj_of_negOff (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) i hi)
          hself1)
    exact cfg_saveDregOpt _ (s.storeMem m2).advancePC v2 (st.spDelta - so - 8) hm2 (by omega)
      (by cases SavedReg.bitIdx? (.dreg v1) <;> simp only [cfg_sp_recSave, cfg_sp_inv] <;> omega) (fun b2 hbi2 horig2 => by
        have hb2 : b2 < 22 := savedReg_bitIdx_lt22 hbi2
        have hb2_ne12 : b2 ≠ 12 := savedReg_bitIdx_ne12 hbi2
        have hmatch2 := (hm2.2.2 b2 hb2 hb2_ne12).1 horig2
        rw [ofState_advancePC, ofState_storeMem] at hmatch2
        have hval2 : (s.readVReg128 v2).truncate 64 = readTrackedBit64 b2 rb0 := by
          rw [readVReg128_ofState, readVReg64_eq_readTrackedBit64 _ hbi2]
          exact readTrackedBit64_eq_of_regMatchesBit hb2 hmatch2
        dsimp only [m2]; rw [hval2]; exact memHasTrackedBit_writeBytes_self m1 _ b2 rb0)

private theorem cfg_exec_ldpPost {base sp0 : BitVec 64} {bytes : List (BitVec 8)}
    {flavor : AbiFlavor} {rb0 : MachineRegs} {off nextOff maxStack : Nat}
    {i1 i2 : BitVec 5} {disp : BitVec 64}
    {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool} {s : State}
    (hbytes : bytes.length < 2 ^ 48)
    (hsp0_lo : maxStack ≤ sp0.toNat) (hsp0_hi : sp0.toNat < 2 ^ 48)
    (hspDelta_le : st.spDelta ≤ maxStack)
    (htr : cfgTransferInstr flavor bytes.length off (.ldp .W64 false (.gpr i1) (.gpr i2) (.PostIndex .sp disp)) st = some (st', succs, isCall))
    (hm : AbsFrameMatches sp0 rb0 st s) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnextOk : (execInstPure (.ldp .W64 false (.gpr i1) (.gpr i2) (.PostIndex .sp disp)) s).status = .Running)
    (hnextPc : (execInstPure (.ldp .W64 false (.gpr i1) (.gpr i2) (.PostIndex .sp disp)) s).pc = base + BitVec.ofNat 64 nextOff)
    (hnextLt : nextOff < bytes.length) :
    nextOff ∈ succs ∧ nextOff % 4 = 0 ∧
      AbsFrameMatches sp0 rb0 st' (execInstPure (.ldp .W64 false (.gpr i1) (.gpr i2) (.PostIndex .sp disp)) s) := by
  have hfail (msg : String) (s0 : State) : (s0.setStatus (.Exception msg)).status ≠ .Running := by cases s0; simp [CpuState.setStatus]
  have hsp_eq : s.sp = sp0 - BitVec.ofNat 64 st.spDelta := hm.2.1
  have hsp_sp0_lo : st.spDelta ≤ sp0.toNat := Nat.le_trans hspDelta_le hsp0_lo
  dsimp only [cfgTransferInstr] at htr
  cases hk : decodePosSpImm? disp with
  | none => rw [hk] at htr; cases htr
  | some k =>
    rw [hk] at htr; dsimp only at htr
    split at htr; · cases htr
    rename_i hc
    have hcF := Bool.eq_false_iff.mpr hc
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hcF
    obtain ⟨⟨⟨hmod, hlt'⟩, hk_le'⟩, h16_le'⟩ := hcF
    injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
    obtain ⟨_, _, hdisp⟩ := decodePosSpImm_sound hk
    have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
    dsimp only [execInstPure, execLdp, evalAddrMode] at hnextOk hnextPc ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
    split at hnextOk; · exact absurd hnextOk (hfail _ _)
    rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
    split at hnextOk; · exact absurd hnextOk (hfail _ _)
    rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
    rw [hspR] at hnextPc ⊢
    have hpc' (v1 v2 : BitVec 64) : (((s.writeReg64 .sp (s.sp + disp)).writeReg .W64 (.gpr i1) v1).writeReg .W64 (.gpr i2) v2).advancePC.pc =
        s.pc + 4#64 := by
      simp [CpuState.advancePC, state_writeReg_pc, state_writeReg64_pc]
    rw [hpc' _ _, hpc] at hnextPc
    have hno := nextOff_eq_add4 hbytes hlt' hnextLt hnextPc
    refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
    have hea1 : s.untagDataAddr s.sp = sp0 - BitVec.ofNat 64 st.spDelta := by
      rw [hsp_eq]; exact untagDataAddr_eq_of_lt55 s (sub_toNat_lt55 hsp_sp0_lo hsp0_hi)
    have hea2 : s.untagDataAddr (s.sp + 8#64) = sp0 - BitVec.ofNat 64 (st.spDelta - 8) := by
      rw [hsp_eq, sp_sub_add_eq_sub (by omega)]
      exact untagDataAddr_eq_of_lt55 s (sub_toNat_lt55 (by omega) hsp0_hi)
    have hsp_new : s.sp + disp = sp0 - BitVec.ofNat 64 (st.spDelta - k) := by
      rw [hsp_eq, hdisp]; exact sp_sub_add_eq_sub hk_le'
    rw [hea1, hea2, hsp_new, state_writeReg_comm_sp, state_writeReg_comm_sp]
    have hm1 := cfg_restoreGprOpt st s i1 st.spDelta (s.mem.readSized .X64 false (sp0 - BitVec.ofNat 64 st.spDelta))
      hm (fun b1 _ hmb => mem_read64_eq_of_memHasTrackedBit hmb)
    have hm2 := cfg_restoreGprOpt _ _ i2 (st.spDelta - 8)
      (s.mem.readSized .X64 false (sp0 - BitVec.ofNat 64 (st.spDelta - 8))) hm1
      (fun b2 _ hmb => by rw [state_writeReg_mem] at hmb; exact mem_read64_eq_of_memHasTrackedBit hmb)
    exact cfg_absFrameMatches_advancePC (cfg_shrinkSp _ _ (st.spDelta - k) hm2)

/-- Single-step ISA soundness of `cfgTransferInstr` directly against `Arm64.execInstPure`:
    for any non-call, non-`RET` instruction `inst` accepted by `cfgTransferInstr`, a concrete
    `CfgExecStep.exec` transition lands in an in-bounds 4-byte-aligned successor `nextOff ∈ succs`
    and preserves `AbsFrameMatches`. -/
theorem cfgTransferInstr_exec_sound {base sp0 : BitVec 64} {bytes : List (BitVec 8)}
    {flavor : AbiFlavor} {rb0 : MachineRegs} {off nextOff maxStack : Nat}
    {inst : Instr} {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool} {s : State}
    (hbytes : bytes.length < 2 ^ 48)
    (hmax_lt : maxStack < 2 ^ 48)
    (hsp0_lo : maxStack ≤ sp0.toNat)
    (hsp0_hi : sp0.toNat < 2 ^ 48)
    (hspDelta_le : st.spDelta ≤ maxStack)
    (hspDelta_next : st'.spDelta ≤ maxStack)
    (htr : cfgTransferInstr flavor bytes.length off inst st = some (st', succs, isCall))
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hnotCall : ∀ d, inst ≠ .bl d)
    (hnotCallR : ∀ r, inst ≠ .blr r)
    (hnotRet : ∀ r, inst ≠ .ret r)
    (hnextOk : (execInstPure inst s).status = .Running)
    (hnextPc : (execInstPure inst s).pc = base + BitVec.ofNat 64 nextOff)
    (hnextLt : nextOff < bytes.length)
    (hframeDisj : cfgIsNonSpMemWrite inst = true →
      ∀ a : BitVec 64,
        (∃ k : Nat, k < (sp0 - s.sp).toNat ∧ a = sp0 - BitVec.ofNat 64 (k + 1)) →
        (execInstPure inst s).mem.read8 a = s.mem.read8 a) :
    nextOff ∈ succs ∧ nextOff % 4 = 0 ∧ AbsFrameMatches sp0 rb0 st' (execInstPure inst s) := by
  have hfail (msg : String) (s0 : State) : (s0.setStatus (.Exception msg)).status ≠ .Running := by
    cases s0; simp [CpuState.setStatus]
  have hsp_eq : s.sp = sp0 - BitVec.ofNat 64 st.spDelta := hm.2.1
  have hsp_sp0_lo : st.spDelta ≤ sp0.toNat := Nat.le_trans hspDelta_le hsp0_lo
  have hpc_of_add4 {s' : State} (hs'pc : s'.pc = s.pc + 4#64) (hin : (off + 4) % 4 = 0 ∧ off + 4 < bytes.length)
      (hn : s'.pc = base + BitVec.ofNat 64 nextOff) :
      nextOff = off + 4 := by
    rw [hs'pc, hpc] at hn
    exact nextOff_eq_add4 hbytes hin.2 hnextLt hn
  -- Now dispatch on `inst` matching `cfgTransferInstr`.
  let _ := hmax_lt
  cases inst with
  | addSubImm w op rd rn imm12 shift12 =>
    cases w with
    | W32 => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
    | W64 =>
      cases op with
      | ADDS | SUBS => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
      | SUB =>
        cases rd with
        | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
        | sp =>
          cases rn with
          | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
          | sp =>
            dsimp only [cfgTransferInstr] at htr
            split at htr; rotate_left; · cases htr
            rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨_, hmod, hlt⟩ := hc
            injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
            have hpc' : (execInstPure (.addSubImm .W64 .SUB .sp .sp imm12 shift12) s).pc = s.pc + 4#64 := by
              cases s; rfl
            have hno := hpc_of_add4 hpc' ⟨hmod, hlt⟩ hnextPc
            refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
            rcases hm with ⟨hlen, hspEq, hbits⟩
            have hsp' : (execInstPure (.addSubImm .W64 .SUB .sp .sp imm12 shift12) s).sp =
                sp0 - BitVec.ofNat 64 (st.spDelta + addSubImmVal imm12 shift12) := by
              have hspEval : (execInstPure (.addSubImm .W64 .SUB .sp .sp imm12 shift12) s).sp =
                  (AsmCore.AddWithCarry64 s.sp (~~~(if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64)) true).1 := by
                have hspR : s.readReg .W64 .sp = s.sp := by cases s; rfl
                dsimp only [execInstPure, execAddSubImm, evalAddSub, CpuState.writeReg,
                  CpuState.writeReg64, CpuState.advancePC]
                rw [hspR]; rfl
              rw [hspEval, AtomSep.AddWithCarry64_sub_fst, hspEq, addSubImm_immVal_eq, BitVec.ofNat_add]
              simp [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
            have hmem' : (execInstPure (.addSubImm .W64 .SUB .sp .sp imm12 shift12) s).mem = s.mem := by
              cases s; rfl
            refine ⟨hlen, hsp', fun b hb hb12 => ?_⟩
            obtain ⟨horig, hsave⟩ := hbits b hb hb12
            constructor
            · intro ho
              have hrb : MachineRegs.ofState (execInstPure (.addSubImm .W64 .SUB .sp .sp imm12 shift12) s) =
                  { MachineRegs.ofState s with sp := (execInstPure (.addSubImm .W64 .SUB .sp .sp imm12 shift12) s).sp } := by
                dsimp only [execInstPure, execAddSubImm, evalAddSub, CpuState.writeReg,
                  CpuState.writeReg64, CpuState.advancePC]
                rfl
              rw [hrb]
              exact regMatchesBit_with_sp hb hb12 _ (horig ho)
            · intro negOff hs
              obtain ⟨h8, hle, hmb⟩ := hsave negOff hs
              rw [hmem']; exact ⟨h8, Nat.le_trans hle (Nat.le_add_right _ _), hmb⟩
      | ADD =>
        cases rd with
        | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
        | sp =>
          cases rn with
          | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
          | sp =>
            dsimp only [cfgTransferInstr] at htr
            split at htr; rotate_left; · cases htr
            rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨_, hk_le⟩, hmod, hlt⟩ := hc
            injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
            have hpc' : (execInstPure (.addSubImm .W64 .ADD .sp .sp imm12 shift12) s).pc = s.pc + 4#64 := by
              cases s; rfl
            have hno := hpc_of_add4 hpc' ⟨hmod, hlt⟩ hnextPc
            refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
            have hsp' : s.sp + (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) =
                sp0 - BitVec.ofNat 64 (st.spDelta - addSubImmVal imm12 shift12) := by
              rw [hsp_eq, addSubImm_immVal_eq]
              exact sp_sub_add_eq_sub hk_le
            have hstepEq : execInstPure (.addSubImm .W64 .ADD .sp .sp imm12 shift12) s =
                (s.writeReg64 .sp (sp0 - BitVec.ofNat 64 (st.spDelta - addSubImmVal imm12 shift12))).advancePC := by
              have hspR : s.readReg .W64 .sp = s.sp := by cases s; rfl
              dsimp only [execInstPure, execAddSubImm, evalAddSub, CpuState.writeReg]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hspR, AtomSep.AddWithCarry64_add_fst, hsp']
            rw [hstepEq]
            exact cfg_absFrameMatches_advancePC (cfg_shrinkSp st s (st.spDelta - addSubImmVal imm12 shift12) hm)
  | stp w rt1 rt2 addr =>
    cases w with
    | W32 => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
    | W64 =>
      cases rt1 with
      | sp | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
      | gpr i1 =>
        cases rt2 with
        | sp | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
        | gpr i2 =>
          cases addr with
          | PreIndex base disp =>
            cases base with
            | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
            | sp => exact cfg_exec_stpPre hbytes hsp0_lo hsp0_hi hspDelta_le hspDelta_next htr hm hpc hnextOk hnextPc hnextLt
          | Offset base disp =>
            cases base with
            | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
            | sp => exact cfg_exec_stpOff hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt
          | UnscaledOffset _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
            exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
  | str sz rt addr =>
    cases sz with
    | B8 | H16 | W32 => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
    | X64 =>
      cases rt with
      | sp | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
      | gpr i1 =>
        cases addr with
        | Offset base disp =>
          cases base with
          | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
          | sp =>
            dsimp only [cfgTransferInstr] at htr
            cases hso : decodePosOff? disp with
            | none => rw [hso] at htr; cases htr
            | some so =>
              rw [hso] at htr; dsimp only at htr
              split at htr; · cases htr
              rename_i hc
              have hcF := Bool.eq_false_iff.mpr hc
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
                decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hcF
              obtain ⟨⟨hmod, hlt'⟩, hbnd'⟩ := hcF
              injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
              have hdisp := decodePosOff_sound hso
              have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
              dsimp only [execInstPure, execStr, evalAddrMode] at hnextOk hnextPc ⊢
              split at hnextOk; · exact absurd hnextOk (hfail _ _)
              rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
              split at hnextOk; · exact absurd hnextOk (hfail _ _)
              rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
              rw [hspR] at hnextPc ⊢
              have hpc' (m : Memory) : (s.storeMem m).advancePC.pc = s.pc + 4#64 := by cases s; rfl
              have hno := hpc_of_add4 (hpc' _) ⟨hmod, hlt'⟩ hnextPc
              refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
              have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
                rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
                exact sp_sub_add_eq_sub (by omega)
              rw [hea1, mem_writeSized_eq_writeBytes_any]
              have hinv := absFrameMatches_invalidateSlotRange hm (negOff := st.spDelta - so) (width := 8)
                (bs := encodeMemSizedPure .X64 (s.readReg64 (.gpr i1))) (by simp [encodeMemSizedPure, leBytes64]) (by omega) (by omega) (by omega)
              have hinv_pc := cfg_absFrameMatches_advancePC hinv
              exact cfg_saveGprOpt _ _ i1 (st.spDelta - so) hinv_pc (by omega)
                (by rw [cfg_sp_inv]; omega) (fun b1 hbi1 horig1 => by
                  have hb1 : b1 < 22 := savedReg_bitIdx_lt22 hbi1
                  have hb1_ne12 : b1 ≠ 12 := savedReg_bitIdx_ne12 hbi1
                  have hmatch1 := (hinv_pc.2.2 b1 hb1 hb1_ne12).1 horig1
                  rw [ofState_advancePC, ofState_storeMem] at hmatch1
                  have hval1 : s.readReg64 (.gpr i1) = readTrackedBit64 b1 rb0 := by
                    rw [readGpr_ofState, readGpr_eq_readTrackedBit64 _ hbi1]
                    exact readTrackedBit64_eq_of_regMatchesBit hb1 hmatch1
                  show MemHasTrackedBit (s.mem.writeBytes _ (leBytes64 (s.readReg64 (.gpr i1)))) _ b1 rb0
                  rw [hval1]; exact memHasTrackedBit_writeBytes_self s.mem _ b1 rb0)
        | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
          exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
  | stpSimd sz v1 v2 addr =>
    cases sz with
    | B8 | H16 | S32 | Q128 => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
    | D64 =>
      cases addr with
      | Offset base disp =>
        cases base with
        | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
        | sp => exact cfg_exec_stpSimdOff hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt
      | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
        exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
  | ldp w signed rt1 rt2 addr =>
    cases w with
    | W32 => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
    | W64 =>
      cases signed with
      | true => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
      | false =>
        cases rt1 with
        | sp | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
        | gpr i1 =>
          cases rt2 with
          | sp | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
          | gpr i2 =>
            cases addr with
            | PostIndex base disp =>
              cases base with
              | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
              | sp => exact cfg_exec_ldpPost hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt
            | Offset base disp =>
              cases base with
              | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
              | sp =>
                dsimp only [cfgTransferInstr] at htr
                cases hso : decodePosOff? disp with
                | none => rw [hso] at htr; cases htr
                | some so =>
                  rw [hso] at htr; dsimp only at htr
                  split at htr; · cases htr
                  rename_i hc
                  have hcF := Bool.eq_false_iff.mpr hc
                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
                    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hcF
                  obtain ⟨⟨hmod, hlt'⟩, hbnd'⟩ := hcF
                  injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
                  have hdisp := decodePosOff_sound hso
                  have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
                  dsimp only [execInstPure, execLdp, evalAddrMode] at hnextOk hnextPc ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
                  split at hnextOk; · exact absurd hnextOk (hfail _ _)
                  rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
                  split at hnextOk; · exact absurd hnextOk (hfail _ _)
                  rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
                  rw [hspR] at hnextPc ⊢
                  have hpc' (v1 v2 : BitVec 64) : ((s.writeReg .W64 (.gpr i1) v1).writeReg .W64 (.gpr i2) v2).advancePC.pc = s.pc + 4#64 := by
                    simp [CpuState.advancePC, state_writeReg_pc]
                  have hno := hpc_of_add4 (hpc' _ _) ⟨hmod, hlt'⟩ hnextPc
                  refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
                  have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
                    rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
                    exact sp_sub_add_eq_sub (by omega)
                  have hea2 : s.untagDataAddr (s.sp + disp + 8#64) = sp0 - BitVec.ofNat 64 (st.spDelta - so - 8) := by
                    rw [hsp_eq, hdisp, BitVec.add_assoc, ← BitVec.ofNat_add]
                    rw [untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
                    rw [sp_sub_add_eq_sub (by omega), Nat.sub_add_eq]
                  rw [hea1, hea2]
                  have hm1 := cfg_restoreGprOpt st s i1 (st.spDelta - so)
                    (s.mem.readSized .X64 false (sp0 - BitVec.ofNat 64 (st.spDelta - so))) hm
                    (fun b1 _ hmb => mem_read64_eq_of_memHasTrackedBit hmb)
                  have hm2 := cfg_restoreGprOpt _ _ i2 (st.spDelta - so - 8)
                    (s.mem.readSized .X64 false (sp0 - BitVec.ofNat 64 (st.spDelta - so - 8))) hm1
                    (fun b2 _ hmb => by rw [state_writeReg_mem] at hmb; exact mem_read64_eq_of_memHasTrackedBit hmb)
                  exact cfg_absFrameMatches_advancePC hm2
            | UnscaledOffset _ _ | PreIndex _ _ | RegOffset _ _ _ _ =>
              exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
  | ldr w sz signed rt addr =>
    cases w with
    | W32 => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
    | W64 =>
      cases sz with
      | B8 | H16 | W32 => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
      | X64 =>
        cases signed with
        | true => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
        | false =>
          cases rt with
          | sp | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
          | gpr i1 =>
            cases addr with
            | Offset base disp =>
              cases base with
              | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
              | sp =>
                dsimp only [cfgTransferInstr] at htr
                cases hso : decodePosOff? disp with
                | none => rw [hso] at htr; cases htr
                | some so =>
                  rw [hso] at htr; dsimp only at htr
                  split at htr; · cases htr
                  rename_i hc
                  have hcF := Bool.eq_false_iff.mpr hc
                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
                    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hcF
                  obtain ⟨⟨hmod, hlt'⟩, hbnd'⟩ := hcF
                  injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
                  have hdisp := decodePosOff_sound hso
                  have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
                  dsimp only [execInstPure, execLdr, evalAddrMode] at hnextOk hnextPc ⊢
                  split at hnextOk; · exact absurd hnextOk (hfail _ _)
                  rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
                  split at hnextOk; · exact absurd hnextOk (hfail _ _)
                  rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
                  rw [hspR] at hnextPc ⊢
                  have hpc' (v1 : BitVec 64) : (s.writeReg .W64 (.gpr i1) v1).advancePC.pc = s.pc + 4#64 := by
                    simp [CpuState.advancePC, state_writeReg_pc]
                  have hno := hpc_of_add4 (hpc' _) ⟨hmod, hlt'⟩ hnextPc
                  refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
                  have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
                    rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
                    exact sp_sub_add_eq_sub (by omega)
                  rw [hea1]
                  have hm1 := cfg_restoreGprOpt st s i1 (st.spDelta - so)
                    (s.mem.readSized .X64 false (sp0 - BitVec.ofNat 64 (st.spDelta - so))) hm
                    (fun b1 _ hmb => mem_read64_eq_of_memHasTrackedBit hmb)
                  exact cfg_absFrameMatches_advancePC hm1
            | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
              exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
  | ldpSimd sz v1 v2 addr =>
    cases sz with
    | B8 | H16 | S32 | Q128 => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
    | D64 =>
      cases addr with
      | Offset base disp =>
        cases base with
        | gpr _ | xzr => exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
        | sp =>
          dsimp only [cfgTransferInstr] at htr
          cases hso : decodePosOff? disp with
          | none => rw [hso] at htr; cases htr
          | some so =>
            rw [hso] at htr; dsimp only at htr
            split at htr; · cases htr
            rename_i hc
            have hcF := Bool.eq_false_iff.mpr hc
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hcF
            obtain ⟨⟨hmod, hlt'⟩, hbnd'⟩ := hcF
            injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
            have hdisp := decodePosOff_sound hso
            have hspR : s.readReg64 .sp = s.sp := by cases s; rfl
            dsimp only [execInstPure, evalAddrMode] at hnextOk hnextPc ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h1; simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnextOk hnextPc ⊢
            split at hnextOk; · exact absurd hnextOk (hfail _ _)
            rename_i h2; simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
            rw [hspR] at hnextPc ⊢
            have hpc' (x1 x2 : BitVec 128) : ((s.writeVReg128 v1 x1).writeVReg128 v2 x2).advancePC.pc = s.pc + 4#64 := by
              simp [CpuState.advancePC, state_writeVReg128_pc]
            have hno := hpc_of_add4 (hpc' _ _) ⟨hmod, hlt'⟩ hnextPc
            refine ⟨by rw [hno]; simp, by rw [hno]; exact hmod, ?_⟩
            have hea1 : s.untagDataAddr (s.sp + disp) = sp0 - BitVec.ofNat 64 (st.spDelta - so) := by
              rw [hsp_eq, hdisp, untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
              exact sp_sub_add_eq_sub (by omega)
            have hea2 : s.untagDataAddr (s.sp + disp + 8#64) = sp0 - BitVec.ofNat 64 (st.spDelta - so - 8) := by
              rw [hsp_eq, hdisp, BitVec.add_assoc, ← BitVec.ofNat_add]
              rw [untagDataAddr_eq_of_lt55 s (frame_addr_lt55 hsp_sp0_lo hsp0_hi (by omega))]
              rw [sp_sub_add_eq_sub (by omega), Nat.sub_add_eq]
            rw [hea1, hea2]
            have hm1 := cfg_restoreDregOpt st s v1 (st.spDelta - so)
              (s.mem.read64 (sp0 - BitVec.ofNat 64 (st.spDelta - so))) hm
              (fun b1 _ hmb => mem_read64_eq_of_memHasTrackedBit hmb)
            have hm2 := cfg_restoreDregOpt _ _ v2 (st.spDelta - so - 8)
              (s.mem.read64 (sp0 - BitVec.ofNat 64 (st.spDelta - so - 8))) hm1
              (fun b2 _ hmb => by rw [state_writeVReg128_mem] at hmb; exact mem_read64_eq_of_memHasTrackedBit hmb)
            exact cfg_absFrameMatches_advancePC hm2
      | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ =>
        exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj
  | ret r => exact absurd rfl (hnotRet r)
  | bl d => exact absurd rfl (hnotCall d)
  | blr r => exact absurd rfl (hnotCallR r)
  | br _ => dsimp only [cfgTransferInstr] at htr; cases htr
  | b disp =>
    dsimp only [cfgTransferInstr] at htr
    split at htr; rotate_left; · cases htr
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
    have hpc' : (execInstPure (.b disp) s).pc = s.pc + disp := by cases s; rfl
    rw [hpc', hpc] at hnextPc
    have ht := nextOff_eq_of_pc hbytes hnextLt hnextPc
    dsimp only [execInstPure]
    exact ⟨by simp [ht], by rw [← ht]; exact hc.1, cfg_absFrameMatches_setPC hm⟩
  | bCond cond disp =>
    dsimp only [cfgTransferInstr] at htr
    by_cases hbt : ((BitVec.ofNat 64 off + disp).toNat % 4 == 0 &&
        decide ((BitVec.ofNat 64 off + disp).toNat < bytes.length)) = true
    · simp only [hbt, ↓reduceIte] at htr
      have hc := hbt; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      split at htr
      · rename_i hin; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
        injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp only [execInstPure] at hnextPc ⊢
        split at hnextPc
        · rename_i hcond; simp only [hcond, ↓reduceIte]
          have hpc' : (s.setPC (s.pc + disp)).pc = s.pc + disp := by cases s; rfl
          rw [hpc', hpc] at hnextPc
          have ht := nextOff_eq_of_pc hbytes hnextLt hnextPc
          exact ⟨by simp [ht], by rw [← ht]; exact hc.1, cfg_absFrameMatches_setPC hm⟩
        · rename_i hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          have hpc' : s.advancePC.pc = s.pc + 4#64 := by cases s; rfl
          have hno := hpc_of_add4 hpc' hin hnextPc
          exact ⟨by simp [hno], by rw [hno]; exact hin.1, cfg_absFrameMatches_advancePC hm⟩
      · cases htr
    · simp only [hbt] at htr; cases htr
  | cbz w isNZ rt disp =>
    dsimp only [cfgTransferInstr] at htr
    by_cases hbt : ((BitVec.ofNat 64 off + disp).toNat % 4 == 0 &&
        decide ((BitVec.ofNat 64 off + disp).toNat < bytes.length)) = true
    · simp only [hbt, ↓reduceIte] at htr
      have hc := hbt; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      split at htr
      · rename_i hin; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
        injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp only [execInstPure] at hnextPc ⊢
        by_cases hcond : ((if isNZ then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) = true)
        · simp only [hcond, ↓reduceIte] at hnextPc ⊢
          have hpc' : (s.setPC (s.pc + disp)).pc = s.pc + disp := by cases s; rfl
          rw [hpc', hpc] at hnextPc
          have ht := nextOff_eq_of_pc hbytes hnextLt hnextPc
          exact ⟨by simp [ht], by rw [← ht]; exact hc.1, cfg_absFrameMatches_setPC hm⟩
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnextPc ⊢
          have hpc' : s.advancePC.pc = s.pc + 4#64 := by cases s; rfl
          have hno := hpc_of_add4 hpc' hin hnextPc
          exact ⟨by simp [hno], by rw [hno]; exact hin.1, cfg_absFrameMatches_advancePC hm⟩
      · cases htr
    · simp only [hbt] at htr; cases htr
  | tbz w isNZ rt bit disp =>
    dsimp only [cfgTransferInstr] at htr
    by_cases hbt : ((BitVec.ofNat 64 off + disp).toNat % 4 == 0 &&
        decide ((BitVec.ofNat 64 off + disp).toNat < bytes.length)) = true
    · simp only [hbt, ↓reduceIte] at htr
      have hc := hbt; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      split at htr
      · rename_i hin; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
        injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp only [execInstPure] at hnextPc ⊢
        split at hnextPc
        · rename_i hcond; simp only [hcond, ↓reduceIte]
          have hpc' : (s.setPC (s.pc + disp)).pc = s.pc + disp := by cases s; rfl
          rw [hpc', hpc] at hnextPc
          have ht := nextOff_eq_of_pc hbytes hnextLt hnextPc
          exact ⟨by simp [ht], by rw [← ht]; exact hc.1, cfg_absFrameMatches_setPC hm⟩
        · rename_i hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          have hpc' : s.advancePC.pc = s.pc + 4#64 := by cases s; rfl
          have hno := hpc_of_add4 hpc' hin hnextPc
          exact ⟨by simp [hno], by rw [hno]; exact hin.1, cfg_absFrameMatches_advancePC hm⟩
      · cases htr
    · simp only [hbt] at htr; cases htr
  | _ =>
    exact cfgFallback_exec_sound hbytes hsp0_lo hsp0_hi hspDelta_le htr hm hpc hnextOk hnextPc hnextLt hframeDisj

/-- Call-site soundness of `cfgTransferInstr` for `BL` / `BLR` under AAPCS64 callee preservation. -/
theorem cfgTransferInstr_call_sound {sp0 : BitVec 64} {bytes : List (BitVec 8)}
    {flavor : AbiFlavor} {rb0 : MachineRegs} {off maxStack : Nat}
    {inst : Instr} {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool} {s s' : State}
    (hmax_lt : maxStack < 2 ^ 48)
    (hspDelta_le : st.spDelta ≤ maxStack)
    (htr : cfgTransferInstr flavor bytes.length off inst st = some (st', succs, isCall))
    (hisCall : (∃ d, inst = .bl d) ∨ (∃ r, inst = .blr r))
    (hm : AbsFrameMatches sp0 rb0 st s)
    (hcs : CalleeSavedPreservedFor flavor (MachineRegs.ofState s) (MachineRegs.ofState s'))
    (hmem : ∀ a : BitVec 64,
      (∃ k : Nat, k < (sp0 - s.sp).toNat ∧ a = sp0 - BitVec.ofNat 64 (k + 1)) →
      s'.mem.read8 a = s.mem.read8 a) :
    off + 4 ∈ succs ∧ (off + 4) % 4 = 0 ∧ AbsFrameMatches sp0 rb0 st' s' := by
  rcases hisCall with ⟨d, rfl⟩ | ⟨r, rfl⟩ <;>
  · dsimp only [cfgTransferInstr] at htr
    split at htr; rotate_left; · cases htr
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    injection htr with h; rcases h with ⟨rfl, rfl, rfl⟩
    have hrm := regsMatchMask_of_calleeSavedPreservedFor hcs
    have hsp : s'.sp = s.sp := hrm 12 (by omega) (by cases flavor <;> decide)
    have hrm' : RegsMatchMask (~~~(~~~flavorRequiredMask flavor))
        (MachineRegs.ofState s) (MachineRegs.ofState s') := by
      rw [BitVec.not_not]; exact hrm
    have hdiff : (sp0 - s.sp).toNat = st.spDelta := by
      rw [hm.2.1, bv64_sub_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by simp, hc.2.1, absFrameMatches_clobberMask hm hsp hrm' ?_⟩
    intro b negOff hb hb12 hs
    obtain ⟨h8, hle, hmb⟩ := (hm.2.2 b hb hb12).2 negOff hs
    intro i hi
    have heq : (sp0 - BitVec.ofNat 64 negOff) + BitVec.ofNat 64 i =
        sp0 - BitVec.ofNat 64 ((negOff - i - 1) + 1) := by
      rw [sp_sub_add_eq_sub (by omega)]
      congr 1; congr 1; omega
    rw [heq, hmem _ ⟨negOff - i - 1, by omega, rfl⟩, ← heq]
    exact hmb i hi

private theorem cfgTransferFallback_succs_nonempty {codeLen off : Nat} {inst : Instr}
    {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool}
    (htr : cfgTransferFallback codeLen off inst st = some (st', succs, isCall)) :
    succs ≠ [] := by
  unfold cfgTransferFallback at htr; dsimp only at htr
  split at htr; · cases htr
  have hopt {α : Type} {o : Option α} {f : α → Option (AbsFrameState × List Nat × Bool)}
      (h : Option.casesOn o none f = some (st', succs, isCall))
      (hf : ∀ a, f a = some (st', succs, isCall) → succs ≠ []) : succs ≠ [] := by
    cases o with | none => cases h | some a => exact hf a h
  have hgen (h : (if cfgIsNonSpMemWrite inst || cfgIsPureOrLoadFallback inst then
      some (st.clobberMask (instrWriteMask inst), [off + 4], false) else none) = some (st', succs, isCall)) :
      succs ≠ [] := by
    split at h
    · injection h with heq; rcases heq with ⟨_, rfl, _⟩; simp
    · cases h
  have hspStore (o : Option Nat) (bw : Nat) (wm : AbiRegMask)
      (h : Option.casesOn o none (fun so => if so + bw > st.spDelta then none
            else some ((st.invalidateSlotRange (st.spDelta - so) bw).clobberMask wm, [off + 4], false)) =
          some (st', succs, isCall)) : succs ≠ [] :=
    hopt h fun _ h1 => by
      split at h1
      · cases h1
      · injection h1 with heq; rcases heq with ⟨_, rfl, _⟩; simp
  cases inst with
  | str sz _ addr =>
    cases addr with
    | Offset base disp | UnscaledOffset base disp =>
      cases base with | sp => exact hspStore _ _ _ htr | gpr _ | xzr => exact hgen htr
    | _ => exact hgen htr
  | stp w _ _ addr =>
    cases addr with
    | Offset base disp =>
      cases base with | sp => exact hspStore _ _ _ htr | gpr _ | xzr => exact hgen htr
    | _ => exact hgen htr
  | strSimd sz _ addr =>
    cases addr with
    | Offset base disp | UnscaledOffset base disp =>
      cases base with | sp => exact hspStore _ _ _ htr | gpr _ | xzr => exact hgen htr
    | _ => exact hgen htr
  | stpSimd sz _ _ addr =>
    cases addr with
    | Offset base disp =>
      cases base with | sp => exact hspStore _ _ _ htr | gpr _ | xzr => exact hgen htr
    | _ => exact hgen htr
  | _ => exact hgen htr

private theorem cfgTransferInstr_succs_nonempty {flavor : AbiFlavor} {codeLen off : Nat} {inst : Instr}
    {st st' : AbsFrameState} {succs : List Nat} {isCall : Bool}
    (hnotRet : ∀ r, inst ≠ .ret r)
    (htr : cfgTransferInstr flavor codeLen off inst st = some (st', succs, isCall)) :
    succs ≠ [] := by
  have hopt {α : Type} {o : Option α} {f : α → Option (AbsFrameState × List Nat × Bool)}
      (h : Option.casesOn o none f = some (st', succs, isCall))
      (hf : ∀ a, f a = some (st', succs, isCall) → succs ≠ []) : succs ≠ [] := by
    cases o with | none => cases h | some a => exact hf a h
  have hoptIf {α : Type} {o : Option α} {c : α → Bool} {r : α → AbsFrameState}
      (h : Option.casesOn o none (fun a => if c a then none else some (r a, [off + 4], false)) =
          some (st', succs, isCall)) : succs ≠ [] :=
    hopt h fun _ h1 => by
      split at h1
      · cases h1
      · injection h1 with heq; rcases heq with ⟨_, rfl, _⟩; simp
  cases inst with
  | ret r => exact absurd rfl (hnotRet r)
  | br _ => dsimp only [cfgTransferInstr] at htr; cases htr
  | bl _ | blr _ =>
    dsimp only [cfgTransferInstr] at htr; split at htr
    · injection htr with h; rcases h with ⟨_, rfl, _⟩; simp
    · cases htr
  | b _ =>
    dsimp only [cfgTransferInstr] at htr
    exact hopt htr fun _ h => by injection h with heq; rcases heq with ⟨_, rfl, _⟩; simp
  | bCond _ _ | cbz _ _ _ _ | tbz _ _ _ _ _ =>
    dsimp only [cfgTransferInstr] at htr
    exact hopt htr fun _ h => by
      split at h
      · injection h with heq; rcases heq with ⟨_, rfl, _⟩; simp
      · cases h
  | addSubImm w op rd rn _ _ =>
    cases w with
    | W32 => exact cfgTransferFallback_succs_nonempty htr
    | W64 =>
      cases op with
      | ADDS | SUBS => exact cfgTransferFallback_succs_nonempty htr
      | SUB | ADD =>
        cases rd with
        | gpr _ | xzr => exact cfgTransferFallback_succs_nonempty htr
        | sp =>
          cases rn with
          | gpr _ | xzr => exact cfgTransferFallback_succs_nonempty htr
          | sp =>
            dsimp only [cfgTransferInstr] at htr; split at htr
            · injection htr with h; rcases h with ⟨_, rfl, _⟩; simp
            · cases htr
  | stp w rt1 rt2 addr =>
    cases w with
    | W32 => exact cfgTransferFallback_succs_nonempty htr
    | W64 =>
      cases rt1 with
      | sp | xzr => exact cfgTransferFallback_succs_nonempty htr
      | gpr _ =>
        cases rt2 with
        | sp | xzr => exact cfgTransferFallback_succs_nonempty htr
        | gpr _ =>
          cases addr with
          | PreIndex base _ | Offset base _ =>
            cases base with
            | sp => dsimp only [cfgTransferInstr] at htr; exact hoptIf htr
            | gpr _ | xzr => exact cfgTransferFallback_succs_nonempty htr
          | _ => exact cfgTransferFallback_succs_nonempty htr
  | str sz rt addr =>
    cases sz with
    | X64 =>
      cases rt with
      | gpr _ =>
        cases addr with
        | Offset base _ =>
          cases base with
          | sp => dsimp only [cfgTransferInstr] at htr; exact hoptIf htr
          | gpr _ | xzr => exact cfgTransferFallback_succs_nonempty htr
        | _ => exact cfgTransferFallback_succs_nonempty htr
      | _ => exact cfgTransferFallback_succs_nonempty htr
    | _ => exact cfgTransferFallback_succs_nonempty htr
  | stpSimd sz _ _ addr =>
    cases sz with
    | D64 =>
      cases addr with
      | Offset base _ =>
        cases base with
        | sp => dsimp only [cfgTransferInstr] at htr; exact hoptIf htr
        | gpr _ | xzr => exact cfgTransferFallback_succs_nonempty htr
      | _ => exact cfgTransferFallback_succs_nonempty htr
    | _ => exact cfgTransferFallback_succs_nonempty htr
  | ldp w signed rt1 rt2 addr =>
    cases w with
    | W32 => exact cfgTransferFallback_succs_nonempty htr
    | W64 =>
      cases signed with
      | true => exact cfgTransferFallback_succs_nonempty htr
      | false =>
        cases rt1 with
        | gpr _ =>
          cases rt2 with
          | gpr _ =>
            cases addr with
            | PostIndex base _ | Offset base _ =>
              cases base with
              | sp => dsimp only [cfgTransferInstr] at htr; exact hoptIf htr
              | gpr _ | xzr => exact cfgTransferFallback_succs_nonempty htr
            | _ => exact cfgTransferFallback_succs_nonempty htr
          | _ => exact cfgTransferFallback_succs_nonempty htr
        | _ => exact cfgTransferFallback_succs_nonempty htr
  | ldr w sz signed rt addr =>
    cases w with
    | W32 => exact cfgTransferFallback_succs_nonempty htr
    | W64 =>
      cases sz with
      | X64 =>
        cases signed with
        | false =>
          cases rt with
          | gpr _ =>
            cases addr with
            | Offset base _ =>
              cases base with
              | sp => dsimp only [cfgTransferInstr] at htr; exact hoptIf htr
              | gpr _ | xzr => exact cfgTransferFallback_succs_nonempty htr
            | _ => exact cfgTransferFallback_succs_nonempty htr
          | _ => exact cfgTransferFallback_succs_nonempty htr
        | true => exact cfgTransferFallback_succs_nonempty htr
      | _ => exact cfgTransferFallback_succs_nonempty htr
  | ldpSimd sz _ _ addr =>
    cases sz with
    | D64 =>
      cases addr with
      | Offset base _ =>
        cases base with
        | sp => dsimp only [cfgTransferInstr] at htr; exact hoptIf htr
        | gpr _ | xzr => exact cfgTransferFallback_succs_nonempty htr
      | _ => exact cfgTransferFallback_succs_nonempty htr
    | _ => exact cfgTransferFallback_succs_nonempty htr
  | _ => exact cfgTransferFallback_succs_nonempty htr

/-- Master ISA-level CFG stack-bound & ABI-frame soundness theorem: whenever
    `checkCfgAbiBytes bytes flavor cert = true` and `cert.maxLocalStack ≤ s0.sp.toNat < 2^48`,
    every concrete AArch64 execution trace (`CfgExecReach`, directly over `Arm64.execInstPure` and
    AAPCS64 call summaries) from entry `(0, s0)` to `(endOff, sf)` has a certified abstract state
    `st` satisfying `AbsFrameMatches`, `st.spDelta ≤ cert.maxLocalStack`, `st.spDelta % 16 = 0`,
    and full `RET` conformance (`s'.pc = s0.x30`, `s'.sp = s0.sp`, `CalleeSavedPreservedFor flavor`). -/
theorem checkCfgAbiBytes_reach_sound {base : BitVec 64} {bytes : List (BitVec 8)}
    {flavor : AbiFlavor} {cert : CfgAbiCert} {s0 sf : State} {endOff : Nat}
    (hchk : checkCfgAbiBytes bytes flavor cert = true)
    (hsp0_lo : cert.maxLocalStack ≤ s0.sp.toNat)
    (hsp0_hi : s0.sp.toNat < 2 ^ 48)
    (hreach : CfgExecReach base bytes flavor s0.sp 0 s0 endOff sf) :
    ∃ st,
      cert.states[endOff / 4]? = some (some st) ∧
      AbsFrameMatches s0.sp (MachineRegs.ofState s0) st sf ∧
      st.spDelta ≤ cert.maxLocalStack ∧
      st.spDelta % 16 = 0 ∧
      (decodeAtBytes bytes endOff = some (.ret (.gpr 30#5)) →
        let s' := execInstPure (.ret (.gpr 30#5)) sf
        s'.pc = (MachineRegs.ofState s0).x30 ∧
        s'.sp = s0.sp ∧
        CalleeSavedPreservedFor flavor (MachineRegs.ofState s0) (MachineRegs.ofState s')) := by
  have hchk' := hchk
  unfold checkCfgAbiBytes at hchk'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk'
  obtain ⟨⟨⟨⟨⟨⟨_, hbytesLt⟩, hmaxLt⟩, hsz⟩, _⟩, hentry⟩, hall⟩ := hchk'
  have hcell : ∀ (idx : Nat) (st : AbsFrameState),
      cert.states[idx]? = some (some st) →
      st.spDelta ≤ cert.maxLocalStack ∧ st.spDelta % 16 = 0 ∧
      (∃ inst st' succs isCall,
        decodeAtBytes bytes (4 * idx) = some inst ∧
        cfgTransferInstr flavor bytes.length (4 * idx) inst st = some (st', succs, isCall) ∧
        (∀ sOff ∈ succs, ∃ stSucc, cert.states[sOff / 4]? = some (some stSucc) ∧
          AbsFrameState.le st' stSucc = true)) ∧
      (decodeAtBytes bytes (4 * idx) = some (.ret (.gpr 30#5)) → st.retOk flavor = true) := by
    intro idx st hget
    have hidx : idx < bytes.length / 4 := by
      have : idx < cert.states.size := by
        cases hlt : decide (idx < cert.states.size)
        · simp [Array.getElem?_eq_none (by simpa using hlt)] at hget
        · exact of_decide_eq_true hlt
      omega
    have hi := hall idx hidx
    rw [hget] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
    refine ⟨hi.1.1, hi.1.2, ?_, fun hret => ?_⟩
    · have htr := hi.2
      cases hdec : decodeAtBytes bytes (4 * idx) with
      | none => rw [hdec] at htr; cases htr
      | some inst =>
        rw [hdec] at htr; dsimp only at htr
        cases hct : cfgTransferInstr flavor bytes.length (4 * idx) inst st with
        | none => rw [hct] at htr; cases htr
        | some res =>
          rcases res with ⟨st', succs, isCall⟩
          rw [hct] at htr; dsimp only at htr
          simp only [Bool.and_eq_true, List.all_eq_true] at htr
          refine ⟨inst, st', succs, isCall, rfl, hct, fun sOff hmem => ?_⟩
          have hs := htr.2 sOff hmem
          cases hgetS : cert.states[sOff / 4]? with
          | none => rw [hgetS] at hs; cases hs
          | some optS =>
            cases optS with
            | none => rw [hgetS] at hs; cases hs
            | some stSucc => rw [hgetS] at hs; exact ⟨stSucc, rfl, hs⟩
    · have htr := hi.2
      rw [hret] at htr
      dsimp only at htr
      have hctRet : cfgTransferInstr flavor bytes.length (4 * idx) (.ret (.gpr 30#5)) st =
          if st.retOk flavor then some (st, [], false) else none := rfl
      rw [hctRet] at htr
      split at htr
      · assumption
      · cases htr
  have haux : ∀ {o1 o2 : Nat} {s1 s2 : State},
      CfgExecReach base bytes flavor s0.sp o1 s1 o2 s2 →
      o1 % 4 = 0 →
      (∃ st1, cert.states[o1 / 4]? = some (some st1) ∧
        AbsFrameMatches s0.sp (MachineRegs.ofState s0) st1 s1) →
      o2 % 4 = 0 ∧
      ∃ st2, cert.states[o2 / 4]? = some (some st2) ∧
        AbsFrameMatches s0.sp (MachineRegs.ofState s0) st2 s2 := by
    intro o1 o2 s1 s2 hr
    induction hr with
    | refl off s =>
      intro halign hst; exact ⟨halign, hst⟩
    | @step off midOff endOff s s1 s2 hstep hrest ih =>
      intro halign ⟨st1, hcur1, hm1⟩
      obtain ⟨hmax1, _, ⟨inst0, st', succs, isCall, hdec0, htr0, hsuccs⟩, _⟩ := hcell (off / 4) st1 hcur1
      have h4 : 4 * (off / 4) = off := by omega
      rw [h4] at hdec0 htr0
      cases hstep with
      | @exec _ _ inst _ hdec hpc _ hnotCall hnotCallR hnotRet hnextOk hnextPc hnextLt hframeDisj =>
        rw [hdec] at hdec0; injection hdec0 with hinst; subst hinst
        have hsp'_le : st'.spDelta ≤ cert.maxLocalStack := by
          cases hsu : succs with
          | nil => exact absurd hsu (cfgTransferInstr_succs_nonempty hnotRet htr0)
          | cons s0Off sRest =>
            obtain ⟨stSucc, hgetS, hleS⟩ := hsuccs s0Off (by rw [hsu]; simp)
            obtain ⟨hmaxS, _, _, _⟩ := hcell (s0Off / 4) stSucc hgetS
            have hspEqS : st'.spDelta = stSucc.spDelta := by
              unfold AbsFrameState.le at hleS
              simp only [Bool.and_eq_true, beq_iff_eq] at hleS
              exact hleS.1.1.1
            omega
        obtain ⟨hmemS, hmidAlign, hm'⟩ := cfgTransferInstr_exec_sound hbytesLt hmaxLt hsp0_lo hsp0_hi
          hmax1 hsp'_le htr0 hm1 hpc hnotCall hnotCallR hnotRet hnextOk hnextPc hnextLt hframeDisj
        obtain ⟨stMid, hgetMid, hleMid⟩ := hsuccs midOff hmemS
        exact ih hmidAlign ⟨stMid, hgetMid, absFrameMatches_mono hleMid hm'⟩
      | @call _ inst _ s1 hdec hisCall _ _ _ _ hcs hmem =>
        rw [hdec] at hdec0; injection hdec0 with hinst; subst hinst
        obtain ⟨hmemS, hmidAlign, hm'⟩ := cfgTransferInstr_call_sound hmaxLt hmax1 htr0 hisCall hm1 hcs hmem
        obtain ⟨stMid, hgetMid, hleMid⟩ := hsuccs (off + 4) hmemS
        exact ih hmidAlign ⟨stMid, hgetMid, absFrameMatches_mono hleMid hm'⟩
  cases h0 : cert.states[0]? with
  | none => rw [h0] at hentry; cases hentry
  | some o0 =>
    cases o0 with
    | none => rw [h0] at hentry; cases hentry
    | some st0 =>
      rw [h0] at hentry
      have hm0 : AbsFrameMatches s0.sp (MachineRegs.ofState s0) st0 s0 :=
        absFrameMatches_mono hentry (absFrameMatches_entry s0)
      obtain ⟨hendAlign, stf, hstf, hmf⟩ := haux hreach rfl ⟨st0, h0, hm0⟩
      obtain ⟨hmax, hmod, _, hretOk⟩ := hcell (endOff / 4) stf hstf
      have h4 : 4 * (endOff / 4) = endOff := by omega
      refine ⟨stf, hstf, hmf, hmax, hmod, fun hret => ?_⟩
      rw [← h4] at hret
      exact ret_sound_of_absFrameMatches rfl (hretOk hret) hmf

/-! ## 5. O(1) Prologue & Epilogue Register Simplification Lemmas -/

theorem applyPrologueOpsRegs_nil (rb : MachineRegs) :
    applyPrologueOpsRegs [] rb = rb := rfl

theorem applyPrologueOpsRegs_cons (op : PrologueOp) (rest : List PrologueOp) (rb : MachineRegs) :
    applyPrologueOpsRegs (op :: rest) rb = applyPrologueOpsRegs rest (applyPrologueOpRegs op rb) := rfl

theorem applyPrologueOpRegs_subSp (k : Nat) (rb : MachineRegs) :
    applyPrologueOpRegs (.subSp k) rb = { rb with sp := rb.sp - BitVec.ofNat 64 k } := rfl

theorem applyPrologueOpRegs_stpPre (r1 r2 : SavedReg) (k : Nat) (rb : MachineRegs) :
    applyPrologueOpRegs (.stpPre r1 r2 k) rb = { rb with sp := rb.sp - BitVec.ofNat 64 k } := rfl

theorem applyPrologueOpRegs_strPre (r : SavedReg) (k : Nat) (rb : MachineRegs) :
    applyPrologueOpRegs (.strPre r k) rb = { rb with sp := rb.sp - BitVec.ofNat 64 k } := rfl

theorem applyPrologueOpRegs_stpOff (r1 r2 : SavedReg) (so : Nat) (rb : MachineRegs) :
    applyPrologueOpRegs (.stpOff r1 r2 so) rb = rb := rfl

theorem applyPrologueOpRegs_strOff (r : SavedReg) (so : Nat) (rb : MachineRegs) :
    applyPrologueOpRegs (.strOff r so) rb = rb := rfl

theorem applyPrologueOpRegs_mov_fp (rb : MachineRegs) :
    applyPrologueOpRegs (.pureInstr (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)) rb =
      { rb with x29 := rb.sp } := by
  change { rb with x29 := rb.sp + 0#64 } = { rb with x29 := rb.sp }
  rw [BitVec.add_zero]

theorem applyPrologueOpRegs_add_fp (imm12 : BitVec 12) (rb : MachineRegs) :
    applyPrologueOpRegs (.pureInstr (.addSubImm .W64 .ADD (.gpr 29#5) .sp imm12 false)) rb =
      { rb with x29 := rb.sp + imm12.zeroExtend 64 } := rfl

theorem applyPrologueOpRegs_mov_x (dst src : BitVec 5) (rb : MachineRegs) :
    applyPrologueOpRegs
      (.pureInstr (.logicalShift .W64 .ORR (.gpr dst) (.gpr 31#5) (.gpr src) .LSL 0)) rb =
      rb.writeGpr dst (rb.readGpr src) := by
  change rb.writeGpr dst (0#64 ||| (rb.readGpr src <<< 0)) = rb.writeGpr dst (rb.readGpr src)
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

theorem applyPrologueOpRegs_movz_w (dst : BitVec 5) (imm16 : BitVec 16) (rb : MachineRegs) :
    applyPrologueOpRegs (.pureInstr (.moveWide .W32 .MOVZ (.gpr dst) imm16 0)) rb =
      rb.writeGpr dst (imm16.zeroExtend 64) := by
  change rb.writeGpr dst ((((imm16.zeroExtend 64) <<< 0).truncate 32).zeroExtend 64) =
    rb.writeGpr dst (imm16.zeroExtend 64)
  rw [BitVec.shiftLeft_zero]
  have hze : ((imm16.zeroExtend 64).truncate 32).zeroExtend 64 = imm16.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, BitVec.getLsbD_of_ge imm16 i (by omega)]
  rw [hze]

private theorem writeVReg128_caller_eq {idx : BitVec 5} (hge : 8 ≤ idx.toNat)
    (rb : MachineRegs) (v : BitVec 128) :
    (rb.writeVReg128 idx v).x0 = rb.x0 ∧
    (rb.writeVReg128 idx v).x1 = rb.x1 ∧
    (rb.writeVReg128 idx v).simd.v0 = rb.simd.v0 ∧
    (rb.writeVReg128 idx v).simd.v1 = rb.simd.v1 := by
  cases idx using bv5_elim with
  | h0 | h1 => exact absurd hge (by decide)
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩

private theorem savedReg_restoreFrom_caller_eq {r : SavedReg} (h : r.bitIdx?.isSome = true)
    (rb rb0 : MachineRegs) :
    (r.restoreFrom rb rb0).x0 = rb.x0 ∧
    (r.restoreFrom rb rb0).x1 = rb.x1 ∧
    (r.restoreFrom rb rb0).simd.v0 = rb.simd.v0 ∧
    (r.restoreFrom rb rb0).simd.v1 = rb.simd.v1 := by
  cases r with
  | gpr idx =>
    unfold SavedReg.bitIdx? at h; dsimp only at h
    have hge : 18 ≤ idx.toNat := by
      split at h
      · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
      · split at h
        · rename_i h2; simp only [beq_iff_eq] at h2; omega
        · cases h
    cases idx using bv5_elim with
    | h0 | h1 => exact absurd hge (by decide)
    | _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | dreg idx | qreg idx =>
    unfold SavedReg.bitIdx? at h; dsimp only at h
    have hge : 8 ≤ idx.toNat := by
      split at h
      · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; omega
      · cases h
    exact writeVReg128_caller_eq hge rb _

private theorem applyEpilogueOpsRegs_caller_eq {ops : List EpilogueOp}
    (h : ops.all EpilogueOp.isRestoreOnly = true) (rb0 rb : MachineRegs) :
    (applyEpilogueOpsRegs rb0 ops rb).x0 = rb.x0 ∧
    (applyEpilogueOpsRegs rb0 ops rb).x1 = rb.x1 ∧
    (applyEpilogueOpsRegs rb0 ops rb).simd.v0 = rb.simd.v0 ∧
    (applyEpilogueOpsRegs rb0 ops rb).simd.v1 = rb.simd.v1 := by
  induction ops generalizing rb with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hstep :
        (applyEpilogueOpRegs rb0 op rb).x0 = rb.x0 ∧
        (applyEpilogueOpRegs rb0 op rb).x1 = rb.x1 ∧
        (applyEpilogueOpRegs rb0 op rb).simd.v0 = rb.simd.v0 ∧
        (applyEpilogueOpRegs rb0 op rb).simd.v1 = rb.simd.v1 := by
      cases op with
      | addSp _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | ldpPost r1 r2 k =>
        simp only [EpilogueOp.isRestoreOnly, Bool.and_eq_true] at h
        have h1 := savedReg_restoreFrom_caller_eq h.1.1 { rb with sp := rb.sp + BitVec.ofNat 64 k } rb0
        have h2 := savedReg_restoreFrom_caller_eq h.1.2
          (r1.restoreFrom { rb with sp := rb.sp + BitVec.ofNat 64 k } rb0) rb0
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
      | ldrPost r k =>
        exact savedReg_restoreFrom_caller_eq h.1 { rb with sp := rb.sp + BitVec.ofNat 64 k } rb0
      | ldpOff r1 r2 _ =>
        simp only [EpilogueOp.isRestoreOnly, Bool.and_eq_true] at h
        have h1 := savedReg_restoreFrom_caller_eq h.1.1 rb rb0
        have h2 := savedReg_restoreFrom_caller_eq h.1.2 (r1.restoreFrom rb rb0) rb0
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
      | ldrOff r _ =>
        exact savedReg_restoreFrom_caller_eq h.1 rb rb0
      | pureInstr _ => cases h.1
    have hrest := ih h.2 (applyEpilogueOpRegs rb0 op rb)
    exact ⟨hrest.1.trans hstep.1, hrest.2.1.trans hstep.2.1,
      hrest.2.2.1.trans hstep.2.2.1, hrest.2.2.2.trans hstep.2.2.2⟩

/-- Any restore-only epilogue preserves return register `x0` without unfolding `epilogueRegs`. -/
theorem epilogueRegs_x0 {epi : EpiloguePlan}
    (h : epi.preservesCallerRets = true := by decide) (rb0 rb1 : MachineRegs) :
    (AbiFrameCert.epilogueRegs epi rb0 rb1).x0 = rb1.x0 :=
  (applyEpilogueOpsRegs_caller_eq h rb0 rb1).1

/-- Any restore-only epilogue preserves return register `x1` without unfolding `epilogueRegs`. -/
theorem epilogueRegs_x1 {epi : EpiloguePlan}
    (h : epi.preservesCallerRets = true := by decide) (rb0 rb1 : MachineRegs) :
    (AbiFrameCert.epilogueRegs epi rb0 rb1).x1 = rb1.x1 :=
  (applyEpilogueOpsRegs_caller_eq h rb0 rb1).2.1

/-- Any restore-only epilogue preserves SIMD return register `v0` without unfolding `epilogueRegs`. -/
theorem epilogueRegs_v0 {epi : EpiloguePlan}
    (h : epi.preservesCallerRets = true := by decide) (rb0 rb1 : MachineRegs) :
    (AbiFrameCert.epilogueRegs epi rb0 rb1).simd.v0 = rb1.simd.v0 :=
  (applyEpilogueOpsRegs_caller_eq h rb0 rb1).2.2.1

/-- Any restore-only epilogue preserves SIMD return register `v1` without unfolding `epilogueRegs`. -/
theorem epilogueRegs_v1 {epi : EpiloguePlan}
    (h : epi.preservesCallerRets = true := by decide) (rb0 rb1 : MachineRegs) :
    (AbiFrameCert.epilogueRegs epi rb0 rb1).simd.v1 = rb1.simd.v1 :=
  (applyEpilogueOpsRegs_caller_eq h rb0 rb1).2.2.2

end ProofLib.Arm64.ABI.Frame
