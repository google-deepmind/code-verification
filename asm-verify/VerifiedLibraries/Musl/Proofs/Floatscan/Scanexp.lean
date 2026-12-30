/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Floatscan.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.FloatscanScanexpV4

/-!
# Verified `scanexp` (`VerifiedLibraries.Musl.Proofs.Floatscan.Scanexp`)

ProofLib V5 (`MidProg`) machine-code verification of stock Zig 0.17.1 / musl 1.2.5
`scanexp(FILE *f, int pok)` (`172` AArch64 instructions, `41` basic blocks, `80` B stack frame,
`0` local stack slots, `5` dead calls to `__shgetc`).

Under `ShStringValid` (`rpos < shend = 0xffffffffffffffff#64`, `shlim = 0`, NUL-terminated buffer),
none of the five `__shgetc` slow paths are reachable; the exported theorems discharge `__shgetc`
internally with `deadShgetc_ok` and require no external callee hypotheses.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure

section PureHelpers

private def scanexpLimit32 : Nat := 214748364
private def scanexpLimit64 : Nat := 92233720368547758

private theorem bv64_add_ofNat_one (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 k + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_sub_one (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (k + 1) - 1#64 = base + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_add_ofNat_sub_two (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (k + 1 + 1) - 2#64 = base + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem trunc32_zext64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  revert b; decide

private theorem zext64_zext32_bv8 (b : BitVec 8) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
  revert b; decide

private theorem next_lt_of_ne_zero {bs : List (BitVec 8)} {k : Nat}
    (hLast : bs.getLast? = some 0#8) (hk : k < bs.length) (hne : bs[k] ≠ 0#8) :
    k + 1 < bs.length := by
  by_cases hlt : k + 1 < bs.length
  · exact hlt
  · exfalso
    have heq : k = bs.length - 1 := by omega
    have hget : bs.getLast? = some bs[k] := by
      rw [List.getLast?_eq_getElem?]
      simp [heq]
    rw [hLast] at hget
    exact hne (Option.some.inj hget).symm

private theorem isDecimalDigitByte_ne_zero {b : BitVec 8}
    (h : isDecimalDigitByte b = true) : b ≠ 0#8 := by
  intro h0; subst h0; revert h; decide

private theorem digit_bounds {b : BitVec 8} (h : isDecimalDigitByte b = true) :
    48 ≤ b.toNat ∧ b.toNat ≤ 57 ∧ (b - 0x30#8).toNat = b.toNat - 48 := by
  have hle : (b - 0x30#8).toNat ≤ 9 := by
    unfold isDecimalDigitByte at h; simpa using h
  have hsub : (b - 0x30#8).toNat = (256 - 48 + b.toNat) % 256 := by
    rw [BitVec.toNat_sub]; rfl
  have hlt : b.toNat < 256 := b.isLt
  omega

private theorem uaddOverflow_sub3a_0xa (b : BitVec 8) :
    BitVec.uaddOverflow (b.zeroExtend 32 - 0x3a#32) 0xa#32 = isDecimalDigitByte b := by
  revert b; decide

private theorem pok_digit_cond (b : BitVec 8) :
    (ProofLib.V4.evalOvfPred .addU .w32 (b.zeroExtend 32 - 58#32) 11#32 &&
      (b.zeroExtend 32 + 4294967249#32 != 0#32)) = isDecimalDigitByte b := by
  revert b; decide

private theorem ule_sub30_9 (b : BitVec 8) :
    BitVec.ule (b.zeroExtend 32 - 0x30#32) 9#32 = isDecimalDigitByte b := by
  revert b; decide

private theorem ult_9_sub30 (b : BitVec 8) :
    BitVec.ult 9#32 (b.zeroExtend 32 - 0x30#32) = !isDecimalDigitByte b := by
  revert b; decide

private theorem ult_sub30_10 (b : BitVec 8) :
    BitVec.ult (b.zeroExtend 32 - 0x30#32) 10#32 = isDecimalDigitByte b := by
  revert b; decide

private theorem loop1_step_val (acc : Nat) (b : BitVec 8)
    (hacc : acc < scanexpLimit32) (hd : isDecimalDigitByte b = true) :
    ((b.zeroExtend 32 + (BitVec.ofNat 64 acc).truncate 32 * 10#32) - 0x30#32).zeroExtend 64 =
      BitVec.ofNat 64 (10 * acc + (b - 0x30#8).toNat) := by
  obtain ⟨hb1, hb2, _⟩ := digit_bounds hd
  unfold scanexpLimit32 at hacc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have h1 : acc % 2 ^ 64 = acc := Nat.mod_eq_of_lt (by omega)
  have h2 : acc % 2 ^ 32 = acc := Nat.mod_eq_of_lt (by omega)
  have h3 : (10 : Nat) % 2 ^ 32 = 10 := by decide
  have h4 : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have h5 : (acc * 10) % 2 ^ 32 = acc * 10 := Nat.mod_eq_of_lt (by omega)
  have h6 : (b.toNat + acc * 10) % 2 ^ 32 = b.toNat + acc * 10 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3, h4, h5, h6]
  have hL : (2 ^ 32 - 48 % 2 ^ 32 + (b.toNat + acc * 10)) % 2 ^ 32 = 10 * acc + (b.toNat - 48) := by omega
  have hR : (2 ^ 8 - 48 % 2 ^ 8 + b.toNat) % 2 ^ 8 = b.toNat - 48 := by omega
  rw [hL, hR]

private theorem loop1_sxtw (n : Nat) (hn : n < 2 ^ 31) :
    BitVec.sshiftRight (BitVec.ofNat 64 n <<< 32) 32 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hto : (BitVec.ofNat 64 n <<< 32).toNat = n * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 64 n <<< 32).msb = false := by
    rw [BitVec.msb_eq_decide, hto]
    exact decide_eq_false (by omega)
  rw [BitVec.toNat_sshiftRight, hmsb, hto]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

private theorem loop1_slt_limit32 (n : Nat) (hn : n < 2 ^ 31) :
    BitVec.slt ((BitVec.ofNat 64 n).truncate 32) 0x0ccccccc#32 = decide (n < scanexpLimit32) := by
  unfold scanexpLimit32
  have h1 : ((BitVec.ofNat 64 n).truncate 32).toNat = n := by
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h2 : (0x0ccccccc#32 : BitVec 32).toNat = 214748364 := by decide
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, h1, h2]
  split <;> split <;> (try omega)
  by_cases h : n < 214748364
  · rw [decide_eq_true (by omega), decide_eq_true h]
  · rw [decide_eq_false (by omega), decide_eq_false h]

private theorem loop2_step_val (acc : Nat) (b : BitVec 8)
    (hd : isDecimalDigitByte b = true) :
    BitVec.ofNat 64 acc * 10#64 + ((b.zeroExtend 64).truncate 32).zeroExtend 64 - 0x30#64 =
      BitVec.ofNat 64 (10 * acc + (b - 0x30#8).toNat) := by
  obtain ⟨hb1, hb2, _⟩ := digit_bounds hd
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem loop2_slt_limit64 (n : Nat) (hn : n < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 n) 0x0147ae147ae147ae#64 = decide (n < scanexpLimit64) := by
  unfold scanexpLimit64
  have h1 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (0x0147ae147ae147ae#64 : BitVec 64).toNat = 92233720368547758 := by decide
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, h1, h2]
  split <;> split <;> (try omega)
  by_cases h : n < 92233720368547758
  · rw [decide_eq_true (by omega), decide_eq_true h]
  · rw [decide_eq_false (by omega), decide_eq_false h]

private theorem scanexpAccum_drop_nonDigit (acc : Nat) (bs : List (BitVec 8)) (k : Nat)
    (hk : k < bs.length) (hnd : isDecimalDigitByte bs[k] = false) :
    scanexpAccum acc (bs.drop k) = (acc, 0) := by
  rw [List.drop_eq_getElem_cons hk]
  simp [scanexpAccum, hnd]

private theorem scanexpAccum_drop_digit_lt (acc : Nat) (bs : List (BitVec 8)) (k : Nat)
    (hk : k < bs.length) (hd : isDecimalDigitByte bs[k] = true) (hlt : acc < scanexpLimit64) :
    scanexpAccum acc (bs.drop k) =
      let r := scanexpAccum (10 * acc + (bs[k] - 0x30#8).toNat) (bs.drop (k + 1))
      (r.1, r.2 + 1) := by
  rw [List.drop_eq_getElem_cons hk]
  unfold scanexpLimit64 at hlt
  simp [scanexpAccum, hd, hlt]

private theorem scanexpAccum_drop_digit_ge (acc : Nat) (bs : List (BitVec 8)) (k : Nat)
    (hk : k < bs.length) (hd : isDecimalDigitByte bs[k] = true) (hge : scanexpLimit64 ≤ acc) :
    scanexpAccum acc (bs.drop k) =
      let r := scanexpAccum acc (bs.drop (k + 1))
      (r.1, r.2 + 1) := by
  rw [List.drop_eq_getElem_cons hk]
  have hnot : ¬ (acc < 92233720368547758) := by unfold scanexpLimit64 at hge; omega
  simp [scanexpAccum, hd, hnot]

end PureHelpers

section V5Proof

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.FloatscanScanexpV4

private theorem ptsTo_encodeLE_w64_eq (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl

/-- Active `FILE` fields + string buffer touched by `scanexp` (`rpos`, `shend`, `shlim`, `bs`). -/
private def scanexpMem (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (dq : Dfrac) : SepProp :=
  ptsToU64 (fPtr + 0x08#64) .full (bufPtr + BitVec.ofNat 64 k) ∗
  ptsToU64 (fPtr + 0xb8#64) .full 0xffffffffffffffff#64 ∗
  ptsToU64 (fPtr + 0xc0#64) .full 0#64 ∗
  ptsTo bufPtr dq bs

/-- Target `MidProg` postcondition for `scanexp` over `scanexpMem`. -/
private def scanexpEndPost (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (retVal : BitVec 64) (endPos : Nat) (dq : Dfrac) : List Val → SepProp
  | [.int .w64 rv] =>
    ⌜rv = retVal ∧ endPos < bs.length⌝ ∗
    scanexpMem fPtr bufPtr bs endPos dq
  | _ => ⌜False⌝

private def scanexpBlockCtx (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := prog
  ext := ext
  cfg := cfg
  onExit := onExit
  fn := scanexp_l2
  ab := ab
  post := post

/-- Blocks 14 -> 15: `shunget` (`rpos -= 1` since `shlim = 0`) and return `LLONG_MIN`. -/
private theorem wp_blk14
    (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (ab : AllocaId → BitVec 64)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (dq : Dfrac) (endPos : Nat)
    (hEnd : endPos < bs.length) :
    scanexpMem fPtr bufPtr bs (endPos + 1) dq ⊢
      (scanexpBlockCtx prog ext cfg onExit ab
        (scanexpEndPost fPtr bufPtr bs 0x8000000000000000#64 endPos dq)).wpBlk 14
        [.int .w64 fPtr] := by
  unfold scanexpMem scanexpBlockCtx
  prog_steps
  dsimp only [scanexpEndPost, scanexpMem]
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one]
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨rfl, hEnd⟩) (Entails.refl _))

/-- Blocks 38 -> 39 -> 40: `shunget` (`rpos -= 1`) and return `neg ? -y : y`. -/
private theorem wp_blk38
    (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (ab : AllocaId → BitVec 64)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (dq : Dfrac) (endPos : Nat)
    (neg : Bool) (y : BitVec 64) (hEnd : endPos < bs.length) :
    scanexpMem fPtr bufPtr bs (endPos + 1) dq ⊢
      (scanexpBlockCtx prog ext cfg onExit ab
        (scanexpEndPost fPtr bufPtr bs (if neg then -y else y) endPos dq)).wpBlk 38
        [.int .w64 fPtr, .int .w64 (if neg then 1#64 else 0#64), .int .w64 y] := by
  unfold scanexpMem scanexpBlockCtx
  prog_steps
  dsimp only [scanexpEndPost, scanexpMem]
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_one]
  have hRet : (if ((if neg then (1#64 : BitVec 64) else 0#64).truncate 32 == 0#32) = true
      then y else -y) = (if neg then -y else y) := by cases neg <;> rfl
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨hRet, hEnd⟩) (Entails.refl _))

/-- Loop 3 (Blocks 33 -> 34 -> 33 / 35 -> 38): drain trailing digits once `acc ≥ LLONG_MAX / 100`. -/
private theorem wp_blk33
    (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (ab : AllocaId → BitVec 64)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (dq : Dfrac) (pos : Nat)
    (hValid : ShStringValid bufPtr bs pos) (neg : Bool) (acc : Nat)
    (hge : scanexpLimit64 ≤ acc) :
    ∀ (rem idx : Nat), bs.length - idx = rem → idx < bs.length →
      let r := scanexpAccum acc (bs.drop idx)
      scanexpMem fPtr bufPtr bs idx dq ⊢
        (scanexpBlockCtx prog ext cfg onExit ab
          (scanexpEndPost fPtr bufPtr bs
            (if neg then -BitVec.ofNat 64 r.1 else BitVec.ofNat 64 r.1)
            (idx + r.2) dq)).wpBlk 33
          [.int .w64 fPtr, .int .w64 (if neg then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 acc)] := by
  intro rem
  induction rem with
  | zero => intro idx hrem hlt; omega
  | succ rem ih =>
    intro idx hrem hlt
    dsimp only
    unfold scanexpMem scanexpBlockCtx
    prog_steps_block
    have hNe : bufPtr + BitVec.ofNat 64 idx ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    by_cases hd : isDecimalDigitByte bs[idx] = true
    · have hCond : BitVec.ult (bs[idx].zeroExtend 32 - 0x30#32) 10#32 = true := by
        rw [ult_sub30_10]; exact hd
      prog_branch_true
      have hNext : idx + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hlt (isDecimalDigitByte_ne_zero hd)
      have hStep := scanexpAccum_drop_digit_ge acc bs idx hlt hd hge
      have hRec := ih (idx + 1) (by omega) hNext
      dsimp only at hRec
      have hPosEq : idx + (scanexpAccum acc (bs.drop idx)).2 =
          (idx + 1) + (scanexpAccum acc (bs.drop (idx + 1))).2 := by
        rw [hStep]; dsimp only; omega
      have hFstEq : (scanexpAccum acc (bs.drop idx)).1 =
          (scanexpAccum acc (bs.drop (idx + 1))).1 := by
        rw [hStep]
      rw [hPosEq, hFstEq]
      exact hRec
    · have hnd : isDecimalDigitByte bs[idx] = false := Bool.eq_false_iff.mpr hd
      have hCond : BitVec.ult (bs[idx].zeroExtend 32 - 0x30#32) 10#32 = false := by
        rw [ult_sub30_10]; exact hnd
      prog_branch_false
      prog_steps_block
      have hDone := scanexpAccum_drop_nonDigit acc bs idx hlt hnd
      rw [hDone]; dsimp only
      rw [Nat.add_zero]
      exact wp_blk38 prog ext cfg onExit ab fPtr bufPtr bs dq idx neg (BitVec.ofNat 64 acc) hlt

/-- Loop 2 (Blocks 25 -> 26 -> 29 -> 25 / 30 -> 33 / 38): 64-bit accumulation while `acc < LLONG_MAX / 100`. -/
private theorem wp_blk25
    (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (ab : AllocaId → BitVec 64)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (dq : Dfrac) (pos : Nat)
    (hValid : ShStringValid bufPtr bs pos) (neg : Bool) :
    ∀ (rem k acc : Nat) (c : BitVec 8),
      bs.length - k = rem → k < bs.length →
      acc < scanexpLimit64 → isDecimalDigitByte c = true →
      let acc' := 10 * acc + (c - 0x30#8).toNat
      let r := scanexpAccum acc' (bs.drop k)
      scanexpMem fPtr bufPtr bs k dq ⊢
        (scanexpBlockCtx prog ext cfg onExit ab
          (scanexpEndPost fPtr bufPtr bs
            (if neg then -BitVec.ofNat 64 r.1 else BitVec.ofNat 64 r.1)
            (k + r.2) dq)).wpBlk 25
          [.int .w64 fPtr, .int .w64 (c.zeroExtend 64),
           .int .w64 (if neg then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 acc),
           .int .w64 10#64, .int .w64 0x0147ae147ae147ae#64] := by
  intro rem
  induction rem with
  | zero => intro k _ _ hrem hlt _ _; omega
  | succ rem ih =>
    intro k acc c hrem hlt hacc hc
    dsimp only
    unfold scanexpMem scanexpBlockCtx
    prog_steps_block
    have hNe : bufPtr + BitVec.ofNat 64 k ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    have hAccEq := loop2_step_val acc c hc
    have hAccLt63 : 10 * acc + (c - 0x30#8).toNat < 2 ^ 63 := by
      have ⟨_, _, hb3⟩ := digit_bounds hc
      have ⟨_, hb2, _⟩ := digit_bounds hc
      unfold scanexpLimit64 at hacc
      omega
    by_cases hd : isDecimalDigitByte bs[k] = true
    · have hCond : BitVec.ule (bs[k].zeroExtend 32 - 0x30#32) 9#32 = true := by
        rw [ule_sub30_9]; exact hd
      prog_branch_true
      prog_steps_block
      have hNext : k + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hlt (isDecimalDigitByte_ne_zero hd)
      let acc' := 10 * acc + (c - 0x30#8).toNat
      by_cases hLim : acc' < scanexpLimit64
      · have hSlt : BitVec.slt (BitVec.ofNat 64 acc') 0x0147ae147ae147ae#64 = true := by
          rw [loop2_slt_limit64 acc' hAccLt63, decide_eq_true hLim]
        rw [hAccEq]
        prog_branch_true
        have hStep := scanexpAccum_drop_digit_lt acc' bs k hlt hd hLim
        have hRec := ih (k + 1) acc' bs[k] (by omega) hNext hLim hd
        dsimp only at hRec
        have hPosEq : k + (scanexpAccum acc' (bs.drop k)).2 =
            (k + 1) + (scanexpAccum (10 * acc' + (bs[k] - 0x30#8).toNat) (bs.drop (k + 1))).2 := by
          rw [hStep]; dsimp only; omega
        have hFstEq : (scanexpAccum acc' (bs.drop k)).1 =
            (scanexpAccum (10 * acc' + (bs[k] - 0x30#8).toNat) (bs.drop (k + 1))).1 := by
          rw [hStep]
        rw [hPosEq, hFstEq, trunc32_zext64_bv8, zext64_zext32_bv8]
        exact hRec
      · have hGe : scanexpLimit64 ≤ acc' := by omega
        have hSlt : BitVec.slt (BitVec.ofNat 64 acc') 0x0147ae147ae147ae#64 = false := by
          rw [loop2_slt_limit64 acc' hAccLt63, decide_eq_false hLim]
        rw [hAccEq]
        prog_branch_false
        prog_steps_block
        prog_branch_true
        have hStep := scanexpAccum_drop_digit_ge acc' bs k hlt hd hGe
        have hDrain := wp_blk33 prog ext cfg onExit ab fPtr bufPtr bs dq pos hValid neg acc' hGe
          (bs.length - (k + 1)) (k + 1) rfl hNext
        dsimp only at hDrain
        have hPosEq : k + (scanexpAccum acc' (bs.drop k)).2 =
            (k + 1) + (scanexpAccum acc' (bs.drop (k + 1))).2 := by
          rw [hStep]; dsimp only; omega
        have hFstEq : (scanexpAccum acc' (bs.drop k)).1 =
            (scanexpAccum acc' (bs.drop (k + 1))).1 := by
          rw [hStep]
        rw [hPosEq, hFstEq]
        exact hDrain
    · have hnd : isDecimalDigitByte bs[k] = false := Bool.eq_false_iff.mpr hd
      have hCond : BitVec.ule (bs[k].zeroExtend 32 - 0x30#32) 9#32 = false := by
        rw [ule_sub30_9]; exact hnd
      prog_branch_false
      prog_steps_block
      prog_steps_block
      prog_branch_false
      prog_steps_block
      rw [hAccEq]
      have hDone := scanexpAccum_drop_nonDigit (10 * acc + (c - 0x30#8).toNat) bs k hlt hnd
      rw [hDone]; dsimp only
      rw [Nat.add_zero]
      exact wp_blk38 prog ext cfg onExit ab fPtr bufPtr bs dq k neg
        (BitVec.ofNat 64 (10 * acc + (c - 0x30#8).toNat)) hlt

/-- Loop 1 (Blocks 18 -> 19 -> 22 -> 18 / 23 -> 24 -> 25 / 38): 32-bit accumulation while `acc < INT_MAX / 10`. -/
private theorem wp_blk18
    (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (ab : AllocaId → BitVec 64)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (dq : Dfrac) (pos : Nat)
    (hValid : ShStringValid bufPtr bs pos) (neg : Bool) :
    ∀ (rem k acc : Nat) (c : BitVec 8),
      bs.length - k = rem → k < bs.length →
      acc < scanexpLimit32 → isDecimalDigitByte c = true →
      let acc' := 10 * acc + (c - 0x30#8).toNat
      let r := scanexpAccum acc' (bs.drop k)
      scanexpMem fPtr bufPtr bs k dq ⊢
        (scanexpBlockCtx prog ext cfg onExit ab
          (scanexpEndPost fPtr bufPtr bs
            (if neg then -BitVec.ofNat 64 r.1 else BitVec.ofNat 64 r.1)
            (k + r.2) dq)).wpBlk 18
          [.int .w64 fPtr, .int .w64 (if neg then 1#64 else 0#64),
           .int .w64 (c.zeroExtend 64), .int .w64 (BitVec.ofNat 64 acc),
           .int .w64 10#64, .int .w64 0x0ccccccc#64] := by
  intro rem
  induction rem with
  | zero => intro k _ _ hrem hlt _ _; omega
  | succ rem ih =>
    intro k acc c hrem hlt hacc hc
    dsimp only
    unfold scanexpMem scanexpBlockCtx
    prog_steps_block
    have hNe : bufPtr + BitVec.ofNat 64 k ≠ 0xffffffffffffffff#64 :=
      hValid.addr_ne_neg1 (by omega)
    prog_branch_false
    prog_steps_block
    rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
    have hAccEq := loop1_step_val acc c hacc hc
    have hAccLt31 : 10 * acc + (c - 0x30#8).toNat < 2 ^ 31 := by
      have ⟨_, hb2, hb3⟩ := digit_bounds hc
      unfold scanexpLimit32 at hacc
      omega
    by_cases hd : isDecimalDigitByte bs[k] = true
    · have hCond : BitVec.ule (bs[k].zeroExtend 32 - 0x30#32) 9#32 = true := by
        rw [ule_sub30_9]; exact hd
      prog_branch_true
      prog_steps_block
      have hNext : k + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hlt (isDecimalDigitByte_ne_zero hd)
      let acc' := 10 * acc + (c - 0x30#8).toNat
      by_cases hLim : acc' < scanexpLimit32
      · have hSlt : BitVec.slt ((BitVec.ofNat 64 acc').truncate 32) 0x0ccccccc#32 = true := by
          rw [loop1_slt_limit32 acc' hAccLt31, decide_eq_true hLim]
        rw [trunc32_zext64_bv8, hAccEq]
        prog_branch_true
        have hLim64 : acc' < scanexpLimit64 := by unfold scanexpLimit32 at hLim; unfold scanexpLimit64; omega
        have hStep := scanexpAccum_drop_digit_lt acc' bs k hlt hd hLim64
        have hRec := ih (k + 1) acc' bs[k] (by omega) hNext hLim hd
        dsimp only at hRec
        have hPosEq : k + (scanexpAccum acc' (bs.drop k)).2 =
            (k + 1) + (scanexpAccum (10 * acc' + (bs[k] - 0x30#8).toNat) (bs.drop (k + 1))).2 := by
          rw [hStep]; dsimp only; omega
        have hFstEq : (scanexpAccum acc' (bs.drop k)).1 =
            (scanexpAccum (10 * acc' + (bs[k] - 0x30#8).toNat) (bs.drop (k + 1))).1 := by
          rw [hStep]
        rw [hPosEq, hFstEq, trunc32_zext64_bv8, zext64_zext32_bv8]
        exact hRec
      · have hSlt : BitVec.slt ((BitVec.ofNat 64 acc').truncate 32) 0x0ccccccc#32 = false := by
          rw [loop1_slt_limit32 acc' hAccLt31, decide_eq_false hLim]
        rw [trunc32_zext64_bv8, hAccEq]
        prog_branch_false
        prog_steps_block
        have hNotUgt : BitVec.ult 9#32 (bs[k].zeroExtend 32 - 0x30#32) = false := by
          rw [ult_9_sub30, hd]; rfl
        prog_branch_false
        prog_steps_block
        have hLimCst : (18446744073623652270#64 ^^^ 18446744073623652270#64 <<< 30) =
            0x0147ae147ae147ae#64 := by decide
        rw [loop1_sxtw acc' hAccLt31, hLimCst]
        have hLim64 : acc' < scanexpLimit64 := by unfold scanexpLimit64; omega
        have hStep := scanexpAccum_drop_digit_lt acc' bs k hlt hd hLim64
        have hLoop2 := wp_blk25 prog ext cfg onExit ab fPtr bufPtr bs dq pos hValid neg
          (bs.length - (k + 1)) (k + 1) acc' bs[k] rfl hNext hLim64 hd
        dsimp only at hLoop2
        have hPosEq : k + (scanexpAccum acc' (bs.drop k)).2 =
            (k + 1) + (scanexpAccum (10 * acc' + (bs[k] - 0x30#8).toNat) (bs.drop (k + 1))).2 := by
          rw [hStep]; dsimp only; omega
        have hFstEq : (scanexpAccum acc' (bs.drop k)).1 =
            (scanexpAccum (10 * acc' + (bs[k] - 0x30#8).toNat) (bs.drop (k + 1))).1 := by
          rw [hStep]
        rw [hPosEq, hFstEq]
        exact hLoop2
    · have hnd : isDecimalDigitByte bs[k] = false := Bool.eq_false_iff.mpr hd
      have hCond : BitVec.ule (bs[k].zeroExtend 32 - 0x30#32) 9#32 = false := by
        rw [ule_sub30_9]; exact hnd
      prog_branch_false
      prog_steps_block
      prog_steps_block
      have hUgt : BitVec.ult 9#32 (bs[k].zeroExtend 32 - 0x30#32) = true := by
        rw [ult_9_sub30, hnd]; rfl
      prog_branch_true
      rw [trunc32_zext64_bv8, hAccEq, loop1_sxtw _ hAccLt31]
      have hDone := scanexpAccum_drop_nonDigit (10 * acc + (c - 0x30#8).toNat) bs k hlt hnd
      rw [hDone]; dsimp only
      rw [Nat.add_zero]
      exact wp_blk38 prog ext cfg onExit ab fPtr bufPtr bs dq k neg
        (BitVec.ofNat 64 (10 * acc + (c - 0x30#8).toNat)) hlt

/-- Blocks 13 -> 16 -> 17 -> 18 (digit) or 13 -> 14 (non-digit) from first-digit candidate `c`. -/
private theorem wp_blk13
    (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (ab : AllocaId → BitVec 64)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (dq : Dfrac) (pos startPos : Nat)
    (hValid : ShStringValid bufPtr bs pos) (hStart : startPos < bs.length) (neg : Bool) :
    let c := bs[startPos]
    let res : BitVec 64 × Nat :=
      if isDecimalDigitByte c then
        let r := scanexpAccum 0 (bs.drop startPos)
        (if neg then -BitVec.ofNat 64 r.1 else BitVec.ofNat 64 r.1, startPos + r.2)
      else
        (0x8000000000000000#64, startPos)
    scanexpMem fPtr bufPtr bs (startPos + 1) dq ⊢
      (scanexpBlockCtx prog ext cfg onExit ab
        (scanexpEndPost fPtr bufPtr bs res.1 res.2 dq)).wpBlk 13
        [.int .w64 fPtr,
         .int .w64 ((c.zeroExtend 32 - 0x3a#32).zeroExtend 64),
         .int .w64 (if neg then 1#64 else 0#64),
         .int .w64 (c.zeroExtend 64)] := by
  dsimp only
  unfold scanexpMem scanexpBlockCtx
  prog_steps_block
  by_cases hd : isDecimalDigitByte bs[startPos] = true
  · have hOvf : BitVec.uaddOverflow (bs[startPos].zeroExtend 32 - 0x3a#32) 0xa#32 = true := by
      rw [uaddOverflow_sub3a_0xa]; exact hd
    prog_branch_true
    prog_steps_block
    rw [trunc32_zext64_bv8]
    have hNotUgt : BitVec.ult 9#32 (bs[startPos].zeroExtend 32 - 0x30#32) = false := by
      rw [ult_9_sub30, hd]; rfl
    prog_branch_false
    prog_steps_block
    have hNext : startPos + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hStart (isDecimalDigitByte_ne_zero hd)
    have hStep := scanexpAccum_drop_digit_lt 0 bs startPos hStart hd (by unfold scanexpLimit64; omega)
    have hLoop1 := wp_blk18 prog ext cfg onExit ab fPtr bufPtr bs dq pos hValid neg
      (bs.length - (startPos + 1)) (startPos + 1) 0 bs[startPos] rfl hNext
      (by unfold scanexpLimit32; omega) hd
    dsimp only at hLoop1
    simp only [hd, ↓reduceIte]
    have hPosEq : startPos + (scanexpAccum 0 (bs.drop startPos)).2 =
        (startPos + 1) + (scanexpAccum (10 * 0 + (bs[startPos] - 0x30#8).toNat) (bs.drop (startPos + 1))).2 := by
      rw [hStep]; dsimp only; omega
    have hFstEq : (scanexpAccum 0 (bs.drop startPos)).1 =
        (scanexpAccum (10 * 0 + (bs[startPos] - 0x30#8).toNat) (bs.drop (startPos + 1))).1 := by
      rw [hStep]
    rw [hPosEq, hFstEq]
    exact hLoop1
  · have hnd : isDecimalDigitByte bs[startPos] = false := Bool.eq_false_iff.mpr hd
    have hOvf : BitVec.uaddOverflow (bs[startPos].zeroExtend 32 - 0x3a#32) 0xa#32 = false := by
      rw [uaddOverflow_sub3a_0xa]; exact hnd
    prog_branch_false
    simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    exact wp_blk14 prog ext cfg onExit ab fPtr bufPtr bs dq startPos hStart

/-- Signed path (Blocks 5 -> 6 -> 10 / 7 -> 13 / 11 -> 12 -> 14): sign already read at `pos`. -/
private theorem wp_blk5
    (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (ab : AllocaId → BitVec 64)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (dq : Dfrac) (pos : Nat) (pok64 : BitVec 64)
    (hValid : ShStringValid bufPtr bs pos) (hNext : pos + 1 < bs.length) (neg : Bool) :
    let b1 := bs[pos + 1]
    let res : BitVec 64 × Nat :=
      if isDecimalDigitByte b1 then
        let r := scanexpAccum 0 (bs.drop (pos + 1))
        (if neg then -BitVec.ofNat 64 r.1 else BitVec.ofNat 64 r.1, pos + 1 + r.2)
      else
        (0x8000000000000000#64, pos + if pok64.truncate 32 = 0#32 then 1 else 0)
    scanexpMem fPtr bufPtr bs (pos + 1) dq ⊢
      (scanexpBlockCtx prog ext cfg onExit ab
        (scanexpEndPost fPtr bufPtr bs res.1 res.2 dq)).wpBlk 5
        [.int .w64 fPtr, .int .w64 ((pok64.truncate 32).zeroExtend 64),
         .int .w64 (if neg then 1#64 else 0#64)] := by
  dsimp only
  unfold scanexpMem scanexpBlockCtx
  prog_steps_block
  have hNe : bufPtr + BitVec.ofNat 64 (pos + 1) ≠ 0xffffffffffffffff#64 :=
    hValid.addr_ne_neg1 (by omega)
  prog_branch_false
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
  by_cases hpok : pok64.truncate 32 = 0#32
  · have hNe0 : (pok64.truncate 32 != 0#32) = false := by simp [hpok]
    prog_branch_false
    prog_steps_block
    have hBlk := wp_blk13 prog ext cfg onExit ab fPtr bufPtr bs dq pos (pos + 1) hValid hNext neg
    dsimp only at hBlk
    simp only [hpok, ↓reduceIte]
    exact hBlk
  · have hNe0 : (pok64.truncate 32 != 0#32) = true := by simp [hpok]
    prog_branch_true
    prog_steps_block
    by_cases hd : isDecimalDigitByte bs[pos + 1] = true
    · rw [pok_digit_cond, hd]
      dsimp only [↓reduceIte]
      have hBlk := wp_blk13 prog ext cfg onExit ab fPtr bufPtr bs dq pos (pos + 1) hValid hNext neg
      dsimp only at hBlk
      simp only [hd, ↓reduceIte] at hBlk ⊢
      exact hBlk
    · have hnd : isDecimalDigitByte bs[pos + 1] = false := Bool.eq_false_iff.mpr hd
      rw [pok_digit_cond, hnd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps
      dsimp only [scanexpEndPost, scanexpMem]
      rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_sub_two]
      simp only [hpok, ↓reduceIte, Nat.add_zero]
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (pure_intro ⟨trivial, hValid.2.1⟩) (Entails.refl _))

/-- Full `MidProg` body proof of `scanexp_l2` over `scanexpMem`. -/
private theorem scanexp_wp_mem
    (prog : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) (ab : AllocaId → BitVec 64)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (dq : Dfrac) (pos : Nat) (pok64 : BitVec 64)
    (hValid : ShStringValid bufPtr bs pos) :
    let res := scanexpPure (bs.drop pos) (pok64.truncate 32)
    scanexpMem fPtr bufPtr bs pos dq ⊢
      (scanexpBlockCtx prog ext cfg onExit ab
        (scanexpEndPost fPtr bufPtr bs res.1 (pos + res.2) dq)).wpFn
        [.int .w64 fPtr, .int .w64 pok64] := by
  dsimp only
  have hPos : pos < bs.length := hValid.2.1
  unfold scanexpMem scanexpBlockCtx
  prog_steps_block
  have hNe : bufPtr + BitVec.ofNat 64 pos ≠ 0xffffffffffffffff#64 :=
    hValid.addr_ne_neg1 (by omega)
  prog_branch_false
  prog_steps_block
  rw [ptsTo_encodeLE_w64_eq, bv64_add_ofNat_one]
  have hDrop : bs.drop pos = bs[pos] :: bs.drop (pos + 1) :=
    List.drop_eq_getElem_cons hPos
  by_cases hPlus : bs[pos] = 0x2b#8
  · have hNePlus : (bs[pos].zeroExtend 32 != 0x2b#32) = false := by simp [hPlus]
    have hNeMinus : (bs[pos].zeroExtend 32 != 0x2d#32) = true := by simp [hPlus]
    prog_branch_false
    prog_steps_block
    have hNext : pos + 1 < bs.length :=
      next_lt_of_ne_zero hValid.1 hPos (by rw [hPlus]; decide)
    have hDrop2 : bs.drop (pos + 1) = bs[pos + 1] :: bs.drop (pos + 2) :=
      List.drop_eq_getElem_cons hNext
    have hPure : scanexpPure (bs.drop pos) (pok64.truncate 32) =
        if isDecimalDigitByte bs[pos + 1] then
          let r := scanexpAccum 0 (bs.drop (pos + 1))
          (BitVec.ofNat 64 r.1, 1 + r.2)
        else
          (0x8000000000000000#64, if pok64.truncate 32 = 0#32 then 1 else 0) := by
      rw [hDrop]; unfold scanexpPure; simp only [hPlus, true_or, ↓reduceIte, beq_iff_eq]
      have hNe2d : (0x2b#8 : BitVec 8) ≠ 0x2d#8 := by decide
      rw [hDrop2]
      simp only [hNe2d, ↓reduceIte]
    rw [hPure, hNeMinus]
    dsimp only [↓reduceIte]
    have hSigned := wp_blk5 prog ext cfg onExit ab fPtr bufPtr bs dq pos pok64 hValid hNext false
    dsimp only at hSigned
    split
    · next hd =>
      simp only [hd, ↓reduceIte] at hSigned
      have hAdd : pos + (1 + (scanexpAccum 0 (bs.drop (pos + 1))).2) =
          pos + 1 + (scanexpAccum 0 (bs.drop (pos + 1))).2 := by omega
      rw [hAdd]; exact hSigned
    · next hnd =>
      have hnd' : isDecimalDigitByte bs[pos + 1] = false := Bool.eq_false_iff.mpr hnd
      simp only [hnd', Bool.false_eq_true, ↓reduceIte] at hSigned
      exact hSigned
  · have hNePlus : (bs[pos].zeroExtend 32 != 0x2b#32) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hPlus; apply BitVec.eq_of_toNat_eq
      have hto := congrArg BitVec.toNat h
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hto ⊢
      have hlt : bs[pos].toNat < 256 := bs[pos].isLt
      omega
    prog_branch_true
    prog_steps_block
    by_cases hMinus : bs[pos] = 0x2d#8
    · have hNeMinus : (bs[pos].zeroExtend 32 != 0x2d#32) = false := by simp [hMinus]
      rw [trunc32_zext64_bv8]
      prog_branch_false
      have hNext : pos + 1 < bs.length :=
        next_lt_of_ne_zero hValid.1 hPos (by rw [hMinus]; decide)
      have hDrop2 : bs.drop (pos + 1) = bs[pos + 1] :: bs.drop (pos + 2) :=
        List.drop_eq_getElem_cons hNext
      have hPure : scanexpPure (bs.drop pos) (pok64.truncate 32) =
          if isDecimalDigitByte bs[pos + 1] then
            let r := scanexpAccum 0 (bs.drop (pos + 1))
            (-BitVec.ofNat 64 r.1, 1 + r.2)
          else
            (0x8000000000000000#64, if pok64.truncate 32 = 0#32 then 1 else 0) := by
        rw [hDrop]; unfold scanexpPure; simp only [hMinus, or_true, ↓reduceIte, beq_self_eq_true]
        rw [hDrop2]
      rw [hPure, hNeMinus]
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      have hSigned := wp_blk5 prog ext cfg onExit ab fPtr bufPtr bs dq pos pok64 hValid hNext true
      dsimp only at hSigned
      split
      · next hd =>
        simp only [hd, ↓reduceIte] at hSigned
        have hAdd : pos + (1 + (scanexpAccum 0 (bs.drop (pos + 1))).2) =
            pos + 1 + (scanexpAccum 0 (bs.drop (pos + 1))).2 := by omega
        rw [hAdd]; exact hSigned
      · next hnd =>
        have hnd' : isDecimalDigitByte bs[pos + 1] = false := Bool.eq_false_iff.mpr hnd
        simp only [hnd', Bool.false_eq_true, ↓reduceIte] at hSigned
        exact hSigned
    · have hNeMinus : (bs[pos].zeroExtend 32 != 0x2d#32) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; apply hMinus; apply BitVec.eq_of_toNat_eq
        have hto := congrArg BitVec.toNat h
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hto ⊢
        have hlt : bs[pos].toNat < 256 := bs[pos].isLt
        omega
      rw [trunc32_zext64_bv8]
      prog_branch_true
      prog_steps_block
      have hPure : scanexpPure (bs.drop pos) (pok64.truncate 32) =
          if isDecimalDigitByte bs[pos] then
            let r := scanexpAccum 0 (bs.drop pos)
            (BitVec.ofNat 64 r.1, r.2)
          else
            (0x8000000000000000#64, 0) := by
        rw [hDrop]; unfold scanexpPure
        simp only [hPlus, hMinus, or_self, ↓reduceIte]
      rw [hPure, trunc32_zext64_bv8]
      have hUnsigned := wp_blk13 prog ext cfg onExit ab fPtr bufPtr bs dq pos pos hValid hPos false
      dsimp only at hUnsigned
      split
      · next hd =>
        simp only [hd, ↓reduceIte] at hUnsigned
        exact hUnsigned
      · next hnd =>
        have hnd' : isDecimalDigitByte bs[pos] = false := Bool.eq_false_iff.mpr hnd
        simp only [hnd', Bool.false_eq_true, ↓reduceIte] at hUnsigned
        rw [Nat.add_zero]
        exact hUnsigned

/-- Canonical `scanexpCanonAtom` verification via ProofLib V5 `abiCallOk_of_midFn_ext`. -/
private theorem scanexp_canon_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded scanexpCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded scanexpCanonAtom pl)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    (dq : Dfrac) :
    AbiCallOk onExit (pl.atomAddr scanexpCanonAtom.id) ctx
      (scanexpSpec fPtr bufPtr bs pos shcnt scanexpStackNeed dq) .sysv := by
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, _] =>
      ⌜x0 = fPtr ∧ ShStringValid bufPtr bs pos⌝ ∗
      shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
        bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
      ptsTo bufPtr dq bs
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [_, x1], [r0] =>
      let res := scanexpPure (bs.drop pos) (x1.truncate 32)
      ⌜r0 = res.1 ∧ pos + res.2 < bs.length⌝ ∗
      shFileMem fPtr (bufPtr + BitVec.ofNat 64 (pos + res.2)) 0xffffffffffffffff#64
        bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
      ptsTo bufPtr dq bs
    | _, _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext (ccTable := scanexp_ccTable) 1 0 2 1 scanexp_l2
    [Arm64ExtCallee.ofAbiCallOk (ccTable := scanexp_ccTable) 0 1 1 1 (pl.symAddr "__shgetc")
      (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝)
      (fun _ => by dsimp only [deadShgetcSpec]; exact Entails.refl _)
      (fun _ _ => by dsimp only [deadShgetcSpec]; exact Entails.refl _)
      (deadShgetc_ok onExit (pl.symAddr "__shgetc") ctx .sysv)]
    scanexpStackNeed
    preFn postFn
    (fun rb => Entails.refl _)
    (fun rb rb' => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls =>
      scanexp_lowerSoundWith onExit pl ctx envCtx 0
        (fun d => Arm64ExtCallee.stackOf 1 scanexpStackNeed
          [Arm64ExtCallee.ofAbiCallOk (ccTable := scanexp_ccTable) 0 1 1 1 (pl.symAddr "__shgetc")
            (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝)
            (fun _ => by dsimp only [deadShgetcSpec]; exact Entails.refl _)
            (fun _ _ => by dsimp only [deadShgetcSpec]; exact Entails.refl _)
            (deadShgetc_ok onExit (pl.symAddr "__shgetc") ctx .sysv)] d.sym)
        hCode hVen
        (by
          intro d hd
          simp only [scanexp_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact Nat.le_refl 0)
        (Arm64ExtCallee.lowerCallsBridge (pl := pl) (calleesDesc := scanexp_hints.callees) hEnvCalls (by
          intro d hd
          simp only [scanexp_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            change pl.resolveTarget (.sym "__shgetc" false) 0 = pl.symAddr "__shgetc"
            exact LinkPlacement.resolveTarget_sym_zero pl "__shgetc" false⟩)))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only [preFn]
        refine Entails.trans (by sep_perm : (ctx ∗ (⌜x0 = fPtr ∧ ShStringValid bufPtr bs pos⌝ ∗ _)) ⊢
          (⌜x0 = fPtr ∧ ShStringValid bufPtr bs pos⌝ ∗ _)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hValid⟩ => ?_
        subst x0
        prog_inline
        intro ab _
        let restFile : SepProp :=
          ptsToU64 (fPtr + 0x10#64) .full 0xffffffffffffffff#64 ∗
          ptsToU64 (fPtr + 0x58#64) .full bufPtr ∗
          ptsToU64 (fPtr + 0xc8#64) .full shcnt
        have hFrame :
            (ctx ∗
              ⌜fPtr = fPtr ∧ ShStringValid bufPtr bs pos⌝ ∗
              shFileMem fPtr (bufPtr + BitVec.ofNat 64 pos) 0xffffffffffffffff#64
                bufPtr 0xffffffffffffffff#64 0#64 shcnt ∗
              ptsTo bufPtr dq bs) ⊢
            (scanexpMem fPtr bufPtr bs pos dq ∗ restFile) := by
          unfold shFileMem scanexpMem; dsimp only [restFile]; sep_perm
        refine Entails.trans hFrame ?_
        dsimp only [wpFnTerm, List.map]
        have hPostImp : ∀ rets,
            (scanexpEndPost fPtr bufPtr bs
                (scanexpPure (bs.drop pos) (x1.truncate 32)).1
                (pos + (scanexpPure (bs.drop pos) (x1.truncate 32)).2) dq rets ∗ restFile) ⊢
              matchGprList 1 rets (postFn [fPtr, x1]) := by
          intro rets
          match rets with
          | [.int .w64 rv] =>
            dsimp only [scanexpEndPost, matchGprList, postFn, restFile]
            unfold shFileMem scanexpMem
            sep_perm
          | [] | [.int .w8 _] | [.int .w16 _] | [.int .w32 _]
          | [.v128 _] | [.bool _] | _ :: _ :: _ =>
            simp only [scanexpEndPost]
            exact pure_sepConj_elim_left False.elim
        refine Entails.trans ?_ (wpBlockTerm_mono_sep hPostImp hPostImp)
        refine Entails.trans ?_ (wpBlockTerm_frame_r restFile)
        exact sepConj_mono
          (scanexp_wp_mem _ _ { tlsBase := 0#64 } (fun o _ => onExit o) ab
            fPtr bufPtr bs dq pos x1 hValid)
          (Entails.refl restFile))

end V5Proof

public section

/-- Placement-parametric `scanexp` verification for any `CodeAtom` matching `scanexpCanonAtom`
    (`matchesScanexp atom = true`), with zero external callee requirements because `__shgetc`
    is unreachable under `ShStringValid`. -/
theorem scanexp_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    (hMatch : matchesScanexp atom = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (scanexpSpec fPtr bufPtr bs pos shcnt scanexpStackNeed dq) .sysv := by
  let idMap := scanexpIdMap atom.id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded scanexpCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hIdCode : idMap scanexpCanonAtom.id = atom.id := by
    change idMap scanexpCanonId = atom.id
    simp [idMap, scanexpIdMap]
  have hVen' : ctx ⊢ AtomVeneersLoaded scanexpCanonAtom pl' := by
    refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
    change pl.veneerAt (idMap scanexpCanonAtom.id) off = none
    rw [hIdCode]
    exact hven off
  have hCanon := scanexp_canon_ok (onExit := onExit) (pl := pl') hCode' hVen' fPtr bufPtr bs pos shcnt dq
  have hAddr : pl'.atomAddr scanexpCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap scanexpCanonAtom.id) = pl.atomAddr atom.id
    rw [hIdCode]
  rw [hAddr] at hCanon
  exact hCanon

/-- Symbol-addressed wrapper for `scanexp_codeAtom_ok`. -/
theorem scanexp_codeAtom_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (fPtr bufPtr : BitVec 64) (bs : List (BitVec 8)) (pos : Nat) (shcnt : BitVec 64)
    (hMatch : matchesScanexp atom = true := by decide)
    (dq : Dfrac := .discarded) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (scanexpSpec fPtr bufPtr bs pos shcnt scanexpStackNeed dq) .sysv := by
  rw [hsym]
  exact scanexp_codeAtom_ok atom hcode hven fPtr bufPtr bs pos shcnt hMatch dq

end

end VerifiedLibraries.Musl.Floatscan
