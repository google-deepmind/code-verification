/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow -- proof-setup: allow-public-import
import GeneratedLean.VDec.C25519V5Field51Pow2kDecomp
import GeneratedLean.VDec.C25519V5Field51Pow22501Decomp
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve

/-!
# Verification of `FieldElement51::{pow2k, pow22501}` (`Field51Pow`)

ProofLib V5 clean-room verification of:
1. `FieldElement51::pow2k` (`fe51_pow2k_atom_ok`, `fe51_pow2k_sym_ok`) via Tier-1 `BufReaches`, and
2. `FieldElement51::pow22501` (`fe51_pow22501_atom_ok`, `fe51_pow22501_sym_ok`) via Tier-0 `MidProg`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac AbiCallOk ptsTo ptsToUninit ptsToU64 ptsToU128 emp sepExists)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noRelocs atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (p25519 fpMul fpSq fpPow)
open LibsignalBinary.Generated.Crypto (
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp fe51ToFp_mod_p Fe51Tight Fe51Wide
  fe51MulSym fe51Pow2kSym pow22501CallOffsets
  iterFpSq fpPow_eq_pow_mod iterFpSq_fpPow fpMul_fpPow_add
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow (
  pair128 umulh64 addUC adc64 mul128 acc128 colStep mul19_toNat pair128_mul128 pair128_acc128 dbl128_pair128
  mulCol0 mulCol1 mulCol2 mulCol3 mulCol4 mulCols_mod_p25519 carryChain5 carryChain5_sound mulCol_bounds
  fe51_mul_atom_ok
)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.C25519V5Field51Pow2kDecomp (
  c25519Field51Pow2k_l2 c25519Field51Pow2k_cc c25519Field51Pow2k_ccTable c25519Field51Pow2k_lowerSound
)
open GeneratedLean.VDec.C25519V5Field51Pow22501Decomp (
  c25519Field51Pow22501_l2 c25519Field51Pow22501_hints c25519Field51Pow22501_cc
  c25519Field51Pow22501_ccTable c25519Field51Pow22501_ccEntries c25519Field51Pow22501_lowerSoundWith
)

/-! ## 1. `FieldElement51::pow2k` (`fe51_pow2k_atom_ok`, `fe51_pow2k_sym_ok`) -/

private abbrev pow2kAtom :=
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
private abbrev mulAtom :=
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
private abbrev pow22501Atom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
private abbrev pow2kFn := promoteFn c25519Field51Pow2k_l2 Mem2RegPlan.empty

private def sqCol (xd yd xp yp xq yq : BitVec 64) : BitVec 64 × BitVec 64 :=
  let pq := acc128 (mul128 xp yp) (mul128 xq yq)
  let pq2lo := pq.2 <<< 1; let pq2hi := (pq.2 >>> 63) ||| (pq.1 <<< 1)
  (adc64 pq2hi (umulh64 xd yd) (addUC (xd * yd) pq2lo), xd * yd + pq2lo)

private def carryChainTail (s4hi s4lo c2hi s3lo c1lo c2lo s3hi s0lo : BitVec 64) : Fe51 :=
  let c3 := colStep s3hi s3lo c2hi; let c4 := colStep s4hi s4lo c3.1
  let r0' := (s0lo &&& mask51) + c4.1 * 19#64
  ⟨r0' &&& mask51, (c1lo &&& mask51) + (r0' >>> 51), c2lo &&& mask51, c3.2 &&& mask51, c4.2 &&& mask51⟩

private def fe51SqStep (cur : Fe51) : Fe51 :=
  let l3_19 := cur.l3 * 19#64; let l4_19 := cur.l4 * 19#64
  carryChain5
    (sqCol cur.l0 cur.l0 cur.l1 l4_19 cur.l2 l3_19) (sqCol l3_19 cur.l3 cur.l0 cur.l1 cur.l2 l4_19)
    (sqCol cur.l1 cur.l1 cur.l0 cur.l2 l3_19 cur.l4) (sqCol l4_19 cur.l4 cur.l0 cur.l3 cur.l1 cur.l2)
    (sqCol cur.l2 cur.l2 cur.l0 cur.l4 cur.l1 cur.l3)

private def iterStep (step : Fe51 → Fe51) : Nat → Fe51 → Fe51
  | 0, cur => cur
  | k + 1, cur => iterStep step k (step cur)
private abbrev iterFe51Sq (k : Nat) (cur : Fe51) : Fe51 := iterStep fe51SqStep k cur

private theorem fe51Tight_to_wide {x : Fe51} (h : Fe51Tight x) : Fe51Wide x := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem pair128_sqCol {xd yd xp yp xq yq : BitVec 64}
    (hpq : xp.toNat * yp.toNat + xq.toNat * yq.toNat < 2 ^ 127)
    (hb : xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) < 2 ^ 128) :
    pair128 (sqCol xd yd xp yp xq yq).1 (sqCol xd yd xp yp xq yq).2 =
      xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) := by
  have h1 := pair128_acc128 (pair128_mul128 xp yp) (pair128_mul128 xq yq) (by omega)
  let pq := acc128 (mul128 xp yp) (mul128 xq yq)
  have h2 : pair128 ((pq.2 >>> 63) ||| (pq.1 <<< 1)) (pq.2 <<< 1) = 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) := by
    rw [dbl128_pair128 (by rw [h1]; exact hpq), h1]
  have h3 := pair128_acc128 (p := ((pq.2 >>> 63) ||| (pq.1 <<< 1), pq.2 <<< 1)) h2 (pair128_mul128 xd yd) (by omega)
  dsimp only [acc128, mul128] at h3
  change pair128 (adc64 ((pq.2 >>> 63) ||| (pq.1 <<< 1)) (umulh64 xd yd) (addUC (xd * yd) (pq.2 <<< 1))) (xd * yd + (pq.2 <<< 1)) = _
  rw [BitVec.add_comm (xd * yd), show addUC (xd * yd) (pq.2 <<< 1) = addUC (pq.2 <<< 1) (xd * yd) by unfold addUC; simp [Nat.add_comm], h3]
  omega

private theorem fe51SqStep_sound {cur : Fe51} (hw : Fe51Wide cur) :
    Fe51Tight (fe51SqStep cur) ∧ fe51ToFp (fe51SqStep cur) = fpSq (fe51ToFp cur) := by
  have ⟨hS0_lt, hS1_lt, hS2_lt, hS3_lt, hS4_lt⟩ := mulCol_bounds hw hw
  rcases hw with ⟨_, _, _, h3, h4⟩
  have h19_3 := mul19_toNat h3; have h19_4 := mul19_toNat h4
  have h19c : ∀ x y : Nat, x * (19 * y) = y * (19 * x) := fun x y => by rw [Nat.mul_left_comm, Nat.mul_comm x y, ← Nat.mul_left_comm]
  let l3_19 := cur.l3 * 19#64; let l4_19 := cur.l4 * 19#64
  have hs : ∀ xd yd xp yp xq yq S, xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) = S → S < 2 ^ 128 →
      pair128 (sqCol xd yd xp yp xq yq).1 (sqCol xd yd xp yp xq yq).2 = S :=
    fun _ _ _ _ _ _ _ hE hB => hE ▸ pair128_sqCol (by omega) (by omega)
  have hs0 := hs cur.l0 cur.l0 cur.l1 l4_19 cur.l2 l3_19 (mulCol0 cur cur)
    (by dsimp only [l3_19, l4_19]; rw [h19_3, h19_4]; unfold mulCol0; have := h19c cur.l4.toNat cur.l1.toNat; have := h19c cur.l3.toNat cur.l2.toNat; omega) (by omega)
  have hs1 := hs l3_19 cur.l3 cur.l0 cur.l1 cur.l2 l4_19 (mulCol1 cur cur)
    (by dsimp only [l3_19, l4_19]; rw [h19_3, h19_4, Nat.mul_comm (19 * cur.l3.toNat)]; unfold mulCol1; have := Nat.mul_comm cur.l0.toNat cur.l1.toNat; have := h19c cur.l4.toNat cur.l2.toNat; omega) (by omega)
  have hs2 := hs cur.l1 cur.l1 cur.l0 cur.l2 l3_19 cur.l4 (mulCol2 cur cur)
    (by dsimp only [l3_19]; rw [h19_3, Nat.mul_comm (19 * cur.l3.toNat)]; unfold mulCol2; have := Nat.mul_comm cur.l0.toNat cur.l2.toNat; have := h19c cur.l3.toNat cur.l4.toNat; omega) (by omega)
  have hs3 := hs l4_19 cur.l4 cur.l0 cur.l3 cur.l1 cur.l2 (mulCol3 cur cur)
    (by dsimp only [l4_19]; rw [h19_4, Nat.mul_comm (19 * cur.l4.toNat)]; unfold mulCol3; have := Nat.mul_comm cur.l0.toNat cur.l3.toNat; have := Nat.mul_comm cur.l1.toNat cur.l2.toNat; omega) (by omega)
  have hs4 := hs cur.l2 cur.l2 cur.l0 cur.l4 cur.l1 cur.l3 (mulCol4 cur cur)
    (by unfold mulCol4; have := Nat.mul_comm cur.l0.toNat cur.l4.toNat; have := Nat.mul_comm cur.l1.toNat cur.l3.toNat; omega) (by omega)
  have hcc := carryChain5_sound hs0 hs1 hs2 hs3 hs4 (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨hcc.1, by change fe51ToFp (carryChain5 _ _ _ _ _) = fpMul (fe51ToFp cur) (fe51ToFp cur); rw [hcc.2, mulCols_mod_p25519]⟩

private theorem iterStep_zero (step : Fe51 → Fe51) (fe : Fe51) : iterStep step 0 fe = fe := rfl
private theorem iterStep_succ (step : Fe51 → Fe51) (k : Nat) (fe : Fe51) : iterStep step (k + 1) fe = iterStep step k (step fe) := rfl
private theorem iterFpSq_zero (x : Nat) : iterFpSq 0 x = x % p25519 := rfl
private theorem iterFpSq_succ (k x : Nat) : iterFpSq (k + 1) x = iterFpSq k (fpSq x) := rfl

private theorem iterStep_sound (step : Fe51 → Fe51)
    (hstep : ∀ fe, Fe51Wide fe → Fe51Tight (step fe) ∧ fe51ToFp (step fe) = fpSq (fe51ToFp fe)) :
    ∀ (k : Nat) (fe : Fe51), 0 < k → Fe51Wide fe →
      Fe51Tight (iterStep step k fe) ∧ fe51ToFp (iterStep step k fe) = iterFpSq k (fe51ToFp fe) := by
  intro k; induction k with
  | zero => intro _ hk; omega
  | succ m ih =>
    intro fe _ hw; have ⟨ht, hfp⟩ := hstep fe hw
    rw [iterStep_succ, iterFpSq_succ]
    cases m with
    | zero => exact ⟨ht, by rw [iterStep_zero, iterFpSq_zero, ← hfp, fe51ToFp_mod_p]⟩
    | succ m' => have ⟨ht', hfp'⟩ := ih (step fe) (Nat.succ_pos _) (fe51Tight_to_wide ht); exact ⟨ht', by rw [hfp', hfp]⟩

private theorem bufCell_read_le64 (p a : BitVec 64) (dq : Dfrac) (v : BitVec 64) (h : a = p) :
    (BufCell.init p dq (AsmCore.leBytes64 v)).read a .w64 = some (.int .w64 v) := by
  rw [h, BufCell.read_init_zero p dq _ .w64 (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64])]
  simp [List.take_of_length_le (show (AsmCore.leBytes64 v).length ≤ 8 by simp [AsmCore.leBytes64]), ProofLib.V4.Tactics.val_decodeLE_w64]

private theorem bufCell_write_le64 (p a : BitVec 64) (v : BitVec 64) (h : a = p) :
    (BufCell.uninit p 8).write a .w64 (.int .w64 v) = some [.init p .full (AsmCore.leBytes64 v)] := by
  rw [h, BufCell.write_uninit_w64_zero_eq, ProofLib.V4.Tactics.val_encodeLE_w64]

private def fe51InitBuf (p : BitVec 64) (dq : Dfrac) (fe : Fe51) : BufMem :=
  [.init p dq (AsmCore.leBytes64 fe.l0), .init (p + 8#64) dq (AsmCore.leBytes64 fe.l1),
   .init (p + 16#64) dq (AsmCore.leBytes64 fe.l2), .init (p + 24#64) dq (AsmCore.leBytes64 fe.l3),
   .init (p + 32#64) dq (AsmCore.leBytes64 fe.l4)]

private def pow2kInBuf (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : BufMem :=
  [.uninit outPtr 8, .uninit (outPtr + 8#64) 8, .uninit (outPtr + 16#64) 8, .uninit (outPtr + 24#64) 8, .uninit (outPtr + 32#64) 8] ++
    fe51InitBuf inPtr dqIn fe

private def pow2kOutBuf (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe out : Fe51) : BufMem :=
  fe51InitBuf outPtr .full out ++ fe51InitBuf inPtr dqIn fe

private theorem pow2k_blk3 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls outPtr inPtr : BitVec 64)
    (dqIn : Dfrac) (fe out : Fe51) :
    BufReaches pow2kFn symAddr ab tls (fun outR m' => (∃ nrs, outR = .ret [] nrs) ∧ m' = pow2kOutBuf outPtr inPtr dqIn fe out)
      3 [.int .w64 outPtr, .int .w64 out.l2, .int .w64 out.l1, .int .w64 out.l3, .int .w64 out.l0, .int .w64 out.l4] []
      (pow2kInBuf outPtr inPtr dqIn fe) := by
  dsimp only [pow2kInBuf, fe51InitBuf, List.append]; buf_enter
  buf_store 0; · exact bufCell_write_le64 _ _ _ rfl
  buf_pure 2; buf_store 1; · exact bufCell_write_le64 _ _ _ rfl
  buf_pure 2; buf_store 2; · exact bufCell_write_le64 _ _ _ rfl
  buf_pure 2; buf_store 3; · exact bufCell_write_le64 _ _ _ (by bv_addr)
  buf_pure 2; buf_store 4; · exact bufCell_write_le64 _ _ _ rfl
  buf_ret; exact ⟨⟨[], rfl⟩, by simp [pow2kOutBuf, fe51InitBuf]⟩

private abbrev pow2kStepCont (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (post : StepOutcome → BufMem → Prop) (m : BufMem) (outPtr kVal : BitVec 64) (out : Fe51) : Prop :=
  (BitVec.truncate 32 kVal ≠ 1#32 → BufReaches pow2kFn symAddr ab tls post 1
    [.int .w64 outPtr, .int .w64 ((kVal.truncate 32 - 1#32).zeroExtend 64), .int .w64 19#64,
     .int .w64 out.l2, .int .w64 out.l1, .int .w64 out.l3, .int .w64 out.l0, .int .w64 out.l4] [] m) ∧
  (BitVec.truncate 32 kVal = 1#32 → BufReaches pow2kFn symAddr ab tls post 3
    [.int .w64 outPtr, .int .w64 out.l2, .int .w64 out.l1, .int .w64 out.l3, .int .w64 out.l0, .int .w64 out.l4] [] m)

private theorem pow2k_blk2 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (post : StepOutcome → BufMem → Prop) (m : BufMem) (outPtr kVal s4hi s4lo c2hi s3lo c1lo c2lo s3hi s0lo : BitVec 64)
    (hCont : pow2kStepCont symAddr ab tls post m outPtr kVal (carryChainTail s4hi s4lo c2hi s3lo c1lo c2lo s3hi s0lo)) :
    BufReaches pow2kFn symAddr ab tls post 2
      [.int .w64 outPtr, .int .w64 kVal, .int .w64 19#64, .int .w64 s4hi, .int .w64 s4lo,
       .int .w64 c2hi, .int .w64 s3lo, .int .w64 c1lo, .int .w64 c2lo, .int .w64 s3hi, .int .w64 s0lo] [] m := by
  buf_enter; repeat buf_pure 16; buf_pure
  by_cases hEq : BitVec.truncate 32 kVal = 1#32
  · rw [show (BitVec.truncate 32 kVal != 1#32) = false by rw [hEq]; decide, ite_eq_right (by decide)]; exact hCont.2 hEq
  · rw [bne_iff_ne.mpr hEq, ite_eq_left rfl]; exact hCont.1 hEq

private theorem pow2k_step (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (post : StepOutcome → BufMem → Prop) (m : BufMem) (outPtr kVal : BitVec 64) (cur : Fe51)
    (hCont : pow2kStepCont symAddr ab tls post m outPtr kVal (fe51SqStep cur)) :
    BufReaches pow2kFn symAddr ab tls post 1
      [.int .w64 outPtr, .int .w64 kVal, .int .w64 19#64, .int .w64 cur.l2, .int .w64 cur.l1,
       .int .w64 cur.l3, .int .w64 cur.l0, .int .w64 cur.l4] [] m := by
  buf_enter; repeat buf_pure 16; buf_pure
  exact pow2k_blk2 symAddr ab tls post m outPtr kVal _ _ _ _ _ _ _ _ hCont

private theorem pow2k_loop (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls outPtr inPtr : BitVec 64)
    (dqIn : Dfrac) (fe : Fe51) :
    ∀ (n : Nat) (cur : Fe51) (kVal : BitVec 64), n + 1 < 2 ^ 32 → kVal.truncate 32 = BitVec.ofNat 32 (n + 1) →
      BufReaches pow2kFn symAddr ab tls
        (fun outR m' => (∃ nrs, outR = .ret [] nrs) ∧ m' = pow2kOutBuf outPtr inPtr dqIn fe (iterFe51Sq (n + 1) cur))
        1 [.int .w64 outPtr, .int .w64 kVal, .int .w64 19#64, .int .w64 cur.l2, .int .w64 cur.l1,
           .int .w64 cur.l3, .int .w64 cur.l0, .int .w64 cur.l4] [] (pow2kInBuf outPtr inPtr dqIn fe) := by
  intro n; induction n with
  | zero =>
    intro cur kVal _ hk; dsimp only [iterFe51Sq]; rw [iterStep_succ, iterStep_zero]
    exact pow2k_step symAddr ab tls _ _ outPtr kVal cur
      ⟨fun hne => absurd hk hne, fun _ => pow2k_blk3 symAddr ab tls outPtr inPtr dqIn fe (fe51SqStep cur)⟩
  | succ m ih =>
    intro cur kVal hlt hk; dsimp only [iterFe51Sq]; rw [iterStep_succ]
    have hne : BitVec.truncate 32 kVal ≠ 1#32 := by
      rw [hk]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    refine pow2k_step symAddr ab tls _ _ outPtr kVal cur ⟨fun _ => ?_, fun heq => absurd heq hne⟩
    have hk' : ((kVal.truncate 32 - 1#32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 (m + 1) := by
      have htz : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := by intro x; bv_solve
      have hm : BitVec.ofNat 32 (m + 1 + 1) = BitVec.ofNat 32 (m + 1) + 1#32 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [htz, hk, hm]; bv_solve
    exact ih (fe51SqStep cur) ((kVal.truncate 32 - 1#32).zeroExtend 64) (by omega) hk'

private def pow2kV4Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜∃ kVal : BitVec 64, args = [.int .w64 outPtr, .int .w64 inPtr, .int .w64 kVal] ∧
      kVal.truncate 32 = BitVec.ofNat 32 k ∧ 0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun out : Fe51 => ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗ ptsTo outPtr .full (fe51Bytes out)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

private theorem uninit40_split5 (p : BitVec 64) :
    ptsToUninit p 40 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8) := by
  prog_alloca_split p into [8, 8, 8, 8, 8]; rfl

theorem fe51_pow2k_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id)
      (CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
      (fe51Pow2kSpec outPtr inPtr dqIn fe k) := by
  have hVen : CodeAtomLoaded pow2kAtom pl ⊢ AtomVeneersLoaded pow2kAtom pl :=
    AtomSep.Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs (by decide))
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr pow2kAtom.id, calls := fun _ _ _ => False,
      callsInd := fun _ _ _ => False, callConvs := c25519Field51Pow2k_ccTable }
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (plan := Mem2RegPlan.empty) (checkMem2Reg_empty c25519Field51Pow2k_l2) rfl (Nat.le_refl _)
    (c25519Field51Pow2k_lowerSound onExit pl (CodeAtomLoaded pow2kAtom pl) envCtx (AtomSep.Entails.refl _) hVen)
    (pow2kV4Spec outPtr inPtr dqIn fe k)
    (fun rb => by
      dsimp only [fe51Pow2kSpec, pow2kV4Spec, readCallConvArgs, c25519Field51Pow2k_cc]
      rw [← AtomSep.sepConj_pure_swap]; apply AtomSep.pure_sepConj_elim_right; rintro ⟨hx8, hx0, hk, hk1, hk2, hw, _, _⟩
      subst hx8 hx0; rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_intro_right ⟨rb.x1, rfl, hk, hk1, hk2, hw⟩ (AtomSep.Entails.refl _))
    (fun _ _ => AtomSep.Entails.refl _) (fun args ab => by
      dsimp only [pow2kV4Spec]; rw [← AtomSep.sepConj_pure_swap]
      apply AtomSep.pure_sepConj_elim_right; rintro ⟨kVal, rfl, hk, hk1, hk2, hw⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hSound := iterStep_sound fe51SqStep (fun _ h => fe51SqStep_sound h) (n + 1) fe (Nat.succ_pos n) hw
      have hReach : BufReaches pow2kFn envCtx.symAddr ab 0#64
          (fun outR m' => (∃ nrs, outR = .ret [] nrs) ∧ m' = pow2kOutBuf outPtr inPtr dqIn fe (iterFe51Sq (n + 1) fe))
          0 [.int .w64 outPtr, .int .w64 inPtr, .int .w64 kVal] (initRegs Mem2RegPlan.empty) (pow2kInBuf outPtr inPtr dqIn fe) := by
        dsimp only [pow2kInBuf, fe51InitBuf, List.append]; buf_enter
        buf_load 5; · exact bufCell_read_le64 _ _ _ _ rfl
        buf_pure 2; buf_load 6; · exact bufCell_read_le64 _ _ _ _ rfl
        buf_pure 4; buf_load 7; · exact bufCell_read_le64 _ _ _ _ rfl
        buf_pure 2; buf_load 8; · exact bufCell_read_le64 _ _ _ _ (by bv_addr)
        buf_pure 2; buf_load 9; · exact bufCell_read_le64 _ _ _ _ rfl
        buf_br; exact pow2k_loop envCtx.symAddr ab 0#64 outPtr inPtr dqIn fe n fe kVal hk2 hk
      refine bufWitness_intro (F := emp) hReach ?_ ?_
      · simp only [pow2kInBuf, fe51InitBuf, List.cons_append, List.nil_append]
        dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
        rw [uninit40_split5 outPtr, ptsTo_fe51Bytes_eq inPtr]; dsimp only [fe51PtsTo, ptsToU64]; sep_perm
      · refine AtomSep.Entails.trans (Q := ptsTo outPtr .full (fe51Bytes (iterFe51Sq (n + 1) fe)) ∗ ptsTo inPtr dqIn (fe51Bytes fe)) ?_ ?_
        · simp only [pow2kOutBuf, fe51InitBuf, List.cons_append, List.nil_append]
          dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
          rw [ptsTo_fe51Bytes_eq outPtr, ptsTo_fe51Bytes_eq inPtr]; dsimp only [fe51PtsTo, ptsToU64]; sep_perm
        · sep_frame
          refine AtomSep.Entails.trans (by rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_intro_right hSound (AtomSep.Entails.refl _))
            (AtomSep.sepExists_intro _ (iterFe51Sq (n + 1) fe)))

#derive_fn_specs sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k"
  from fe51_pow2k_atom_ok as fe51_pow2k_sym_ok

/-! ## 2. `FieldElement51::pow22501` (`fe51_pow22501_atom_ok`, `fe51_pow22501_sym_ok`) -/

private abbrev pow22501Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded pow22501Atom pl ∗ CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl

private abbrev fe51CallPost (outPtr : BitVec 64) (P : Fe51 → Prop) (inPts : SepProp) : List Val → SepProp :=
  fun rets => ⌜rets = []⌝ ∗ (sepExists fun out : Fe51 => ⌜P out⌝ ∗ ptsTo outPtr .full (fe51Bytes out)) ∗ inPts

private def pow2kCalleeSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜args = [.int .w64 inPtr, .int .w64 (BitVec.ofNat 64 k), .int .w64 outPtr] ∧
      0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧ outPtr.toNat + 40 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ => fe51CallPost outPtr (fun out => Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)) (ptsTo inPtr dqIn (fe51Bytes fe))

private def mulCalleeSpec (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜args = [.int .w64 ptrA, .int .w64 ptrB, .int .w64 outPtr] ∧
      Fe51Wide a ∧ Fe51Wide b ∧ outPtr.toNat + 40 ≤ 2 ^ 64 ∧ ptrA.toNat + 40 ≤ 2 ^ 64 ∧ ptrB.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b)
  post := fun _ => fe51CallPost outPtr (fun out => Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b))
    (ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b))

private def pow22501Ext (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s => if s == 0 then pl.symAddr fe51Pow2kSym else if s == 1 then pl.symAddr fe51MulSym else pl.atomAddr pow22501Atom.id
  calls := fun s cId sp =>
    (s = 0 ∧ cId = 1 ∧ ∃ outPtr inPtr dqIn fe k, sp = pow2kCalleeSpec outPtr inPtr dqIn fe k) ∨
    (s = 1 ∧ cId = 1 ∧ ∃ outPtr ptrA ptrB dqA dqB a b, sp = mulCalleeSpec outPtr ptrA ptrB dqA dqB a b)
  callsInd := fun _ _ _ => False
  callConvs := c25519Field51Pow22501_ccTable

private def pow22501MidFn : MidFn :=
  { cc := 0, fn := c25519Field51Pow22501_l2, abPred := FrameChunksAbLayout c25519Field51Pow22501_hints.frameSize c25519Field51Pow22501_hints.chunks }
private def pow22501Prog : MidProg := MidProg.add MidProg.empty 2 pow22501MidFn

private def pow22501V4Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outPtr, .int .w64 inPtr] ∧ Fe51Wide fe ∧ outPtr.toNat + 80 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun t19 : Fe51 => sepExists fun t3 : Fe51 =>
      ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧ fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧ fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
      ptsTo outPtr .full (fe51Bytes t19) ∗ ptsTo (outPtr + 40#64) .full (fe51Bytes t3)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

private theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗ ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗ ptsToU64 (ptr + 32#64) dq fe.l4) := by
  have h128 : ∀ p (hi lo : BitVec 64), ptsToU128 p dq (hi ++ lo) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := fun p hi lo => by
    dsimp only [ptsToU128, ptsToU64]; rw [leBytes128_append64, AtomSep.ptsTo_append (by simp [AsmCore.leBytes64]), leBytes64_len]
  rw [ptsTo_fe51Bytes_eq, h128, h128, show ptr + 16#64 + 8#64 = ptr + 24#64 by bv_addr]; dsimp only [fe51PtsTo]; sep_perm

private theorem ab0_slot_bnd {base : BitVec 64} (hb : base.toNat + 768 ≤ 2 ^ 64) (off : Nat) (hoff : off + 40 ≤ 768) :
    (base + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem fe51Bytes_to_uninit (ptr : BitVec 64) (fe : Fe51) :
    ptsTo ptr .full (fe51Bytes fe) ⊢ |==> ptsToUninit ptr 40 := by
  rw [ptsTo_fe51Bytes_eq, uninit40_split5]; dsimp only [fe51PtsTo]
  exact AtomSep.bupd_sep_pair (AtomSep.ptsToU64_to_uninit _ _) (AtomSep.bupd_sep_pair (AtomSep.ptsToU64_to_uninit _ _)
    (AtomSep.bupd_sep_pair (AtomSep.ptsToU64_to_uninit _ _) (AtomSep.bupd_sep_pair (AtomSep.ptsToU64_to_uninit _ _) (AtomSep.ptsToU64_to_uninit _ _))))

private def fe51Slots : List (BitVec 64 × Fe51) → SepProp
  | [] => emp | (p, fe) :: rest => ptsTo p .full (fe51Bytes fe) ∗ fe51Slots rest
private def uninitSlots : List (BitVec 64 × Fe51) → SepProp
  | [] => emp | (p, _) :: rest => ptsToUninit p 40 ∗ uninitSlots rest
private theorem reclaim_fe51Slots : ∀ xs : List (BitVec 64 × Fe51), fe51Slots xs ⊢ |==> uninitSlots xs
  | [] => AtomSep.bupd_intro emp | (p, fe) :: rest => AtomSep.bupd_sep_pair (fe51Bytes_to_uninit p fe) (reclaim_fe51Slots rest)

private theorem reclaim_fe51_bupd {p : BitVec 64} {fe : Fe51} {R Q : SepProp} (h : (ptsToUninit p 40 ∗ R) ⊢ |==> Q) :
    (ptsTo p .full (fe51Bytes fe) ∗ R) ⊢ |==> Q :=
  AtomSep.Entails.trans (AtomSep.bupd_sep_pair (fe51Bytes_to_uninit p fe) (AtomSep.bupd_intro R))
    (AtomSep.Entails.trans (AtomSep.bupd_mono h) (AtomSep.IPM.instElimBupdBupdAtomSep Q).elim_bupd)

private theorem call_pow2k_pair {fe t a : Fe51} {k e : Nat} (e' : Nat) (he : fe51ToFp a = fpPow (fe51ToFp fe) e)
    (ht : Fe51Tight t ∧ fe51ToFp t = iterFpSq k (fe51ToFp a)) (heq : e * 2 ^ k = e') (hb : e' < 2 ^ 256) :
    Fe51Tight t ∧ fe51ToFp t = fpPow (fe51ToFp fe) e' :=
  ⟨ht.1, by rw [ht.2, he, iterFpSq_fpPow (heq ▸ hb), heq]⟩

private theorem call_mul_pair {fe t a b : Fe51} {e1 e2 : Nat} (e' : Nat)
    (he1 : fe51ToFp a = fpPow (fe51ToFp fe) e1) (he2 : fe51ToFp b = fpPow (fe51ToFp fe) e2)
    (ht : Fe51Tight t ∧ fe51ToFp t = fpMul (fe51ToFp a) (fe51ToFp b)) (heq : e1 + e2 = e') (hb : e' < 2 ^ 256) :
    Fe51Tight t ∧ fe51ToFp t = fpPow (fe51ToFp fe) e' :=
  ⟨ht.1, by rw [ht.2, he1, he2, fpMul_fpPow_add (heq ▸ hb), heq]⟩

private def pow22501CalleeCc : CallConv Arm64Loc :=
  { argLocs := [.x0, .x1, .x8], retLocs := [], preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [.int .w64, .int .w64, .int .w64], retTys := [], stackAlign := 16, callerReturnSlot := false }
private def pow22501StackOf (s : SymId) : Nat := if s == 0 then 96 else if s == 1 then 224 else 1040

private theorem pow22501_ext_sound (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_mul : pl.symAddr fe51MulSym = pl.atomAddr mulAtom.id)
    (hsym_pow2k : pl.symAddr fe51Pow2kSym = pl.atomAddr pow2kAtom.id) :
    ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
      (pow22501Ext pl).calls s cId sp → (pow22501Ext pl).callConvs.lookup cId = some c →
      callConvToCallSig? c (pow22501StackOf s) .sysv = some sig →
      pow22501Ctx pl ⊢ FnSpecAt onExit ((pow22501Ext pl).symAddr s) (V4CallSpec.toCallSpec sig sp) := by
  intro s cId c sig sp hCall hLookup hSig
  have hCc : ∀ (h : c25519Field51Pow22501_ccTable.lookup 1 = some c), c = pow22501CalleeCc := fun h =>
    Option.some.inj (by simpa [c25519Field51Pow22501_ccTable, c25519Field51Pow22501_ccEntries, pow22501CalleeCc] using h : some pow22501CalleeCc = some c).symm
  have hArgs3 : ∀ {a b c x y z : BitVec 64},
      [Val.int .w64 a, Val.int .w64 b, Val.int .w64 c] = [Val.int .w64 x, Val.int .w64 y, Val.int .w64 z] →
      a = x ∧ b = y ∧ c = z := by
    intro _ _ _ _ _ _ h; injection h with h1 h; injection h with h2 h; injection h with h3 _
    exact ⟨by injection h1, by injection h2, by injection h3⟩
  rcases hCall with ⟨rfl, rfl, outPtr, inPtr, dqIn, fe, k, rfl⟩ | ⟨rfl, rfl, outPtr, ptrA, ptrB, dqA, dqB, a, b, rfl⟩
  · dsimp only [pow22501Ext, pow22501StackOf] at hLookup hSig ⊢; rw [hsym_pow2k]; obtain rfl := hCc hLookup
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun _ _ => by
        dsimp only [pow2kCalleeSpec, fe51CallPost, fe51Pow2kSpec, readCallConvRets, pow22501CalleeCc]
        rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_intro_right rfl (AtomSep.Entails.refl _))
      ((fe51_pow2k_atom_ok onExit pl outPtr inPtr dqIn fe k).mono_ctx (ctx' := pow22501Ctx pl) (by dsimp only [pow22501Ctx]; sep_cancel))
    dsimp only [pow2kCalleeSpec, fe51Pow2kSpec, readCallConvArgs, pow22501CalleeCc]
    rw [← AtomSep.sepConj_pure_swap]; apply AtomSep.pure_sepConj_elim_right; rintro ⟨hArgs, hk1, hk2, hw, ho, hi⟩
    obtain ⟨hx0, (hx1 : rb.x1 = BitVec.ofNat 64 k), hx8⟩ := hArgs3 hArgs
    rw [← AtomSep.sepConj_pure_swap]
    exact AtomSep.pure_sepConj_intro_right ⟨hx8, hx0, by rw [hx1, BitVec.truncate_eq_setWidth]; bv_solve, hk1, hk2, hw, ho, hi⟩ (AtomSep.Entails.refl _)
  · dsimp only [pow22501Ext, pow22501StackOf] at hLookup hSig ⊢; rw [hsym_mul]; obtain rfl := hCc hLookup
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun _ _ => by
        dsimp only [mulCalleeSpec, fe51CallPost, fe51MulSpec, readCallConvRets, pow22501CalleeCc]
        rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_intro_right rfl (AtomSep.Entails.refl _))
      ((fe51_mul_atom_ok onExit pl outPtr ptrA ptrB dqA dqB a b).mono_ctx (ctx' := pow22501Ctx pl) (by dsimp only [pow22501Ctx]; sep_cancel))
    dsimp only [mulCalleeSpec, fe51MulSpec, readCallConvArgs, pow22501CalleeCc]
    rw [← AtomSep.sepConj_pure_swap]; apply AtomSep.pure_sepConj_elim_right; rintro ⟨hArgs, ha, hb, ho, hpa, hpb⟩
    obtain ⟨hx0, hx1, hx8⟩ := hArgs3 hArgs
    rw [← AtomSep.sepConj_pure_swap]
    exact AtomSep.pure_sepConj_intro_right ⟨hx8, hx0, hx1, ha, hb, ho, hpa, hpb⟩ (AtomSep.Entails.refl _)

private theorem pow22501_linked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven : ∀ off ∈ pow22501CallOffsets, pl.veneerAt pow22501Atom.id off = none)
    (hsym_mul : pl.symAddr fe51MulSym = pl.atomAddr mulAtom.id)
    (hsym_pow2k : pl.symAddr fe51Pow2kSym = pl.atomAddr pow2kAtom.id) :
    Arm64ProgLinked onExit (pow22501Ctx pl) pow22501Prog (pow22501Ext pl) pow22501StackOf .sysv := by
  have hVen : pow22501Ctx pl ⊢ AtomVeneersLoaded pow22501Atom pl :=
    AtomSep.Entails.trans (by dsimp only [pow22501Ctx]; sep_cancel) (atomVeneersLoaded_of_relocs fun r hr _ => hven r.offset (by revert r hr; decide))
  refine arm64ProgLinked_add (arm64ProgLinked_empty (pow22501_ext_sound onExit pl hsym_mul hsym_pow2k))
    (cc := c25519Field51Pow22501_cc) rfl fun envCtx _ _ _ hCalls =>
    c25519Field51Pow22501_lowerSoundWith onExit pl (pow22501Ctx pl) envCtx 224
      (fun d => if d.sym == 0 then 96 else 224) (by dsimp only [pow22501Ctx]; sep_cancel) hVen (by decide) fun desc calleeCc sig spec hMem hLk hSig hCall => ?_
  simp only [c25519Field51Pow22501_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · exact ⟨rfl, by simpa [pow22501Ext, fe51Pow2kSym, LinkPlacement.resolveTarget] using hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩
  · exact ⟨rfl, by simpa [pow22501Ext, fe51MulSym, LinkPlacement.resolveTarget] using hCalls 1 1 calleeCc sig spec hLk hSig hCall⟩

private theorem elim_fe51_post {R inPts : SepProp} {Q : List Val → SepProp} {outPtr : BitVec 64} {P : Fe51 → Prop}
    (h : ∀ out : Fe51, P out → (ptsTo outPtr .full (fe51Bytes out) ∗ inPts ∗ R) ⊢ Q []) :
    ∀ rets, (fe51CallPost outPtr P inPts rets ∗ R) ⊢ Q rets := by
  intro rets; dsimp only [fe51CallPost]
  rw [AtomSep.sepConj_assoc, ← AtomSep.sepConj_pure_swap]; apply AtomSep.pure_sepConj_elim_right; rintro rfl
  rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro out
  rw [AtomSep.sepConj_assoc, ← AtomSep.sepConj_pure_swap]; apply AtomSep.pure_sepConj_elim_right; intro hout
  exact AtomSep.Entails.trans (by sep_perm) (h out hout)

local macro "step_p2k " pl:term "," out:term "," inp:term "," dq:term "," val:term "," k:term ","
    e':term "," t:ident "," hp:ident "," he:term "," hw:term "," ho:term "," hi:term : tactic =>
  `(tactic| (
    try prog_steps
    prog_ext_call! (Or.inl ⟨rfl, rfl, $out, $inp, $dq, $val, $k, rfl⟩ :
      (pow22501Ext $pl).calls 0 1 (pow2kCalleeSpec $out $inp $dq $val $k))
    · refine ⟨?_, by decide, by decide, $hw, $ho, $hi⟩
      simp only [List.cons.injEq, Val.int.injEq, true_and, and_true]
      try first | bv_addr | exact ⟨by first | rfl | bv_addr, by first | rfl | bv_addr⟩
    refine elim_fe51_post fun $t htmp => ?_; dsimp only [List.reverse_nil, List.nil_append]
    have $hp := call_pow2k_pair $e' $he htmp (by decide) (by decide); clear htmp))

local macro "step_mul " pl:term "," out:term "," pa:term "," pb:term "," dqa:term "," dqb:term ","
    va:term "," vb:term "," e':term "," t:ident "," hp:ident "," he1:term "," he2:term ","
    hwa:term "," hwb:term "," ho:term "," ha:term "," hb:term : tactic =>
  `(tactic| (
    prog_steps
    prog_ext_call! (Or.inr ⟨rfl, rfl, $out, $pa, $pb, $dqa, $dqb, $va, $vb, rfl⟩ :
      (pow22501Ext $pl).calls 1 1 (mulCalleeSpec $out $pa $pb $dqa $dqb $va $vb))
    · refine ⟨?_, $hwa, $hwb, $ho, $ha, $hb⟩
      simp only [List.cons.injEq, Val.int.injEq, true_and, and_true]
      try first | bv_addr | exact ⟨by first | rfl | bv_addr, by first | rfl | bv_addr⟩ |
        exact ⟨by first | rfl | bv_addr, by first | rfl | bv_addr, by first | rfl | bv_addr⟩
    refine elim_fe51_post fun $t htmp => ?_; dsimp only [List.reverse_nil, List.nil_append]
    have $hp := call_mul_pair $e' $he1 $he2 htmp (by decide) (by decide); clear htmp))

private theorem pow22501_wpProgCall (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (args : List Val) :
    (pow22501V4Spec outPtr inPtr dqIn fe).pre args ⊢
      wpProgCall arm64V4Arch .erased pow22501Prog (pow22501Ext pl) { tlsBase := 0#64 }
        (fun o _ => onExit o) 2 0 args
        (fun rets => (pow22501V4Spec outPtr inPtr dqIn fe).post args rets) := by
  dsimp only [pow22501V4Spec]; rw [← AtomSep.sepConj_pure_swap]
  apply AtomSep.pure_sepConj_elim_right; rintro ⟨rfl, hFeWide, hOutBnd, hInBnd⟩
  have hOut40 : outPtr.toNat + 40 ≤ 2 ^ 64 := by omega
  have hFe0 : fe51ToFp fe = fpPow (fe51ToFp fe) 1 := by rw [fpPow_eq_pow_mod _ _ (by decide), Nat.pow_one, fe51ToFp_mod_p]
  refine wpProgCall_enter (A := arm64V4Arch) (mf := pow22501MidFn) rfl rfl fun ab _ => ?_
  change ((ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe)) ∗ (⌜(ab 0).toNat + 768 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 768 ∗ emp)) ⊢ _
  rw [show ((ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe)) ∗ (⌜(ab 0).toNat + 768 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 768 ∗ emp)) =
      ((ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe) ∗ ptsToUninit (ab 0) 768) ∗ ⌜(ab 0).toNat + 768 ≤ 2 ^ 64⌝) by sep_perm]
  apply AtomSep.pure_sepConj_elim_right; intro hAbBnd
  prog_alloca_split (ab 0) into [8, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
  prog_alloca_split outPtr into [40, 16, 16, 8]
  dsimp only [pow22501MidFn, c25519Field51Pow22501_l2]; prog_enter
  let hSlot : ∀ off : Nat, off + 40 ≤ 768 → (ab 0 + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := ab0_slot_bnd hAbBnd
  -- Block 0 (calls 1..14)
  step_p2k pl, (ab 0 + 8#64),   inPtr,          dqIn,  fe,  1,   2,                        t0,  hp0,  hFe0,   hFeWide,                 hSlot 8   (by decide), hInBnd
  step_p2k pl, (ab 0 + 728#64), (ab 0 + 8#64),  .full, t0,  1,   4,                        t1,  hp1,  hp0.2,  fe51Tight_to_wide hp0.1, hSlot 728 (by decide), hSlot 8   (by decide)
  step_p2k pl, (ab 0 + 48#64),  (ab 0 + 728#64),.full, t1,  1,   8,                        t2,  hp2,  hp1.2,  fe51Tight_to_wide hp1.1, hSlot 48  (by decide), hSlot 728 (by decide)
  step_mul pl, (ab 0 + 88#64),  inPtr,          (ab 0 + 48#64),  dqIn,  .full, fe,  t2,  9,                        t3a, hp3a, hFe0,   hp2.2,  hFeWide,                  fe51Tight_to_wide hp2.1,  hSlot 88  (by decide), hInBnd,                hSlot 48  (by decide)
  step_mul pl, (ab 0 + 128#64), (ab 0 + 8#64),  (ab 0 + 88#64),  .full, .full, t0,  t3a, 11,                       t3,  hp3,  hp0.2,  hp3a.2, fe51Tight_to_wide hp0.1,  fe51Tight_to_wide hp3a.1, hSlot 128 (by decide), hSlot 8   (by decide), hSlot 88  (by decide)
  step_p2k pl, (ab 0 + 168#64), (ab 0 + 128#64),.full, t3,  1,   22,                       t4,  hp4,  hp3.2,  fe51Tight_to_wide hp3.1, hSlot 168 (by decide), hSlot 128 (by decide)
  step_mul pl, (ab 0 + 208#64), (ab 0 + 88#64), (ab 0 + 168#64), .full, .full, t3a, t4,  (2 ^ 5 - 1),              t5,  hp5,  hp3a.2, hp4.2,  fe51Tight_to_wide hp3a.1, fe51Tight_to_wide hp4.1,  hSlot 208 (by decide), hSlot 88  (by decide), hSlot 168 (by decide)
  step_p2k pl, (ab 0 + 248#64), (ab 0 + 208#64),.full, t5,  5,   ((2 ^ 5 - 1) * 2 ^ 5),    t6,  hp6,  hp5.2,  fe51Tight_to_wide hp5.1, hSlot 248 (by decide), hSlot 208 (by decide)
  step_mul pl, (ab 0 + 288#64), (ab 0 + 248#64),(ab 0 + 208#64), .full, .full, t6,  t5,  (2 ^ 10 - 1),             t7,  hp7,  hp6.2,  hp5.2,  fe51Tight_to_wide hp6.1,  fe51Tight_to_wide hp5.1,  hSlot 288 (by decide), hSlot 248 (by decide), hSlot 208 (by decide)
  step_p2k pl, (ab 0 + 328#64), (ab 0 + 288#64),.full, t7,  10,  ((2 ^ 10 - 1) * 2 ^ 10),  t8,  hp8,  hp7.2,  fe51Tight_to_wide hp7.1, hSlot 328 (by decide), hSlot 288 (by decide)
  step_mul pl, (ab 0 + 368#64), (ab 0 + 328#64),(ab 0 + 288#64), .full, .full, t8,  t7,  (2 ^ 20 - 1),             t9,  hp9,  hp8.2,  hp7.2,  fe51Tight_to_wide hp8.1,  fe51Tight_to_wide hp7.1,  hSlot 368 (by decide), hSlot 328 (by decide), hSlot 288 (by decide)
  step_p2k pl, (ab 0 + 408#64), (ab 0 + 368#64),.full, t9,  20,  ((2 ^ 20 - 1) * 2 ^ 20),  t10, hp10, hp9.2,  fe51Tight_to_wide hp9.1, hSlot 408 (by decide), hSlot 368 (by decide)
  step_mul pl, (ab 0 + 448#64), (ab 0 + 408#64),(ab 0 + 368#64), .full, .full, t10, t9,  (2 ^ 40 - 1),             t11, hp11, hp10.2, hp9.2,  fe51Tight_to_wide hp10.1, fe51Tight_to_wide hp9.1,  hSlot 448 (by decide), hSlot 408 (by decide), hSlot 368 (by decide)
  step_p2k pl, (ab 0 + 488#64), (ab 0 + 448#64),.full, t11, 10,  ((2 ^ 40 - 1) * 2 ^ 10),  t12, hp12, hp11.2, fe51Tight_to_wide hp11.1, hSlot 488 (by decide), hSlot 448 (by decide)
  -- Block 1 (calls 15..21)
  step_mul pl, (ab 0 + 528#64), (ab 0 + 488#64),(ab 0 + 288#64), .full, .full, t12, t7,  (2 ^ 50 - 1),             t13, hp13, hp12.2, hp7.2,  fe51Tight_to_wide hp12.1, fe51Tight_to_wide hp7.1,  hSlot 528 (by decide), hSlot 488 (by decide), hSlot 288 (by decide)
  step_p2k pl, (ab 0 + 568#64), (ab 0 + 528#64),.full, t13, 50,  ((2 ^ 50 - 1) * 2 ^ 50),  t14, hp14, hp13.2, fe51Tight_to_wide hp13.1, hSlot 568 (by decide), hSlot 528 (by decide)
  step_mul pl, (ab 0 + 608#64), (ab 0 + 568#64),(ab 0 + 528#64), .full, .full, t14, t13, (2 ^ 100 - 1),            t15, hp15, hp14.2, hp13.2, fe51Tight_to_wide hp14.1, fe51Tight_to_wide hp13.1, hSlot 608 (by decide), hSlot 568 (by decide), hSlot 528 (by decide)
  step_p2k pl, (ab 0 + 648#64), (ab 0 + 608#64),.full, t15, 100, ((2 ^ 100 - 1) * 2 ^ 100), t16, hp16, hp15.2, fe51Tight_to_wide hp15.1, hSlot 648 (by decide), hSlot 608 (by decide)
  step_mul pl, (ab 0 + 688#64), (ab 0 + 648#64),(ab 0 + 608#64), .full, .full, t16, t15, (2 ^ 200 - 1),            t17, hp17, hp16.2, hp15.2, fe51Tight_to_wide hp16.1, fe51Tight_to_wide hp15.1, hSlot 688 (by decide), hSlot 648 (by decide), hSlot 608 (by decide)
  -- Reclaim s18 (ab 0 + 728) before Call 20 overwrites it
  prog_steps
  refine AtomSep.Entails.trans ?_
    (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 728#64) .full (fe51Bytes t1) ∗ _) ?_
  refine reclaim_fe51_bupd (AtomSep.Entails.trans ?_ (AtomSep.bupd_intro _))
  step_p2k pl, (ab 0 + 728#64), (ab 0 + 688#64),.full, t17, 50,  ((2 ^ 200 - 1) * 2 ^ 50), t18, hp18, hp17.2, fe51Tight_to_wide hp17.1, hSlot 728 (by decide), hSlot 688 (by decide)
  step_mul pl, outPtr,          (ab 0 + 728#64),(ab 0 + 528#64), .full, .full, t18, t13, (2 ^ 250 - 1),            t19, hp19, hp18.2, hp13.2, fe51Tight_to_wide hp18.1, fe51Tight_to_wide hp13.1, hOut40,                hSlot 728 (by decide), hSlot 528 (by decide)
  -- Copy t3 from ab 0 + 128 to outPtr + 40, fold, reclaim all 19 stack slots, and pack postcondition
  rw [fe51Bytes_ptsToU128_eq (ab 0 + 128#64) .full t3, show (ab 0 + 128#64) + 32#64 = ab 0 + 160#64 by bv_addr]
  prog_steps
  change _ ⊢ |==> ((⌜(ab 0).toNat + 768 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 768 ∗ emp) ∗ _)
  have hS3Fold : (ptsToU128 (ab 0 + 128#64) .full (t3.l1 ++ t3.l0) ∗ ptsToU128 ((ab 0 + 128#64) + 16#64) .full (t3.l3 ++ t3.l2) ∗
      ptsToU64 (ab 0 + 160#64) .full t3.l4) = ptsTo (ab 0 + 128#64) .full (fe51Bytes t3) := by
    rw [show ab 0 + 160#64 = (ab 0 + 128#64) + 32#64 by bv_addr, ← fe51Bytes_ptsToU128_eq]
  have hOutT3 : (ptsToU128 (outPtr + 40#64) .full (t3.l1 ++ t3.l0) ∗ ptsToU128 (outPtr + 56#64) .full (t3.l3 ++ t3.l2) ∗
      ptsToU64 (outPtr + 72#64) .full t3.l4) = ptsTo (outPtr + 40#64) .full (fe51Bytes t3) := by
    rw [fe51Bytes_ptsToU128_eq (outPtr + 40#64) .full t3, show (outPtr + 40#64) + 16#64 = outPtr + 56#64 by bv_addr,
      show (outPtr + 40#64) + 32#64 = outPtr + 72#64 by bv_addr]
  let slots : List (BitVec 64 × Fe51) :=
    [(ab 0 + 8#64, t0), (ab 0 + 48#64, t2), (ab 0 + 88#64, t3a), (ab 0 + 128#64, t3), (ab 0 + 168#64, t4),
     (ab 0 + 208#64, t5), (ab 0 + 248#64, t6), (ab 0 + 288#64, t7), (ab 0 + 328#64, t8), (ab 0 + 368#64, t9),
     (ab 0 + 408#64, t10), (ab 0 + 448#64, t11), (ab 0 + 488#64, t12), (ab 0 + 528#64, t13), (ab 0 + 568#64, t14),
     (ab 0 + 608#64, t15), (ab 0 + 648#64, t16), (ab 0 + 688#64, t17), (ab 0 + 728#64, t18)]
  have hRejoin : (ptsToUninit (ab 0) 8 ∗ uninitSlots slots) = ptsToUninit (ab 0) 768 := by
    symm; prog_alloca_split (ab 0) into [8, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40]
    dsimp only [uninitSlots, slots]; sep_perm
  let postOut : SepProp := sepExists fun t19' => sepExists fun t3' =>
    ⌜Fe51Tight t19' ∧ Fe51Tight t3' ∧ fe51ToFp t19' = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧ fe51ToFp t3' = fpPow (fe51ToFp fe) 11⌝ ∗
    ptsTo outPtr .full (fe51Bytes t19') ∗ ptsTo (outPtr + 40#64) .full (fe51Bytes t3')
  refine AtomSep.Entails.trans (Q := fe51Slots slots ∗ (ptsToUninit (ab 0) 8 ∗ ptsTo outPtr .full (fe51Bytes t19) ∗
      ptsTo (outPtr + 40#64) .full (fe51Bytes t3) ∗ ptsTo inPtr dqIn (fe51Bytes fe)))
    (by dsimp only [fe51Slots, slots]; rw [← hS3Fold, ← hOutT3]; sep_perm) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_sep_pair (reclaim_fe51Slots slots) (AtomSep.bupd_intro _)) (AtomSep.bupd_mono ?_)
  rw [← hRejoin]
  change _ ⊢ ((⌜(ab 0).toNat + 768 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 8 ∗ uninitSlots slots) ∗ emp) ∗ postOut ∗ ptsTo inPtr dqIn (fe51Bytes fe))
  rw [show ((⌜(ab 0).toNat + 768 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 8 ∗ uninitSlots slots) ∗ emp) ∗ postOut ∗ ptsTo inPtr dqIn (fe51Bytes fe)) =
      ((uninitSlots slots ∗ ptsToUninit (ab 0) 8 ∗ postOut ∗ ptsTo inPtr dqIn (fe51Bytes fe)) ∗ ⌜(ab 0).toNat + 768 ≤ 2 ^ 64⌝) by sep_perm]
  apply AtomSep.pure_sepConj_intro_right hAbBnd; sep_frame
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ t19)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ t3)
  rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_intro_right ⟨hp19.1, hp3.1, hp19.2, hp3.2⟩ (AtomSep.Entails.refl _)

theorem fe51_pow22501_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51)
    (hven : ∀ off ∈ pow22501CallOffsets, pl.veneerAt
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id off = none)
    (hsym_mul : pl.symAddr fe51MulSym = pl.atomAddr
      rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
    (hsym_pow2k : pl.symAddr fe51Pow2kSym = pl.atomAddr
      rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
      (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
      (fe51Pow22501Spec outPtr inPtr dqIn fe) := by
  have hSig : callConvToCallSig? c25519Field51Pow22501_cc (pow22501StackOf 2) .sysv = some (CallSig.c 2 0 1040 .sysv) := rfl
  have hOk := abiCallOk_of_wpProgCall (pow22501_linked onExit pl hven hsym_mul hsym_pow2k) (ccId := 0)
    (cc := c25519Field51Pow22501_cc) (sym := 2) (sig := CallSig.c 2 0 1040 .sysv)
    (spec := pow22501V4Spec outPtr inPtr dqIn fe) rfl hSig (pow22501_wpProgCall onExit pl outPtr inPtr dqIn fe)
  refine AbiCallOk.conseq (spec := (V4CallSpec.toCallSpec (CallSig.c 2 0 1040 .sysv) (pow22501V4Spec outPtr inPtr dqIn fe)).toAbiSpec)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => AtomSep.Entails.refl _) hOk
  dsimp only [fe51Pow22501Spec, V4CallSpec.toCallSpec, CallSpec.toAbiSpec, CallSig.c, CallSig.readArgs, pow22501V4Spec]
  rw [← AtomSep.sepConj_pure_swap]; apply AtomSep.pure_sepConj_elim_right; rintro ⟨hx0, hx1, hw, ho, hi⟩
  subst hx0 hx1; rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_intro_right ⟨rfl, hw, ho, hi⟩ (AtomSep.Entails.refl _)

#derive_fn_specs sym "_RNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501"
  from fe51_pow22501_atom_ok as fe51_pow22501_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow
