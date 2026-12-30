/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpRoundTail
import VerifiedLibraries.Musl.Proofs.Pure.SnprintfDecimal
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEmitBase

/-!
# `%e`/`%E` Body Emission (`bFloatEmitE = 349 .. b371`) (`Snprintf.ZigFmtFpEmitE`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AsmCore Arm64.Process AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Pure.FmtFp

/-! ### Section 6: Part 3 — `%e`/`%E` Body Emit (`bFloatEmitE = 349 .. b371` → `bFloatEmitEnd = 374`) -/

private theorem bigBufOwn_read_e_head (bigBase : BitVec 64)
    (rIdx aIdx zIdx zPad : Nat) (limbs : List (BitVec 32))
    (haLt : aIdx < 1844) (hAZ : aIdx ≤ zIdx) (hLen : limbs.length = zIdx - aIdx) :
    BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (limbs.headD 0#32) ∗
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (limbs.headD 0#32) -∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) := by
  cases limbs with
  | nil =>
    have hzEq : zIdx = aIdx := by simp at hLen; omega
    rw [hzEq]
    cases zPad with
    | zero =>
      simpa using bigBufOwn_read_zero_at_empty bigBase rIdx aIdx haLt
    | succ zp =>
      have hk : 0 < ([] ++ List.replicate (zp + 1) 0#32).length := by simp
      have hF := bigBufOwn_focus_limb bigBase rIdx aIdx (aIdx + (zp + 1))
        ([] ++ List.replicate (zp + 1) 0#32) 0 hk
      have hElem : (([] ++ List.replicate (zp + 1) 0#32)[0]'hk) = 0#32 := by simp
      have hSet : ([] ++ List.replicate (zp + 1) 0#32).set 0 0#32 = [] ++ List.replicate (zp + 1) 0#32 := by
        simp
      refine Entails.trans hF ?_
      rw [Nat.add_zero, hElem]
      exact sepConj_mono (Entails.refl _) (Entails.trans (sepForall_elim _ 0#32) (by rw [hSet]; exact Entails.refl _))
  | cons l0 rest =>
    have hk : 0 < ((l0 :: rest) ++ List.replicate zPad 0#32).length := by simp
    have hF := bigBufOwn_focus_limb bigBase rIdx aIdx (zIdx + zPad)
      ((l0 :: rest) ++ List.replicate zPad 0#32) 0 hk
    have hElem : (((l0 :: rest) ++ List.replicate zPad 0#32)[0]'hk) = l0 := by simp
    have hSet : ((l0 :: rest) ++ List.replicate zPad 0#32).set 0 l0 =
        (l0 :: rest) ++ List.replicate zPad 0#32 := by simp
    refine Entails.trans hF ?_
    rw [Nat.add_zero, hElem]
    exact sepConj_mono (Entails.refl _) (Entails.trans (sepForall_elim _ l0) (by rw [hSet]; exact Entails.refl _))

private theorem coreFpWpBlk_bupd_349
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    (|==> CoreFpWpBlk onExit symAddr sc vc ab post 349 args) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 349 args := by
  haveI : BlockAbsorbsBupd zigPrintfCore_l2 349 false := ⟨by decide⟩
  exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpBlockTermProg ..)

private theorem coreFpWpBlk_bupd_370
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    (|==> CoreFpWpBlk onExit symAddr sc vc ab post 370 args) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 370 args := by
  haveI : BlockAbsorbsBupd zigPrintfCore_l2 370 false := ⟨by decide⟩
  exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpBlockTermProg ..)

private theorem fmtFpBodyE_emitRest_zero (ls : List (BitVec 32)) :
    fmtFpBodyE.emitRest 0 ls = [] := by
  cases ls <;> simp [fmtFpBodyE.emitRest]

private theorem bv32_bit31_zero_of_lt {x : BitVec 64} {n : Nat}
    (hT : BitVec.truncate 32 x = BitVec.ofNat 32 n) (hLt : n < 2 ^ 31) :
    (x &&& 2147483648#64) = 0#64 := by
  have hmod : x.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat hT
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hi31 : i = 31
  · subst hi31
    have hbit : x.getLsbD 31 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      have htb : x.toNat.testBit 31 = (x.toNat % 2 ^ 32).testBit 31 := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [htb, hmod, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : n / 2 ^ 31 = 0 := by omega
      simp [hdiv]
    rw [hbit, Bool.false_and]
  · have hmask : (2147483648#64 : BitVec 64).getLsbD i = false := by
      rw [show (2147483648#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 31) from rfl, BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm hi31)
    rw [hmask, Bool.and_false]

private theorem bv32_sub_bit31_eq_zero_iff (a b : Nat) (ha : a < 2 ^ 31) (hb : b ≤ 9) :
    ((BitVec.zeroExtend 64 (BitVec.ofNat 32 a - BitVec.ofNat 32 b) &&& 2147483648#64) == 0#64) =
      decide (b ≤ a) := by
  by_cases hba : b ≤ a
  · have hSub : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    have hz : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a - BitVec.ofNat 32 b) &&& 2147483648#64) = 0#64 :=
      bv32_bit31_zero_of_lt (by rw [bv32_trunc_zext64, hSub]) (by omega)
    simp [hba, hz]
  · have hBit31 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a - BitVec.ofNat 32 b) &&& 2147483648#64).getLsbD 31 = true := by
      rw [BitVec.getLsbD_and]
      have hm : (2147483648#64 : BitVec 64).getLsbD 31 = true := by decide
      rw [hm, Bool.and_true, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
        BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hv : (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 = 2 ^ 32 - (b - a) := by omega
      rw [hv, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (2 ^ 32 - (b - a)) / 2 ^ 31 = 1 := by omega
      simp [hdiv]
    have hNe : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a - BitVec.ofNat 32 b) &&& 2147483648#64) ≠ 0#64 := by
      intro h; have := congrArg (fun v => v.getLsbD 31) h; rw [hBit31] at this; exact Bool.noConfusion this
    simp [hba, hNe]

/-- Inline `fmt_u` loop (`b353` → `b354` → `b356`) for `%e`/`%E` limbs. -/
private theorem b353_fmt_u_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x27 x29 x28 x20 x22 x26 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} :
    ∀ (n : Nat) (accBuf : List (BitVec 8)),
      0 < n → n < BASE → (fmtDecDigitsRaw n).length + accBuf.length ≤ 9 →
      (ptsToUninit (ab 0 + 427#64) (9 - ((fmtDecDigitsRaw n).length + accBuf.length)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - ((fmtDecDigitsRaw n).length + accBuf.length))) .full
         (fmtDecDigitsRaw n ++ accBuf) ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 356
         [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 x27,
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 x28, Val.int .w64 x20,
          Val.int .w64 x22, Val.int .w64 coreMagic10, Val.int .w64 x26,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ((fmtDecDigitsRaw n).length + accBuf.length)))]) →
      (ptsToUninit (ab 0 + 427#64) (9 - accBuf.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBuf.length)) .full accBuf ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 353
         [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 x27,
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 (BitVec.ofNat 64 n),
          Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22, Val.int .w64 10#64,
          Val.int .w64 coreMagic10, Val.int .w64 x26,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - accBuf.length))]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro accBuf hnPos hnLt hRoom hCont
    have hn20 : n < 10 ^ 20 := by dsimp [BASE] at hnLt; omega
    have hRawStep := fmtDecDigitsRaw_pos_step hnPos hn20
    have hLenPos : 1 ≤ (fmtDecDigitsRaw n).length := by
      rw [hRawStep]; simp
    have hCarve : ptsToUninit (ab 0 + 427#64) (9 - accBuf.length) ⊢
        ptsToUninit (ab 0 + 427#64) (9 - (accBuf.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1))) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) (9 - (accBuf.length + 1))
      rw [show 9 - (accBuf.length + 1) + 1 = 9 - accBuf.length by omega,
          bv64_add_ofNat_eq (ab 0) 427 (9 - (accBuf.length + 1)),
          show 427 + (9 - (accBuf.length + 1)) = 436 - (accBuf.length + 1) by omega] at h1
      exact h1
    have hAddrSub : (ab 0 + BitVec.ofNat 64 (436 - accBuf.length)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1)) := by
      rw [bv64_add_sub1 (ab 0) (436 - accBuf.length) (by omega),
          show 436 - accBuf.length - 1 = 436 - (accBuf.length + 1) by omega]
    have hDiv := umulh_coreMagic10_shr3 (n := n) (by dsimp [BASE] at hnLt; omega)
    have hDig := bv32_rem10_or48_trunc8 (n := n) (by dsimp [BASE] at hnLt; omega)
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hAddrSub] at *
    have hPre := ptsTo_prepend_byte (ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1)))
      (BitVec.ofNat 8 (48 + n % 10)) accBuf
    have hAddrAdd1 : ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1)) + 1#64 =
        ab 0 + BitVec.ofNat 64 (436 - accBuf.length) := by
      rw [bv64_add_ofNat_eq (ab 0) (436 - (accBuf.length + 1)) 1,
          show 436 - (accBuf.length + 1) + 1 = 436 - accBuf.length by omega]
    rw [hAddrAdd1] at hPre
    rw [hDiv, hDig]
    have hUge : (10#64).ule (BitVec.ofNat 64 n) = decide (10 ≤ n) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat]
      have hm : n % 2 ^ 64 = n := by dsimp [BASE] at hnLt; omega
      rw [hm]
    rw [hUge]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBuf.length)) .full accBuf) ∗
        (ptsToUninit (ab 0 + 427#64) (9 - (accBuf.length + 1)) ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPre (Entails.refl _)) ?_
    by_cases hge10 : 10 ≤ n
    · simp only [hge10, decide_true, ↓reduceIte]
      have hqPos : 0 < n / 10 := by omega
      have hqLt : n / 10 < n := Nat.div_lt_self hnPos (by decide)
      have hqBase : n / 10 < BASE := Nat.lt_trans hqLt hnLt
      have hLenEq : (fmtDecDigitsRaw (n / 10)).length + (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length =
          (fmtDecDigitsRaw n).length + accBuf.length := by
        rw [hRawStep]; simp; omega
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) (9 - (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (436 - (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length)) .full
            (BitVec.ofNat 8 (48 + n % 10) :: accBuf) ∗ F) ?_
      refine ih (n / 10) hqLt (BitVec.ofNat 8 (48 + n % 10) :: accBuf) hqPos hqBase (by omega) ?_
      rw [hLenEq]
      have hApp : fmtDecDigitsRaw (n / 10) ++ BitVec.ofNat 8 (48 + n % 10) :: accBuf =
          fmtDecDigitsRaw n ++ accBuf := by rw [hRawStep]; simp
      rw [hApp]; exact hCont
    · simp only [hge10, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hRawEq : fmtDecDigitsRaw n = [BitVec.ofNat 8 (48 + n % 10)] := by
        rw [hRawStep, show n / 10 = 0 by omega, fmtDecDigitsRaw_zero, List.nil_append]
      have hLen1 : (fmtDecDigitsRaw n).length + accBuf.length = accBuf.length + 1 := by
        rw [hRawEq]; simp; omega
      rw [hLen1] at hCont
      have hApp : fmtDecDigitsRaw n ++ accBuf = BitVec.ofNat 8 (48 + n % 10) :: accBuf := by
        rw [hRawEq]; rfl
      rw [hApp] at hCont
      exact Entails.trans (by sep_perm) hCont

/-- Zero-pad loop (`b359` → `b360` → `b366`) for `%e`/`%E` non-leading limbs. -/
private theorem b359_zero_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x27 x29 x28 x20 x22 x12 x26 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64) :
    ∀ (k : Nat) (accBuf : List (BitVec 8)),
      k + accBuf.length = 9 → 1 ≤ k →
      (ptsTo (ab 0 + 427#64) .full (List.replicate k 0x30#8 ++ accBuf) ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 366
         [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 x27,
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 x28, Val.int .w64 x20,
          Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64), Val.int .w64 x12,
          Val.int .w64 x26, Val.int .w64 (ab 0 + 427#64)]) →
      (ptsToUninit (ab 0 + 427#64) k ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full accBuf ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 359
         [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 x27,
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 0x30#64, Val.int .w64 x28,
          Val.int .w64 x20, Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
          Val.int .w64 x12, Val.int .w64 x26, Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 + k))]) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k' ih =>
    intro accBuf hSum _ hCont
    have hCarve := uninit_carve_last_byte (ab 0 + 427#64) k'
    rw [bv64_add_ofNat_eq (ab 0) 427 k'] at hCarve
    have hAddrSub : ab 0 + BitVec.ofNat 64 (427 + (k' + 1)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (427 + k') := by
      rw [bv64_add_sub1 (ab 0) (427 + (k' + 1)) (by omega),
          show 427 + (k' + 1) - 1 = 427 + k' by omega]
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hAddrSub] at *
    have hPre := ptsTo_prepend_byte (ab 0 + BitVec.ofNat 64 (427 + k')) 0x30#8 accBuf
    rw [bv64_add_ofNat_eq (ab 0) (427 + k') 1, show 427 + k' + 1 = 427 + (k' + 1) by omega] at hPre
    have hGt : (ab 0 + 427#64).ult (ab 0 + BitVec.ofNat 64 (427 + k')) = decide (0 < k') := by
      rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
          bv64_add_ult_iff (ab 0) (by omega) (by omega)]
      by_cases h : 0 < k' <;> simp [h] <;> omega
    rw [hGt]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k')) .full [0x30#8] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k' + 1))) .full accBuf) ∗
        (ptsToUninit (ab 0 + 427#64) k' ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPre (Entails.refl _)) ?_
    cases k' with
    | zero =>
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + 427#64) .full (0x30#8 :: accBuf) ∗ F) ∗ ptsToUninit (ab 0 + 427#64) 0) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      simpa [List.replicate_succ] using hCont
    | succ k'' =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) (k'' + 1) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k'' + 1))) .full (0x30#8 :: accBuf) ∗ F) ?_
      refine ih (0x30#8 :: accBuf) (by simp; omega) (by omega) ?_
      have hRep : List.replicate (k'' + 1) 0x30#8 ++ 0x30#8 :: accBuf =
          List.replicate (k'' + 2) 0x30#8 ++ accBuf := by
        simp only [show k'' + 2 = (k'' + 1) + 1 by omega, List.replicate_succ',
          List.append_assoc, List.cons_append, List.nil_append]
      rw [hRep]; exact hCont

/-- `%e`/`%E` trailing zeros (`b370`: `pad('0', w22 + 18, 18, 0)`) and exponent emit
    (`b371`: `__fwritex(estrPtr, elen, f)`) → `bFloatEmitEnd = 374`. -/
private theorem b370_e_tail_and_exp_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x22 x26 : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc expBytes : List (BitVec 8)} {pRemFinal : Int} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12)
    (hW22 : BitVec.truncate 32 x22 + 18#32 = BitVec.ofNat 32 (pRemFinal + 18).toNat)
    (hPRemLo : -9 ≤ pRemFinal) (hPRemHi : pRemFinal + 18 < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ List.replicate pRemFinal.toNat 0x30#8 ++ expBytes) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 x29, Val.v128 v8', Val.int .w64 x26]) :
    (sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 370
      [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
       Val.int .w64 x29, Val.v128 v8, Val.int .w64 x22, Val.int .w64 x26] := by
  unfold CoreFpWpBlk
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc td acc 0x30#8
      (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32) => _
  · refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, by decide⟩
    · simpa using hW22
    · simp only [BitVec.toNat_ofNat]; omega
  have hPadLen : zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32 = pRemFinal.toNat := by
    unfold zigPadLen
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (pRemFinal + 18).toNat < 2 ^ 32)]
    have h0 : (0#32 &&& 0x12000#32) = 0#32 := rfl
    rw [h0]
    by_cases h : (pRemFinal + 18).toNat ≤ 18 <;> simp [h] <;> omega
  let td1 : Bool := td || decide (0 < pRemFinal.toNat)
  let acc1 : List (BitVec 8) := acc ++ List.replicate pRemFinal.toNat 0x30#8
  have hRwFile :
      sc.fileOwn (td || decide (0 < zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32))
        (acc ++ List.replicate (zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32) 0x30#8) =
      sc.fileOwn td1 acc1 := by rw [hPadLen]
  change sc.fileOwn (td || decide (0 < zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32))
      (acc ++ List.replicate (zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32) 0x30#8) ∗ _ ⊢ _
  rw [hRwFile]
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn td1 acc1 ∗
      (ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td1 acc1) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  -- `b371`: load `ab 0 + 427#64` from `[ab 0 + 216]`, `__fwritex(estrPtr, elen, f)` → `b374`.
  prog_steps_block
  have hSubLen : (ab 0 + 427#64) - (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) =
      BitVec.ofNat 64 expBytes.length := by
    rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
        bv64_add_sub_add (ab 0) 427 (427 - expBytes.length) (by omega),
        show 427 - (427 - expBytes.length) = expBytes.length by omega]
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc
      (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full td1 acc1 expBytes) => _r0
  · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
    · simpa using hSubLen
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      (sc.fileOwn true (acc1 ++ expBytes) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F) ∗
      ⌜_r0 = BitVec.ofNat 64 expBytes.length⌝) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  exact hEnd _ (by apply Eq.trans <;> assumption)

/-- `%e`/`%E` remaining-limbs loop (`b351..b369` → `b370` → `b374`) for `aIdx < dIdx < zEffIdx`. -/
private theorem b351_e_rest_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x26 : BitVec 64}
    {rIdx aIdx zIdx zPad : Nat} {limbs : List (BitVec 32)} {expBytes : List (BitVec 8)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hzLt : zIdx ≤ 1844) (hAZ : aIdx < zIdx)
    (hLen : limbs.length = zIdx - aIdx) (hLimbsLt : LimbsLtBase limbs)
    (hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12) :
    ∀ (rem dIdx pRem : Nat) (pRemVal : BitVec 64) (td : Bool) (acc : List (BitVec 8)) (v8 : BitVec 128),
      BitVec.truncate 32 pRemVal = BitVec.ofNat 32 pRem →
      aIdx < dIdx → dIdx + rem = zIdx → 1 ≤ rem → pRem + 18 < 2 ^ 31 →
      let bigBase := ab 0 + 464#64
      let restTail : List (BitVec 32) := limbs.drop (dIdx - aIdx)
      (∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
        (sc.fileOwn true (acc ++ fmtFpBodyE.emitRest pRem restTail ++ expBytes) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 x29, Val.v128 v8', Val.int .w64 x26]) →
      (sc.fileOwn td acc ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 351
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
         Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
         Val.int .w64 pRemVal, Val.int .w64 (ab 0 + 427#64),
         Val.int .w64 coreMagic10, Val.int .w64 x26] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro dIdx pRem pRemVal td acc v8 hPRem hdGtA hSum _ hpLt bigBase restTail hEnd
    have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
    have hBigNat : bigBase.toNat = (ab 0).toNat + 464 := by
      dsimp only [bigBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hdLtZ : dIdx < zIdx := by omega
    have hkLt : dIdx - aIdx < limbs.length := by omega
    let v32 : BitVec 32 := limbs[dIdx - aIdx]'hkLt
    have hvLt : v32.toNat < BASE := hLimbsLt v32 (List.getElem_mem hkLt)
    have hTailCons : restTail = v32 :: limbs.drop (dIdx + 1 - aIdx) := by
      dsimp [restTail, v32]
      rw [show dIdx + 1 - aIdx = (dIdx - aIdx) + 1 by omega]
      exact List.drop_eq_getElem_cons hkLt
    let ds : List (BitVec 8) := fmtU32Pad9Digits v32.toNat
    have hDsLen : ds.length = 9 := fmtU32Pad9Digits_length hvLt
    have hFocus :
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ⊢
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 ∗
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) := by
      have hF := bigBufOwn_read_u32 bigBase rIdx aIdx zIdx zPad dIdx limbs
        hLen (Nat.le_of_lt hAZ) (by omega) (Or.inl (by omega))
      have hVal : (if aIdx ≤ dIdx ∧ dIdx < zIdx then limbs.getD (dIdx - aIdx) 0#32 else 0#32) = v32 := by
        simp [show aIdx ≤ dIdx by omega, hdLtZ, List.getD, List.getElem?_eq_getElem hkLt, v32]
      dsimp only at hF
      rw [hVal] at hF
      exact hF
    -- Absorb `|==> ptsToUninit (ab 0 + 427#64) 9` at `b351`'s `.load .w32`.
    unfold CoreFpWpBlk
    prog_enter
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
        (BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
         sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    refine Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpOpsLoad ..)))
    refine Entails.trans (by sep_perm : _ ⊢
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
        (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    refine Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 ∗
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) ∗
         sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) ∗
         ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32) ∗
        (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    -- Common continuation from `b366` once `ds` (9 bytes) is in `[ab 0 + 427..436)`.
    have hAt366 :
        (ptsTo (ab 0 + 427#64) .full ds ∗
         sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 366
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
           Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
           Val.int .w64 pRemVal, Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 coreMagic10, Val.int .w64 x26,
           Val.int .w64 (ab 0 + 427#64)] := by
      refine Entails.trans (by sep_perm : _ ⊢
          sc.fileOwn td acc ∗
          (ptsTo (ab 0 + 427#64) .full ds ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td acc) (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo sc.fAddr .full [0#8] ∗
          ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗
           ptsTo (ab 0 + 427#64) .full ds ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      unfold CoreFpWpBlk
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗ ptsTo sc.fAddr .full [0#8]) ∗
          ptsTo (ab 0 + 427#64) .full ds ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
      -- `b367`: write `min 9 pRem` bytes from `[ab 0 + 427]`.
      let takeN : Nat := min 9 pRem
      have hTakeLen : (ds.take takeN).length = takeN := by rw [List.length_take, hDsLen]; omega
      have hSplitDs : ptsTo (ab 0 + 427#64) .full ds ⊢
          ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
          ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN) :=
        spatial_ptsTo_carve_prefix rfl rfl rfl (by omega) rfl
      have hSub9 : (ab 0 + 436#64) - (ab 0 + 427#64) = 9#64 := by
        rw [show (436#64 : BitVec 64) = BitVec.ofNat 64 436 from rfl,
            show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
            bv64_add_sub_add (ab 0) 436 427 (by omega)]
      rw [hSub9]
      prog_steps_block
      have hMinSel :
          (if (9#64).slt (BitVec.zeroExtend 64 (BitVec.truncate 32 pRemVal)) = true
           then 9#64
           else BitVec.zeroExtend 64 (BitVec.truncate 32 pRemVal)) =
          BitVec.ofNat 64 takeN := by
        rw [hPRem]
        have hZext : BitVec.zeroExtend 64 (BitVec.ofNat 32 pRem) = BitVec.ofNat 64 pRem := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [hZext]
        have hSlt : (9#64).slt (BitVec.ofNat 64 pRem) = decide (9 < pRem) := by
          simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
          simp only [show 9 % 2 ^ 64 = 9 by decide, Nat.mod_eq_of_lt (by omega : pRem < 2 ^ 64),
            show 2 * 9 < 2 ^ 64 by decide, show 2 * pRem < 2 ^ 64 by omega, ↓reduceIte, Int.ofNat_lt]
        rw [hSlt]; dsimp [takeN]
        by_cases h9 : 9 < pRem
        · simp [h9, Nat.min_eq_left (Nat.le_of_lt h9)]
        · simp [h9, Nat.min_eq_right (Nat.le_of_not_lt h9)]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (ab 0 + 427#64) .full ds ∗
          (sc.fileOwn td acc ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      refine Entails.trans (sepConj_mono hSplitDs (Entails.refl _)) ?_
      prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc (ab 0 + 427#64) .full td acc (ds.take takeN)) => _r0
      · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
        · rw [hTakeLen]; simpa using hMinSel
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      prog_steps_block
      -- Reclaim `ds.take takeN ∗ ds.drop takeN` → `|==> ptsToUninit (ab 0 + 427#64) 9`.
      have hRec :
          ((⌜_r0 = BitVec.ofNat 64 (ds.take takeN).length⌝ ∗
            ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗ sc.fileOwn true (acc ++ ds.take takeN)) ∗
           ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
          (sc.fileOwn true (acc ++ ds.take takeN) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) := by
        have hJoin : (ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
            ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN)) ⊢
            ptsTo (ab 0 + 427#64) .full ds := by
          have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
            (addr1 := ab 0 + 427#64) (addr2 := ab 0 + 427#64 + BitVec.ofNat 64 takeN)
            (bs1 := ds.take takeN) (bs2 := ds.drop takeN) (by rw [hTakeLen])
          rwa [List.take_append_drop] at hC
        have hDown : ptsTo (ab 0 + 427#64) .full ds ⊢ |==> ptsToUninit (ab 0 + 427#64) 9 :=
          AtomSep.stackFrame_ptsTo_to_uninit_len hDsLen
        refine Entails.trans (by sep_perm : _ ⊢
            ((ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
              ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN)) ∗
             (sc.fileOwn true (acc ++ ds.take takeN) ∗
              ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
              ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
              BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ∗
            ⌜_r0 = BitVec.ofNat 64 (ds.take takeN).length⌝) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (sepConj_mono (Entails.trans hJoin hDown) (Entails.refl _)) (by sep_perm)
      -- `b368`: load `zEffPtr` from `[ab 0 + 288]`, advance `dIdx + 1`, update `pRem' = pRem - 9`.
      prog_steps_block
      refine Entails.trans hRec ?_
      have hAdv : bigBase + BitVec.ofNat 64 (4 * dIdx) + 4#64 = bigBase + BitVec.ofNat 64 (4 * (dIdx + 1)) := by
        rw [bv64_add_ofNat_eq bigBase (4 * dIdx) 4, show 4 * dIdx + 4 = 4 * (dIdx + 1) by omega]
      have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
      rw [hAdv, hMagic]
      have hUge : (bigBase + BitVec.ofNat 64 (4 * zIdx)).ule (bigBase + BitVec.ofNat 64 (4 * (dIdx + 1))) =
          decide (rem' = 0) := by
        rw [bv64_add_ule_iff bigBase (by omega) (by omega)]
        by_cases h0 : rem' = 0 <;> simp [h0] <;> omega
      rw [hUge]
      -- Helper to exit to `b370` with `pRemFinal = (pRem : Int) - 9`.
      have hExit370 : ∀ (v8e : BitVec 128), v8e.truncate 64 = v8.truncate 64 → (rem' = 0 ∨ pRem < 9) →
          (sc.fileOwn true (acc ++ ds.take takeN) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post 370
            [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
             Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
             Val.int .w64 x29, Val.v128 v8e,
             Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 pRemVal - 9#32)),
             Val.int .w64 x26] := by
        intro v8e hv8e hExitCond
        refine Entails.trans (by sep_perm : _ ⊢
            (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
            (sc.fileOwn true (acc ++ ds.take takeN) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_370)
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true (acc ++ ds.take takeN) ∗
            ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
            (ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine b370_e_tail_and_exp_ok (pRemFinal := (pRem : Int) - 9) hab hExpLen ?_ (by omega) (by omega) ?_
        · rw [bv32_trunc_zext64, hPRem]
          have hToNat : ((pRem : Int) - 9 + 18).toNat = pRem + 9 := by omega
          rw [hToNat]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · intro v8' hv8'
          have hEmit : fmtFpBodyE.emitRest pRem restTail =
              ds.take takeN ++ List.replicate ((pRem : Int) - 9).toNat 0x30#8 := by
            rw [hTailCons]
            cases hExitCond with
            | inl hr0 =>
              have hDropNil : limbs.drop (dIdx + 1 - aIdx) = [] := by
                rw [List.drop_eq_nil_iff]; omega
              rw [hDropNil]
              by_cases hp0 : pRem = 0
              · subst hp0; simp [fmtFpBodyE.emitRest, takeN]
              · by_cases hle9 : pRem ≤ 9
                · simp only [fmtFpBodyE.emitRest, show (pRem == 0) = false by simp [hp0],
                    Bool.false_eq_true, ↓reduceIte, hle9,
                    show ((pRem : Int) - 9).toNat = 0 by omega, List.replicate_zero, List.append_nil]
                  dsimp [ds, takeN]; rw [Nat.min_eq_right hle9]
                · simp only [fmtFpBodyE.emitRest, show (pRem == 0) = false by simp [hp0],
                    Bool.false_eq_true, ↓reduceIte, hle9,
                    show ((pRem : Int) - 9).toNat = pRem - 9 by omega]
                  dsimp [ds, takeN]
                  rw [Nat.min_eq_left (by omega : 9 ≤ pRem),
                      List.take_of_length_le (by rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9)]
            | inr hlt9 =>
              have hZ0 : ((pRem : Int) - 9).toNat = 0 := by omega
              rw [hZ0, List.replicate_zero, List.append_nil]
              by_cases hp0 : pRem = 0
              · subst hp0; simp [fmtFpBodyE.emitRest, takeN]
              · simp only [fmtFpBodyE.emitRest, show (pRem == 0) = false by simp [hp0],
                  Bool.false_eq_true, ↓reduceIte, show pRem ≤ 9 by omega]
                dsimp [ds, takeN]; rw [Nat.min_eq_right (by omega : pRem ≤ 9)]
          refine Entails.trans (by sep_perm : _ ⊢
              sc.fileOwn true (acc ++ ds.take takeN ++ List.replicate ((pRem : Int) - 9).toNat 0x30#8 ++ expBytes) ∗
              ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
              ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
              ptsToUninit (ab 0 + 427#64) 9 ∗
              BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
          rw [List.append_assoc acc (ds.take takeN), ← hEmit]
          exact hEnd v8' (hv8'.trans hv8e)
      cases rem' with
      | zero =>
        simp only [↓reduceIte, decide_true]
        exact hExit370 _ (by assumption) (Or.inl rfl)
      | succ rem'' =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- `b369`: branch on `(x22' &&& 2147483648#64) == 0#64` (i.e., `9 ≤ pRem`).
        prog_steps_block
        have hBit := bv32_sub_bit31_eq_zero_iff pRem 9 (by omega) (by omega)
        rw [hPRem] at *
        rw [show (9#32 : BitVec 32) = BitVec.ofNat 32 9 from rfl, hBit]
        by_cases hge9 : 9 ≤ pRem
        · simp only [hge9, decide_true, ↓reduceIte]
          refine ih (dIdx + 1) (pRem - 9)
            (BitVec.zeroExtend 64 (BitVec.ofNat 32 pRem - BitVec.ofNat 32 9))
            true (acc ++ ds.take takeN) _ ?_ (by omega) (by omega) (by omega) (by omega) ?_
          · rw [bv32_trunc_zext64]; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          · intro v8' hv8'
            have hEmit : fmtFpBodyE.emitRest pRem restTail =
                ds.take takeN ++ fmtFpBodyE.emitRest (pRem - 9) (limbs.drop (dIdx + 1 - aIdx)) := by
              rw [hTailCons]
              by_cases hp9 : pRem = 9
              · subst hp9
                simp only [fmtFpBodyE.emitRest, show (9 == 0) = false by decide,
                  Bool.false_eq_true, ↓reduceIte, Nat.le_refl, Nat.sub_self, fmtFpBodyE_emitRest_zero,
                  List.append_nil]
                dsimp [ds, takeN]; rfl
              · have hStep : ∀ tail, fmtFpBodyE.emitRest pRem (v32 :: tail) =
                    fmtU32Pad9Digits v32.toNat ++ fmtFpBodyE.emitRest (pRem - 9) tail := fun tail => by
                  simp only [fmtFpBodyE.emitRest, show (pRem == 0) = false by simp; omega,
                    Bool.false_eq_true, show ¬(pRem ≤ 9) by omega, ↓reduceIte]
                rw [hStep]
                dsimp [ds, takeN]
                rw [Nat.min_eq_left hge9,
                    List.take_of_length_le (by rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9)]
            rw [List.append_assoc acc (ds.take takeN), ← hEmit]
            exact hEnd v8' (hv8'.trans (by assumption))
        · simp only [hge9, decide_false, Bool.false_eq_true, ↓reduceIte]
          simpa [hPRem] using hExit370 _ (by assumption) (Or.inr (by omega))
    -- Common continuation from `b356` once `s = fmtU32MinDigits v32.toNat` is in `[436 - s.length .. 436)`.
    let s : List (BitVec 8) := fmtU32MinDigits v32.toNat
    have hsLenGe : 1 ≤ s.length := by
      dsimp [s]; have := fmtU32MinDigits_length_bounds hvLt; omega
    have hsLenLe : s.length ≤ 9 := by
      dsimp [s]; have := fmtU32MinDigits_length_bounds hvLt; omega
    have hAt356 :
        (ptsToUninit (ab 0 + 427#64) (9 - s.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - s.length)) .full s ∗
         sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 356
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
           Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
           Val.int .w64 pRemVal, Val.int .w64 coreMagic10, Val.int .w64 x26,
           Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - s.length))] := by
      unfold CoreFpWpBlk
      prog_steps_block
      have hNe : (bigBase + BitVec.ofNat 64 (4 * dIdx) == bigBase + BitVec.ofNat 64 (4 * aIdx)) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hEq
        have h1 : (bigBase + BitVec.ofNat 64 (4 * dIdx)).toNat = (bigBase + BitVec.ofNat 64 (4 * aIdx)).toNat :=
          congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- `b357`: check if `x24 ≤ ab 0 + 427` (i.e. `s.length = 9`).
      prog_steps_block
      have hUle : (ab 0 + BitVec.ofNat 64 (436 - s.length)).ule (ab 0 + 427#64) = decide (s.length = 9) := by
        rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
            bv64_add_ule_iff (ab 0) (by omega) (by omega)]
        by_cases h9 : s.length = 9 <;> simp [h9] <;> omega
      rw [hUle]
      have hDsEq : ds = List.replicate (9 - s.length) 0x30#8 ++ s := by
        dsimp [ds, s]
        by_cases hv0 : v32.toNat = 0
        · rw [hv0, fmtU32MinDigits_zero, fmtU32Pad9Digits_zero]; decide
        · have hvPos : 0 < v32.toNat := Nat.pos_of_ne_zero hv0
          rw [fmtU32MinDigits_pos hvPos hvLt, fmtU32Pad9Digits_pos hvPos hvLt]
      by_cases h9 : s.length = 9
      · simp only [h9, decide_true, ↓reduceIte]
        have hDs9 : ds = s := by simp [hDsEq, h9]
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (ab 0 + 427#64) .full s ∗
             sc.fileOwn td acc ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ∗
            ptsToUninit (ab 0 + 427#64) 0) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        simpa [hDs9] using hAt366
      · simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [show 436 - s.length = 427 + (9 - s.length) by omega]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 427#64) (9 - s.length) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (427 + (9 - s.length))) .full s ∗
            (sc.fileOwn td acc ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine b359_zero_pad_ok hab (9 - s.length) s (by omega) (by omega) ?_
        rw [← hDsEq]; exact Entails.trans (by sep_perm) hAt366
    -- Dispatch `v32 = 0` (`b355`) vs `v32 ≠ 0` (`b352 → b353 → b354`).
    by_cases hv0 : v32 = 0#32
    · simp only [hv0, beq_self_eq_true, ↓reduceIte]
      have hs0 : s = [0x30#8] := by simp [s, hv0, fmtU32MinDigits_zero]
      have hCarve := uninit_carve_last_byte (ab 0 + 427#64) 8
      rw [bv64_add_ofNat_eq (ab 0) 427 8] at hCarve
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) 9 ∗
          (BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
           sc.fileOwn td acc ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
      refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
      prog_steps_block
      have hLen1 : s.length = 1 := by simp [hs0]
      refine Entails.trans (by rw [hs0]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) (9 - s.length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (436 - s.length)) .full s ∗
          sc.fileOwn td acc ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
      simpa [hLen1] using hAt356
    · have hvPos : 0 < v32.toNat :=
        Nat.pos_of_ne_zero (fun h => hv0 (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hBeq0 : (v32 == 0#32) = false := by simp [hv0]
      simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hV64 : BitVec.zeroExtend 64 v32 = BitVec.ofNat 64 v32.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have hsPos : s = fmtDecDigitsRaw v32.toNat := fmtU32MinDigits_pos hvPos hvLt
      rw [hV64]
      have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 436) .full ([] : List (BitVec 8)) = emp := by
        simp [ptsTo_nil]
      refine Entails.trans (by simp only [List.length_nil, Nat.sub_zero, hEmp]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) (9 - ([] : List (BitVec 8)).length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (436 - ([] : List (BitVec 8)).length)) .full [] ∗
          (sc.fileOwn td acc ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      refine b353_fmt_u_loop_ok v32.toNat [] hvPos hvLt (by rw [← hsPos]; simp; omega) ?_
      simp only [List.length_nil, Nat.add_zero, List.append_nil, ← hsPos]
      exact Entails.trans (by sep_perm) hAt356

/-- Head-limb tail continuation (`b366` → `b351`/`b370` → `b374`) for `%e`/`%E` after emitting
    `[leadDig]` (and optional `'.'`), extracted to keep `core_fp_emit_e_ok` fast. -/
private theorem b366_e_head_tail_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zPad : Nat} {sPtr fp pVal wVal : BitVec 64}
    {fl : BitVec 32} {limbs : List (BitVec 32)} {expBytes firstDs leadRest : List (BitVec 8)}
    {leadDig : BitVec 8} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (hAZ : aIdx ≤ zIdx)
    (hLen : limbs.length = zIdx - aIdx) (hLimbsLt : LimbsLtBase limbs)
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hPLt : p' + 18 < 2 ^ 31)
    (hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12)
    (hFdBounds : 1 ≤ firstDs.length ∧ firstDs.length ≤ 9)
    (hFdCons : firstDs = leadDig :: leadRest)
    (hRestLen : leadRest.length = firstDs.length - 1)
    (accMid : List (BitVec 8)) (v8m : BitVec 128)
    (hFin : ∀ v8' : BitVec 128, v8'.truncate 64 = v8m.truncate 64 →
      let bigBase := ab 0 + 464#64
      let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
      let effRest : List (BitVec 32) := if aIdx < zIdx then limbs.drop 1 else []
      let tailBytes : List (BitVec 8) :=
        if p' ≤ leadRest.length then leadRest.take p'
        else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) effRest
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true (accMid ++ tailBytes ++ expBytes) ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) :
    let bigBase := ab 0 + 464#64
    let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
    (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
     ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
     sc.fileOwn true accMid ∗
     printfCoreFpRodataMem symAddr ∗
     ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
     BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 366
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
       Val.int .w64 fp, Val.v128 v8m,
       Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 (ab 0 + 427#64),
       Val.int .w64 coreMagic10, Val.int .w64 wVal,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64)] := by
  let bigBase := ab 0 + 464#64
  let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
  have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
  have hZeffLt : zEffIdx ≤ 1844 := by dsimp [zEffIdx]; split <;> omega
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn true accMid ∗
      (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc true accMid) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true accMid) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  unfold CoreFpWpBlk
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true accMid) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
      ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
      printfCoreFpRodataMem symAddr ∗
      ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
      BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  -- `b367`: `x19 = (ab 0 + 436) - (ab 0 + (436 - firstDs.length) + 1) = leadRest.length`.
  have hRestAddr : ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 =
      ab 0 + BitVec.ofNat 64 (436 - leadRest.length) := by
    rw [bv64_add_ofNat_eq (ab 0) (436 - firstDs.length) 1,
        show 436 - firstDs.length + 1 = 436 - leadRest.length by omega]
  have hSubRL : (ab 0 + 436#64) - (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) =
      BitVec.ofNat 64 leadRest.length := by
    rw [hRestAddr, show (436#64 : BitVec 64) = BitVec.ofNat 64 436 from rfl,
        bv64_add_sub_add (ab 0) 436 (436 - leadRest.length) (by omega),
        show 436 - (436 - leadRest.length) = leadRest.length by omega]
  rw [hSubRL]
  prog_steps_block
  let takeN : Nat := min leadRest.length p'
  have hTakeLen : (leadRest.take takeN).length = takeN := by rw [List.length_take]; omega
  have hMinSel :
      (if (BitVec.ofNat 64 leadRest.length).slt (BitVec.zeroExtend 64 (BitVec.truncate 32 pVal)) = true
       then BitVec.ofNat 64 leadRest.length
       else BitVec.zeroExtend 64 (BitVec.truncate 32 pVal)) =
      BitVec.ofNat 64 takeN := by
    rw [hPVal]
    have hPZ : BitVec.zeroExtend 64 (BitVec.ofNat 32 p') = BitVec.ofNat 64 p' := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hPZ]
    have hSlt : (BitVec.ofNat 64 leadRest.length).slt (BitVec.ofNat 64 p') =
        decide (leadRest.length < p') := by
      simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      simp only [Nat.mod_eq_of_lt (by omega : leadRest.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : p' < 2 ^ 64),
        show 2 * leadRest.length < 2 ^ 64 by omega, show 2 * p' < 2 ^ 64 by omega, ↓reduceIte]
      by_cases hlt : leadRest.length < p' <;> simp [hlt] <;> omega
    rw [hSlt]; dsimp [takeN]
    by_cases hlt : leadRest.length < p'
    · simp [hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · simp [hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
  have hSplitRest : ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
      ptsTo ((ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) + BitVec.ofNat 64 takeN) .full
        (leadRest.drop takeN) :=
    spatial_ptsTo_carve_prefix rfl rfl rfl (by omega) rfl
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
      (sc.fileOwn true accMid ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono hSplitRest (Entails.refl _)) ?_
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc
      (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full true accMid (leadRest.take takeN)) => _r0
  · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
    · rw [hTakeLen]; exact hMinSel
    · rw [hRestAddr]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  prog_steps_block
  -- Reclaim `[427..436)` back to `|==> ptsToUninit (ab 0 + 427#64) 9`!
  have hRecBuf :
      ((⌜_r0 = BitVec.ofNat 64 (leadRest.take takeN).length⌝ ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
        sc.fileOwn true (accMid ++ leadRest.take takeN)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN) .full
         (leadRest.drop takeN) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      (sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
       (printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) := by
    have hJoinRest :
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN) .full
           (leadRest.drop takeN)) ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest := by
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
        (addr1 := ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64)
        (addr2 := ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN)
        (bs1 := leadRest.take takeN) (bs2 := leadRest.drop takeN) (by rw [hTakeLen])
      rwa [List.take_append_drop] at hC
    have hJoinAll :
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest) ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs := by
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
        (addr1 := ab 0 + BitVec.ofNat 64 (436 - firstDs.length))
        (addr2 := ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64)
        (bs1 := [leadDig]) (bs2 := leadRest) rfl
      simpa [← hFdCons] using hC
    have hBufAll :
        (ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs) ⊢
        |==> ptsToUninit (ab 0 + 427#64) 9 := by
      have hB := ptsTo_reclaim_suffix_buf (ab 0 + 427#64) 9 firstDs (by omega)
      rwa [bv64_add_ofNat_eq (ab 0) 427 (9 - firstDs.length),
           show 427 + (9 - firstDs.length) = 436 - firstDs.length by omega] at hB
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
           (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN) .full
              (leadRest.drop takeN)))) ∗
         (sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
          printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) ∗
        ⌜_r0 = BitVec.ofNat 64 (leadRest.take takeN).length⌝) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    have hStep1 :
        (ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN) .full
             (leadRest.drop takeN)))) ⊢
        |==> ptsToUninit (ab 0 + 427#64) 9 :=
      Entails.trans
        (sepConj_mono (Entails.refl _)
          (Entails.trans (sepConj_mono (Entails.refl _) hJoinRest) hJoinAll))
        hBufAll
    refine Entails.trans (sepConj_mono hStep1 (Entails.refl _)) (by sep_perm)
  -- `b368`: load `zEffPtr`, advance `aIdx + 1`, update `w22' = p' - leadRest.length`.
  prog_steps_block
  refine Entails.trans hRecBuf ?_
  have hAdv : bigBase + BitVec.ofNat 64 (4 * aIdx) + 4#64 = bigBase + BitVec.ofNat 64 (4 * (aIdx + 1)) := by
    rw [bv64_add_ofNat_eq bigBase (4 * aIdx) 4, show 4 * aIdx + 4 = 4 * (aIdx + 1) by omega]
  rw [hAdv, hMagic]
  have hUge : (bigBase + BitVec.ofNat 64 (4 * zEffIdx)).ule (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) =
      decide (zEffIdx ≤ aIdx + 1) := by
    rw [bv64_add_ule_iff bigBase (by omega) (by omega)]
    by_cases h : zEffIdx ≤ aIdx + 1 <;> simp [h] <;> omega
  rw [hUge]
  have hTakeEq : leadRest.take takeN = leadRest.take p' := by
    dsimp [takeN]
    by_cases h : leadRest.length ≤ p'
    · rw [Nat.min_eq_left h, List.take_length, List.take_of_length_le h]
    · rw [Nat.min_eq_right (by omega)]
  -- Helper to exit directly to `b370` when `zEffIdx ≤ aIdx + 1 ∨ p' < leadRest.length`.
  have hExit370 : ∀ (v8e : BitVec 128), v8e.truncate 64 = v8m.truncate 64 → (zEffIdx ≤ aIdx + 1 ∨ p' < leadRest.length) →
      (sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
       (printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 370
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
         Val.int .w64 fp, Val.v128 v8e,
         Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 pVal - BitVec.truncate 32 (BitVec.ofNat 64 leadRest.length))),
         Val.int .w64 wVal] := by
    intro v8e hv8e hExitCond
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
        (sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
         printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) ?_
    refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_370)
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
        ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
        (ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
         printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) ?_
    refine b370_e_tail_and_exp_ok (pRemFinal := (p' : Int) - (leadRest.length : Int))
      hab hExpLen ?_ (by omega) (by omega) ?_
    · rw [bv32_trunc_zext64, hPVal]
      have hTruncRL : BitVec.truncate 32 (BitVec.ofNat 64 leadRest.length) = BitVec.ofNat 32 leadRest.length := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hTruncRL]
      have hToNat : ((p' : Int) - (leadRest.length : Int) + 18).toNat = p' + 18 - leadRest.length := by omega
      rw [hToNat]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · intro v8' hv8'
      have hTailEq :
          (if p' ≤ leadRest.length then leadRest.take p'
           else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) (if aIdx < zIdx then limbs.drop 1 else [])) =
          leadRest.take takeN ++ List.replicate ((p' : Int) - (leadRest.length : Int)).toNat 0x30#8 := by
        rw [hTakeEq]
        by_cases hle : p' ≤ leadRest.length
        · simp only [hle, ↓reduceIte, show ((p' : Int) - (leadRest.length : Int)).toNat = 0 by omega,
            List.replicate_zero, List.append_nil]
        · have hZle : zEffIdx ≤ aIdx + 1 := by cases hExitCond <;> omega
          have hDropNil : (if aIdx < zIdx then limbs.drop 1 else []) = [] := by
            by_cases hlt : aIdx < zIdx
            · simp only [hlt, ↓reduceIte, List.drop_eq_nil_iff]
              have : zIdx ≤ aIdx + 1 := by dsimp [zEffIdx] at hZle; simp [hlt] at hZle; omega
              omega
            · simp [hlt]
          simp only [hle, ↓reduceIte, hDropNil, fmtFpBodyE.emitRest,
            List.take_of_length_le (by omega : leadRest.length ≤ p'),
            show ((p' : Int) - (leadRest.length : Int)).toNat = p' - leadRest.length by omega]
      refine Entails.trans (by sep_perm : _ ⊢
          printfCoreFpRodataMem symAddr ∗
          sc.fileOwn true (accMid ++ leadRest.take takeN ++
            List.replicate ((p' : Int) - (leadRest.length : Int)).toNat 0x30#8 ++ expBytes) ∗
          ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
          ptsToUninit (ab 0 + 427#64) 9 ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
      rw [List.append_assoc accMid (leadRest.take takeN), ← hTailEq]
      exact hFin v8' (hv8'.trans hv8e)
  by_cases hZle : zEffIdx ≤ aIdx + 1
  · simp only [hZle, decide_true, ↓reduceIte]
    exact hExit370 _ (by assumption) (Or.inl hZle)
  · simp only [hZle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hAZStrict : aIdx < zIdx := by
      by_cases h : aIdx < zIdx
      · exact h
      · exfalso; dsimp [zEffIdx] at hZle; simp [h] at hZle
    have hZeffEq : zEffIdx = zIdx := by dsimp [zEffIdx]; simp [hAZStrict]
    -- `b369`: check `(x22' &&& 2147483648#64) == 0#64` (i.e. `leadRest.length ≤ p'`).
    prog_steps_block
    have hTruncRL : BitVec.truncate 32 (BitVec.ofNat 64 leadRest.length) = BitVec.ofNat 32 leadRest.length := by
      apply BitVec.eq_of_toNat_eq; simp
    have hBit := bv32_sub_bit31_eq_zero_iff p' leadRest.length (by omega) (by omega)
    rw [hPVal, hTruncRL, hBit]
    by_cases hgeRL : leadRest.length ≤ p'
    · simp only [hgeRL, decide_true, ↓reduceIte]
      rw [hZeffEq]
      refine b351_e_rest_loop_ok hab hBigNoWrap hzLt hAZStrict hLen hLimbsLt hExpLen
        (zIdx - (aIdx + 1)) (aIdx + 1) (p' - leadRest.length)
        (BitVec.zeroExtend 64 (BitVec.ofNat 32 p' - BitVec.ofNat 32 leadRest.length))
        true (accMid ++ leadRest.take takeN) _ ?_ (by omega) (by omega) (by omega) (by omega) ?_
      · rw [bv32_trunc_zext64]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      · intro v8' hv8'
        have hTailEq :
            (if p' ≤ leadRest.length then leadRest.take p'
             else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) (if aIdx < zIdx then limbs.drop 1 else [])) =
            leadRest.take takeN ++ fmtFpBodyE.emitRest (p' - leadRest.length) (limbs.drop (aIdx + 1 - aIdx)) := by
          simp only [hTakeEq, show aIdx + 1 - aIdx = 1 by omega, hAZStrict, ↓reduceIte]
          by_cases hEq : p' = leadRest.length
          · subst hEq; simp [fmtFpBodyE_emitRest_zero]
          · simp [show ¬(p' ≤ leadRest.length) by omega, List.take_of_length_le hgeRL]
        refine Entails.trans (by sep_perm : _ ⊢
            printfCoreFpRodataMem symAddr ∗
            sc.fileOwn true (accMid ++ leadRest.take takeN ++
              fmtFpBodyE.emitRest (p' - leadRest.length) (limbs.drop (aIdx + 1 - aIdx)) ++ expBytes) ∗
            ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
            ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
            ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
            ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
            ptsToUninit (ab 0 + 427#64) 9 ∗
            BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
        rw [List.append_assoc accMid (leadRest.take takeN), ← hTailEq]
        have hF' := hFin v8' (hv8'.trans (by assumption))
        dsimp only at hF'
        simp only [hAZStrict, ↓reduceIte] at hF' ⊢
        exact hF'
    · simp only [hgeRL, decide_false, Bool.false_eq_true, ↓reduceIte]
      simpa [hPVal, hTruncRL] using hExit370 _ (by assumption) (Or.inr (by omega))

/-- Head-limb emission (`b356` → `b361..b365` → `b366` → `b374`) for `%e`/`%E`, extracted from
    `core_fp_emit_e_ok` so both stay well under default heartbeats. -/
private theorem b356_e_head_emit_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zPad : Nat} {sPtr fp pVal wVal : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl t' : BitVec 32} {e' : Int}
    {limbs : List (BitVec 32)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (hAZ : aIdx ≤ zIdx)
    (hLen : limbs.length = zIdx - aIdx) (hLimbsLt : LimbsLtBase limbs)
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hPLt : p' + 18 < 2 ^ 31) (heAbs : e'.natAbs < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true (acc ++ fmtFpBodyE p' fl t' e' limbs) ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full
         ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - (fmtFpExpStr t' e').length)) .full (fmtFpExpStr t' e') ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn (ab 0 + 464#64) rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) :
    let bigBase := ab 0 + 464#64
    let expBytes := fmtFpExpStr t' e'
    let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
    let firstDs : List (BitVec 8) := fmtU32MinDigits (limbs.headD 0#32).toNat
    (ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
     printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
     BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 356
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
       Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 coreMagic10, Val.int .w64 wVal,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - firstDs.length))] := by
  let bigBase := ab 0 + 464#64
  let expBytes := fmtFpExpStr t' e'
  let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
  let v32 : BitVec 32 := limbs.headD 0#32
  have hvLt : v32.toNat < BASE := by
    cases limbs with
    | nil => simp [v32, BASE]
    | cons l0 rest => exact hLimbsLt l0 (by simp)
  have hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12 := fmtFpExpStr_length_bounds t' e' heAbs
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  let firstDs : List (BitVec 8) := fmtU32MinDigits v32.toNat
  have hFdBounds : 1 ≤ firstDs.length ∧ firstDs.length ≤ 9 := fmtU32MinDigits_length_bounds hvLt
  have hFdNe : firstDs ≠ [] := by intro h; rw [h] at hFdBounds; simp at hFdBounds
  let leadDig : BitVec 8 := firstDs.headD 0x30#8
  let leadRest : List (BitVec 8) := firstDs.drop 1
  have hFdCons : firstDs = leadDig :: leadRest := by
    cases h : firstDs with
    | nil => exact absurd h hFdNe
    | cons d rest => simp [leadDig, leadRest, h]
  have hRestLen : leadRest.length = firstDs.length - 1 := by simp [leadRest]
  dsimp only
  unfold CoreFpWpBlk
  prog_steps_block
  -- `x28 == x20` is TRUE → `b361` → `b362` (`__fwritex(x24, 1, f)` emits `[leadDig]`).
  simp only [beq_self_eq_true, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn td acc ∗
      (ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td acc) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
      printfCoreFpRodataMem symAddr ∗
      ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
      BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  -- Split `firstDs` into `[leadDig]` and `leadRest`.
  have hSplitLead : ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest := by
    have hS : ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full (firstDs.take 1) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (firstDs.drop 1) :=
      spatial_ptsTo_carve_prefix rfl rfl rfl (by omega) rfl
    have hTake1 : firstDs.take 1 = [leadDig] := by rw [hFdCons]; rfl
    have hDrop1 : firstDs.drop 1 = leadRest := rfl
    simpa [hTake1, hDrop1] using hS
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
      (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono hSplitLead (Entails.refl _)) ?_
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc
      (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full td acc [leadDig]) => _r0
  · refine ⟨rfl, rfl, rfl, by simp, ?_⟩
    simp only [List.length_singleton, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  prog_steps_block
  rw [hMagic]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       sc.fileOwn true (acc ++ [leadDig]) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ∗
      ⌜_r0 = 1#64⌝) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  have hAt366Head := b366_e_head_tail_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
    (ab := ab) (post := post) (cnt := cnt) (p' := p') (rIdx := rIdx) (aIdx := aIdx) (zIdx := zIdx)
    (zPad := zPad) (sPtr := sPtr) (fp := fp) (pVal := pVal) (wVal := wVal) (fl := fl)
    (limbs := limbs) (expBytes := expBytes) (firstDs := firstDs) (leadRest := leadRest)
    (leadDig := leadDig) (F := F) hab hBigNoWrap haLt hzLt hAZ hLen hLimbsLt hPVal hPLt
    hExpLen hFdBounds hFdCons hRestLen
  -- `b363`: load `fl &&& 8` from `[ab 0 + 112]`, check `(p' ||| (fl &&& 8)) == 0`.
  prog_steps_block
  rw [hPVal]
  have hOrZero : ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32) = decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]; dsimp [flAltForm]
    constructor
    · intro h
      have h1 : BitVec.ofNat 32 p' = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp only [BitVec.getLsbD_zero]; exact this.1
      have h2 : fl &&& 8#32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp only [BitVec.getLsbD_zero]; exact this.2
      have hpz : p' = 0 := by have := congrArg BitVec.toNat h1; simp at this; omega
      exact ⟨hpz, h2⟩
    · rintro ⟨rfl, h2⟩; simp [h2]
  rw [hOrZero]
  have hEffHead : ((if limbs.isEmpty then [0#32] else limbs).headD 0#32) = v32 := by
    cases limbs <;> simp [v32]
  have hEffDrop : ((if limbs.isEmpty then [0#32] else limbs).drop 1) =
      (if aIdx < zIdx then limbs.drop 1 else []) := by
    cases limbs with
    | nil => simp at hLen; simp [show ¬(aIdx < zIdx) by omega]
    | cons l0 rest => simp at hLen; simp [show aIdx < zIdx by omega]
  by_cases hno : p' = 0 ∧ (fl &&& flAltForm) = 0#32
  · simp only [show decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) = true from decide_eq_true hno, ↓reduceIte]
    refine hAt366Head (acc ++ [leadDig]) _ ?_
    intro v8' hv8'; dsimp only
    have hBody : fmtFpBodyE p' fl t' e' limbs = [leadDig] ++ expBytes := by
      unfold fmtFpBodyE
      obtain ⟨hp0, hfl0⟩ := hno
      simp only [hp0, hfl0, beq_self_eq_true, Bool.and_self, ↓reduceIte, hEffHead]
      rfl
    have hTailNil :
        (if p' ≤ leadRest.length then leadRest.take p'
         else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) (if aIdx < zIdx then limbs.drop 1 else [])) = [] := by
      simp [hno.1]
    rw [hTailNil, List.append_nil, List.append_assoc, ← hBody]
    exact hEnd v8' (hv8'.trans (by assumption))
  · simp only [show decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) = false from decide_eq_false hno,
      Bool.false_eq_true, ↓reduceIte]
    -- `b364` (`ldrb [x23]` = 0) → `b365` (`__fwritex(symDotStr, 1, f)` emits `[0x2e#8]`) → `b366`.
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true (acc ++ [leadDig]) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
         ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         printfCoreFpRodataMem symAddr ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
    refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc true (acc ++ [leadDig])) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo sc.fAddr .full [0#8] ∗
        ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true (acc ++ [leadDig])) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
         ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         printfCoreFpRodataMem symAddr ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true (acc ++ [leadDig])) ∗ ptsTo sc.fAddr .full [0#8]) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
        ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
        printfCoreFpRodataMem symAddr ∗
        ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
        ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
    have hDup : printfCoreFpRodataMem symAddr ⊢
        ptsTo (symAddr symDotStr) .discarded [0x2e#8] ∗ printfCoreFpRodataMem symAddr :=
      Entails.trans (by sep_perm : printfCoreFpRodataMem symAddr ⊢
          printfCoreFpRodataMem symAddr ∗ printfCoreFpRodataMem symAddr)
        (sepConj_mono (rodata_dot_byte symAddr) (Entails.refl _))
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗
        (sc.fileOwn true (acc ++ [leadDig]) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
         ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
    refine Entails.trans (sepConj_mono hDup (Entails.refl _)) ?_
    prog_steps_block
    prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc (symAddr symDotStr) .discarded
        true (acc ++ [leadDig]) [0x2e#8]) => _r0
    · exact ⟨rfl, rfl, rfl, by decide, by simp; have := (symAddr symDotStr).isLt; omega⟩
    prog_steps_block
    rw [hMagic]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
         ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         sc.fileOwn true (acc ++ [leadDig] ++ [0x2e#8]) ∗
         printfCoreFpRodataMem symAddr ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ∗
        (⌜_r0 = 1#64⌝ ∗ ptsTo (symAddr symDotStr) .discarded [0x2e#8])) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine hAt366Head (acc ++ [leadDig] ++ [0x2e#8]) _ ?_
    intro v8' hv8'; dsimp only
    have hBody : fmtFpBodyE p' fl t' e' limbs =
        [leadDig] ++ [0x2e#8] ++
        (if p' ≤ leadRest.length then leadRest.take p'
         else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) (if aIdx < zIdx then limbs.drop 1 else [])) ++
        expBytes := by
      unfold fmtFpBodyE
      have hcond : (p' == 0 && (fl &&& flAltForm) == 0#32) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hp : p' = 0
        · right; intro hfl; exact hno ⟨hp, hfl⟩
        · left; exact hp
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hEffHead, hEffDrop, firstDs, leadDig, leadRest, expBytes]
      simp
    rw [List.append_assoc acc [leadDig], List.append_assoc acc ([leadDig] ++ [0x2e#8]),
        List.append_assoc acc _ expBytes, ← hBody]
    exact hEnd v8' (by apply Eq.trans hv8'; apply Eq.trans <;> assumption)

/-- Complete Part 3 (`bFloatEmitE = 349 .. b371` → `bFloatEmitEnd = 374`):
    emits exact `fmtFpBodyE p' fl t' e' limbs` to `sc.fileOwn`. -/
theorem core_fp_emit_e_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zPad : Nat} {sPtr fp pVal wVal : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl t' : BitVec 32} {e' : Int}
    {limbs : List (BitVec 32)} {u288 : BitVec 32} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (hAZ : aIdx ≤ zIdx)
    (hLen : limbs.length = zIdx - aIdx) (hLimbsLt : LimbsLtBase limbs)
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hPLt : p' + 18 < 2 ^ 31) (heAbs : e'.natAbs < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true (acc ++ fmtFpBodyE p' fl t' e' limbs) ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full
         ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - (fmtFpExpStr t' e').length)) .full (fmtFpExpStr t' e') ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn (ab 0 + 464#64) rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) :
    (printfCoreFpRodataMem symAddr ∗
     sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU32 (ab 0 + 288#64) .full u288 ∗
     ptsToUninit (ab 0 + 292#64) 4 ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (427 - (fmtFpExpStr t' e').length)) .full (fmtFpExpStr t' e') ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     BigBufOwn (ab 0 + 464#64) rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitE
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - (fmtFpExpStr t' e').length)),
       Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 wVal] := by
  let bigBase := ab 0 + 464#64
  have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
  let expBytes := fmtFpExpStr t' e'
  let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
  have hZeffLt : zEffIdx ≤ 1844 := by dsimp [zEffIdx]; split <;> omega
  have hBigNat : bigBase.toNat = (ab 0).toNat + 464 := by
    dsimp only [bigBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12 := fmtFpExpStr_length_bounds t' e' heAbs
  -- Downgrade `[ab 0 + 288..292)` (`ptsToU32`) + `[ab 0 + 292..296)` (`ptsToUninit 4`) → `ptsToUninit 8`.
  have hSlot288 : (ptsToU32 (ab 0 + 288#64) .full u288 ∗ ptsToUninit (ab 0 + 292#64) 4) ⊢
      |==> ptsToUninit (ab 0 + 288#64) 8 := by
    refine Entails.trans (sepConj_mono (AtomSep.ptsToU32_to_uninit (ab 0 + 288#64) u288) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    exact AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 (ab 0 + 288#64) .full u288 ∗ ptsToUninit (ab 0 + 292#64) 4) ∗
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono hSlot288 (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_349)
  -- `b349`: compute `zEffPtr`, store at `[ab 0 + 288]`, check `pVal` bit 31 = 0 → `b350` → `b351`.
  unfold CoreFpWpBlk
  prog_steps_block
  have hZeffSel :
      (if (bigBase + BitVec.ofNat 64 (4 * aIdx)).ult (bigBase + BitVec.ofNat 64 (4 * zIdx)) = true
       then bigBase + BitVec.ofNat 64 (4 * zIdx)
       else bigBase + BitVec.ofNat 64 (4 * aIdx) + 4#64) =
      bigBase + BitVec.ofNat 64 (4 * zEffIdx) := by
    rw [bv64_add_ult_iff bigBase (by omega) (by omega),
        bv64_add_ofNat_eq bigBase (4 * aIdx) 4]
    dsimp [zEffIdx]
    by_cases h : aIdx < zIdx
    · simp [h, show 4 * aIdx < 4 * zIdx by omega]
    · simp [h, show ¬(4 * aIdx < 4 * zIdx) by omega, show 4 * aIdx + 4 = 4 * (aIdx + 1) by omega]
  have hPBit0 : (pVal &&& 2147483648#64) = 0#64 := bv32_bit31_zero_of_lt hPVal (by omega)
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  rw [hZeffSel, hPBit0, hMagic]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- `b350` → `b351` (first iteration: `d = aIdx`).
  prog_steps_block
  let v32 : BitVec 32 := limbs.headD 0#32
  have hvLt : v32.toNat < BASE := by
    cases limbs with
    | nil => simp [v32, BASE]
    | cons l0 rest => exact hLimbsLt l0 (by simp)
  have hFocus := bigBufOwn_read_e_head bigBase rIdx aIdx zIdx zPad limbs (by omega) hAZ hLen
  refine Entails.trans (by sep_perm : _ ⊢
      BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
  refine Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full v32 ∗
      ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full v32 -∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) ∗
       printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full v32 -∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) ∗
       ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full v32) ∗
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  -- `firstDs = fmtU32MinDigits v32.toNat` (`1 ≤ firstDs.length ≤ 9`).
  let firstDs : List (BitVec 8) := fmtU32MinDigits v32.toNat
  have hFdBounds : 1 ≤ firstDs.length ∧ firstDs.length ≤ 9 := fmtU32MinDigits_length_bounds hvLt
  have hAt356 := b356_e_head_emit_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
    (ab := ab) (post := post) (cnt := cnt) (p' := p') (rIdx := rIdx) (aIdx := aIdx) (zIdx := zIdx)
    (zPad := zPad) (sPtr := sPtr) (fp := fp) (pVal := pVal) (wVal := wVal) (v8 := v8)
    (td := td) (acc := acc) (fl := fl) (t' := t') (e' := e') (limbs := limbs) (F := F)
    hab hBigNoWrap haLt hzLt hAZ hLen hLimbsLt hPVal hPLt heAbs hEnd
  dsimp only at hAt356
  -- Dispatch `v32 = 0` (`b355`) vs `v32 ≠ 0` (`b352 → b353 → b354`).
  by_cases hv0 : v32 = 0#32
  · simp only [hv0, beq_self_eq_true, ↓reduceIte]
    have hFd0 : firstDs = [0x30#8] := by simp [firstDs, hv0, fmtU32MinDigits_zero]
    have hCarve := uninit_carve_last_byte (ab 0 + 427#64) 8
    rw [bv64_add_ofNat_eq (ab 0) 427 8] at hCarve
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + 427#64) 9 ∗
        (BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
         printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    prog_steps_block
    have hLen1 : firstDs.length = 1 := by simp [hFd0]
    refine Entails.trans (by rw [hFd0]; sep_perm : _ ⊢
        ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
        printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
        ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
        ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
    have hLen1' : (fmtU32MinDigits (limbs.headD 0#32).toNat).length = 1 := hLen1
    rw [hLen1]; rw [hLen1'] at hAt356
    exact hAt356
  · have hvPos : 0 < v32.toNat :=
      Nat.pos_of_ne_zero (fun h => hv0 (BitVec.eq_of_toNat_eq (by simpa using h)))
    have hBeq0 : (v32 == 0#32) = false := by simp [hv0]
    simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hV64 : BitVec.zeroExtend 64 v32 = BitVec.ofNat 64 v32.toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    have hFdPos : firstDs = fmtDecDigitsRaw v32.toNat := fmtU32MinDigits_pos hvPos hvLt
    rw [hV64]
    have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 436) .full ([] : List (BitVec 8)) = emp := by
      simp [ptsTo_nil]
    refine Entails.trans (by simp only [List.length_nil, Nat.sub_zero, hEmp]; sep_perm : _ ⊢
        ptsToUninit (ab 0 + 427#64) (9 - ([] : List (BitVec 8)).length) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - ([] : List (BitVec 8)).length)) .full [] ∗
        (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
    refine b353_fmt_u_loop_ok v32.toNat [] hvPos hvLt (by rw [← hFdPos]; simp; omega) ?_
    simp only [List.length_nil, Nat.add_zero, List.append_nil, ← hFdPos]
    exact Entails.trans (by sep_perm) hAt356


end VerifiedLibraries.Musl.Snprintf.Zig
