/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEmitBase

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpRoundTail
import VerifiedLibraries.Musl.Proofs.Pure.SnprintfDecimal
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEmitF
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEmitE

/-!
# Phase 5: Decimal-Float Emission (`b302..b374` → `bLoop`) for Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEmit`)

Verifies the complete emission phase of inlined musl `fmt_fp` inside `zigPrintfCore`
(`b302`, `0x15e0` through `bFloatEmitEnd = 374`, `0x1a88`, returning to `bLoop = 1`, `0x00cc`)
on ProofLib V5 (`MidProg` / `CoreFpWpBlk`):
- Part 1 (`b302..b318`): length/overflow guards, exponent formatting into `ebuf` (`[ab 0 + 415..427)`),
  leading space pad, prefix `__fwritex`, and zero pad.
- Part 2 (`bFloatEmitF = 319 .. b348, b372..b373`): `%f`/`%F` integer limbs, optional `'.'`,
  fractional limbs, and trailing zero pad (`fmtFpBodyF`).
- Part 3 (`bFloatEmitE = 349 .. b371`): `%e`/`%E` leading digit, optional `'.'`, mantissa digits,
  trailing zero pad, and exponent string (`fmtFpBodyE`).
- Part 4 (`bFloatEmitEnd = 374`): trailing space pad, `max(w, l)` return count, `coreMagic10`
  reload, `BigBufOwn` + `FloatFrameActive` reclamation back to `CoreFrameLoop`, and handoff to
  `bLoop`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AsmCore Arm64.Process AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Pure.FmtFp

/-! ### Section 7: Part 1 (`b302..b318`) & Top-Level `core_fp_emit_slots_ok` / `core_fp_emit_ok` -/

private theorem bv64_add_sub2 (base : BitVec 64) (a : Nat) (ha : 2 ≤ a) :
    (base + BitVec.ofNat 64 a) + 18446744073709551614#64 = base + BitVec.ofNat 64 (a - 2) := by
  have h2 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - 2) + 2#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [h2, BitVec.add_assoc, BitVec.add_assoc]
  have hz : (2#64 : BitVec 64) + 18446744073709551614#64 = 0#64 := by decide
  rw [hz, BitVec.add_zero]

private theorem bv32_xor_int32Max {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.ofNat 32 n ^^^ 2147483647#32 = BitVec.ofNat 32 (2 ^ 31 - 1 - n) := by
  have hMaskToNat : (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 := by
    rw [show (2147483647#32 : BitVec 32) = BitVec.ofNat 32 2147483647 from rfl, BitVec.toNat_ofNat]
  have hMaskBit : ∀ i, i < 32 → (2147483647#32 : BitVec 32).getLsbD i = decide (i < 31) := by
    intro i hi
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hMaskToNat, Nat.testBit_two_pow_sub_one]
  have hn31 : (BitVec.ofNat 32 n).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp only [show (31 : Nat) < 32 by omega, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : n / 2 ^ 31 = 0 := Nat.div_eq_of_lt hn
    simp [hdiv]
  have hEq : BitVec.ofNat 32 n ^^^ 2147483647#32 = (~~~(BitVec.ofNat 32 n)) &&& 2147483647#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and, hMaskBit i hi]
    by_cases h31 : i < 31
    · simp only [h31, decide_true]; cases (BitVec.ofNat 32 n).getLsbD i <;> rfl
    · have hi31 : i = 31 := by omega
      subst hi31; simp only [Nat.lt_irrefl, decide_false, hn31]; rfl
  rw [hEq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hMaskToNat, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_not,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv32_ofInt_toInt_eq {e : Int} (he : e.natAbs < 2 ^ 31) :
    (BitVec.ofInt 32 e).toInt = e := by
  rw [BitVec.toInt_ofInt]
  have h1 : -(2 ^ 31 : Int) ≤ e := by omega
  have h2 : e < 2 ^ 31 := by omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_and_not_ashr31 (e : Int) (he : e.natAbs < 2 ^ 31) :
    (BitVec.ofInt 32 e &&& ~~~(BitVec.sshiftRight (BitVec.ofInt 32 e) 31)) =
      BitVec.ofNat 32 (if e < 0 then 0 else e.toNat) := by
  have hToInt := bv32_ofInt_toInt_eq he
  by_cases hneg : e < 0
  · simp only [hneg, ↓reduceIte]
    have hMsb : (BitVec.ofInt 32 e).msb = true := by
      rw [BitVec.msb_eq_toInt]; simp [hToInt, hneg]
    have hSshr : BitVec.sshiftRight (BitVec.ofInt 32 e) 31 = BitVec.allOnes 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes]
      simp only [hi, decide_true, show ¬(32 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
      by_cases h0 : i = 0
      · subst h0; simp only [Nat.add_zero, show (31 : Nat) < 32 by omega, ↓reduceIte]
        simpa [BitVec.msb_eq_getLsbD_last] using hMsb
      · simp [show ¬(31 + i < 32) by omega, hMsb]
    rw [hSshr]; simp
  · simp only [hneg, ↓reduceIte]
    have hMsb : (BitVec.ofInt 32 e).msb = false := by
      rw [BitVec.msb_eq_toInt]; simp [hToInt]; omega
    have hSshr : BitVec.sshiftRight (BitVec.ofInt 32 e) 31 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero]
      by_cases h0 : i = 0
      · subst h0; simp only [show ¬(32 ≤ 0) by omega, decide_false, Bool.not_false, Bool.true_and,
          Nat.add_zero, show (31 : Nat) < 32 by omega, ↓reduceIte]
        simpa [BitVec.msb_eq_getLsbD_last] using hMsb
      · simp [hMsb, show ¬(31 + i < 32) by omega]
    rw [hSshr]; simp only [BitVec.not_zero, BitVec.and_allOnes]
    have heNat : e = (e.toNat : Int) := by omega
    rw [heNat]; rfl

/-- Exponent digit-conversion loop (`b308` → `b309` → `b311`) into `ebuf` `[ab 0 + 415..427)`. -/
private theorem b308_ebuf_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x0 x21 x23 x25 x29 x19 x8 x28 x20 x22 x15 x16 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} :
    ∀ (n : Nat) (accBuf : List (BitVec 8)),
      0 < n → n < 2 ^ 31 → (fmtDecDigitsRaw n).length + accBuf.length ≤ 10 →
      (ptsToUninit (ab 0 + 415#64) (12 - ((fmtDecDigitsRaw n).length + accBuf.length)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - ((fmtDecDigitsRaw n).length + accBuf.length))) .full
         (fmtDecDigitsRaw n ++ accBuf) ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 311
         [Val.int .w64 x0, Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - ((fmtDecDigitsRaw n).length + accBuf.length))),
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 x19, Val.int .w64 x8,
          Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - ((fmtDecDigitsRaw n).length + accBuf.length))),
          Val.int .w64 x15, Val.int .w64 x16, Val.int .w64 x26, Val.int .w64 x24]) →
      (ptsToUninit (ab 0 + 415#64) (12 - accBuf.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)) .full accBuf ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 308
         [Val.int .w64 x0, Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)),
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 x19, Val.int .w64 x8,
          Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)),
          Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 10#64, Val.int .w64 coreMagic10,
          Val.int .w64 x15, Val.int .w64 x16, Val.int .w64 x26, Val.int .w64 x24]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro accBuf hnPos hnLt hRoom hCont
    have hn20 : n < 10 ^ 20 := by omega
    have hRawStep := fmtDecDigitsRaw_pos_step hnPos hn20
    have hLenPos : 1 ≤ (fmtDecDigitsRaw n).length := by rw [hRawStep]; simp
    have hCarve : ptsToUninit (ab 0 + 415#64) (12 - accBuf.length) ⊢
        ptsToUninit (ab 0 + 415#64) (12 - (accBuf.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1))) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 415#64) (12 - (accBuf.length + 1))
      rw [show 12 - (accBuf.length + 1) + 1 = 12 - accBuf.length by omega,
          bv64_add_ofNat_eq (ab 0) 415 (12 - (accBuf.length + 1)),
          show 415 + (12 - (accBuf.length + 1)) = 427 - (accBuf.length + 1) by omega] at h1
      exact h1
    have hAddrSub : (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1)) := by
      rw [bv64_add_sub1 (ab 0) (427 - accBuf.length) (by omega),
          show 427 - accBuf.length - 1 = 427 - (accBuf.length + 1) by omega]
    have hAddrSub1 : (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)) - 1#64 =
        ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1)) := by
      rw [show (1#64 : BitVec 64) = -18446744073709551615#64 by decide, BitVec.sub_neg]
      exact hAddrSub
    have hDiv := umulh_coreMagic10_shr3 (n := n) (by omega)
    have hDig := bv32_rem10_or48_trunc8 (n := n) (by omega)
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hAddrSub, hAddrSub1] at *
    have hPre := ptsTo_prepend_byte (ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1)))
      (BitVec.ofNat 8 (48 + n % 10)) accBuf
    rw [bv64_add_ofNat_eq (ab 0) (427 - (accBuf.length + 1)) 1,
        show 427 - (accBuf.length + 1) + 1 = 427 - accBuf.length by omega] at hPre
    rw [hDiv, hDig]
    have hUlt : (9#64 : BitVec 64).ult (BitVec.ofNat 64 n) = decide (9 < n) :=
      bv64_ult_of_lt (by decide) (by omega)
    rw [hUlt]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)) .full accBuf) ∗
        (ptsToUninit (ab 0 + 415#64) (12 - (accBuf.length + 1)) ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPre (Entails.refl _)) ?_
    by_cases hgt9 : 9 < n
    · simp only [hgt9, decide_true, ↓reduceIte]
      have hqPos : 0 < n / 10 := by omega
      have hqLt : n / 10 < n := Nat.div_lt_self hnPos (by decide)
      have hLenEq : (fmtDecDigitsRaw (n / 10)).length + (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length =
          (fmtDecDigitsRaw n).length + accBuf.length := by
        rw [hRawStep]; simp; omega
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 415#64) (12 - (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length)) .full
            (BitVec.ofNat 8 (48 + n % 10) :: accBuf) ∗ F) ?_
      refine ih (n / 10) hqLt (BitVec.ofNat 8 (48 + n % 10) :: accBuf) hqPos (by omega) (by omega) ?_
      rw [hLenEq]
      have hApp : fmtDecDigitsRaw (n / 10) ++ BitVec.ofNat 8 (48 + n % 10) :: accBuf =
          fmtDecDigitsRaw n ++ accBuf := by rw [hRawStep]; simp
      rw [hApp]; exact hCont
    · simp only [hgt9, decide_false, Bool.false_eq_true, ↓reduceIte]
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

/-- Minimum-2-digit exponent zero-pad loop (`b313` → `b314`) into `ebuf` `[ab 0 + 425..427)`. -/
private theorem b313_ebuf_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x0 x21 x23 x25 x29 x19 x8 x28 x20 x22 x15 x16 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} :
    ∀ (k : Nat) (accBuf : List (BitVec 8)),
      k + accBuf.length = 2 → 1 ≤ k →
      (ptsToUninit (ab 0 + 415#64) 10 ∗
       ptsTo (ab 0 + 425#64) .full (List.replicate k 0x30#8 ++ accBuf) ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 314
         [Val.int .w64 x0, Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
          Val.int .w64 (ab 0 + 425#64), Val.int .w64 x29, Val.v128 v8, Val.int .w64 x19,
          Val.int .w64 x8, Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
          Val.int .w64 x15, Val.int .w64 x16, Val.int .w64 x26, Val.int .w64 x24]) →
      (ptsToUninit (ab 0 + 415#64) (10 + k) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (425 + k)) .full accBuf ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 313
         [Val.int .w64 x0, Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (425 + k)), Val.int .w64 x29, Val.v128 v8,
          Val.int .w64 x19, Val.int .w64 x8, Val.int .w64 x28, Val.int .w64 x20,
          Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 accBuf.length), Val.int .w64 0x30#64,
          Val.int .w64 x15, Val.int .w64 x16, Val.int .w64 x26, Val.int .w64 x24]) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k' ih =>
    intro accBuf hSum _ hCont
    have hCarve := uninit_carve_last_byte (ab 0 + 415#64) (10 + k')
    rw [bv64_add_ofNat_eq (ab 0) 415 (10 + k'), show 415 + (10 + k') = 425 + k' by omega] at hCarve
    have hAddrSub : (ab 0 + BitVec.ofNat 64 (425 + (k' + 1))) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (425 + k') := by
      rw [bv64_add_sub1 (ab 0) (425 + (k' + 1)) (by omega), show 425 + (k' + 1) - 1 = 425 + k' by omega]
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hAddrSub] at *
    have hPre := ptsTo_prepend_byte (ab 0 + BitVec.ofNat 64 (425 + k')) 0x30#8 accBuf
    rw [bv64_add_ofNat_eq (ab 0) (425 + k') 1, show 425 + k' + 1 = 425 + (k' + 1) by omega] at hPre
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (425 + k')) .full [0x30#8] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (425 + (k' + 1))) .full accBuf) ∗
        (ptsToUninit (ab 0 + 415#64) (10 + k') ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPre (Entails.refl _)) ?_
    cases k' with
    | zero =>
      have hLen1 : accBuf.length = 1 := by omega
      rw [hLen1]
      simp only [show (1#64 + 1#64 : BitVec 64).slt 2#64 = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.zero_add, List.replicate_one, List.singleton_append] at hCont
      exact Entails.trans (by sep_perm) hCont
    | succ k'' =>
      have hLen0 : accBuf.length = 0 := by omega
      have hK0 : k'' = 0 := by omega
      subst hK0; rw [hLen0]
      simp only [show (0#64 + 1#64 : BitVec 64).slt 2#64 = true by decide, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 415#64) (10 + 1) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (425 + 1)) .full (0x30#8 :: accBuf) ∗ F) ?_
      have hRec := ih (0x30#8 :: accBuf) (by simp; omega) (by omega)
        (by simpa [show List.replicate 1 0x30#8 ++ 0x30#8 :: accBuf = List.replicate 2 0x30#8 ++ accBuf from rfl] using hCont)
      simpa [hLen0] using hRec

/-- Shared prefix/padding sequence (`b315..b318`) dispatching into `b319` (`%f`/`%F`) or
    `b349` (`%e`/`%E`). -/
private theorem b315_prefix_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx : Nat}
    {sPtr x27 fp pVal wVal prefixPtr : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc prefixBytes : List (BitVec 8)} {fl t' : BitVec 32} {w : BitVec 32}
    {baseLen extraLen : Nat} {prefixDq : Dfrac} {F : SepProp}
    (hPlLe : prefixBytes.length ≤ 1)
    (hWVal : BitVec.truncate 32 wVal = w) (hWLt : w.toNat < 2 ^ 31)
    (hLenLt : prefixBytes.length + (baseLen + extraLen) < 2 ^ 31)
    (ht' : t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32)
    (hCont : ∀ (v8' : BitVec 128), v8'.truncate 64 = v8.truncate 64 →
      let l : Nat := prefixBytes.length + (baseLen + extraLen)
      let accPre : List (BitVec 8) :=
        acc ++
        List.replicate (zigPadLen w (BitVec.ofNat 32 l) fl) 0x20#8 ++
        prefixBytes ++
        List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) 0x30#8
      let preRes : SepProp :=
        sc.fileOwn true accPre ∗
        ptsTo prefixPtr prefixDq prefixBytes ∗
        ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
        ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
        ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU32 (ab 0 + 104#64) .full fl ∗
        ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
        ptsToUninit (ab 0 + 292#64) 4 ∗ F
      if (t' ||| 0x20#32) = 0x66#32 then
        preRes ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitF
            [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
             Val.int .w64 fp, Val.v128 v8',
             Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
             Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
             Val.int .w64 pVal, Val.int .w64 wVal]
      else
        preRes ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitE
            [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
             Val.int .w64 x27, Val.int .w64 fp, Val.v128 v8',
             Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
             Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
             Val.int .w64 pVal, Val.int .w64 wVal]) :
    (sc.fileOwn td acc ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 288#64) 8 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 315
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 x27, Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       Val.int .w64 (BitVec.ofNat 64 baseLen),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 (BitVec.ofNat 64 extraLen),
       Val.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 p' ||| (fl &&& 8#32))),
       Val.int .w64 (BitVec.zeroExtend 64 (t' &&& 4294967263#32)),
       Val.int .w64 wVal] := by
  let bodyLen : Nat := baseLen + extraLen
  let l : Nat := prefixBytes.length + bodyLen
  -- Split `ptsToUninit (ab 0 + 288#64) 8` into `4 + 4` for `b316`'s `.w32` store.
  have hSplit288 : ptsToUninit (ab 0 + 288#64) 8 ⊢
      ptsToUninit (ab 0 + 288#64) 4 ∗ ptsToUninit (ab 0 + 292#64) 4 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 288#64) 8 ∗
      (sc.fileOwn td acc ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToUninit (ab 0 + 108#64) 4 ∗ F)) ?_
  refine Entails.trans (sepConj_mono hSplit288 (Entails.refl _)) ?_
  -- `b315`: overflow check `bodyLen > pl ^^^ 0x7fffffff` is FALSE.
  unfold CoreFpWpBlk
  prog_steps_block
  have hSumBody : BitVec.truncate 32 (BitVec.ofNat 64 extraLen) +
      BitVec.truncate 32 (BitVec.ofNat 64 baseLen) = BitVec.ofNat 32 bodyLen := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, bodyLen]; omega
  rw [hSumBody, bv32_xor_int32Max (by omega : prefixBytes.length < 2 ^ 31)]
  have hNoOvf : (BitVec.ofNat 32 (2 ^ 31 - 1 - prefixBytes.length)).slt (BitVec.ofNat 32 bodyLen) = false := by
    simp only [BitVec.slt,
      bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 (2 ^ 31 - 1 - prefixBytes.length)).toNat < 2 ^ 31),
      bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 bodyLen).toNat < 2 ^ 31),
      BitVec.toNat_ofNat, Int.ofNat_eq_natCast, decide_eq_false_iff_not]
    omega
  rw [hNoOvf]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- `b316`: spill `rPtr` (`+96`), `w15` (`+288`), `l` (`+108`), call `pad(' ', w, l, fl)`.
  prog_steps_block
  have hL32 : BitVec.ofNat 32 bodyLen + BitVec.ofNat 32 prefixBytes.length = BitVec.ofNat 32 l := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, l]; omega
  rw [hL32]
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc td acc 0x20#8 w (BitVec.ofNat 32 l) fl) => _
  · refine ⟨rfl, rfl, ?_, bv32_trunc_zext64 _, bv32_trunc_zext64 _, hWLt, ?_⟩
    · simpa using hWVal
    · simp only [BitVec.toNat_ofNat]; omega
  let td1 : Bool := td || decide (0 < zigPadLen w (BitVec.ofNat 32 l) fl)
  let acc1 : List (BitVec 8) := acc ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) fl) 0x20#8
  change sc.fileOwn td1 acc1 ∗
      ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
      ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
      ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗ _ ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn td1 acc1 ∗
      (ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 292#64) 4 ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td1 acc1) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1) ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 292#64) 4 ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
      ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
      ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
      ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
      ptsToUninit (ab 0 + 292#64) 4 ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  -- `b317`: load `prefixPtr` from `[ab 0 + 80]`, call `__fwritex(prefixPtr, pl, f)`.
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc prefixPtr prefixDq td1 acc1 prefixBytes) => _r0
  · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · have := prefixPtr.isLt; omega
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      (sc.fileOwn true (acc1 ++ prefixBytes) ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 292#64) 4 ∗ F) ∗
      ⌜_r0 = BitVec.ofNat 64 prefixBytes.length⌝) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  -- `b318`: load `fl` (`+104`) and `l` (`+108`), call `pad('0', w, l, fl ^^^ 0x10000)`.
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc true (acc1 ++ prefixBytes)
      0x30#8 w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) => _
  · refine ⟨rfl, rfl, ?_, bv32_trunc_zext64 _, bv32_trunc_zext64 _, hWLt, ?_⟩
    · simpa using hWVal
    · simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  change sc.fileOwn (true || decide (0 < zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)))
      (acc1 ++ prefixBytes ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) 0x30#8) ∗ _ ⊢ _
  simp only [Bool.true_or]
  rcases ht' with rfl | rfl | rfl | rfl
  · simp only [show (0x66#32 &&& 4294967263#32 != 70#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hC := hCont
    simp only [show (0x66#32 ||| 0x20#32) = 0x66#32 by decide, ↓reduceIte] at hC
    exact Entails.trans (by sep_perm) (hC _ (by apply Eq.trans; assumption; apply Eq.trans <;> assumption))
  · simp only [show (0x46#32 &&& 4294967263#32 != 70#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hC := hCont
    simp only [show (0x46#32 ||| 0x20#32) = 0x66#32 by decide, ↓reduceIte] at hC
    exact Entails.trans (by sep_perm) (hC _ (by apply Eq.trans; assumption; apply Eq.trans <;> assumption))
  · simp only [show (0x65#32 &&& 4294967263#32 != 70#32) = true by decide, ↓reduceIte]
    have hC := hCont
    simp only [show ¬((0x65#32 ||| 0x20#32) = 0x66#32) by decide, ↓reduceIte] at hC
    exact Entails.trans (by sep_perm) (hC _ (by apply Eq.trans; assumption; apply Eq.trans <;> assumption))
  · simp only [show (0x45#32 &&& 4294967263#32 != 70#32) = true by decide, ↓reduceIte]
    have hC := hCont
    simp only [show ¬((0x45#32 ||| 0x20#32) = 0x66#32) by decide, ↓reduceIte] at hC
    exact Entails.trans (by sep_perm) (hC _ (by apply Eq.trans; assumption; apply Eq.trans <;> assumption))

/-- Minimal-footprint Phase 5 emit theorem (`b302` → `bLoop = 1`): consumes only the exact
    active emit stack slots (`+80`, `+92`, `+96`, `+104`, `+108..116`, `+216`, `+240`, `+288..296`,
    `+415..436`), `BigBufOwn`, `printfCoreFpRodataMem`, `prefixPtr`, and `sc.fileOwn`, reclaiming
    all mutated slots and `BigBufOwn` via `hReclaim` before handing off to `bLoop`. -/
public theorem core_fp_emit_slots_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zMemIdx : Nat}
    {tVal sPtr x27Init fp pVal altVal wVal eVal prefixPtr : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc prefixBytes : List (BitVec 8)} {fl t' w : BitVec 32} {e' : Int}
    {limbs memLimbs : List (BitVec 32)} {prefixDq : Dfrac} {F F' : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hrLt : rIdx < 1844) (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (_hzMemLt : zMemIdx ≤ 1844)
    (hLimbsLt : LimbsLtBase limbs)
    (hZRel :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      ((t' ||| 0x20#32) = 0x66#32 ∧ limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hMemCov : (t' ||| 0x20#32) = 0x66#32 → aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)
    (hE : (limbs = [] → rIdx ≤ aIdx ∧ e' ≤ 0 ∧ ((t' ||| 0x20#32) ≠ 0x66#32 → e' = 0)) ∧
      (∀ l0 rest, limbs = l0 :: rest → 0 < l0.toNat ∧ e' = fmtFpCalcE aIdx rIdx limbs))
    (ht' : t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32)
    (hTVal : BitVec.truncate 32 tVal = t')
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hAltVal : BitVec.truncate 32 altVal = fl &&& 8#32)
    (hWVal : BitVec.truncate 32 wVal = w)
    (hEVal : BitVec.truncate 32 eVal = BitVec.ofInt 32 e')
    (hPlLe : prefixBytes.length ≤ 1)
    (hFlNorm : flPadMask fl ≠ 0x12000#32)
    (heAbs : e'.natAbs < 2 ^ 31)
    (hNoOvf : p' + (if e' < 0 then 0 else e'.toNat) + 20 < 2 ^ 31)
    (hWLt : w.toNat < 2 ^ 31)
    (hReclaim :
      (printfCoreFpRodataMem symAddr ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToUninit (ab 0 + 80#64) 8 ∗
       ptsToUninit (ab 0 + 92#64) 4 ∗
       ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 108#64) 4 ∗
       ptsToUninit (ab 0 + 112#64) 4 ∗
       ptsToUninit (ab 0 + 288#64) 8 ∗
       ptsToUninit (ab 0 + 415#64) 12 ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       ptsToUninit (ab 0 + 464#64) 7376 ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let body :=
        if (t' ||| 0x20#32) = 0x66#32 then fmtFpBodyF rIdx aIdx p' fl limbs
        else fmtFpBodyE p' fl t' e' limbs
      let outBytes := fmtFpPadWrap w fl prefixBytes body
      (sc.fileOwn true (acc ++ outBytes) ∗ F') ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr outBytes.length fp v8')) :
    (printfCoreFpRodataMem symAddr ∗
     sc.fileOwn td acc ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 112#64) 4 ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToUninit (ab 0 + 288#64) 8 ∗
     ptsToUninit (ab 0 + 415#64) 12 ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEntry
      (coreFpEmitArgs tVal cnt sc.fAddr sPtr x27Init fp v8
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx))
        pVal altVal wVal eVal) := by
  let bigBase := ab 0 + 464#64
  refine Entails.trans (by sep_perm : _ ⊢
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToUninit (ab 0 + 108#64) 4 ∗
       ptsToUninit (ab 0 + 112#64) 4 ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToUninit (ab 0 + 288#64) 8 ∗
       ptsToUninit (ab 0 + 415#64) 12 ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗ F) ∗
      BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ?_
  refine bigBufOwn_extract_noWrap (fun hBigNoWrap => ?_)
  let body :=
    if (t' ||| 0x20#32) = 0x66#32 then fmtFpBodyF rIdx aIdx p' fl limbs
    else fmtFpBodyE p' fl t' e' limbs
  let outBytes := fmtFpPadWrap w fl prefixBytes body
  let pPart : Nat := if p' = 0 ∧ (fl &&& flAltForm) = 0#32 then 0 else 1 + p'
  have hOrZero : ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32) =
      decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) := by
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
  -- `b302`: store `fl &&& 8` at `[ab 0 + 112]`, overflow check on `p'` is FALSE → `b303`.
  unfold CoreFpWpBlk bFloatEmitEntry coreFpEmitArgs
  prog_steps_block
  rw [hPVal, hAltVal]
  change ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ _ ⊢ _
  have hNoOvf302 :
      (if ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) != 0#32) = true
       then 2147483645#32 else 2147483646#32).slt (BitVec.ofNat 32 p') = false := by
    have hPToInt : (BitVec.ofNat 32 p').toInt = (p' : Int) := by
      rw [bv32_toInt_of_lt (by simp; omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p' < 2 ^ 32), Int.ofNat_eq_natCast]
    split
    · simp only [BitVec.slt, hPToInt, decide_eq_false_iff_not]
      have hC : (2147483645#32 : BitVec 32).toInt = 2147483645 := rfl
      rw [hC]; omega
    · simp only [BitVec.slt, hPToInt, decide_eq_false_iff_not]
      have hC : (2147483646#32 : BitVec 32).toInt = 2147483646 := rfl
      rw [hC]; omega
  rw [hNoOvf302]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- `b303`: compute `x8 = 1 + pPart`, `x16 = t' &&& 0xffffffdf`, dispatch `%f`/`%F` vs `%e`/`%E`.
  prog_steps_block
  rw [hTVal, hPVal]
  have hBaseX8 :
      BitVec.zeroExtend 64
        ((if ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32) = true
          then BitVec.ofNat 32 p' else BitVec.ofNat 32 p' + 1#32) + 1#32) =
      BitVec.ofNat 64 (1 + pPart) := by
    rw [hOrZero]
    by_cases hno : p' = 0 ∧ (fl &&& flAltForm) = 0#32
    · obtain ⟨hp0, hfl0⟩ := hno
      simp [pPart, hp0, hfl0]
    · simp only [↓reduceIte, pPart, hno]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [hBaseX8]
  -- Split on `%f`/`%F` vs `%e`/`%E`.
  by_cases hIsF : (t' ||| 0x20#32) = 0x66#32
  · -- `%f`/`%F` path: `b304` → `b305` → `b315..b318` → `b319` (`core_fp_emit_f_ok`) → `b374` (`core_fp_emit_end_ok`).
    have hT70 : (t' &&& 4294967263#32) = 70#32 := by
      rcases ht' with rfl | rfl | rfl | rfl <;> simp at hIsF ⊢
    rw [hT70]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    -- `b304`: overflow check `e' > (1 + pPart) ^^^ 0x7fffffff` is FALSE → `b305`.
    prog_steps_block
    rw [hEVal]
    have hTruncBase : BitVec.truncate 32 (BitVec.ofNat 64 (1 + pPart)) = BitVec.ofNat 32 (1 + pPart) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hTruncBase, bv32_xor_int32Max (by dsimp [pPart]; split <;> omega : 1 + pPart < 2 ^ 31)]
    have hNoOvf304 :
        (BitVec.ofNat 32 (2 ^ 31 - 1 - (1 + pPart))).slt (BitVec.ofInt 32 e') = false := by
      have hPPLt : 1 + pPart < 2 ^ 31 - 18 := by dsimp [pPart]; split <;> omega
      have hMod : (2 ^ 31 - 1 - (1 + pPart)) % 2 ^ 32 = 2 ^ 31 - 1 - (1 + pPart) := by omega
      simp only [BitVec.slt, bv32_ofInt_toInt_eq heAbs,
        bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega :
          (BitVec.ofNat 32 (2 ^ 31 - 1 - (1 + pPart))).toNat < 2 ^ 31),
        BitVec.toNat_ofNat, hMod, Int.ofNat_eq_natCast, decide_eq_false_iff_not]
      dsimp [pPart] at hPPLt ⊢
      by_cases hneg : e' < 0
      · omega
      · have hNoOvfPos : p' + e'.toNat + 20 < 2 ^ 31 := by simpa [hneg] using hNoOvf
        have hE' : e' = (e'.toNat : Int) := by omega
        rw [hE']; split <;> omega
    rw [hNoOvf304]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- `b305`: `x9 = max(e', 0)` → `b315`.
    prog_steps_block
    rw [hEVal, bv32_and_not_ashr31 e' heAbs]
    let eNonneg : Nat := if e' < 0 then 0 else e'.toNat
    have hZextE : BitVec.zeroExtend 64 (BitVec.ofNat 32 eNonneg) = BitVec.ofNat 64 eNonneg := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hZextE]
    have hBodyF : body = fmtFpBodyF rIdx aIdx p' fl limbs := by simp [body, hIsF]
    have hBodyFLen : (fmtFpBodyF rIdx aIdx p' fl limbs).length = (1 + pPart) + eNonneg := by
      rw [fmtFpBodyF_length rIdx aIdx p' fl e' limbs hLimbsLt
        ⟨fun h => let ⟨h1, h2, _⟩ := hE.1 h; ⟨h1, h2⟩, hE.2⟩]
      dsimp [pPart, eNonneg]; omega
    have hZRelF :
        (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
          memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
        (limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧ zMemIdx = aIdx + memLimbs.length) := by
      rcases hZRel with h1 | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    -- `b315..b318`: prefix & leading pad → `b319`.
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn td acc ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
        ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
        ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
        ptsToUninit (ab 0 + 96#64) 8 ∗
        ptsToU32 (ab 0 + 104#64) .full fl ∗
        ptsToUninit (ab 0 + 108#64) 4 ∗
        ptsToUninit (ab 0 + 288#64) 8 ∗
        (printfCoreFpRodataMem symAddr ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 415#64) 12 ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    rw [← hT70]
    refine b315_prefix_pad_ok (p' := p') (rIdx := rIdx) (aIdx := aIdx) (zIdx := zIdx)
      (baseLen := 1 + pPart) (extraLen := eNonneg)
      hPlLe hWVal hWLt (by dsimp [pPart, eNonneg]; split <;> omega) ht' ?_
    intro v8_1 hv8_1
    simp only [hIsF, ↓reduceIte]
    let l : Nat := prefixBytes.length + ((1 + pPart) + eNonneg)
    have hlEq : l = prefixBytes.length + body.length := by rw [hBodyF, hBodyFLen]
    let accPreF : List (BitVec 8) :=
      acc ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) fl) 0x20#8 ++
      prefixBytes ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) 0x30#8
    -- `b319` (`core_fp_emit_f_ok`) → `b374` (`core_fp_emit_end_ok`) → `bLoop (1)`.
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗
        sc.fileOwn true accPreF ∗
        ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
        (ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
         ptsToU32 (ab 0 + 104#64) .full fl ∗
         ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToUninit (ab 0 + 292#64) 4 ∗
         ptsToUninit (ab 0 + 415#64) 12 ∗ F)) ?_
    refine core_fp_emit_f_ok hab hBigNoWrap hrLt haLt hzLt hLimbsLt
      (fun h => (hE.1 h).1) hZRelF (hMemCov hIsF) hPVal (by omega) ?_
    intro v8_2 hv8_2
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true (accPreF ++ fmtFpBodyF rIdx aIdx p' fl limbs) ∗
        ptsToU32 (ab 0 + 104#64) .full fl ∗
        ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
        (printfCoreFpRodataMem symAddr ∗
         ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 292#64) 4 ∗
         ptsToUninit (ab 0 + 415#64) 12 ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine core_fp_emit_end_ok (F' := F') hWVal hWLt (by dsimp [l, pPart, eNonneg]; split <;> omega) ?_ ?_
    · -- Reclaim all mutated `%f` slots + `BigBufOwn` via `hReclaim`.
      have hRecSlots :
          (ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
           ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
           ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
           ptsToUninit (ab 0 + 292#64) 4 ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
          |==> (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 92#64) 4 ∗
                ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 4 ∗
                ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 7376) := by
        have h288 : (ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
            ptsToUninit (ab 0 + 292#64) 4) ⊢ |==> ptsToUninit (ab 0 + 288#64) 8 := by
          refine Entails.trans (sepConj_mono (AtomSep.ptsToU32_to_uninit _ _) (Entails.refl _)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          exact AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
        have hP := ProofLib.Arm64.V5.bupd_pair
          (AtomSep.ptsToU64_to_uninit (ab 0 + 80#64) prefixPtr)
          (ProofLib.Arm64.V5.bupd_pair
            (AtomSep.ptsToU32_to_uninit (ab 0 + 92#64) (BitVec.ofNat 32 prefixBytes.length))
            (ProofLib.Arm64.V5.bupd_pair
              (AtomSep.ptsToU64_to_uninit (ab 0 + 96#64) (bigBase + BitVec.ofNat 64 (4 * rIdx)))
              (ProofLib.Arm64.V5.bupd_pair
                (AtomSep.ptsToU32_to_uninit (ab 0 + 112#64) (fl &&& 8#32))
                (ProofLib.Arm64.V5.bupd_pair h288
                  (bigBufOwn_reclaim bigBase rIdx aIdx zMemIdx memLimbs)))))
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
            (ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             (ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
              (ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
               ((ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
                 ptsToUninit (ab 0 + 292#64) 4) ∗
                BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs))))) ?_
        exact Entails.trans hP (bupd_mono (by sep_perm))
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
           ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
           ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
           ptsToUninit (ab 0 + 292#64) 4 ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
          (printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 4 ∗
           ptsToUninit (ab 0 + 415#64) 12 ∗ ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
      refine Entails.trans (sepConj_mono hRecSlots (Entails.refl _)) ?_
      exact AtomSep.goal_bupd_trans _ _ _ (bupd_frame_r _ _) (Entails.trans (by sep_perm) hReclaim)
    · intro v8' hv8'
      have hOutEq :
          accPreF ++ fmtFpBodyF rIdx aIdx p' fl limbs ++
          List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x2000#32)) 0x20#8 =
          acc ++ outBytes := by
        dsimp only [accPreF, outBytes]
        rw [← hBodyF, hlEq, fmtFpPadWrap_eq_zigPad w fl prefixBytes body hWLt
          (by rw [← hlEq]; dsimp [l, pPart, eNonneg]; split <;> omega)]
        simp [List.append_assoc]
      have hOutLen : outBytes.length = max w.toNat l := by
        rw [hlEq]
        exact fmtFpPadWrap_length w fl prefixBytes body hFlNorm hWLt
      simp only [Bool.true_or, hOutEq, ← hOutLen]
      exact hLoop v8' ((hv8'.trans hv8_2).trans hv8_1)
  · -- `%e`/`%E` path: `b306..b314` → `b315..b318` → `b349` (`core_fp_emit_e_ok`) → `b374` (`core_fp_emit_end_ok`).
    have hZRelE :
        zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
          memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32 := by
      rcases hZRel with h1 | ⟨hF, _⟩
      · exact h1
      · exact absurd hF hIsF
    rcases hZRelE with ⟨hzEq, hzLeMem, hMemEq⟩
    let zPad : Nat := zMemIdx - zIdx
    have hAZ : aIdx ≤ zIdx := by omega
    have hLen : limbs.length = zIdx - aIdx := by omega
    have hzMemEq : zMemIdx = zIdx + zPad := by omega
    have hMemEq' : memLimbs = limbs ++ List.replicate zPad 0#32 := hMemEq
    subst hMemEq'
    rw [hzMemEq]
    have hTNe70 : ((t' &&& 4294967263#32) != 70#32) = true := by
      rcases ht' with rfl | rfl | rfl | rfl <;> simp at hIsF ⊢
    rw [hTNe70]; simp only [↓reduceIte]
    -- `b306`: format `|e'|` into `ebuf` `[415..427)` (`e' = 0` → `b310`; `e' ≠ 0` → `b307..b309`) → `b311`.
    prog_steps_block
    rw [hEVal]
    let expDigs : List (BitVec 8) := if e' = 0 then [] else fmtDecDigitsRaw e'.natAbs
    have hDigsLenLe : expDigs.length ≤ 10 := by
      dsimp [expDigs]
      by_cases h0 : e' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact fmtDecDigitsRaw_len_le_of_lt_pow10 10 e'.natAbs (by omega)
    let expBytes : List (BitVec 8) := fmtFpExpStr t' e'
    have hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12 := fmtFpExpStr_length_bounds t' e' heAbs
    -- Common continuation from `b311` once `expDigs` is in `[ab 0 + (427 - expDigs.length) .. ab 0 + 427)`.
    have hAt311 :
        (ptsToUninit (ab 0 + 415#64) (12 - expDigs.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)) .full expDigs ∗
         printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
         ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
         ptsToUninit (ab 0 + 96#64) 8 ∗
         ptsToU32 (ab 0 + 104#64) .full fl ∗
         ptsToUninit (ab 0 + 108#64) 4 ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 288#64) 8 ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 311
          [Val.int .w64 tVal, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr,
           Val.int .w64 sPtr, Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)),
           Val.int .w64 fp, Val.v128 v8, Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
           Val.int .w64 (BitVec.ofNat 64 (1 + pPart)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)), Val.int .w64 pVal,
           Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)),
           Val.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 p' ||| (fl &&& 8#32))),
           Val.int .w64 (BitVec.zeroExtend 64 (t' &&& 4294967263#32)),
           Val.int .w64 wVal, Val.int .w64 eVal] := by
      let expDigs2 : List (BitVec 8) := List.replicate (2 - expDigs.length) 0x30#8 ++ expDigs
      have hDigs2Bounds : 2 ≤ expDigs2.length ∧ expDigs2.length ≤ 10 := by
        dsimp [expDigs2]; simp only [List.length_append, List.length_replicate]; omega
      have hExpBytesEq : expBytes = [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8] ++ expDigs2 := by
        dsimp [expBytes, expDigs2, expDigs]; unfold fmtFpExpStr; dsimp only
        have hAbsEq : (if e' < 0 then (-e').toNat else e'.toNat) = e'.natAbs := by
          by_cases h : e' < 0 <;> simp [h] <;> omega
        rw [hAbsEq]
        by_cases h0 : e' = 0
        · rw [h0]; simp [natToBaseBytes_10_zero]
        · have hPos : 0 < e'.natAbs := by omega
          rw [natToBaseBytes_10_pos e'.natAbs 2 hPos (by omega)]
          simp only [h0, ↓reduceIte]
          by_cases hlt2 : (fmtDecDigitsRaw e'.natAbs).length < 2
          · simp [hlt2]
          · simp [hlt2, show 2 - (fmtDecDigitsRaw e'.natAbs).length = 0 by omega]
      -- Common continuation from `b314` once `expDigs2` is in `[ab 0 + (427 - expDigs2.length) .. ab 0 + 427)`.
      have hAt314 :
          (ptsToUninit (ab 0 + 415#64) (12 - expDigs2.length) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)) .full expDigs2 ∗
           printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
           ptsTo prefixPtr prefixDq prefixBytes ∗
           ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
           ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToU32 (ab 0 + 104#64) .full fl ∗
           ptsToUninit (ab 0 + 108#64) 4 ∗
           ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToUninit (ab 0 + 288#64) 8 ∗
           ptsToUninit (ab 0 + 427#64) 9 ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post 314
            [Val.int .w64 tVal, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr,
             Val.int .w64 sPtr, Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)),
             Val.int .w64 fp, Val.v128 v8, Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
             Val.int .w64 (BitVec.ofNat 64 (1 + pPart)),
             Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
             Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)), Val.int .w64 pVal,
             Val.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 p' ||| (fl &&& 8#32))),
             Val.int .w64 (BitVec.zeroExtend 64 (t' &&& 4294967263#32)),
             Val.int .w64 wVal, Val.int .w64 eVal] := by
        have hExpLenEq : expBytes.length = expDigs2.length + 2 := by
          rw [hExpBytesEq]; simp
        -- Carve 2 bytes `[427 - expBytes.length .. 427 - expDigs2.length)` for `b314`'s coalesced `.w16` store (`t'` + sign).
        have hCarve2 : ptsToUninit (ab 0 + 415#64) (12 - expDigs2.length) ⊢
            ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) 2 := by
          have hS : ptsToUninit (ab 0 + 415#64) (12 - expDigs2.length) ⊢
              ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
              ptsToUninit ((ab 0 + 415#64) + BitVec.ofNat 64 (12 - expBytes.length)) 2 :=
            spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)
          rwa [bv64_add_ofNat_eq (ab 0) 415 (12 - expBytes.length),
               show 415 + (12 - expBytes.length) = 427 - expBytes.length by omega] at hS
        refine Entails.trans (sepConj_mono hCarve2 (Entails.refl _)) ?_
        have hSub2 : ab 0 + BitVec.ofNat 64 (427 - expDigs2.length) + 18446744073709551614#64 =
            ab 0 + BitVec.ofNat 64 (427 - expBytes.length) := by
          rw [bv64_add_sub2 (ab 0) (427 - expDigs2.length) (by omega),
              show 427 - expDigs2.length - 2 = 427 - expBytes.length by omega]
        unfold CoreFpWpBlk
        prog_steps_block
        rw [hSub2] at *
        -- Coalesced `.w16` store wrote `[t'.truncate 8, signByte]` at `ab 0 + (427 - expBytes.length)`.
        have hTTrunc8 : BitVec.truncate 8 tVal = t'.truncate 8 := by
          rw [← hTVal]; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_setWidth]
        have hESlt0 : (BitVec.truncate 32 eVal).slt 0#32 = decide (e' < 0) := by
          rw [hEVal]; simp [BitVec.slt, bv32_ofInt_toInt_eq heAbs]
        have hSignByte :
            BitVec.truncate 8 (if (BitVec.truncate 32 eVal).slt 0#32 = true then 45#32 else 43#32) =
            (if e' < 0 then 0x2d#8 else 0x2b#8) := by
          rw [hESlt0]; by_cases h : e' < 0 <;> simp [h] <;> decide
        have hEnc2 :
            leBytes16
              (bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 tVal))
                (BitVec.zeroExtend 16 (BitVec.truncate 8 (if (BitVec.truncate 32 eVal).slt 0#32 = true then 45#32 else 43#32)))) =
            [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8] := by
          rw [hTTrunc8, hSignByte]
          have hPair : ∀ (a b : BitVec 8),
              leBytes16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b)) = [a, b] := by
            intro a b
            rw [ProofLib.V4.L2.bvInsertBits_pair_append (k := 8) a b]
            simp only [leBytes16, List.cons.injEq, and_true]
            constructor
            · apply BitVec.eq_of_getLsbD_eq; intro i hi
              rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
              simp only [hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
            · apply BitVec.eq_of_getLsbD_eq; intro i hi
              rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
              simp only [hi, decide_true, Bool.true_and, show ¬(8 + i < 8) by omega,
                ↓reduceIte, Nat.add_sub_cancel_left]
          exact hPair _ _
        rw [hEnc2]
        have hSubLen : (ab 0 + 427#64) - (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) =
            BitVec.ofNat 64 expBytes.length := by
          rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
              bv64_add_sub_add (ab 0) 427 (427 - expBytes.length) (by omega),
              show 427 - (427 - expBytes.length) = expBytes.length by omega]
        rw [hSubLen]
        have hTruncBase : BitVec.truncate 32 (BitVec.ofNat 64 (1 + pPart)) = BitVec.ofNat 32 (1 + pPart) := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hTruncBase, bv32_xor_int32Max (by dsimp [pPart]; split <;> omega : 1 + pPart < 2 ^ 31)]
        have hNoOvf314 :
            (BitVec.zeroExtend 64 (BitVec.ofNat 32 (2 ^ 31 - 1 - (1 + pPart)))).slt
              (BitVec.ofNat 64 expBytes.length) = false := by
          have hz : BitVec.zeroExtend 64 (BitVec.ofNat 32 (2 ^ 31 - 1 - (1 + pPart))) =
              BitVec.ofNat 64 (2 ^ 31 - 1 - (1 + pPart)) := by
            apply BitVec.eq_of_toNat_eq; simp; dsimp [pPart]; split <;> omega
          rw [hz]
          simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
          simp only [Nat.mod_eq_of_lt (by dsimp [pPart]; split <;> omega : 2 ^ 31 - 1 - (1 + pPart) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : expBytes.length < 2 ^ 64),
            show 2 * (2 ^ 31 - 1 - (1 + pPart)) < 2 ^ 64 by dsimp [pPart]; split <;> omega,
            show 2 * expBytes.length < 2 ^ 64 by omega, ↓reduceIte, decide_eq_false_iff_not]
          dsimp [pPart]; split <;> omega
        rw [hNoOvf314]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hBuildExp :
            (ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full
               [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8] ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)) .full expDigs2) ⊢
            ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes := by
          have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
            (addr1 := ab 0 + BitVec.ofNat 64 (427 - expBytes.length))
            (addr2 := ab 0 + BitVec.ofNat 64 (427 - expDigs2.length))
            (bs1 := [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8]) (bs2 := expDigs2)
            (by change ab 0 + BitVec.ofNat 64 (427 - expBytes.length) + BitVec.ofNat 64 2 =
                  ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)
                rw [bv64_add_ofNat_eq (ab 0) (427 - expBytes.length) 2,
                    show 427 - expBytes.length + 2 = 427 - expDigs2.length by omega])
          rwa [← hExpBytesEq] at hC
        -- `b315..b318`: prefix & leading pad → `b349` (`core_fp_emit_e_ok`) → `b374` (`core_fp_emit_end_ok`).
        have hBodyE : body = fmtFpBodyE p' fl t' e' limbs := by simp [body, hIsF]
        have hBodyELen : (fmtFpBodyE p' fl t' e' limbs).length = (1 + pPart) + expBytes.length :=
          fmtFpBodyE_length p' fl t' e' limbs hLimbsLt
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full
               [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8] ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)) .full expDigs2) ∗
            (ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
             printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
             ptsTo prefixPtr prefixDq prefixBytes ∗
             ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             ptsToUninit (ab 0 + 96#64) 8 ∗
             ptsToU32 (ab 0 + 104#64) .full fl ∗
             ptsToUninit (ab 0 + 108#64) 4 ∗
             ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToUninit (ab 0 + 288#64) 8 ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine Entails.trans (sepConj_mono hBuildExp (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn td acc ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
            ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
            ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
            ptsToUninit (ab 0 + 96#64) 8 ∗
            ptsToU32 (ab 0 + 104#64) .full fl ∗
            ptsToUninit (ab 0 + 108#64) 4 ∗
            ptsToUninit (ab 0 + 288#64) 8 ∗
            (printfCoreFpRodataMem symAddr ∗
             ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine b315_prefix_pad_ok (p' := p') (rIdx := rIdx) (aIdx := aIdx) (zIdx := zIdx)
          (baseLen := 1 + pPart) (extraLen := expBytes.length)
          hPlLe hWVal hWLt (by dsimp [pPart]; split <;> omega) ht' ?_
        intro v8_1 hv8_1
        simp only [hIsF, ↓reduceIte]
        let l : Nat := prefixBytes.length + ((1 + pPart) + expBytes.length)
        have hlEq : l = prefixBytes.length + body.length := by rw [hBodyE, hBodyELen]
        let accPreE : List (BitVec 8) :=
          acc ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) fl) 0x20#8 ++
          prefixBytes ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) 0x30#8
        -- `b349` (`core_fp_emit_e_ok`) → `b374` (`core_fp_emit_end_ok`) → `bLoop (1)`.
        refine Entails.trans (by sep_perm : _ ⊢
            printfCoreFpRodataMem symAddr ∗
            sc.fileOwn true accPreE ∗
            ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
            ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
            ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
            ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
            ptsToUninit (ab 0 + 292#64) 4 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
            ptsToUninit (ab 0 + 427#64) 9 ∗
            BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
            (ptsTo prefixPtr prefixDq prefixBytes ∗
             ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU32 (ab 0 + 104#64) .full fl ∗
             ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
             ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗ F)) ?_
        refine core_fp_emit_e_ok hab hBigNoWrap haLt hzLt hAZ hLen hLimbsLt hPVal (by omega) heAbs ?_
        intro v8_2 hv8_2
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true (accPreE ++ fmtFpBodyE p' fl t' e' limbs) ∗
            ptsToU32 (ab 0 + 104#64) .full fl ∗
            ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
            (printfCoreFpRodataMem symAddr ∗
             ptsTo prefixPtr prefixDq prefixBytes ∗
             ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full
               (bigBase + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))) ∗
             ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine core_fp_emit_end_ok (F' := F') hWVal hWLt (by dsimp [l, pPart]; split <;> omega) ?_ ?_
        · -- Reclaim all mutated `%e` slots + `ebuf` + `BigBufOwn` via `hReclaim`.
          have hEbufRec :
              (ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
               ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes) ⊢
              |==> ptsToUninit (ab 0 + 415#64) 12 := by
            have hB := ptsTo_reclaim_suffix_buf (ab 0 + 415#64) 12 expBytes (by omega)
            rwa [bv64_add_ofNat_eq (ab 0) 415 (12 - expBytes.length),
                 show 415 + (12 - expBytes.length) = 427 - expBytes.length by omega] at hB
          have hP := ProofLib.Arm64.V5.bupd_pair
            (AtomSep.ptsToU64_to_uninit (ab 0 + 80#64) prefixPtr)
            (ProofLib.Arm64.V5.bupd_pair
              (AtomSep.ptsToU32_to_uninit (ab 0 + 92#64) (BitVec.ofNat 32 prefixBytes.length))
              (ProofLib.Arm64.V5.bupd_pair
                (AtomSep.ptsToU64_to_uninit (ab 0 + 96#64) (bigBase + BitVec.ofNat 64 (4 * rIdx)))
                (ProofLib.Arm64.V5.bupd_pair
                  (AtomSep.ptsToU32_to_uninit (ab 0 + 112#64) (fl &&& 8#32))
                  (ProofLib.Arm64.V5.bupd_pair
                    (AtomSep.ptsToU64_to_uninit (ab 0 + 288#64)
                      (bigBase + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))))
                    (ProofLib.Arm64.V5.bupd_pair hEbufRec
                      (bigBufOwn_reclaim bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)))))))
          refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
               (ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
                (ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
                 (ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
                  (ptsToU64 (ab 0 + 288#64) .full
                     (bigBase + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))) ∗
                   ((ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
                     ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes) ∗
                    BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32))))))) ∗
              (printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
               ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
               ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
               ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 4 ∗
               ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
          refine Entails.trans (sepConj_mono hP (Entails.refl _)) ?_
          exact AtomSep.goal_bupd_trans _ _ _ (bupd_frame_r _ _) (Entails.trans (by sep_perm) hReclaim)
        · intro v8' hv8'
          have hOutEq :
              accPreE ++ fmtFpBodyE p' fl t' e' limbs ++
              List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x2000#32)) 0x20#8 =
              acc ++ outBytes := by
            dsimp only [accPreE, outBytes]
            rw [← hBodyE, hlEq, fmtFpPadWrap_eq_zigPad w fl prefixBytes body hWLt
              (by rw [← hlEq]; dsimp [l, pPart]; split <;> omega)]
            simp [List.append_assoc]
          have hOutLen : outBytes.length = max w.toNat l := by
            rw [hlEq]
            exact fmtFpPadWrap_length w fl prefixBytes body hFlNorm hWLt
          simp only [Bool.true_or, hOutEq, ← hOutLen]
          exact hLoop v8' ((hv8'.trans hv8_2).trans hv8_1)
      -- Now step `b311` (`expDigs.length > 1` → `b314`, else `b312 → b313 → b314`).
      unfold CoreFpWpBlk
      prog_steps_block
      have hDiff : (ab 0 + 427#64) - (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)) =
          BitVec.ofNat 64 expDigs.length := by
        rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
            bv64_add_sub_add (ab 0) 427 (427 - expDigs.length) (by omega),
            show 427 - (427 - expDigs.length) = expDigs.length by omega]
      rw [hDiff]
      have hGt1 : (1#64 : BitVec 64).slt (BitVec.ofNat 64 expDigs.length) = decide (1 < expDigs.length) := by
        simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        simp only [show 1 % 2 ^ 64 = 1 by decide, Nat.mod_eq_of_lt (by omega : expDigs.length < 2 ^ 64),
          show 2 * 1 < 2 ^ 64 by decide, show 2 * expDigs.length < 2 ^ 64 by omega, ↓reduceIte, Int.ofNat_lt]
      rw [hGt1]
      by_cases hge2 : 1 < expDigs.length
      · simp only [hge2, decide_true, ↓reduceIte]
        have hEq2 : expDigs2 = expDigs := by dsimp [expDigs2]; simp [show 2 - expDigs.length = 0 by omega]
        simpa [hEq2] using hAt314
      · simp only [hge2, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [hDiff]
        have hKPos : 1 ≤ 2 - expDigs.length := by omega
        have hLen2 : expDigs2.length = 2 := by dsimp [expDigs2]; simp; omega
        rw [show 12 - expDigs.length = 10 + (2 - expDigs.length) by omega,
            show 427 - expDigs.length = 425 + (2 - expDigs.length) by omega]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 415#64) (10 + (2 - expDigs.length)) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (425 + (2 - expDigs.length))) .full expDigs ∗
            (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
             ptsTo prefixPtr prefixDq prefixBytes ∗
             ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             ptsToUninit (ab 0 + 96#64) 8 ∗
             ptsToU32 (ab 0 + 104#64) .full fl ∗
             ptsToUninit (ab 0 + 108#64) 4 ∗
             ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToUninit (ab 0 + 288#64) 8 ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine b313_ebuf_pad_ok (2 - expDigs.length) expDigs (by omega) hKPos ?_
        have h425 : ab 0 + BitVec.ofNat 64 (427 - expDigs2.length) = ab 0 + 425#64 := by
          rw [hLen2]
        have h10 : 12 - expDigs2.length = 10 := by omega
        rw [h425, h10] at hAt314
        exact Entails.trans (by sep_perm) hAt314
    -- Dispatch `e' = 0` (`b310` → `b311`) vs `e' ≠ 0` (`b307 → b308 → b309 → b311`).
    have hE0 : (BitVec.ofInt 32 e' == 0#32) = decide (e' = 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have := congrArg BitVec.toInt h; rw [bv32_ofInt_toInt_eq heAbs] at this; exact this
      · rintro rfl; rfl
    rw [hE0]
    by_cases he0 : e' = 0
    · simp only [he0, decide_true, ↓reduceIte]
      prog_steps_block
      have hDigsNil : expDigs = [] := by simp [expDigs, he0]
      have hEmp : ptsTo (ab 0 + 427#64) .full ([] : List (BitVec 8)) = emp := by simp [ptsTo_nil]
      refine Entails.trans (by simp only [hDigsNil, List.length_nil, Nat.sub_zero, hEmp]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 415#64) (12 - expDigs.length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)) .full expDigs ∗
          printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
          ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
          ptsToUninit (ab 0 + 96#64) 8 ∗
          ptsToU32 (ab 0 + 104#64) .full fl ∗
          ptsToUninit (ab 0 + 108#64) 4 ∗
          ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToUninit (ab 0 + 288#64) 8 ∗
          ptsToUninit (ab 0 + 427#64) 9 ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
      simpa [hDigsNil] using hAt311
    · simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hEVal]
      have hAbs :
          BitVec.zeroExtend 64
            (if (0#32).sle (BitVec.ofInt 32 e') = true then BitVec.ofInt 32 e' else -BitVec.ofInt 32 e') =
          BitVec.ofNat 64 e'.natAbs := by
        have hSle : (0#32).sle (BitVec.ofInt 32 e') = decide (0 ≤ e') := by
          simp [BitVec.sle, bv32_ofInt_toInt_eq heAbs]
        rw [hSle]
        by_cases hneg : e' < 0
        · simp only [show ¬(0 ≤ e') by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hNegEq : -BitVec.ofInt 32 e' = BitVec.ofNat 32 e'.natAbs := by
            rw [← BitVec.ofInt_neg, show -e' = (e'.natAbs : Int) by omega]; rfl
          rw [hNegEq]; apply BitVec.eq_of_toNat_eq; simp; omega
        · simp only [show 0 ≤ e' by omega, decide_true, ↓reduceIte]
          have hPosEq : BitVec.ofInt 32 e' = BitVec.ofNat 32 e'.natAbs := by
            rw [show e' = (e'.natAbs : Int) by omega]; rfl
          rw [hPosEq]; apply BitVec.eq_of_toNat_eq; simp; omega
      have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
      rw [hAbs, hMagic]
      have hDigsPos : expDigs = fmtDecDigitsRaw e'.natAbs := by simp [expDigs, he0]
      have hEmp : ptsTo (ab 0 + 427#64) .full ([] : List (BitVec 8)) = emp := by simp [ptsTo_nil]
      refine Entails.trans (by simp only [List.length_nil, Nat.sub_zero, hEmp]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 415#64) (12 - ([] : List (BitVec 8)).length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - ([] : List (BitVec 8)).length)) .full [] ∗
          (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
           ptsTo prefixPtr prefixDq prefixBytes ∗
           ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
           ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToU32 (ab 0 + 104#64) .full fl ∗
           ptsToUninit (ab 0 + 108#64) 4 ∗
           ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToUninit (ab 0 + 288#64) 8 ∗
           ptsToUninit (ab 0 + 427#64) 9 ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      refine b308_ebuf_loop_ok e'.natAbs [] (by omega) heAbs (by rw [← hDigsPos]; simp; omega) ?_
      simp only [List.length_nil, Nat.add_zero, List.append_nil, ← hDigsPos]
      exact Entails.trans (by sep_perm) hAt311

/-- Complete Phase 5 emit theorem (`b302` → `bLoop = 1`) with full `CoreFrameLoop` reclaim:
    handles length/overflow guards, exponent formatting (`ebuf`), leading space/zero padding,
    prefix emit, `%f`/`%F` and `%e`/`%E` decimal body emit, trailing space padding, `BigBufOwn`
    and `FloatFrameActive` reclaim back into `CoreFrameLoop`, and handoff to `hLoop` at `bLoop`. -/
public theorem core_fp_emit_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {apAddr nlArgAddr nlTypeAddr : BitVec 64}
    {cnt p' rIdx aIdx zIdx zMemIdx : Nat}
    {tVal sPtr x27Init fp pVal altVal wVal eVal prefixPtr : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc prefixBytes : List (BitVec 8)} {fl t' w : BitVec 32} {e' : Int}
    {limbs memLimbs : List (BitVec 32)} {prefixDq : Dfrac} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hrLt : rIdx < 1844) (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (hzMemLt : zMemIdx ≤ 1844)
    (hLimbsLt : LimbsLtBase limbs)
    (hZRel :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      ((t' ||| 0x20#32) = 0x66#32 ∧ limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hMemCov : (t' ||| 0x20#32) = 0x66#32 → aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)
    (hE : (limbs = [] → rIdx ≤ aIdx ∧ e' ≤ 0 ∧ ((t' ||| 0x20#32) ≠ 0x66#32 → e' = 0)) ∧
      (∀ l0 rest, limbs = l0 :: rest → 0 < l0.toNat ∧ e' = fmtFpCalcE aIdx rIdx limbs))
    (ht' : t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32)
    (hTVal : BitVec.truncate 32 tVal = t')
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hAltVal : BitVec.truncate 32 altVal = fl &&& 8#32)
    (hWVal : BitVec.truncate 32 wVal = w)
    (hEVal : BitVec.truncate 32 eVal = BitVec.ofInt 32 e')
    (hPlLe : prefixBytes.length ≤ 1)
    (hFlNorm : flPadMask fl ≠ 0x12000#32)
    (heAbs : e'.natAbs < 2 ^ 31)
    (hNoOvf : p' + (if e' < 0 then 0 else e'.toNat) + 20 < 2 ^ 31)
    (hWLt : w.toNat < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let body :=
        if (t' ||| 0x20#32) = 0x66#32 then fmtFpBodyF rIdx aIdx p' fl limbs
        else fmtFpBodyE p' fl t' e' limbs
      let outBytes := fmtFpPadWrap w fl prefixBytes body
      (printfCoreFpRodataMem symAddr ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       sc.fileOwn true (acc ++ outBytes) ∗
       CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr outBytes.length fp v8')) :
    (printfCoreFpRodataMem symAddr ∗
     sc.fileOwn td acc ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
     ptsToU64 (ab 0 + 256#64) .full apAddr ∗
     ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗
     FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0) 80 ∗
     ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 112#64) 4 ∗
     ptsToUninit (ab 0 + 116#64) 20 ∗
     ptsToUninit (ab 0 + 288#64) 8 ∗
     ptsToUninit (ab 0 + 296#64) 64 ∗
     ptsToUninit (ab 0 + 392#64) 8 ∗
     ptsToUninit (ab 0 + 400#64) 15 ∗
     ptsToUninit (ab 0 + 415#64) 12 ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     ptsToUninit (ab 0 + 436#64) 28 ∗
     BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToUninit (ab 1 + 4#64) 4 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEntry
      (coreFpEmitArgs tVal cnt sc.fAddr sPtr x27Init fp v8
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx))
        pVal altVal wVal eVal) := by
  -- Extract `+216` and `+240` from `FloatPrologueConst`, delegate to `core_fp_emit_slots_ok`,
  -- then coalesce all uninit regions back into `FloatFrameActive` → `CoreFrameDead` → `CoreFrameLoop`.
  unfold FloatPrologueConst
  refine Entails.trans (by sep_perm : _ ⊢
      printfCoreFpRodataMem symAddr ∗
      sc.fileOwn td acc ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
      ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
      ptsToUninit (ab 0 + 96#64) 8 ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToUninit (ab 0 + 108#64) 4 ∗
      ptsToUninit (ab 0 + 112#64) 4 ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToUninit (ab 0 + 288#64) 8 ∗
      ptsToUninit (ab 0 + 415#64) 12 ∗
      ptsToUninit (ab 0 + 427#64) 9 ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗
      (ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToU64 (ab 0 + 256#64) .full apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗
       ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
       ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
       ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
       ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
       ptsToUninit (ab 0 + 192#64) 4 ∗
       ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
       ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
       ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
       ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
       ptsToUninit (ab 0 + 264#64) 4 ∗
       ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
       ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 88#64) 4 ∗
       ptsToUninit (ab 0 + 116#64) 20 ∗ ptsToUninit (ab 0 + 296#64) 64 ∗
       ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 15 ∗
       ptsToUninit (ab 0 + 436#64) 28 ∗ ptsToUninit (ab 1) 4 ∗
       ptsToUninit (ab 1 + 4#64) 4 ∗ F)) ?_
  refine core_fp_emit_slots_ok
    (F' := printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
           CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ F)
    hab.1 hrLt haLt hzLt hzMemLt hLimbsLt hZRel hMemCov hE ht'
    hTVal hPVal hAltVal hWVal hEVal hPlLe hFlNorm heAbs hNoOvf hWLt ?_ ?_
  · -- Reassemble `FloatFrameActive` + `FloatPrologueConst` → `CoreFrameDead` → `CoreFrameLoop`.
    have h104 : (ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
        ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToUninit (ab 0 + 92#64) 4 ∗
        ptsToUninit (ab 0 + 96#64) 8) ⊢ ptsToUninit (ab 0) 104 := by
      have c1 : (ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 8) ⊢ ptsToUninit (ab 0) 88 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 80) (n := 8) (by bv_omega)
      have c2 : (ptsToUninit (ab 0) 88 ∗ ptsToUninit (ab 0 + 88#64) 4) ⊢ ptsToUninit (ab 0) 92 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 88) (n := 4) (by bv_omega)
      have c3 : (ptsToUninit (ab 0) 92 ∗ ptsToUninit (ab 0 + 92#64) 4) ⊢ ptsToUninit (ab 0) 96 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 92) (n := 4) (by bv_omega)
      have c4 : (ptsToUninit (ab 0) 96 ∗ ptsToUninit (ab 0 + 96#64) 8) ⊢ ptsToUninit (ab 0) 104 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 96) (n := 8) (by bv_omega)
      refine Entails.trans (by sep_perm : _ ⊢
          ((((ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 8) ∗ ptsToUninit (ab 0 + 88#64) 4) ∗
            ptsToUninit (ab 0 + 92#64) 4) ∗ ptsToUninit (ab 0 + 96#64) 8)) ?_
      exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono c1 (Entails.refl _)) c2) (Entails.refl _)) c3) (Entails.refl _)) c4
    have h28 : (ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 4 ∗
        ptsToUninit (ab 0 + 116#64) 20) ⊢ ptsToUninit (ab 0 + 108#64) 28 := by
      have c1 : (ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 4) ⊢ ptsToUninit (ab 0 + 108#64) 8 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
      have c2 : (ptsToUninit (ab 0 + 108#64) 8 ∗ ptsToUninit (ab 0 + 116#64) 20) ⊢ ptsToUninit (ab 0 + 108#64) 28 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 20) (by bv_omega)
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c1 (Entails.refl _)) c2)
    have h72 : (ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 64) ⊢
        ptsToUninit (ab 0 + 288#64) 72 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 64) (by bv_omega)
    have h64 : (ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12 ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗ ptsToUninit (ab 0 + 436#64) 28) ⊢
        ptsToUninit (ab 0 + 400#64) 64 := by
      have c1 : (ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12) ⊢ ptsToUninit (ab 0 + 400#64) 27 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 15) (n := 12) (by bv_omega)
      have c2 : (ptsToUninit (ab 0 + 400#64) 27 ∗ ptsToUninit (ab 0 + 427#64) 9) ⊢ ptsToUninit (ab 0 + 400#64) 36 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 27) (n := 9) (by bv_omega)
      have c3 : (ptsToUninit (ab 0 + 400#64) 36 ∗ ptsToUninit (ab 0 + 436#64) 28) ⊢ ptsToUninit (ab 0 + 400#64) 64 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 36) (n := 28) (by bv_omega)
      refine Entails.trans (by sep_perm : _ ⊢
          (((ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12) ∗
            ptsToUninit (ab 0 + 427#64) 9) ∗ ptsToUninit (ab 0 + 436#64) 28)) ?_
      exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono c1 (Entails.refl _)) c2) (Entails.refl _)) c3
    refine Entails.trans ?_ (bupd_intro _)
    unfold CoreFrameLoop CoreFrameStatic
    have hDead := coreFrameDead_reclaim_float ab nlArgAddr nlTypeAddr
    unfold FloatPrologueConst FloatFrameActive at hDead
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 4 ∗
          ptsToUninit (ab 0 + 92#64) 4 ∗ ptsToUninit (ab 0 + 96#64) 8) ∗
         (ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 4 ∗ ptsToUninit (ab 0 + 116#64) 20) ∗
         (ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 64) ∗
         (ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12 ∗
          ptsToUninit (ab 0 + 427#64) 9 ∗ ptsToUninit (ab 0 + 436#64) 28)) ∗
        (printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         ptsToU64 (ab 0 + 256#64) .full apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsToUninit (ab 0 + 384#64) 8 ∗
         ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
         ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
         ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
         ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
         ptsToUninit (ab 0 + 192#64) 4 ∗ ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
         ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
         ptsToUninit (ab 0 + 264#64) 4 ∗ ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
         ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
         ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono h104 (sepConj_mono h28 (sepConj_mono h72 h64))) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
          ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
          ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
          ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
          ptsToUninit (ab 0 + 192#64) 4 ∗ ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
          ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
          ptsToUninit (ab 0 + 264#64) 4 ∗ ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val) ∗
         (ptsToUninit (ab 0) 104 ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
          ptsToUninit (ab 0 + 288#64) 72 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
          ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4)) ∗
        (printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         ptsToU64 (ab 0 + 256#64) .full apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsToUninit (ab 0 + 384#64) 8 ∗ F)) ?_
    refine Entails.trans (sepConj_mono hDead (Entails.refl _)) ?_
    have hPure : (emp : SepProp) ⊢ ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ :=
      pure_intro hab
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
    refine Entails.trans (sepConj_mono hPure (Entails.refl _)) ?_
    sep_perm
  · intro v8' hv8'
    exact Entails.trans (by sep_perm) (hLoop v8' hv8')

end VerifiedLibraries.Musl.Snprintf.Zig
