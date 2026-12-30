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
# `%f`/`%F` Body Emission (`bFloatEmitF = 319 .. b348, b372..b373`) (`Snprintf.ZigFmtFpEmitF`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AsmCore Arm64.Process AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Pure.FmtFp

private theorem b322_fmt_u_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x29 x19 x28 x20 x22 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} :
    ∀ (n : Nat) (accBs : List (BitVec 8)),
      0 < n → n < BASE → (fmtDecDigitsRaw n).length + accBs.length ≤ 9 →
      (hAfter :
        let ds := fmtDecDigitsRaw n ++ accBs
        (ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 323
          [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ds.length)),
           Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 x19, Val.int .w64 (BitVec.ofInt 64 (Int.ofNat ds.length - 10)),
           Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
           Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 x24]) →
      (ptsToUninit (ab 0 + 427#64) (9 - accBs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 322
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - accBs.length)),
         Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 x19, Val.int .w64 (BitVec.ofInt 64 (Int.ofNat accBs.length - 10)),
         Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
         Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 coreMagic10,
         Val.int .w64 x26, Val.int .w64 x24] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro accBs hnPos hnLt hLenLe hAfter
    have hn20 : n < 10 ^ 20 := by dsimp [BASE] at hnLt; omega
    have hPosLen : 1 ≤ (fmtDecDigitsRaw n).length := fmtDecDigitsRaw_pos_len_ge1 hnPos hn20
    have hAccLt9 : accBs.length < 9 := by omega
    have hCarve : ptsToUninit (ab 0 + 427#64) (9 - accBs.length) ⊢
        ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) (9 - (accBs.length + 1))
      rw [show 9 - (accBs.length + 1) + 1 = 9 - accBs.length by omega,
          bv64_add_ofNat_eq, show 427 + (9 - (accBs.length + 1)) = 436 - (accBs.length + 1) by omega] at h1
      exact h1
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) 1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗
        ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ?_
    unfold CoreFpWpBlk
    have hSub1 : (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1)) := by
      rw [bv64_add_sub1 _ _ (by omega), show 436 - accBs.length - 1 = 436 - (accBs.length + 1) by omega]
    have hDiv := umulh_coreMagic10_shr3 (n := n) (by dsimp [BASE] at hnLt; omega)
    have hRem := bv32_rem10_or48_trunc8 (n := n) (by dsimp [BASE] at hnLt; omega)
    have hX8 : BitVec.ofInt 64 (Int.ofNat accBs.length - 10) + 1#64 =
        BitVec.ofInt 64 (Int.ofNat (accBs.length + 1) - 10) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofInt 64 1 from rfl, ← BitVec.ofInt_add]
      congr 1; simp only [Int.ofNat_eq_natCast]; omega
    prog_enter
    prog_pure_n 18
    prog_steps_block
    rw [hDiv, hRem, hSub1, hX8]
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗
         ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ⊢
        (ptsToUninit (ab 0 + 427#64) (9 - (BitVec.ofNat 8 (48 + n % 10) :: accBs).length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - (BitVec.ofNat 8 (48 + n % 10) :: accBs).length)) .full
           (BitVec.ofNat 8 (48 + n % 10) :: accBs) ∗ F) := by
      have hAdj : (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) + 1#64 =
          ab 0 + BitVec.ofNat 64 (436 - accBs.length) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq,
            show 436 - (accBs.length + 1) + 1 = 436 - accBs.length by omega]
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full) (bs1 := [BitVec.ofNat 8 (48 + n % 10)]) (bs2 := accBs) hAdj
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs) ∗
          ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ?_
      refine Entails.trans (sepConj_mono hC (Entails.refl _)) ?_
      simp only [List.length_cons, List.singleton_append]
      sep_perm
    refine Entails.trans hMerge ?_
    have hUlt : (9#64 : BitVec 64).ult (BitVec.ofNat 64 n) = decide (9 < n) :=
      bv64_ult_of_lt (by decide) (by dsimp [BASE] at hnLt; omega)
    rw [hUlt]
    by_cases hgt9 : 9 < n
    · simp only [hgt9, decide_true, ↓reduceIte]
      have hStep : fmtDecDigitsRaw n ++ accBs =
          fmtDecDigitsRaw (n / 10) ++ (BitVec.ofNat 8 (48 + n % 10) :: accBs) := by
        rw [fmtDecDigitsRaw_pos_step hnPos hn20, List.append_assoc, List.singleton_append]
      have hLenStep : (fmtDecDigitsRaw (n / 10)).length + (BitVec.ofNat 8 (48 + n % 10) :: accBs).length ≤ 9 := by
        have hEq := congrArg List.length hStep
        simp only [List.length_append] at hEq; omega
      have hRec := ih (n / 10) (by omega) (BitVec.ofNat 8 (48 + n % 10) :: accBs)
        (by omega) (by dsimp [BASE] at hnLt ⊢; omega) hLenStep (by simpa [hStep] using hAfter)
      simpa [List.length_cons] using hRec
    · simp only [hgt9, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hStep : fmtDecDigitsRaw n ++ accBs = BitVec.ofNat 8 (48 + n % 10) :: accBs := by
        rw [fmtDecDigitsRaw_pos_step hnPos hn20, show n / 10 = 0 by omega,
          fmtDecDigitsRaw_zero, List.nil_append, List.singleton_append]
      simpa [hStep, List.length_cons] using hAfter

private theorem b327_zero_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x27 x29 x19 x28 x20 x22 x12 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64) :
    ∀ (k : Nat) (accBs : List (BitVec 8)),
      accBs.length + k = 9 → 1 ≤ k →
      (hAfter :
        (ptsTo (ab 0 + 427#64) .full (List.replicate k 0x30#8 ++ accBs) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 331
          [Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
           Val.int .w64 x27, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 x19, Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
           Val.int .w64 (ab 0 + 427#64), Val.int .w64 x12, Val.int .w64 x26, Val.int .w64 x24]) →
      (ptsToUninit (ab 0 + 427#64) k ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full accBs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 327
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 + k)),
         Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
         Val.int .w64 x27, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 x19, Val.int .w64 48#64,
         Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
         Val.int .w64 (ab 0 + 427#64), Val.int .w64 x12, Val.int .w64 x26, Val.int .w64 x24] := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro accBs hSum _ hAfter
    have hCarve : ptsToUninit (ab 0 + 427#64) (k + 1) ⊢
        ptsToUninit (ab 0 + 427#64) k ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (427 + k)) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) k
      rwa [bv64_add_ofNat_eq] at h1
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (427 + k)) 1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs ∗
        ptsToUninit (ab 0 + 427#64) k ∗ F) ?_
    unfold CoreFpWpBlk
    have hSub1 : (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (427 + k) := by
      rw [bv64_add_sub1 _ _ (by omega), show 427 + (k + 1) - 1 = 427 + k by omega]
    prog_enter
    prog_pure_n 4
    rw [hSub1]
    prog_steps_block
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full [0x30#8] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs ∗
         ptsToUninit (ab 0 + 427#64) k ∗ F) ⊢
        (ptsToUninit (ab 0 + 427#64) k ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full (0x30#8 :: accBs) ∗ F) := by
      have hAdj : (ab 0 + BitVec.ofNat 64 (427 + k)) + 1#64 =
          ab 0 + BitVec.ofNat 64 (427 + (k + 1)) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq, Nat.add_assoc]
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full) (bs1 := [0x30#8]) (bs2 := accBs) hAdj
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full [0x30#8] ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs) ∗
          ptsToUninit (ab 0 + 427#64) k ∗ F) ?_
      refine Entails.trans (sepConj_mono hC (Entails.refl _)) ?_
      simp only [List.singleton_append]
      sep_perm
    refine Entails.trans hMerge ?_
    have hUlt : (ab 0 + 427#64).ult (ab 0 + BitVec.ofNat 64 (427 + k)) = decide (0 < k) := by
      have h := bv64_add_ult_iff (ab 0) (a := 427) (b := 427 + k) (by omega) (by omega)
      rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl, h]
      by_cases hk : 0 < k <;> simp [hk] <;> omega
    rw [hUlt]
    cases k with
    | zero =>
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + 427#64) .full (0x30#8 :: accBs) ∗ F) ∗ ptsToUninit (ab 0 + 427#64) 0) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      simpa [List.replicate_one] using hAfter
    | succ k' =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]
      have hRep : List.replicate (k' + 1) 0x30#8 ++ (0x30#8 :: accBs) =
          List.replicate (k' + 1 + 1) 0x30#8 ++ accBs := by
        rw [List.replicate_succ' (n := k' + 1), List.append_assoc, List.singleton_append]
      exact ih (0x30#8 :: accBs) (by simp; omega) (by omega) (by simpa [hRep] using hAfter)

private theorem coreFpWpBlk_bupd_373
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    (|==> CoreFpWpBlk onExit symAddr sc vc ab post 373 args) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 373 args := by
  haveI : BlockAbsorbsBupd zigPrintfCore_l2 373 false := ⟨by decide⟩
  exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _
    (instElimBupdWpBlockTermProg arm64V4Arch printfCoreProg (printfCoreFpEnvCtx symAddr sc vc) {}
      zigPrintfCore_l2 ab post post (fun o _ => onExit o) 373 args)

/-- Helper: step `b331 → b332 → b333` emitting `[ab 0 + (436 - ds.length) .. ab 0 + 436)` via
    `__fwritex`, reclaiming `buf` `[427..436)` into `|==> ptsToUninit (ab 0 + 427#64) 9`,
    and advancing `dIdx → dIdx + 1`. -/
private theorem b331_f_int_emit_step_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x19 x22 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc ds : List (BitVec 8)} {rIdx dIdx : Nat} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hrLt : rIdx < 1844) (hdLe : dIdx ≤ rIdx) (hDsLe : ds.length ≤ 9)
    (hCont : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let bigBase := ab 0 + 464#64
      if dIdx < rIdx then
        (sc.fileOwn true (acc ++ ds) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         (|==> ptsToUninit (ab 0 + 427#64) 9) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 320
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8',
           Val.int .w64 x19, Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * (dIdx + 1))),
           Val.int .w64 x22, Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 x24]
      else
        (sc.fileOwn true (acc ++ ds) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         (|==> ptsToUninit (ab 0 + 427#64) 9) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 334
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8',
           Val.int .w64 x19, Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * (dIdx + 1))),
           Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 coreMagic10, Val.int .w64 x26]) :
    (sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 331
      [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ds.length)),
       Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
       Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
       Val.int .w64 x19, Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)),
       Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
       Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 x24] := by
  unfold CoreFpWpBlk
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td acc) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc
      (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full td acc ds) => _r0
  · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
    · have hSub := bv64_add_sub_add (ab 0) 436 (436 - ds.length) (by omega)
      rw [show (436#64 : BitVec 64) = BitVec.ofNat 64 436 from rfl, hSub,
          show 436 - (436 - ds.length) = ds.length by omega]
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (436 - ds.length) % 2 ^ 64 = 436 - ds.length := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  prog_steps_block
  prog_steps_block
  have hAdv : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) + 4#64 =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1)) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_ofNat_eq, Nat.mul_add]
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  rw [hAdv, hMagic]
  have hUle : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))).ule
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) = decide (dIdx < rIdx) := by
    have hBig : (ab 0 + 464#64).toNat = (ab 0).toNat + 464 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [bv64_add_ule_iff (ab 0 + 464#64) (by omega) (by omega)]
    by_cases h : dIdx < rIdx <;> simp [h] <;> omega
  rw [hUle]
  have hBuf := ptsTo_reclaim_suffix_buf (ab 0 + 427#64) 9 ds hDsLe
  rw [bv64_add_ofNat_eq, show 427 + (9 - ds.length) = 436 - ds.length by omega] at hBuf
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds) ∗
       (sc.fileOwn true (acc ++ ds) ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗ F)) ∗
      ⌜_r0 = BitVec.ofNat 64 ds.length⌝) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans (sepConj_mono hBuf (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn true (acc ++ ds) ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      (|==> ptsToUninit (ab 0 + 427#64) 9) ∗ F) ?_
  by_cases hlt : dIdx < rIdx
  · simp only [hlt, decide_true, ↓reduceIte]; simpa [hlt] using hCont _ (by assumption)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [hlt] using hCont _ (by assumption)

/-- `%f`/`%F` integer-limb emission loop (`b320..b333` → `b334`), emitting `dIdx .. rIdx`. -/
private theorem b320_f_int_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x22 x26 : BitVec 64}
    {rIdx aIdx zIdx zMemIdx : Nat} {limbs memLimbs : List (BitVec 32)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hrLt : rIdx < 1844) (haLt : aIdx < 1844)
    (hLimbsLt : LimbsLtBase limbs)
    (hEmptyLe : limbs = [] → rIdx ≤ aIdx)
    (hZRelF :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      (limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧ zMemIdx = aIdx + memLimbs.length))
    (hMemCovF : aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx) :
    ∀ (rem : Nat) (dIdx : Nat) (td : Bool) (acc : List (BitVec 8)) (v8 : BitVec 128),
      min aIdx rIdx ≤ dIdx → dIdx + rem = rIdx + 1 → 1 ≤ rem →
      let startIdx := min aIdx rIdx
      let bigBase := ab 0 + 464#64
      let seg : List (BitVec 8) :=
        (List.range rem).flatMap fun off =>
          let idx := dIdx + off
          let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
          if idx == startIdx then fmtU32MinDigits v else fmtU32Pad9Digits v
      (hAfter : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
        (sc.fileOwn true (acc ++ seg) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 334
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8',
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * (rIdx + 1))),
           Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 coreMagic10, Val.int .w64 x26]) →
      (sc.fileOwn td acc ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 320
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
         Val.int .w64 x22, Val.int .w64 coreMagic10, Val.int .w64 x26,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * startIdx))] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ hPos; omega
  | succ rem ih =>
    intro dIdx td acc v8 hdLo hSum _ startIdx bigBase seg hAfter
    -- Absorb `|==> ptsToUninit (ab 0 + 427#64) 9` at `b320`'s leading `.load .w32`!
    unfold CoreFpWpBlk
    prog_enter
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
        (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpOpsLoad ..)))
    have hdLe : dIdx ≤ rIdx := by omega
    have hReadCase : dIdx < aIdx ∨
        (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
         memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32 ∧
         (dIdx < zMemIdx ∨ (dIdx = aIdx ∧ zMemIdx = aIdx ∧ aIdx < 1844))) := by
      by_cases hda : dIdx < aIdx
      · exact Or.inl hda
      · right
        have har : aIdx ≤ rIdx := by omega
        rcases hZRelF with ⟨hzEq, hzLeMem, hMemEq⟩ | ⟨_, hrLtZ, hzLeA, _⟩
        · refine ⟨hzEq, hzLeMem, hMemEq, ?_⟩
          by_cases hnil : limbs = []
          · have hra := hEmptyLe hnil
            have hzA : zIdx = aIdx := by subst hnil; simp at hzEq; exact hzEq
            by_cases hzm : zMemIdx = aIdx
            · exact Or.inr ⟨by omega, hzm, haLt⟩
            · exact Or.inl (by omega)
          · exact Or.inl (by have := hMemCovF har hnil; omega)
        · omega
    let v32 : BitVec 32 := if aIdx ≤ dIdx ∧ dIdx < aIdx + limbs.length then limbs.getD (dIdx - aIdx) 0#32 else 0#32
    have hvLt : v32.toNat < BASE := by
      dsimp [v32]
      split
      · rename_i h
        have hk : dIdx - aIdx < limbs.length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact hLimbsLt _ (List.getElem_mem hk)
      · dsimp [BASE]; omega
    have hvEqModel : (if dIdx ≥ aIdx && dIdx < aIdx + limbs.length then (limbs.getD (dIdx - aIdx) 0#32).toNat else 0) =
        v32.toNat := by
      dsimp [v32]
      by_cases h1 : aIdx ≤ dIdx <;> by_cases h2 : dIdx < aIdx + limbs.length <;> simp [h1, h2]
    let ds : List (BitVec 8) := if dIdx == startIdx then fmtU32MinDigits v32.toNat else fmtU32Pad9Digits v32.toNat
    have hDsLe : ds.length ≤ 9 := by
      dsimp [ds]; split
      · exact (fmtU32MinDigits_length_bounds hvLt).2
      · rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9
    have hSegSplit : seg = ds ++
        ((List.range rem).flatMap fun off =>
          let idx := (dIdx + 1) + off
          let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
          if idx == startIdx then fmtU32MinDigits v else fmtU32Pad9Digits v) := by
      dsimp [seg]
      rw [show rem + 1 = 1 + rem by omega, List.range_add, List.flatMap_append,
        List.range_one, List.flatMap_singleton, Nat.add_zero, hvEqModel]
      congr 1
      rw [List.flatMap_map]
      congr 1; funext off
      simp only [show dIdx + (1 + off) = dIdx + 1 + off by omega]
    -- Focus slot `dIdx` in `BigBufOwn`, load `v32`, and immediately unfocus.
    have hFocus := bigBufOwn_read_u32_gen bigBase rIdx aIdx zIdx zMemIdx dIdx limbs memLimbs hdLo hReadCase
    refine Entails.trans (by sep_perm : _ ⊢
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
        (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
    refine Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 ∗
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
         sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
    prog_steps_block
    -- Unfocus `BigBufOwn` right after the load!
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
         ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32) ∗
        sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗ F) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    -- Shared continuation from `b331` after `ds` is written into `[ab 0 + (436 - ds.length) .. 436)`.
    have hTo331 :
        (sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 331
          [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ds.length)),
           Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
           Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 coreMagic10, Val.int .w64 x26,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * startIdx))] := by
      refine b331_f_int_emit_step_ok hab hBigNoWrap hrLt hdLe hDsLe (fun v8' hv8' => ?_)
      cases rem with
      | zero =>
        have hNotLt : ¬(dIdx < rIdx) := by omega
        simp only [hNotLt, ↓reduceIte]
        have hEqR : dIdx + 1 = rIdx + 1 := by omega
        have hSeg1 : seg = ds := by simp [hSegSplit]
        simpa [hEqR, hSeg1] using hAfter v8' hv8'
      | succ rem' =>
        have hLt : dIdx < rIdx := by omega
        simp only [hLt, ↓reduceIte]
        refine ih (dIdx + 1) true (acc ++ ds) v8' (by omega) (by omega) (by omega) (fun v8'' hv8'' => ?_)
        have hApp : acc ++ ds ++
            ((List.range (rem' + 1)).flatMap fun off =>
              let idx := dIdx + 1 + off
              let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
              if idx == startIdx then fmtU32MinDigits v else fmtU32Pad9Digits v) = acc ++ seg := by
          rw [List.append_assoc, ← hSegSplit]
        rw [hApp]; exact hAfter v8'' (hv8''.trans hv8')
    have hBigNat : bigBase.toNat = (ab 0).toNat + 464 := by
      simp only [bigBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hEqStart : (bigBase + BitVec.ofNat 64 (4 * dIdx) == bigBase + BitVec.ofNat 64 (4 * startIdx)) =
        decide (dIdx = startIdx) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        have h2 : (4 * dIdx) % 2 ^ 64 = 4 * dIdx := by omega
        have h3 : (4 * startIdx) % 2 ^ 64 = 4 * startIdx := by omega
        rw [h2, h3, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · rintro rfl; rfl
    by_cases hv0 : v32 = 0#32
    · -- `v32 = 0`: jumps to `b326`.
      simp only [hv0, beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hEqStart]
      by_cases hds0 : dIdx = startIdx
      · -- `dIdx = startIdx` (`b330`): write `'0'` at `ab 0 + 435`.
        simp only [hds0, decide_true, ↓reduceIte]
        have hDsEq : ds = [0x30#8] := by simp [ds, hds0, hv0, fmtU32MinDigits_zero]
        have hCarve : ptsToUninit (ab 0 + 427#64) 9 ⊢
            ptsToUninit (ab 0 + 427#64) 8 ∗ ptsToUninit (ab 0 + 435#64) 1 := by
          have h1 := uninit_carve_last_byte (ab 0 + 427#64) 8
          rwa [bv64_add_ofNat_eq] at h1
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 427#64) 9 ∗
            (BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
             sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗ F)) ?_
        refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 435#64) 1 ∗
            ptsToUninit (ab 0 + 427#64) 8 ∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
            sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗ F) ?_
        prog_steps_block
        have hDsLen1 : ds.length = 1 := by rw [hDsEq]; rfl
        have hEnc : Val.encodeLE MemW.w8 (Val.int W.w8 48#8) = [0x30#8] := rfl
        rw [hEnc]
        refine Entails.trans ?_ (by simpa [hDsEq, hDsLen1, hds0] using hTo331)
        sep_perm
      · -- `dIdx ≠ startIdx` (`b327`): write 9 `'0'`s into `[ab 0 + 427 .. 436)`.
        simp only [hds0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDsEq : ds = List.replicate 9 0x30#8 := by
          simp [ds, show (dIdx == startIdx) = false by simp [hds0], hv0, fmtU32Pad9Digits_zero]
        have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 (427 + 9)) .full ([] : List (BitVec 8)) = emp := by
          simp [ptsTo_nil]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 427#64) 9 ∗
            (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
        refine Entails.trans ?_ (b327_zero_pad_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
          (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x27 := 10#64)
          (x29 := x29) (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx))
          (x28 := bigBase + BitVec.ofNat 64 (4 * rIdx))
          (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
          (x22 := x22) (x12 := coreMagic10) (x26 := x26)
          (x24 := bigBase + BitVec.ofNat 64 (4 * startIdx)) (v8 := v8)
          (F := sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
                BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
          hab 9 [] (by simp) (by omega) ?_)
        · rw [hEmp]; sep_perm
        · rw [List.append_nil]
          have hDsLen9 : ds.length = 9 := by rw [hDsEq]; simp
          refine Entails.trans (by sep_perm : _ ⊢
              sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              emp ∗ ptsTo (ab 0 + 427#64) .full (List.replicate 9 0x30#8) ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
          simpa [hDsEq, AtomSep.ptsToUninit_zero] using hTo331
    · -- `v32 ≠ 0`: `b321 → b322` (`b322_fmt_u_loop_ok`) → `b323`.
      have hvPos : 0 < v32.toNat :=
        Nat.pos_of_ne_zero (fun h => hv0 (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hBeq0 : (v32 == 0#32) = false := by simp [hv0]
      simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hV64 : BitVec.zeroExtend 64 v32 = BitVec.ofNat 64 v32.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have hLenRawLe : (fmtDecDigitsRaw v32.toNat).length ≤ 9 :=
        fmtDecDigitsRaw_len_le_of_lt_pow10 9 v32.toNat (by dsimp [BASE] at hvLt; omega)
      have hLenRawGe : 1 ≤ (fmtDecDigitsRaw v32.toNat).length :=
        fmtDecDigitsRaw_pos_len_ge1 hvPos (by dsimp [BASE] at hvLt; omega)
      rw [hV64]
      have hNeg10 : (18446744073709551606#64 : BitVec 64) = BitVec.ofInt 64 (Int.ofNat ([] : List (BitVec 8)).length - 10) := rfl
      rw [hNeg10]
      refine Entails.trans ?_ (b322_fmt_u_loop_ok (onExit := onExit) (symAddr := symAddr)
        (sc := sc) (vc := vc) (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25)
        (x29 := x29) (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx))
        (x28 := bigBase + BitVec.ofNat 64 (4 * rIdx))
        (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
        (x22 := x22) (x26 := x26) (x24 := bigBase + BitVec.ofNat 64 (4 * startIdx)) (v8 := v8)
        (F := sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
        v32.toNat [] hvPos hvLt (by simp; omega) ?_)
      · have hEmp : (ptsTo (ab 0 + BitVec.ofNat 64 436) .full ([] : List (BitVec 8))) = emp := by
          simp [ptsTo_nil]
        simp only [List.length_nil, Nat.sub_zero, hEmp]
        sep_perm
      · -- At `b323` with `raw = fmtDecDigitsRaw v32.toNat`.
        simp only [List.append_nil]
        generalize hRaw : fmtDecDigitsRaw v32.toNat = raw at hLenRawLe hLenRawGe ⊢
        prog_steps_block
        rw [hEqStart]
        by_cases hds0 : dIdx = startIdx
        · -- `dIdx = startIdx` (`b329`): `cmn x8, #10` (`raw.length ≠ 0`) → `b331`!
          simp only [hds0, decide_true, ↓reduceIte]
          prog_steps_block
          have h10 : BitVec.ofInt 64 (Int.ofNat raw.length - 10) + 10#64 = BitVec.ofNat 64 raw.length := by
            rw [show (10#64 : BitVec 64) = BitVec.ofInt 64 10 from rfl, ← BitVec.ofInt_add]
            simp only [Int.sub_add_cancel]; rfl
          have hNe0 : (BitVec.ofNat 64 raw.length != 0#64) = true := by
            simp only [bne_iff_ne]
            intro h; have h2 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at h2; omega
          rw [h10, hNe0]
          simp only [↓reduceIte]
          have hDsEq : ds = raw := by rw [← hRaw]; simp [ds, hds0, fmtU32MinDigits_pos hvPos hvLt]
          refine Entails.trans (by sep_perm : _ ⊢
              sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              ptsToUninit (ab 0 + 427#64) (9 - raw.length) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (436 - raw.length)) .full raw ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
          simpa [hDsEq, hds0] using hTo331
        · -- `dIdx ≠ startIdx` (`b324`): check `2 ≤ 10 - raw.length` (`raw.length < 9`).
          simp only [hds0, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hNeg : 0#64 - BitVec.ofInt 64 (Int.ofNat raw.length - 10) =
              BitVec.ofNat 64 (10 - raw.length) := by
            have hSum : BitVec.ofInt 64 (Int.ofNat raw.length - 10) + BitVec.ofNat 64 (10 - raw.length) = 0#64 := by
              rw [show BitVec.ofNat 64 (10 - raw.length) = BitVec.ofInt 64 (Int.ofNat (10 - raw.length)) from rfl,
                ← BitVec.ofInt_add]
              have hz : Int.ofNat raw.length - 10 + Int.ofNat (10 - raw.length) = 0 := by
                simp only [Int.ofNat_eq_natCast]; omega
              rw [hz]; rfl
            bv_omega
          rw [hNeg]
          have hSle : (2#64 : BitVec 64).sle (BitVec.ofNat 64 (10 - raw.length)) = decide (raw.length < 9) := by
            simp only [BitVec.sle]
            have h1 : (BitVec.ofNat 64 (10 - raw.length)).toInt = Int.ofNat (10 - raw.length) := by
              rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
            have h2 : (2#64 : BitVec 64).toInt = 2 := rfl
            rw [h1, h2]; simp only [Int.ofNat_eq_natCast]
            by_cases h9 : raw.length < 9 <;> simp [h9] <;> omega
          rw [hSle]
          have hDsEq : ds = List.replicate (9 - raw.length) 0x30#8 ++ raw := by
            rw [← hRaw]
            simp [ds, show (dIdx == startIdx) = false by simp [hds0], fmtU32Pad9Digits_pos hvPos hvLt]
          by_cases h9 : raw.length < 9
          · -- `raw.length < 9`: `b327` zero-pads `9 - raw.length` zeros!
            simp only [h9, decide_true, ↓reduceIte]
            rw [show 436 - raw.length = 427 + (9 - raw.length) by omega]
            refine b327_zero_pad_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
              (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x27 := 10#64)
              (x29 := x29) (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx))
              (x28 := bigBase + BitVec.ofNat 64 (4 * rIdx))
              (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
              (x22 := x22) (x12 := coreMagic10) (x26 := x26)
              (x24 := bigBase + BitVec.ofNat 64 (4 * startIdx)) (v8 := v8)
              (F := sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
                    BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
              hab (9 - raw.length) raw (by omega) (by omega) ?_
            have hDsLen9 : ds.length = 9 := by rw [hDsEq]; simp; omega
            refine Entails.trans (by sep_perm : _ ⊢
                sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
                emp ∗ ptsTo (ab 0 + 427#64) .full (List.replicate (9 - raw.length) 0x30#8 ++ raw) ∗
                BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
            simpa [← hDsEq, hDsLen9, AtomSep.ptsToUninit_zero] using hTo331
          · -- `raw.length = 9`: `b325 → b331` directly!
            simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hEq9 : raw.length = 9 := by omega
            have hDs9 : ds = raw := by simp [hDsEq, hEq9]
            refine Entails.trans (by sep_perm : _ ⊢
                sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
                ptsToUninit (ab 0 + 427#64) (9 - raw.length) ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (436 - raw.length)) .full raw ∗
                BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
            simpa [hDs9] using hTo331

private theorem b341_fmt_u_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x29 x19 x20 x22 x26 : BitVec 64} {v8 : BitVec 128} {F : SepProp} :
    ∀ (n : Nat) (accBs : List (BitVec 8)),
      0 < n → n < BASE → (fmtDecDigitsRaw n).length + accBs.length ≤ 9 →
      (hAfter :
        let ds := fmtDecDigitsRaw n ++ accBs
        (ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 342
          [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ds.length)),
           Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 x19, Val.int .w64 x20, Val.int .w64 x22,
           Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 9#64]) →
      (ptsToUninit (ab 0 + 427#64) (9 - accBs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 341
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - accBs.length)),
         Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 x19, Val.int .w64 (BitVec.ofNat 64 n),
         Val.int .w64 x20, Val.int .w64 x22,
         Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 9#64] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro accBs hnPos hnLt hLenLe hAfter
    have hn20 : n < 10 ^ 20 := by dsimp [BASE] at hnLt; omega
    have hPosLen : 1 ≤ (fmtDecDigitsRaw n).length := fmtDecDigitsRaw_pos_len_ge1 hnPos hn20
    have hAccLt9 : accBs.length < 9 := by omega
    have hCarve : ptsToUninit (ab 0 + 427#64) (9 - accBs.length) ⊢
        ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) (9 - (accBs.length + 1))
      rw [show 9 - (accBs.length + 1) + 1 = 9 - accBs.length by omega,
          bv64_add_ofNat_eq, show 427 + (9 - (accBs.length + 1)) = 436 - (accBs.length + 1) by omega] at h1
      exact h1
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) 1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗
        ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ?_
    unfold CoreFpWpBlk
    have hSub1 : (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1)) := by
      rw [bv64_add_sub1 _ _ (by omega), show 436 - accBs.length - 1 = 436 - (accBs.length + 1) by omega]
    have hDiv := umulh_coreMagic10_shr3 (n := n) (by dsimp [BASE] at hnLt; omega)
    have hRem := bv32_rem10_or48_trunc8 (n := n) (by dsimp [BASE] at hnLt; omega)
    prog_enter
    prog_pure_n 16
    prog_steps_block
    rw [hDiv, hRem, hSub1]
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗
         ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ⊢
        (ptsToUninit (ab 0 + 427#64) (9 - (BitVec.ofNat 8 (48 + n % 10) :: accBs).length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - (BitVec.ofNat 8 (48 + n % 10) :: accBs).length)) .full
           (BitVec.ofNat 8 (48 + n % 10) :: accBs) ∗ F) := by
      have hAdj : (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) + 1#64 =
          ab 0 + BitVec.ofNat 64 (436 - accBs.length) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq,
            show 436 - (accBs.length + 1) + 1 = 436 - accBs.length by omega]
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full) (bs1 := [BitVec.ofNat 8 (48 + n % 10)]) (bs2 := accBs) hAdj
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs) ∗
          ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ?_
      refine Entails.trans (sepConj_mono hC (Entails.refl _)) ?_
      simp only [List.length_cons, List.singleton_append]; sep_perm
    refine Entails.trans hMerge ?_
    have hUlt : (9#64 : BitVec 64).ult (BitVec.ofNat 64 n) = decide (9 < n) :=
      bv64_ult_of_lt (by decide) (by dsimp [BASE] at hnLt; omega)
    rw [hUlt]
    by_cases hgt9 : 9 < n
    · simp only [hgt9, decide_true, ↓reduceIte]
      have hStep : fmtDecDigitsRaw n ++ accBs =
          fmtDecDigitsRaw (n / 10) ++ (BitVec.ofNat 8 (48 + n % 10) :: accBs) := by
        rw [fmtDecDigitsRaw_pos_step hnPos hn20, List.append_assoc, List.singleton_append]
      have hLenStep : (fmtDecDigitsRaw (n / 10)).length + (BitVec.ofNat 8 (48 + n % 10) :: accBs).length ≤ 9 := by
        have hEq := congrArg List.length hStep
        simp only [List.length_append] at hEq; omega
      have hRec := ih (n / 10) (by omega) (BitVec.ofNat 8 (48 + n % 10) :: accBs)
        (by omega) (by dsimp [BASE] at hnLt ⊢; omega) hLenStep (by simpa [hStep] using hAfter)
      simpa [List.length_cons] using hRec
    · simp only [hgt9, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hStep : fmtDecDigitsRaw n ++ accBs = BitVec.ofNat 8 (48 + n % 10) :: accBs := by
        rw [fmtDecDigitsRaw_pos_step hnPos hn20, show n / 10 = 0 by omega,
          fmtDecDigitsRaw_zero, List.nil_append, List.singleton_append]
      simpa [hStep, List.length_cons] using hAfter

private theorem b343_zero_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x29 x19 x20 x22 x26 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64) :
    ∀ (k : Nat) (accBs : List (BitVec 8)),
      accBs.length + k = 9 → 1 ≤ k →
      (hAfter :
        (ptsTo (ab 0 + 427#64) .full (List.replicate k 0x30#8 ++ accBs) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 344
          [Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 x19, Val.int .w64 x20, Val.int .w64 x22,
           Val.int .w64 (ab 0 + 427#64), Val.int .w64 coreMagic10,
           Val.int .w64 x26, Val.int .w64 9#64]) →
      (ptsToUninit (ab 0 + 427#64) k ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full accBs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 343
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 + k)),
         Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 x19, Val.int .w64 x20, Val.int .w64 x22,
         Val.int .w64 (ab 0 + 427#64), Val.int .w64 48#64,
         Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 9#64] := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro accBs hSum _ hAfter
    have hCarve : ptsToUninit (ab 0 + 427#64) (k + 1) ⊢
        ptsToUninit (ab 0 + 427#64) k ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (427 + k)) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) k
      rwa [bv64_add_ofNat_eq] at h1
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (427 + k)) 1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs ∗
        ptsToUninit (ab 0 + 427#64) k ∗ F) ?_
    unfold CoreFpWpBlk
    have hSub1 : (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (427 + k) := by
      rw [bv64_add_sub1 _ _ (by omega), show 427 + (k + 1) - 1 = 427 + k by omega]
    prog_enter
    prog_pure_n 4
    rw [hSub1]
    prog_steps_block
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full [0x30#8] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs ∗
         ptsToUninit (ab 0 + 427#64) k ∗ F) ⊢
        (ptsToUninit (ab 0 + 427#64) k ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full (0x30#8 :: accBs) ∗ F) := by
      have hAdj : (ab 0 + BitVec.ofNat 64 (427 + k)) + 1#64 =
          ab 0 + BitVec.ofNat 64 (427 + (k + 1)) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq, Nat.add_assoc]
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full) (bs1 := [0x30#8]) (bs2 := accBs) hAdj
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full [0x30#8] ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs) ∗
          ptsToUninit (ab 0 + 427#64) k ∗ F) ?_
      refine Entails.trans (sepConj_mono hC (Entails.refl _)) ?_
      simp only [List.singleton_append]; sep_perm
    refine Entails.trans hMerge ?_
    have hUlt : (ab 0 + 427#64).ult (ab 0 + BitVec.ofNat 64 (427 + k)) = decide (0 < k) := by
      have h := bv64_add_ult_iff (ab 0) (a := 427) (b := 427 + k) (by omega) (by omega)
      rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl, h]
      by_cases hk : 0 < k <;> simp [hk] <;> omega
    rw [hUlt]
    cases k with
    | zero =>
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + 427#64) .full (0x30#8 :: accBs) ∗ F) ∗ ptsToUninit (ab 0 + 427#64) 0) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      simpa [List.replicate_one] using hAfter
    | succ k' =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]
      have hRep : List.replicate (k' + 1) 0x30#8 ++ (0x30#8 :: accBs) =
          List.replicate (k' + 1 + 1) 0x30#8 ++ accBs := by
        rw [List.replicate_succ' (n := k' + 1), List.append_assoc, List.singleton_append]
      exact ih (0x30#8 :: accBs) (by simp; omega) (by omega) (by simpa [hRep] using hAfter)

/-- Helper: `b373` trailing `'0'` pad (`pad(f, '0', w8 + 9, 9, 0)`) → `bFloatEmitEnd = 374`. -/
private theorem b373_f_trail_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x8 x26 : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {w8Plus9 : Nat} {F : SepProp}
    (hW8 : x8.truncate 32 + 9#32 = BitVec.ofNat 32 w8Plus9)
    (hLt : w8Plus9 < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn (td || decide (0 < (w8Plus9 - 9)))
        (acc ++ List.replicate (w8Plus9 - 9) 0x30#8) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 x29, Val.v128 v8', Val.int .w64 x26]) :
    (sc.fileOwn td acc ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 373
      [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
       Val.int .w64 x29, Val.v128 v8, Val.int .w64 x8, Val.int .w64 x26] := by
  unfold CoreFpWpBlk
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc td acc 0x30#8
      (BitVec.ofNat 32 w8Plus9) 9#32 0#32) => _
  · refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, by decide⟩
    · simpa using hW8
    · simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  have hPadLen : zigPadLen (BitVec.ofNat 32 w8Plus9) 9#32 0#32 = w8Plus9 - 9 := by
    unfold zigPadLen
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w8Plus9 < 2 ^ 32)]
    have h0 : (0#32 &&& 0x12000#32) = 0#32 := rfl
    rw [h0]; by_cases h : w8Plus9 ≤ 9 <;> simp [h] <;> omega
  change sc.fileOwn (td || decide (0 < zigPadLen (BitVec.ofNat 32 w8Plus9) 9#32 0#32))
      (acc ++ List.replicate (zigPadLen (BitVec.ofNat 32 w8Plus9) 9#32 0#32) 0x30#8) ∗ F ⊢ _
  rw [hPadLen]
  exact hEnd _ (by assumption)

/-- `%f`/`%F` fractional-limb emission loop (`b339..b348` → `b373` → `b374`). -/
private theorem b339_f_frac_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x26 : BitVec 64}
    {rIdx aIdx zIdx zMemIdx : Nat} {limbs memLimbs : List (BitVec 32)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hzLt : zIdx ≤ 1844) (hLimbsLt : LimbsLtBase limbs)
    (hZRelF :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      (limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧ zMemIdx = aIdx + memLimbs.length)) :
    ∀ (rem : Nat) (dIdx pRem : Nat) (pRemVal : BitVec 64) (td : Bool) (acc : List (BitVec 8)) (v8 : BitVec 128),
      pRemVal.truncate 32 = BitVec.ofNat 32 pRem →
      rIdx + 1 ≤ dIdx → dIdx + rem = zIdx → 1 ≤ rem → 1 ≤ pRem → pRem + 9 < 2 ^ 31 →
      let bigBase := ab 0 + 464#64
      let fracTail : List (BitVec 32) :=
        (List.range rem).map fun off =>
          let idx := dIdx + off
          if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
      (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
        (sc.fileOwn true (acc ++ fmtFpBodyF.emitFrac pRem fracTail) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 x29, Val.v128 v8', Val.int .w64 x26]) →
      (sc.fileOwn td acc ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 339
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
         Val.int .w64 pRemVal,
         Val.int .w64 (ab 0 + 427#64), Val.int .w64 coreMagic10,
         Val.int .w64 x26, Val.int .w64 9#64] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ hPos; omega
  | succ rem ih =>
    intro dIdx pRem pRemVal td acc v8 hPRem hdLo hSum _ hpPos hpLt bigBase fracTail hEnd
    unfold CoreFpWpBlk
    prog_enter
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
        (sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpOpsLoad ..)))
    have hdLoMin : min aIdx rIdx ≤ dIdx := by omega
    have hdLtZ : dIdx < zIdx := by omega
    have hReadCase : dIdx < aIdx ∨
        (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
         memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32 ∧
         (dIdx < zMemIdx ∨ (dIdx = aIdx ∧ zMemIdx = aIdx ∧ aIdx < 1844))) := by
      by_cases hda : dIdx < aIdx
      · exact Or.inl hda
      · right
        rcases hZRelF with ⟨hzEq, hzLeMem, hMemEq⟩ | ⟨_, _, hzLeA, _⟩
        · exact ⟨hzEq, hzLeMem, hMemEq, Or.inl (by omega)⟩
        · omega
    let v32 : BitVec 32 := if aIdx ≤ dIdx ∧ dIdx < aIdx + limbs.length then limbs.getD (dIdx - aIdx) 0#32 else 0#32
    have hvLt : v32.toNat < BASE := by
      dsimp [v32]; split
      · rename_i h
        have hk : dIdx - aIdx < limbs.length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact hLimbsLt _ (List.getElem_mem hk)
      · dsimp [BASE]; omega
    have hFracCons : fracTail = v32 ::
        ((List.range rem).map fun off =>
          let idx := dIdx + 1 + off
          if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32) := by
      dsimp [fracTail]
      rw [show rem + 1 = 1 + rem by omega, List.range_add, List.map_append, List.range_one,
        List.map_singleton, List.singleton_append, Nat.add_zero]
      congr 1
      · dsimp [v32]
        by_cases hda : aIdx ≤ dIdx
        · rcases hZRelF with ⟨hzEq, _, _⟩ | ⟨_, _, hzLeA, _⟩
          · simp [hda, show dIdx < aIdx + limbs.length by omega]
          · omega
        · simp [hda]
      · rw [List.map_map]; congr 1; funext off
        dsimp only [Function.comp_apply]; rw [show dIdx + (1 + off) = dIdx + 1 + off by omega]
    let ds := fmtU32Pad9Digits v32.toNat
    have hDsLen : ds.length = 9 := fmtU32Pad9Digits_length hvLt
    have hFocus := bigBufOwn_read_u32_gen bigBase rIdx aIdx zIdx zMemIdx dIdx limbs memLimbs hdLoMin hReadCase
    refine Entails.trans (by sep_perm : _ ⊢
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
        (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
    refine Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 ∗
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
         sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
         ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32) ∗
        sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗ F) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    -- Shared continuation from `b344`: emit `ds.take (min pRem 9)`, reclaim `buf`, advance `dIdx` & `pRem`.
    have hTo344 :
        (ptsTo (ab 0 + 427#64) .full ds ∗
         sc.fileOwn td acc ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 344
          [Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
           Val.int .w64 pRemVal,
           Val.int .w64 (ab 0 + 427#64), Val.int .w64 coreMagic10,
           Val.int .w64 x26, Val.int .w64 9#64] := by
      unfold CoreFpWpBlk
      refine Entails.trans (by sep_perm : _ ⊢
          sc.fileOwn td acc ∗ ptsTo (ab 0 + 427#64) .full ds ∗
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
      refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td acc) (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo sc.fAddr .full [0#8] ∗
          ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗
           ptsTo (ab 0 + 427#64) .full ds ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗ ptsTo sc.fAddr .full [0#8]) ∗
          ptsTo (ab 0 + 427#64) .full ds ∗
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      let takeN := min pRem 9
      have hTakeLen : (ds.take takeN).length = takeN := by rw [List.length_take, hDsLen]; omega
      have hSplitDs : ptsTo (ab 0 + 427#64) .full ds ⊢
          ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
          ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN) :=
        spatial_ptsTo_carve_prefix rfl rfl rfl (by omega) rfl
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (ab 0 + 427#64) .full ds ∗
          (sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
      refine Entails.trans (sepConj_mono hSplitDs (Entails.refl _)) ?_
      have hMinSel : BitVec.zeroExtend 64
          (if (BitVec.truncate 32 pRemVal).ult 9#32 = true
           then BitVec.truncate 32 pRemVal else 9#32) =
          BitVec.ofNat 64 takeN := by
        rw [hPRem]
        have hUlt : (BitVec.ofNat 32 pRem).ult 9#32 = decide (pRem < 9) := by
          simp only [BitVec.ult, BitVec.toNat_ofNat]
          have hm : pRem % 2 ^ 32 = pRem := by omega
          rw [hm]
        rw [hUlt]; dsimp [takeN]
        by_cases h : pRem < 9
        · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h)]
          apply BitVec.eq_of_toNat_eq; simp; omega
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_lt h)]
          rfl
      prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc (ab 0 + 427#64) .full td acc (ds.take takeN)) => _r0
      · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
        · rw [hMinSel, hTakeLen]
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      prog_steps_block
      prog_steps_block
      -- Reclaim `ds.take takeN ∗ ds.drop takeN` back to `|==> ptsToUninit (ab 0 + 427#64) 9`.
      have hRec :
          ((⌜_r0 = BitVec.ofNat 64 (ds.take takeN).length⌝ ∗
            ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗ sc.fileOwn true (acc ++ ds.take takeN)) ∗
           ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN) ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
          (sc.fileOwn true (acc ++ ds.take takeN) ∗
           (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) := by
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
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ∗
            ⌜_r0 = BitVec.ofNat 64 (ds.take takeN).length⌝) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (sepConj_mono (Entails.trans hJoin hDown) (Entails.refl _)) ?_
        sep_perm
      refine Entails.trans hRec ?_
      have hAdv : (bigBase + BitVec.ofNat 64 (4 * dIdx)) + 4#64 = bigBase + BitVec.ofNat 64 (4 * (dIdx + 1)) := by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_ofNat_eq, Nat.mul_add]
      have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
      have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
      have hUge : (bigBase + BitVec.ofNat 64 (4 * zIdx)).ule (bigBase + BitVec.ofNat 64 (4 * (dIdx + 1))) =
          decide (rem = 0) := by
        rw [bv64_add_ule_iff bigBase (by omega) (by omega)]
        by_cases h0 : rem = 0 <;> simp [h0] <;> omega
      rw [hAdv, hMagic, hUge]
      cases rem with
      | zero =>
        simp only [↓reduceIte, decide_true]
        refine Entails.trans (by sep_perm : _ ⊢
            (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
            (sc.fileOwn true (acc ++ ds.take takeN) ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
        refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_373)
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true (acc ++ ds.take takeN) ∗
            (ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
        refine b373_f_trail_pad_ok (w8Plus9 := pRem) ?_ (by omega) ?_
        · simp only [bv32_trunc_zext64, hPRem]; bv_omega
        · intro v8' hv8'
          have hEmit : fmtFpBodyF.emitFrac pRem fracTail =
              ds.take takeN ++ List.replicate (pRem - 9) 0x30#8 := by
            rw [hFracCons]; unfold fmtFpBodyF.emitFrac
            simp only [show (pRem == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
              List.range_zero, List.map_nil]
            dsimp [ds, takeN]
            by_cases hle : pRem ≤ 9
            · simp [hle, show pRem - 9 = 0 by omega, Nat.min_eq_left hle]
            · simp only [hle, ↓reduceIte, fmtFpBodyF.emitFrac, Nat.min_eq_right (by omega : 9 ≤ pRem)]
              rw [List.take_of_length_le (by rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9)]
          rw [List.append_assoc, ← hEmit]
          simpa using hEnd v8' (hv8'.trans (by assumption))
      | succ rem' =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hSlt : (9#32 : BitVec 32).slt (BitVec.truncate 32 pRemVal) = decide (9 < pRem) := by
          rw [hPRem]; simp only [BitVec.slt,
            bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 pRem).toNat < 2 ^ 31)]
          have h9 : (9#32 : BitVec 32).toInt = 9 := rfl
          rw [h9]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pRem < 2 ^ 32), Int.ofNat_eq_natCast]
          by_cases h : 9 < pRem <;> simp [h] <;> omega
        rw [hSlt]
        by_cases hgt9 : 9 < pRem
        · simp only [hgt9, decide_true, ↓reduceIte]
          refine ih (dIdx + 1) (pRem - 9) (BitVec.zeroExtend 64 (BitVec.truncate 32 pRemVal - 9#32))
            true (acc ++ ds.take takeN) _ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) ?_
          · simp only [bv32_trunc_zext64, hPRem]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
          intro v8' hv8'
          have hEmit : fmtFpBodyF.emitFrac pRem fracTail =
              ds.take takeN ++ fmtFpBodyF.emitFrac (pRem - 9)
                ((List.range (rem' + 1)).map fun off =>
                  let idx := dIdx + 1 + off
                  if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32) := by
            rw [hFracCons]
            have hStep : ∀ tail, fmtFpBodyF.emitFrac pRem (v32 :: tail) =
                fmtU32Pad9Digits v32.toNat ++ fmtFpBodyF.emitFrac (pRem - 9) tail := fun tail => by
              simp only [fmtFpBodyF.emitFrac, show (pRem == 0) = false by simp; omega,
                Bool.false_eq_true, show ¬(pRem ≤ 9) by omega, ↓reduceIte]
            rw [hStep]
            dsimp [ds, takeN]
            rw [Nat.min_eq_right (by omega : 9 ≤ pRem),
                List.take_of_length_le (by rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9)]
          rw [List.append_assoc, ← hEmit]
          exact hEnd v8' (hv8'.trans (by assumption))
        · simp only [hgt9, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          refine Entails.trans (by sep_perm : _ ⊢
              (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
              (sc.fileOwn true (acc ++ ds.take takeN) ∗
               BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
          refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_373)
          refine Entails.trans (by sep_perm : _ ⊢
              sc.fileOwn true (acc ++ ds.take takeN) ∗
              (ptsToUninit (ab 0 + 427#64) 9 ∗
               BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
          refine b373_f_trail_pad_ok (w8Plus9 := pRem) ?_ (by omega) ?_
          · simp only [bv32_trunc_zext64, hPRem]; bv_omega
          · intro v8' hv8'
            have hEmit : fmtFpBodyF.emitFrac pRem fracTail = ds.take takeN := by
              rw [hFracCons]; unfold fmtFpBodyF.emitFrac
              simp only [show (pRem == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
                show pRem ≤ 9 by omega]
              dsimp [ds, takeN]; rw [Nat.min_eq_left (by omega : pRem ≤ 9)]
            have hSub0 : pRem - 9 = 0 := by omega
            simp only [hSub0, List.replicate_zero, List.append_nil, ← hEmit, Bool.true_or]
            exact hEnd v8' (hv8'.trans (by assumption))
    -- Dispatch `v32 = 0` (`b343` 9 zeros) vs `v32 ≠ 0` (`b340 → b341 → b342 → b343/b344`).
    by_cases hv0 : v32 = 0#32
    · simp only [hv0, beq_self_eq_true, ↓reduceIte]
      have hDsEq : ds = List.replicate 9 0x30#8 := by simp [ds, hv0, fmtU32Pad9Digits_zero]
      have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 (427 + 9)) .full ([] : List (BitVec 8)) = emp := by
        simp [ptsTo_nil]
      refine Entails.trans ?_ (b343_zero_pad_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
        (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x29 := x29)
        (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx)) (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
        (x22 := pRemVal) (x26 := x26) (v8 := v8)
        (F := sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
        hab 9 [] (by simp) (by omega) ?_)
      · rw [hEmp]; sep_perm
      · rw [List.append_nil, ← hDsEq]; exact hTo344
    · have hvPos : 0 < v32.toNat :=
        Nat.pos_of_ne_zero (fun h => hv0 (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hBeq0 : (v32 == 0#32) = false := by simp [hv0]
      simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hV64 : BitVec.zeroExtend 64 v32 = BitVec.ofNat 64 v32.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have hLenRawLe : (fmtDecDigitsRaw v32.toNat).length ≤ 9 :=
        fmtDecDigitsRaw_len_le_of_lt_pow10 9 v32.toNat (by dsimp [BASE] at hvLt; omega)
      have hLenRawGe : 1 ≤ (fmtDecDigitsRaw v32.toNat).length :=
        fmtDecDigitsRaw_pos_len_ge1 hvPos (by dsimp [BASE] at hvLt; omega)
      rw [hV64]
      refine Entails.trans ?_ (b341_fmt_u_loop_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
        (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x29 := x29)
        (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx)) (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
        (x22 := pRemVal) (x26 := x26) (v8 := v8)
        (F := sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
        v32.toNat [] hvPos hvLt (by simp; omega) ?_)
      · have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 436) .full ([] : List (BitVec 8)) = emp := by
          simp [ptsTo_nil]
        simp only [List.length_nil, Nat.sub_zero, hEmp]; sep_perm
      · simp only [List.append_nil]
        generalize hRaw : fmtDecDigitsRaw v32.toNat = raw at hLenRawLe hLenRawGe ⊢
        prog_steps_block
        have hUle : (ab 0 + BitVec.ofNat 64 (436 - raw.length)).ule (ab 0 + 427#64) =
            decide (raw.length = 9) := by
          rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
              bv64_add_ule_iff (ab 0) (by omega) (by omega)]
          by_cases h9 : raw.length = 9 <;> simp [h9] <;> omega
        rw [hUle]
        have hDsEq : ds = List.replicate (9 - raw.length) 0x30#8 ++ raw := by
          rw [← hRaw]; exact fmtU32Pad9Digits_pos hvPos hvLt
        by_cases h9 : raw.length = 9
        · simp only [h9, decide_true, ↓reduceIte]
          have hDs9 : ds = raw := by simp [hDsEq, h9]
          refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo (ab 0 + 427#64) .full raw ∗ sc.fileOwn td acc ∗
               BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ∗
              ptsToUninit (ab 0 + 427#64) 0) ?_
          refine Entails.trans (sepConj_elim_left _ _) ?_
          simpa [hDs9] using hTo344
        · simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [show 436 - raw.length = 427 + (9 - raw.length) by omega]
          refine b343_zero_pad_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
            (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x29 := x29)
            (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx)) (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
            (x22 := pRemVal) (x26 := x26) (v8 := v8)
            (F := sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
            hab (9 - raw.length) raw (by omega) (by omega) ?_
          rw [← hDsEq]; exact hTo344

/-- Complete Part 2 (`bFloatEmitF = 319 .. b348, b372..b373` → `bFloatEmitEnd = 374`):
    emits exact `fmtFpBodyF rIdx aIdx p' fl limbs` to `sc.fileOwn`. -/
theorem core_fp_emit_f_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zMemIdx : Nat} {sPtr fp pVal wVal : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl : BitVec 32}
    {limbs memLimbs : List (BitVec 32)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hrLt : rIdx < 1844) (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844)
    (hLimbsLt : LimbsLtBase limbs)
    (hEmptyLe : limbs = [] → rIdx ≤ aIdx)
    (hZRelF :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      (limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧ zMemIdx = aIdx + memLimbs.length))
    (hMemCovF : aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)
    (hPVal : pVal.truncate 32 = BitVec.ofNat 32 p') (hPLt : p' + 9 < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true (acc ++ fmtFpBodyF rIdx aIdx p' fl limbs) ∗
       ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) :
    (printfCoreFpRodataMem symAddr ∗
     sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitF
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 wVal] := by
  let bigBase := ab 0 + 464#64
  have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
  unfold CoreFpWpBlk
  prog_steps_block
  have hMinSel :
      (if (bigBase + BitVec.ofNat 64 (4 * rIdx)).ult (bigBase + BitVec.ofNat 64 (4 * aIdx)) = true
       then bigBase + BitVec.ofNat 64 (4 * rIdx)
       else bigBase + BitVec.ofNat 64 (4 * aIdx)) =
      bigBase + BitVec.ofNat 64 (4 * min aIdx rIdx) := by
    rw [bv64_add_ult_iff bigBase (by omega) (by omega)]
    by_cases h : rIdx < aIdx
    · simp only [show 4 * rIdx < 4 * aIdx by omega, decide_true, ↓reduceIte,
        Nat.min_eq_right (Nat.le_of_lt h)]
    · simp only [show ¬(4 * rIdx < 4 * aIdx) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.min_eq_left (Nat.le_of_not_lt h)]
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  change _ ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 320 _
  rw [hMinSel, hMagic]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 427#64) 9 ∗
      (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
       (printfCoreFpRodataMem symAddr ∗
        ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F))) ?_
  refine Entails.trans (sepConj_mono (bupd_intro _) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
      BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
      (printfCoreFpRodataMem symAddr ∗
       ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F)) ?_
  refine b320_f_int_loop_ok hab hBigNoWrap hrLt haLt hLimbsLt hEmptyLe hZRelF hMemCovF
    (rIdx + 1 - min aIdx rIdx) (min aIdx rIdx) td acc v8 (Nat.le_refl _) (by omega) (by omega) ?_
  intro v8_1 hv8_1
  let intBytes : List (BitVec 8) :=
    (List.range (rIdx + 1 - min aIdx rIdx)).flatMap fun off =>
      let idx := min aIdx rIdx + off
      let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
      if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v
  have hSegEq :
      ((List.range (rIdx + 1 - min aIdx rIdx)).flatMap fun off =>
        let idx := min aIdx rIdx + off
        let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
        if idx == min aIdx rIdx then fmtU32MinDigits v else fmtU32Pad9Digits v) = intBytes := by
    dsimp [intBytes]; congr 1; funext off
    have hEq : (min aIdx rIdx + off == min aIdx rIdx) = (off == 0) := by
      by_cases h : off = 0
      · simp [h]
      · simp only [beq_eq_false_iff_ne.mpr (show min aIdx rIdx + off ≠ min aIdx rIdx by omega),
          beq_eq_false_iff_ne.mpr h]
    rw [hEq]
  rw [hSegEq]
  -- At `b334`: absorb `|==> ptsToUninit (ab 0 + 427#64) 9` at `b334`'s `.load .w32` (`[ab 0 + 288]`).
  unfold CoreFpWpBlk
  prog_enter
  prog_pure
  refine Entails.trans (by sep_perm : _ ⊢
      (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
      (sc.fileOwn true (acc ++ intBytes) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F)) ?_
  refine Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpOpsLoad ..)))
  prog_steps_block
  -- Helper for `b337` (used on both dot-skipped and dot-emitted paths).
  have hAt337 : ∀ (accMid : List (BitVec 8)) (v8m : BitVec 128),
      (∀ v8' : BitVec 128, v8'.truncate 64 = v8m.truncate 64 →
        let tail : List (BitVec 8) :=
          if p' = 0 then []
          else
            fmtFpBodyF.emitFrac p'
              (if rIdx + 1 < zIdx then
                (List.range (zIdx - (rIdx + 1))).map fun off =>
                  let idx := rIdx + 1 + off
                  if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
               else [])
        (printfCoreFpRodataMem symAddr ∗
         sc.fileOwn true (accMid ++ tail) ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
          [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
           Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) →
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true accMid ∗
       ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 337
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 10#64, Val.int .w64 fp, Val.v128 v8m,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * (rIdx + 1))),
         Val.int .w64 pVal, Val.int .w64 (ab 0 + 427#64),
         Val.int .w64 coreMagic10, Val.int .w64 wVal] := by
    intro accMid v8m hFin
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hPVal]
    have hSlt1 : (BitVec.ofNat 32 p').slt 1#32 = decide (p' = 0) := by
      simp only [BitVec.slt,
        bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 p').toNat < 2 ^ 31)]
      have h1 : (1#32 : BitVec 32).toInt = 1 := rfl
      rw [h1]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p' < 2 ^ 32), Int.ofNat_eq_natCast]
      by_cases h0 : p' = 0 <;> simp [h0] <;> omega
    rw [hSlt1]
    by_cases hp0 : p' = 0
    · simp only [hp0, decide_true, ↓reduceIte]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          sc.fileOwn true accMid ∗
          (printfCoreFpRodataMem symAddr ∗
           ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 0 ||| (fl &&& 8#32)) ∗
           ptsToUninit (ab 0 + 427#64) 9 ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
      refine b373_f_trail_pad_ok (w8Plus9 := 9) (by simp [hPVal, hp0]) (by omega) ?_
      intro v8' hv8'
      refine Entails.trans (by sep_perm : _ ⊢
          printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (accMid ++ []) ∗
          ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 0 ||| (fl &&& 8#32)) ∗
          ptsToUninit (ab 0 + 427#64) 9 ∗
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
      simpa [hp0] using hFin v8' hv8'
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hUge : (bigBase + BitVec.ofNat 64 (4 * zIdx)).ule (bigBase + BitVec.ofNat 64 (4 * (rIdx + 1))) =
          decide (¬(rIdx + 1 < zIdx)) := by
        rw [bv64_add_ule_iff bigBase (by omega) (by omega)]
        by_cases h : rIdx + 1 < zIdx <;> simp [h] <;> omega
      rw [hUge]
      by_cases hrz : rIdx + 1 < zIdx
      · simp only [hrz, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 427#64) 9 ∗
            (sc.fileOwn true accMid ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
             (printfCoreFpRodataMem symAddr ∗
              ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
              ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F))) ?_
        refine Entails.trans (sepConj_mono (bupd_intro _) (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true accMid ∗ (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
            (printfCoreFpRodataMem symAddr ∗
             ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F)) ?_
        refine b339_f_frac_loop_ok hab hBigNoWrap hzLt hLimbsLt hZRelF
          (zIdx - (rIdx + 1)) (rIdx + 1) p' pVal true accMid v8m hPVal
          (Nat.le_refl _) (by omega) (by omega) (by omega) hPLt ?_
        intro v8' hv8'
        refine Entails.trans (by sep_perm : _ ⊢
            printfCoreFpRodataMem symAddr ∗
            sc.fileOwn true (accMid ++ fmtFpBodyF.emitFrac p'
              ((List.range (zIdx - (rIdx + 1))).map fun off =>
                let idx := rIdx + 1 + off
                if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32)) ∗
            ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
            ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
            ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
            ptsToUninit (ab 0 + 427#64) 9 ∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
        simpa [hp0, hrz] using hFin v8' hv8'
      · simp only [hrz, not_false_eq_true, decide_true, ↓reduceIte]
        prog_steps_block
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true accMid ∗
            (printfCoreFpRodataMem symAddr ∗
             ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
        refine b373_f_trail_pad_ok (w8Plus9 := p' + 9) (by simp [hPVal]; bv_omega) (by omega) ?_
        intro v8' hv8'
        have hSub : p' + 9 - 9 = p' := by omega
        rw [hSub]
        refine Entails.trans (by sep_perm : _ ⊢
            printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (accMid ++ List.replicate p' 0x30#8) ∗
            ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
            ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
            ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
            ptsToUninit (ab 0 + 427#64) 9 ∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
        simpa [hp0, hrz, fmtFpBodyF.emitFrac] using hFin v8' hv8'
  -- Branch on `w15 = (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32`.
  have hOrZero : ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32) = decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    dsimp [flAltForm]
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
  by_cases hno : p' = 0 ∧ (fl &&& flAltForm) = 0#32
  · simp only [show decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) = true from decide_eq_true hno, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (acc ++ intBytes) ∗
        ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
    refine hAt337 (acc ++ intBytes) v8_1 ?_
    intro v8' hv8'
    have hBody : fmtFpBodyF rIdx aIdx p' fl limbs = intBytes := by
      unfold fmtFpBodyF; obtain ⟨rfl, hfl⟩ := hno
      simp [hfl, intBytes]
    dsimp only
    rw [show (if p' = 0 then ([] : List (BitVec 8)) else
          fmtFpBodyF.emitFrac p'
            (if rIdx + 1 < zIdx then
              (List.range (zIdx - (rIdx + 1))).map fun off =>
                let idx := rIdx + 1 + off
                if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
             else [])) = [] by simp [hno.1],
      List.append_nil, ← hBody]
    exact hEnd v8' (hv8'.trans hv8_1)
  · simp only [show decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) = false from decide_eq_false hno,
      Bool.false_eq_true, ↓reduceIte]
    -- `b335`: `ldrb w8, [x23]` (= 0) → `b336`: `__fwritex(symDotStr, 1, f)` → `b337`.
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true (acc ++ intBytes) ∗
        (printfCoreFpRodataMem symAddr ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc true (acc ++ intBytes)) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo sc.fAddr .full [0#8] ∗
        ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true (acc ++ intBytes)) ∗
         printfCoreFpRodataMem symAddr ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true (acc ++ intBytes)) ∗ ptsTo sc.fAddr .full [0#8]) ∗
        printfCoreFpRodataMem symAddr ∗
        ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
    -- Duplicate persistent `printfCoreFpRodataMem` and extract `[0x2e#8]`.
    have hDup : printfCoreFpRodataMem symAddr ⊢
        ptsTo (symAddr symDotStr) .discarded [0x2e#8] ∗ printfCoreFpRodataMem symAddr :=
      Entails.trans (by sep_perm : printfCoreFpRodataMem symAddr ⊢
          printfCoreFpRodataMem symAddr ∗ printfCoreFpRodataMem symAddr)
        (sepConj_mono (rodata_dot_byte symAddr) (Entails.refl _))
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗
        (sc.fileOwn true (acc ++ intBytes) ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine Entails.trans (sepConj_mono hDup (Entails.refl _)) ?_
    prog_steps_block
    prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc (symAddr symDotStr) .discarded
        true (acc ++ intBytes) [0x2e#8]) => _r0
    · exact ⟨rfl, rfl, rfl, by decide, by simp; have := (symAddr symDotStr).isLt; omega⟩
    prog_steps_block
    rw [hMagic]
    refine Entails.trans (by sep_perm : _ ⊢
        (printfCoreFpRodataMem symAddr ∗
         sc.fileOwn true (acc ++ intBytes ++ [0x2e#8]) ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ∗
        (⌜_r0 = 1#64⌝ ∗ ptsTo (symAddr symDotStr) .discarded [0x2e#8])) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine hAt337 (acc ++ intBytes ++ [0x2e#8]) _ ?_
    intro v8' hv8'
    have hBody : fmtFpBodyF rIdx aIdx p' fl limbs =
        intBytes ++ [0x2e#8] ++
        (if p' = 0 then []
         else fmtFpBodyF.emitFrac p'
          (if rIdx + 1 < zIdx then
            (List.range (zIdx - (rIdx + 1))).map fun off =>
              let idx := rIdx + 1 + off
              if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
           else [])) := by
      unfold fmtFpBodyF
      have hcond : (p' == 0 && (fl &&& flAltForm) == 0#32) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hp : p' = 0
        · right; intro hfl; exact hno ⟨hp, hfl⟩
        · left; exact hp
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, intBytes]
      rcases hZRelF with ⟨hzEq, _, _⟩ | ⟨hNil, _, hzLeA, _⟩
      · rw [← hzEq]
        by_cases hp : p' = 0
        · subst hp; simp only [↓reduceIte]
          cases hL : (if rIdx + 1 < zIdx then
              (List.range (zIdx - (rIdx + 1))).map fun off =>
                let idx := rIdx + 1 + off
                if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
              else []) <;> simp [fmtFpBodyF.emitFrac]
        · simp [hp]
      · subst hNil
        have hMapZero : ∀ (hi : Nat), hi ≤ aIdx →
            (if rIdx + 1 < hi then
              (List.range (hi - (rIdx + 1))).map fun off =>
                let idx := rIdx + 1 + off
                if idx ≥ aIdx then ([] : List (BitVec 32)).getD (idx - aIdx) 0#32 else 0#32
             else []) = List.replicate (hi - (rIdx + 1)) 0#32 := by
          intro hi hle
          by_cases hlt : rIdx + 1 < hi
          · simp only [hlt, ↓reduceIte]
            apply List.ext_getElem (by simp)
            intro i hi1 _
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
            have hnot : ¬(rIdx + 1 + i ≥ aIdx) := by simp at hi1; omega
            simp [hnot]
          · simp [hlt, show hi - (rIdx + 1) = 0 by omega]
        simp only [List.length_nil, Nat.add_zero]
        rw [hMapZero aIdx (Nat.le_refl _), hMapZero zIdx hzLeA,
          emitFrac_replicate_zero, emitFrac_replicate_zero]
        by_cases hp : p' = 0
        · subst hp; simp
        · simp [hp]
    dsimp only
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc intBytes, ← hBody]
    exact hEnd v8' ((hv8'.trans (by assumption)).trans hv8_1)


end VerifiedLibraries.Musl.Snprintf.Zig
