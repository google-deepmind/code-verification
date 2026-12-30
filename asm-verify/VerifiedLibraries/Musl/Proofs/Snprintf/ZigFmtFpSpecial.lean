/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel

import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.F128Exact
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpExtract
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Core.BV.Solve

/-!
# Decimal Floating-Point Entry, Special Values, & Finite Fork of Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpSpecial`)

Verifies Phase 1 (`bFloatEntry = 102` .. `b119`, `b166` → `bFloatExtract = 167` or `bLoop = 1`)
of Zig 0.17.1 / musl 1.2.5 `fmt_fp` inlined into `zigPrintfCore` on ProofLib V5 `MidProg`
(`CoreFpWpBlk`):

- Entry guard (`b102`), sign extraction via `__signbitl` (`b103`), in-place sign flip (`b104`),
  sign/space prefix selection (`b106`..`b109`), and classification via `__fpclassifyl` (`b110`).
- Infinite / NaN emission (`bFloatInfNan = 114` .. `b118` → `bLoop = 1`): `__netf2(|y|, |y|)`,
  case-sensitive `INF`/`inf`/`NAN`/`nan` selection, left space `pad`, prefix `__fwritex`,
  3-byte special `__fwritex`, right space `pad`, `coreMagic10` reload, and full frame reclaim,
  matching `FmtFp.fmtFpDecBytes`.
- Finite path (`b111`..`b113`, `b119`, `b166` → `bFloatExtract = 167`): `frexpl(|y|, &e2)`,
  doubling via `__floatsitf(2)` + `__multf3`, zero test via `__eqtf2(y, 0.0L)`, `%a` vs decimal
  fork, and `0x1p28` scaling via `__extenddftf2` + `__multf3`, handing off exact `bFloatExtract`
  arguments and `FloatExtractFrame` aligned with `FmtFp.fmtFpDecBytes`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.F128
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. Public Block Arguments, Prefix Address, & Float Frame Contracts -/

public section

/-- Exact 11-value entry argument list for `bFloatEntry` (`b102`, `off=0x05d4`). -/
@[expose] def coreFloatEntryArgs (cnt : Nat) (fAddr sPtr : BitVec 64)
    (fl : BitVec 32) (fp : BitVec 64) (v8 : BitVec 128)
    (xp : Bool) (t w p : BitVec 32) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt),
   Val.int .w64 fAddr,
   Val.int .w64 sPtr,
   Val.int .w64 ((fl &&& 0xfffeffff#32).zeroExtend 64),
   Val.int .w64 fp,
   Val.v128 v8,
   Val.int .w64 (fl.zeroExtend 64),
   Val.int .w64 (if xp then 1#64 else 0#64),
   Val.int .w64 (t.zeroExtend 64),
   Val.int .w64 (w.zeroExtend 64),
   Val.int .w64 (p.zeroExtend 64)]

/-- Exact 9-value entry argument list for `bFloatExtract` (`b167`, `off=0x0a68`). -/
@[expose] def coreFloatExtractArgs (cnt : Nat) (fAddr sPtr fp : BitVec 64)
    (v8 : BitVec 128) (e2 p0 w : BitVec 32) (yScaled : BitVec 128) : List Val :=
  [Val.int .w64 (BitVec.ofNat 64 cnt),
   Val.int .w64 fAddr,
   Val.int .w64 sPtr,
   Val.int .w64 fp,
   Val.v128 v8,
   Val.int .w64 (e2.zeroExtend 64),
   Val.int .w64 (p0.zeroExtend 64),
   Val.int .w64 (w.zeroExtend 64),
   Val.v128 yScaled]

/-- Deterministic `.rodata` prefix pointer selected for `(y, fl)` inside `zigFloatPrefixStrAtom`. -/
@[expose] def floatPrefixAddr (symAddr : SymId → BitVec 64) (y : BitVec 128) (fl : BitVec 32) :
    BitVec 64 :=
  if FmtFp.f128Sign y then symAddr symFloatPrefix0
  else if (fl &&& FmtFp.flMarkPos) != 0#32 then symAddr symFloatPrefix3
  else if (fl &&& FmtFp.flPadPos) != 0#32 then symAddr symFloatPrefix1 + 5#64
  else symAddr symFloatPrefix1

/-- Mutable float scratch regions from `FloatFrameActive` excluding `arg[8..16)` (`ab 0 + 392`, 8 B),
    which is joined with `arg[0..8)` into `ptsToU128 (ab 0 + 384#64) .full y` before `bFloatEntry`. -/
@[expose] def FloatFrameActiveNoArg (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 104 ∗
  ptsToUninit (ab 0 + 108#64) 28 ∗
  ptsToUninit (ab 0 + 288#64) 72 ∗
  ptsToUninit (ab 0 + 400#64) 64 ∗
  ptsToUninit (ab 0 + 464#64) 7376 ∗
  ptsToUninit (ab 1) 4 ∗
  ptsToUninit (ab 1 + 4#64) 4

/-- Split `FloatFrameActive` into `FloatFrameActiveNoArg` and `arg[8..16)` (`ab 0 + 392`, 8 B). -/
theorem floatFrameActive_split_arg (ab : AllocaId → BitVec 64) :
    FloatFrameActive ab ⊢ FloatFrameActiveNoArg ab ∗ ptsToUninit (ab 0 + 392#64) 8 := by
  unfold FloatFrameActive FloatFrameActiveNoArg; sep_perm

/-- Reassemble `FloatFrameActiveNoArg` and `arg[8..16)` back into `FloatFrameActive`. -/
theorem floatFrameActive_join_arg (ab : AllocaId → BitVec 64) :
    (FloatFrameActiveNoArg ab ∗ ptsToUninit (ab 0 + 392#64) 8) ⊢ FloatFrameActive ab := by
  unfold FloatFrameActive FloatFrameActiveNoArg; sep_perm

/-- Disjoint local stack frame layout at `bFloatExtract` (`b167`, `off=0x0a68`).
    Covers every byte of `CoreFrameDead` + `ab 0 + 104` (4 B) + `ab 0 + 384..392` (8 B), with
    `arg` (`+384..400`) and sign-flip scratch (`+304..360`) already downgraded to `ptsToUninit`. -/
@[expose] def FloatExtractFrame (ab : AllocaId → BitVec 64) (nlArgAddr nlTypeAddr : BitVec 64)
    (pfx : BitVec 64) (pl : Nat) (t fl e2 : BitVec 32) (y2 : BitVec 128) : SepProp :=
  FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
  ptsToUninit (ab 0) 64 ∗
  ptsToU32 (ab 0 + 64#64) .full (if pl = 0 then 1#32 else 0#32) ∗
  ptsToUninit (ab 0 + 68#64) 12 ∗
  ptsToU64 (ab 0 + 80#64) .full pfx ∗
  ptsToUninit (ab 0 + 88#64) 4 ∗
  ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
  ptsToU32 (ab 0 + 96#64) .full t ∗
  ptsToUninit (ab 0 + 100#64) 4 ∗
  ptsToU32 (ab 0 + 104#64) .full fl ∗
  ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗
  ptsToUninit (ab 0 + 112#64) 24 ∗
  ptsToU128 (ab 0 + 288#64) .full y2 ∗
  ptsToUninit (ab 0 + 304#64) 56 ∗
  ptsToUninit (ab 0 + 384#64) 8 ∗
  ptsToUninit (ab 0 + 392#64) 8 ∗
  ptsToUninit (ab 0 + 400#64) 64 ∗
  ptsToUninit (ab 0 + 464#64) 7376 ∗
  ptsToUninit (ab 1) 4 ∗
  ptsToU32 (ab 1 + 4#64) .full e2

/-- Extract persistent prefix byte ownership and VA bound for `floatPrefixAddr` from
    `printfCoreFpRodataMem`. -/
theorem printfCoreFpRodataMem_prefix (symAddr : SymId → BitVec 64) (y : BitVec 128)
    (fl : BitVec 32) :
    printfCoreFpRodataMem symAddr ⊢
      ⌜(floatPrefixAddr symAddr y fl).toNat + (FmtFp.fmtFpPrefixBytes y fl).length ≤ 2 ^ 64⌝ ∗
      ptsTo (floatPrefixAddr symAddr y fl) .discarded (FmtFp.fmtFpPrefixBytes y fl) := by
  have hProj : printfCoreFpRodataMem symAddr ⊢
      ⌜symAddr symFloatPrefix1 = symAddr symFloatPrefix0 + 1#64 ∧
        symAddr symFloatPrefix3 = symAddr symFloatPrefix0 + 3#64⌝ ∗
      ptsTo (symAddr symFloatPrefix0) .discarded zigFloatPrefixStrAtom.bytes := by
    unfold printfCoreFpRodataMem
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜_⌝ ∗ ptsTo (symAddr symFloatPrefix0) .discarded zigFloatPrefixStrAtom.bytes) ∗ _)
      (sepConj_elim_left _ _)
  refine Entails.trans hProj (pure_sepConj_elim_left fun ⟨hP1, hP3⟩ => ?_)
  have hDup : ptsTo (symAddr symFloatPrefix0) .discarded zigFloatPrefixStrAtom.bytes ⊢
      ptsTo (symAddr symFloatPrefix0) .discarded zigFloatPrefixStrAtom.bytes ∗
      ptsTo (symAddr symFloatPrefix0) .discarded zigFloatPrefixStrAtom.bytes := by
    rw [← pers_dup]; exact Entails.refl _
  refine Entails.trans hDup (Entails.trans (sepConj_mono
    (AtomSep.ptsTo_va_bound (by decide : zigFloatPrefixStrAtom.bytes ≠ [])) (Entails.refl _)) ?_)
  refine pure_sepConj_elim_left fun hVaRaw => ?_
  have hVa19 : (symAddr symFloatPrefix0).toNat + 19 ≤ 2 ^ 64 := by
    have hLen : zigFloatPrefixStrAtom.bytes.length = 19 := by decide
    have hLim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  have hSlice : ∀ (off len : Nat) (bs : List (BitVec 8)),
      off < 19 → off + len ≤ 19 →
      (zigFloatPrefixStrAtom.bytes.drop off).take len = bs →
      ptsTo (symAddr symFloatPrefix0) .discarded zigFloatPrefixStrAtom.bytes ⊢
        ⌜(symAddr symFloatPrefix0 + BitVec.ofNat 64 off).toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo (symAddr symFloatPrefix0 + BitVec.ofNat 64 off) .discarded bs := by
    intro off len bs hOffLt hB hEq
    have hLen19 : zigFloatPrefixStrAtom.bytes.length = 19 := by decide
    have hBsLen : bs.length = len := by rw [← hEq]; simp [hLen19]; omega
    have hParts : zigFloatPrefixStrAtom.bytes =
        zigFloatPrefixStrAtom.bytes.take off ++ bs ++ zigFloatPrefixStrAtom.bytes.drop (off + len) := by
      rw [← hEq, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hSum : (zigFloatPrefixStrAtom.bytes.take off).length + bs.length +
        (zigFloatPrefixStrAtom.bytes.drop (off + len)).length ≤ 2 ^ 64 := by
      simp [hLen19, hBsLen]; omega
    have hTakeLen : (zigFloatPrefixStrAtom.bytes.take off).length = off := by simp [hLen19]; omega
    have hSplit := AtomSep.ptsTo_split3 (addr := symAddr symFloatPrefix0) (dq := .discarded) hSum
    rw [← hParts, hTakeLen] at hSplit
    have hAddrVa : (symAddr symFloatPrefix0 + BitVec.ofNat 64 off).toNat + bs.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (symAddr symFloatPrefix0).toNat + off < 2 ^ 64)]
      omega
    refine pure_sepConj_intro_left hAddrVa ?_
    rw [hSplit]
    exact Entails.trans (sepConj_mono (affine_elim _) (sepConj_mono (Entails.refl _) (affine_elim _)))
      (by sep_perm)
  unfold floatPrefixAddr FmtFp.fmtFpPrefixBytes
  by_cases hS : FmtFp.f128Sign y = true
  · simp only [hS, ↓reduceIte]
    have h0 := hSlice 0 1 [0x2d#8] (by omega) (by omega) (by decide)
    simpa using h0
  · simp only [hS, Bool.false_eq_true, ↓reduceIte]
    by_cases hM : ((fl &&& FmtFp.flMarkPos) != 0#32) = true
    · simp only [hM, ↓reduceIte, hP3]
      exact hSlice 3 1 [0x2b#8] (by omega) (by omega) (by decide)
    · simp only [hM, Bool.false_eq_true, ↓reduceIte]
      by_cases hP : ((fl &&& FmtFp.flPadPos) != 0#32) = true
      · simp only [hP, ↓reduceIte, hP1]
        rw [show symAddr symFloatPrefix0 + 1#64 + 5#64 = symAddr symFloatPrefix0 + BitVec.ofNat 64 6
          by bv_omega]
        exact hSlice 6 1 [0x20#8] (by omega) (by omega) (by decide)
      · simp only [hP, Bool.false_eq_true, ↓reduceIte, hP1]
        exact hSlice 1 0 [] (by omega) (by omega) (by decide)

/-- Reclaim `FloatExtractFrame` back into `|==> (CoreFrameDead ∗ uninit(+104, 4) ∗ uninit(+384, 8))`. -/
theorem floatExtractFrame_reclaim (ab : AllocaId → BitVec 64) (nlArgAddr nlTypeAddr : BitVec 64)
    (pfx : BitVec 64) (pl : Nat) (t fl e2 : BitVec 32) (y2 : BitVec 128) :
    FloatExtractFrame ab nlArgAddr nlTypeAddr pfx pl t fl e2 y2 ⊢
      |==> (CoreFrameDead ab nlArgAddr nlTypeAddr ∗
            ptsToUninit (ab 0 + 104#64) 4 ∗
            ptsToUninit (ab 0 + 384#64) 8) := by
  unfold FloatExtractFrame
  have h0_104 :
      (ptsToUninit (ab 0) 64 ∗
       ptsToU32 (ab 0 + 64#64) .full (if pl = 0 then 1#32 else 0#32) ∗
       ptsToUninit (ab 0 + 68#64) 12 ∗
       ptsToU64 (ab 0 + 80#64) .full pfx ∗
       ptsToUninit (ab 0 + 88#64) 4 ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
       ptsToU32 (ab 0 + 96#64) .full t ∗
       ptsToUninit (ab 0 + 100#64) 4) ⊢ |==> ptsToUninit (ab 0) 104 := by
    have hD64 := AtomSep.ptsToU32_to_uninit (ab 0 + 64#64) (if pl = 0 then 1#32 else 0#32)
    have hD80 := AtomSep.ptsToU64_to_uninit (ab 0 + 80#64) pfx
    have hD92 := AtomSep.ptsToU32_to_uninit (ab 0 + 92#64) (BitVec.ofNat 32 pl)
    have hD96 := AtomSep.ptsToU32_to_uninit (ab 0 + 96#64) t
    refine Entails.trans
      (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
        (ProofLib.Arm64.V5.bupd_pair hD64
          (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
            (ProofLib.Arm64.V5.bupd_pair hD80
              (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
                (ProofLib.Arm64.V5.bupd_pair hD92
                  (ProofLib.Arm64.V5.bupd_pair hD96 (bupd_intro _))))))))
      (bupd_mono ?_)
    have c1 : (ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 100#64) 4) ⊢
        ptsToUninit (ab 0 + 96#64) 8 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
    have c2 : (ptsToUninit (ab 0 + 92#64) 4 ∗ ptsToUninit (ab 0 + 96#64) 8) ⊢
        ptsToUninit (ab 0 + 92#64) 12 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 8) (by bv_omega)
    have c3 : (ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToUninit (ab 0 + 92#64) 12) ⊢
        ptsToUninit (ab 0 + 88#64) 16 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 12) (by bv_omega)
    have c4 : (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 16) ⊢
        ptsToUninit (ab 0 + 80#64) 24 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 16) (by bv_omega)
    have c5 : (ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 24) ⊢
        ptsToUninit (ab 0 + 68#64) 36 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 12) (n := 24) (by bv_omega)
    have c6 : (ptsToUninit (ab 0 + 64#64) 4 ∗ ptsToUninit (ab 0 + 68#64) 36) ⊢
        ptsToUninit (ab 0 + 64#64) 40 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 36) (by bv_omega)
    have c7 : (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 40) ⊢
        ptsToUninit (ab 0) 104 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 64) (n := 40) (by bv_omega)
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) c1))))))
      (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _) c2)))))
        (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) c3))))
          (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) c4)))
            (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) c5))
              (Entails.trans (sepConj_mono (Entails.refl _) c6) c7)))))
  have h108_28 : (ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗
      ptsToUninit (ab 0 + 112#64) 24) ⊢ |==> ptsToUninit (ab 0 + 108#64) 28 :=
    Entails.trans (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU32_to_uninit _ _) (bupd_intro _))
      (bupd_mono (AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 24) (by bv_omega)))
  have h288_72 : (ptsToU128 (ab 0 + 288#64) .full y2 ∗
      ptsToUninit (ab 0 + 304#64) 56) ⊢ |==> ptsToUninit (ab 0 + 288#64) 72 :=
    Entails.trans
      (ProofLib.Arm64.V5.bupd_pair
        (AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [leBytes128])) (bupd_intro _))
      (bupd_mono (AtomSep.ptsToUninit_coalesce_entails (m := 16) (n := 56) (by bv_omega)))
  have h104 := AtomSep.ptsToU32_to_uninit (ab 0 + 104#64) fl
  have hE2 := AtomSep.ptsToU32_to_uninit (ab 1 + 4#64) e2
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 64 ∗
           ptsToU32 (ab 0 + 64#64) .full (if pl = 0 then 1#32 else 0#32) ∗
           ptsToUninit (ab 0 + 68#64) 12 ∗
           ptsToU64 (ab 0 + 80#64) .full pfx ∗
           ptsToUninit (ab 0 + 88#64) 4 ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
           ptsToU32 (ab 0 + 96#64) .full t ∗
           ptsToUninit (ab 0 + 100#64) 4) ∗
          (ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗ ptsToUninit (ab 0 + 112#64) 24) ∗
          (ptsToU128 (ab 0 + 288#64) .full y2 ∗ ptsToUninit (ab 0 + 304#64) 56) ∗
          ptsToU32 (ab 0 + 104#64) .full fl ∗
          ptsToU32 (ab 1 + 4#64) .full e2 ∗
          (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
           ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
           ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
           ptsToUninit (ab 1) 4)) ?_
  refine Entails.trans
    (ProofLib.Arm64.V5.bupd_pair h0_104
      (ProofLib.Arm64.V5.bupd_pair h108_28
        (ProofLib.Arm64.V5.bupd_pair h288_72
          (ProofLib.Arm64.V5.bupd_pair h104
            (ProofLib.Arm64.V5.bupd_pair hE2 (bupd_intro _))))))
    (bupd_mono ?_)
  refine Entails.trans (by unfold FloatFrameActive; sep_perm :
      _ ⊢ (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatFrameActive ab) ∗
          ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8) ?_
  exact sepConj_mono (coreFrameDead_reclaim_float ab nlArgAddr nlTypeAddr) (Entails.refl _)

end

/-! ## 2. Private Pure F128, Bitvector, Padding, & Spatial Helpers -/

private theorem printfCoreAbPred_e2_addr_7852 {ab : AllocaId → BitVec 64} (h : printfCoreAbPred ab) :
    ab 0 + 7852#64 = ab 1 + 4#64 := by
  rw [printfCoreAbPred_ab1_eq h]; bv_omega

private theorem floatPrologueConst_expose_zero (ab : AllocaId → BitVec 64)
    (nlArgAddr nlTypeAddr : BitVec 64) :
    FloatPrologueConst ab nlArgAddr nlTypeAddr ⊢
      ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
      (ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val -∗
        FloatPrologueConst ab nlArgAddr nlTypeAddr) := by
  unfold FloatPrologueConst
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ _) ?_
  exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))

private theorem floatPrologueConst_expose_ebuf (ab : AllocaId → BitVec 64)
    (nlArgAddr nlTypeAddr : BitVec 64) :
    FloatPrologueConst ab nlArgAddr nlTypeAddr ⊢
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      (ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) -∗
        FloatPrologueConst ab nlArgAddr nlTypeAddr) := by
  unfold FloatPrologueConst
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗ _) ?_
  exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))

/-- Expose 32-bit `f->flags = 0#32` from `sc.fileOwn td acc` with a restoring wand. -/
private theorem snFileOwn_expose_flags32 (sc : SnStreamCfg) (td : Bool) (acc : List (BitVec 8)) :
    sc.fileOwn td acc ⊢
      ptsToU32 sc.fAddr .full 0#32 ∗ (ptsToU32 sc.fAddr .full 0#32 -∗ sc.fileOwn td acc) := by
  unfold SnStreamCfg.fileOwn SnFileOwn SnFileRaw
  refine sepExists_elim fun flushed => sepExists_elim fun buffered =>
    pure_sepConj_elim_left fun hAcc => sepExists_elim fun mode =>
    pure_sepConj_elim_left fun hRaw => ?_
  refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ flushed)
  refine Entails.trans ?_ (sepExists_intro _ buffered)
  refine pure_sepConj_intro_left hAcc ?_
  refine Entails.trans ?_ (sepExists_intro _ mode)
  refine pure_sepConj_intro_left hRaw ?_
  sep_perm

private theorem wand_elim_r (A B : SepProp) : (A ∗ (A -∗ B)) ⊢ B := by
  rw [sepConj_comm]
  exact sepImp_mp A B

local macro "elim_v128_ret" : tactic => `(tactic| (
  intro rets
  cases rets
  · exact pure_sepConj_elim_left False.elim
  rename_i r0 rs
  cases r0
  · exact pure_sepConj_elim_left False.elim
  rotate_left 1
  · exact pure_sepConj_elim_left False.elim
  cases rs
  rotate_left 1
  · exact pure_sepConj_elim_left False.elim))

private theorem close_wand {A B C D : SepProp} (h : (B ∗ C) ⊢ D) :
    (A ∗ (A -∗ B) ∗ C) ⊢ D :=
  Entails.trans (by sep_perm : _ ⊢ ((A -∗ B) ∗ A) ∗ C)
    (Entails.trans (sepConj_mono (sepImp_mp A B) (Entails.refl C)) h)

private theorem printfCoreFpRodataMem_special (symAddr : SymId → BitVec 64)
    (isNaN isLower : Bool) :
    let bodyPtr :=
      if isNaN then (if isLower then symAddr symNanLower else symAddr symNanUpper)
      else (if isLower then symAddr symInfLower else symAddr symInfUpper)
    let bodyBytes : List (BitVec 8) :=
      if isNaN then (if isLower then [0x6e#8, 0x61#8, 0x6e#8] else [0x4e#8, 0x41#8, 0x4e#8])
      else (if isLower then [0x69#8, 0x6e#8, 0x66#8] else [0x49#8, 0x4e#8, 0x46#8])
    printfCoreFpRodataMem symAddr ⊢
      ⌜bodyPtr.toNat + 3 ≤ 2 ^ 64⌝ ∗ ptsTo bodyPtr .discarded bodyBytes := by
  have hTake3 : ∀ (addr : BitVec 64) (bs3 : List (BitVec 8)) (b3 : BitVec 8),
      bs3.length = 3 →
      ptsTo addr .discarded (bs3 ++ [b3]) ⊢
        ⌜addr.toNat + 3 ≤ 2 ^ 64⌝ ∗ ptsTo addr .discarded bs3 := by
    intro addr bs3 b3 hLen
    have hDup : ptsTo addr .discarded (bs3 ++ [b3]) ⊢
        ptsTo addr .discarded (bs3 ++ [b3]) ∗ ptsTo addr .discarded (bs3 ++ [b3]) := by
      rw [← pers_dup]; exact Entails.refl _
    refine Entails.trans hDup (Entails.trans (sepConj_mono
      (AtomSep.ptsTo_va_bound (by simp)) (Entails.refl _)) ?_)
    refine pure_sepConj_elim_left fun hVa => ?_
    have hLim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    have hVa3 : addr.toNat + 3 ≤ 2 ^ 64 := by simp [hLen] at hVa; omega
    refine pure_sepConj_intro_left hVa3 ?_
    rw [ptsTo_append (by simp [hLen])]
    exact sepConj_elim_left _ _
  cases isNaN <;> cases isLower <;> dsimp only
  · unfold printfCoreFpRodataMem
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (symAddr symInfUpper) .discarded zigInfUpperStrAtom.bytes ∗ _)
      (Entails.trans (sepConj_elim_left _ _) ?_)
    exact hTake3 (symAddr symInfUpper) [0x49#8, 0x4e#8, 0x46#8] 0x00#8 rfl
  · unfold printfCoreFpRodataMem
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (symAddr symInfLower) .discarded zigInfLowerStrAtom.bytes ∗ _)
      (Entails.trans (sepConj_elim_left _ _) ?_)
    exact hTake3 (symAddr symInfLower) [0x69#8, 0x6e#8, 0x66#8] 0x00#8 rfl
  · unfold printfCoreFpRodataMem
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (symAddr symNanUpper) .discarded zigNanUpperStrAtom.bytes ∗ _)
      (Entails.trans (sepConj_elim_left _ _) ?_)
    exact hTake3 (symAddr symNanUpper) [0x4e#8, 0x41#8, 0x4e#8] 0x00#8 rfl
  · unfold printfCoreFpRodataMem
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (symAddr symNanLower) .discarded zigNanLowerStrAtom.bytes ∗ _)
      (Entails.trans (sepConj_elim_left _ _) ?_)
    exact hTake3 (symAddr symNanLower) [0x6e#8, 0x61#8, 0x6e#8] 0x00#8 rfl

private theorem uninit104_split_fp (base : BitVec 64) :
    ptsToUninit base 104 ⊢
      ptsToUninit base 64 ∗
      ptsToUninit (base + 64#64) 4 ∗
      ptsToUninit (base + 68#64) 12 ∗
      ptsToUninit (base + 80#64) 8 ∗
      ptsToUninit (base + 88#64) 4 ∗
      ptsToUninit (base + 92#64) 4 ∗
      ptsToUninit (base + 96#64) 4 ∗
      ptsToUninit (base + 100#64) 4 := by
  have s1 : ptsToUninit base 104 ⊢ ptsToUninit base 64 ∗ ptsToUninit (base + 64#64) 40 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  have s2 : ptsToUninit (base + 64#64) 40 ⊢
      ptsToUninit (base + 64#64) 4 ∗ ptsToUninit (base + 68#64) 36 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  have s3 : ptsToUninit (base + 68#64) 36 ⊢
      ptsToUninit (base + 68#64) 12 ∗ ptsToUninit (base + 80#64) 24 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  have s4 : ptsToUninit (base + 80#64) 24 ⊢
      ptsToUninit (base + 80#64) 8 ∗ ptsToUninit (base + 88#64) 16 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  have s5 : ptsToUninit (base + 88#64) 16 ⊢
      ptsToUninit (base + 88#64) 4 ∗ ptsToUninit (base + 92#64) 12 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  have s6 : ptsToUninit (base + 92#64) 12 ⊢
      ptsToUninit (base + 92#64) 4 ∗ ptsToUninit (base + 96#64) 8 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  have s7 : ptsToUninit (base + 96#64) 8 ⊢
      ptsToUninit (base + 96#64) 4 ∗ ptsToUninit (base + 100#64) 4 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  exact Entails.trans s1 (sepConj_mono (Entails.refl _)
    (Entails.trans s2 (sepConj_mono (Entails.refl _)
      (Entails.trans s3 (sepConj_mono (Entails.refl _)
        (Entails.trans s4 (sepConj_mono (Entails.refl _)
          (Entails.trans s5 (sepConj_mono (Entails.refl _)
            (Entails.trans s6 (sepConj_mono (Entails.refl _) s7)))))))))))

private theorem uninit72_split_fp (base : BitVec 64) :
    ptsToUninit (base + 288#64) 72 ⊢
      ptsToUninit (base + 288#64) 16 ∗
      ptsToUninit (base + 304#64) 32 ∗
      ptsToUninit (base + 336#64) 16 ∗
      ptsToUninit (base + 352#64) 8 := by
  have s1 : ptsToUninit (base + 288#64) 72 ⊢
      ptsToUninit (base + 288#64) 16 ∗ ptsToUninit (base + 304#64) 56 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  have s2 : ptsToUninit (base + 304#64) 56 ⊢
      ptsToUninit (base + 304#64) 32 ∗ ptsToUninit (base + 336#64) 24 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  have s3 : ptsToUninit (base + 336#64) 24 ⊢
      ptsToUninit (base + 336#64) 16 ∗ ptsToUninit (base + 352#64) 8 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  exact Entails.trans s1 (sepConj_mono (Entails.refl _)
    (Entails.trans s2 (sepConj_mono (Entails.refl _) s3)))

private theorem uninit304_join_56 (base : BitVec 64) :
    (ptsToUninit (base + 304#64) 32 ∗
     ptsToUninit (base + 336#64) 16 ∗
     ptsToUninit (base + 352#64) 8) ⊢ ptsToUninit (base + 304#64) 56 := by
  have c1 : (ptsToUninit (base + 336#64) 16 ∗ ptsToUninit (base + 352#64) 8) ⊢
      ptsToUninit (base + 336#64) 24 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 16) (n := 8) (by bv_omega)
  have c2 : (ptsToUninit (base + 304#64) 32 ∗ ptsToUninit (base + 336#64) 24) ⊢
      ptsToUninit (base + 304#64) 56 :=
    AtomSep.ptsToUninit_coalesce_entails (m := 32) (n := 24) (by bv_omega)
  exact Entails.trans (sepConj_mono (Entails.refl _) c1) c2

private theorem uninit28_split_fp (base : BitVec 64) :
    ptsToUninit (base + 108#64) 28 ⊢
      ptsToUninit (base + 108#64) 4 ∗ ptsToUninit (base + 112#64) 24 :=
  spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)

/-- Flipping bit 7 of byte 15 of `leBytes128 y` yields `leBytes128 (f128Abs y)` when `y` is negative. -/
private theorem leBytes128_flip_msb_abs (y : BitVec 128) (hSign : FmtFp.f128Sign y = true) :
    (leBytes128 y).take 15 ++
      [BitVec.truncate 8 (BitVec.zeroExtend 32 ((leBytes128 y)[15]'(by simp [leBytes128])) ^^^ 128#32)] =
      leBytes128 (FmtFp.f128Abs y) := by
  have hAbs : FmtFp.f128Abs y = y ^^^ (1#128 <<< 127) := by
    rw [FmtFp.f128Sign_eq] at hSign
    have h127 : y.getLsbD 127 = true := by
      have h1 : y.toNat / 2 ^ 127 = 1 := by
        have hy := y.isLt
        have h128 : 2 ^ 128 = 2 ^ 127 * 2 := by decide
        have hne : (y.toNat >>> 127) &&& 1 ≠ 0 := by simpa using hSign
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hne
        omega
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, h1]; rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold FmtFp.f128Abs
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    by_cases hEq : i = 127
    · subst hEq
      have hM : ((1#128 <<< 127) - 1#128 : BitVec 128).getLsbD 127 = false := by decide
      have hB : ((1#128 <<< 127) : BitVec 128).getLsbD 127 = true := by decide
      rw [h127, hM, hB]; rfl
    · have hM : ((1#128 <<< 127) - 1#128 : BitVec 128).getLsbD i = true := by
        have hval : ((1#128 <<< 127) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 127 - 1) := by decide
        rw [hval, BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hB : ((1#128 <<< 127) : BitVec 128).getLsbD i = false := by
        rw [show (1#128 <<< 127 : BitVec 128) = BitVec.twoPow 128 127 by decide, BitVec.getLsbD_twoPow]
        simp [Ne.symm hEq]
      rw [hM, hB]; simp
  rw [hAbs]
  have hElem15 : (leBytes128 y)[15]'(by simp [leBytes128]) = (y.extractLsb' 64 64).extractLsb' 56 8 := by
    simp [leBytes128, leBytes64]
  have hByte15 :
      BitVec.truncate 8 (BitVec.zeroExtend 32 ((leBytes128 y)[15]'(by simp [leBytes128])) ^^^ 128#32) =
        ((y ^^^ (1#128 <<< 127)).extractLsb' 64 64).extractLsb' 56 8 := by
    rw [hElem15]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb',
      hi, show i < 32 by omega, show 56 + i < 64 by omega, decide_true, Bool.true_and]
    by_cases h7 : i = 7
    · subst h7
      have h1 : (128#32 : BitVec 32).getLsbD 7 = true := by decide
      have h2 : (1#128 <<< 127 : BitVec 128).getLsbD (64 + (56 + 7)) = true := by decide
      rw [h1, h2]
    · have h1 : (128#32 : BitVec 32).getLsbD i = false := by revert i hi h7; decide
      have h2 : (1#128 <<< 127 : BitVec 128).getLsbD (64 + (56 + i)) = false := by
        rw [show (1#128 <<< 127 : BitVec 128) = BitVec.twoPow 128 127 by decide, BitVec.getLsbD_twoPow]
        simp [show 127 ≠ 64 + (56 + i) by omega]
      rw [h1, h2]
  have hLo64 : y.extractLsb' 0 64 = (y ^^^ (1#128 <<< 127)).extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, Nat.zero_add]
    have h2 : (1#128 <<< 127 : BitVec 128).getLsbD i = false := by
      rw [show (1#128 <<< 127 : BitVec 128) = BitVec.twoPow 128 127 by decide, BitVec.getLsbD_twoPow]
      simp [show 127 ≠ i by omega]
    rw [h2]; simp
  have hHiByte : ∀ k : Nat, k < 7 →
      (y.extractLsb' 64 64).extractLsb' (8 * k) 8 =
        ((y ^^^ (1#128 <<< 127)).extractLsb' 64 64).extractLsb' (8 * k) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi,
      show 8 * k + i < 64 by omega, decide_true, Bool.true_and]
    have h2 : (1#128 <<< 127 : BitVec 128).getLsbD (64 + (8 * k + i)) = false := by
      rw [show (1#128 <<< 127 : BitVec 128) = BitVec.twoPow 128 127 by decide, BitVec.getLsbD_twoPow]
      simp [show 127 ≠ 64 + (8 * k + i) by omega]
    rw [h2]; simp
  rw [hByte15]
  unfold leBytes128 leBytes64
  rw [hLo64]
  simp only [List.cons_append, List.nil_append, List.take, List.cons.injEq, and_true, true_and]
  exact ⟨hHiByte 0 (by omega), hHiByte 1 (by omega), hHiByte 2 (by omega), hHiByte 3 (by omega),
    hHiByte 4 (by omega), hHiByte 5 (by omega), hHiByte 6 (by omega)⟩

private theorem b102_ovf_guard_false (p : BitVec 32) (xp : Bool)
    (hNoEovf : ¬ (p.toInt < 0 ∧ xp = true)) :
    ((BitVec.zeroExtend 64
        (if (0#32).sle p = true then 0#32
         else BitVec.truncate 32 (if xp = true then 1#64 else 0#64)) &&& 1#64) != 0#64) = false := by
  have hSle : (0#32 : BitVec 32).sle p = decide (0 ≤ p.toInt) := by
    rw [BitVec.sle]; rfl
  rw [hSle]
  by_cases hp : p.toInt < 0
  · have hxp : xp = false := by cases xp <;> simp_all
    simp [show ¬ (0 ≤ p.toInt) by omega, hxp]
  · simp [show 0 ≤ p.toInt by omega]

private theorem b110_classify_cond (x : BitVec 128) :
    ((f128Classify x).truncate 32).sle 1#32 = (FmtFp.f128Exp x == 0x7fff#15) := by
  unfold f128Classify
  rw [FmtFp.f128Exp_eq_pure]
  by_cases h0 : VerifiedLibraries.Musl.Pure.f128Exp x = 0#15
  · simp only [h0, beq_self_eq_true, ↓reduceIte,
      show (0#15 == 0x7fff#15) = false by decide]
    cases (VerifiedLibraries.Musl.Pure.f128Mant x == 0#112) <;> decide
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hMax : VerifiedLibraries.Musl.Pure.f128Exp x = 0x7fff#15
    · simp only [hMax, beq_self_eq_true, ↓reduceIte]
      cases (VerifiedLibraries.Musl.Pure.f128Mant x == 0#112) <;> decide
    · simp only [beq_false_of_ne hMax, Bool.false_eq_true, ↓reduceIte]
      decide

private theorem f128CmpLe_self_ne_zero (x : BitVec 128) :
    (f128CmpLe x x != 0#32) = FmtFp.f128IsNaN x := by
  rw [← FmtFp.f128CmpLe_eq_pure]
  unfold FmtFp.f128CmpLe
  cases FmtFp.f128IsNaN x <;> simp

private theorem mask_bit_not13 (i : Nat) (hi : i < 32) (h13 : i ≠ 13) :
    ((0xfffeffff#32 : BitVec 32).getLsbD i && (0x12000#32 : BitVec 32).getLsbD i) = false ∧
    (0x2000#32 : BitVec 32).getLsbD i = false := by
  revert i hi h13; decide

private theorem mask_bit_not13_16 (i : Nat) (hi : i < 32) (h13 : i ≠ 13) (h16 : i ≠ 16) :
    ((0x1e000#32 : BitVec 32).getLsbD i && (0xffff3fff#32 : BitVec 32).getLsbD i) = false ∧
    (0x12000#32 : BitVec 32).getLsbD i = false := by
  revert i hi h13 h16; decide

private theorem zigPadLen_special_left (w pl : BitVec 32) (fl : BitVec 32)
    (hw : w.toNat < 2 ^ 31) (hpl : pl.toNat ≤ 1) :
    let l : Int := Int.ofNat (pl.toNat + 3)
    let padN : Nat := if l < w.toInt then (w.toInt - l).toNat else 0
    zigPadLen w (pl + 3#32) (fl &&& 0xfffeffff#32) =
      if (fl &&& FmtFp.flLeftAdj) == 0#32 then padN else 0 := by
  have hMask : ((fl &&& 0xfffeffff#32) &&& 0x12000#32) = (fl &&& FmtFp.flLeftAdj) := by
    unfold FmtFp.flLeftAdj
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h13 : i = 13
    · subst h13; cases fl.getLsbD 13 <;> decide
    · obtain ⟨h1, h2⟩ := mask_bit_not13 i hi h13
      rw [Bool.and_assoc, h1, h2, Bool.and_false]
  have hWInt : w.toInt = (w.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * w.toNat < 2 ^ 32 by omega]
  have hPl3 : (pl + 3#32).toNat = pl.toNat + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold zigPadLen
  dsimp only
  rw [hMask, hPl3, hWInt, Int.ofNat_eq_natCast]
  by_cases hL : (fl &&& FmtFp.flLeftAdj) = 0#32
  · simp only [hL, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_or]
    by_cases hLt : pl.toNat + 3 < w.toNat
    · simp only [show ¬ (w.toNat ≤ pl.toNat + 3) by omega,
        show ((pl.toNat + 3 : Nat) : Int) < (w.toNat : Int) by omega, ↓reduceIte]
      omega
    · simp only [show w.toNat ≤ pl.toNat + 3 by omega,
        show ¬ (((pl.toNat + 3 : Nat) : Int) < (w.toNat : Int)) by omega, ↓reduceIte]
  · simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, ne_eq, hL, not_false_eq_true,
      true_or]

private theorem zigPadLen_special_right (w pl : BitVec 32) (fl : BitVec 32)
    (hw : w.toNat < 2 ^ 31) (hpl : pl.toNat ≤ 1) :
    let l : Int := Int.ofNat (pl.toNat + 3)
    let padN : Nat := if l < w.toInt then (w.toInt - l).toNat else 0
    zigPadLen w (pl + 3#32) (fl ^^^ 0x2000#32) =
      if FmtFp.flPadMask fl == FmtFp.flLeftAdj then padN else 0 := by
  have hMaskIff : (((fl ^^^ 0x2000#32) &&& 0x12000#32) = 0#32) ↔
      (FmtFp.flPadMask fl = FmtFp.flLeftAdj) := by
    unfold FmtFp.flPadMask FmtFp.flLeftAdj
    constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · have hi' := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi' ⊢
      by_cases h13 : i = 13
      · subst h13; revert hi'; cases fl.getLsbD 13 <;> decide
      · by_cases h16 : i = 16
        · subst h16; revert hi'; cases fl.getLsbD 16 <;> decide
        · have hA := (mask_bit_not13_16 i hi h13 h16).1
          have hB := (mask_bit_not13 i hi h13).2
          rw [Bool.and_assoc, hA, hB, Bool.and_false]
    · have hi' := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi' ⊢
      by_cases h13 : i = 13
      · subst h13; revert hi'; cases fl.getLsbD 13 <;> decide
      · by_cases h16 : i = 16
        · subst h16; revert hi'; cases fl.getLsbD 16 <;> decide
        · have hC := (mask_bit_not13_16 i hi h13 h16).2
          rw [hC, Bool.and_false]
  have hWInt : w.toInt = (w.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * w.toNat < 2 ^ 32 by omega]
  have hPl3 : (pl + 3#32).toNat = pl.toNat + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold zigPadLen
  dsimp only
  rw [hPl3, hWInt, Int.ofNat_eq_natCast]
  by_cases hR : FmtFp.flPadMask fl = FmtFp.flLeftAdj
  · have hZ : ((fl ^^^ 0x2000#32) &&& 0x12000#32) = 0#32 := hMaskIff.mpr hR
    simp only [hR, beq_self_eq_true, ↓reduceIte, hZ, ne_eq, not_true_eq_false, false_or]
    by_cases hLt : pl.toNat + 3 < w.toNat
    · simp only [show ¬ (w.toNat ≤ pl.toNat + 3) by omega,
        show ((pl.toNat + 3 : Nat) : Int) < (w.toNat : Int) by omega, ↓reduceIte]
      omega
    · simp only [show w.toNat ≤ pl.toNat + 3 by omega,
        show ¬ (((pl.toNat + 3 : Nat) : Int) < (w.toNat : Int)) by omega, ↓reduceIte]
  · have hNe : ((fl ^^^ 0x2000#32) &&& 0x12000#32) ≠ 0#32 := fun h => hR (hMaskIff.mp h)
    simp only [beq_false_of_ne hR, Bool.false_eq_true, ↓reduceIte, ne_eq, hNe, not_false_eq_true,
      true_or]

private theorem fmtFpSpecialBytes_length (y : BitVec 128) (w fl t : BitVec 32)
    (hw : w.toNat < 2 ^ 31)
    (hFlNorm : (fl &&& FmtFp.flLeftAdj) ≠ 0#32 → (fl &&& FmtFp.flZeroPad) = 0#32) :
    (FmtFp.fmtFpSpecialBytes y w fl t).length =
      max w.toNat ((FmtFp.fmtFpPrefixBytes y fl).length + 3) := by
  have hWInt : w.toInt = (w.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * w.toNat < 2 ^ 32 by omega]
  have hMask : (FmtFp.flPadMask fl = FmtFp.flLeftAdj) ↔ ((fl &&& FmtFp.flLeftAdj) ≠ 0#32) := by
    unfold FmtFp.flPadMask FmtFp.flLeftAdj
    unfold FmtFp.flLeftAdj FmtFp.flZeroPad at hFlNorm
    constructor
    · intro hEq hZ
      have h13 := congrArg (fun x => x.getLsbD 13) hEq
      have h13z := congrArg (fun x => x.getLsbD 13) hZ
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h13 h13z
      revert h13 h13z; cases fl.getLsbD 13 <;> decide
    · intro hNe
      have hZ0 := hFlNorm hNe
      have h13 : fl.getLsbD 13 = true := by
        cases hc : fl.getLsbD 13
        · exfalso; apply hNe; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
          by_cases h : i = 13
          · subst h; rw [hc]; rfl
          · rw [(mask_bit_not13 i hi h).2, Bool.and_false]
        · rfl
      have h16 : fl.getLsbD 16 = false := by
        have h := congrArg (fun x => x.getLsbD 16) hZ0
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h
        revert h; cases fl.getLsbD 16 <;> decide
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases hi13 : i = 13
      · subst hi13; rw [h13]; decide
      · by_cases hi16 : i = 16
        · subst hi16; rw [h16]; decide
        · rw [Bool.and_assoc, (mask_bit_not13_16 i hi hi13 hi16).1,
              (mask_bit_not13 i hi hi13).2, Bool.and_false]
  unfold FmtFp.fmtFpSpecialBytes
  simp only [List.length_append, hWInt]
  have hBodyLen : (if FmtFp.f128IsNaN (FmtFp.f128Abs y) = true then
        if ((t &&& 32#32) != 0#32) = true then [0x6e#8, 0x61#8, 0x6e#8] else [0x4e#8, 0x41#8, 0x4e#8]
      else if ((t &&& 32#32) != 0#32) = true then [0x69#8, 0x6e#8, 0x66#8] else [0x49#8, 0x4e#8, 0x46#8]).length = 3 := by
    split <;> split <;> rfl
  rw [hBodyLen]
  by_cases hL : (fl &&& FmtFp.flLeftAdj) = 0#32
  · have hR : FmtFp.flPadMask fl ≠ FmtFp.flLeftAdj := fun h => hMask.mp h hL
    simp only [hL, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hR, Bool.false_eq_true,
      List.length_replicate, List.length_nil, Int.ofNat_eq_natCast]
    split <;> omega
  · have hR : FmtFp.flPadMask fl = FmtFp.flLeftAdj := hMask.mpr hL
    simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, hR, beq_self_eq_true,
      List.length_replicate, List.length_nil, Int.ofNat_eq_natCast]
    split <;> omega

private theorem b118_select_max_eq (w : BitVec 32) (pl : Nat)
    (hw : w.toNat < 2 ^ 31) (hpl : pl ≤ 1) :
    (if (BitVec.ule (BitVec.ofNat 32 pl + 3#32) w && !(w - (BitVec.ofNat 32 pl + 3#32) == 0#32)) = true
     then w else BitVec.ofNat 32 pl + 3#32).zeroExtend 64 =
      BitVec.ofNat 64 (max w.toNat (pl + 3)) := by
  have hPl3 : (BitVec.ofNat 32 pl + 3#32).toNat = pl + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hCond : (BitVec.ule (BitVec.ofNat 32 pl + 3#32) w &&
      !(w - (BitVec.ofNat 32 pl + 3#32) == 0#32)) = decide (pl + 3 < w.toNat) := by
    rw [BitVec.ule, hPl3]
    by_cases hLt : pl + 3 < w.toNat
    · have hLe : pl + 3 ≤ w.toNat := by omega
      have hNe : w - (BitVec.ofNat 32 pl + 3#32) ≠ 0#32 := by
        intro h0
        have hEq : w = BitVec.ofNat 32 pl + 3#32 := by bv_omega
        have := congrArg BitVec.toNat hEq; rw [hPl3] at this; omega
      simp [hLt, hLe, beq_false_of_ne hNe]
    · by_cases hEq : w.toNat = pl + 3
      · have hBv : w = BitVec.ofNat 32 pl + 3#32 := BitVec.eq_of_toNat_eq (by rw [hPl3]; exact hEq)
        have hSub0 : w - (BitVec.ofNat 32 pl + 3#32) = 0#32 := by rw [hBv]; bv_omega
        simp [hLt, hSub0]
      · have hNotLe : ¬ (pl + 3 ≤ w.toNat) := by omega
        simp [hLt, hNotLe]
  rw [hCond]
  apply BitVec.eq_of_toNat_eq
  by_cases hLt : pl + 3 < w.toNat
  · simp only [hLt, decide_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.max_eq_left (by omega : pl + 3 ≤ w.toNat),
      Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64)]
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, hPl3, Nat.max_eq_right (by omega : w.toNat ≤ pl + 3),
      Nat.mod_eq_of_lt (by omega : pl + 3 < 2 ^ 64)]

private theorem b118_select_max_ult_eq (w : BitVec 32) (pl : Nat)
    (hw : w.toNat < 2 ^ 31) (hpl : pl ≤ 1) :
    (if (BitVec.ofNat 32 pl + 3#32).ult w = true then w else BitVec.ofNat 32 pl + 3#32).zeroExtend 64 =
      BitVec.ofNat 64 (max w.toNat (pl + 3)) := by
  have hPl3 : (BitVec.ofNat 32 pl + 3#32).toNat = pl + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [BitVec.ult, hPl3]
  apply BitVec.eq_of_toNat_eq
  by_cases hLt : pl + 3 < w.toNat
  · simp only [hLt, decide_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.max_eq_left (by omega : pl + 3 ≤ w.toNat),
      Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 64)]
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, hPl3, Nat.max_eq_right (by omega : w.toNat ≤ pl + 3),
      Nat.mod_eq_of_lt (by omega : pl + 3 < 2 ^ 64)]

private theorem coreMagic10_reload :
    (BitVec.ofNat 64 0 ||| 14757395258967641292#64) &&& (~~~((BitVec.allOnes 64 >>> (64 - 16)) <<< 0)) |||
      ((52429#64 &&& (BitVec.allOnes 64 >>> (64 - 16))) <<< 0) = coreMagic10 := by
  decide

private theorem zigCst16Off0Val_eq_zero : zigCst16Off0Val = 0#128 := by decide

private theorem f128OfInt32_two_eq : f128OfInt32 2#32 = FmtFp.mkNormF128 1 1 := by decide
private theorem f128OfInt32_two_lo64 : (f128OfInt32 2#32).extractLsb' 0 64 = 0#64 := by decide
private theorem f64ToF128_2p28_eq : f64ToF128 0x41b0000000000000#64 = FmtFp.f128Pow2_28 := by decide
private theorem f128Pow2_28_lo64 : FmtFp.f128Pow2_28.extractLsb' 0 64 = 0#64 := by decide
private theorem f128Pow2_28_mkNorm : FmtFp.f128Pow2_28 = FmtFp.mkNormF128 1 28 := by decide

private theorem multf3CarryOk_two (x : BitVec 128) : Multf3CarryOk x (f128OfInt32 2#32) :=
  multf3CarryOk_of_pow2_right x (f128OfInt32 2#32) f128OfInt32_two_lo64

private theorem multf3CarryOk_2p28 (x : BitVec 128) : Multf3CarryOk x FmtFp.f128Pow2_28 :=
  multf3CarryOk_of_pow2_right x FmtFp.f128Pow2_28 f128Pow2_28_lo64

private theorem f128ResultEq_eq_of_not_nan {expected actual : BitVec 128}
    (hNotNaN : f128IsNaN expected = false) (hRes : F128ResultEq expected actual) :
    actual = expected := by
  unfold F128ResultEq at hRes
  simp only [hNotNaN, Bool.false_eq_true, ↓reduceIte] at hRes
  exact hRes

/-- Pure alignment for finite `y` (`f128Exp y ≠ 0x7fff`):
    relates `frexplModel (f128Abs y)`, `* 2.0L`, `== 0.0L`, and `* 2^28` to
    `FmtFp.fmtFpDecBytes`'s `(y1, e2_0, y2, e2_1, y3, e2_2)`. -/
private theorem f128_finite_frexp_chain (y : BitVec 128)
    (hNotSpecial : FmtFp.f128Exp y ≠ 0x7fff#15) :
    let yAbs := FmtFp.f128Abs y
    let y1 := (FmtFp.f128FrexpNonneg yAbs).1
    let e2_0 := (FmtFp.f128FrexpNonneg yAbs).2
    let y2 := FmtFp.f128AddSpecFn y1 y1
    let e2_1 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
    let y3 : BitVec 128 :=
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then FmtFp.f128MulSpecFn y2 FmtFp.f128Pow2_28 else y2
    let e2_2 : Int :=
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
    frexplModel yAbs = (y1, e2_0) ∧
    f128Mul y1 (f128OfInt32 2#32) = y2 ∧
    f128IsNaN y2 = false ∧
    ((f128CmpLe y2 0#128 == 0#32) = FmtFp.f128IsZero y) ∧
    (FmtFp.f128IsZero y = true →
      y2 = 0#128 ∧ y3 = 0#128 ∧ e2_0 = 0#32 ∧ e2_2 = 0) ∧
    (FmtFp.f128IsZero y = false →
      f128IsNaN (f128Mul y2 FmtFp.f128Pow2_28) = false ∧
      f128Mul y2 FmtFp.f128Pow2_28 = y3 ∧
      e2_0 - 29#32 = BitVec.ofInt 32 e2_2 ∧
      (BitVec.ofInt 32 e2_2).toInt = e2_2 ∧
      -16522 ≤ e2_2 ∧ e2_2 ≤ 16355) := by
  have hFrexpEq : frexplModel (FmtFp.f128Abs y) = FmtFp.f128FrexpNonneg (FmtFp.f128Abs y) :=
    (FmtFp.f128FrexpNonneg_eq_frexplModel (FmtFp.f128Abs y) (FmtFp.f128Sign_abs y)
      (by rw [FmtFp.f128Exp_abs]; exact hNotSpecial)).symm
  by_cases hZero : FmtFp.f128IsZero y = true
  · have hAbs0 : FmtFp.f128Abs y = 0#128 := by
      rw [FmtFp.f128IsZero_eq_pure] at hZero
      unfold VerifiedLibraries.Musl.Pure.f128IsZero at hZero
      rw [← FmtFp.f128Abs_eq_pure] at hZero
      exact beq_iff_eq.mp hZero
    have hFr0 : FmtFp.f128FrexpNonneg (FmtFp.f128Abs y) = (0#128, 0#32) := by
      rw [hAbs0]; decide
    have hAdd0 : FmtFp.f128AddSpecFn 0#128 0#128 = 0#128 := by decide
    have hMul0 : f128Mul 0#128 (f128OfInt32 2#32) = 0#128 := by decide
    have hNaN0 : f128IsNaN 0#128 = false := by decide
    have hCmp0 : f128CmpLe 0#128 0#128 = 0#32 := by decide
    have hCmp0' : FmtFp.f128CmpLe 0#128 0#128 = 0#32 := by decide
    intro yAbs
    dsimp only [yAbs]
    rw [hFr0]
    dsimp only
    rw [hAdd0, hCmp0']
    refine ⟨by rw [← hFr0]; exact hFrexpEq, hMul0, hNaN0, by rw [hCmp0, hZero]; rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hF => absurd hZero (by simp [hF])⟩
  · have hNZ : FmtFp.f128IsZero y = false := Bool.eq_false_iff.mpr hZero
    let rawExp := (FmtFp.f128Exp y).toNat
    let rawSig := (FmtFp.f128Mant y).toNat
    have hExpLt : rawExp < 32767 := by
      have hlt : (FmtFp.f128Exp y).toNat < 32768 := (FmtFp.f128Exp y).isLt
      have hne : rawExp ≠ 32767 := fun h => hNotSpecial (BitVec.eq_of_toNat_eq h)
      omega
    have hMantLt : rawSig < 2 ^ 112 := (FmtFp.f128Mant y).isLt
    have hAbsNz : FmtFp.f128IsZero (FmtFp.f128Abs y) = false := by
      unfold FmtFp.f128IsZero; rw [FmtFp.f128Exp_abs, FmtFp.f128Mant_abs]; exact hNZ
    let m_norm := if rawExp == 0 then rawSig * 2 ^ (112 - Nat.log2 rawSig) else 2 ^ 112 + rawSig
    have hmBounds : 2 ^ 112 ≤ m_norm ∧ m_norm < 2 ^ 113 := by
      dsimp only [m_norm]
      by_cases he0 : rawExp = 0
      · have hsigNz : rawSig ≠ 0 := by
          intro h0; unfold FmtFp.f128IsZero at hNZ
          have h1 : FmtFp.f128Exp y = 0#15 := BitVec.eq_of_toNat_eq he0
          have h2 : FmtFp.f128Mant y = 0#112 := BitVec.eq_of_toNat_eq h0
          simp [h1, h2] at hNZ
        have hkLt : Nat.log2 rawSig < 112 := by
          have := FmtFp.log2_le_of_lt_pow2 hsigNz hMantLt; omega
        simp only [he0, beq_self_eq_true, ↓reduceIte]
        constructor
        · have h1 := Nat.mul_le_mul_right (2 ^ (112 - Nat.log2 rawSig)) (Nat.log2_self_le hsigNz)
          rw [← Nat.pow_add] at h1
          rwa [show Nat.log2 rawSig + (112 - Nat.log2 rawSig) = 112 by omega] at h1
        · have h1 := Nat.mul_lt_mul_of_pos_right
            (Nat.lt_log2_self : rawSig < 2 ^ (Nat.log2 rawSig + 1))
            (Nat.pow_pos (by omega) : 0 < 2 ^ (112 - Nat.log2 rawSig))
          rw [← Nat.pow_add] at h1
          rwa [show Nat.log2 rawSig + 1 + (112 - Nat.log2 rawSig) = 113 by omega] at h1
      · simp only [show (rawExp == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte]
        have : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
        omega
    have hLog : Nat.log2 m_norm = 112 := by
      apply Nat.le_antisymm
      · exact FmtFp.log2_le_of_lt_pow2 (by omega) hmBounds.2
      · exact (Nat.le_log2 (by omega)).mpr hmBounds.1
    let e2_exact : Int :=
      if rawExp == 0 then -16381 - Int.ofNat (112 - Nat.log2 rawSig)
      else Int.ofNat rawExp - 16382
    have he2Bounds : -16493 ≤ e2_exact ∧ e2_exact ≤ 16384 := by
      dsimp only [e2_exact]
      by_cases he0 : rawExp = 0
      · simp only [he0, beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
      · simp only [show (rawExp == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte,
          Int.ofNat_eq_natCast]; omega
    have hFrexpVal : FmtFp.f128FrexpNonneg (FmtFp.f128Abs y) =
        (FmtFp.mkNormF128 m_norm (-113), BitVec.ofInt 32 e2_exact) := by
      unfold FmtFp.f128FrexpNonneg FmtFp.mkNormF128
      rw [hAbsNz, FmtFp.f128Exp_abs, FmtFp.f128Mant_abs, hLog]
      simp only [Bool.false_eq_true, ↓reduceIte, show (m_norm == 0) = false by simp; omega,
        show ((-113 : Int) + Int.ofNat 112 + 16383).toNat = 0x3ffe by decide,
        Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      by_cases he0 : rawExp = 0
      · have hexp0 : FmtFp.f128Exp y = 0#15 := BitVec.eq_of_toNat_eq he0
        simp only [hexp0, he0, beq_self_eq_true, ↓reduceIte, m_norm, e2_exact, rawSig]
      · have hexpNz : (FmtFp.f128Exp y == 0#15) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h; exact he0 (by change (FmtFp.f128Exp y).toNat = 0; rw [h]; rfl)
        simp only [hexpNz, show (rawExp == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte,
          m_norm, e2_exact, rawExp, rawSig, Nat.add_sub_cancel_left]
    have hAdd2 : FmtFp.f128AddSpecFn (FmtFp.mkNormF128 m_norm (-113)) (FmtFp.mkNormF128 m_norm (-113)) =
        FmtFp.mkNormF128 m_norm (-112) := by
      simpa using FmtFp.f128AddSpecFn_double m_norm (-113) (by omega) hmBounds.2
        (by rw [hLog]; decide) (by rw [hLog]; decide)
    have hMul2 : f128Mul (FmtFp.mkNormF128 m_norm (-113)) (f128OfInt32 2#32) =
        FmtFp.mkNormF128 m_norm (-112) := by
      rw [← FmtFp.f128MulSpecFn_eq_pure, f128OfInt32_two_eq]
      simpa using FmtFp.f128MulSpecFn_exact m_norm 1 (-113) 1 hmBounds.2 (by decide)
        (by simpa using hmBounds.2)
        (fun _ => by rw [hLog]; decide) (fun _ => by rw [hLog]; decide)
        (fun _ => by decide) (fun _ => by decide)
        (fun _ => by simp only [Nat.mul_one, hLog]; decide)
        (fun _ => by simp only [Nat.mul_one, hLog]; decide)
    have hMul28 : f128Mul (FmtFp.mkNormF128 m_norm (-112)) FmtFp.f128Pow2_28 =
        FmtFp.mkNormF128 m_norm (-84) := by
      rw [← FmtFp.f128MulSpecFn_eq_pure, f128Pow2_28_mkNorm]
      simpa using FmtFp.f128MulSpecFn_exact m_norm 1 (-112) 28 hmBounds.2 (by decide)
        (by simpa using hmBounds.2)
        (fun _ => by rw [hLog]; decide) (fun _ => by rw [hLog]; decide)
        (fun _ => by decide) (fun _ => by decide)
        (fun _ => by simp only [Nat.mul_one, hLog]; decide)
        (fun _ => by simp only [Nat.mul_one, hLog]; decide)
    have hNotNaN_mk : ∀ e : Int, -16382 ≤ e + Int.ofNat (Nat.log2 m_norm) →
        e + Int.ofNat (Nat.log2 m_norm) ≤ 16382 →
        f128IsNaN (FmtFp.mkNormF128 m_norm e) = false := by
      intro e hLo hHi
      have hf := FmtFp.mkNormF128_fields m_norm e (by omega) hmBounds.2 hLo (by omega)
      rw [← FmtFp.f128IsNaN_eq_pure]; unfold FmtFp.f128IsNaN
      have hNe : FmtFp.f128Exp (FmtFp.mkNormF128 m_norm e) ≠ 0x7fff#15 := by
        intro hEq
        have := congrArg BitVec.toNat hEq
        rw [hf.2.1] at this
        have h32 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
        rw [h32] at this; omega
      simp [beq_false_of_ne hNe]
    have hCmpNz : (FmtFp.f128CmpLe (FmtFp.mkNormF128 m_norm (-112)) 0#128 == 0#32) = false := by
      have h := FmtFp.f128CmpLe_mkNormF128_zero m_norm (-112) hmBounds.2
        (fun _ => by rw [hLog]; decide) (fun _ => by rw [hLog]; decide)
      rw [show (m_norm == 0) = false by simp; omega] at h
      exact h
    have hCmpBne : (FmtFp.f128CmpLe (FmtFp.mkNormF128 m_norm (-112)) 0#128 != 0#32) = true := by
      simp [bne, hCmpNz]
    have he2ToInt : (BitVec.ofInt 32 e2_exact).toInt = e2_exact := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have he2Sub : BitVec.ofInt 32 e2_exact - 29#32 = BitVec.ofInt 32 (e2_exact - 1 - 28) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sub, he2ToInt, show (29#32 : BitVec 32).toInt = 29 by decide,
        BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega),
        Int.bmod_eq_of_le (by omega) (by omega)]
      omega
    intro yAbs
    dsimp only [yAbs]
    rw [hFrexpVal]
    dsimp only
    rw [hAdd2, hMul2, hCmpBne]
    simp only [↓reduceIte, he2ToInt]
    refine ⟨hFrexpEq.trans hFrexpVal, trivial,
      hNotNaN_mk (-112) (by rw [hLog]; decide) (by rw [hLog]; decide), ?_,
      fun hT => absurd hT (by simp [hNZ]), fun _ => ?_⟩
    · rw [← FmtFp.f128CmpLe_eq_pure, hCmpNz, hNZ]
    · refine ⟨?_, ?_, he2Sub, ?_, by omega, by omega⟩
      · rw [hMul28]; exact hNotNaN_mk (-84) (by rw [hLog]; decide) (by rw [hLog]; decide)
      · rw [FmtFp.f128MulSpecFn_eq_pure]
      · rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_isDecFloatConv_ne_a (t : BitVec 32) (hDec : FmtFp.isDecFloatConv t = true) :
    ((t ||| 32#32) != 97#32) = true := by
  unfold FmtFp.isDecFloatConv at hDec
  simp only [Bool.or_eq_true, beq_iff_eq] at hDec
  rcases hDec with (h | h) | h <;> rw [h] <;> decide

private theorem bv32_isDecFloatConv_eq_a (t : BitVec 32) (hDec : FmtFp.isDecFloatConv t = true) :
    ((t ||| 32#32) == 97#32) = false := by
  unfold FmtFp.isDecFloatConv at hDec
  simp only [Bool.or_eq_true, beq_iff_eq] at hDec
  rcases hDec with (h | h) | h <;> rw [h] <;> decide

private theorem b113_select_p0_eq (p : BitVec 32) :
    let p0Bv : BitVec 32 := if p.toInt < 0 then 6#32 else p
    (if BitVec.slt (p - 0#32) 0#32 = true then 6#32 else p) = p0Bv ∧
    p0Bv.toNat = (if p.toInt < 0 then 6 else p.toInt.toNat) ∧
    p0Bv.toNat < 2 ^ 31 := by
  have hSlt : BitVec.slt (p - 0#32) 0#32 = decide (p.toInt < 0) := by
    rw [BitVec.sub_zero, BitVec.slt]; simp
  refine ⟨by rw [hSlt]; by_cases h : p.toInt < 0 <;> simp [h], ?_, ?_⟩
  · by_cases h : p.toInt < 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [BitVec.toInt_eq_toNat_cond] at h ⊢
      by_cases hLt : 2 * p.toNat < 2 ^ 32
      · simp [hLt]
      · simp [hLt] at h; have := p.isLt; omega
  · by_cases h : p.toInt < 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [BitVec.toInt_eq_toNat_cond] at h
      by_cases hLt : 2 * p.toNat < 2 ^ 32
      · omega
      · simp [hLt] at h; have := p.isLt; omega

private theorem bv32_trunc_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem bv32_or0_zext64_trunc32 (x : BitVec 32) :
    ((0#32 ||| x).zeroExtend 64).truncate 32 = x := by
  rw [BitVec.zero_or, bv32_trunc_zext64]

private theorem bv64_zext32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv32_t_and32_eq (t : BitVec 32) :
    ((t &&& 32#32) == 0#32) = !((t &&& 0x20#32) != 0#32) := by
  cases h : (t &&& 32#32 == 0#32) <;> simp [bne, h]

/-! ## 3. Private Phase-1 Sub-Proofs (`Inf/NaN`, `Finite`, & `Classify`) -/

/-- Inf/NaN emission path (`bFloatInfNan = 114` .. `b118` → `bLoop = 1`):
    calls `__netf2(|y|, |y|)`, selects `INF`/`inf`/`NAN`/`nan`, emits left space `pad`,
    prefix `__fwritex`, 3-byte special `__fwritex`, right space `pad`, downgrades float scratch
    back into `CoreFrameDead ∗ uninit(+104, 4) ∗ uninit(+384, 8)`, reloads `coreMagic10`, and
    enters `bLoop`. -/
private theorem core_fp_infnan_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {y : BitVec 128} {t w p fl : BitVec 32} {td : Bool} {acc : List (BitVec 8)} {F : SepProp}
    (hV8 : v8.truncate 64 = 0x41b0000000000000#64)
    (hWLt : w.toNat < 2 ^ 31)
    (hFlNorm : (fl &&& FmtFp.flLeftAdj) ≠ 0#32 → (fl &&& FmtFp.flZeroPad) = 0#32)
    (hSpecial : FmtFp.f128Exp y = 0x7fff#15)
    (hLoop : ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let out := FmtFp.fmtFpDecBytes y w p fl t
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (acc ++ out) ∗
       CoreFrameDead ab nlArgAddr nlTypeAddr ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length (ab 0 + 7856#64) v8')) :
    let yAbs := FmtFp.f128Abs y
    let pfx := floatPrefixAddr symAddr y fl
    let pl := (FmtFp.fmtFpPrefixBytes y fl).length
    (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0) 64 ∗
     ptsToUninit (ab 0 + 64#64) 4 ∗
     ptsToUninit (ab 0 + 68#64) 12 ∗
     ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
     ptsToU32 (ab 0 + 96#64) .full t ∗
     ptsToUninit (ab 0 + 100#64) 4 ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 108#64) 28 ∗
     ptsToU128 (ab 0 + 288#64) .full yAbs ∗
     ptsToUninit (ab 0 + 304#64) 56 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗
     ptsToUninit (ab 0 + 392#64) 8 ∗
     ptsToUninit (ab 0 + 400#64) 64 ∗
     ptsToUninit (ab 0 + 464#64) 7376 ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatInfNan
      [Val.int .w64 (BitVec.ofNat 64 cnt),
       Val.int .w64 sc.fAddr,
       Val.int .w64 sPtr,
       Val.int .w64 ((fl &&& 0xfffeffff#32).zeroExtend 64),
       Val.int .w64 (ab 0 + 7856#64),
       Val.v128 v8,
       Val.int .w64 pfx,
       Val.int .w64 (fl.zeroExtend 64),
       Val.int .w64 (w.zeroExtend 64)] := by
  intro yAbs pfx pl
  let isNaN := FmtFp.f128IsNaN yAbs
  let isLower := (t &&& 0x20#32) != 0#32
  let bodyPtr :=
    if isNaN then (if isLower then symAddr symNanLower else symAddr symNanUpper)
    else (if isLower then symAddr symInfLower else symAddr symInfUpper)
  let bodyBytes : List (BitVec 8) :=
    if isNaN then (if isLower then [0x6e#8, 0x61#8, 0x6e#8] else [0x4e#8, 0x41#8, 0x4e#8])
    else (if isLower then [0x69#8, 0x6e#8, 0x66#8] else [0x49#8, 0x4e#8, 0x46#8])
  have hPlLe : pl ≤ 1 := by
    dsimp only [pl]; unfold FmtFp.fmtFpPrefixBytes
    split
    · decide
    · split
      · decide
      · split <;> decide
  have hPlToNat : (BitVec.ofNat 32 pl).toNat = pl := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPl3ToNat : (BitVec.ofNat 32 pl + 3#32).toNat = pl + 3 := by
    rw [BitVec.toNat_add, hPlToNat, BitVec.toNat_ofNat]; omega
  -- Duplicate persistent `printfCoreFpRodataMem` to project prefix + special 3B slices & VA bounds
  have hDupRodata : printfCoreFpRodataMem symAddr ⊢
      printfCoreFpRodataMem symAddr ∗
      (⌜pfx.toNat + pl ≤ 2 ^ 64⌝ ∗ ptsTo pfx .discarded (FmtFp.fmtFpPrefixBytes y fl)) ∗
      (⌜bodyPtr.toNat + 3 ≤ 2 ^ 64⌝ ∗ ptsTo bodyPtr .discarded bodyBytes) := by
    have hd1 : printfCoreFpRodataMem symAddr ⊢
        printfCoreFpRodataMem symAddr ∗ printfCoreFpRodataMem symAddr := by
      rw [← pers_dup]; exact Entails.refl _
    exact Entails.trans hd1 (sepConj_mono (Entails.refl _)
      (Entails.trans hd1 (sepConj_mono (printfCoreFpRodataMem_prefix symAddr y fl)
        (printfCoreFpRodataMem_special symAddr isNaN isLower))))
  refine Entails.trans (sepConj_mono hDupRodata (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜pfx.toNat + pl ≤ 2 ^ 64⌝ ∗ ⌜bodyPtr.toNat + 3 ≤ 2 ^ 64⌝ ∗
          ptsTo pfx .discarded (FmtFp.fmtFpPrefixBytes y fl) ∗
          ptsTo bodyPtr .discarded bodyBytes ∗
          printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
          FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
          ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
          ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
          ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
          ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
          ptsToU128 (ab 0 + 288#64) .full yAbs ∗ ptsToUninit (ab 0 + 304#64) 56 ∗
          ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
          ptsToUninit (ab 1) 4 ∗ ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ?_
  refine pure_sepConj_elim_left fun hPfxVa => pure_sepConj_elim_left fun hBodyVa => ?_
  -- Step `b114`: load `yAbs`, call `__netf2(yAbs, yAbs)`
  dsimp only [CoreFpWpBlk, bFloatInfNan]
  prog_enter
  prog_steps
  have hCallNe := printfCoreFpEnvCtx_calls_netf2 symAddr sc vc
  prog_ext_call! hCallNe => rNe
  refine pure_sepConj_elim_left fun hRNe => ?_
  prog_steps
  rename_i v8_1 hV8_1
  -- Call 1 in `b114`: `pad(f, ' ', w, pl + 3, flNoZero)`
  have hCallPad1 := printfCoreFpEnvCtx_calls_pad symAddr sc vc td acc 0x20#8
    w (BitVec.ofNat 32 pl + 3#32) (fl &&& 0xfffeffff#32)
  prog_ext_call! hCallPad1 => _
  · refine ⟨rfl, rfl, ?_, ?_, ?_, hWLt, by omega⟩
    · exact bv32_trunc_zext64 w
    · exact bv32_trunc_zext64 _
    · exact bv32_trunc_zext64 (fl &&& 0xfffeffff#32)
  · prog_steps
    rename_i v8_2 hV8_2
    let n1 := zigPadLen w (BitVec.ofNat 32 pl + 3#32) (fl &&& 0xfffeffff#32)
    let td1 := td || decide (0 < n1)
    let acc1 := acc ++ List.replicate n1 0x20#8
    change (sc.fileOwn td1 acc1 ∗ _) ⊢ _
    -- Flag32 check at end of `b114` (`prog_steps` follows `b114` → `b115` to `__fwritex`)
    refine Entails.trans (sepConj_mono (snFileOwn_expose_flags32 sc td1 acc1) (Entails.refl _)) ?_
    prog_steps
    refine Entails.trans (sepConj_mono (wand_elim_r _ _) (Entails.refl _)) ?_
    -- Call `__fwritex(pfx, pl, f)` in `b115`
    have hCallFw1 := printfCoreFpEnvCtx_calls_fwritex symAddr sc vc pfx .discarded td1 acc1
      (FmtFp.fmtFpPrefixBytes y fl)
    prog_ext_call! hCallFw1 => _rFw1
    · refine ⟨rfl, ?_, rfl, by omega, hPfxVa⟩
      exact bv64_zext32_ofNat_lt (by omega)
    · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      prog_steps
      rename_i v8_3 hV8_3
      let acc2 := acc1 ++ FmtFp.fmtFpPrefixBytes y fl
      -- Flag32 check at end of `b115` → `b116` → `b117` up to `__fwritex(bodyPtr, 3, f)`
      refine Entails.trans (by sep_perm : _ ⊢ sc.fileOwn true acc2 ∗ _) ?_
      refine Entails.trans (sepConj_mono (snFileOwn_expose_flags32 sc true acc2) (Entails.refl _)) ?_
      prog_steps
      refine Entails.trans (sepConj_mono (wand_elim_r _ _) (Entails.refl _)) ?_
      have hBodySel :
          (if (rNe.truncate 32 != 0#32) = true then
            if ((t &&& 32#32) == 0#32) = true then symAddr symNanUpper else symAddr symNanLower
          else
            if ((t &&& 32#32) == 0#32) = true then symAddr symInfUpper else symAddr symInfLower) =
          bodyPtr := by
        rw [hRNe, bv32_trunc_zext64, BitVec.or_self, f128CmpLe_self_ne_zero yAbs, bv32_t_and32_eq t]
        dsimp only [bodyPtr, isNaN, isLower]
        by_cases hN : FmtFp.f128IsNaN yAbs = true <;>
          by_cases hL : (t &&& 32#32 != 0#32) = true <;> simp [hN, hL]
      have hCallFw2 := printfCoreFpEnvCtx_calls_fwritex symAddr sc vc bodyPtr .discarded true acc2
        bodyBytes
      prog_ext_call! hCallFw2 => _rFw2
      · refine ⟨?_, ?_, rfl, by dsimp only [bodyBytes]; split <;> split <;> decide, ?_⟩
        · exact hBodySel
        · dsimp only [bodyBytes]; split <;> split <;> rfl
        · have hBL : bodyBytes.length = 3 := by dsimp only [bodyBytes]; split <;> split <;> rfl
          rw [hBL]; exact hBodyVa
      · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
        prog_steps
        rename_i v8_4 hV8_4
        -- `prog_steps` entered `b118` up to `pad`; reclaim float scratch via `|==>`
        let acc3 := acc2 ++ bodyBytes
        have hCallPad2 := printfCoreFpEnvCtx_calls_pad symAddr sc vc true acc3 0x20#8
          w (BitVec.ofNat 32 pl + 3#32) (fl ^^^ 0x2000#32)
        have hReclaim :
            (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
             ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
             ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
             ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
             ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
             ptsToUninit (ab 0 + 108#64) 28 ∗ ptsToU128 (ab 0 + 288#64) .full yAbs ∗
             ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
             ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
             ptsToUninit (ab 1) 4 ∗ ptsToU32 (ab 1 + 4#64) .full 0#32) ⊢
            |==> CoreFrameDead ab nlArgAddr nlTypeAddr := by
          have h0_104 :
              (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
               ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
               ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
               ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4) ⊢
              |==> ptsToUninit (ab 0) 104 := by
            refine Entails.trans
              (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
                (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
                  (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
                    (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
                      (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
                        (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU32_to_uninit _ _)
                          (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU32_to_uninit _ _)
                            (bupd_intro _))))))))
              (bupd_mono ?_)
            have c1 : (ptsToUninit (ab 0 + 96#64) 4 ∗ ptsToUninit (ab 0 + 100#64) 4) ⊢
                ptsToUninit (ab 0 + 96#64) 8 :=
              AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
            have c2 : (ptsToUninit (ab 0 + 92#64) 4 ∗ ptsToUninit (ab 0 + 96#64) 8) ⊢
                ptsToUninit (ab 0 + 92#64) 12 :=
              AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 8) (by bv_omega)
            have c3 : (ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToUninit (ab 0 + 92#64) 12) ⊢
                ptsToUninit (ab 0 + 88#64) 16 :=
              AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 12) (by bv_omega)
            have c4 : (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 16) ⊢
                ptsToUninit (ab 0 + 80#64) 24 :=
              AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 16) (by bv_omega)
            have c5 : (ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 24) ⊢
                ptsToUninit (ab 0 + 68#64) 36 :=
              AtomSep.ptsToUninit_coalesce_entails (m := 12) (n := 24) (by bv_omega)
            have c6 : (ptsToUninit (ab 0 + 64#64) 4 ∗ ptsToUninit (ab 0 + 68#64) 36) ⊢
                ptsToUninit (ab 0 + 64#64) 40 :=
              AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 36) (by bv_omega)
            have c7 : (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 40) ⊢
                ptsToUninit (ab 0) 104 :=
              AtomSep.ptsToUninit_coalesce_entails (m := 64) (n := 40) (by bv_omega)
            exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
              (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) c1))))))
              (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (sepConj_mono (Entails.refl _) c2)))))
                (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) c3))))
                  (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                    (sepConj_mono (Entails.refl _) c4)))
                    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) c5))
                      (Entails.trans (sepConj_mono (Entails.refl _) c6) c7)))))
          have h288_72 : (ptsToU128 (ab 0 + 288#64) .full yAbs ∗
              ptsToUninit (ab 0 + 304#64) 56) ⊢ |==> ptsToUninit (ab 0 + 288#64) 72 :=
            Entails.trans
              (ProofLib.Arm64.V5.bupd_pair
                (AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [leBytes128])) (bupd_intro _))
              (bupd_mono (AtomSep.ptsToUninit_coalesce_entails (m := 16) (n := 56) (by bv_omega)))
          refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
                   ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
                   ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
                   ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4) ∗
                  (ptsToU128 (ab 0 + 288#64) .full yAbs ∗ ptsToUninit (ab 0 + 304#64) 56) ∗
                  ptsToU32 (ab 1 + 4#64) .full 0#32 ∗
                  (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
                   ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 64 ∗
                   ptsToUninit (ab 0 + 464#64) 7376 ∗ ptsToUninit (ab 1) 4)) ?_
          refine Entails.trans
            (ProofLib.Arm64.V5.bupd_pair h0_104
              (ProofLib.Arm64.V5.bupd_pair h288_72
                (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU32_to_uninit _ _) (bupd_intro _))))
            (bupd_mono ?_)
          exact Entails.trans (by unfold FloatFrameActive; sep_perm :
              _ ⊢ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗ FloatFrameActive ab)
            (coreFrameDead_reclaim_float ab nlArgAddr nlTypeAddr)
        refine ProofLib.Core.V5.wpProgOps_call_ext_bupd (A := arm64V4Arch)
          (F := printfCoreFpRodataMem symAddr ∗ CoreFrameDead ab nlArgAddr nlTypeAddr ∗
            ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F)
          rfl hCallPad2 ?_ ?_
        · refine Entails.trans (by sep_perm :
              _ ⊢ (ptsTo pfx .discarded (FmtFp.fmtFpPrefixBytes y fl) ∗
                   ptsTo pfx .discarded (FmtFp.fmtFpPrefixBytes y fl) ∗
                   ptsTo bodyPtr .discarded bodyBytes ∗
                   ptsTo bodyPtr .discarded bodyBytes) ∗
                  (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
                   ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
                   ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
                   ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
                   ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
                   ptsToUninit (ab 0 + 108#64) 28 ∗ ptsToU128 (ab 0 + 288#64) .full yAbs ∗
                   ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
                   ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
                   ptsToUninit (ab 1) 4 ∗ ptsToU32 (ab 1 + 4#64) .full 0#32) ∗
                  (sc.fileOwn true acc3 ∗ printfCoreFpRodataMem symAddr ∗
                   ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F)) ?_
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine Entails.trans (sepConj_mono hReclaim (Entails.refl _)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          change _ ⊢
            (⌜sc.fAddr = sc.fAddr ∧
              (32#64 : BitVec 64).truncate 8 = 0x20#8 ∧
              (w.zeroExtend 64).truncate 32 = w ∧
              ((BitVec.ofNat 32 pl + 3#32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 pl + 3#32 ∧
              ((fl ^^^ 8192#32).zeroExtend 64).truncate 32 = fl ^^^ 0x2000#32 ∧
              w.toNat < 2 ^ 31 ∧ (BitVec.ofNat 32 pl + 3#32).toNat < 2 ^ 31⌝ ∗
             sc.fileOwn true acc3) ∗
            (printfCoreFpRodataMem symAddr ∗ CoreFrameDead ab nlArgAddr nlTypeAddr ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F)
          have hPurePad2 :
              sc.fAddr = sc.fAddr ∧
              (32#64 : BitVec 64).truncate 8 = 0x20#8 ∧
              (w.zeroExtend 64).truncate 32 = w ∧
              ((BitVec.ofNat 32 pl + 3#32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 pl + 3#32 ∧
              ((fl ^^^ 8192#32).zeroExtend 64).truncate 32 = fl ^^^ 0x2000#32 ∧
              w.toNat < 2 ^ 31 ∧ (BitVec.ofNat 32 pl + 3#32).toNat < 2 ^ 31 :=
            ⟨rfl, rfl, bv32_trunc_zext64 w, bv32_trunc_zext64 _, bv32_trunc_zext64 _, hWLt, by omega⟩
          exact Entails.trans (by sep_perm :
              _ ⊢ (emp ∗ sc.fileOwn true acc3) ∗
                  (printfCoreFpRodataMem symAddr ∗ CoreFrameDead ab nlArgAddr nlTypeAddr ∗
                   ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F))
            (sepConj_mono (sepConj_mono (pure_intro hPurePad2) (Entails.refl _)) (Entails.refl _))
        · intro rets
          cases rets with
          | cons _ _ =>
            dsimp only [corePadV4Spec, envGetList, envGet, List.map]
            exact pure_sepConj_elim_left fun h : False => h.elim
          | nil =>
            dsimp only [corePadV4Spec, envGetList, envGet, List.map]
            let n2 := zigPadLen w (BitVec.ofNat 32 pl + 3#32) (fl ^^^ 0x2000#32)
            change (sc.fileOwn (true || decide (0 < n2)) (acc3 ++ List.replicate n2 0x20#8) ∗ _) ⊢ _
            prog_steps_block
            rename_i v8_5 hV8_5
            have hV8Final : v8_5.truncate 64 = 0x41b0000000000000#64 :=
              hV8_5.trans (hV8_4.trans (hV8_3.trans (hV8_2.trans (hV8_1.trans hV8))))
            have hOutEq : FmtFp.fmtFpDecBytes y w p fl t = FmtFp.fmtFpSpecialBytes y w fl t := by
              unfold FmtFp.fmtFpDecBytes; simp [hSpecial]
            have hAccEq : acc3 ++ List.replicate n2 0x20#8 =
                acc ++ FmtFp.fmtFpDecBytes y w p fl t := by
              rw [hOutEq]
              dsimp only [acc3, acc2, acc1, n1, n2]
              have hn1 := zigPadLen_special_left w (BitVec.ofNat 32 pl) fl hWLt (by omega)
              have hn2 := zigPadLen_special_right w (BitVec.ofNat 32 pl) fl hWLt (by omega)
              rw [hPlToNat] at hn1 hn2
              rw [hn1, hn2]
              unfold FmtFp.fmtFpSpecialBytes
              simp only [List.append_assoc]
              dsimp only [bodyBytes, isNaN, isLower, yAbs, pl]
              cases (fl &&& FmtFp.flLeftAdj == 0#32) <;>
                cases (FmtFp.flPadMask fl == FmtFp.flLeftAdj) <;> rfl
            have hLenEq : (FmtFp.fmtFpDecBytes y w p fl t).length = max w.toNat (pl + 3) := by
              rw [hOutEq]; exact fmtFpSpecialBytes_length y w fl t hWLt hFlNorm
            have hTdTrue : (true || decide (0 < n2)) = true := Bool.true_or _
            rw [hAccEq, hTdTrue, b118_select_max_ult_eq w pl hWLt hPlLe, ← hLenEq]
            have hGoal := hLoop v8_5 hV8Final
            dsimp only [CoreFpWpBlk, bLoop, coreLoopArgs, coreMagic10] at hGoal
            exact Entails.trans (by sep_perm) hGoal

/-- Zero finite path (`b119` → `b166` → `bFloatExtract = 167`). -/
private theorem core_fp_zero_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr nlArgAddr nlTypeAddr pfx : BitVec 64} {pl : Nat}
    {v8 : BitVec 128} {t w p fl : BitVec 32} {td : Bool} {acc : List (BitVec 8)} {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hExtract :
      let p0Bv : BitVec 32 := if p.toInt < 0 then 6#32 else p
      (p0Bv.toNat = (if p.toInt < 0 then 6 else p.toInt.toNat) ∧ p0Bv.toNat < 2 ^ 31) →
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       FloatExtractFrame ab nlArgAddr nlTypeAddr pfx pl t fl 0#32 0#128 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract
        (coreFloatExtractArgs cnt sc.fAddr sPtr (ab 0 + 7856#64) v8 0#32 p0Bv w 0#128)) :
    (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0) 64 ∗
     ptsToU32 (ab 0 + 64#64) .full (if pl = 0 then 1#32 else 0#32) ∗
     ptsToUninit (ab 0 + 68#64) 12 ∗
     ptsToU64 (ab 0 + 80#64) .full pfx ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
     ptsToU32 (ab 0 + 96#64) .full t ∗
     ptsToUninit (ab 0 + 100#64) 4 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 112#64) 24 ∗
     ptsToU128 (ab 0 + 288#64) .full 0#128 ∗
     ptsToUninit (ab 0 + 304#64) 56 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗
     ptsToUninit (ab 0 + 392#64) 8 ∗
     ptsToUninit (ab 0 + 400#64) 64 ∗
     ptsToUninit (ab 0 + 464#64) 7376 ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatZero
      [Val.int .w64 (BitVec.ofNat 64 cnt),
       Val.int .w64 sc.fAddr,
       Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + 7856#64),
       Val.v128 v8,
       Val.int .w64 pfx,
       Val.int .w64 (fl.zeroExtend 64),
       Val.int .w64 (w.zeroExtend 64),
       Val.int .w64 (p.zeroExtend 64)] := by
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (floatPrologueConst_expose_ebuf ab nlArgAddr nlTypeAddr) (Entails.refl _)))) ?_
  dsimp only [CoreFpWpBlk, bFloatZero]
  prog_enter
  prog_steps
  rw [bv32_isDecFloatConv_ne_a t hDec]
  simp only [↓reduceIte]
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (wand_elim_r _ _) (Entails.refl _)))) ?_
  prog_enter
  prog_steps_block
  rw [printfCoreAbPred_e2_addr_7852 hAb]
  prog_steps_block
  have hP0 := b113_select_p0_eq p
  have hP0' : (if p.slt 0#32 = true then 6#32 else p) = if p.toInt < 0 then 6#32 else p := by
    simpa [BitVec.sub_zero] using hP0.1
  rw [hP0']
  have hGoal := hExtract ⟨hP0.2.1, hP0.2.2⟩
  dsimp only [CoreFpWpBlk, coreFloatExtractArgs, FloatExtractFrame] at hGoal
  change (ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗ _) ⊢ _
  exact Entails.trans (by sep_perm) hGoal

/-- Nonzero finite path (`b112` → `b113` → `bFloatExtract = 167`). -/
private theorem core_fp_nz_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr nlArgAddr nlTypeAddr pfx : BitVec 64} {pl : Nat}
    {v8 y2 y3 : BitVec 128} {t w p fl e2_0 e2Bv : BitVec 32}
    {td : Bool} {acc : List (BitVec 8)} {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hV8 : v8.truncate 64 = 0x41b0000000000000#64)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hMul28NotNaN : f128IsNaN (f128Mul y2 FmtFp.f128Pow2_28) = false)
    (hMul28Eq : f128Mul y2 FmtFp.f128Pow2_28 = y3)
    (hE2Sub : e2_0 - 29#32 = e2Bv)
    (hExtract : ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let p0Bv : BitVec 32 := if p.toInt < 0 then 6#32 else p
      (p0Bv.toNat = (if p.toInt < 0 then 6 else p.toInt.toNat) ∧ p0Bv.toNat < 2 ^ 31) →
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       FloatExtractFrame ab nlArgAddr nlTypeAddr pfx pl t fl e2Bv y2 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract
        (coreFloatExtractArgs cnt sc.fAddr sPtr (ab 0 + 7856#64) v8' e2Bv p0Bv w y3)) :
    (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0) 64 ∗
     ptsToU32 (ab 0 + 64#64) .full (if pl = 0 then 1#32 else 0#32) ∗
     ptsToUninit (ab 0 + 68#64) 12 ∗
     ptsToU64 (ab 0 + 80#64) .full pfx ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
     ptsToU32 (ab 0 + 96#64) .full t ∗
     ptsToUninit (ab 0 + 100#64) 4 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 112#64) 24 ∗
     ptsToU128 (ab 0 + 288#64) .full y2 ∗
     ptsToUninit (ab 0 + 304#64) 56 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗
     ptsToUninit (ab 0 + 392#64) 8 ∗
     ptsToUninit (ab 0 + 400#64) 64 ∗
     ptsToUninit (ab 0 + 464#64) 7376 ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToU32 (ab 1 + 4#64) .full e2_0 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatDecFork
      [Val.int .w64 (BitVec.ofNat 64 cnt),
       Val.int .w64 sc.fAddr,
       Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + 7856#64),
       Val.v128 v8,
       Val.int .w64 pfx,
       Val.int .w64 (fl.zeroExtend 64),
       Val.int .w64 (w.zeroExtend 64),
       Val.int .w64 (p.zeroExtend 64)] := by
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (floatPrologueConst_expose_ebuf ab nlArgAddr nlTypeAddr) (Entails.refl _)))) ?_
  dsimp only [CoreFpWpBlk, bFloatDecFork]
  prog_enter
  prog_steps_block
  rw [printfCoreAbPred_e2_addr_7852 hAb]
  prog_steps_block
  rw [printfCoreAbPred_e2_addr_7852 hAb]
  prog_steps
  rw [bv32_isDecFloatConv_eq_a t hDec]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (wand_elim_r _ _) (Entails.refl _))))) ?_
  prog_enter
  prog_steps
  have hCallExt := printfCoreFpEnvCtx_calls_extenddftf2 symAddr sc vc
  prog_ext_call! hCallExt
  elim_v128_ret; rename_i pow28F128
  refine pure_sepConj_elim_left fun hPow28 => ?_
  prog_steps
  rename_i v8_1 hV8_1
  have hPow28Eq : pow28F128 = FmtFp.f128Pow2_28 := by
    rw [hPow28, show ((v8.truncate 64).zeroExtend 128).truncate 64 = v8.truncate 64 by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi], hV8, f64ToF128_2p28_eq]
  have hCallMul28 := printfCoreFpEnvCtx_calls_multf3 symAddr sc vc
  prog_ext_call! hCallMul28
  · rw [hPow28Eq, BitVec.or_self]; exact multf3CarryOk_2p28 y2
  · elim_v128_ret; rename_i y3Act
    refine pure_sepConj_elim_left fun hY3Act => ?_
    prog_steps_block
    rename_i v8_2 hV8_2
    rw [printfCoreAbPred_e2_addr_7852 hAb]
    prog_steps_block
    have hY3Eq : y3Act = y3 := by
      rw [hPow28Eq, BitVec.or_self] at hY3Act
      exact (f128ResultEq_eq_of_not_nan hMul28NotNaN hY3Act).trans hMul28Eq
    have hP0 := b113_select_p0_eq p
    have hP0' : (if p.slt 0#32 = true then 6#32 else p) = if p.toInt < 0 then 6#32 else p := by
      simpa [BitVec.sub_zero] using hP0.1
    have hV8Fin : v8_2.truncate 64 = 0x41b0000000000000#64 := hV8_2.trans (hV8_1.trans hV8)
    have hGoal := hExtract v8_2 hV8Fin ⟨hP0.2.1, hP0.2.2⟩
    dsimp only [CoreFpWpBlk, coreFloatExtractArgs, FloatExtractFrame] at hGoal
    change (ptsToU32 (ab 1 + 4#64) .full (e2_0 - 29#32) ∗
      ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗ _) ⊢ _
    rw [hP0', hY3Eq, hE2Sub]
    exact Entails.trans (by sep_perm) hGoal

set_option maxHeartbeats 600000 in
/-- Finite path entry (`b111`): runs `frexpl`, `* 2.0L`, `== 0.0L`, spills `fl` (`+104`) and
    `pfx` (`+80`), and dispatches to `core_fp_zero_ok` (`b119`) or `core_fp_nz_ok` (`b112`). -/
private theorem core_fp_finite_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {y : BitVec 128} {t w p fl : BitVec 32} {td : Bool} {acc : List (BitVec 8)} {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hV8 : v8.truncate 64 = 0x41b0000000000000#64)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hNotSpecial : FmtFp.f128Exp y ≠ 0x7fff#15)
    (hExtract : ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let yAbs := FmtFp.f128Abs y
      let pfx := floatPrefixAddr symAddr y fl
      let pl := (FmtFp.fmtFpPrefixBytes y fl).length
      let y1 := (FmtFp.f128FrexpNonneg yAbs).1
      let e2_0 := (FmtFp.f128FrexpNonneg yAbs).2
      let y2 := FmtFp.f128AddSpecFn y1 y1
      let e2_1 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
      let y3 : BitVec 128 :=
        if FmtFp.f128CmpLe y2 0#128 != 0#32 then FmtFp.f128MulSpecFn y2 FmtFp.f128Pow2_28 else y2
      let e2_2 : Int :=
        if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
      let e2Bv : BitVec 32 := BitVec.ofInt 32 e2_2
      let p0Bv : BitVec 32 := if p.toInt < 0 then 6#32 else p
      (e2Bv.toInt = e2_2 ∧ -16522 ≤ e2_2 ∧ e2_2 ≤ 16355 ∧
       p0Bv.toNat = (if p.toInt < 0 then 6 else p.toInt.toNat) ∧ p0Bv.toNat < 2 ^ 31) →
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       FloatExtractFrame ab nlArgAddr nlTypeAddr pfx pl t fl e2Bv y2 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract
        (coreFloatExtractArgs cnt sc.fAddr sPtr (ab 0 + 7856#64) v8' e2Bv p0Bv w y3)) :
    let yAbs := FmtFp.f128Abs y
    let pfx := floatPrefixAddr symAddr y fl
    let pl := (FmtFp.fmtFpPrefixBytes y fl).length
    (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0) 64 ∗
     ptsToUninit (ab 0 + 64#64) 4 ∗
     ptsToUninit (ab 0 + 68#64) 12 ∗
     ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
     ptsToU32 (ab 0 + 96#64) .full t ∗
     ptsToUninit (ab 0 + 100#64) 4 ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 108#64) 28 ∗
     ptsToU128 (ab 0 + 288#64) .full yAbs ∗
     ptsToUninit (ab 0 + 304#64) 56 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗
     ptsToUninit (ab 0 + 392#64) 8 ∗
     ptsToUninit (ab 0 + 400#64) 64 ∗
     ptsToUninit (ab 0 + 464#64) 7376 ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 111
      [Val.int .w64 (BitVec.ofNat 64 cnt),
       Val.int .w64 sc.fAddr,
       Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + 7856#64),
       Val.v128 v8,
       Val.int .w64 (if pl = 0 then 1#64 else 0#64),
       Val.int .w64 pfx,
       Val.int .w64 (fl.zeroExtend 64),
       Val.int .w64 (w.zeroExtend 64),
       Val.int .w64 (p.zeroExtend 64)] := by
  intro yAbs pfx pl
  let rest : SepProp :=
    printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
    ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 68#64) 12 ∗
    ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
    ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
    ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 24 ∗
    ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
    ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 64 ∗
    ptsToUninit (ab 0 + 464#64) 7376 ∗ ptsToUninit (ab 1) 4 ∗ F
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (floatPrologueConst_expose_zero ab nlArgAddr nlTypeAddr)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (uninit28_split_fp (ab 0)) (Entails.refl _)))))))))))))) ?_
  refine Entails.trans (by dsimp only [rest]; sep_perm :
      _ ⊢ (ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
           (ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val -∗
            FloatPrologueConst ab nlArgAddr nlTypeAddr)) ∗
          ptsToUninit (ab 0 + 64#64) 4 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
          ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToU128 (ab 0 + 288#64) .full yAbs ∗
          ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ rest) ?_
  dsimp only [CoreFpWpBlk]
  prog_enter
  prog_steps
  have hCallFrexp := printfCoreFpEnvCtx_calls_frexpl symAddr sc vc (ab 1 + 4#64) 0#32
  prog_ext_call! hCallFrexp
  · exact printfCoreAbPred_e2_addr_7852 hAb
  · elim_v128_ret; rename_i yFrexp
    dsimp only [coreFrexplV4Spec]
    rw [sepConj_comm (ptsToU32 (ab 1 + 4#64) .full (frexplModel yAbs).2) ⌜_⌝, sepConj_assoc]
    refine pure_sepConj_elim_left fun hYFrexp => ?_
    prog_steps
    rename_i v8_1 hV8_1
    have hCallFsi := printfCoreFpEnvCtx_calls_floatsitf symAddr sc vc
    prog_ext_call! hCallFsi
    elim_v128_ret; rename_i twoF128
    dsimp only [coreFloatsitfV4Spec]
    refine pure_sepConj_elim_left fun hTwo => ?_
    prog_steps
    rename_i v8_2 hV8_2
    have hCallMul2 := printfCoreFpEnvCtx_calls_multf3 symAddr sc vc
    prog_ext_call! hCallMul2
    · rw [hTwo, BitVec.or_self]; exact multf3CarryOk_two yFrexp
    · elim_v128_ret; rename_i y2Act
      dsimp only [coreMultf3V4Spec]
      refine pure_sepConj_elim_left fun hY2Act => ?_
      prog_steps
      rename_i v8_3 hV8_3
      have hCallEq := printfCoreFpEnvCtx_calls_eqtf2 symAddr sc vc
      prog_ext_call! hCallEq => rEq
      refine pure_sepConj_elim_left fun hREq => ?_
      prog_steps
      rename_i v8_4 hV8_4
      refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
               (ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val -∗
                FloatPrologueConst ab nlArgAddr nlTypeAddr)) ∗
              ptsTo (ab 0 + 64#64) .full (leBytes32 (BitVec.truncate 32 (if pl = 0 then 1#64 else 0#64))) ∗
              ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w64 (Val.int .w64 pfx)) ∗
              ptsTo (ab 0 + 104#64) .full (Val.encodeLE .w32 (Val.int .w32 fl)) ∗
              ptsTo (ab 0 + 288#64) .full (Val.encodeLE .w128 (Val.v128 y2Act)) ∗
              ptsToU32 (ab 1 + 4#64) .full (frexplModel yAbs).2 ∗ rest)
        (Entails.trans (sepConj_mono (wand_elim_r _ _) (Entails.refl _)) ?_)
      change (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
        ptsToU32 (ab 0 + 64#64) .full (BitVec.truncate 32 (if pl = 0 then 1#64 else 0#64)) ∗
        ptsToU64 (ab 0 + 80#64) .full pfx ∗
        ptsToU32 (ab 0 + 104#64) .full fl ∗
        ptsToU128 (ab 0 + 288#64) .full y2Act ∗
        ptsToU32 (ab 1 + 4#64) .full (frexplModel yAbs).2 ∗ rest) ⊢ _
      dsimp only [rest]
      obtain ⟨hFrexpEq, hMul2, hY2NotNaN, hCmpZero, hZeroBranch, hNzBranch⟩ :=
        f128_finite_frexp_chain y hNotSpecial
      have hY2Eq : y2Act = FmtFp.f128AddSpecFn (FmtFp.f128FrexpNonneg yAbs).1
          (FmtFp.f128FrexpNonneg yAbs).1 := by
        rw [hTwo, BitVec.or_self, hYFrexp, hFrexpEq] at hY2Act
        dsimp only at hY2Act
        rw [show BitVec.truncate 32 (2#64 : BitVec 64) = 2#32 by rfl, hMul2] at hY2Act
        exact f128ResultEq_eq_of_not_nan hY2NotNaN hY2Act
      have hV8_4_lo : v8_4.truncate 64 = 0x41b0000000000000#64 :=
        hV8_4.trans (hV8_3.trans (hV8_2.trans (hV8_1.trans hV8)))
      have hPlFlag : (if pl = 0 then (1#64 : BitVec 64) else 0#64).truncate 32 =
          if pl = 0 then 1#32 else 0#32 := by split <;> rfl
      rw [hREq, zigCst16Off0Val_eq_zero, hY2Eq, bv32_trunc_zext64, hPlFlag, hCmpZero]
      by_cases hZ : FmtFp.f128IsZero y = true
      · obtain ⟨hY2_0, hY3_0, hE2_0, hE2_2⟩ := hZeroBranch hZ
        simp only [hZ, ↓reduceIte]
        rw [hFrexpEq, hE2_0, hY2_0]
        have hZeroOk := core_fp_zero_ok (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr)
          (pfx := pfx) (pl := pl) (v8 := v8_4) (t := t) (w := w) (p := p) (fl := fl)
          (td := td) (acc := acc) (F := F)
          hAb hDec fun ⟨hpNat, hpLt⟩ => by
            have hGoal := hExtract v8_4 hV8_4_lo
              ⟨by rw [hE2_2]; rfl, by omega, by omega, hpNat, hpLt⟩
            rw [hE2_2, hY3_0, hY2_0] at hGoal
            exact hGoal
        exact Entails.trans (by sep_perm) hZeroOk
      · have hNZ : FmtFp.f128IsZero y = false := Bool.eq_false_iff.mpr hZ
        obtain ⟨hMul28NotNaN, hMul28Eq, hE2Sub, hE2Int, hE2Lo, hE2Hi⟩ := hNzBranch hNZ
        simp only [hNZ, Bool.false_eq_true, ↓reduceIte]
        rw [hFrexpEq]
        refine Entails.trans (by sep_perm)
          (core_fp_nz_ok (pfx := pfx) (pl := pl) (v8 := v8_4) (t := t) (w := w) (p := p) (fl := fl)
            (e2_0 := (FmtFp.f128FrexpNonneg yAbs).2)
            hAb hV8_4_lo hDec hMul28NotNaN hMul28Eq hE2Sub fun v8' hV8' ⟨hpNat, hpLt⟩ =>
              hExtract v8' hV8' ⟨hE2Int, hE2Lo, hE2Hi, hpNat, hpLt⟩)

/-- Shared classification join (`b110`): stores `yAbs` to `ab 0 + 288`, downgrades dead `arg`
    (`ab 0 + 384..400`) and sign-flip scratch (`ab 0 + 304..360`) via `|==>` at `__fpclassifyl`,
    and dispatches to `core_fp_infnan_ok` (`b114`) or `core_fp_finite_ok` (`b111`). -/
private theorem core_fp_classify_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {y : BitVec 128} {t w p fl : BitVec 32} {td : Bool} {acc : List (BitVec 8)}
    {scratch336 : SepProp} {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hV8 : v8.truncate 64 = 0x41b0000000000000#64)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hWLt : w.toNat < 2 ^ 31)
    (hFlNorm : (fl &&& FmtFp.flLeftAdj) ≠ 0#32 → (fl &&& FmtFp.flZeroPad) = 0#32)
    (hScratchDown : scratch336 ⊢ |==> ptsToUninit (ab 0 + 336#64) 16)
    (hLoop : FmtFp.f128Exp y = 0x7fff#15 →
      ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let out := FmtFp.fmtFpDecBytes y w p fl t
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (acc ++ out) ∗
       CoreFrameDead ab nlArgAddr nlTypeAddr ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length (ab 0 + 7856#64) v8'))
    (hExtract : FmtFp.f128Exp y ≠ 0x7fff#15 →
      ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let yAbs := FmtFp.f128Abs y
      let pfx := floatPrefixAddr symAddr y fl
      let pl := (FmtFp.fmtFpPrefixBytes y fl).length
      let y1 := (FmtFp.f128FrexpNonneg yAbs).1
      let e2_0 := (FmtFp.f128FrexpNonneg yAbs).2
      let y2 := FmtFp.f128AddSpecFn y1 y1
      let e2_1 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
      let y3 : BitVec 128 :=
        if FmtFp.f128CmpLe y2 0#128 != 0#32 then FmtFp.f128MulSpecFn y2 FmtFp.f128Pow2_28 else y2
      let e2_2 : Int :=
        if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
      let e2Bv : BitVec 32 := BitVec.ofInt 32 e2_2
      let p0Bv : BitVec 32 := if p.toInt < 0 then 6#32 else p
      (e2Bv.toInt = e2_2 ∧ -16522 ≤ e2_2 ∧ e2_2 ≤ 16355 ∧
       p0Bv.toNat = (if p.toInt < 0 then 6 else p.toInt.toNat) ∧ p0Bv.toNat < 2 ^ 31) →
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       FloatExtractFrame ab nlArgAddr nlTypeAddr pfx pl t fl e2Bv y2 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract
        (coreFloatExtractArgs cnt sc.fAddr sPtr (ab 0 + 7856#64) v8' e2Bv p0Bv w y3)) :
    let yAbs := FmtFp.f128Abs y
    let pfx := floatPrefixAddr symAddr y fl
    let pl := (FmtFp.fmtFpPrefixBytes y fl).length
    (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0) 64 ∗
     ptsToUninit (ab 0 + 64#64) 4 ∗
     ptsToUninit (ab 0 + 68#64) 12 ∗
     ptsToUninit (ab 0 + 80#64) 8 ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
     ptsToU32 (ab 0 + 96#64) .full t ∗
     ptsToUninit (ab 0 + 100#64) 4 ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 108#64) 28 ∗
     ptsToU128 (ab 0 + 288#64) .full y ∗
     ptsToUninit (ab 0 + 304#64) 32 ∗
     scratch336 ∗
     ptsToUninit (ab 0 + 352#64) 8 ∗
     ptsToU128 (ab 0 + 384#64) .full y ∗
     ptsToUninit (ab 0 + 400#64) 64 ∗
     ptsToUninit (ab 0 + 464#64) 7376 ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 110
      [Val.int .w64 (BitVec.ofNat 64 cnt),
       Val.int .w64 sc.fAddr,
       Val.int .w64 sPtr,
       Val.int .w64 ((fl &&& 0xfffeffff#32).zeroExtend 64),
       Val.int .w64 (ab 0 + 7856#64),
       Val.v128 v8,
       Val.int .w64 (if pl = 0 then 1#64 else 0#64),
       Val.int .w64 pfx,
       Val.int .w64 (fl.zeroExtend 64),
       Val.int .w64 (w.zeroExtend 64),
       Val.int .w64 (p.zeroExtend 64),
       Val.v128 yAbs] := by
  intro yAbs pfx pl
  dsimp only [CoreFpWpBlk]
  prog_enter
  prog_steps
  have hCallCls := printfCoreFpEnvCtx_calls_fpclassifyl symAddr sc vc
  have hDownDead :
      (ptsToUninit (ab 0 + 304#64) 32 ∗ scratch336 ∗ ptsToUninit (ab 0 + 352#64) 8 ∗
       ptsToU128 (ab 0 + 384#64) .full y) ⊢
      |==> (ptsToUninit (ab 0 + 304#64) 56 ∗
            ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8) := by
    refine Entails.trans
      (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
        (ProofLib.Arm64.V5.bupd_pair hScratchDown
          (ProofLib.Arm64.V5.bupd_pair (bupd_intro _) (coreArg16_downgrade (ab 0) y))))
      (bupd_mono ?_)
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
             ptsToUninit (ab 0 + 352#64) 8) ∗
            (ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8)) ?_
    exact sepConj_mono (uninit304_join_56 (ab 0)) (Entails.refl _)
  refine ProofLib.Core.V5.wpProgOps_call_ext_bupd (A := arm64V4Arch)
    (F := printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
      FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
      ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
      ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
      ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
      ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
      ptsToU128 (ab 0 + 288#64) .full yAbs ∗ ptsToUninit (ab 0 + 304#64) 56 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
      ptsToUninit (ab 1) 4 ∗ ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F)
    rfl hCallCls ?_ ?_
  · refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 304#64) 32 ∗ scratch336 ∗ ptsToUninit (ab 0 + 352#64) 8 ∗
             ptsToU128 (ab 0 + 384#64) .full y) ∗
            (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
             FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
             ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 4 ∗
             ptsToUninit (ab 0 + 68#64) 12 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
             ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
             ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4 ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
             ptsToU128 (ab 0 + 288#64) .full yAbs ∗ ptsToUninit (ab 0 + 400#64) 64 ∗
             ptsToUninit (ab 0 + 464#64) 7376 ∗ ptsToUninit (ab 1) 4 ∗
             ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F)) ?_
    refine Entails.trans (sepConj_mono hDownDead (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    change _ ⊢ emp ∗ _
    sep_perm
  · intro rets
    cases rets with
    | nil =>
      change (⌜False⌝ ∗ _) ⊢ _
      exact pure_sepConj_elim_left fun h : False => h.elim
    | cons r0 rs =>
      cases r0 with
      | int w0 v0 =>
        cases w0 with
        | w64 =>
          cases rs with
          | cons _ _ =>
            change (⌜False⌝ ∗ _) ⊢ _
            exact pure_sepConj_elim_left fun h : False => h.elim
          | nil =>
            change (⌜v0 = f128Classify yAbs⌝ ∗ _) ⊢ _
            refine pure_sepConj_elim_left fun hCls => ?_
            prog_steps
            rename_i v8_1 hV8_1
            have hV8Next : v8_1.truncate 64 = 0x41b0000000000000#64 := hV8_1.trans hV8
            rw [hCls, b110_classify_cond yAbs, FmtFp.f128Exp_abs]
            by_cases hSp : FmtFp.f128Exp y = 0x7fff#15
            · simp only [hSp, beq_self_eq_true, ↓reduceIte]
              exact core_fp_infnan_ok hV8Next hWLt hFlNorm hSp (hLoop hSp)
            · simp only [beq_false_of_ne hSp, Bool.false_eq_true, ↓reduceIte]
              exact core_fp_finite_ok hAb hV8Next hDec hSp (hExtract hSp)
        | _ =>
          change (⌜False⌝ ∗ _) ⊢ _
          exact pure_sepConj_elim_left fun h : False => h.elim
      | _ =>
        change (⌜False⌝ ∗ _) ⊢ _
        exact pure_sepConj_elim_left fun h : False => h.elim

/-! ## 4. Public Top Theorem (`core_fp_special_ok`: `bFloatEntry` → `bLoop` / `bFloatExtract`) -/

public section

/-- Verified Phase 1 of Zig 0.17.1 / musl 1.2.5 decimal `fmt_fp` (`bFloatEntry = 102` .. `b119`,
    `b166` → `bLoop = 1` on `±∞`/`NaN`, or `bFloatExtract = 167` on finite `y`).

    - Requires `y : BitVec 128` loaded in `ab 0 + 384#64` (`ptsToU128`), `FloatPrologueConst`,
      `FloatFrameActiveNoArg`, `ptsToUninit (ab 0 + 104#64) 4`, `printfCoreFpRodataMem symAddr`,
      and `sc.fileOwn td acc`, with all remaining `CoreFrameStatic` slots and `buf` (`+360`, 24 B)
      carried untouched in `F`.
    - On `±∞` / `NaN` (`f128Exp y = 0x7fff`): emits `FmtFp.fmtFpDecBytes y w p fl t`, reclaims all
      float scratch back into `CoreFrameDead ∗ uninit(+104, 4) ∗ uninit(+384, 8)`, reloads
      `coreMagic10`, and hands off to `hLoop` at `bLoop`.
    - On finite `y` (`f128Exp y ≠ 0x7fff`): computes `frexpl`, `* 2.0L`, zero check, `p0`, `tLower`,
      and `0x1p28` scaling, handing off exact `bFloatExtract` arguments and `FloatExtractFrame`
      aligned with `FmtFp.fmtFpDecBytes` to `hExtract`. -/
theorem core_fp_special_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {y : BitVec 128} {xp : Bool} {t w p fl : BitVec 32} {td : Bool} {acc : List (BitVec 8)}
    {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hV8 : v8.truncate 64 = 0x41b0000000000000#64)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hWLt : w.toNat < 2 ^ 31)
    (hFlNorm : (fl &&& FmtFp.flLeftAdj) ≠ 0#32 → (fl &&& FmtFp.flZeroPad) = 0#32)
    (hNoEovf : ¬ (p.toInt < 0 ∧ xp = true))
    (hLoop : FmtFp.f128Exp y = 0x7fff#15 →
      ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let out := FmtFp.fmtFpDecBytes y w p fl t
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (acc ++ out) ∗
       CoreFrameDead ab nlArgAddr nlTypeAddr ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length (ab 0 + 7856#64) v8'))
    (hExtract : FmtFp.f128Exp y ≠ 0x7fff#15 →
      ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let yAbs := FmtFp.f128Abs y
      let pfx := floatPrefixAddr symAddr y fl
      let pl := (FmtFp.fmtFpPrefixBytes y fl).length
      let y1 := (FmtFp.f128FrexpNonneg yAbs).1
      let e2_0 := (FmtFp.f128FrexpNonneg yAbs).2
      let y2 := FmtFp.f128AddSpecFn y1 y1
      let e2_1 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
      let y3 : BitVec 128 :=
        if FmtFp.f128CmpLe y2 0#128 != 0#32 then FmtFp.f128MulSpecFn y2 FmtFp.f128Pow2_28 else y2
      let e2_2 : Int :=
        if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
      let e2Bv : BitVec 32 := BitVec.ofInt 32 e2_2
      let p0Bv : BitVec 32 := if p.toInt < 0 then 6#32 else p
      (e2Bv.toInt = e2_2 ∧ -16522 ≤ e2_2 ∧ e2_2 ≤ 16355 ∧
       p0Bv.toNat = (if p.toInt < 0 then 6 else p.toInt.toNat) ∧ p0Bv.toNat < 2 ^ 31) →
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       FloatExtractFrame ab nlArgAddr nlTypeAddr pfx pl t fl e2Bv y2 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract
        (coreFloatExtractArgs cnt sc.fAddr sPtr (ab 0 + 7856#64) v8' e2Bv p0Bv w y3)) :
    (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     FloatFrameActiveNoArg ab ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToU128 (ab 0 + 384#64) .full y ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEntry
      (coreFloatEntryArgs cnt sc.fAddr sPtr fl (ab 0 + 7856#64) v8 xp t w p) := by
  unfold FloatFrameActiveNoArg
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _)
      (sepConj_mono (sepConj_mono (uninit104_split_fp (ab 0))
        (sepConj_mono (Entails.refl _) (sepConj_mono (uninit72_split_fp (ab 0)) (Entails.refl _))))
        (Entails.refl _))))) ?_
  -- Step `b102` (precision overflow guard) → `b103`
  dsimp only [CoreFpWpBlk, bFloatEntry, coreFloatEntryArgs]
  prog_enter
  prog_steps
  rw [b102_ovf_guard_false p xp hNoEovf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Step `b103`: load `y`, store `t` (`+96`), `e2 := 0` (`ab 1 + 4`), `y` (`+288`), call `__signbitl`
  prog_enter
  prog_steps_block
  rw [printfCoreAbPred_e2_addr_7852 hAb]
  prog_steps_block
  have hCallSb := printfCoreFpEnvCtx_calls_signbitl symAddr sc vc
  prog_ext_call! hCallSb => rSb
  refine pure_sepConj_elim_left fun hRSb => ?_
  prog_steps
  rename_i v8_1 hV8_1
  have hV8Next : v8_1.truncate 64 = 0x41b0000000000000#64 := hV8_1.trans hV8
  rw [hRSb, ← FmtFp.f128Sign_eq_pure]
  by_cases hSign : FmtFp.f128Sign y = true
  · -- Negative `y` (`b104` → `b109` → `b110`)
    simp only [hSign, ↓reduceIte, show ((1#64 : BitVec 64).truncate 32 == 0#32) = false by decide,
      Bool.false_eq_true]
    prog_enter
    prog_steps
    -- Split `ptsToU128 (ab 0 + 336) .full y` into `[0..15)` and `[15]` (`ab 0 + 351`)
    have hSplit15 : ptsToU128 (ab 0 + 336#64) .full y ⊢
        ptsTo (ab 0 + 336#64) .full ((leBytes128 y).take 15) ∗
        ptsTo (ab 0 + 351#64) .full [(leBytes128 y)[15]'(by simp [leBytes128])] := by
      unfold ptsToU128
      have hEq16 : leBytes128 y =
          (leBytes128 y).take 15 ++ [(leBytes128 y)[15]'(by simp [leBytes128])] := by
        have h := List.take_append_drop 15 (leBytes128 y)
        have hD : (leBytes128 y).drop 15 = [(leBytes128 y)[15]'(by simp [leBytes128])] := by
          have hL : (leBytes128 y).length = 16 := by simp [leBytes128]
          rw [List.drop_eq_getElem_cons (by omega)]
          have hD16 : (leBytes128 y).drop 16 = [] := List.drop_eq_nil_of_le (by omega)
          rw [hD16]
        rw [hD] at h; exact h.symm
      rw [show ptsTo (ab 0 + 336#64) .full (leBytes128 y) =
          ptsTo (ab 0 + 336#64) .full ((leBytes128 y).take 15 ++ [(leBytes128 y)[15]'(by simp [leBytes128])]) by
        rw [← hEq16]]
      rw [ptsTo_append (by simp [leBytes128]),
          show (ab 0 + 336#64) + BitVec.ofNat 64 ((leBytes128 y).take 15).length = ab 0 + 351#64 by
            simp only [List.length_take, show (leBytes128 y).length = 16 by simp [leBytes128]]; bv_omega]
      exact Entails.refl _
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (ab 0 + 336#64) .full (Val.encodeLE .w128 (Val.v128 y)) ∗ _) ?_
    change (ptsToU128 (ab 0 + 336#64) .full y ∗ _) ⊢ _
    refine Entails.trans (sepConj_mono hSplit15 (Entails.refl _)) ?_
    prog_steps
    -- Coalesce `[0..15)` and flipped byte `[15]` back into `ptsToU128 (ab 0 + 336) .full (f128Abs y)`
    have hCoal15 :
        (ptsTo (ab 0 + 336#64) .full ((leBytes128 y).take 15) ∗
         ptsTo (ab 0 + 351#64) .full
           [BitVec.truncate 8 (BitVec.zeroExtend 32 ((leBytes128 y)[15]'(by simp [leBytes128])) ^^^ 128#32)]) ⊢
        ptsToU128 (ab 0 + 336#64) .full (FmtFp.f128Abs y) := by
      unfold ptsToU128
      rw [← leBytes128_flip_msb_abs y hSign]
      exact AtomSep.ptsTo_coalesce_entails (by
        simp only [List.length_take, show (leBytes128 y).length = 16 by simp [leBytes128]]; bv_omega)
    dsimp only [Val.encodeLE]
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ab 0 + 336#64) .full ((leBytes128 y).take 15) ∗
             ptsTo (ab 0 + 351#64) .full
               [BitVec.truncate 8 (BitVec.zeroExtend 32 ((leBytes128 y)[15]'(by simp [leBytes128])) ^^^ 128#32)]) ∗ _) ?_
    refine Entails.trans (sepConj_mono hCoal15 (Entails.refl _)) ?_
    prog_steps_block
    -- Enter `b109`: store `pl = 1` to `ab 0 + 92`, jump to `b110`
    prog_enter
    prog_steps_block
    have hPfxEq : floatPrefixAddr symAddr y fl = symAddr symFloatPrefix0 := by
      unfold floatPrefixAddr; simp [hSign]
    have hPlEq : (FmtFp.fmtFpPrefixBytes y fl).length = 1 := by
      unfold FmtFp.fmtFpPrefixBytes; simp [hSign]
    have hGoal := core_fp_classify_ok (y := y) (t := t) (w := w) (p := p) (fl := fl)
      (scratch336 := ptsToU128 (ab 0 + 336#64) .full (FmtFp.f128Abs y))
      hAb hV8Next hDec hWLt hFlNorm
      (AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [leBytes128])) hLoop hExtract
    dsimp only [CoreFpWpBlk] at hGoal
    rw [hPfxEq, hPlEq] at hGoal
    exact Entails.trans (by sep_perm) hGoal
  · -- Non-negative `y` (`b106` → `b108`→`b109` or `b107` → `b110`)
    have hSignF : FmtFp.f128Sign y = false := Bool.eq_false_iff.mpr hSign
    have hAbsSelf : FmtFp.f128Abs y = y := by
      rw [FmtFp.f128Sign_eq] at hSignF
      have h127 : y.getLsbD 127 = false := by
        have h0 : y.toNat / 2 ^ 127 = 0 := by
          have hy := y.isLt
          have h128 : 2 ^ 128 = 2 ^ 127 * 2 := by decide
          have hEq0 : (y.toNat >>> 127) &&& 1 = 0 := by simpa using hSignF
          rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hEq0
          omega
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, h0]; rfl
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      unfold FmtFp.f128Abs; simp only [BitVec.getLsbD_and]
      by_cases hEq : i = 127
      · subst hEq; rw [h127]; rfl
      · have hM : ((1#128 <<< 127) - 1#128 : BitVec 128).getLsbD i = true := by
          have hval : ((1#128 <<< 127) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 127 - 1) := by decide
          rw [hval, BitVec.getLsbD_ofNat]
          simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        rw [hM]; simp
    simp only [hSignF, Bool.false_eq_true, ↓reduceIte,
      show ((0#64 : BitVec 64).truncate 32 == 0#32) = true by decide]
    prog_enter
    prog_steps
    have hMarkIff : ((fl.zeroExtend 64 &&& 2048#64) != 0#64) = ((fl &&& FmtFp.flMarkPos) != 0#32) := by
      unfold FmtFp.flMarkPos
      have hEq : (fl.zeroExtend 64 &&& 2048#64) = (fl &&& 0x800#32).zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
        by_cases h11 : i = 11
        · subst h11; cases fl.getLsbD 11 <;> decide
        · have hA : (2048#64 : BitVec 64).getLsbD i = false := by revert i hi h11; decide
          have hB : (0x800#32 : BitVec 32).getLsbD i = false := by revert i hi h11; decide
          rw [hA, hB]; simp
      rw [hEq]
      by_cases h0 : (fl &&& 0x800#32) = 0#32
      · rw [h0]; decide
      · have hNe : (fl &&& 0x800#32).zeroExtend 64 ≠ 0#64 := fun hz => h0 (by
          have := congrArg (BitVec.truncate 32) hz; rwa [bv32_trunc_zext64] at this)
        rw [bne, bne, beq_false_of_ne h0, beq_false_of_ne hNe]
    rw [hMarkIff]
    by_cases hMark : ((fl &&& FmtFp.flMarkPos) != 0#32) = true
    · -- `+` flag (`b108` → `b109` → `b110`)
      simp only [hMark, ↓reduceIte]
      prog_enter
      prog_steps_block
      prog_enter
      prog_steps_block
      have hPfxEq : floatPrefixAddr symAddr y fl = symAddr symFloatPrefix3 := by
        unfold floatPrefixAddr; simp [hSignF, hMark]
      have hPlEq : (FmtFp.fmtFpPrefixBytes y fl).length = 1 := by
        unfold FmtFp.fmtFpPrefixBytes; simp [hSignF, hMark]
      have hGoal := core_fp_classify_ok (y := y) (t := t) (w := w) (p := p) (fl := fl)
        (scratch336 := ptsToUninit (ab 0 + 336#64) 16)
        hAb hV8Next hDec hWLt hFlNorm (bupd_intro _) hLoop hExtract
      dsimp only [CoreFpWpBlk] at hGoal
      rw [hPfxEq, hPlEq, hAbsSelf] at hGoal
      exact Entails.trans (by sep_perm) hGoal
    · -- No `+` flag (`b107` → `b110`): checks `flPadPos` (`fl & 1`)
      have hMarkF : ((fl &&& FmtFp.flMarkPos) != 0#32) = false := Bool.eq_false_iff.mpr hMark
      simp only [hMarkF, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      prog_steps_block
      have hGoal := core_fp_classify_ok (y := y) (t := t) (w := w) (p := p) (fl := fl)
        (scratch336 := ptsToUninit (ab 0 + 336#64) 16)
        hAb hV8Next hDec hWLt hFlNorm (bupd_intro _) hLoop hExtract
      dsimp only [CoreFpWpBlk] at hGoal
      by_cases hPad : ((fl &&& FmtFp.flPadPos) != 0#32) = true
      · have hAnd1 : (fl &&& 1#32) = 1#32 := by
          unfold FmtFp.flPadPos at hPad
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and]
          by_cases h0 : i = 0
          · subst h0
            cases hc : fl.getLsbD 0
            · exfalso
              have hz : (fl &&& 1#32) = 0#32 := by
                apply BitVec.eq_of_getLsbD_eq; intro j hj
                simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
                by_cases hj0 : j = 0
                · subst hj0; rw [hc]; rfl
                · have hBit : (1#32 : BitVec 32).getLsbD j = false := by revert j hj hj0; decide
                  rw [hBit, Bool.and_false]
              simp [hz] at hPad
            · decide
          · have hBit : (1#32 : BitVec 32).getLsbD i = false := by revert i hi h0; decide
            rw [hBit, Bool.and_false]
        have hPfxEq : floatPrefixAddr symAddr y fl = symAddr symFloatPrefix1 + 5#64 := by
          unfold floatPrefixAddr; simp [hSignF, hMarkF, hPad]
        have hPlEq : (FmtFp.fmtFpPrefixBytes y fl).length = 1 := by
          unfold FmtFp.fmtFpPrefixBytes; simp [hSignF, hMarkF, hPad]
        rw [hPfxEq, hPlEq, hAbsSelf] at hGoal
        rw [hAnd1]
        simp only [show ((1#32 : BitVec 32) == 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_perm) hGoal
      · have hPadF : ((fl &&& FmtFp.flPadPos) != 0#32) = false := Bool.eq_false_iff.mpr hPad
        have hAnd0 : (fl &&& 1#32) = 0#32 := by
          unfold FmtFp.flPadPos at hPadF; simpa [bne] using hPadF
        have hPfxEq : floatPrefixAddr symAddr y fl = symAddr symFloatPrefix1 := by
          unfold floatPrefixAddr; simp [hSignF, hMarkF, hPadF]
        have hPlEq : (FmtFp.fmtFpPrefixBytes y fl).length = 0 := by
          unfold FmtFp.fmtFpPrefixBytes; simp [hSignF, hMarkF, hPadF]
        rw [hPfxEq, hPlEq, hAbsSelf] at hGoal
        rw [hAnd0]
        simp only [beq_self_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_perm) hGoal

end

end VerifiedLibraries.Musl.Snprintf.Zig
