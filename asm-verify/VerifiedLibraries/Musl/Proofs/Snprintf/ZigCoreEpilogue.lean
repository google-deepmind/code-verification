/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Core.BV.Solve

/-!
# Shared 6-Call Output/Padding Epilogue Proofs for Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue`)

Verifies the shared formatting epilogue of Zig 0.17.1 / musl 1.2.5 `printf_core`:
- `snFileOwn_expose_flag0`: read-only exposure of byte `0` (`0#8`) of `f->flags` for `F_ERR` checks.
- `core_emit_epilogue_ok`: `bEmitEpilogue` (`b220`, `0x0ef0`) → `bLoop` (`b1`, `0x00cc`), proving
  all 6 calls (`pad(' ')`, `__fwritex(prefix)`, `pad('0', ZERO_PAD)`, `pad('0', prec)`,
  `__fwritex(body)`, `pad(' ', LEFT_ADJ)`) emit `fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes`
  and downgrade `[ab 0 + 104]` plus caller-supplied post-emit resources via `|==>` at `b226`'s `pad`.
- `core_emit_lstr_epilogue_ok`: `bEmitPrefixLStr` (`b185`, `0x0c30`) → `bLoop` (`b1`) for `%c`/`%s`.
- `core_num_epilogue_ok`: `bNumEpilogue` (`b215`, `0x0e9c`) → `bEmitEpilogue` (`b220`) → `bLoop`
  (`b1`), handling `xp`-conditioned `ZERO_PAD` clearing, zero/nonzero precision adjustment
  (`numEpiloguePrec`), and `buf` (`[ab 0 + 360 .. 384)`) reclamation for `%d`/`%i`/`%u`/`%x`/`%X`/`%o`/`%p`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

local macro "anyWpBlk" onExit:term:arg ext:term:arg ab:term:arg post:term:arg blk:term:arg args:term:arg : term =>
  `(wpBlockTerm (progArch arm64V4Arch .erased printfCoreProg $ext { tlsBase := 0#64 } (fun o _ => $onExit o))
      .erased $ext { tlsBase := 0#64 } zigPrintfCore_l2 $ab $post $post (fun o _ => $onExit o) $blk $args)

/-! ## 1. Shared Stream Flag & Bitvector / `fmtPadAssemble` Helpers -/

public section

/-- Expose byte `0` (`0#8`) of `f->flags` from `sc.fileOwn td acc` with a restoring wand. -/
theorem snFileOwn_expose_flag0 (sc : SnStreamCfg) (td : Bool) (acc : List (BitVec 8)) :
    sc.fileOwn td acc ⊢
      ptsTo sc.fAddr .full [0#8] ∗ (ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) := by
  unfold SnStreamCfg.fileOwn SnFileOwn SnFileRaw
  refine sepExists_elim fun flushed => sepExists_elim fun buffered =>
    pure_sepConj_elim_left fun hAcc => sepExists_elim fun mode =>
    pure_sepConj_elim_left fun hRaw => ?_
  have hFlag : ptsToU32 sc.fAddr .full 0#32 ⊢
      ptsTo sc.fAddr .full [0#8] ∗ (ptsTo sc.fAddr .full [0#8] -∗ ptsToU32 sc.fAddr .full 0#32) := by
    unfold ptsToU32
    have hBytes : leBytes32 0#32 = [0#8] ++ [0#8, 0#8, 0#8] := rfl
    rw [hBytes, ptsTo_append (by simp)]
    exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))
  refine Entails.trans (sepConj_mono hFlag (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm) (sepConj_mono (Entails.refl _) (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ flushed)
  refine Entails.trans ?_ (sepExists_intro _ buffered)
  refine pure_sepConj_intro_left hAcc ?_
  refine Entails.trans ?_ (sepExists_intro _ mode)
  refine pure_sepConj_intro_left hRaw ?_
  have hRest : (ptsTo sc.fAddr .full [0#8] ∗
      (ptsTo sc.fAddr .full [0#8] -∗ ptsToU32 sc.fAddr .full 0#32)) ⊢
      ptsToU32 sc.fAddr .full 0#32 := by
    rw [sepConj_comm]; exact sepImp_mp _ _
  exact Entails.trans (by sep_perm) (sepConj_mono hRest (Entails.refl _))

/-- XOR complement of a non-negative 32-bit `cnt` equals `0x7fffffff - cnt`. -/
theorem cntRem_ofNat_eq {cnt : Nat} (hcnt : cnt < 2 ^ 31) :
    (BitVec.ofNat 32 cnt ^^^ 0x7fffffff#32).zeroExtend 64 =
      BitVec.ofNat 64 (0x7fffffff - cnt) := by
  have hbit31 : (BitVec.ofNat 32 cnt).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat]; simp only [show 31 < 32 by decide, decide_true, Bool.true_and]
    exact Nat.testBit_lt_two_pow hcnt
  have hxor : (BitVec.ofNat 32 cnt ^^^ 0x7fffffff#32).toNat = 0x7fffffff - cnt := by
    have h32 : (BitVec.ofNat 32 cnt ^^^ 0x7fffffff#32) = 0x7fffffff#32 - BitVec.ofNat 32 cnt := by
      have hsub : BitVec.ofNat 32 cnt + (BitVec.ofNat 32 cnt ^^^ 0x7fffffff#32) = 0x7fffffff#32 := by
        have ha : (BitVec.ofNat 32 cnt &&& (BitVec.ofNat 32 cnt ^^^ 0x7fffffff#32)) = 0#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
          by_cases h31 : i = 31
          · subst h31; simp [-BitVec.getLsbD_eq_getElem, hbit31]
          · have h1 : (0x7fffffff#32 : BitVec 32).getLsbD i = true := by revert i hi h31; decide
            cases (BitVec.ofNat 32 cnt).getLsbD i <;> simp [h1]
        have ho : (BitVec.ofNat 32 cnt ||| (BitVec.ofNat 32 cnt ^^^ 0x7fffffff#32)) = 0x7fffffff#32 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
          by_cases h31 : i = 31
          · subst h31; simp [-BitVec.getLsbD_eq_getElem, hbit31]
          · have h1 : (0x7fffffff#32 : BitVec 32).getLsbD i = true := by revert i hi h31; decide
            cases (BitVec.ofNat 32 cnt).getLsbD i <;> simp [h1]
        rw [BitVec.add_eq_or_of_and_eq_zero _ _ ha, ho]
      bv_omega
    rw [h32, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 32)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hxor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Clearing bit 16 (`0xfffeffff`) in `FmtFlags.toMask` sets `zeroPad := false`. -/
theorem fmtFlags_and_noZeroPad (fl : FmtFlags) :
    (fl.toMask &&& 0xfffeffff#32) = ({ fl with zeroPad := false } : FmtFlags).toMask := by
  cases fl with
  | mk l a z p s => cases l <;> cases a <;> cases z <;> cases p <;> cases s <;> decide

end

/-! ## 2. Private Arithmetic & `fmtPadAssemble` Lemmas -/

private theorem bv64_trunc32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

private theorem bv32_zext64_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv32_sext64_ofNat_lt {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  exact bv32_zext64_ofNat_lt (by omega)

private theorem bv64_shl32_ashr32_eq_sext (v : BitVec 64) :
    (v <<< 32).sshiftRight 32 = (v.truncate 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  by_cases hlt : i < 32
  · simp [hlt, show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega, hi]
  · have hge : ¬(i < 32) := hlt
    have h64 : ¬(32 + i < 64) := by omega
    simp [hge, h64, hi]

private theorem bv64_shl32_ashr32_ofNat_lt {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n) <<< 32).sshiftRight 32 = BitVec.ofNat 64 n := by
  rw [bv64_shl32_ashr32_eq_sext, bv64_trunc32_ofNat_lt (by omega), bv32_sext64_ofNat_lt hn]

private theorem bv64_sgt_ofNat_iff {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.slt (BitVec.ofNat 64 b) (BitVec.ofNat 64 a)) = decide (b < a) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    show 2 * a < 2 ^ 64 by omega, show 2 * b < 2 ^ 64 by omega, ↓reduceIte]
  exact decide_eq_decide.mpr Int.ofNat_lt

private theorem bv32_sgt_ofNat_iff {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.slt (BitVec.ofNat 32 b) (BitVec.ofNat 32 a)) = decide (b < a) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    show 2 * a < 2 ^ 32 by omega, show 2 * b < 2 ^ 32 by omega, ↓reduceIte]
  exact decide_eq_decide.mpr Int.ofNat_lt

private theorem bv32_ult_ofNat_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ult (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)) = decide (a < b) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem flEff_mask_bits (fl : FmtFlags) (hFl : fl.leftAdj = true → fl.zeroPad = false) :
    ((fl.toMask &&& 0x12000#32) = 0#32 ↔ fl.leftAdj = false ∧ fl.zeroPad = false) ∧
    (((fl.toMask ^^^ 0x10000#32) &&& 0x12000#32) = 0#32 ↔ fl.leftAdj = false ∧ fl.zeroPad = true) ∧
    (((fl.toMask ^^^ 0x2000#32) &&& 0x12000#32) = 0#32 ↔ fl.leftAdj = true) := by
  cases fl with
  | mk l a z p s =>
    cases l <;> cases z
    · cases a <;> cases p <;> cases s <;> decide
    · cases a <;> cases p <;> cases s <;> decide
    · cases a <;> cases p <;> cases s <;> decide
    · simp at hFl

private theorem zigPadLen_leftSp (fl : FmtFlags) (hFl : fl.leftAdj = true → fl.zeroPad = false)
    {w inner : Nat} (hw : w < 2 ^ 31) (hi : inner < 2 ^ 31) :
    zigPadLen (BitVec.ofNat 32 (max w inner)) (BitVec.ofNat 32 inner) fl.toMask =
      if !fl.leftAdj && !fl.zeroPad then w - inner else 0 := by
  unfold zigPadLen
  have h1 := (flEff_mask_bits fl hFl).1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : max w inner < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : inner < 2 ^ 32)]
  cases hL : fl.leftAdj <;> cases hZ : fl.zeroPad
  · have hEq : (fl.toMask &&& 0x12000#32) = 0#32 := h1.mpr ⟨hL, hZ⟩
    simp only [hEq, ne_eq, not_true_eq_false, false_or, Bool.not_false, Bool.and_true, ↓reduceIte]
    split <;> omega
  · have hNe : (fl.toMask &&& 0x12000#32) ≠ 0#32 := fun h => by have := h1.mp h; simp_all
    simp [hNe]
  · have hNe : (fl.toMask &&& 0x12000#32) ≠ 0#32 := fun h => by have := h1.mp h; simp_all
    simp [hNe]
  · exact absurd (hFl hL) (by simp [hZ])

private theorem zigPadLen_wZeros (fl : FmtFlags) (hFl : fl.leftAdj = true → fl.zeroPad = false)
    {w inner : Nat} (hw : w < 2 ^ 31) (hi : inner < 2 ^ 31) :
    zigPadLen (BitVec.ofNat 32 (max w inner)) (BitVec.ofNat 32 inner) (fl.toMask ^^^ 0x10000#32) =
      if !fl.leftAdj && fl.zeroPad then w - inner else 0 := by
  unfold zigPadLen
  have h2 := (flEff_mask_bits fl hFl).2.1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : max w inner < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : inner < 2 ^ 32)]
  cases hL : fl.leftAdj <;> cases hZ : fl.zeroPad
  · have hNe : ((fl.toMask ^^^ 0x10000#32) &&& 0x12000#32) ≠ 0#32 := fun h => by
      have := h2.mp h; simp_all
    simp [hNe]
  · have hEq : ((fl.toMask ^^^ 0x10000#32) &&& 0x12000#32) = 0#32 := h2.mpr ⟨hL, hZ⟩
    simp only [hEq, ne_eq, not_true_eq_false, false_or, Bool.not_false, Bool.and_true, ↓reduceIte]
    split <;> omega
  · have hNe : ((fl.toMask ^^^ 0x10000#32) &&& 0x12000#32) ≠ 0#32 := fun h => by
      have := h2.mp h; simp_all
    simp [hNe]
  · exact absurd (hFl hL) (by simp [hZ])

private theorem zigPadLen_pZeros {pFinal bodyLen : Nat} (hp : pFinal < 2 ^ 31) (hb : bodyLen ≤ pFinal) :
    zigPadLen (BitVec.ofNat 32 pFinal) (BitVec.ofNat 32 bodyLen) 0#32 = pFinal - bodyLen := by
  unfold zigPadLen
  simp only [show (0#32 &&& 0x12000#32 : BitVec 32) = 0#32 from rfl, ne_eq, not_true_eq_false,
    false_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pFinal < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : bodyLen < 2 ^ 32)]
  split <;> omega

private theorem zigPadLen_rightSp (fl : FmtFlags) (hFl : fl.leftAdj = true → fl.zeroPad = false)
    {w inner : Nat} (hw : w < 2 ^ 31) (hi : inner < 2 ^ 31) :
    zigPadLen (BitVec.ofNat 32 (max w inner)) (BitVec.ofNat 32 inner) (fl.toMask ^^^ 0x2000#32) =
      if fl.leftAdj then w - inner else 0 := by
  unfold zigPadLen
  have h3 := (flEff_mask_bits fl hFl).2.2
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : max w inner < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : inner < 2 ^ 32)]
  cases hL : fl.leftAdj
  · have hNe : ((fl.toMask ^^^ 0x2000#32) &&& 0x12000#32) ≠ 0#32 := fun h => by
      have := h3.mp h; simp_all
    simp [hNe]
  · have hEq : ((fl.toMask ^^^ 0x2000#32) &&& 0x12000#32) = 0#32 := h3.mpr hL
    simp only [hEq, ne_eq, not_true_eq_false, false_or, ↓reduceIte]
    split <;> omega

private theorem fmtPadAssemble_eq_6parts (fl : FmtFlags)
    (hFl : fl.leftAdj = true → fl.zeroPad = false) (w p : Nat) (pfx body : List (BitVec 8)) :
    let pFinal := max p body.length
    let inner := pfx.length + pFinal
    let n1 := if !fl.leftAdj && !fl.zeroPad then w - inner else 0
    let n3 := if !fl.leftAdj && fl.zeroPad then w - inner else 0
    let n4 := pFinal - body.length
    let n6 := if fl.leftAdj then w - inner else 0
    ((((([] ++ List.replicate n1 0x20#8) ++ pfx) ++ List.replicate n3 0x30#8) ++
      List.replicate n4 0x30#8) ++ body) ++ List.replicate n6 0x20#8 =
    fmtPadAssemble fl w p pfx body := by
  unfold fmtPadAssemble
  cases hL : fl.leftAdj <;> cases hZ : fl.zeroPad
  · simp [List.append_assoc]
  · simp [List.append_assoc]
  · simp [List.append_assoc]
  · exact absurd (hFl hL) (by simp [hZ])

/-! ## 3. Shared 6-Call Output/Padding Epilogue (`core_emit_epilogue_ok`) -/

/-- Second half of the 6-call output/padding epilogue (`b224` → `b225` → `b226` → `bLoop`):
    runs `pad('0', ZERO_PAD)`, `pad('0', pFinal)`, `__fwritex(body)`, absorbs `|==>` to downgrade
    `[ab 0 + 104]` and caller resources, runs `pad(' ', LEFT_ADJ)`, and enters `bLoop`. -/
private theorem core_emit_b224_to_bLoop
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat pNat pFinal inner total : Nat} {sPtr fp bodyPtr : BitVec 64}
    {v8 : BitVec 128} {acc acc2 prefixBytes bodyBytes : List (BitVec 8)}
    {bodyDq : Dfrac} {flEff : FmtFlags} {F F' : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flEff.leftAdj = true → flEff.zeroPad = false)
    (hPFinal : pFinal = max pNat bodyBytes.length)
    (hInner : inner = prefixBytes.length + pFinal)
    (hTotal : total = max wNat inner)
    (hAcc2 : acc2 = (acc ++ List.replicate
      (if !flEff.leftAdj && !flEff.zeroPad then wNat - inner else 0) 0x20#8) ++ prefixBytes)
    (hBodyVa : bodyPtr.toNat + bodyBytes.length ≤ 2 ^ 64)
    (hWLt : wNat < 2 ^ 31)
    (hInnerLt : inner < 2 ^ 31)
    (hTotalLt : total < 2 ^ 31)
    (hPFinalLt : pFinal < 2 ^ 31)
    (hBodyLt : bodyBytes.length < 2 ^ 31)
    (hAfter : (ptsTo bodyPtr bodyDq bodyBytes ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ F') ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes).length fp v8')) :
    (sc.fileOwn true acc2 ∗
     ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗
     ptsTo bodyPtr bodyDq bodyBytes ∗
     F) ⊢
    anyWpBlk onExit ext ab post 224
      [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 sc.fAddr, .int .w64 sPtr,
       .int .w64 (BitVec.ofNat 64 total), .int .w64 fp, .v128 v8, .int .w64 bodyPtr,
       .int .w64 (BitVec.ofNat 64 pFinal), .int .w64 (BitVec.ofNat 64 bodyBytes.length),
       .int .w64 (BitVec.ofNat 64 inner)] := by
  have hAsmLen : (fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes).length = total := by
    rw [fmtPadAssemble_length, hTotal, hInner, hPFinal]
  have hBit5 : (BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] &&& 32#64 != 0#64) = false := by
    decide
  prog_enter
  prog_steps
  -- Call 3 (`b224`): `pad('0', total, inner, flEff ^ ZERO_PAD)`
  have hCall3 := hPad true acc2 0x30#8
    (BitVec.ofNat 32 total) (BitVec.ofNat 32 inner) (flEff.toMask ^^^ 0x10000#32)
  prog_ext_call! hCall3 => _
  · refine ⟨rfl, rfl,
      by rw [bv32_trunc_zext64, bv64_trunc32_ofNat_lt (by omega)],
      by rw [bv32_trunc_zext64, bv64_trunc32_ofNat_lt (by omega)], ?_, ?_, ?_⟩
    · simp
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total < 2 ^ 32)]; exact hTotalLt
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inner < 2 ^ 32)]; exact hInnerLt
  · prog_steps
    rename_i v8_3 hV8_3
    let n3 := zigPadLen (BitVec.ofNat 32 total) (BitVec.ofNat 32 inner) (flEff.toMask ^^^ 0x10000#32)
    let acc3 := acc2 ++ List.replicate n3 0x30#8
    -- Call 4 (`b224`): `pad('0', pFinal, bodyLen, 0)`
    have hCall4 := hPad (true || decide (0 < n3)) acc3 0x30#8
      (BitVec.ofNat 32 pFinal) (BitVec.ofNat 32 bodyBytes.length) 0#32
    change (sc.fileOwn (true || decide (0 < n3)) acc3 ∗ _) ⊢ _
    prog_ext_call! hCall4 => _
    · refine ⟨rfl, rfl,
        by rw [bv32_trunc_zext64, bv64_trunc32_ofNat_lt (by omega)],
        by rw [bv32_trunc_zext64, bv64_trunc32_ofNat_lt (by omega)], rfl, ?_, ?_⟩
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pFinal < 2 ^ 32)]; exact hPFinalLt
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bodyBytes.length < 2 ^ 32)]; exact hBodyLt
    · prog_steps
      rename_i v8_4 hV8_4
      let n4 := zigPadLen (BitVec.ofNat 32 pFinal) (BitVec.ofNat 32 bodyBytes.length) 0#32
      let td4 := (true || decide (0 < n3)) || decide (0 < n4)
      let acc4 := acc3 ++ List.replicate n4 0x30#8
      -- Flag0 check in b224 before b225 (`__fwritex(body)`)
      change (sc.fileOwn td4 acc4 ∗ _) ⊢ _
      refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td4 acc4) (Entails.refl _)) ?_
      prog_steps
      simp only [hBit5, Bool.false_eq_true, ↓reduceIte]
      have hRest4 : (ptsTo sc.fAddr .full [0#8] ∗
          (ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td4 acc4)) ⊢ sc.fileOwn td4 acc4 := by
        rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hRest4 (Entails.refl _)) ?_)
      -- Enter b225: Call 5 (`__fwritex(bodyPtr, bodyBytes.length, f)`)
      prog_enter
      prog_steps
      have hCall5 := hFwritex bodyPtr bodyDq td4 acc4 bodyBytes
      prog_ext_call! hCall5 => _r5
      · exact ⟨rfl, rfl, rfl, by omega, hBodyVa⟩
      · prog_steps
        rename_i v8_5 hV8_5
        -- Already inside `b226` right before Call 6 (`pad(' ', LEFT_ADJ)`), after loading `[ab 0 + 104]`
        have hDownAll : (ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗
            (ptsTo bodyPtr bodyDq bodyBytes ∗ F)) ⊢
            |==> (ptsToUninit (ab 0 + 104#64) 4 ∗ F') :=
          ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU32_to_uninit _ _) hAfter
        have hUpd : ((⌜_r5 = BitVec.ofNat 64 bodyBytes.length⌝ ∗
              ptsTo bodyPtr bodyDq bodyBytes ∗ sc.fileOwn true (acc4 ++ bodyBytes)) ∗
            ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗ F) ⊢
            |==> (sc.fileOwn true (acc4 ++ bodyBytes) ∗ (ptsToUninit (ab 0 + 104#64) 4 ∗ F')) :=
          Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono (Entails.refl _) hDownAll) (bupd_frame_l _ _))
        -- Call 6 (`b226`): `pad(' ', total, inner, flEff ^ LEFT_ADJ)` with `|==>` precondition
        let acc5 := acc4 ++ bodyBytes
        have hCall6 := hPad true acc5 0x20#8
          (BitVec.ofNat 32 total) (BitVec.ofNat 32 inner) (flEff.toMask ^^^ 0x2000#32)
        refine ProofLib.Core.V5.wpProgOps_call_ext_bupd (A := arm64V4Arch)
          (F := ptsToUninit (ab 0 + 104#64) 4 ∗ F') rfl hCall6 ?_ ?_
        · refine Entails.trans hUpd (bupd_mono ?_)
          have hPure6 :
              sc.fAddr = sc.fAddr ∧
              (32#64 : BitVec 64).truncate 8 = 0x20#8 ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 total))).truncate 32 =
                BitVec.ofNat 32 total ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 inner))).truncate 32 =
                BitVec.ofNat 32 inner ∧
              (BitVec.zeroExtend 64 (flEff.toMask ^^^ 0x2000#32)).truncate 32 =
                flEff.toMask ^^^ 0x2000#32 ∧
              (BitVec.ofNat 32 total).toNat < 2 ^ 31 ∧
              (BitVec.ofNat 32 inner).toNat < 2 ^ 31 := by
            refine ⟨rfl, rfl,
              by rw [bv32_trunc_zext64, bv64_trunc32_ofNat_lt (by omega)],
              by rw [bv32_trunc_zext64, bv64_trunc32_ofNat_lt (by omega)],
              by simp,
              by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total < 2 ^ 32)]; exact hTotalLt,
              by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inner < 2 ^ 32)]; exact hInnerLt⟩
          exact Entails.trans
            (by sep_perm : _ ⊢ sc.fileOwn true acc5 ∗ (ptsToUninit (ab 0 + 104#64) 4 ∗ F'))
            (sepConj_mono (Entails.trans (by sep_perm : _ ⊢ emp ∗ sc.fileOwn true acc5)
              (sepConj_mono (pure_intro hPure6) (Entails.refl _))) (Entails.refl _))
        · intro rets
          cases rets with
          | cons _ _ =>
            dsimp only [corePadV4Spec, envGetList, envGet]
            exact Entails.trans (sepConj_mono (pure_elim (fun h : False => h.elim)) (Entails.refl _))
              (sepImp_mp _ _)
          | nil =>
            let n6 := zigPadLen (BitVec.ofNat 32 total) (BitVec.ofNat 32 inner) (flEff.toMask ^^^ 0x2000#32)
            change (sc.fileOwn (true || decide (0 < n6)) (acc5 ++ List.replicate n6 0x20#8) ∗
                ptsToUninit (ab 0 + 104#64) 4 ∗ F') ⊢ _
            prog_steps_block
            have hn3 : n3 = if !flEff.leftAdj && flEff.zeroPad then wNat - inner else 0 := by
              dsimp only [n3]; rw [hTotal]; exact zigPadLen_wZeros flEff hFl hWLt hInnerLt
            have hn4 : n4 = pFinal - bodyBytes.length :=
              zigPadLen_pZeros hPFinalLt (by omega)
            have hn6 : n6 = if flEff.leftAdj then wNat - inner else 0 := by
              dsimp only [n6]; rw [hTotal]; exact zigPadLen_rightSp flEff hFl hWLt hInnerLt
            have hAccEq : acc5 ++ List.replicate n6 0x20#8 =
                acc ++ fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes := by
              dsimp only [acc5, acc4, acc3]
              rw [hAcc2, hn3, hn4, hn6, ← fmtPadAssemble_eq_6parts flEff hFl wNat pNat prefixBytes bodyBytes]
              simp only [hPFinal, hInner, List.append_assoc, List.nil_append]
            have hTdTrue : (true || decide (0 < n6)) = true := Bool.true_or _
            rw [hAccEq, hTdTrue]
            rename_i v8' hV8_6
            have hRetLoop := hLoop v8' (hV8_6.trans (hV8_5.trans (hV8_4.trans hV8_3)))
            dsimp only [bLoop, coreLoopArgs] at hRetLoop
            rw [hAsmLen] at hRetLoop
            exact Entails.trans (by sep_perm) hRetLoop

/-- Middle part of the 6-call output/padding epilogue (`b222` → `b223` → `b224`):
    executes Call 1 (`pad(' ')`), flag0 check, Call 2 (`__fwritex(prefix)`), then hands off to
    `core_emit_b224_to_bLoop`. -/
private theorem core_emit_b222_to_bLoop
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat pNat pFinal inner total : Nat} {sPtr fp bodyPtr prefixPtr : BitVec 64}
    {v8 : BitVec 128} {td : Bool} {acc prefixBytes bodyBytes : List (BitVec 8)}
    {prefixDq bodyDq : Dfrac} {flEff : FmtFlags} {F F' : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flEff.leftAdj = true → flEff.zeroPad = false)
    (hPFinal : pFinal = max pNat bodyBytes.length)
    (hInner : inner = prefixBytes.length + pFinal)
    (hTotal : total = max wNat inner)
    (hPfxVa : prefixPtr.toNat + prefixBytes.length ≤ 2 ^ 64)
    (hBodyVa : bodyPtr.toNat + bodyBytes.length ≤ 2 ^ 64)
    (hWLt : wNat < 2 ^ 31)
    (hPfxLt : prefixBytes.length < 2 ^ 31)
    (hInnerLt : inner < 2 ^ 31)
    (hTotalLt : total < 2 ^ 31)
    (hPFinalLt : pFinal < 2 ^ 31)
    (hBodyLt : bodyBytes.length < 2 ^ 31)
    (hAfter : (ptsTo prefixPtr prefixDq prefixBytes ∗ ptsTo bodyPtr bodyDq bodyBytes ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ F') ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes).length fp v8')) :
    (sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsTo bodyPtr bodyDq bodyBytes ∗
     F) ⊢
    anyWpBlk onExit ext ab post 222
      [.int .w64 (BitVec.ofNat 64 cnt), .int .w64 sc.fAddr, .int .w64 sPtr,
       .int .w64 (BitVec.ofNat 64 total), .int .w64 fp, .v128 v8, .int .w64 bodyPtr,
       .int .w64 (BitVec.ofNat 64 pFinal), .int .w64 (BitVec.ofNat 64 bodyBytes.length),
       .int .w64 prefixPtr, .int .w64 (BitVec.ofNat 64 prefixBytes.length),
       .int .w64 (BitVec.ofNat 64 inner)] := by
  prog_enter
  prog_steps
  have hAddInner : (BitVec.ofNat 64 prefixBytes.length).truncate 32 +
      (BitVec.ofNat 64 pFinal).truncate 32 = BitVec.ofNat 32 inner := by
    rw [bv64_trunc32_ofNat_lt (by omega), bv64_trunc32_ofNat_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : prefixBytes.length < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : pFinal < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : inner < 2 ^ 32)]
    omega
  rw [hAddInner, bv32_zext64_ofNat_lt (by omega : inner < 2 ^ 32)]
  -- Call 1 (`b222`): `pad(' ', total, inner, flEff)`
  have hCall1 := hPad td acc 0x20#8
    (BitVec.ofNat 32 total) (BitVec.ofNat 32 inner) flEff.toMask
  prog_ext_call! hCall1 => _
  · refine ⟨rfl, rfl,
      by rw [bv32_trunc_zext64, bv64_trunc32_ofNat_lt (by omega)],
      bv64_trunc32_ofNat_lt (by omega), ?_, ?_, ?_⟩
    · simp
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total < 2 ^ 32)]; exact hTotalLt
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inner < 2 ^ 32)]; exact hInnerLt
  · prog_steps
    rename_i v8_1 hV8_1
    let n1 := zigPadLen (BitVec.ofNat 32 total) (BitVec.ofNat 32 inner) flEff.toMask
    let td1 := td || decide (0 < n1)
    let acc1 := acc ++ List.replicate n1 0x20#8
    change (sc.fileOwn td1 acc1 ∗ _) ⊢ _
    refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td1 acc1) (Entails.refl _)) ?_
    prog_steps
    have hBit5 : (BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] &&& 32#64 != 0#64) = false := by
      decide
    simp only [hBit5, Bool.false_eq_true, ↓reduceIte]
    have hRest1 : (ptsTo sc.fAddr .full [0#8] ∗
        (ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1)) ⊢ sc.fileOwn td1 acc1 := by
      rw [sepConj_comm]; exact sepImp_mp _ _
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hRest1 (Entails.refl _)) ?_)
    -- Enter b223: Call 2 (`__fwritex(prefixPtr, prefixBytes.length, f)`) → `b224`
    prog_enter
    prog_steps
    have hCall2 := hFwritex prefixPtr prefixDq td1 acc1 prefixBytes
    prog_ext_call! hCall2 => _r2
    · refine ⟨rfl, ?_, rfl, by omega, hPfxVa⟩
      rw [bv64_trunc32_ofNat_lt (by omega : prefixBytes.length < 2 ^ 32),
        bv32_zext64_ofNat_lt (by omega : prefixBytes.length < 2 ^ 32)]
    · prog_steps_block
      rename_i v8_2 hV8_2
      have hn1 : n1 = if !flEff.leftAdj && !flEff.zeroPad then wNat - inner else 0 := by
        dsimp only [n1]; rw [hTotal]; exact zigPadLen_leftSp flEff hFl hWLt hInnerLt
      have hAcc2 : acc1 ++ prefixBytes =
          (acc ++ List.replicate (if !flEff.leftAdj && !flEff.zeroPad then wNat - inner else 0) 0x20#8) ++
          prefixBytes := by
        dsimp only [acc1]; rw [hn1]
      have hB224 := core_emit_b224_to_bLoop (ext := ext) (v8 := v8_2) (bodyDq := bodyDq)
        (F := ptsTo prefixPtr prefixDq prefixBytes ∗ F)
        hFwritex hPad hFl hPFinal hInner hTotal hAcc2 hBodyVa hWLt hInnerLt hTotalLt hPFinalLt hBodyLt
        (Entails.trans (by sep_perm) hAfter)
        (fun v8' hV8' => hLoop v8' (hV8'.trans (hV8_2.trans hV8_1)))
      exact Entails.trans (by sep_perm) hB224

public section

/-- `Arm64EnvCtx`-polymorphic 6-call output/padding epilogue from `bEmitEpilogue` (`b220`, `0x0ef0`)
    back to `bLoop` (`b1`, `0x00cc`): executes `pad(' ')`, `__fwritex(prefix)`,
    `pad('0', ZERO_PAD)`, `pad('0', p)`, `__fwritex(body)`, `pad(' ', LEFT_ADJ)`, downgrades
    `[ab 0 + 104]` back to `ptsToUninit` and applies caller `hAfter` via `|==>` at `b226`'s final
    `pad` call. -/
theorem core_emit_epilogue_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat pNat : Nat} {sPtr fp cntRem endPtr bodyPtr prefixPtr : BitVec 64}
    {v8 : BitVec 128} {td : Bool} {acc prefixBytes bodyBytes : List (BitVec 8)}
    {prefixDq bodyDq : Dfrac} {flEff : FmtFlags} {F F' : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flEff.leftAdj = true → flEff.zeroPad = false)
    (hEnd : endPtr = bodyPtr + BitVec.ofNat 64 bodyBytes.length)
    (hPfxVa : prefixPtr.toNat + prefixBytes.length ≤ 2 ^ 64)
    (hBodyVa : bodyPtr.toNat + bodyBytes.length ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hPLt : pNat < 2 ^ 31)
    (hPfxLt : prefixBytes.length < 2 ^ 31)
    (hBodyLt : bodyBytes.length < 2 ^ 31)
    (hNoOvf : cnt + (fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes).length < 2 ^ 31)
    (hAfter : (ptsTo prefixPtr prefixDq prefixBytes ∗ ptsTo bodyPtr bodyDq bodyBytes ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ F') ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes).length fp v8')) :
    (sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsTo bodyPtr bodyDq bodyBytes ∗
     F) ⊢
    anyWpBlk onExit ext ab post bEmitEpilogue
      (coreEmitEpilogueArgs cnt sc.fAddr sPtr fp v8 cntRem endPtr bodyPtr prefixPtr
        prefixBytes.length wNat pNat) := by
  let pFinal := max pNat bodyBytes.length
  let inner := prefixBytes.length + pFinal
  let total := max wNat inner
  have hAsmLen : (fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes).length = total := by
    exact fmtPadAssemble_length flEff wNat pNat prefixBytes bodyBytes
  have hTotalLt : total < 2 ^ 31 := by omega
  have hInnerLt : inner < 2 ^ 31 := by omega
  have hPFinalLt : pFinal < 2 ^ 31 := by omega
  -- Enter b220 (`bEmitEpilogue`)
  dsimp only [bEmitEpilogue, coreEmitEpilogueArgs]
  prog_enter
  prog_steps
  -- Simplify b220 arithmetic: `endPtr - bodyPtr = bodyBytes.length`, `max pNat bodyLen = pFinal`, no overflow
  have hSubBody : endPtr - bodyPtr = BitVec.ofNat 64 bodyBytes.length := by
    rw [hEnd]; bv_omega
  have hPVal64 : ((BitVec.ofNat 64 pNat) <<< 32).sshiftRight 32 =
      BitVec.ofNat 64 pNat := bv64_shl32_ashr32_ofNat_lt hPLt
  have hSextP : ((BitVec.ofNat 64 pNat).truncate 32).signExtend 64 = BitVec.ofNat 64 pNat := by
    rw [bv64_trunc32_ofNat_lt (by omega), bv32_sext64_ofNat_lt hPLt]
  rw [hSubBody, hPVal64, hSextP, bv64_sgt_ofNat_iff hBodyLt hPLt]
  have hSelPFinal : (if decide (pNat < bodyBytes.length) = true then BitVec.ofNat 64 bodyBytes.length
      else BitVec.ofNat 64 pNat) = BitVec.ofNat 64 pFinal := by
    dsimp only [pFinal]
    by_cases h : pNat < bodyBytes.length
    · simp [h]; exact congrArg (BitVec.ofNat 64) (by omega)
    · simp [h]; exact congrArg (BitVec.ofNat 64) (by omega)
  rw [hSelPFinal]
  have hPfxXor : (BitVec.ofNat 64 prefixBytes.length).truncate 32 ^^^ 0x7fffffff#32 =
      BitVec.ofNat 32 (0x7fffffff - prefixBytes.length) := by
    rw [bv64_trunc32_ofNat_lt (by omega)]
    have h := cntRem_ofNat_eq hPfxLt
    have htr := congrArg (BitVec.truncate 32) h
    simpa [bv64_trunc32_ofNat_lt (by omega : 0x7fffffff - prefixBytes.length < 2 ^ 32)] using htr
  rw [hPfxXor, bv64_trunc32_ofNat_lt (by omega : pFinal < 2 ^ 32),
    bv32_sgt_ofNat_iff hPFinalLt (by omega : 0x7fffffff - prefixBytes.length < 2 ^ 31)]
  have hNoOvf1 : decide (0x7fffffff - prefixBytes.length < pFinal) = false :=
    decide_eq_false (by omega)
  simp only [hNoOvf1, Bool.false_eq_true, ↓reduceIte]
  -- Enter b221
  prog_enter
  prog_steps
  have hAddInner : (BitVec.ofNat 64 prefixBytes.length).truncate 32 +
      (BitVec.ofNat 64 pFinal).truncate 32 = BitVec.ofNat 32 inner := by
    rw [bv64_trunc32_ofNat_lt (by omega), bv64_trunc32_ofNat_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : prefixBytes.length < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : pFinal < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : inner < 2 ^ 32)]
    omega
  rw [hAddInner, bv64_trunc32_ofNat_lt (by omega : wNat < 2 ^ 32),
    bv32_sgt_ofNat_iff hWLt hInnerLt]
  have hSelTotal : (if decide (inner < wNat) = true then BitVec.ofNat 32 wNat
      else BitVec.ofNat 32 inner) = BitVec.ofNat 32 total := by
    dsimp only [total]
    by_cases h : inner < wNat
    · simp [h]; exact congrArg (BitVec.ofNat 32) (by omega)
    · simp [h]; exact congrArg (BitVec.ofNat 32) (by omega)
  rw [hSelTotal, hCntRem, bv64_trunc32_ofNat_lt (by omega : 0x7fffffff - cnt < 2 ^ 32),
    bv32_ult_ofNat_iff (by omega : 0x7fffffff - cnt < 2 ^ 32) (by omega : total < 2 ^ 32)]
  have hNoOvf2 : decide (0x7fffffff - cnt < total) = false := decide_eq_false (by omega)
  simp only [hNoOvf2, Bool.false_eq_true, ↓reduceIte]
  rw [bv32_zext64_ofNat_lt (by omega : total < 2 ^ 32),
    bv32_zext64_ofNat_lt (by omega : inner < 2 ^ 32)]
  -- Hand off at `b222` (`pad(' ')`, `__fwritex(prefix)`, ..., `bLoop`)
  exact core_emit_b222_to_bLoop (ext := ext) (sc := sc) (ab := ab)
    (post := post) (cnt := cnt) (wNat := wNat) (pNat := pNat) (pFinal := pFinal)
    (inner := inner) (total := total) (sPtr := sPtr) (fp := fp) (bodyPtr := bodyPtr)
    (prefixPtr := prefixPtr) (v8 := v8) (td := td) (acc := acc) (prefixBytes := prefixBytes)
    (bodyBytes := bodyBytes) (prefixDq := prefixDq) (bodyDq := bodyDq) (flEff := flEff)
    (F := F) (F' := F')
    hFwritex hPad hFl rfl rfl rfl hPfxVa hBodyVa hWLt hPfxLt hInnerLt hTotalLt hPFinalLt hBodyLt hAfter hLoop

/-- Verified 6-call output/padding epilogue from `bEmitEpilogue` (`b220`, `0x0ef0`) back to `bLoop`
    (`b1`, `0x00cc`): executes `pad(' ')`, `__fwritex(prefix)`, `pad('0', ZERO_PAD)`, `pad('0', p)`,
    `__fwritex(body)`, `pad(' ', LEFT_ADJ)`, downgrades `[ab 0 + 104]` back to `ptsToUninit` and
    applies caller `hAfter` via `|==>` at `b226`'s final `pad` call. -/
theorem core_emit_epilogue_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat pNat : Nat} {sPtr fp cntRem endPtr bodyPtr prefixPtr : BitVec 64}
    {v8 : BitVec 128} {td : Bool} {acc prefixBytes bodyBytes : List (BitVec 8)}
    {prefixDq bodyDq : Dfrac} {flEff : FmtFlags} {F F' : SepProp}
    (hFl : flEff.leftAdj = true → flEff.zeroPad = false)
    (hEnd : endPtr = bodyPtr + BitVec.ofNat 64 bodyBytes.length)
    (hPfxVa : prefixPtr.toNat + prefixBytes.length ≤ 2 ^ 64)
    (hBodyVa : bodyPtr.toNat + bodyBytes.length ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hPLt : pNat < 2 ^ 31)
    (hPfxLt : prefixBytes.length < 2 ^ 31)
    (hBodyLt : bodyBytes.length < 2 ^ 31)
    (hNoOvf : cnt + (fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes).length < 2 ^ 31)
    (hAfter : (ptsTo prefixPtr prefixDq prefixBytes ∗ ptsTo bodyPtr bodyDq bodyBytes ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ F') ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat pNat prefixBytes bodyBytes).length fp v8')) :
    (sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsTo bodyPtr bodyDq bodyBytes ∗
     F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bEmitEpilogue
      (coreEmitEpilogueArgs cnt sc.fAddr sPtr fp v8 cntRem endPtr bodyPtr prefixPtr
        prefixBytes.length wNat pNat) :=
  core_emit_epilogue_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hFl hEnd hPfxVa hBodyVa hCntLt hCntRem hWLt hPLt hPfxLt hBodyLt hNoOvf hAfter hLoop

/-- `Arm64EnvCtx`-polymorphic `%c` / `%s` epilogue entry from `bEmitPrefixLStr` (`b185`, `0x0c30`,
    empty prefix) through `bEmitEpilogue` (`b220`) back to `bLoop` (`b1`). -/
theorem core_emit_lstr_epilogue_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat pNat : Nat} {sPtr fp cntRem endPtr bodyPtr : BitVec 64}
    {v8 : BitVec 128} {td : Bool} {acc bodyBytes : List (BitVec 8)}
    {bodyDq : Dfrac} {flEff : FmtFlags} {F F' : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flEff.leftAdj = true → flEff.zeroPad = false)
    (hEnd : endPtr = bodyPtr + BitVec.ofNat 64 bodyBytes.length)
    (hBodyVa : bodyPtr.toNat + bodyBytes.length ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hPLt : pNat < 2 ^ 31)
    (hBodyLt : bodyBytes.length < 2 ^ 31)
    (hNoOvf : cnt + (fmtPadAssemble flEff wNat pNat [] bodyBytes).length < 2 ^ 31)
    (hAfter : (ptsTo bodyPtr bodyDq bodyBytes ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pNat [] bodyBytes) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ F') ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat pNat [] bodyBytes).length fp v8')) :
    (sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗
     ptsTo bodyPtr bodyDq bodyBytes ∗
     F) ⊢
    anyWpBlk onExit ext ab post bEmitPrefixLStr
      (coreEmitLStrArgs cnt sc.fAddr sPtr fp v8 cntRem endPtr bodyPtr 0 wNat pNat) := by
  dsimp only [bEmitPrefixLStr, coreEmitLStrArgs]
  prog_steps_block
  have hNil : emp ⊢ ptsTo (ext.symAddr symLStr) .discarded [] := by
    rw [ptsTo_nil]; exact Entails.refl _
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (sc.fileOwn td acc ∗
      ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗ ptsTo bodyPtr bodyDq bodyBytes ∗ F)) ?_
  refine Entails.trans (sepConj_mono hNil (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm)
    (core_emit_epilogue_any_ok (ext := ext) (sc := sc) (ab := ab)
      (post := post) (cnt := cnt) (wNat := wNat) (pNat := pNat) (sPtr := sPtr) (fp := fp)
      (cntRem := cntRem) (endPtr := endPtr) (bodyPtr := bodyPtr) (prefixPtr := ext.symAddr symLStr)
      (v8 := v8) (td := td) (acc := acc) (prefixBytes := []) (bodyBytes := bodyBytes)
      (prefixDq := .discarded) (bodyDq := bodyDq) (flEff := flEff) (F := F) (F' := F')
      hFwritex hPad hFl hEnd (by have := (ext.symAddr symLStr).isLt; simp; omega) hBodyVa
      hCntLt hCntRem hWLt hPLt (by decide) hBodyLt hNoOvf
      (Entails.trans (by rw [ptsTo_nil]; sep_perm :
          (ptsTo (ext.symAddr symLStr) .discarded [] ∗ ptsTo bodyPtr bodyDq bodyBytes ∗ F) ⊢
          (ptsTo bodyPtr bodyDq bodyBytes ∗ F)) hAfter)
      hLoop)

/-- Verified `%c` / `%s` epilogue entry from `bEmitPrefixLStr` (`b185`, `0x0c30`, empty prefix)
    through `bEmitEpilogue` (`b220`) back to `bLoop` (`b1`). -/
theorem core_emit_lstr_epilogue_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat pNat : Nat} {sPtr fp cntRem endPtr bodyPtr : BitVec 64}
    {v8 : BitVec 128} {td : Bool} {acc bodyBytes : List (BitVec 8)}
    {bodyDq : Dfrac} {flEff : FmtFlags} {F F' : SepProp}
    (hFl : flEff.leftAdj = true → flEff.zeroPad = false)
    (hEnd : endPtr = bodyPtr + BitVec.ofNat 64 bodyBytes.length)
    (hBodyVa : bodyPtr.toNat + bodyBytes.length ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hPLt : pNat < 2 ^ 31)
    (hBodyLt : bodyBytes.length < 2 ^ 31)
    (hNoOvf : cnt + (fmtPadAssemble flEff wNat pNat [] bodyBytes).length < 2 ^ 31)
    (hAfter : (ptsTo bodyPtr bodyDq bodyBytes ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pNat [] bodyBytes) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗ F') ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat pNat [] bodyBytes).length fp v8')) :
    (sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 104#64) .full flEff.toMask ∗
     ptsTo bodyPtr bodyDq bodyBytes ∗
     F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bEmitPrefixLStr
      (coreEmitLStrArgs cnt sc.fAddr sPtr fp v8 cntRem endPtr bodyPtr 0 wNat pNat) :=
  core_emit_lstr_epilogue_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hFl hEnd hBodyVa hCntLt hCntRem hWLt hPLt hBodyLt hNoOvf hAfter hLoop

/-! ## 4. Shared Numeric Epilogue (`core_num_epilogue_any_ok` / `core_num_epilogue_ok`, `b215` → `b220` → `b1`) -/

/-- `Arm64EnvCtx`-polymorphic numeric epilogue from `bNumEpilogue` (`b215`, `0x0e9c`) through
    `bEmitEpilogue` (`b220`) back to `bLoop` (`b1`): clears `ZERO_PAD` when `xp = true`, computes
    `numEpiloguePrec`, runs the 6-call output epilogue, and reclaims `buf`
    (`[ab 0 + 360 .. 384)`) back to `ptsToUninit`. -/
theorem core_num_epilogue_any_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {sc : SnStreamCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem nzVal bodyPtr prefixPtr : BitVec 64}
    {v8 : BitVec 128} {td : Bool} {acc prefixBytes bodyBytes : List (BitVec 8)}
    {prefixDq : Dfrac} {flNorm : FmtFlags} {xp : Bool} {pVal : BitVec 32} {F F' : SepProp}
    (hFwritex : ∀ srcAddr dq td acc srcBytes,
      ext.calls symFwritex 1 (coreFwritexV4Spec sc (srcAddr, dq, td, acc, srcBytes)))
    (hPad : ∀ td acc c w l fl, ext.calls symPad 9 (corePadV4Spec sc (td, acc, c, w, l, fl)))
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPValid : xp = true → pVal.toNat < 2 ^ 31)
    (hNzBody : (nzVal = 0#64 → bodyBytes = []) ∧ (nzVal ≠ 0#64 → 0 < bodyBytes.length))
    (hBodyLe24 : bodyBytes.length ≤ 24)
    (hBodyPtr : bodyPtr = ab 0 + BitVec.ofNat 64 (384 - bodyBytes.length))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hPfxVa : prefixPtr.toNat + prefixBytes.length ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hPfxLt : prefixBytes.length < 2 ^ 31)
    (hNoOvf : cnt + (fmtPadAssemble (if xp then { flNorm with zeroPad := false } else flNorm)
        wNat (numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal bodyBytes.length)
        prefixBytes bodyBytes).length < 2 ^ 31)
    (hAfterF : (ptsTo prefixPtr prefixDq prefixBytes ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let flEff := if xp then { flNorm with zeroPad := false } else flNorm
      let pRes := numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal bodyBytes.length
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pRes prefixBytes bodyBytes) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗
       F') ⊢
      anyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat pRes prefixBytes bodyBytes).length fp v8')) :
    (sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) (24 - bodyBytes.length) ∗
     ptsTo bodyPtr .full bodyBytes ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     F) ⊢
    anyWpBlk onExit ext ab post bNumEpilogue
      (coreNumEpilogueArgs cnt sc.fAddr sPtr fp v8 cntRem nzVal bodyPtr flNorm xp
        prefixPtr prefixBytes.length wNat pVal) := by
  let flEff := if xp then { flNorm with zeroPad := false } else flNorm
  let pRes := numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal bodyBytes.length
  have hFlEff : flEff.leftAdj = true → flEff.zeroPad = false := by
    dsimp only [flEff]; cases xp
    · exact hFl
    · intro _; rfl
  have hEnd : ab 0 + 384#64 = bodyPtr + BitVec.ofNat 64 bodyBytes.length := by
    rw [hBodyPtr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega : bodyBytes.length ≤ 384)]
  have hBodyVa : bodyPtr.toNat + bodyBytes.length ≤ 2 ^ 64 := by
    rw [hBodyPtr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : (ab 0).toNat + (384 - bodyBytes.length) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : 384 - bodyBytes.length < 2 ^ 64), Nat.mod_eq_of_lt hlt]
    omega
  have hPResLt : pRes < 2 ^ 31 := by
    have hL := fmtPadAssemble_length flEff wNat pRes prefixBytes bodyBytes
    change cnt + (fmtPadAssemble flEff wNat pRes prefixBytes bodyBytes).length < 2 ^ 31 at hNoOvf
    rw [hL] at hNoOvf; omega
  have hAfterComb :
      (ptsTo prefixPtr prefixDq prefixBytes ∗ ptsTo bodyPtr .full bodyBytes ∗
       (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ptsToUninit (ab 0 + 360#64) (24 - bodyBytes.length) ∗ F)) ⊢
      |==> (ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            ptsToUninit (ab 0 + 360#64) 24 ∗ F') := by
    rw [hBodyPtr]
    have hBuf := coreBuf_downgrade (ab 0) bodyBytes hBodyLe24
    have hBoth := ProofLib.Arm64.V5.bupd_pair hBuf hAfterF
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
        ((ptsToUninit (ab 0 + 360#64) (24 - bodyBytes.length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (384 - bodyBytes.length)) .full bodyBytes) ∗
         (ptsTo prefixPtr prefixDq prefixBytes ∗ F))) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) hBoth)
      (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))
  -- Enter b215 (`bNumEpilogue`)
  dsimp only [bNumEpilogue, coreNumEpilogueArgs]
  prog_enter
  prog_steps
  -- b215 overflow guard: `(if 0 ≤s pVal then 0 else xp) &&& 1 != 0` is false
  have hGuardFalse :
      (((if (0#32).sle pVal = true then 0#32 else (if xp then 1#64 else 0#64).truncate 32).zeroExtend 64
        &&& 1#64) != 0#64) = false := by
    cases xp
    · simp
    · have hpLt := hPValid rfl
      have hNonNeg : (0#32).sle pVal = true := by
        rw [BitVec.sle, show (0#32 : BitVec 32).toInt = 0 from rfl, BitVec.toInt_eq_toNat_cond]
        simp only [show 2 * pVal.toNat < 2 ^ 32 by omega, ↓reduceIte]
        exact decide_eq_true (by omega)
      simp [hNonNeg]
  simp only [hGuardFalse, Bool.false_eq_true, ↓reduceIte]
  -- Enter b216: clear ZERO_PAD if xp, store to `[ab 0 + 104]`
  prog_enter
  prog_steps
  have hFlStore :
      (if ((if xp then 1#64 else 0#64).truncate 32 != 0#32) = true
       then flNorm.toMask &&& 0xfffeffff#32 else flNorm.toMask) = flEff.toMask := by
    dsimp only [flEff]
    cases xp
    · simp
    · simp [fmtFlags_and_noZeroPad]
  rw [hFlStore]
  have hEncU32 : ptsTo (ab 0 + 104#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 flEff.toMask)) =
      ptsToU32 (ab 0 + 104#64) .full flEff.toMask := by
    rw [ProofLib.V4.Tactics.val_encodeLE_w32]; rfl
  rw [hEncU32]
  -- Shared handoff into `bEmitEpilogue` (`b220`) once `pRes` and `bodyPtr` are established
  have hEmit := core_emit_epilogue_any_ok (ext := ext) (sc := sc) (ab := ab)
    (post := post) (cnt := cnt) (wNat := wNat) (pNat := pRes) (sPtr := sPtr) (fp := fp)
    (cntRem := cntRem) (endPtr := ab 0 + 384#64) (bodyPtr := bodyPtr) (prefixPtr := prefixPtr)
    (v8 := v8) (td := td) (acc := acc) (prefixBytes := prefixBytes) (bodyBytes := bodyBytes)
    (prefixDq := prefixDq) (bodyDq := .full) (flEff := flEff)
    (F := ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
          ptsToUninit (ab 0 + 360#64) (24 - bodyBytes.length) ∗ F)
    (F' := ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
           ptsToUninit (ab 0 + 360#64) 24 ∗ F')
    hFwritex hPad hFlEff hEnd hPfxVa hBodyVa hCntLt hCntRem hWLt hPResLt hPfxLt (by omega) hNoOvf hAfterComb
    (fun v8' hV8' => Entails.trans (by sep_perm) (hLoop v8' hV8'))
  dsimp only [bEmitEpilogue, coreEmitEpilogueArgs] at hEmit
  -- Case split on `nzVal == 0#64` and `pVal == 0#32`
  by_cases hNz : nzVal = 0#64
  · -- nzVal = 0: b216 → b217
    have hBodyNil : bodyBytes = [] := hNzBody.1 hNz
    have hNzFalse : (nzVal != 0#64) = false := by simp [hNz]
    simp only [hNzFalse, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    prog_steps
    by_cases hP0 : pVal = 0#32
    · -- b217 → b218 (`nzVal = 0 ∧ pVal = 0`): pRes = 0, bodyPtr = ab 0 + 384
      have hP0False : (pVal != 0#32) = false := by simp [hP0]
      simp only [hP0False, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hPRes0 : pRes = 0 := by simp [pRes, numEpiloguePrec, hNz, hP0]
      have hBodyPtrZ : bodyPtr = ab 0 + 384#64 := by rw [hBodyPtr, hBodyNil]; rfl
      have hZext0 : pVal.zeroExtend 64 = BitVec.ofNat 64 pRes := by rw [hP0, hPRes0]; rfl
      rw [hZext0]
      rw [hBodyPtrZ] at hEmit ⊢
      exact Entails.trans (by sep_perm) hEmit
    · -- b217 → b219 (`nzVal = 0 ∧ pVal ≠ 0`)
      have hP0True : (pVal != 0#32) = true := bne_iff_ne.mpr hP0
      simp only [hP0True, ↓reduceIte]
      prog_steps_block
      have hSub0 : (ab 0 + 384#64) - bodyPtr = 0#64 := by
        rw [hBodyPtr, hBodyNil]; simp only [List.length_nil, Nat.sub_zero]; bv_omega
      have hEq0 : (nzVal != 0#64) = false := by simp [hNz]
      rw [hSub0, hEq0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hPResEq : (if BitVec.slt (pVal.signExtend 64) (0#64 + 1#64) = true
          then 0#64 + 1#64
          else ((pVal.zeroExtend 64 <<< 32).sshiftRight 32)) =
          BitVec.ofNat 64 pRes := by
        rw [bv64_shl32_ashr32_eq_sext, bv32_trunc_zext64]
        dsimp only [pRes, numEpiloguePrec]
        simp only [hNz, ne_eq, not_true_eq_false, decide_false, Bool.not_false, hP0, and_false,
          ↓reduceIte, hBodyNil, List.length_nil, Nat.zero_add]
        by_cases hMsb : pVal.msb = true
        · have hSlt : BitVec.slt (pVal.signExtend 64) 1#64 = true := by
            rw [BitVec.slt, BitVec.toInt_signExtend_of_le (by decide),
              show (1#64 : BitVec 64).toInt = 1 from rfl]
            have hNeg : pVal.toInt < 0 := BitVec.toInt_neg_of_msb_true hMsb
            exact decide_eq_true (by omega)
          simp [hMsb, hSlt]
        · have hMsbF : pVal.msb = false := Bool.eq_false_iff.mpr hMsb
          have hpLt : pVal.toNat < 2 ^ 31 := by
            rw [BitVec.msb_eq_decide] at hMsbF; simp at hMsbF; omega
          have hSextEq : pVal.signExtend 64 = BitVec.ofNat 64 pVal.toNat := by
            rw [BitVec.signExtend_eq_setWidth_of_msb_false hMsbF]
            apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : pVal.toNat < 2 ^ 64)]
          have hPPos : 1 ≤ pVal.toNat := by
            by_cases h0 : pVal.toNat = 0
            · exfalso; apply hP0; apply BitVec.eq_of_toNat_eq; simp [h0]
            · omega
          have hSlt : BitVec.slt (BitVec.ofNat 64 pVal.toNat) 1#64 = false := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
              bv64_sgt_ofNat_iff (by decide) hpLt]
            exact decide_eq_false (by omega)
          simp only [hMsbF, Bool.false_eq_true, ↓reduceIte, hSextEq, show (0#64 + 1#64 : BitVec 64) = 1#64 from rfl, hSlt]
          rw [Nat.max_eq_left hPPos]
      rw [hPResEq]
      exact Entails.trans (by sep_perm) hEmit
  · -- nzVal ≠ 0: b216 → b219
    have hNzTrue : (nzVal != 0#64) = true := bne_iff_ne.mpr hNz
    simp only [hNzTrue, ↓reduceIte]
    prog_steps_block
    have hSubLen : (ab 0 + 384#64) - bodyPtr = BitVec.ofNat 64 bodyBytes.length := by
      rw [hEnd]; bv_omega
    rw [hSubLen, hNzTrue]
    simp only [↓reduceIte]
    have hPResEq : (if BitVec.slt (pVal.signExtend 64) (BitVec.ofNat 64 bodyBytes.length) = true
        then BitVec.ofNat 64 bodyBytes.length
        else ((pVal.zeroExtend 64 <<< 32).sshiftRight 32)) =
        BitVec.ofNat 64 pRes := by
      rw [bv64_shl32_ashr32_eq_sext, bv32_trunc_zext64]
      dsimp only [pRes, numEpiloguePrec]
      simp only [hNz, ne_eq, not_false_eq_true, decide_true, Bool.not_true, ↓reduceIte,
        Nat.add_zero]
      by_cases hMsb : pVal.msb = true
      · have hBInt : (BitVec.ofNat 64 bodyBytes.length).toInt = bodyBytes.length := by
          rw [BitVec.toInt_eq_toNat_cond]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bodyBytes.length < 2 ^ 64),
            show 2 * bodyBytes.length < 2 ^ 64 by omega, ↓reduceIte]
        have hSlt : BitVec.slt (pVal.signExtend 64) (BitVec.ofNat 64 bodyBytes.length) = true := by
          rw [BitVec.slt, BitVec.toInt_signExtend_of_le (by decide), hBInt]
          have hNeg : pVal.toInt < 0 := BitVec.toInt_neg_of_msb_true hMsb
          exact decide_eq_true (by omega)
        simp [hMsb, hSlt]
      · have hMsbF : pVal.msb = false := Bool.eq_false_iff.mpr hMsb
        have hpLt : pVal.toNat < 2 ^ 31 := by
          rw [BitVec.msb_eq_decide] at hMsbF; simp at hMsbF; omega
        have hSextEq : pVal.signExtend 64 = BitVec.ofNat 64 pVal.toNat := by
          rw [BitVec.signExtend_eq_setWidth_of_msb_false hMsbF]
          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : pVal.toNat < 2 ^ 64)]
        rw [hSextEq, bv64_sgt_ofNat_iff (by omega) hpLt]
        simp only [hMsbF, Bool.false_eq_true, false_and, ↓reduceIte]
        by_cases hlt : pVal.toNat < bodyBytes.length
        · simp only [hlt, decide_true, ↓reduceIte, Nat.max_eq_right (by omega : pVal.toNat ≤ bodyBytes.length)]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_left (by omega : bodyBytes.length ≤ pVal.toNat)]
    rw [hPResEq]
    exact Entails.trans (by sep_perm) hEmit

/-- Verified numeric epilogue from `bNumEpilogue` (`b215`, `0x0e9c`) through `bEmitEpilogue` (`b220`)
    back to `bLoop` (`b1`): clears `ZERO_PAD` when `xp = true`, computes `numEpiloguePrec`, runs the
    6-call output epilogue, and reclaims `buf` (`[ab 0 + 360 .. 384)`) back to `ptsToUninit`. -/
theorem core_num_epilogue_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaListCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt wNat : Nat} {sPtr fp cntRem nzVal bodyPtr prefixPtr : BitVec 64}
    {v8 : BitVec 128} {td : Bool} {acc prefixBytes bodyBytes : List (BitVec 8)}
    {prefixDq : Dfrac} {flNorm : FmtFlags} {xp : Bool} {pVal : BitVec 32} {F F' : SepProp}
    (hFl : flNorm.leftAdj = true → flNorm.zeroPad = false)
    (hPValid : xp = true → pVal.toNat < 2 ^ 31)
    (hNzBody : (nzVal = 0#64 → bodyBytes = []) ∧ (nzVal ≠ 0#64 → 0 < bodyBytes.length))
    (hBodyLe24 : bodyBytes.length ≤ 24)
    (hBodyPtr : bodyPtr = ab 0 + BitVec.ofNat 64 (384 - bodyBytes.length))
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hPfxVa : prefixPtr.toNat + prefixBytes.length ≤ 2 ^ 64)
    (hCntLt : cnt < 2 ^ 31)
    (hCntRem : cntRem = BitVec.ofNat 64 (0x7fffffff - cnt))
    (hWLt : wNat < 2 ^ 31)
    (hPfxLt : prefixBytes.length < 2 ^ 31)
    (hNoOvf : cnt + (fmtPadAssemble (if xp then { flNorm with zeroPad := false } else flNorm)
        wNat (numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal bodyBytes.length)
        prefixBytes bodyBytes).length < 2 ^ 31)
    (hAfterF : (ptsTo prefixPtr prefixDq prefixBytes ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let flEff := if xp then { flNorm with zeroPad := false } else flNorm
      let pRes := numEpiloguePrec (decide (nzVal ≠ 0#64)) pVal bodyBytes.length
      (sc.fileOwn true (acc ++ fmtPadAssemble flEff wNat pRes prefixBytes bodyBytes) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗
       F') ⊢
      CoreWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr
          (fmtPadAssemble flEff wNat pRes prefixBytes bodyBytes).length fp v8')) :
    (sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
     ptsToUninit (ab 0 + 104#64) 4 ∗
     ptsToUninit (ab 0 + 360#64) (24 - bodyBytes.length) ∗
     ptsTo bodyPtr .full bodyBytes ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     F) ⊢
    CoreWpBlk onExit symAddr sc vc ab post bNumEpilogue
      (coreNumEpilogueArgs cnt sc.fAddr sPtr fp v8 cntRem nzVal bodyPtr flNorm xp
        prefixPtr prefixBytes.length wNat pVal) :=
  core_num_epilogue_any_ok (ext := printfCoreEnvCtx symAddr sc vc)
    (printfCoreEnvCtx_calls_fwritex symAddr sc vc) (printfCoreEnvCtx_calls_pad symAddr sc vc)
    hFl hPValid hNzBody hBodyLe24 hBodyPtr hAb0NoWrap hPfxVa hCntLt hCntRem hWLt hPfxLt hNoOvf
    hAfterF hLoop

end

end VerifiedLibraries.Musl.Snprintf.Zig
